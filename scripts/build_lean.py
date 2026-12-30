#!/usr/bin/env python3
"""Build local Lean modules in import order, with at most four compiler processes."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import subprocess
import time

from lean_modules import ROOT, local_modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--target", action="append", help="build only this module and its local imports")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_NUM_THREADS"] = "1"
    pending = local_modules()
    if args.target:
        selected = set()
        todo = list(args.target)
        while todo:
            module = todo.pop()
            if module not in pending:
                parser.error(f"unknown module: {module}")
            if module not in selected:
                selected.add(module)
                todo.extend(pending[module])
        pending = {m: deps for m, deps in pending.items() if m in selected}
    done = set()
    start = time.monotonic()
    print(f"Building {len(pending)} modules.", flush=True)

    def build(module):
        command = ["lake", "build", "+" + module]
        proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return dict(module=module, rc=proc.returncode, output=proc.stdout)

    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while pending or running:
            ready = sorted(m for m, deps in pending.items() if deps <= done)
            if not failed:
                for module in ready[:args.jobs - len(running)]:
                    del pending[module]
                    running[pool.submit(build, module)] = module
            if not running:
                if pending and not failed:
                    raise RuntimeError(f"Unresolved import dependencies: {pending}")
                break
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                result = future.result()
                print(result["output"], end="", flush=True)
                if result["rc"]:
                    failed = True
                else:
                    done.add(module)
    print(f"Total module build wall time: {time.monotonic() - start:.2f} s", flush=True)
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
