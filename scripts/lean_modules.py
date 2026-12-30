"""Shared source inventory for SchneewolfPhysics."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ROOT_LIB = "SchneewolfPhysics"


def source_files():
    return [*sorted(ROOT.glob("SchneewolfPhysics*.lean")),
            *sorted((ROOT / "SchneewolfPhysics").rglob("*.lean"))]


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def local_modules():
    sources = {module_name(path): path for path in source_files()}
    deps = {}
    for name, path in sources.items():
        imports = re.findall(r"^import\s+([^\n]+)", path.read_text(), re.MULTILINE)
        deps[name] = {m for line in imports for m in line.split("--", 1)[0].split() if m in sources}
    return deps
