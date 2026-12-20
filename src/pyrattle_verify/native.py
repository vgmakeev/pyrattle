"""Locate the native wheel or the development build without changing sys.path."""

import os
from functools import lru_cache
from importlib import import_module
from importlib.machinery import PathFinder
from importlib.util import module_from_spec
from pathlib import Path
from types import ModuleType


@lru_cache(maxsize=4)
def _load(home: Path | None) -> tuple[ModuleType, Path]:
    if home is None:
        bridge = import_module("pyrattle_antt")
        if bridge.__file__ is None:
            raise ImportError("missing AnTT package location")
        folder = Path(bridge.__file__).parent
    else:
        folder = home / "python/pyrattle_antt"
        spec = PathFinder.find_spec("_pyrattle_antt", [str(folder)])
        if spec is None or spec.loader is None:
            raise ImportError(f"no AnTT extension in {folder}")
        bridge = module_from_spec(spec)
        spec.loader.exec_module(bridge)
    if not (folder / "lib/native").is_dir():
        raise ImportError("missing AnTT libraries")
    return bridge, folder / "lib"


def engine() -> tuple[ModuleType, Path]:
    home = os.environ.get("PYRATTLE_ANTT_HOME")
    if home is not None:
        return _load(Path(home).resolve())
    checkout = Path(__file__).resolve().parents[2]
    if (checkout / "scripts/setup-antt.sh").exists() and (
        checkout / ".toolchain/python"
    ).is_dir():
        return _load(checkout / ".toolchain")
    return _load(None)
