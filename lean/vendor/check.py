# Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matthew Harrison-Trainor

"""Verify the vendored files and optionally reproduce them from upstream sources."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
IMPORT = re.compile(r"(?m)^import +([A-Za-z][.\w]+)[ \t]*(?:--[^\n]*)?$")


def relative(name):
    return Path(*name.split(".")).with_suffix(".lean")


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prepare(entry, root):
    name = entry["module"]
    path = relative(name)
    text = (root / path).read_text(encoding="utf-8")
    require(digest(text) == entry["sha256"], f"Upstream hash mismatch for {name}")
    if name == "VaughtConjecture.Continuation.SourceGapDoubledReading":
        for helper in ("rowAt_addApex_castSucc", "gradedIndex_addApex_castSucc",
                       "gradedIndex_addApex_last"):
            text, count = re.subn(r"\b" + helper + r"\b", "doubled_" + helper, text)
            require(count == 2, f"Unexpected occurrences of {helper}")
    return text


def reconstruct(entries, root, owners, notice_lines):
    bodies = {entry["module"]: prepare(entry, root) for entry in entries}
    if len(entries) == 1:
        require(entries[0]["line"] == 1 + notice_lines, "Incorrect source location")
        source = next(iter(bodies.values()))
        return IMPORT.sub(lambda m: m[0].replace(m[1], owners.get(m[1], m[1]), 1), source)
    imports = dict.fromkeys(owners.get(dep, dep) for text in bodies.values()
                            for dep in IMPORT.findall(text) if dep not in bodies)
    result = "".join(f"import {dep}\n" for dep in imports) + "\n"
    for entry in entries:
        name = entry["module"]
        result += f"\n-- {name}\nsection\n"
        require(entry["line"] == result.count("\n") + 1 + notice_lines,
                f"Incorrect source location for {name}")
        result += IMPORT.sub(lambda m: "-- " + m[0], bodies[name]) + "\nend\n"
    return result


def check_packages():
    project = HERE.parent
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = project / manifest["packagesDir"]
    direct = {p["name"]: p["rev"] for p in manifest["packages"] if not p["inherited"]}
    require(set(direct) == {"InfinitaryLogic", "ComputableModelTheory", "TauCeti", "mathlib"},
            "Incorrect direct dependency list")
    for name, revision in direct.items():
        path = packages / name
        require((path / ".git").exists(), f"Missing Git checkout at {path}")

        def git(*args):
            return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()

        require(git("rev-parse", "HEAD") == revision, f"Unexpected revision of {name}")
        require(not git("status", "--porcelain", "--untracked-files=no"),
                f"Modified tracked files in {name}")
        print(f"{name} {revision} verified")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?",
                        help="directory containing the original AFK checkout")
    parser.add_argument("--packages", action="store_true",
                        help="verify the four local Lake checkouts after fetching dependencies")
    args = parser.parse_args()
    if args.packages:
        check_packages()
    info = json.loads((HERE / "SOURCES.json").read_text(encoding="utf-8"))
    modules = info["modules"]
    owners = {}
    for target, data in modules.items():
        for entry in data["sources"]:
            name = entry["module"]
            require(name not in owners, f"Duplicate upstream module {name}")
            require(name.split(".")[0] in info["repositories"], f"Unknown origin of {name}")
            owners[name] = target
    require({relative(m) for m in modules} ==
            {p.relative_to(HERE) for p in HERE.rglob("*.lean")}, "Source list mismatch")
    for name, data in modules.items():
        text = (HERE / relative(name)).read_text(encoding="utf-8")
        require(digest(text) == data["sha256"], f"Vendored hash mismatch for {name}")
        lines = 2 if data["modified"] else 0
        require(text.startswith("-- Modified for the finitary Vaught project.") == bool(lines),
                f"Incorrect modification notice for {name}")
        if args.root:
            expected = reconstruct(data["sources"], args.root, owners, lines)
            require(text.split("\n", lines)[-1] == expected, f"Source mismatch for {name}")
    print(f"Verified hashes for {len(modules)} vendored modules.")
    if args.root:
        print(f"Reproduced their contents from {len(owners)} upstream sources.")


if __name__ == "__main__":
    main()
