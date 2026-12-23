"""Check the frozen source bundle and optionally replay the Lean audit.

From the repository root use python tools/verify.py for the byte checks.
From lean/, after the builds, use lake env python ../tools/verify.py --audit.
Requires Python 3.10 or later and no third-party Python libraries.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile, BadZipFile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "lean"
ARCHIVE = ROOT / "audit" / "FPPc0-arXiv-2.zip"
REPORT = ROOT / "audit" / "Independent-Reproducibility-and-Semantic-Audit.tex"
ZIP_SHA = "c44adb48d98f987ebd1c95c79a2510db122fdb7ea763031286892c17d981de57"
TEX_SHA = "1d1faad6f1d94d538bc4d9df5a992ef892e355062bc1176b15b58891d7ffb1a8"
P, C, Q = "propext", "Classical.choice", "Quot.sound"
THREE = frozenset((P, C, Q))
EXCEPTIONS = {"FPPc0.cutLength_pos": {P}, "FPPc0.unique_exception": {P, Q}}
SUPPLEMENT = "FPPc0.normal_structure_of_bound"
HELPERS = {
    "Semantica-v2.lean": ("Revisao", 14),
    "Formulas.lean": ("RefereeFormulas", 8),
    "Racionais-v2.lean": ("BallAudit", 5),
    "Completude-v1.lean": ("BanachAudit", 3),
}
KEY = ("main_theorem", "renorm_fpp", "normal_structure_of_bound",
       "normal_structure_linf", "normal_structure_c0", "proposition_3_1")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def extract_helpers():
    """Reconstruct the recorded bytes in memory. Never execute the PowerShell scripts."""
    lines = iter(REPORT.read_text(encoding="utf-8").splitlines())
    helpers = {}
    for line in lines:
        if not line.startswith("%!file "):
            continue
        _, stage, name, expected = line.split()
        require(stage in {"Etapa5", "Etapa6"} and name not in helpers, name)
        body = []
        for item in lines:
            if item == "%!end":
                break
            require(item.startswith("%|"), "Malformed program " + name)
            body.append(item[2:])
        else:
            raise ValueError("Missing terminator in " + name)
        raw = ("\n".join(body) + "\r\n").encode("utf-8")
        require(sha256(raw).hexdigest() == expected.lower(), "Hash mismatch in " + name)
        helpers[name] = raw
    expected = set(HELPERS) | {"Auditoria.lean", "Campos.ps1", "Conferencia.ps1", "Estatico.ps1"}
    require(set(helpers) == expected, "Unexpected report supplements")
    return helpers


def integrity():
    require(digest(ARCHIVE) == ZIP_SHA, "Unexpected reference ZIP")
    require(digest(REPORT) == TEX_SHA, "Unexpected audit report")
    files = set()
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        target = (ROOT / name).resolve()
        require(target.is_relative_to(ROOT) and name not in files, name)
        require(digest(target) == expected, "Checksum mismatch in " + name)
        files.add(name)
    with ZipFile(ARCHIVE) as z:
        names = set(z.namelist())
        require(len(z.namelist()) == len(names) == 43, "Unexpected ZIP inventory")
        for name in names:
            require((PROJECT / name).read_bytes() == z.read(name), "Source changed: " + name)
    required = {"lean/" + n for n in names} | {
        "README.md", "CITATION.cff", "LICENSE", "LICENSE-DOCS.md",
        ".gitattributes", ".gitignore", "tools/verify.py",
        ARCHIVE.relative_to(ROOT).as_posix(), REPORT.relative_to(ROOT).as_posix()}
    require(files == required, "Incomplete or unexpected SHA256SUMS entries")
    actual = set()
    for entry in PROJECT.iterdir():
        if entry.name == ".lake" and entry.is_dir():
            continue
        candidates = entry.rglob("*") if entry.is_dir() else (entry,)
        actual.update(p.relative_to(PROJECT).as_posix() for p in candidates if p.is_file())
    require(actual == names, "Unexpected or missing project sources")
    modules = {n[:-5].replace("/", ".") for n in names if n.endswith(".lean")}
    require(len(modules) == 39, "Expected 39 Lean modules")
    helpers = extract_helpers()
    print(f"OK  {len(files)} checksums, 43 original files, 39 modules, 8 report supplements")
    return modules, helpers


def run(args, source=None):
    result = subprocess.run(args, cwd=PROJECT, input=source, capture_output=True,
                            stdin=subprocess.DEVNULL if source is None else None)
    out = result.stdout.decode("utf-8", errors="replace")
    err = result.stderr.decode("utf-8", errors="replace")
    if result.returncode or re.search(r"\berror:|\bsorryAx\b", out + "\n" + err):
        raise ValueError(f"Rejected {args} (exit {result.returncode})\n{err}\n{out[-2400:]}")
    if err.strip():
        print(err.rstrip(), file=sys.stderr)
    for line in out.splitlines():
        if "warning:" in line:
            print(line, file=sys.stderr)
    return out


def check_environment(modules):
    require(Path.cwd().resolve() == PROJECT, "Start the Lean audit in lean/")
    version = run(["lean", "--version"])
    require("version 4.37.0-rc2," in version and
            "97c12b4b3a30da846df0acb6ea9bedffa21428ea" in version, "Unexpected Lean build")
    paths = {Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p}
    lib = (PROJECT / ".lake/build/lib/lean").resolve()
    require(lib in paths, "Run via lake env after the builds")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text(encoding="utf-8"))
    require(len(manifest["packages"]) == 9, "Expected nine pinned dependencies")
    for pkg in manifest["packages"]:
        candidates = [p.parents[3] for p in paths if len(p.parents) >= 4
                      and p.parts[-4:] == (".lake", "build", "lib", "lean")
                      and p.parents[3].name == pkg["name"]]
        require(len(candidates) == 1, "Missing or ambiguous library for " + pkg["name"])
        head = run(["git", "-C", str(candidates[0]), "rev-parse", "HEAD"]).strip()
        require(head == pkg["rev"], "Revision mismatch for " + pkg["name"])
    for name in modules:
        rel = Path(*name.split(".")).with_suffix(".olean")
        matches = {p / rel for p in paths if (p / rel).is_file()}
        require(matches == {lib / rel} and (lib / rel).stat().st_size > 0,
                "Missing or shadowed compiled module " + name)
    print("OK  Lean 4.37.0-rc2, nine Git revisions, 39 compiled project modules")


def principles(field):
    require(field.startswith("[") and field.endswith("]"), "Invalid axiom list " + field)
    items = [s.strip() for s in field[1:-1].split(",")] if field != "[]" else []
    require(len(items) == len(set(items)) and set(items) <= THREE, "Unexpected axioms " + field)
    return frozenset(items)


def responses(text, expected):
    """Compare names and sets. A correct count alone is insufficient."""
    result = {}
    for line in text.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: (\[.*\])", line.strip())
        if match:
            name, listing = match.groups()
            require(name not in result, "Duplicate answer for " + name)
            result[name] = principles(listing)
            require(result[name] == expected.get(name), "Axiom mismatch for " + name)
    require(set(result) == set(expected), f"Missing answers: {set(expected) - set(result)}")
    return result


def census(out, modules, explicit):
    listed, constants, observed, extras = set(), {}, {}, []
    kinds, distribution, theorems = Counter(), Counter(), Counter()
    require(out.splitlines().count("END\t522") == 1, "Missing or duplicate final count")
    for line in out.splitlines():
        parts = line.split("\t")
        tag = parts[0]
        require(tag not in {"MISSING", "UNLISTED"}, line)
        if tag == "M":
            _, module, count, extra = parts
            require(module not in observed, "Duplicate module " + module)
            observed[module] = (int(count), int(extra))
        elif tag == "L":
            _, module, name = parts
            require((module, name) not in listed, "Duplicate listing " + name)
            listed.add((module, name))
        elif tag == "X":
            _, module, name, found = parts
            extras.append((module, name, found))
        elif tag == "C":
            _, module, name, kind, unsafe, axiom, deps, outside = parts
            require(name not in constants and module in modules, "Unexpected constant " + name)
            require((unsafe, axiom, outside) == ("false", "false", "[]"), line)
            ax = principles(deps)
            constants[name] = (module, kind, ax)
            kinds[kind] += 1
            distribution[ax] += 1
            if kind == "theorem":
                theorems[ax] += 1
    require(set(observed) == modules and len(constants) == 522, "Module or constant count")
    require(listed == {(v[0], n) for n, v in constants.items()}, "Module/name mismatch")
    counts = Counter(m for m, n in listed)
    more = Counter(m for m, n, b in extras)
    require(all(observed[m] == (counts[m], more[m]) for m in modules), "Inventory counts")
    require(len(extras) == 48 and sum(b == "true" for m, n, b in extras) == 3
            and all(m in modules and b == str(n in constants).lower() for m, n, b in extras),
            "Code-generator inventory mismatch")
    require(kinds == {"theorem": 383, "definition": 121, "inductive": 6,
                      "constructor": 6, "recursor": 6}, "Declaration categories")
    classes = [frozenset(), frozenset([P]), frozenset([P, Q]), THREE]
    require(distribution == dict(zip(classes, [32, 18, 1, 471])), "Axiom distribution")
    require(theorems == dict(zip(classes, [15, 17, 1, 350])), "Theorem distribution")
    require(len(explicit) == 174, "Expected 174 explicitly named theorems")
    for name, ax in explicit.items():
        require(constants[name][1:] == ("theorem", ax), "Census mismatch for " + name)
    for suffix in KEY:
        require(explicit["FPPc0." + suffix] == THREE, "Principal declaration " + suffix)
    print("OK  522 constants, 383 theorem entries, 174 named theorems, no extra axioms")


def query_names(raw, count, namespace=""):
    names = re.findall(r"(?m)^#print axioms ([^\s]+)\s*$", raw.decode("utf-8"))
    require(len(names) == len(set(names)) == count, "Unexpected query inventory")
    return {namespace + name for name in names}


def audit(modules, helpers):
    check_environment(modules)
    answers = {}
    for filename, count in [("Audit.lean", 164), ("SequentialNormalStructure.lean", 9)]:
        path = Path("FPPc0") / filename
        names = query_names((PROJECT / path).read_bytes(), count)
        expected = {n: EXCEPTIONS.get(n, THREE) for n in names}
        out = run(["lean", path.as_posix()])
        answers.update(responses(out, expected))
        print(f"OK  {filename}: {len(names)} named responses")
    auditor = run(["lean", "--stdin"], helpers["Auditoria.lean"])
    answers.update(responses(auditor, {SUPPLEMENT: THREE}))
    census(auditor, modules, answers)
    for filename, (namespace, count) in HELPERS.items():
        source = helpers[filename]
        names = query_names(source, count, namespace + ".")
        out = run(["lean", "--stdin"], source)
        responses(out, {name: THREE for name in names})
        print(f"OK  {filename}: {len(names)} named responses")
    integrity()
    print("PASS  Both principal declarations and all 30 auxiliary axiom responses matched.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="also run the Lean checks after building")
    args = parser.parse_args()
    modules, helpers = integrity()
    if args.audit:
        audit(modules, helpers)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, BadZipFile) as exc:
        sys.exit(f"FAIL  {exc}")
