#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Audit the sloshing declarations against the claim map and the compiled library.
Version 1.00, December 29, 2026. Compare all statement, proof and dependency inventories.
"""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
    re.MULTILINE,
)


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def targets():
    config = json.loads((ROOT / "comparator.json").read_text())
    require(set(config["permitted_axioms"]) == PERMITTED, "Unexpected permitted axioms")
    names = config["theorem_names"]
    require(names and len(set(names)) == len(names), "Missing or repeated targets")
    with (ROOT / "CLAIM_MAP.tsv").open(newline="") as stream:
        rows = csv.DictReader(stream, delimiter="\t", strict=True)
        mapped = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    require(mapped == names, "Check claim map against comparator.json")
    source = (ROOT / "PrintAxioms.lean").read_text()
    printed = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    require(printed == names, "Check PrintAxioms.lean against comparator.json")
    return names


def check_source(count):
    blocked = re.compile(r"\b(admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|"
                         r"csimp|skipKernelTC|ofReduceBool|trustCompiler)\b|\bdecide\s+\+native\b")
    for path in [*ROOT.glob("*.lean"), *(ROOT / "Sloshing").rglob("*.lean")]:
        source = path.read_text()
        match = blocked.search(source)
        if match:
            raise ValueError(f"Unexpected {match[0]} in {path.name}")
        open_count = len(re.findall(r"\bsorry\b", source))
        require(open_count == (count if path.name == "Challenge.lean" else 0),
                f"Unexpected number of open terms in {path.name}")


def parse(output, expected):
    report = {}
    for name, listing in REPORT.findall(output):
        require(name not in report, f"Duplicate report for {name}")
        used = {item.strip() for item in listing.split(",") if item.strip()}
        require(used <= PERMITTED, f"{name} uses unexpected axioms {sorted(used-PERMITTED)}")
        report[name] = sorted(used)
    require(set(expected) == report.keys(),
            f"Unmatched reports {sorted(set(expected) ^ report.keys())}")
    return report


def markdown(names, report):
    body = ["# Sloshing laws — kernel axiom audit", "",
            f"Lean reported the following dependencies for all {len(names)} comparison targets.",
            "The paper hypotheses are part of each statement. See CLAIM_MAP.tsv for scope.", "",
            "| Declaration | Axioms |", "|---|---|"]
    for name in names:
        used = ", ".join(report[name]) or "None"
        body.append(f"| {name} | {used} |")
    return "\n".join(body) + "\n"


def run_audit(names):
    result = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT,
                            capture_output=True, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        raise ValueError("The compiled library could not be inspected")
    return markdown(names, parse(result.stdout, names))


def test_parser():
    parse("'Test' depends on axioms: [propext,\n Quot.sound]\n", ["Test"])
    for text in ("", "'Test' depends on axioms: [sorryAx]\n",
                 "'Test' does not depend on any axioms\n" * 2):
        try:
            parse(text, ["Test"])
        except ValueError:
            continue
        raise AssertionError("Invalid audit accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    for option in ("scan", "markdown", "test"):
        mode.add_argument("--" + option, action="store_true")
    args = parser.parse_args()
    if args.test:
        test_parser()
        return
    names = targets()
    check_source(len(names))
    if args.scan:
        print(f"Source inventory checked for {len(names)} declarations.")
        return
    report = run_audit(names)
    if args.markdown:
        sys.stdout.write(report)
        return
    require((ROOT / "AUDIT.md").read_text() == report, "AUDIT.md does not match the compiled library")
    print(f"Lean reports only allowed kernel axioms for all {len(names)} targets.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, csv.Error) as error:
        sys.exit(f"Audit failed: {error}")
