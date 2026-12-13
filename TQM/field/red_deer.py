"""Descriptive stress test of a hypothetical improvement target in the Red Deer data.

Python 3.10+ standard library. Reads only the pinned original workbook. Does not
infer which sites received repairs or estimate the causal effect of the program.
"""

import argparse
from collections import Counter, defaultdict
from decimal import Decimal
import hashlib
import io
from pathlib import Path
import re
from xml.etree import ElementTree
import zipfile

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parents[1] / "output" / "tqm" / "RedDeer-5617292.xlsx"
SHA256 = "43e030b1445c6326ca01ad300bb028468354a235ce53fddb37560aa03a395680"
FIRST, LAST = "Survey 1", "Survey 5"
ARMS = ("Control", "Annual", "Bi-Annual", "Tri-Annual")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def workbook(path):
    """A small, version-specific XLSX reader. No formulas, code or macros run."""
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA256,
            "Expected the original XLSX for Dataverse file 5617292. Check README.md.")
    with zipfile.ZipFile(io.BytesIO(raw)) as book:
        def xml(name):
            return ElementTree.fromstring(book.read(f"xl/{name}.xml"))

        strings = ["".join(s.itertext()) for s in xml("sharedStrings")]
        tables = {}
        for number, sheet in enumerate(xml("workbook").find("{*}sheets"), 1):
            name = sheet.get("name")
            if name not in {"Site_Emissions", "Component_Emissions", "Repaired_Analysis"}:
                continue
            # In this workbook sheet order coincides with worksheet filenames.
            rows = []
            for row in xml(f"worksheets/sheet{number}").findall(".//{*}row"):
                cells = {}
                for cell in row.findall("{*}c"):
                    value = cell.findtext("{*}v", "")
                    key = re.sub("[0-9]", "", cell.get("r"))
                    cells[key] = strings[int(value)] if cell.get("t") == "s" else value
                rows.append(cells)
            headers = rows[0]
            tables[name] = [{headers[k]: v for k, v in row.items()} for row in rows[1:]]
    return tables


def fraction(num, den):
    return f"{num}/{den} ({100 * num / den:.1f}%)" if den else "undefined"


def analyze(tables):
    sites = {}
    groups = {}
    components = defaultdict(Decimal)
    mass = defaultdict(Decimal)
    count = Counter()
    extra_sites = set()
    for row in tables["Site_Emissions"]:
        site, arm = row["Site"], row["Treatment.Group"]
        key = (site, row["Survey"])
        require(key not in sites, f"Repeated site-survey {key}")
        require(arm in ARMS and groups.setdefault(site, arm) == arm, f"Arm conflict {site}")
        sites[key] = row
    roster = set(groups)
    require(all((i, FIRST) in sites and (i, LAST) in sites for i in roster),
            "A site lacks a measured endpoint. Never fill missing surveys with zero.")
    for row in tables["Component_Emissions"]:
        site, arm = row["Site"], row["Treatment.Group"]
        key = (site, row["Survey"])
        require(arm in ARMS and groups.setdefault(site, arm) == arm, f"Arm conflict {site}")
        if key in sites:
            require(all(row[k] == sites[key][k] for k in ("Operator", "Site.Type")),
                    f"Component metadata mismatch at {key}")
        else:
            require(site not in roster and row["Site.Type"] == "Large Facility w/ Gathering System",
                    f"Unexpected unmatched component at {key}")
            extra_sites.add(site)
        amount = Decimal(row["Emission (kg/d)"])
        require(amount > 0 and row["Vent/Leak"] in ("Vent", "Leak"),
                f"Invalid component at {key}")
        components[key] += amount
        if row["Vent/Leak"] == "Leak":
            mass[key] += amount
            count[key] += 1

    # Use all components only for this cross-check. Vents stay out of both KPIs.
    for key, row in sites.items():
        require(abs(components[key] - Decimal(row["Emissions (kg/d)"])) < Decimal("0.000001"),
                f"Component sum disagrees with the published site total at {key}")

    def hits(ids, measure, reduction=50):
        return {i for i in ids if measure[i, FIRST] > 0
                and 100 * measure[i, LAST] <= (100 - reduction) * measure[i, FIRST]}

    def baseline(ids):
        return {i for i in ids if mass[i, FIRST] > 0}

    def score(ids, measure=mass):
        return fraction(len(hits(ids, measure)), len(baseline(ids)))

    lines = [
        "# Red Deer descriptive check",
        "",
        "Surveys 1 and 5, using sites present in both rounds of the site table.",
        "The hypothetical target is a drop of at least 50%. Each site counts once.",
        "The two target columns use only sites with positive baseline leak mass.",
        "",
        "| Survey group | Sites | Leak kg/day target | Leak row count target | Both targets | Zero to positive mass among baseline zeros |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for arm in ARMS:
        ids = {i for i in roster if groups[i] == arm}
        pos = baseline(ids)
        zeros = ids - pos
        both = hits(ids, mass) & hits(ids, count)
        new = sum(mass[i, LAST] > 0 for i in zeros)
        lines.append(f"| {arm} | {len(ids)} | {score(ids)} | {score(ids, count)} | "
                     f"{fraction(len(both), len(pos))} | {fraction(new, len(zeros))} |")

    control = {i for i in roster if groups[i] == "Control"}
    start = baseline(control)
    detected = {i for i in start if mass[i, LAST] > 0}
    without = start - detected
    vent_only = sum(components[i, LAST] > 0 for i in without)
    added = {i for i in extra_sites if groups[i] == "Control"}
    require(added == {"106"} and all(count["106", t] > 0 for t in (FIRST, LAST)),
            "Unexpected large-facility sensitivity cohort")
    repairs = {r["Site"] for r in tables["Repaired_Analysis"] if r["Treatment.Group"] == "Control"}
    require(control - repairs == {"104"} and repairs <= control, "Repair roster changed")
    lines += [
        "",
        "## Sensitivity of the control-site result",
        "",
        "| Rule for detected leak kg/day | Sites meeting target |",
        "|---|---:|",
        f"| Primary, positive at baseline | {score(start)} |",
        f"| Require a leak row in both rounds | {score(detected)} |",
        f"| Keep baseline denominator but withhold credit for no follow-up leak row | "
        f"{fraction(len(hits(detected, mass)), len(start))} |",
        f"| Include the additional large facility 106 | {score(control | added)} |",
        f"| Restrict to controls also in the repair analysis table | {score(repairs)} |",
        f"| Change the reduction target to 25% | {fraction(len(hits(start, mass, 25)), len(start))} |",
        f"| Change the reduction target to 75% | {fraction(len(hits(start, mass, 75)), len(start))} |",
        "",
        f"Among {len(without)} baseline-positive controls with no leak row at follow-up, "
        f"{vent_only} had only vents and {len(without) - vent_only} had zero total site emissions recorded.",
        f"Of the {len(hits(start, mass))} controls meeting the mass target, "
        f"{len(hits(start, mass) - hits(start, count))} missed the count target.",
        f"Site 88 moved from {mass['88', FIRST]:.2f} to {mass['88', LAST]:.2f} kg/day "
        f"and from {count['88', FIRST]} to {count['88', LAST]} leak rows.",
        "",
        f"The script reconciled {len(sites)} site-survey totals for {len(roster)} sites. "
        f"Component-only large facilities were {', '.join(sorted(extra_sites, key=int))}.",
        "The comparison describes the records and cannot establish which action caused a change.",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", nargs="?", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true", help="Compare with the included report")
    args = parser.parse_args()
    report = analyze(workbook(args.workbook))
    if args.check:
        require(report == (HERE / "results.md").read_text(encoding="utf-8"), "Report mismatch")
        print("Verified results.md against the pinned original workbook.")
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
