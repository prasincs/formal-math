"""The pages in docs/visualizations: their embedded data is consistent, they make no network requests, they render in a
headless browser, and the claims of even-sum.html about its Lean sources hold.

The browser test needs Chrome or Chromium (CHROME, or `google-chrome` / `chromium` on PATH) and the Lean test needs elan;
locally each is skipped without them, in CI (CI=true) a missing one is a failure.
"""
import json
import os
import pathlib
import re
import shutil
import subprocess
import unittest

DOCS = pathlib.Path(__file__).resolve().parents[2] / "docs" / "visualizations"
IN_CI = os.environ.get("CI") == "true"


def need(tool, path):
    if path:
        return path
    if IN_CI:
        raise AssertionError(f"{tool} is required in CI")
    raise unittest.SkipTest(f"no {tool}")


def embedded(page, name):
    m = re.search(rf"^const {name} = (\{{.*?\}});$", (DOCS / page).read_text(), re.M | re.S)
    return json.loads(m[1])


def render(page):
    chrome = need("Chrome", os.environ.get("CHROME") or shutil.which("google-chrome") or shutil.which("chromium"))
    r = subprocess.run([chrome, "--headless=new", "--no-sandbox", "--disable-gpu", "--virtual-time-budget=5000", "--dump-dom",
                        (DOCS / page).as_uri()], capture_output=True, text=True, timeout=120)
    return r.stdout


class Pages(unittest.TestCase):
    def test_no_network_requests(self):
        for page in ("bridge-profile.html", "even-sum.html"):
            html = (DOCS / page).read_text()
            self.assertIsNone(re.search(r"<(script|link|img|iframe)\b[^>]*\b(src|href)=\"(https?:)?//", html), page)
            self.assertNotIn("fetch(", html, page)

    def test_declaration_rows_are_distinct(self):
        rows = embedded("bridge-profile.html", "DATA")["rows"]
        self.assertEqual(len({(r["l"], r["e"]) for r in rows}), len(rows))  # one row per command
        self.assertIn(f">{len(rows)}<", (DOCS / "bridge-profile.html").read_text())  # the tile counts them
        self.assertIn(f"All {len(rows)}<", (DOCS / "bridge-profile.html").read_text())

    def test_published_figures_match_the_data(self):
        rows = embedded("bridge-profile.html", "DATA")["rows"]
        total = sum(r["ms"] for r in rows)
        top3 = sum(sorted((r["ms"] for r in rows), reverse=True)[:3])
        span = sum(r["ms"] for r in rows if 180 <= r["l"] <= 560)
        page, prof = (DOCS / "bridge-profile.html").read_text(), (DOCS.parent / "profiling.md").read_text()
        self.assertIn(f"summing to {total / 1000:.1f} s", page)
        self.assertIn(f"{total:10.1f}", prof)  # the worked example's sum line
        self.assertIn(f"take {round(top3 / total * 100)}% of the commands' time", prof)
        self.assertIn(f"({round(span / total * 100)}%) is in commands that start between lines 180 and 560", page)

    def test_chart_labels_fit(self):
        page = (DOCS / "bridge-profile.html").read_text()
        labels = re.findall(r'^\s*\["([^"]+)", \d+, \d+\],$', page, re.M)  # the asynchronous chart's rows
        self.assertTrue(labels)
        self.assertLessEqual(max(map(len, labels)), 32, labels)  # longer ones run off the left edge at 400 px

    def test_timeline_data_is_consistent(self):
        G = embedded("bridge-profile.html", "G")
        rows = [r for r in G["rows"] if "t" in r]
        by_line = {r["n"]: r for r in rows}
        self.assertGreater(len(rows), 50)
        inside = lambda a, b: b[0] - 0.1 <= a[0] <= a[1] <= b[1] + 0.1  # one decimal of rounding
        self.assertTrue(G["header"][1] <= G["value"][0] and G["value"][1] <= G["total"])
        for r in rows:
            for iv in r["kids"] + r["tc"] + [e["t"] for e in r["exp"]]:
                self.assertTrue(inside(iv, r["t"]), (r["n"], iv, r["t"]))
            if r["parent_line"] is not None:
                parent = by_line[r["parent_line"]]
                self.assertLess(parent["n"], r["n"])
                self.assertTrue(inside(r["t"], parent["t"]), (r["n"], parent["n"]))
        starts = [r["t"][0] for r in rows]
        self.assertEqual(starts, sorted(starts))  # synchronous elaboration: source order is time order

    def test_bridge_profile_renders(self):
        dom = render("bridge-profile.html")
        self.assertGreater(dom.count('class="ln'), 100)  # the timeline's rows
        self.assertGreaterEqual(len(re.findall(r'<svg id="async".*?</svg>', dom, re.S)[0].split("<circle")), 7)  # drawn last

    def test_even_sum_renders(self):
        dom = render("even-sum.html")
        self.assertIn("tactic 1 of 4", dom)
        self.assertGreaterEqual(dom.count('class="col-h"'), 4)  # the stages table, filled last


class EvenSumSources(unittest.TestCase):
    """What even-sum.html says about its sources: the program checks, two tampered copies fail, the bad definition passes."""
    def test_claims(self):
        need("elan", shutil.which("lean"))
        src = DOCS / "even-sum"
        expect = {"EvenSum.lean": 0, "Trace.lean": 0, "BadDefinition.lean": 0, "BadProof.lean": 1, "BadStatement.lean": 1}
        for f, rc in expect.items():
            r = subprocess.run(["lean", f], cwd=src, capture_output=True, text=True, timeout=600)
            self.assertEqual(r.returncode != 0, bool(rc), f + "\n" + r.stdout[-500:])
        out = subprocess.run(["lean", "Trace.lean"], cwd=src, capture_output=True, text=True).stdout
        self.assertIn("'even_add' does not depend on any axioms", out)  # the page says "no axioms"


if __name__ == "__main__":
    unittest.main()
