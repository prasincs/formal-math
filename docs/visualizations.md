# Visualizations

Self-contained HTML pages in [`visualizations/`](visualizations/). GitHub shows their source, so download one and open it in
a browser. They make no network requests: the data is embedded and the fonts fall back to the system's. Both follow the
light/dark setting of the system.

## [`bridge-profile.html`](visualizations/bridge-profile.html)

Where the 40 s of checking `orbit-closure/Bridge.lean` go:
- by kind of work;
- by position in the file;
- by declaration;
- inside the slowest proof, `MS.conj`, on a timeline;
- why the profile is taken synchronously.

The timeline puts each source line's bar at the moment Lean ran it. The code's indentation is the nesting.
- **Orange slices** are instance searches, placed at the times they ran.
- **Folding** a block shows its total.
- **Clicking** a line lists the steps Lean ran for it (macro expansion, and further tactics on the same line) and the
  slowest instance-search goals.
- **Double-clicking** a line, or pressing `z` on it, zooms the time axis to that line.

| Section | Source |
|---|---|
| categories, file positions, declarations | `python3 tools/lean_profile.py orbit-closure Bridge.lean --json OUT` |
| asynchronous comparison | the same with `--async` |
| timeline of `MS.conj` | `python3 tools/lean_timeline.py orbit-closure Bridge.lean MS.conj --out OUT` |

Each section is one run on a 4-core VM. `MS.conj` took 9.1 s in the profile run and 12.0 s in the timeline run. Runs vary
that much there, so compare times within a section, not across sections.

To refresh the page:
1. Run the commands above.
2. Replace the `DATA` object in the page's script with the `rows` and `totals` from `lean_profile.py` (keys shortened as in
   the page).
3. Replace the `G` object with the output of `lean_timeline.py`.

## [`even-sum.html`](visualizations/even-sum.html)

A ten-line Lean program, step by step:
- the goal state before and after each tactic;
- the proof term the kernel receives, as printed by default and with `pp.explicit`;
- three tampered copies.

The program is the worked example of [alphaXiv's Lean guide](https://www.alphaxiv.org/guides/lean). The page compares each stage of that guide's
pipeline with what this repository does at the same stage.

Sources are in [`visualizations/even-sum/`](visualizations/even-sum/), on Lean 4.33.1 (`lean FILE.lean` runs each one):

| File | What it shows |
|---|---|
| `EvenSum.lean` | the program |
| `Trace.lean` | adds `trace_state` before each tactic, and prints the term (default and explicit) and its axioms |
| `BadProof.lean` | a wrong witness: rejected |
| `BadStatement.lean` | a false claim: rejected |
| `BadDefinition.lean` | a definition that makes every number even: **accepted**. The kernel checks proofs, not whether a definition means what its name says. |
