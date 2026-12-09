# Layout of a project

    <project>/
      README.md            the statement in words and in Lean, what is ours and what is not, related work with dates, limits
      <Name>Statement.lean definitions and the statement as a `Prop`; imports Mathlib only
      ...                  the proof
      <Name>Main.lean      the theorem, and `#print axioms`
      <Name>Challenge.lean the statement with `sorry`; nothing imports it
      comparator.json      for leanprover/comparator
      lakefile.toml, lake-manifest.json, lean-toolchain   exact pins
      NOTICE               copied and used work, with licenses
      PROCESS.md           who and what wrote it, time line, mistakes, what was not done
      verify/              nanoda.json (theorem, definitions to print, controls), logs, SHA256SUMS

Module names carry the project's prefix, so that a project can depend on another repository with modules called `Statement` or `Challenge`.

# Before a project is listed

1. A search for earlier work, before the proof if possible; what was searched and when goes into the README.
2. `lake build` from a clean copy with no network after the pinned dependencies are in place; no `sorry` outside the challenge file; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`.
3. A second kernel: `tools/nanoda_check.py`, with controls that change what is claimed. All must be rejected.
4. Sources from elsewhere are scanned for code that runs during a build before they are built, and are built in a container without network.
5. The README says what the result rests on. A theorem that depends on an unreviewed proof says so in its first paragraph.

# When a file is slow

[profiling.md](profiling.md): per-declaration times with `tools/lean_profile.py`, a proof's lines on a timeline with
`tools/lean_timeline.py`, native profiles with `tools/lean_perf.py`, and
native evaluation of kernel-oriented definitions with `tools/lean_twin.py`.

# A dependency that takes long to build

[dep-cache.md](dep-cache.md): `tools/dep_cache.py` restores its build outputs from a hash-pinned archive. For development only:
item 2 of "Before a project is listed" is still a build from source.

# CI: build failures shown on the line

`.github/workflows/lean.yml` builds each project a pull request touches (all of them on `main`) and runs the build through
`tools/lean_annotate.py`:

    python3 tools/lean_annotate.py --project <project> --sorry-error -- lake build

- **Inline annotations.** Each Lean error and warning becomes an annotation on its line in the pull request, with the whole
  message: goals and the expected and found types.
- **`--sorry-error`.** A `sorry` in a default target fails the build. The challenge files, which hold the statements with
  `sorry`, are not default targets.
- **Job summary.** Lists every diagnostic. GitHub itself shows at most 10 error and 10 warning annotations per step; the
  tool annotates errors first.

**Compared with public options.**
- `leanprover/lean-action` runs `lake build` and, on failure, emits one `::error::` with no file or line.
- `liskin/gh-problem-matcher-wrap` registers regex problem matchers but has none for Lean.
- A regex matcher cannot collect Lean's multi-line messages: its patterns must match consecutive lines of a fixed shape.

`lean_annotate.py` parses Lake's output instead. A diagnostic is `error: <file>:<line>:<col>: ...` followed by every line up to
the next line Lake writes.

**Security.** The raw log is printed with workflow commands disabled, between `::stop-commands::<random token>` and
`::<token>::`. Otherwise a file in the build could print a line starting with `::` (with `#eval`, or in a message that spans
lines), and the runner would execute it as a workflow command. Messages and file names in the annotations are escaped as the
workflow-command format requires.
