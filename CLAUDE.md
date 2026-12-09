# Working in this repository

- **Every new feature ships with a test that runs in CI.** That covers a tool, a tool option, a workflow step, and a
  generated page in `docs/`.
  - Where the real dependency can't run in CI (a kernel binary, a cloud service, a release upload), the test uses a fake
    in its place, as `tools/tests/test_nanoda_check.py` does with nanoda.
  - A test may skip locally when a tool is missing, but must fail when `CI=true` (see `need()` in
    `tools/tests/test_docs.py`).
  - CI must actually run the test: check the `paths:` filter of the workflow that runs it (`.github/workflows/tools.yml`
    for `tools/` and `docs/visualizations/`).
- **Tests run with** `python3 -m unittest discover -s tools/tests -v`. They need elan; the fixtures pin their own toolchain.
- **Tools stay generic.** No references to other projects, private paths or people. Python standard library only.
- **Claims in docs are measured.** A number in a README or doc comes from a run whose command is given next to it.
