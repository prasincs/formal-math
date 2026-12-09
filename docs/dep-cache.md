# Caching a dependency's build

Mathlib publishes its build outputs (`lake exe cache get`); a dependency that is not on Mathlib's cache is built from source on
every fresh checkout. For `orbit-closure` that is `vp-vnp`: 321 modules, about 40 CPU-minutes (Mathlib from source would be about
510). `tools/dep_cache.py` packs such a dependency's outputs into one archive and restores them, pinned by SHA-256.

    python3 tools/dep_cache.py pack    <project> <package> <out>.tgz
    python3 tools/dep_cache.py restore <project> <package> [<archive> | <https url>] [--sha256 HEX] [--check <target> ...]

`restore` without an archive reads `<project>/dep-cache.json`:

    {"vp-vnp": {"url": "https://github.com/<owner>/<repo>/releases/download/<tag>/vp-vnp.tgz", "sha256": "<64 hex>"}}

## The project's own modules: Lake's artifact cache

`dep_cache.py` is for a dependency under `.lake/packages`. For the project's own modules, Lake (here 4.33.1) has a content-addressed cache of its own:

    LAKE_CACHE_DIR=<dir> LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build

- **How it works.** Outputs are stored under `<dir>` by content hash and looked up by Lake's hash of a module's inputs. The
  path is not one of those inputs: the test below finds the outputs again from a copy at another path.
- **What `tools/tests/test_lake_cache.py` checks** on every CI run, using the fixtures' toolchain:
  - a copy of the same sources at another path compiles nothing, and `lake env lean` can import its modules;
  - a module edited to be false (a kernel-decided `= true` flipped to `= false`) is rejected, although its good output is
    cached;
  - reverting it compiles nothing;
  - a one-line edit rebuilds only that module and the module importing it.
- **`LAKE_RESTORE_ARTIFACTS=true` is needed to use the modules.** Without it, Lake considers the project built but writes
  only `.ilean` and trace files into `.lake/build`, so `lake env lean` cannot import the modules.
- **Scope.** It covers the root package's modules; `dep_cache.py` covers a dependency's. To test that a falsified module is
  rejected, make that module itself fail: changing a statement can leave it provable, so that only an importer fails.
- **Trust.** The same caveat as below applies: restored outputs are trusted, not re-checked by the kernel.

## What is in the archive

Lake considers a module up to date when its outputs and their `.trace` and `.hash` files are present: `lib/**` (`.olean`,
`.ilean`) and `ir/*.c` with `ir/*.c.hash`. With `lib/` alone, Lake wanted to rebuild 27 of vp-vnp's modules. The `ir/*.setup.json`
files are not needed: they are 2 GB of the 2.2 GB build folder and hold the absolute paths of the machine that built them. The
archive for vp-vnp is 97 MB. Outputs are named by content hash in the `.trace` files, so the archive restores at another path; the
`dep-cache` workflow checks this by moving the project before restoring.

## What `restore` refuses

- an archive whose SHA-256 differs from the pin, before anything is extracted;
- an archive built for another revision of the package (from `lake-manifest.json`) or another toolchain;
- any member that is not a regular file or directory under `lib/` or `ir/`, including absolute paths, `..`, symlinks and hard
  links;
- a package build folder that is not empty;
- URLs other than `https://`.

With `--check TARGET`, it runs `lake build --no-build TARGET`, which fails if Lake would rebuild anything.

## Trust

Lake does not re-check imported `.olean` files with the kernel. A restored archive is trusted as whatever built it: the SHA-256
pin says the archive is the one published, not that its contents are sound. Lake's own hashes are not cryptographic (`lake cache
help put`), so they are no integrity check either. Use the cache to work faster; the build that supports "checked by" is still
the one in [projects.md](projects.md), from source and without network, followed by the second kernel.

## Publishing

`dep-cache-publish` (manual, `workflow_dispatch`) builds the dependency from source, checks the archive as above, and attaches it
to a release named after the project, package, revision and toolchain. The pin goes into `<project>/dep-cache.json` in a reviewed
commit; the workflow never writes it. Only the release step gets the write token; the checkout keeps no credentials, so the
dependency's build cannot use it.
