# riscv: the RISC-V reference backend of the axiom framework

The RISC-V instance of the `Backend` record of `Alpha.Arch` for bedrock2 source cores, through the pinned bedrock2 compiler. It is the reference implementation and proof of concept of a backend, not the framework's required or only target. Its root statement (`lib/RiscvRoot.v`): for every application whose compiled program meets four computed conditions, the Backend of the application's word core exists and realization holds at it. `expected-scope.txt` is the sentence of the scope; `lib/Reference.v` and `lib/Table.v` carry the claim and the per-application table.

## Layout

| path | what |
| --- | --- |
| `dune-project`, `dune` | stock dune 3.24, rocq 0.14; the flags of every library |
| `framework.pin` | the framework release this backend builds against: the sha256 of the release's `manifest.json` |
| `image.pin` | this backend's image: the digest of the release's image with the bedrock2, riscv-coq and coqutil closure added as one layer and nothing else; the owner reviews it with the trusted base, since the layer is the libraries the backend trusts |
| `BUILD-IMAGE.md` | what the backend's image is, how `image.pin` is made and checked, and what its publication waits on |
| `image/add-layer.py` | how the image is made: the release's image plus one layer of another image, through `docker save` and `docker load` |
| `lib/` | the library `Alpha.BackendRiscv` (the printers `AssumptionsPrint.v`, `AcceptPrint.v` are rules, not modules) |
| `lib/TrustedBase.v` | the trusted base in one file: the two extensionality axioms, the bedrock2/riscv-coq libraries, the reading of the ISA, the processor |
| `expected-scope.txt`, `expected-accept.txt` | what the assumptions check and the acceptance check compare against |
| `check` | the four checks, one command |

## Running the check on your machine

You need Docker, the GitHub CLI (`gh`) and read access to the private repository `zitrono/project-axiom-team` (where the framework releases are published) and to the private images `ghcr.io/zitrono/axiom-build` and `ghcr.io/zitrono/axiom-backend-riscv`. From the root of a clone of this repository:

```bash
pin=$(tr -d ' \t\r\n' < riscv/framework.pin)
tag="fw-$(printf %s "$pin" | cut -c8-23)"
mkdir -p "$HOME/axiom-releases/$tag"
gh release download "$tag" --repo zitrono/project-axiom-team --dir "$HOME/axiom-releases/$tag"
gh auth token | docker login ghcr.io -u "$(gh api user -q .login)" --password-stdin
image=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["image"])' "$HOME/axiom-releases/$tag/manifest.json")
backend=$(tr -d ' \t\r\n' < riscv/image.pin)
docker pull "ghcr.io/zitrono/axiom-build@$image"
docker pull "ghcr.io/zitrono/axiom-backend-riscv@$backend"
FRAMEWORK_RELEASES="$HOME/axiom-releases" \
AXIOM_RELEASE_IMAGE_REF="ghcr.io/zitrono/axiom-build@$image" \
AXIOM_IMAGE_REF="ghcr.io/zitrono/axiom-backend-riscv@$backend" \
./riscv/check
```

The release's tag is `fw-` and the first 16 hex digits of the pin. `./check` finds the release in `FRAMEWORK_RELEASES` by the digest of its `manifest.json`, so the directory name does not matter. The docker login needs a token with `read:packages`. These are the same steps as the hosted check (`.github/workflows/check.yml`).

## The four checks

`./check` runs `dune build @verify` in this backend's image (`image.pin`), after comparing by docker's own record of the layers that the image is the release's image with layers added, with the release's compiled form on `ROCQPATH`. It stops at the first red.

| check | what | where its result shows |
| --- | --- | --- |
| 1 build | the theory compiles | exit code; `_build/default/lib/*.vo` |
| 2 rocqchk | each module of the library, once (`-norec`) | `_build/default/lib/rocqchk.out` |
| 3 assumptions | `Print Assumptions` of the instance side equals the print of `TrustedBase.libraryAxioms`; the scope sentence equals `expected-scope.txt` | `_build/default/lib/assumptions_backend.out`, `allowance_backend.out`, `scope_backend.out` |
| 4 acceptance | the acceptance print over the applications of the release's list equals `expected-accept.txt` | `_build/default/lib/app_accept.out` |

## The pin

`framework.pin` is one line, `sha256:<hex>`. `check` finds the release whose manifest has that digest (`FRAMEWORK_RELEASES`, default `/mnt/nvme/gc-dev/releases/framework`), compares the compiled tar with the digest the manifest names, unpacks it into `.framework/compiled` and starts the backend's image. The image must be the one `image.pin` names, and its `RootFS.Layers` must begin with exactly the layers of the image the manifest names and have more; otherwise `./check` stops (exit 2) before any build. To move to another release, change the line. Rocq itself refuses a library compiled against another release ("inconsistent assumptions").

## Notes

- The assumptions and acceptance printers depend on every `.vo` of the theory and on `framework.pin` (`(glob_files *.vo)`), where the framework repository's patched dune keys them on the import closure of the printer (`rocq_closure_of`). Stock dune has no such dependency; the coarser key reruns the printers when any module of the library changes, about 25 s.
- The library keeps the logical name `Alpha.BackendRiscv` of its place in the framework repository.
