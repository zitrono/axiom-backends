# riscv: the RISC-V reference backend of the jabr framework

The RISC-V instance of the `Backend` record of `Alpha.Arch` for bedrock2 source cores, through the pinned bedrock2 compiler. It is the reference implementation and proof of concept of a backend, not the framework's required or only target. Its root statement (`lib/RiscvRoot.v`): for every application whose compiled program meets four computed conditions, the Backend of the application's word core exists and realization holds at it. `expected-scope.txt` is the sentence of the scope; `lib/Reference.v` and `lib/Table.v` carry the claim and the per-application table.

## Layout

| path | what |
| --- | --- |
| `dune-project`, `dune` | stock dune 3.24, rocq 0.14; the flags of every library |
| `framework.pin` | the framework release this backend builds against: the sha256 of the release's `manifest.json` |
| `image.pin` | this backend's own image: the digests of the multi-architecture index and of its amd64 and arm64 images. Each is the consumer image of its architecture with one layer added (the bedrock2, riscv-coq and coqutil closure, and the Stdlib extras); the owner reviews it with the trusted base, since the layer is the libraries the backend trusts |
| `BUILD-IMAGE.md` | what the backend's image is, the format of `image.pin`, how the image is made and checked |
| `image/add-layer.py` | how the image is made: the consumer image plus one layer of another image, through `docker save` and `docker load` |
| `lib/` | the library `Alpha.BackendRiscv` (the printers `AssumptionsPrint.v`, `AcceptPrint.v` are rules, not modules) |
| `lib/TrustedBase.v` | the trusted base in one file: the two extensionality axioms, the bedrock2/riscv-coq libraries, the reading of the ISA, the processor |
| `expected-scope.txt`, `expected-accept.txt` | what the assumptions check and the acceptance check compare against |
| `check` | the four checks, one command |

## Running the check on your machine

The check runs on Arm (Apple silicon, Linux arm64) and on x86 alike. It picks the architecture of your Docker (`amd64` or `arm64`) and uses the images and the compiled framework of that architecture. A library compiled on one architecture does not load on the other, which is why each architecture has its own images and its own compiled tar.

You need:

- Docker (any recent version; Docker Desktop on a Mac), Python 3 and the GitHub CLI (`gh`), logged in;
- read access to the private repository `zitrono/jabr-team`, where the framework releases are published;
- read access to the private images `ghcr.io/zitrono/jabr-consumer` and `ghcr.io/zitrono/jabr-backend-riscv`. The docker login uses a token with `read:packages`; `gh auth login -s read:packages` gives your `gh` token that scope.

From the root of a clone of this repository, the same sequence works on either architecture:

```bash
case "$(docker info --format '{{.Architecture}}')" in x86_64|amd64) arch=amd64 ;; *) arch=arm64 ;; esac
pin=$(tr -d ' \t\r\n' < riscv/framework.pin)
tag="fw-$(printf %s "$pin" | cut -c8-23)"
mkdir -p "$HOME/jabr-releases/$tag"
gh release download "$tag" --repo zitrono/jabr-team --dir "$HOME/jabr-releases/$tag"
gh auth token | docker login ghcr.io -u "$(gh api user -q .login)" --password-stdin
consumer=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["consumer"]["images"][sys.argv[2]])' "$HOME/jabr-releases/$tag/manifest.json" "$arch")
backend=$(awk -v a="$arch" '$1==a {print $2}' riscv/image.pin)
docker pull "ghcr.io/zitrono/jabr-consumer@$consumer"
docker pull "ghcr.io/zitrono/jabr-backend-riscv@$backend"
FRAMEWORK_RELEASES="$HOME/jabr-releases" \
JABR_CONSUMER_IMAGE_REF="ghcr.io/zitrono/jabr-consumer@$consumer" \
JABR_IMAGE_REF="ghcr.io/zitrono/jabr-backend-riscv@$backend" \
./riscv/check
```

The release's tag is `fw-` and the first 16 hex digits of the pin. `./check` finds the release in `FRAMEWORK_RELEASES` by the digest of its `manifest.json`, so the directory name does not matter. The two images are pulled by the digest of the image of your architecture, not by the index digest. The run takes about 35 seconds after the pulls. The hosted check (`.github/workflows/check.yml`) does the same on `ubuntu-latest`, which is amd64.

## The four checks

`./check` runs `dune build @verify` in this backend's image for your architecture (`image.pin`), after comparing by docker's own record of the layers that the image is the release's consumer image for that architecture with a layer added, with the release's compiled form for that architecture (`framework-compiled-ARCH.tar`) on `ROCQPATH`. It stops at the first red.

| check | what | where its result shows |
| --- | --- | --- |
| 1 build | the theory compiles | exit code; `_build/default/lib/*.vo` |
| 2 rocqchk | each module of the library, once (`-norec`) | `_build/default/lib/rocqchk.out` |
| 3 assumptions | `Print Assumptions` of the instance side equals the print of `TrustedBase.libraryAxioms`; the scope sentence equals `expected-scope.txt` | `_build/default/lib/assumptions_backend.out`, `allowance_backend.out`, `scope_backend.out` |
| 4 acceptance | the acceptance print over the applications of the release's list equals `expected-accept.txt` | `_build/default/lib/app_accept.out` |

## The two pins

The backend meets a framework release through two files.

- `framework.pin` is one line, `sha256:<hex>`: the digest of the release's `manifest.json`. The manifest names, for each architecture, the consumer image (`consumer.images.ARCH`) and the compiled framework (`artefacts."compiled-ARCH"`, the file `framework-compiled-ARCH.tar` and its sha256). To move to another release, change the line.
- `image.pin` pins the backend's own image: three lines `index`, `amd64` and `arm64`, each with a digest (format in `BUILD-IMAGE.md`). The backend image of an architecture is the consumer image of that architecture plus one layer.

`./check` finds the release whose manifest has the `framework.pin` digest, takes the consumer image digest and the compiled tar for your architecture from it, compares the tar with the sha256 the manifest names, unpacks it into `.framework/compiled` and starts the backend image that `image.pin` names for your architecture. The backend image's `RootFS.Layers` must begin with exactly the layers of the consumer image and have more; otherwise `./check` stops (exit 2) before any build. A manifest of the older form (one image and one `framework-compiled.tar` for all architectures) is refused with a message. Rocq itself refuses a library compiled against another release ("inconsistent assumptions").

## What the backend's layer holds

The consumer image carries Rocq 9.3.0, stock dune and only the 189-object Stdlib profile that the framework needs. The backend's layer adds what the backend needs beyond that: the 212 compiled closure objects (coqutil, bedrock2, riscv-coq, the compiler and bedrock2Examples) under `/out/core-prefix/lib/coq/user-contrib`, and the 35 further Stdlib objects the closure loads, under `/stdlib/theories`.

## Notes

- The assumptions and acceptance printers depend on every `.vo` of the theory and on `framework.pin` (`(glob_files *.vo)`), where the framework repository's patched dune keys them on the import closure of the printer (`rocq_closure_of`). Stock dune has no such dependency; the coarser key reruns the printers when any module of the library changes, about 25 s.
- The library keeps the logical name `Alpha.BackendRiscv` of its place in the framework repository.
