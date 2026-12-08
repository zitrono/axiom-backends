# The backend's image (riscv)

`image.pin` holds one line, `sha256:<64 hex>`: the digest of this backend's own build image. It stands beside the trusted base (`lib/TrustedBase.v`) under the owner's review (`.github/CODEOWNERS`), because the one layer the image adds to the framework's is the libraries the backend trusts.

## What the image is

The framework release's image with one layer added and nothing else. The release's manifest (`manifest.json`, field `image`) names that first image; the layers below are its layers, unchanged.

| | digest |
| --- | --- |
| release image (release `ef976a66f`, 33 layers) | `sha256:7a45f2baa81046deb52ece9a497141417a153f19d391dc353e5dc15cd5908d77` |
| backend image (`image.pin`, 34 layers) | `sha256:4bb0e7014ccdd1cec69226b70b7e26d13d83df300304830b744e0fe3f5a7cdbd` |

The added layer holds the compiled closure of the pins bedrock2 757f17c608, coqutil 4c399b76 and riscv-coq 45dc8dfc: 212 `.vo` (with their `.v`) under `/out/core-prefix/lib/coq/user-contrib/{coqutil,bedrock2,riscv,compiler,bedrock2Examples}`, and the 35 Stdlib objects the closure loads under `/stdlib/theories` with their list at `/stdlib/extra-objects.txt`. Its diff id is `sha256:72c8b30c73c86b4bd2cd59e4d84c09f10663e45df5dbb3fc4abf1733f6c60fc7`.

## How `image.pin` is made

`image/add-layer.py BASE FROM DIFF_ID TAG` makes the image through `docker save` and `docker load`: it takes the release image BASE, appends the layer with the given diff id from the local image FROM, and loads the result under TAG. It prints the new image's digest, which is the manifest digest and the id docker shows; that digest is written to `image.pin`. Nothing is rebuilt: the layer's bytes are those of the image it comes from.

For this image: BASE `sha256:7a45f2ba…` (the framework's image of release `ef976a66f`), FROM `sha256:dbec5104941ca252ee36a0db643053fd61f50163d224ecb26942f8262e1f6156` (the earlier framework image, where the closure layer was one layer; it is the 33rd of its 34), DIFF_ID as above, TAG `graph-code/axiom-backend-riscv:closure-20261208`. Over the old image's listing, the sha256 of the sorted per-file sha256 of the whole file system, and of the rocq installation without the closure directories, are identical for the backend image and the old image (59c9a2d0…, f4891bd3…). When the old image is no longer on the machine, the layer is rebuilt from the kept closure by `scripts/dune-patch/closure-layer.sh` of the framework repository, which is a new layer and a new digest, and the owner reviews the new `image.pin`.

A new framework release on a new image needs a new backend image on that image, and a new `image.pin` with it.

## How it is checked

`./check` reads `image.pin` and, before any build, asks docker for `RootFS.Layers` of the backend image and of the release's image (the one the manifest names). It starts the build only when

1. the backend image's id is the digest `image.pin` names, and the release image's id is the digest the manifest names;
2. the layers of the backend image begin with exactly the layers of the release image, and there are more.

Anything else stops the check with exit 2 and the reason: an image that docker does not have, one with other layers, one with the same layers (nothing added), one that is the release's image itself. Checked on this backend with the earlier framework image (34 layers, a different 33rd), with the release image, with another 33-layer image and with an unknown digest: each refused. The comparison is docker's own record and is not taken on trust. Rocq's refusal of a library compiled against another release ("inconsistent assumptions") stays as the second line.

With `AXIOM_IMAGE_REF` and `AXIOM_RELEASE_IMAGE_REF` the two images are named by registry references that end in `@<digest>`; the hosted workflow sets them to `ghcr.io/zitrono/axiom-backend-riscv@sha256:…` and `ghcr.io/zitrono/axiom-build@sha256:…`.

## Where the image is, and what waits

The backend image exists on the machine that built it only. Publishing it is `docker tag` to `ghcr.io/zitrono/axiom-backend-riscv:<first 12 hex of the digest>` and `docker push`, and the registry must report the same manifest digest. **The push waits on the owner's token with `write:packages`**; until it is made, the hosted check cannot pull the image and the local `./check` is the only run. The owner's `read:packages` token of the hosted workflow (secret `AXIOM_RELEASES_TOKEN`) reads the package once it exists.
