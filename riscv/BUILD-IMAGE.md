# The backend's image (riscv)

`image.pin` holds this backend's own build image, for both architectures. It stands beside the trusted base (`lib/TrustedBase.v`) under the owner's review (`.github/CODEOWNERS`), because the one layer the image adds to the consumer image is the libraries the backend trusts.

## The format of `image.pin`

Three lines. The first is `index` and a digest. The other two are an architecture, the manifest digest and the config digest of that architecture's backend image, separated by single spaces:

```
index sha256:61b33ad07a7290b52a4a8435383c45442d982b8936f557f4c8ba9d0537b367d7
amd64 sha256:a9141f4493fd2248fcf1fd384615d81f82bcbd8d8cb50a6a0b1be5dbc3ff162a sha256:b8262a7b92b4a32f6e916e39ab45deef63374642376504154b89d60fe009f045
arm64 sha256:2ffb2ffb2822543f667212b10bc652ef379fd0e0649638b08aba9b7aca4afbac sha256:dfe1ceaed5c47607e3843561db3d8eb216339cde8edb4e4210333f397d24ead5
```

- `index` is the digest of the multi-architecture index `ghcr.io/zitrono/jabr-backend-riscv@sha256:61b33ad0…`. Nothing reads it in the check; it is the one name to hand to a person who pulls the image without choosing an architecture.
- The first digest of an architecture's line is the manifest digest of that architecture's image. It is the image id in docker's containerd image store and the digest a pull by `repo@digest` records. The second is the config digest, which is the image id in docker's classic store. Both come from the manifest: `docker buildx imagetools inspect --raw ghcr.io/zitrono/jabr-backend-riscv@<manifest digest>` prints it, and its `config.digest` is the second. `./check` reads the line of the architecture of the machine it runs on.

## What the image is

For each architecture, the backend image is the consumer image of that architecture plus one layer, and nothing else. The consumer images are named by the release's manifest (`manifest.json`, `consumer.images.amd64` and `consumer.images.arm64`) and are published as one index, `ghcr.io/zitrono/jabr-consumer@sha256:aacf7625629c7d3b103733e2ef79a0786db59068375af4e53dced0752a38ed9a`.

| architecture | consumer image (from the manifest) | backend image (`image.pin`) | layers | the added layer (diff id) |
| --- | --- | --- | --- | --- |
| amd64 | `sha256:024a39c2daca0150373578d7d3b64b6b8a88cbe1caa5c7863411fa30db5d1063` | `sha256:a9141f4493fd2248fcf1fd384615d81f82bcbd8d8cb50a6a0b1be5dbc3ff162a` | 8, then 9 | `sha256:5dd5d1dbfbef564da8ebd6b5e90ccb2122c8aac91828ed7e964f045c346b0023` |
| arm64 | `sha256:4d31a5cd6f04e2eb084e8c90b5e728e5d5089ac0847eae12bce5194aa3a3e2c3` | `sha256:2ffb2ffb2822543f667212b10bc652ef379fd0e0649638b08aba9b7aca4afbac` | 8, then 9 | `sha256:13498fe16453a6060ccadfdb5155a009a363c59e6ab06a3e0f611fa6e0fc8048` |

The consumer image holds Rocq 9.3.0 (without the native compiler), stock dune 3.24.2 and the 189-object Stdlib profile that the framework needs, and no closure. The added layer holds the compiled closure of the pinned bedrock2, coqutil and riscv-coq: 212 objects under `/out/core-prefix/lib/coq/user-contrib/{coqutil,bedrock2,riscv,compiler,bedrock2Examples}`, and the 35 Stdlib objects the closure loads beyond the 189 (the "Stdlib extras") under `/stdlib/theories`.

The two architectures have different layers, because a compiled `.vo` of one architecture does not load on the other.

## How the image is made

The consumer and backend images are built from the recipe of the team repository (`zitrono/jabr-team`, `toolchain/`): the backend image is `FROM` the consumer image of the architecture, by digest, with one `COPY` layer for the closure and the Stdlib extras, built on a machine of that architecture. The index joins the two backend images. The digests above are written to `image.pin`.

`image/add-layer.py BASE FROM DIFF_ID TAG` makes an image of the same shape from local images without a rebuild: it takes the consumer image BASE, appends the layer with the given diff id from the local image FROM, and loads the result under TAG. It prints the new image's digest. Nothing is rebuilt: the layer's bytes are those of the image it comes from.

A new framework release on new consumer images needs new backend images on them, and a new `image.pin` with them. The owner reviews each such change of `image.pin`.

## How it is checked

`./check` picks the architecture of the machine (`docker info`), reads that architecture's line of `image.pin` and the consumer image digest of that architecture from the release manifest, and asks docker for `RootFS.Layers` of both images before any build. It starts the build only when

1. each image is the one it is named by, and is an image of this architecture. For the backend image, docker's id of it equals the manifest digest (containerd store) or the config digest (classic store) that `image.pin` names; a pull by the manifest digest (`RepoDigests`) is also accepted. For the consumer image the release manifest names only the manifest digest, so the id equals it or the pull was by it. The check prints which match it used;
2. the layers of the backend image begin with exactly the layers of the consumer image, and there are more.

Anything else stops the check with exit 2 and the reason: an image that docker does not have, one of the other architecture, one with other layers, one with the same layers (nothing added), or the consumer image itself. A manifest without `consumer.images` and `compiled-ARCH` artefacts (the older single-tar form) is refused. The comparison is docker's own record and is not taken on trust. Rocq's refusal of a library compiled against another release ("inconsistent assumptions") stays as the second line.

With `JABR_IMAGE_REF` and `JABR_CONSUMER_IMAGE_REF` the two images are named by registry references that end in `@<digest>` of the architecture's image; the hosted workflow sets them to `ghcr.io/zitrono/jabr-backend-riscv@sha256:…` and `ghcr.io/zitrono/jabr-consumer@sha256:…`.

## Where the images are

Both are published, private, on ghcr.io: `ghcr.io/zitrono/jabr-backend-riscv` (index `sha256:61b33ad0…`) beside `ghcr.io/zitrono/jabr-consumer` (index `sha256:aacf7625…`). The hosted check pulls both by the digest of the amd64 image; to run the check on another machine, Arm or x86, see "Running the check on your machine" in `README.md`.
