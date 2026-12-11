#!/usr/bin/env python3
"""add-layer BASE_IMAGE FROM_IMAGE DIFF_ID TAG: the image BASE_IMAGE with one layer of FROM_IMAGE added on top, and nothing else (item backend-names-its-image).

  BASE_IMAGE   the consumer image of one architecture (the digest the release manifest names in consumer.images), a local image
  FROM_IMAGE   a local image that holds the layer; DIFF_ID is the layer's id in its RootFS.Layers (sha256 of the uncompressed tar)
  TAG          the tag the result is loaded under

The layers of the result are exactly the layers of BASE_IMAGE, then that one layer: `docker image inspect --format '{{json .RootFS.Layers}}'` shows it, and `./check` refuses an image of which that is not so. The layer's bytes are the ones FROM_IMAGE holds (nothing is rebuilt), and its history line is copied. Works through `docker save` and `docker load` (the containerd image store, OCI layout). Prints the new image's digest (the manifest's)."""
import hashlib, json, os, subprocess, sys, tarfile, tempfile

def save(image, into):
    tar = os.path.join(into, 'image.tar')
    subprocess.run(['docker', 'save', '-o', tar, image], check=True)
    root = os.path.join(into, 'oci'); os.makedirs(root)
    with tarfile.open(tar) as t: t.extractall(root, filter='data')
    os.remove(tar)
    idx = json.load(open(root + '/index.json')); md = idx['manifests'][0]['digest'].split(':')[1]
    blob = lambda d: root + '/blobs/sha256/' + d.split(':')[-1]
    m = json.load(open(blob(md))); c = json.load(open(blob(m['config']['digest'])))
    return root, idx, m, c, blob

def main(base, src, diff_id, tag):
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as w:
        os.makedirs(w + '/a'); os.makedirs(w + '/b')
        root, idx, m, c, blob = save(base, w + '/a')
        _, _, sm, sc, sblob = save(src, w + '/b')
        if diff_id not in sc['rootfs']['diff_ids']: sys.exit('add-layer: %s has no layer %s' % (src, diff_id))
        i = sc['rootfs']['diff_ids'].index(diff_id)
        layer = sm['layers'][i]
        non_empty = [h for h in sc['history'] if not h.get('empty_layer')]
        hist = non_empty[i]
        put = lambda obj: (lambda b: (hashlib.sha256(b).hexdigest(), b))(json.dumps(obj, separators=(',', ':')).encode())
        os.link(sblob(layer['digest']), blob(layer['digest'])) if not os.path.exists(blob(layer['digest'])) else None
        if not os.path.exists(blob(layer['digest'])): sys.exit('add-layer: layer blob missing')
        m['layers'].append(layer); c['rootfs']['diff_ids'].append(diff_id); c['history'].append(hist); c['created'] = hist['created']
        d, b = put(c); open(root + '/blobs/sha256/' + d, 'wb').write(b); m['config'] = dict(m['config'], digest='sha256:' + d, size=len(b))
        md, b = put(m); open(root + '/blobs/sha256/' + md, 'wb').write(b)
        e = idx['manifests'][0]; e['digest'] = 'sha256:' + md; e['size'] = len(b)
        e['annotations'] = {'io.containerd.image.name': 'docker.io/' + tag, 'org.opencontainers.image.ref.name': tag.split(':')[-1]}
        json.dump(idx, open(root + '/index.json', 'w'))
        dm = json.load(open(root + '/manifest.json')); dm[0]['Config'] = 'blobs/sha256/' + d; dm[0]['Layers'] = ['blobs/sha256/' + l['digest'].split(':')[1] for l in m['layers']]; dm[0]['RepoTags'] = [tag]
        json.dump(dm, open(root + '/manifest.json', 'w'))
        subprocess.run(['tar', '-cf', w + '/new.tar', '-C', root, '.'], check=True)
        subprocess.run(['docker', 'load', '-i', w + '/new.tar'], check=True, stdout=subprocess.DEVNULL)
    print(subprocess.run(['docker', 'image', 'inspect', '--format', '{{.Id}}', tag], capture_output=True, text=True, check=True).stdout.strip())

if __name__ == '__main__':
    if len(sys.argv) != 5: sys.exit(__doc__)
    main(*sys.argv[1:])
