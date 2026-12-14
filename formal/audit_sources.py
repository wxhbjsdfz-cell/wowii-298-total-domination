"""Check the pinned definition files and the declaration of Conjecture 298."""
import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
SHA = "eb1bda3cbf965245e2d4eac3dfd770616559b9f3"
BASE = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{SHA}/"
DIR = "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/"
PROBLEM = "FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean"
PINNED = {
    DIR + "AnnihilationNumber.lean": "a15dd8645d5bffab9bc921dec0dfec1fbc4048dc40fdb10deed65f8d52b9bd2f",
    DIR + "Degrees.lean": "0513b1ca92d4b81334f9ab14d7be8966758a0f87716b275cdad31b95d093c01f",
    DIR + "Domination.lean": "280c9718798d667f2e08836455f16e61821f2002b17a84c8d5f4f58020c53b34",
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
}
PROJECT = "e0d956bcdee955087c43856f452e4b93c7b42189ffc500dfd69fe131c94a1c9e"
DECLARATION = "cd981e6178d6f96c140670a4203e0479f922be7d7023b16ca4c15c7d2b83989b"


def checked(name, data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("unexpected SHA-256 for " + name)


def declaration(data):
    start = data.index(b"theorem conjecture298 ")
    return data[start:data.index(b":= by", start)]


def fetch(path):
    with urlopen(BASE+path, timeout=60) as response:
        return response.read()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--online", action="store_true",
                     help="compare with the raw files on GitHub as well as their digests")
    args = cli.parse_args()
    for name, digest in PINNED.items():
        ours = (HERE/"official"/name).read_bytes()
        checked(name, ours, digest)
        if args.online:
            checked(name, fetch(name), digest)
    local = declaration((HERE/"Wow298"/"Main.lean").read_bytes())
    checked("local theorem statement", local, DECLARATION)
    if args.online:
        original = fetch(PROBLEM)
        checked(PROBLEM, original, PROJECT)
        if declaration(original) != local:
            raise ValueError("different theorem declaration")
    print(f"Verified three definition modules, license and {len(local)} declaration bytes.")
    print(f"google-deepmind/formal-conjectures at {SHA}")


if __name__ == "__main__":
    main()
