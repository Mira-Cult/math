"""Read the five numerical inputs for the C7 construction at a fixed revision."""

import gzip
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

SOURCE = "https://raw.githubusercontent.com/zpsparks2026/falsifai-c7-shannon-capacity/"
REVISION = "1445683bc145445cfd1bcb7753782479565e2a9e"
SHA256 = {
    "upstream/data/bpz_seed.json":
        "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
    "upstream/data/rules.json":
        "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
    "upstream/data/exchanges.txt":
        "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131",
    "upstream/data/rectangles.json.gz":
        "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
    "updates/2026-12-07/certificate.json":
        "e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1",
}


def read(directory: Path, fetch: bool = False) -> dict:
    """Read pinned data. Optional download creates missing files only."""
    data = {}
    for key, digest in SHA256.items():
        name = Path(key).name
        path = directory / name
        missing = not path.exists()
        if missing and fetch:
            with urlopen(f"{SOURCE}{REVISION}/{key}", timeout=30) as stream:
                raw = stream.read(1_000_000)
        else:
            raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected SHA-256 for {name}")
        if missing:
            directory.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as target:
                target.write(raw)
        if name.endswith(".gz"):
            raw = gzip.decompress(raw)
        data[name.split(".")[0]] = raw.decode() if name.endswith(".txt") else json.loads(raw)
    return data
