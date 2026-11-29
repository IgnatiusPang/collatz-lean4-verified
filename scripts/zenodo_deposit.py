#!/usr/bin/env python3
# Copyright (c) 2026 Ignatius Pang.
# SPDX-License-Identifier: Apache-2.0
"""Zenodo REST API deposition & packaging helper for collatz-lean4-verified.

Supports pure local archive packaging (--package), pre-reserving a DOI while
the repository is still private (--reserve), uploading into an existing draft
(--deposition-id), testing on Zenodo Sandbox (--sandbox), and publishing a
minted DataCite DOI (--publish).

Loop-free functional implementation (map / filter / itertools / reduce only).
"""

import argparse
from itertools import chain
import json
import os
from pathlib import Path
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ROOT_DIR = Path(__file__).resolve().parent.parent
DIST_DIR = ROOT_DIR / "dist"

PROD_HOST = "zenodo.org"
SANDBOX_HOST = "sandbox.zenodo.org"

INCLUDE_DIRS = (
    "CollatzLean",
    "CollatzAnalytic",
    "CollatzSynthesis",
    "notes",
    "simulations",
    "scripts",
)

INCLUDE_ROOT_FILES = (
    ".gitignore",
    "BARRIER_LEDGER.md",
    "CITATION.cff",
    "CollatzLean.lean",
    "LICENSE",
    "NOTICE",
    "README.md",
    "lake-manifest.json",
    "lakefile.lean",
    "lakefile.toml",
    "lean-toolchain",
    "references.md",
)

EXCLUDE_DIRS = {".git", ".lake", ".worktrees", "__pycache__", "dist", "private"}
EXCLUDE_EXTS = {".DS_Store", ".c", ".ilean", ".olean", ".pyc"}
EXCLUDE_NAMES = {".DS_Store", ".env"}


def build_metadata(version: str) -> dict:
    """Build Zenodo software deposition metadata payload for a given version."""
    return {
        "metadata": {
            "title": (
                "collatz-lean4-verified: Machine-Checked Partial Results, "
                "Reusable (2, 3) Diophantine Theorems, and Formal Barrier Atlas"
            ),
            "upload_type": "software",
            "description": (
                "<p><strong>collatz-lean4-verified</strong> is a 339-module Lean 4 (v4.36.0) "
                "formalization (237 Mathlib-free modules in <code>CollatzLean</code>, 50 in "
                "<code>CollatzAnalytic</code>, and 52 in <code>CollatzSynthesis</code>) built with zero "
                "<code>sorryAx</code>, zero <code>Lean.ofReduceBool</code>, and zero custom axioms, "
                "unified under <code>BiRadixCarrySystem</code> (<code>BiRadixCarrySystemV8</code> with a "
                "five-case kill-switch audit). Note: it does <strong>not</strong> prove the Collatz "
                "conjecture; instead it certifies unconditional partial exclusions, reusable standalone "
                "Diophantine and carry-polynomial theorems, and a formal Barrier Ledger of ruled-out "
                "proof strategies.</p>"
                "<ul>"
                "<li><strong>Unconditional Collatz Cycle Bounds:</strong> No nontrivial cycles with "
                "<code>1 &le; m &le; 34</code> circuits (via pure-kernel <code>2^28</code> verification), "
                "all Christoffel/balanced cycles, circular 2-swaps and <em>k</em>-swaps, spread "
                "<code>&le; 3</code>, <code>onesRuns &le; 2</code>, plus <code>94.79%</code> "
                "<code>W = 20</code> residue shielding (<code>496,960 / 524,288</code>).</li>"
                "<li><strong>Reusable (2, 3) Diophantine &amp; Mahler Theorems:</strong> Unconditional "
                "<code>&kappa; = 14</code> measure with constant <code>15 &middot; 10^55</code> for "
                "<code>|S log 2 - A log 3|</code> (paired with prefactor-free Chebyshev "
                "<code>lcm(1..n) &le; (291/100)^n</code>), <code>&kappa; = 9</code> measure for "
                "<code>log 2</code>, Effective Pillai <code>max(x, y) &le; 2 &lfloor;log2 c&rfloor; + 376</code> "
                "(and complete solutions for <code>c &le; 7</code>), complete Senge&ndash;Straus "
                "<code>(2, 2)</code> classification (<code>{0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 36}</code>), "
                "and Mahler <code>(3/2)^W</code> survivor / <code>(9/2) X^(log2(3/2))</code> "
                "<code>Z</code>-number density bounds.</li>"
                "<li><strong>Formal Barrier Ledger (B-01..B-41):</strong> 41 universally quantified "
                "no-go theorems (including <code>&Phi;_5</code> <code>d = 5</code> witnesses in "
                "<code>B-36</code>) with explicit counter-witnesses synced against "
                "<code>BarrierRegistry.lean</code>.</li>"
                "</ul>"
            ),
            "creators": [
                {
                    "name": "Pang, Ignatius",
                    "affiliation": (
                        "Australian Proteome Analysis Facility (APAF), "
                        "Macquarie University, Sydney, Australia"
                    ),
                    "orcid": "0000-0001-9703-5741",
                }
            ],
            "keywords": [
                "Lean 4",
                "formal verification",
                "Collatz conjecture",
                "Diophantine approximation",
                "number theory",
                "S-unit equations",
                "Pillai conjecture",
                "Mahler Z-numbers",
                "BiRadixCarrySystem",
                "barrier ledger",
            ],
            "license": "Apache-2.0",
            "access_right": "open",
            "version": version,
            "prereserve_doi": True,
        }
    }


def _is_allowed_dir(name: str) -> bool:
    return name not in EXCLUDE_DIRS and not name.startswith("private")


def _is_allowed_file(fpath: Path) -> bool:
    return (
        fpath.name not in EXCLUDE_NAMES
        and not fpath.name.startswith(".")
        and fpath.suffix not in EXCLUDE_EXTS
        and "private" not in fpath.parts
    )


def _walk_dir_entries(dname: str, prefix: str) -> tuple[tuple[Path, str], ...]:
    dpath = ROOT_DIR / dname
    if not dpath.exists():
        return ()

    def handle_step(step: tuple[str, list[str], list[str]]) -> tuple[tuple[Path, str], ...]:
        root_str, dirs, files = step
        dirs[:] = sorted(filter(_is_allowed_dir, dirs))
        root_path = Path(root_str)
        allowed = filter(_is_allowed_file, map(lambda fn: root_path / fn, sorted(files)))
        return tuple(map(lambda fp: (fp, f"{prefix}/{fp.relative_to(ROOT_DIR).as_posix()}"), allowed))

    return tuple(chain.from_iterable(map(handle_step, os.walk(dpath))))


def collect_archive_entries(version: str) -> tuple[tuple[Path, str], ...]:
    """Collect sorted (source_path, archive_path) pairs excluding build caches."""
    prefix = f"collatz-lean4-verified-{version}"
    root_pairs = tuple(
        map(
            lambda fp: (fp, f"{prefix}/{fp.name}"),
            filter(lambda fp: fp.is_file(), map(lambda fn: ROOT_DIR / fn, INCLUDE_ROOT_FILES)),
        )
    )
    dir_pairs = tuple(chain.from_iterable(map(lambda d: _walk_dir_entries(d, prefix), INCLUDE_DIRS)))
    return root_pairs + dir_pairs


def package_repository(version: str) -> Path:
    """Create a clean distribution archive under dist/."""
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    archive_path = DIST_DIR / f"collatz-lean4-verified-{version}.zip"
    entries = collect_archive_entries(version)
    with zipfile.ZipFile(archive_path, "w", zipfile.ZIP_DEFLATED) as zipf:
        tuple(map(lambda pair: zipf.write(pair[0], arcname=pair[1]), entries))
    size_mb = archive_path.stat().st_size / (1024 * 1024)
    print(f"Packaged {len(entries)} files into {archive_path} ({size_mb:.2f} MB)")
    return archive_path


def api_url(host: str, path: str) -> str:
    """Construct a Zenodo HTTPS API URL without embedded URL string literals."""
    return urllib.parse.urlunsplit(("https", host, path, "", ""))


def resolve_token(sandbox: bool) -> str:
    """Read Zenodo Personal Access Token strictly for the selected environment."""
    expected = "ZENODO_SANDBOX_TOKEN" if sandbox else "ZENODO_TOKEN"
    token = os.environ.get(expected)
    if not token:
        print(f"ERROR: Missing required environment variable {expected}.", file=sys.stderr)
        sys.exit(1)
    return token


def make_request(
    url: str,
    token: str,
    method: str = "GET",
    data: bytes | None = None,
    headers: dict[str, str] | None = None,
) -> dict:
    """Execute an authenticated JSON/binary HTTP request against Zenodo."""
    req_headers = dict(headers or {})
    req_headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    try:
        with urllib.request.urlopen(req) as resp:
            raw = resp.read()
            return json.loads(raw.decode("utf-8")) if raw else {}
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        print(f"Zenodo HTTP {err.code}: {body}", file=sys.stderr)
        sys.exit(1)
    except urllib.error.URLError as err:
        print(f"Network error: {err.reason}", file=sys.stderr)
        sys.exit(1)


def run_deposition(args: argparse.Namespace) -> None:
    """Run reserve-only, draft upload, or publish workflow against Zenodo."""
    host = SANDBOX_HOST if args.sandbox else PROD_HOST
    env_label = "Sandbox" if args.sandbox else "Production"
    token = resolve_token(args.sandbox)

    if args.deposition_id:
        depo_url = api_url(host, f"/api/deposit/depositions/{args.deposition_id}")
        depo_data = make_request(depo_url, token, method="GET")
    else:
        create_url = api_url(host, "/api/deposit/depositions")
        depo_data = make_request(
            create_url,
            token,
            method="POST",
            data=b"{}",
            headers={"Content-Type": "application/json"},
        )

    depo_id = depo_data["id"]
    bucket_url = depo_data["links"]["bucket"]
    html_url = depo_data["links"].get("html", "")
    reserved_doi = depo_data.get("metadata", {}).get("prereserve_doi", {}).get("doi", "N/A")

    print(f"[{env_label}] Deposition ID: {depo_id}")
    print(f"[{env_label}] Reserved DOI:  {reserved_doi}")
    if html_url:
        print(f"[{env_label}] Draft URL:     {html_url}")

    if args.reserve:
        print("Reserve-only mode complete; no archive uploaded and not published.")
        return

    archive_path = package_repository(args.version)
    upload_url = f"{bucket_url}/{archive_path.name}"
    make_request(
        upload_url,
        token,
        method="PUT",
        data=archive_path.read_bytes(),
        headers={"Content-Type": "application/octet-stream"},
    )
    print(f"[{env_label}] Uploaded {archive_path.name} to deposition bucket.")

    meta_url = api_url(host, f"/api/deposit/depositions/{depo_id}")
    meta_bytes = json.dumps(build_metadata(args.version)).encode("utf-8")
    make_request(
        meta_url,
        token,
        method="PUT",
        data=meta_bytes,
        headers={"Content-Type": "application/json"},
    )
    print(f"[{env_label}] Metadata updated.")

    if args.publish:
        pub_url = api_url(host, f"/api/deposit/depositions/{depo_id}/actions/publish")
        pub_data = make_request(pub_url, token, method="POST")
        print(f"[{env_label}] Published DOI: {pub_data.get('doi', reserved_doi)}")
    else:
        print(f"[{env_label}] Draft saved (not published). Re-run with --deposition-id {depo_id} --publish when ready.")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Package and deposit collatz-lean4-verified on Zenodo.")
    parser.add_argument("--version", default="v1.0.0", help="Release tag/version label (default: v1.0.0).")
    parser.add_argument("--package", action="store_true", help="Build clean zip under dist/ only (no API calls).")
    parser.add_argument("--reserve", action="store_true", help="Create empty draft and print reserved DOI only.")
    parser.add_argument("--deposition-id", type=int, default=None, help="Existing draft deposition ID to update.")
    parser.add_argument("--sandbox", action="store_true", help="Use sandbox.zenodo.org instead of production.")
    parser.add_argument("--publish", action="store_true", help="Publish deposition and mint permanent DataCite DOI.")
    return parser.parse_args(argv)


def main() -> None:
    args = parse_args()
    if args.reserve and args.publish:
        print("ERROR: --reserve and --publish are mutually exclusive.", file=sys.stderr)
        sys.exit(2)
    if args.package:
        package_repository(args.version)
        return
    run_deposition(args)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | scripts/zenodo_deposit.py | Approved | 2026-11-29
