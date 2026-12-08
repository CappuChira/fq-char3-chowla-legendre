#!/usr/bin/env python3
"""
verify_axioms.py -- source-level axiom audit for the Char3Chowla Lean 4.36 package.

For each of Char3Chowla/Part1..Part5 (with LEAN_PATH including compiled upstream
Part1..Part4 .olean artifacts), this script:
  1. checks 0 BOM, LF-only, and zero banned tokens (sorry, admit, native_decide, etc.),
  2. extracts all public theorem/lemma names inside the module namespace,
  3. inserts `#print axioms <name>` before the final `end <Namespace>`,
  4. compiles via `lake -d <mathlib-project> env lean -DautoImplicit=false ...`,
  5. asserts rc == 0, 0 errors/warnings, and every reported axiom lies inside
     {propext, Classical.choice, Quot.sound}.

Usage:
    python -B -I verify_axioms.py --project <path-to-mathlib-lake-project>
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HERE = os.path.dirname(os.path.abspath(__file__))

MODULES = [
    ("Char3Chowla/Part1F3PolyAndTrinityCRT.lean", "Char3Chowla"),
    ("Char3Chowla/Part2StepanovHasse.lean", "Char3Chowla.StepanovHasse"),
    ("Char3Chowla/Part3AllMod3AndLagrangeBurgess.lean", "Char3Chowla.AllMod3Lagrange"),
    ("Char3Chowla/Part4UniversalBezoutStepanovWeil.lean", "Char3Chowla.UniversalWeil"),
    ("Char3Chowla/Part5UnconditionalChar3ChowlaAndGoldbach.lean", "Char3Chowla.Unconditional"),
]


def extract_public_theorems(text):
    lines = text.splitlines()
    theorems = []
    in_doc = False
    for line in lines:
        s = line.strip()
        if "/-" in s and "-/" not in s:
            in_doc = True
        if "-/" in s:
            in_doc = False
            continue
        if in_doc or s.startswith("--"):
            continue
        m = re.match(
            r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(theorem|lemma)\s+([^\s:({\[<]+)",
            s,
        )
        if m and not s.startswith("private "):
            theorems.append(m.group(2))
    return theorems


def audit_module(project_dir, olean_root, rel_path, namespace):
    src = os.path.join(HERE, rel_path)
    raw = open(src, "rb").read()
    assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM in {rel_path}"
    assert b"\r\n" not in raw, f"CRLF in {rel_path}"
    text = raw.decode("utf-8")

    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for tok in ("sorry", "admit", "native_decide", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if re.search(rf"\b{re.escape(tok)}\b", stripped):
            raise AssertionError(f"Banned token {tok} in {rel_path}")

    theorems = extract_public_theorems(text)
    lines = text.splitlines()
    end_idxs = [i for i, l in enumerate(lines) if l.strip() == f"end {namespace}"]
    assert end_idxs, f"Missing `end {namespace}` in {rel_path}"
    idx = end_idxs[-1]
    audit_block = ["", "section VerifyAxioms"] + [f"#print axioms {t}" for t in theorems] + ["end VerifyAxioms", ""]
    aug = "\n".join(lines[:idx] + audit_block + lines[idx:]) + "\n"

    tmp_src = os.path.join(olean_root, rel_path)
    os.makedirs(os.path.dirname(tmp_src), exist_ok=True)
    with open(tmp_src, "w", encoding="utf-8", newline="\n") as f:
        f.write(aug)

    olean_out = os.path.splitext(tmp_src)[0] + ".olean"
    env = os.environ.copy()
    prev_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = olean_root + (os.pathsep + prev_lp if prev_lp else "")

    t0 = time.time()
    p = subprocess.run(
        [
            "lake", "-d", project_dir, "env", "lean",
            "-R", olean_root,
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true",
            "-o", olean_out, tmp_src,
        ],
        capture_output=True, text=True, encoding="utf-8", env=env, cwd=olean_root,
    )
    dt = time.time() - t0
    out = (p.stdout or "") + "\n" + (p.stderr or "")
    diags = [l for l in out.splitlines() if ": error:" in l or ": warning:" in l]

    # Re-write clean source without VerifyAxioms so downstream imports see original source if re-compiled
    with open(tmp_src, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)

    bad = []
    ax_cnt = 0
    for l in out.splitlines():
        if "depends on axioms:" in l:
            ax_cnt += 1
            rhs = l.split("depends on axioms:", 1)[1].strip()
            axs = set(re.findall(r"[A-Za-z0-9_.']+", rhs.strip("[]")))
            extra = axs - ALLOWED_AXIOMS
            if extra:
                bad.append((l, sorted(extra)))
        elif "does not depend on any axioms" in l:
            ax_cnt += 1

    ok = (p.returncode == 0) and (not diags) and (ax_cnt == len(theorems)) and (not bad) and ("sorryAx" not in out)
    print(f"MODULE {rel_path}: rc={p.returncode}, time={dt:.2f}s, axioms={ax_cnt}/{len(theorems)}, diag={len(diags)}, bad={len(bad)}, OK={ok}")
    if diags:
        for d in diags[:10]:
            print("  DIAG:", d)
    if bad:
        for b in bad[:10]:
            print("  BAD:", b)
    return ok, ax_cnt


def main():
    ap = argparse.ArgumentParser(description="Verify Lean 4.36 Char3Chowla modules and axioms.")
    ap.add_argument("--project", required=True, help="Path to prebuilt Mathlib4 Lake project (read-only)")
    args = ap.parse_args()
    tmpdir = tempfile.mkdtemp(prefix="char3_audit_")
    try:
        total = 0
        all_ok = True
        for rel_path, ns in MODULES:
            ok, n = audit_module(args.project, tmpdir, rel_path, ns)
            all_ok = all_ok and ok
            total += n
        # Compile root Char3Chowla.lean importing Part1..Part5
        root_src = os.path.join(tmpdir, "Char3Chowla.lean")
        shutil.copy2(os.path.join(HERE, "Char3Chowla.lean"), root_src)
        env = os.environ.copy()
        prev_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = tmpdir + (os.pathsep + prev_lp if prev_lp else "")
        p_root = subprocess.run(
            [
                "lake", "-d", args.project, "env", "lean",
                "-R", tmpdir,
                "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true",
                "-o", os.path.join(tmpdir, "Char3Chowla.olean"), root_src,
            ],
            capture_output=True, text=True, encoding="utf-8", env=env, cwd=tmpdir,
        )
        root_diags = [l for l in ((p_root.stdout or "") + "\n" + (p_root.stderr or "")).splitlines() if ": error:" in l or ": warning:" in l]
        print(f"ROOT Char3Chowla.lean: rc={p_root.returncode}, diag={len(root_diags)}")
        all_ok = all_ok and (p_root.returncode == 0) and (not root_diags)
        print(f"TOTAL PUBLIC THEOREMS AUDITED: {total} | OVERALL: {'PASS' if all_ok else 'FAIL'}")
        return 0 if all_ok else 1
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
