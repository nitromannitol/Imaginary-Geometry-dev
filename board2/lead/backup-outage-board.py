#!/usr/bin/env python3
"""Snapshot IG board source, decisions and evidence in a separate Git branch."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

board = Path(__file__).resolve().parents[1]
run = board.parent
repo = run / "lead/lean"
branch = "refs/heads/team/board-checkpoint"
extensions = {
    ".lean", ".md", ".txt", ".log", ".patch", ".diff", ".tsv", ".py", ".sh",
    ".json", ".jsonl", ".sha256", ".out", ".rc", ".sha", ".withdrawn",
    ".parent", ".csv", ".yaml", ".toml", ".html", ".rej", ".status", ".rst",
}
excluded_dirs = {".git", ".lake", "__pycache__", "node_modules"}
secret_pattern = re.compile(
    rb"gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|"
    rb"-----BEGIN (?:RSA |OPENSSH |EC |DSA )?PRIVATE KEY-----|"
    rb"sk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{40,}|"
    rb"https?://[^\s/@:]+:[^\s/@]+@(?:github\.com|api\.github\.com)"
)

def git(*args, **kw):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, **kw)

def utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")

begin = utc()
with tempfile.TemporaryDirectory(prefix="outage-board-snapshot-", dir=run) as temp:
    tmp = Path(temp)
    work = tmp / "work"
    work.mkdir()
    manifest = []
    omitted = Counter()
    alerts = []
    for root, dirs, names in os.walk(board, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d not in excluded_dirs and not (Path(root)/d).is_symlink())
        for name in sorted(names):
            src = Path(root) / name
            rel = Path("board2") / src.relative_to(board)
            if src.is_symlink() or not src.is_file():
                omitted["symlink/nonregular"] += 1
                continue
            if src.suffix not in extensions and src.suffix:
                omitted[src.suffix] += 1
                continue
            if name.startswith(".") or any(part.startswith(".") for part in rel.parts):
                omitted["hidden"] += 1
                continue
            try:
                payload = src.read_bytes()
            except FileNotFoundError:
                alerts.append(f"disappeared during snapshot: {rel}")
                continue
            if b"\0" in payload[:8192]:
                omitted["binary"] += 1
                continue
            if secret_pattern.search(payload):
                alerts.append(f"credential-pattern match; omitted: {rel}")
                continue
            if len(payload) >= 95_000_000:
                alerts.append(f"oversize; retained only locally: {rel}")
                continue
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(payload)
            if src.stat().st_mode & 0o100:
                dest.chmod(0o755)
            manifest.append((str(rel), len(payload), hashlib.sha256(payload).hexdigest()))
    (work / "SNAPSHOT-MANIFEST.tsv").write_text(
        "path\tbytes\tsha256\n" + "".join(f"{p}\t{s}\t{h}\n" for p,s,h in sorted(manifest))
    )
    (work / "README.md").write_text(
        "# IG board checkpoint\n\n"
        f"Source and evidence snapshot taken {begin} through {utc()}. "
        "Live board files can change during the snapshot; each listed file has its captured SHA256. "
        "Regenerable Lean/Lake compiler artifacts and symlinks stay on suna. "
        "This independent branch is a recovery record, never merge it into main. "
        "Read board2/OUTAGE.md and board2/lead/RESUME-20261226.md.\n\n"
        f"Preserved {len(manifest)} files, {sum(x[1] for x in manifest)} bytes.\n\n"
        f"Omitted categories: {dict(omitted)}\n\n"
        + ("\n".join(alerts) if alerts else "No oversized or credential-pattern-matched files.")
        + "\n"
    )
    print(f"snapshot {len(manifest)} files {sum(x[1] for x in manifest)} bytes; omitted categories {dict(omitted)}; alerts {alerts}", flush=True)
    env = {**os.environ, "GIT_INDEX_FILE":str(tmp / "index")}
    cmd = ["git", "-C", str(repo), f"--work-tree={work}", "-c", "core.autocrlf=false", "-c", "core.bigFileThreshold=8m"]
    subprocess.run(cmd + ["add", "-f", "--all", "--", "."], env=env, cwd=work, check=True)
    tree = subprocess.check_output(cmd + ["write-tree"], env=env, cwd=work, text=True).strip()
    remote = subprocess.check_output(["git", "-C", str(repo), "ls-remote", "github", branch], text=True).strip()
    parents = []
    if remote:
        parent = remote.split()[0]
        git("fetch", "github", branch)
        parents = ["-p", parent]
    commit = subprocess.check_output(["git", "-C", str(repo), "commit-tree", tree, *parents, "-m", "Preserve IG proof board and verification evidence for quota handoff."], text=True).strip()
    print(f"board snapshot tree {tree} commit {commit}", flush=True)
    # Confirm every captured path is present and that the source byte lengths match.
    entries = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rlz", tree])
    actual = {}
    for entry in entries.split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            actual[os.fsdecode(path)] = int(meta.split()[-1])
    assert len(actual) == len(manifest) + 2, (len(actual), len(manifest))
    for path, size, _ in manifest:
        assert actual[path] == size, (path, actual.get(path), size)
    git("-c", "pack.threads=1", "-c", "pack.windowMemory=128m", "-c", "pack.deltaCacheSize=32m", "push", "github", f"{commit}:{branch}")
    final = subprocess.check_output(["git", "-C", str(repo), "ls-remote", "github", branch], text=True).strip().split()[0]
    assert final == commit, (final, commit)
    print(f"REMOTE VERIFIED {branch} {commit}", flush=True)
