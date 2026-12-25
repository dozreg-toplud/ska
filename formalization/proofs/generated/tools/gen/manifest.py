#!/usr/bin/env python3
"""Rerun the scripts of proofs/generated/tools/gen/MANIFEST.tsv.

    manifest.py [--only GEN,..] [--each] [--mark] [--keep-going]

Run from anywhere; the commands run in formalization/.  For every row: the
command runs (`$OUT` a fresh scratch directory, `> FILE` its standard output
into FILE), then each splice `SRC=>TARGET` puts the text of SRC (a file of
$OUT, or `-` the standard output) between the lines `-- BEGIN gen NAME` and
`-- END gen NAME` of TARGET.  Prints, per row, `same` or the files that
changed.  A file whose text did not change keeps its old mtime, so lake does
not rebuild it.  A command that fails restores the files of its row and is
reported as FAIL (the exit code is then 1).  When a pass rewrote a file, the whole
manifest runs again (a script may read another one's output), at most four passes.

`--each`: every command under the capped launcher ($HEAVY, default ../capped.sh) with 3G (otherwise the
caller caps the whole run, as regen.sh does: `capped.sh 4G python3 proofs/generated/tools/gen/manifest.py`).
`--mark`: where TARGET has no markers yet, find SRC's text in it and put the
markers around it (once, when a splice row is added)."""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FORM = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..'))
HEAVY = os.environ.get('HEAVY', os.path.normpath(os.path.join(HERE, '..', 'capped.sh')))


def rows():
    for ln in open(os.path.join(HERE, 'MANIFEST.tsv')):
        if ln.startswith('#') or not ln.strip():
            continue
        f = ln.rstrip('\n').split('\t')
        f += [''] * (4 - len(f))
        gen, cmd, outs, sps = f[:4]
        outs = [x for x in outs.split(',') if x]
        sps = [tuple(x.split('=>')) for x in sps.split(',') if x]
        yield gen, cmd, outs, sps


def splice(text, tgt, name, mark):
    body = open(tgt).read()
    b, e = '-- BEGIN gen %s\n' % name, '\n-- END gen %s' % name
    frag = text.strip()
    if b not in body:
        if not mark:
            raise RuntimeError('%s: no markers for %s (run with --mark)' % (tgt, name))
        i = body.find(frag)
        if i < 0 or body.find(frag, i + 1) >= 0:
            raise RuntimeError('%s: the text of %s is not there exactly once' % (tgt, name))
        body = body[:i] + b + frag + e + body[i + len(frag):]
    else:
        i = body.index(b) + len(b)
        j = body.index(e, i)
        body = body[:i] + frag + body[j:]
    open(tgt, 'w').write(body)


def main():
    a = sys.argv[1:]
    only = set(a[a.index('--only') + 1].split(',')) if '--only' in a else None
    each, mark = '--each' in a, '--mark' in a
    os.chdir(FORM)
    bad = 0
    nrow = 0
    nnew = 0
    for gen, cmd, outs, sps in rows():
        if only and gen not in only:
            continue
        nrow += 1
        files = sorted(set(outs) | set(t for _, t in sps) |
                       set([cmd.split('>', 1)[1].strip()] if '>' in cmd else []))
        old = {f: (open(f, 'rb').read(), os.stat(f)) if os.path.exists(f) else None for f in files}
        tmp = tempfile.mkdtemp(prefix='gen-')
        c = cmd.replace('$OUT', tmp)
        redir = None
        if '>' in c:
            c, redir = [x.strip() for x in c.split('>', 1)]
        argv = (['bash', HEAVY, '3G'] if each else []) + ['bash', '-c', c]
        p = subprocess.run(argv, capture_output=True)
        err = None
        if p.returncode != 0:
            err = p.stderr.decode(errors='replace').strip().split('\n')[-1]
        else:
            try:
                if redir:
                    open(redir, 'wb').write(p.stdout)
                for src, tgt in sps:
                    name = gen if src == '-' else '%s:%s' % (gen, src.rsplit('.', 1)[0])
                    text = p.stdout.decode() if src == '-' else open(os.path.join(tmp, src)).read()
                    splice(text, tgt, name, mark)
            except Exception as ex:
                err = str(ex)
        shutil.rmtree(tmp, ignore_errors=True)
        if err:
            bad += 1
            for f, o in old.items():
                if o is not None:
                    open(f, 'wb').write(o[0])
                    os.utime(f, ns=(o[1].st_atime_ns, o[1].st_mtime_ns))
            print('FAIL  %-14s %s\n      %s' % (gen, cmd[:100], err[:300]), flush=True)
            continue
        changed = []
        for f, o in old.items():
            new = open(f, 'rb').read() if os.path.exists(f) else None
            if o is not None and new == o[0]:
                os.utime(f, ns=(o[1].st_atime_ns, o[1].st_mtime_ns))
            else:
                changed.append(f)
        nnew += 1 if changed else 0
        print('%-5s %-14s %s' % ('same' if not changed else 'NEW', gen,
                                 ' '.join(changed) if changed else cmd[len('python3 proofs/generated/tools/gen/'):][:90]),
              flush=True)
    print('manifest: %d rows, %d failed' % (nrow, bad), flush=True)
    # a script may read another script's output: run
    # again until nothing changes, at most four passes
    npass = int(os.environ.get('MANIFEST_PASS', '1'))
    if nnew and npass < 4:
        print('manifest: %d rows changed, pass %d' % (nnew, npass + 1), flush=True)
        os.environ['MANIFEST_PASS'] = str(npass + 1)
        os.execv(sys.executable, [sys.executable, os.path.abspath(__file__)] + sys.argv[1:])
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
