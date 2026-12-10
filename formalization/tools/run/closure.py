#!/usr/bin/env python3
# usage: python3 tools/run/closure.py [--list] [--why BAD.txt] MODULE...   (from formalization/: the import closure of the modules, files and lines; with --why, which of the modules of BAD.txt lie in it)
import sys, re, os

def path(m):
    return m.replace('.', '/') + '.lean'

def imports(m):
    out = []
    try:
        for line in open(path(m), encoding='utf-8'):
            s = line.strip()
            g = re.match(r'^(?:public\s+)?import\s+(\S+)', s)
            if g:
                out.append(g.group(1))
            elif s and not s.startswith('--') and not s.startswith('/-') and not s.startswith('module'):
                break
    except FileNotFoundError:
        pass
    return [i for i in out if os.path.exists(path(i))]

def closure(roots):
    seen, todo = {}, list(roots)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen[m] = imports(m)
        todo.extend(seen[m])
    return seen

def main():
    args = sys.argv[1:]
    lst = '--list' in args
    if lst:
        args.remove('--list')
    bad = set()
    if '--why' in args:
        i = args.index('--why')
        bad = set(open(args[i + 1]).read().split())
        del args[i:i + 2]
    cl = closure(args)
    lines = {m: sum(1 for _ in open(path(m), encoding='utf-8')) for m in cl}
    print(f"closure of {' '.join(args)}: {len(cl)} files, {sum(lines.values())} lines")
    if bad:
        hit = sorted(set(cl) & bad)
        print(f"  of them in the bad list: {len(hit)}")
        for m in hit:
            print('   ', m)
    if lst:
        for m in sorted(cl):
            print(f"  {lines[m]:7d}  {m}")

main()
