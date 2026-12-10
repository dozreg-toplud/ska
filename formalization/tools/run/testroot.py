#!/usr/bin/env python3
# usage: python3 tools/run/testroot.py IN.lean OUT.lean [--max N]   (a check file as a root for tools/run/closure_tail.lean: every `#guard E` becomes `def rn1g_i : Bool := decide (E)`, every `example` a theorem, `#eval` is dropped, so that the constants the checks name are in the closure; with --max only the first N guards are kept)
import sys, re

def main():
    src, dst = sys.argv[1], sys.argv[2]
    mx = int(sys.argv[sys.argv.index('--max') + 1]) if '--max' in sys.argv else None
    L = open(src, encoding='utf-8').read().split('\n')
    out, i, n = [], 0, 0
    while i < len(L):
        s = L[i]
        g = re.match(r'^(#guard|#eval|example)\b(.*)$', s)
        if not g:
            out.append(s); i += 1
            continue
        j = i + 1
        while j < len(L) and (L[j].startswith(' ') or L[j].startswith('\t')):
            j += 1
        body = [g.group(2)] + L[i + 1:j]
        while body and not body[-1].strip():
            body.pop()
        kind = g.group(1)
        if kind == '#guard':
            n += 1
            if mx is None or n <= mx:
                out.append(f'def rn1g_{n} : Bool := decide (' + body[0])
                out.extend(body[1:])
                out[-1] = out[-1] + ')'
        elif kind == 'example':
            n += 1
            out.append(f'theorem rn1e_{n}' + body[0])
            out.extend(body[1:])
        out.append('')
        i = j
    open(dst, 'w', encoding='utf-8').write('\n'.join(out))
    print(f'{src}: {n} guards and examples')

main()
