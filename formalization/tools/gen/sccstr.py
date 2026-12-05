#!/usr/bin/env python3
"""Generate `lemmas/Compiler/CompSccOfStr.lean` (README Gaps 19 (g), the switch to track I's
decoding): copies of the `D` chain (`CompSccOfDec.lean`, `CompSccOfDecH.lean`, themselves made by
`tools/gen/sccdec.py`) with the loop's `%may` / `%must` / `%done` gates at `LoopRS` (`LoopR` with
`MlStr`, track I) in place of `LoopR`, so that decoding (a) of each nested loop's map comes from
`csi_gate_ranked_dec` inside `calleeCompiled_sccDStr` and the loop data lose their `CsiDec` field.

Every copy is renamed (suffix `Str`).  What changes:
* `SccLoopAtAStr`: `SccLoopAtA` with its three gates at `LoopRS`;
* `calleeCompiled_sccDStr`: `csi_gate_ranked_dec` (members bells from `SccsGood`) in place of
  `csi_gate_ranked` with `printId_pill`; the decoded map in place of `hdec`;
* `memDoneCall_ofDStr`, `MemDoneRestDStr`, `MemDoneRestSDStr`: track I's `MemDoneCallStr`, whose
  `+coerce-soft` hypothesis `hcs` also asks that `t` is a straight's tail;
* `sccLoopAtD_realStr`: `memGate_done_realStr`;
* `SccLoopDataDStr`, `SccLoopDataSDStr`: the `%may` / `%must` gates at `LoopRS`, no `CsiDec`.
Every replacement is asserted to apply exactly as often as stated.

Usage: python3 tools/gen/sccstr.py   (from `formalization/`)
"""
import re
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
CDIR = ROOT / 'lemmas' / 'Compiler'

STARTS = ('/--', '/-!', 'theorem ', 'def ', 'end ', 'structure ', 'noncomputable ', '@[', 'private ', 'abbrev ')


def block(path, name):
    lines = (CDIR / path).read_text().split('\n')
    pat = re.compile(r'^(theorem|def|structure|abbrev) ' + re.escape(name) + r'\b')
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    assert len(idx) == 1, (path, name, idx)
    i = idx[0]
    s = i
    if i > 0 and lines[i - 1].rstrip().endswith('-/'):
        s = i - 1
        while not lines[s].startswith('/--'):
            s -= 1
    e = i + 1
    while e < len(lines) and not lines[e].startswith(STARTS):
        e += 1
    while lines[e - 1].strip() == '':
        e -= 1
    return '\n'.join(lines[s:e])


NAMES = ['SccLoopAtA', 'calleeCompiled_sccD', 'memDoneCall_ofD', 'MemDoneCall', 'MemDoneRestD',
         'memDoneCall_of_restD', 'sccLoopAtD_real', 'memGate_done_real', 'SccLoopDataD', 'CalleeHD',
         'calleeCompiled_stepHD', 'calleeCompiled_heightsD', 'calleeCompiled_heights0D', 'MemDoneRestSD',
         'memDoneRest_of_SD', 'SccLoopDataSD', 'sccLoopData_of_SD', 'CalleeHSD', 'calleeH_of_SD']
RENAME = {n: n + 'Str' for n in NAMES}


def sub(text, old, new, count):
    n = text.count(old)
    assert n == count, (old[:80], n, count)
    return text.replace(old, new)


def convert(text, fixes):
    for old, new, count in fixes:
        text = sub(text, old, new, count)
    for a, b in RENAME.items():
        text = re.sub(r'(?<![A-Za-z0-9_.])' + re.escape(a) + r'(?![A-Za-z0-9_])', b, text)
    return text


ANYK = 'CompSccOfAnyK.lean'
DEC = 'CompSccOfDec.lean'
DECH = 'CompSccOfDecH.lean'

HCS_OLD = '∃ t, nock (C finBody'
HCS_NEW = ('∃ t, (∃ s : Straight (TreapMap mugF), C (msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev '
           'cape).toNoun t = s.toNoun) ∧ nock (C finBody')
F_HCS = [(HCS_OLD, HCS_NEW, 1)]

F_LOOPAT = [
    ('MemGate c (LoopR c.scc', 'MemGate c (LoopRS c.scc', 3),
    ('**`SccLoopAt` without `PrintId`**', '**`SccLoopAt` without `PrintId`, at `LoopRS`**', 1),
    ('the three `MemGate`s for `LoopR`', 'the three `MemGate`s for `LoopRS` (track I: `LoopR` with `MlStr`)', 1),
]
F_SCC = [
    ('SccLoopAtA env (RKD SC0 MO0 inl Pf) P S CODE JETS CALLS JH x NR CR ∧ CsiDec S CODE JETS CALLS JH NR CR) :',
     'SccLoopAtA env (RKD SC0 MO0 inl Pf) P S CODE JETS CALLS JH x NR CR) :', 1),
    ('obtain ⟨⟨c, r, outC, nout, hcfg, hmay, hdone, hmust, henv⟩, hdec⟩ :=',
     'obtain ⟨c, r, outC, nout, hcfg, hmay, hdone, hmust, henv⟩ :=', 1),
    ('obtain ⟨s, hs, hsome, hout, M, NR\', REST, NARYU, hLR, hNR\', hNU, hus, hgate, -⟩ :=\n    csi_gate_ranked c r',
     'obtain ⟨s, hs, hsome, hout, M, NR\', REST, NARYU, ⟨hLR, -⟩, hNR\', hNU, hus, hgate, mD, hmD, -⟩ :=\n'
     '    csi_gate_ranked_dec c r', 1),
    ('⟨hSset, hcj.1, hcj.2, hnr⟩ ⟨_, hbS, h0⟩ hnd hcfg\n      hmay hdone',
     '⟨hSset, hcj.1, hcj.2, hnr⟩ ⟨_, hbS, h0⟩ hnd hcfg (fun k hk => (hSmem k hk).2)\n      hmay hdone', 1),
    ('(fun _ _ => printId_pill _) (fun _ => rfl) hsu0 hq0', '(fun _ => rfl) hsu0 hq0', 1),
    ('(hdec _ _ hgate)', '⟨mD, hmD⟩', 1),
]
F_REAL = [
    ('(LoopR (cfgReal r order kids).scc', '(LoopRS (cfgReal r order kids).scc', 2),
]
F_LOOPDATA = [
    ('(LoopR (cfgReal r order kids).scc', '(LoopRS (cfgReal r order kids).scc', 2),
    ('LoopRest env (RKD SC0 MO0 inl Pf) P S x NR CR → CsiDec S CODE JETS CALLS JH NR CR ∧\n',
     'LoopRest env (RKD SC0 MO0 inl Pf) P S x NR CR →\n', 1),
]
F_STEPH = [
    ('obtain ⟨hdec, r, order, kids, rk, nout, hcfg, hmay, hmust, henv, hcall⟩',
     'obtain ⟨r, order, kids, rk, nout, hcfg, hmay, hmust, henv, hcall⟩', 1),
    ('    exact ⟨sccLoopAtD_real env', '    exact sccLoopAtD_real env', 1),
    ('hcall st keep b0 ML CACHE hb hL hIH, hdec⟩', 'hcall st keep b0 ML CACHE hb hL hIH', 1),
]
F_LDOF = [
    ('obtain ⟨hdec, r, order, kids, rk, nout, hre,', 'obtain ⟨r, order, kids, rk, nout, hre,', 1),
    ('exact ⟨hdec, r, order,', 'exact ⟨r, order,', 1),
]

HEAD = '''import lemmas.Compiler.CompSccOfDecH
import lemmas.Compiler.CompSccLoopStrDec

/-!
# The chain of the gate with the loops at `LoopRS` (README Gaps 19 (g), the switch)

GENERATED by `tools/gen/sccstr.py` from `CompSccOfAnyK.lean` (`SccLoopAtA`) and the `D` chain
(`CompSccOfDec.lean`, `CompSccOfDecH.lean`): each definition and theorem is the one without
`Str` with the loop's member gates at track I's `LoopRS` (`LoopR` with `MlStr`: every value of
`map-local` is a straight's noun) in place of `LoopR`.  What changed: `calleeCompiled_sccDStr`
takes the loop's gate from `csi_gate_ranked_dec` (its `M` decoded, the members bells by
`SccsGood`), so the loop data `SccLoopDataDStr` and `SccLoopDataSDStr` have no `CsiDec` field;
the `%done` gate is `memGate_done_realStr` (with `rKD_sure`) at track I's `MemDoneCallStr`, whose
`+coerce-soft` hypothesis also asks that its `t` is a straight's tail (`MemDoneRestDStr`,
`MemDoneRestSDStr`).  Track K33: the loop gate's conclusion is the record `SccLoopOut`;
`calleeCompiled_sccDStr` takes it at the rests where the loop runs, and `sccLoopOut_of_at` gives
it from `SccLoopAtAStr`.  Do not edit by hand.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

'''

ITEMS = [
    (ANYK, 'SccLoopAtA', F_LOOPAT),
    (DEC, 'calleeCompiled_sccD', F_SCC),
    (DEC, 'memDoneCall_ofD', F_HCS),
    (DEC, 'MemDoneRestD', F_HCS),
    (DEC, 'memDoneCall_of_restD', []),
    (DEC, 'sccLoopAtD_real', F_REAL),
    (DECH, 'SccLoopDataD', F_LOOPDATA),
    (DECH, 'CalleeHD', []),
    (DECH, 'calleeCompiled_stepHD', F_STEPH),
    (DECH, 'calleeCompiled_heightsD', []),
    (DECH, 'calleeCompiled_heights0D', []),
    (DECH, 'MemDoneRestSD', F_HCS),
    (DECH, 'memDoneRest_of_SD', []),
    (DECH, 'SccLoopDataSD', F_LOOPDATA),
    (DECH, 'sccLoopData_of_SD', F_LDOF),
    (DECH, 'CalleeHSD', []),
    (DECH, 'calleeH_of_SD', []),
]

TAIL = '\n\nend Compiler\nend Formalization\n'

# Track K33 (2026-12-04, LEDGER 10.3 F8): the loop gate's CONCLUSION as a record (`SccLoopOut`),
# `calleeCompiled_sccDStr` from it, and the old hypothesis (the three member gates,
# `SccLoopAtAStr`) as the theorem `sccLoopOut_of_at` that gives it.  Applied to the converted text.
OUT_DEFS = """/-- **What the loop gate concludes at one rest where the loop of the SCC `S` runs** (track K33,
LEDGER 10.3 F8; the conclusion of `csi_gate_ranked_dec`, and of track I's `csi_gate_ranked_soft2T`,
with `env` the model's at the members): on the sample `[S [CODE JETS CALLS] JH [NR CR]]`
`+compile-scc-in` returns `[M [NARYU REST]]`, where `M` is the noun of a map of straights that
holds exactly the members' needs `s.ml` (`MlExact`; `env.need` at a member), `NARYU` is the
`+uni:by` of `NR'` and `M`, and the loop's last cache `[NR' REST]` holds the members' `sure`
(`env.sure`) and the loop's `QK` (it agrees with `env` outside the bells in progress and `S`, it
extends `x`, it keeps the rest predicate `R`, the members are missing in `NR'`).  It names no class
of nomm, no ring, no `sof` and no model of a run: a member whose `%done` nomm calls a registered
bell, holds a hint or a soft call is inside. -/
def SccLoopOut (env : CallEnv) (R : GenRest → Prop) (P : Noun → Prop) (S CODE JETS CALLS JH : Noun)
    (x : GenRest) (NR CR : Noun) : Prop :=
  ∃ (scc : List Noun) (s : St Noun NeedOrd), scc = tapList S ∧
    (∀ b ∈ scc, (s.ml b).isSome) ∧ (∀ k, k ∉ scc → s.ml k = none) ∧ (∀ b ∈ scc, (s.sure b).isSome) ∧
    (∀ b' : Bell, b'.toNoun ∈ scc →
      env.need b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → env.sure b' = v) ∧
    ∃ M NR' REST NARYU, MlExact s.ml M ∧ SureHolds scc s.sure (C NR' REST) ∧ QK env R P S x (C NR' REST) ∧
      IsMap mugF NR' ∧ IsMap mugF NARYU ∧ UniSpec NR' M NARYU ∧
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody
        = some (C M (C NARYU REST)) ∧
      ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun

/-- **The loop gate's conclusion from its hypotheses at the member gates** (`SccLoopAtAStr`: a
configuration that is the pill's, `Ranked`, the three `MemGate`s), at a rest where the loop runs
(`LoopRest`): `csi_gate_ranked_dec`, the sample facts from `SccsGood` and `AgreeIP`. -/
theorem sccLoopOut_of_at {env : CallEnv} {R : GenRest → Prop} {P : Noun → Prop} {SC0 S CODE JETS CALLS JH : Noun}
    {b : Bell} {x : GenRest} {NR CR : Noun} (hsg : SccsGood SC0)
    (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v)
    (hsc : getF mugF b.toNoun SC0 = some (C (A 0) S))
    (hnd : (∀ n, S ≠ C n (C (A 0) (A 0))) ∨ ∃ n, S = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hPS : ∀ k ∈ tapList S, ¬ P k) (hx : LoopRest env R P S x NR CR)
    (H : SccLoopAtAStr env R P S CODE JETS CALLS JH x NR CR) :
    SccLoopOut env R P S CODE JETS CALLS JH x NR CR := by
  obtain ⟨hA, hR, hcx, hmissS⟩ := hx
  obtain ⟨xc, xs, xf⟩ := x
  simp only at hcx
  subst hcx
  have hA0 := hA
  obtain ⟨hns, NR1, MO1, SC1, INL1, SU1, hc1, hnr, hsu, hag, hsa⟩ := hA
  simp only [cacheN, Noun.cell.injEq] at hc1
  obtain ⟨e1, e2⟩ := hc1
  subst e1 e2
  obtain ⟨hSset, hbS, hSmem⟩ := hsg _ _ hsc
  have hsuS : ∀ k ∈ tapList S, getF mugF k SU1 = some (A 0) := by
    intro k hk
    rcases getF_cases (k := k) hsu with h | ⟨v, hv⟩
    · exact h
    · obtain ⟨b', rfl⟩ := (hSmem k hk).2
      obtain ⟨-, u, hu⟩ := hsa b' v hv (hPS _ hk)
      rw [hmissS _ hk] at hu
      cases hu
  obtain ⟨c, r, outC, nout, hcfg, hmay, hdone, hmust, henv⟩ := H
  have hdone := hdone.at true
  have hmay := hmay.at false
  have hmust := fun TOP h keep => (hmust TOP h).at keep
  have hcs : c.scc = tapList S := hcfg.scc
  obtain ⟨s, hs, hsome, hout, M, NR', REST, NARYU, ⟨hLR, -⟩, hNR', hNU, hus, hgate, mD, hmD, -⟩ :=
    csi_gate_ranked_dec c r c.scc outC nout (QK env R P S ⟨C NR (C MO1 (C SC1 (C INL1 SU1))), xs, xf⟩)
      S CODE JETS CALLS JH NR (C MO1 (C SC1 (C INL1 SU1))) ⟨hSset, hcj.1, hcj.2, hnr⟩ ⟨_, hbS, hmissS _ hbS⟩ hnd hcfg
      (fun k hk => (hSmem k hk).2) hmay hdone St.empty hmust
      (fun CA h => by
        obtain ⟨⟨-, NR, MO, SC, INL, SU, hc, hm, -⟩, -⟩ := h
        exact ⟨NR, _, hc, hm⟩)
      (fun _ => rfl) ⟨SU1, by simp [nock_exec], fun k hk => Or.inr ⟨rfl, hsuS k (hcs ▸ hk)⟩⟩
      ⟨agreeIP_mono (fun k h => Or.inl h) hA0, ext_refl _, hR, NR, _, rfl, hmissS⟩
  exact ⟨c.scc, s, hcs, hsome, hout, compileSccIn_sure_some c _ _ s hs, henv s hs, M, NR', REST, NARYU, hLR.1,
    hLR.2.1, hLR.2.2.2, hNR', hNU, hus, hgate, mD, hmD⟩"""

F_OUT = [
    ('      SccLoopAtAStr env (RKD SC0 MO0 inl Pf) P S CODE JETS CALLS JH x NR CR) :\n    CalleeCompiledP',
     '      SccLoopOut env (RKD SC0 MO0 inl Pf) P S CODE JETS CALLS JH x NR CR) :\n    CalleeCompiledP', 1),
    ('  obtain ⟨c, r, outC, nout, hcfg, hmay, hdone, hmust, henv⟩ :=\n    hloop ',
     '  obtain ⟨scc, s, hcs, hsome, hout, hssome, henv\', M, NR\', REST, NARYU, hml, hsh,\n'
     '      ⟨hAq, hEq, hRq, NRq, RESTq, eq, hmissq⟩, hNR\', hNU, hus, hgate, mD, hmD⟩ :=\n    hloop ', 1),
    ('asked only at the rests where it runs, no `PrintId`,',
     'asked only at the rests where it runs, as the gate\'s conclusion `SccLoopOut` (track K33), no `PrintId`,', 1),
]
F_STEPOUT = [
    ('    exact sccLoopAtD_realStr env', '    exact sccLoopOut_of_at hsg hcj hsc hnd hPS hx (sccLoopAtD_realStr env', 1),
    ('hcall st keep b0 ML CACHE hb hL hIH', 'hcall st keep b0 ML CACHE hb hL hIH)', 1),
]


def cut(text, a, b):
    """Drop the text from the line that starts with `a` through the line that starts with `b`."""
    i = text.index(a)
    j = text.index(b, i)
    assert text.count(a) == 1 and text.count(b) == 1, (a, b)
    return text[:i] + text[j + len(b):]


parts = [convert(block(p, n), fx) for p, n, fx in ITEMS]
names = [n for _, n, _ in ITEMS]
i = names.index('calleeCompiled_sccD')
for old, new, count in F_OUT:
    parts[i] = sub(parts[i], old, new, count)
parts[i] = cut(parts[i], '  have hcs : c.scc = tapList S := hcfg.scc\n',
               '  obtain ⟨hml, hsh, -, hAq, hEq, hRq, NRq, RESTq, eq, hmissq⟩ := hLR\n')
parts[i] = cut(parts[i], '  have henv\' := henv s hs\n', '  have hssome := compileSccIn_sure_some c _ _ s hs\n')
parts.insert(i, OUT_DEFS)
j = names.index('calleeCompiled_stepHD') + 1
for old, new, count in F_STEPOUT:
    parts[j] = sub(parts[j], old, new, count)
(CDIR / 'CompSccOfStr.lean').write_text(HEAD + '\n\n'.join(parts) + TAIL)
print('ok')
