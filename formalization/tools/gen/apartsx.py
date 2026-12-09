"""Writes the `ApartS` lemmas of `[4 p]` and `[3 p]` (README Gaps 12.33) into
`lemmas/Ska/CompLOKSXUnary.lean`, from the openings of `lokS_four_run`
(`CompFourLS.lean`) and `lokS_three_run` (`CompThreeLS.lean`): the text up to
the operand's run, then the labels of the operand's result (`Rp.labs`), all
new.  The text is that of the declarations over a model of the run
(`lokS_four_runMd`, ...) mapped back to `runLC env`
(`tools/gen/lokclosure.py`, `original_text`).  Run from `formalization/`."""
import sys
sys.path.insert(0, 'tools/gen')
from lokclosure import original_text
D = 'lemmas/Ska/'


def cut(name, end, k=1):
    src = original_text(name)
    i = src.index('theorem ' + name + ' ')
    j = src.index(':= by\n', i) + len(':= by\n')
    assert src.count(end, j) >= k, (name, end)
    e = j
    for _ in range(k):
        e = src.index(end, e) + len(end)
    return src[i:j], src[j:e]


INTRO = ('  intro sup L th region g0 g1 nex hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce'
         ' hr\n')
NEW = '''
  refine apart_of_new fun e1 he1 hl => ?_
  obtain ⟨e, he, el⟩ := List.mem_map.mp hl
  rcases (Rp.labs e1 he1).1 with h0 | h0
  · rw [eR] at h0; cases h0
  · have := (hlab e he).1; have := CP.bo1; omega
'''

_, four = cut('lokS_four_run',
              '(flat_ofSure _) trivial (fun e he => by rw [eR] at he; cases he) h\n')
four_thm = '''/-- **`[4 p]` meets `ApartS`**: the operand runs under a goal with no entry,
so no result entry is at a goal label. -/
theorem apartS_four (env : CallEnv) {p : Nomm} {lib : Lib} {N : Needs} {P : Noun → Prop} {fb : Noun}
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) : ApartS (S := S) (Map := Map) env (Nomm.n4 p) := by
''' + INTRO + four + NEW

src3 = original_text('lokS_three_run')
i3 = src3.index('theorem lokS_three_run ')
j3 = src3.index(':= by\n', i3) + len(':= by\n')
b1 = src3.index('  · rw [runLC_n3_next, if_pos en] at hr\n', j3)
b2 = src3.index('  obtain ⟨r, o, gA, z, o\', g3, gE,', b1)
end3 = '(flat_ofSure _) trivial (fun e he => by rw [eR] at he; cases he) h\n'
e3 = src3.index(end3, b2) + len(end3)
three_thm = '''/-- **`[3 p]` meets `ApartS`**: where the goal asks nothing the operand runs
under the goal itself (its `ApartS`), and else under a goal with no entry. -/
theorem apartS_three (env : CallEnv) {p : Nomm} {lib : Lib} {N : Needs} {P : Noun → Prop} {fb : Noun}
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Ap : ApartS (S := S) (Map := Map) env p) :
    ApartS (S := S) (Map := Map) env (Nomm.n3 p) := by
''' + INTRO + src3[j3:b1] + '''  · rw [runLC_n3_next, if_pos en] at hr
    exact Ap hc b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr
''' + src3[b2:e3] + NEW

srcI = original_text('lokS_indirect_runF')
# the operand's kind is read in the old form here (`Kp` as `lokS_indirect_runF` stated it)
for o, nw in [('rw [(pp _), pure_apply] at k5', 'rw [pastL_pure _ _ pp, pure_apply] at k5'),
              ('Or.inr (Mp)⟩', 'Or.inr (totalC_of_minkEq Mp)⟩')]:
    assert srcI.count(o) == 1, o
    srcI = srcI.replace(o, nw)
iI = srcI.index('theorem lokS_indirect_runF ')
jI = srcI.index(':= by\n', iI) + len(':= by\n')
eI = srcI.index('  -- the `%nok` block and `+kerf`\n', jI)
ind_thm = '''/-- **The indirect call meets `ApartS`**: its result is the inner pair's,
run under a goal with no entry. -/
theorem apartS_indirect (env : CallEnv) {p q : Nomm} {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC2 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : (p.pure = true ∧ MinkEq lib P fb p) ∨ hinted env.cod p = some true)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Sq : LOKSF (S := S) (Map := Map) lib N env P fc q) :
    ApartS (S := S) (Map := Map) env (Nomm.n2 p q Option.none) := by
''' + INTRO + srcI[jI:eI] + '''  have eP : entries (ofSure (pairReg g2.re : Sure S)) = [] := entries_ofSure _
  refine apart_of_new fun e1 he1 hl => ?_
  obtain ⟨e, he, el⟩ := List.mem_map.mp hl
  rcases (R.labs e1 he1).1 with h0 | h0
  · rw [eP] at h0; cases h0
  · have := (hlab e he).1; omega
'''

src5 = original_text('lokS_five_run')
i5 = src5.index('theorem lokS_five_run ')
j5 = src5.index(':= by\n', i5) + len(':= by\n')
endp = 'k4 k5 k6 k7\n'
p1 = src5.index(endp, j5) + len(endp)
c2 = src5.index('  · -- the collapse, `+forl`, the block `[eqq r-p r-q z o\']`\n', p1)
p2 = src5.index(endp, c2) + len(endp)
NEW5 = '''    have eP : entries (ofSure (pairReg g0.re : Sure S)) = [] := entries_ofSure _
    refine apart_of_new fun e1 he1 hl => ?_
    obtain ⟨e, he, el⟩ := List.mem_map.mp hl
    rcases (Rp.labs e1 he1).1 with h0 | h0
    · rw [eP] at h0; cases h0
    · have := (hlab e he).1; omega
'''
five_thm = '''/-- **`[5 p q]` meets `ApartS`**: its result is the inner pair's, run under
a goal with no entry, in both cases of the goal. -/
theorem apartS_five (env : CallEnv) {p q : Nomm} {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : (p.pure = true ∧ MinkEq lib P fb p) ∨ hinted env.cod p = some true)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Sq : LOKSF (S := S) (Map := Map) lib N env P fc q) :
    ApartS (S := S) (Map := Map) env (Nomm.n5 p q) := by
''' + INTRO + src5[j5:p1] + NEW5 + src5[c2:p2] + NEW5

hdr = '''import lemmas.Ska.CompLOKSX

/-!
# `ApartS` of `[4 p]`, `[3 p]`, the indirect call and `[5 p q]` (README Gaps 12.33)

Generated by `tools/gen/apartsx.py` from the openings of `lokS_four_run`
`lokS_three_run`, `lokS_indirect_runF` and `lokS_five_run`.

* `apartS_four`, `lokSX_four`, `apartS_three`, `lokSX_three`, `apartS_indirect`,
  `lokSX_indirectF`, `apartS_five`, `lokSX_five`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

'''
tail = '''
theorem lokSX_four (lib : Lib) {N : Needs} (env : CallEnv) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) :
    LOKSX (S := S) (Map := Map) true lib N env P f (Nomm.n4 p) :=
  (lokS_four lib env M Sp).toX (apartS_four env Sp)

theorem lokSX_three (lib : Lib) {N : Needs} (env : CallEnv) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC3 lib P f fb) (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p)
    (Ap : ApartS (S := S) (Map := Map) env p) :
    LOKSX (S := S) (Map := Map) true lib N env P f (Nomm.n3 p) :=
  (lokS_three lib env M Sp).toX (apartS_three env Sp Ap)

theorem lokSX_indirectF (lib : Lib) {N : Needs} (env : CallEnv) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC2 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : (p.pure = true ∧ MinkEq lib P fb p) ∨ hinted env.cod p = some true)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Sq : LOKSF (S := S) (Map := Map) lib N env P fc q) :
    LOKSX (S := S) (Map := Map) false lib N env P f (Nomm.n2 p q Option.none) :=
  (lokS_indirectF lib env M hfb Kp Sp Sq).toX (apartS_indirect env M hfb Kp Sp Sq)

theorem lokSX_five (lib : Lib) {N : Needs} (env : CallEnv) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : (p.pure = true ∧ MinkEq lib P fb p) ∨ hinted env.cod p = some true)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Sq : LOKSF (S := S) (Map := Map) lib N env P fc q) :
    LOKSX (S := S) (Map := Map) true lib N env P f (Nomm.n5 p q) :=
  (lokS_five lib env M hfb Kp Sp Sq).toX (apartS_five env M hfb Kp Sp Sq)

end Comp
end SkaModel
end Formalization
'''
open(D + 'CompLOKSXUnary.lean', 'w').write(hdr + four_thm + '\n' + three_thm + '\n' + ind_thm + '\n' + five_thm + tail)
