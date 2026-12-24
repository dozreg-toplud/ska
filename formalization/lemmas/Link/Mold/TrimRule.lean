import lemmas.Link.Mold.TrimLink
import lemmas.Pill.Facts
import lemmas.Hoon.Lists

/-!
# The join rule of `+trim-trace-hints`: the gate of its `+rep:by`, by hand (track TRM, run one)

    =.  unsafe
      %-  ~(rep by open)
      |=  [[k=key n=@ud] acc=_unsafe]
      ?:  (levy pre |=(m=(map key @ud) =(n (~(gut by m) k 0))))  acc
      (~(put in acc) k)

The gate handed to `+rep:by` and the gate it hands to `+levy` are bells with no arm name, behind the library's
loops; `+rep:by` is held out of the rows of a grown table, so the scripts give these two no row.  Their formulas
(`ruleGateF`, `ruleLevyF`: written by `S/trm/gatedef.py` from the constant in the nomm of the walk's bell) are
run here over `nock` with the library's links (`ruleLevy_nock`, `ruleGate_nock`), and `ruleK_l2` is the whole
call of `+rep:by` as the walk's run has it: the twin's `ruleT`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- The gate handed to `+levy` in the join rule: `|=(m=(map key @ud) =(n (~(gut by m) k 0)))`. -/
def ruleLevyF : Noun :=
  (C (A 5) (C (C (A 0) (A 121)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2))))))))))

/-- The gate of the `+rep:by` of the join rule (Hoon 9320), with the gate of `+levy` in it. -/
def ruleGateF : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) ruleLevyF) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))))))

/-- A fold of a total step in `Option` is the fold. -/
theorem foldlM_someK {α σ : Type} (g : σ → α → σ) : ∀ (l : List α) (s : σ),
    l.foldlM (fun s p => some (g s p)) s = some (l.foldl g s)
  | [], _ => rfl
  | a :: l, s => by simp [foldlM_someK g l]

/-- The gate of `+levy` on a map of `pre`: whether the count of `k` there is `n`.  Its context is the gate of the
`+rep:by` with the sample `[[k n] acc]`. -/
theorem ruleLevy_nock (lib : Lib) (m : KCnt) (k : Opt.TKey) (n : Nat) {G accN S6 : Noun}
    (hl2 : slot? 33554431 S6 = some layer2) :
    nock (C ruleLevyF (C (Treap.toNoun (M := FinMap) A m) (C G (C (C (C (tkeyNoun k) (A n)) accN) S6)))) ruleLevyF
      = some (flag (decide (n = kcntAt m k))) := by
  have hg := nock_of_minkR (gutByK_l2 lib m k (A 0) [])
  have hby : slot? 6103 layer2 = some by.arm := by.arm_at
  have hgut : ∀ x, slot? 1531 (C by.battery x) = some by.gut.arm := by.gut.arm_at
  conv => lhs; arg 2; unfold ruleLevyF
  by_cases h : n = kcntAt m k <;> simp [nock_exec, eqCode, hl2, hby, hgut, hg, h, flag]

/-- The gate of the `+rep:by` on a pair `[k n]` of `open` and the set `acc`: the twin's `ruleStepT`. -/
theorem ruleGate_nock (lib : Lib) (pre : List KCnt) (k : Opt.TKey) (n : Nat) (acc : KSet) {opnN rest : Noun}
    (hl2 : slot? 8388607 rest = some layer2) :
    nock (C ruleGateF (C (C (C (tkeyNoun k) (A n)) (Treap.setNoun acc))
        (C opnN (C (listNoun (Treap.toNoun (M := FinMap) A) pre) rest)))) ruleGateF
      = some (Treap.setNoun (ruleStepT pre k n acc)) := by
  have hlevy : slot? 12220 layer2 = some levy.arm := levy.arm_at
  have hin : slot? 6102 layer2 = some in.arm := in.arm_at
  have hput : ∀ x, slot? 84 (C in.battery x) = some in.put.arm := in.put.arm_at
  have hp := nock_of_minkR (putInK_l2 lib acc k (A 0) [])
  have hlv := nock_of_minkR (levy_l2 lib (Treap.toNoun (M := FinMap) A) (fun m => decide (n = kcntAt m k))
    (L := pre) (bp := ruleLevyF) (bs := A 0)
    (bc := C ruleGateF (C (C (C (tkeyNoun k) (A n)) (Treap.setNoun acc))
      (C opnN (C (listNoun (Treap.toNoun (M := FinMap) A) pre) rest))))
    (c := layer2) rfl
    (fun m _ gul tr => minkR_of_nock lib gul tr (ruleLevy_nock lib m k n (by simp [nock_exec, hl2]))) (A 0) [])
  unfold ruleStepT
  conv => lhs; arg 2; unfold ruleGateF
  cases h : pre.all (fun m => decide (n = kcntAt m k)) <;>
    (rw [h] at hlv; simp [nock_exec, eqCode, hl2, hlevy, hin, hput, hp, hlv, flag])

/-- **The join rule**: the call of `+rep:by` over `open` with the gate as the run has it (`hRG`: it is
`ruleGateF`), in the context `[open pre ..]` of the walk: the twin's `ruleT`. -/
theorem ruleK_l2 (lib : Lib) (pre : List KCnt) (opn : KCnt) (uns : KSet) {RG e opnN rest ctx : Noun}
    (hRG : RG = ruleGateF) (hl2 : slot? 8388607 rest = some layer2) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C RG (C (C e (Treap.setNoun uns))
        (C opnN (C (listNoun (Treap.toNoun (M := FinMap) A) pre) rest))))
        (C by.battery (C (Treap.toNoun (M := FinMap) A opn) ctx)))) by.rep.battery
      = some (Tone.zero (Treap.setNoun (ruleT pre opn uns))) := by
  subst hRG
  refine repByT_l2 lib A Treap.setNoun (fun p s => some (ruleStepT pre p.1 p.2 s)) (fun _ => True) ?_ rfl rfl
    trivial (fun _ _ _ _ _ => trivial) ?_ gul tr
  · unfold ruleT
    exact foldlM_someK (fun acc (p : Opt.TKey × Nat) => ruleStepT pre p.1 p.2 acc) _ _
  · intro p _ s s' _ h gul tr
    cases h
    exact minkR_of_nock lib gul tr (ruleGate_nock lib pre p.1 p.2 s hl2)

#print axioms ruleLevy_nock
#print axioms ruleGate_nock
#print axioms ruleK_l2

end Link
end Formalization
