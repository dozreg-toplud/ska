import lemmas.Link.Mold.CodeTab
import lemmas.Ska.PokeFlags

/-!
# `+eval-finalized` on the code table (helper k10)

The gate `+eval-finalized` (Hoon 1942) takes `[b=bell code=(map bell code-entry)]`: the code table is helper k3's
`CodeTab` (`lemmas/Link/Mold/CodeTab.lean`).  Its trap `nomm-loop` is the model's `PokeF.efGo` on the flag table
of the code table, `CodeTab.flags` (`pure:(~(got by code) b)`, `total:(~(got by code) b)` of the `%2` case: the
`+got:by` crashes where the bell is not there, the model's `none`).  The gate: `efFin`, the trap on `less.b` and
`nomm:(~(got by code) b)`.  `evalFin_efFin`: the model's `evalFin` (the flags only) is its second half.
-/

namespace Formalization
namespace Link

open Nock Pill SkaModel SkaModel.Comp SkaModel.Ana SkaModel.Bake Compiler Hoon

/-- `[pure total]:(~(got by code) b)`: the flags of the code table, by bell. -/
noncomputable def CodeTab.flags (c : CodeTab) : PokeF.FlagTab := fun b => (Treap.get c b).map (·.2)

/-- **`+eval-finalized`** on the code table: `[s pure total]` of the trap on `less.b` and the nomm of `b`. -/
noncomputable def efFin (c : CodeTab) (b : Bell) : Option (Sock × Bool × Bool) :=
  (CodeTab.nomm c b).bind (PokeF.efGo c.flags b.less)

/-- The model's `evalFin` (flags only) is the flags of `efFin`. -/
theorem evalFin_efFin (c : CodeTab) (b : Bell) :
    PokeF.evalFin (CodeTab.nomm c) c.flags b = (efFin c b).map (·.2) := by
  unfold PokeF.evalFin efFin
  cases CodeTab.nomm c b <;> simp

/-- `?&(a b)` of the model where it returns: `a` says no, or `a` says yes and `b` returns. -/
theorem andS_eq_some {a b : Option Bool} {v : Bool} :
    PokeF.andS a b = some v ↔ (a = some false ∧ v = false) ∨ (a = some true ∧ b = some v) := by
  rcases a with _ | _ | _ <;> simp [PokeF.andS, eq_comm]

/-! ## `+mean-konst` on the code table, and the model's `meanKonstF`

`+mean-konst` (Hoon 4603) runs `+eval-finalized` on `code.long-ska` and keeps `s` and `pure`: `meanKonstC`.  The
model's `meanKonstF` runs the trap on a flag table with every `total` at `|` (`dropT`).  The `total` halves decide
how far the `?&` of the `%2` and `%5` cases run, so the two may differ where one of them crashes; where the code
table's run returns, the other returns the same sock and `pure` (`efGo_dropT`), so `meanKonstC_meanKonstF`. -/

/-- `+mean-konst` on the code table (helper k10, the coordinator's ruling (a) of 2026-12-23). -/
noncomputable def meanKonstC (c : CodeTab) (b : Bell) : Option (Option Noun) :=
  (efFin c b).map fun r => if r.2.1 then known r.1 else Option.none

/-- The flag table with every `total` at `|`. -/
def dropT (ft : PokeF.FlagTab) : PokeF.FlagTab := fun c => (ft c).map fun x => (x.1, false)

/-- `r'` against `r`: the same sock and `pure`, a `total` no larger. -/
def Agr (r' r : Sock × Bool × Bool) : Prop := r'.1 = r.1 ∧ r'.2.1 = r.2.1 ∧ (r'.2.2 = true → r.2.2 = true)

theorem band_imp {a a' b b' : Bool} (ha : a' = true → a = true) (hb : b' = true → b = true) :
    (a' && b') = true → (a && b) = true := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

theorem andS_mono_eq {a a' b b' : Option Bool} {v : Bool} (ha : ∀ x, a = some x → a' = some x)
    (hb : b = some v → b' = some v) (h : PokeF.andS a b = some v) : PokeF.andS a' b' = some v := by
  rcases andS_eq_some.mp h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · rw [ha _ h1]; rfl
  · rw [ha _ h1]; exact hb h2

theorem andS_mono_le {a a' b b' : Option Bool} {v : Bool}
    (ha : ∀ x, a = some x → ∃ x', a' = some x' ∧ (x' = true → x = true))
    (hb : b = some v → ∃ v', b' = some v' ∧ (v' = true → v = true)) (h : PokeF.andS a b = some v) :
    ∃ v', PokeF.andS a' b' = some v' ∧ (v' = true → v = true) := by
  rcases andS_eq_some.mp h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · obtain ⟨x', h3, h4⟩ := ha _ h1
    cases x'
    · exact ⟨false, by rw [h3]; rfl, fun h => absurd h (by simp)⟩
    · exact absurd (h4 rfl) (by simp)
  · obtain ⟨x', h3, _⟩ := ha _ h1
    cases x'
    · exact ⟨false, by rw [h3]; rfl, fun h => absurd h (by simp)⟩
    · rw [h3]; exact hb h2

theorem lift_pure {o o' : Option (Sock × Bool × Bool)} (H : ∀ r, o = some r → ∃ r', o' = some r' ∧ Agr r' r) :
    ∀ x, o.map (·.2.1) = some x → o'.map (·.2.1) = some x := by
  intro x h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', h1, _, h2, _⟩ := H r hr
  rw [h1]; simp [h2]

theorem lift_tot {o o' : Option (Sock × Bool × Bool)} (H : ∀ r, o = some r → ∃ r', o' = some r' ∧ Agr r' r) :
    ∀ x, o.map (·.2.2) = some x → ∃ x', o'.map (·.2.2) = some x' ∧ (x' = true → x = true) := by
  intro x h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', h1, _, _, h3⟩ := H r hr
  exact ⟨r'.2.2, by rw [h1]; rfl, h3⟩

/-- The `%2` case: the two `?&` lines on the results `op`, `oq` of the parts and the callee's flags `ip`, `it`. -/
theorem agr_and3 {op op' oq oq' : Option (Sock × Bool × Bool)} {ip ip' it it' : Option Bool}
    (Hp : ∀ r, op = some r → ∃ r', op' = some r' ∧ Agr r' r) (Hq : ∀ r, oq = some r → ∃ r', oq' = some r' ∧ Agr r' r)
    (hip : ∀ x, ip = some x → ip' = some x) (hit : ∀ x, it = some x → ∃ x', it' = some x' ∧ (x' = true → x = true))
    {r : Sock × Bool × Bool}
    (h : (PokeF.andS (op.map (·.2.1)) (PokeF.andS (oq.map (·.2.1)) ip)).bind (fun pu =>
      (PokeF.andS (op.map (·.2.2)) (PokeF.andS (oq.map (·.2.2)) it)).map fun to => (Sock.dunno, pu, to)) = some r) :
    ∃ r', (PokeF.andS (op'.map (·.2.1)) (PokeF.andS (oq'.map (·.2.1)) ip')).bind (fun pu =>
      (PokeF.andS (op'.map (·.2.2)) (PokeF.andS (oq'.map (·.2.2)) it')).map fun to => (Sock.dunno, pu, to)) = some r'
      ∧ Agr r' r := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨pu, hpu, to, hto, rfl⟩ := h
  have hpu' := andS_mono_eq (lift_pure Hp) (andS_mono_eq (lift_pure Hq) (hip _)) hpu
  obtain ⟨to', hto', hle⟩ := andS_mono_le (lift_tot Hp) (fun h => andS_mono_le (lift_tot Hq) (hit _) h) hto
  exact ⟨(Sock.dunno, pu, to'), by rw [hpu']; dsimp only [Option.bind]; rw [hto']; rfl, rfl, rfl, hle⟩

/-- The `%5` case. -/
theorem agr_and2 {op op' oq oq' : Option (Sock × Bool × Bool)}
    (Hp : ∀ r, op = some r → ∃ r', op' = some r' ∧ Agr r' r) (Hq : ∀ r, oq = some r → ∃ r', oq' = some r' ∧ Agr r' r)
    {r : Sock × Bool × Bool}
    (h : (PokeF.andS (op.map (·.2.1)) (oq.map (·.2.1))).bind (fun pu =>
      (PokeF.andS (op.map (·.2.2)) (oq.map (·.2.2))).map fun to => (Sock.dunno, pu, to)) = some r) :
    ∃ r', (PokeF.andS (op'.map (·.2.1)) (oq'.map (·.2.1))).bind (fun pu =>
      (PokeF.andS (op'.map (·.2.2)) (oq'.map (·.2.2))).map fun to => (Sock.dunno, pu, to)) = some r' ∧ Agr r' r := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨pu, hpu, to, hto, rfl⟩ := h
  have hpu' := andS_mono_eq (lift_pure Hp) (lift_pure Hq _) hpu
  obtain ⟨to', hto', hle⟩ := andS_mono_le (lift_tot Hp) (lift_tot Hq _) hto
  exact ⟨(Sock.dunno, pu, to'), by rw [hpu']; dsimp only [Option.bind]; rw [hto']; rfl, rfl, rfl, hle⟩

/-- **Where the trap on a flag table returns, the trap on the same table with no `total` returns the same sock
and `pure`.** -/
theorem efGo_dropT (ft : PokeF.FlagTab) : ∀ (n : Nomm) (sub : Sock) (r : Sock × Bool × Bool),
    PokeF.efGo ft sub n = some r → ∃ r', PokeF.efGo (dropT ft) sub n = some r' ∧ Agr r' r := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rp, hp, rq, hq, rfl⟩ := h
    obtain ⟨rp', hp', e1, e2, e3⟩ := ihp sub rp hp
    obtain ⟨rq', hq', f1, f2, f3⟩ := ihq sub rq hq
    refine ⟨(So.knit rp'.1 rq'.1, rp'.2.1 && rq'.2.1, rp'.2.2 && rq'.2.2), by simp [PokeF.efGo, hp', hq'], ?_, ?_, ?_⟩
    · show So.knit rp'.1 rq'.1 = So.knit rp.1 rq.1
      rw [e1, f1]
    · show (rp'.2.1 && rq'.2.1) = (rp.2.1 && rq.2.1)
      rw [e2, f2]
    · exact band_imp e3 f3
  | n0 p =>
    intro sub r h
    exact ⟨r, by simpa only [PokeF.efGo] using h, rfl, rfl, id⟩
  | n1 p =>
    intro sub r h
    exact ⟨r, by simpa only [PokeF.efGo] using h, rfl, rfl, id⟩
  | n2 p q info ihp ihq =>
    intro sub r h
    cases info with
    | none =>
      simp only [PokeF.efGo] at h ⊢
      exact agr_and3 (ihp sub) (ihq sub) (fun x hx => hx) (fun x hx => ⟨x, hx, id⟩) h
    | some i =>
      simp only [PokeF.efGo] at h ⊢
      refine agr_and3 (ihp sub) (ihq sub) ?_ ?_ h
      · intro x hx
        simpa [dropT, Option.map_map, Function.comp_def] using hx
      · intro x hx
        obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨false, by simp [dropT, hy], fun h => absurd h (by simp)⟩
  | n3 p ihp =>
    intro sub r h
    simp only [PokeF.efGo, Option.map_eq_some_iff] at h
    obtain ⟨rp, hp, rfl⟩ := h
    obtain ⟨rp', hp', _, e2, e3⟩ := ihp sub rp hp
    exact ⟨(Sock.dunno, rp'.2.1, rp'.2.2), by simp [PokeF.efGo, hp'], rfl, e2, e3⟩
  | n4 p =>
    intro sub r h
    exact ⟨r, by simpa only [PokeF.efGo] using h, rfl, rfl, id⟩
  | n5 p q ihp ihq =>
    intro sub r h
    simp only [PokeF.efGo] at h ⊢
    exact agr_and2 (ihp sub) (ihq sub) h
  | n6 a q s _ ihq ihs =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ry, hy, rn, hn, rfl⟩ := h
    obtain ⟨ry', hy', e1, _, _⟩ := ihq sub ry hy
    obtain ⟨rn', hn', f1, _, _⟩ := ihs sub rn hn
    refine ⟨(So.purr ry'.1 rn'.1, false, false), by simp [PokeF.efGo, hy', hn'], ?_, rfl, id⟩
    show So.purr ry'.1 rn'.1 = So.purr ry.1 rn.1
    rw [e1, f1]
  | n7 p q ihp ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rp, hp, rq, hq, rfl⟩ := h
    obtain ⟨rp', hp', e1, e2, e3⟩ := ihp sub rp hp
    obtain ⟨rq', hq', f1, f2, f3⟩ := ihq rp.1 rq hq
    refine ⟨(rq'.1, rp'.2.1 && rq'.2.1, rp'.2.2 && rq'.2.2), by simp [PokeF.efGo, hp', e1, hq'], f1, ?_, ?_⟩
    · show (rp'.2.1 && rq'.2.1) = (rp.2.1 && rq.2.1)
      rw [e2, f2]
    · exact band_imp e3 f3
  | n10 a v q ihv ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨don, hd, rec, hr, got, hg, s, hs, rfl⟩ := h
    obtain ⟨don', hd', e1, e2, e3⟩ := ihv sub don hd
    obtain ⟨rec', hr', f1, f2, f3⟩ := ihq sub rec hr
    refine ⟨(s, rec'.2.1 && don'.2.1 && got, rec'.2.2 && don'.2.2 && got), ?_, rfl, ?_, ?_⟩
    · simp [PokeF.efGo, hd', hr', f1, e1, hg, hs]
    · show (rec'.2.1 && don'.2.1 && got) = (rec.2.1 && don.2.1 && got)
      rw [e2, f2]
    · exact band_imp (band_imp f3 e3) id
  | n11s tag q body ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.map_eq_some_iff] at h
    obtain ⟨rq, hq, rfl⟩ := h
    obtain ⟨rq', hq', e1, _, e3⟩ := ihq sub rq hq
    exact ⟨(rq'.1, false, rq'.2.2), by simp [PokeF.efGo, hq'], e1, rfl, e3⟩
  | n11d tag hn q body ihh ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨tok, ht, fol, hf, rfl⟩ := h
    obtain ⟨tok', ht', e1, e2, e3⟩ := ihh sub tok ht
    obtain ⟨fol', hf', f1, f2, f3⟩ := ihq sub fol hf
    refine ⟨(fol'.1, Bake.hintFree tag && tok'.2.1 && fol'.2.1, tok'.2.2 && fol'.2.2), by simp [PokeF.efGo, ht', hf'], f1, ?_, ?_⟩
    · show (Bake.hintFree tag && tok'.2.1 && fol'.2.1) = (Bake.hintFree tag && tok.2.1 && fol.2.1)
      rw [e2, f2]
    · exact band_imp e3 f3
  | n12 p q =>
    intro sub r h
    exact ⟨r, by simpa only [PokeF.efGo] using h, rfl, rfl, id⟩
  | mean p bl q body k ihp ihq =>
    intro sub r h
    simp only [PokeF.efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨tok, ht, fol, hf, rfl⟩ := h
    obtain ⟨tok', ht', e1, e2, e3⟩ := ihp sub tok ht
    obtain ⟨fol', hf', f1, f2, f3⟩ := ihq sub fol hf
    refine ⟨(fol'.1, tok'.2.1 && fol'.2.1, tok'.2.2 && fol'.2.2), by simp [PokeF.efGo, ht', hf'], f1, ?_, ?_⟩
    · show (tok'.2.1 && fol'.2.1) = (tok.2.1 && fol.2.1)
      rw [e2, f2]
    · exact band_imp e3 f3

/-- **The twin and the model agree where the twin returns** (no hypothesis): `+mean-konst` on the code table
returning `v` means the model's `meanKonstF` on its nomms and `pure` flags returns `v`. -/
theorem meanKonstC_meanKonstF (c : CodeTab) (b : Bell) (v : Option Noun) (h : meanKonstC c b = some v) :
    PokeF.meanKonstF (CodeTab.nomm c) (CodeTab.pure c) b = some v := by
  unfold meanKonstC efFin at h
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := h
  have hft : (fun d => (CodeTab.pure c d).map fun p => (p, false)) = dropT c.flags := by
    funext d
    simp only [CodeTab.pure, dropT, CodeTab.flags, Option.map_map, Function.comp_def]
  obtain ⟨r', hr', e1, e2, _⟩ := efGo_dropT c.flags n b.less r hr
  unfold PokeF.meanKonstF
  rw [hn, hft]
  simp only [Option.bind_some, hr', Option.map_some, e1, e2]

/-- `l2_cases_hyp` with disjunctions too: the first hypothesis that is a conjunction, a witness or a disjunction AS
WRITTEN is taken apart (the cases of `andS_eq_some`). -/
elab "k10_cases" : tactic => Lean.Elab.Tactic.withMainContext do
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    if t.isAppOf ``Exists || t.isAppOf ``And || t.isAppOf ``Or then
      let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases d.fvarId
      Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
      return
  Lean.throwError "k10_cases: no conjunction, witness or disjunction among the hypotheses"

end Link
end Formalization

#print axioms Formalization.Link.evalFin_efFin
#print axioms Formalization.Link.meanKonstC_meanKonstF
