import proofs.Total.ScanTab
import proofs.Sound.Analysis.PokeFlags
import proofs.Sound.Analysis.KnowMeets

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The SCC loop of `+ska-poke` returns

The SCC loop at the end of `+ska-poke` (Hoon 2131 to 2164) writes the flags `[pure total]` of the new bells: for
each SCC, callees' SCCs first, every member is put with `[| |]`, then each member gets `(eval-finalized b acc)`.
`+eval-finalized` (Hoon 2203) crashes at a `%10` of axis `0` (the assert of `+have`, `+darn:so`) and at a callee
with no entry (`+got:by`).  The model is `sccLoop`, `sccStep`, `evalFin`, `efGo` of `proofs/Sound/Analysis/PokeFlags.lean`.

* `efGo_ret`: the trap `nomm-loop` returns on a well-formed subject sock (`WellFormed`: no part is a cell cape
  over atom data, on which `+fold-dark` crashes) and a nomm with no `%10` at axis `0` whose callees all have flags;
* `sccStep_ret`: one SCC of the loop returns and gives flags to exactly the old bells and its members;
* **`sccLoop_ret`**: the loop returns on ANY list of lists of bells in which every callee of a member has flags
  already, or is a member of the same list, or of an earlier one ("callees first"), and it gives flags to exactly
  the bells that had them and the bells of the list.

The statement is on the list alone, so it serves the loop of one poke (the list is `(flop (tarjan ..))` on the
new code, the flags those of `code.long-ska`) and the loop over a whole table from no flags.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Bake Formalization.SkaModel.PokeF

/-- `+have` with its assert returns at every axis but `0`. -/
theorem haveO_ret (s : Sock) {a : Nat} (h : a ≠ 0) : haveO s a = some (haveAx s a) := by
  simp [haveO, h]

/-- `+pull:so` returns at every axis but `0`. -/
theorem pull_ret (s : Sock) {a : Nat} (h : a ≠ 0) : ∃ t, So.pull s a = some t := by
  unfold So.pull
  cases s <;> simp [h]

/-- **`+eval-finalized`'s trap returns** on a well-formed subject sock and a nomm with no `%10` at axis `0` whose
callees all have flags. -/
theorem efGo_ret (ft : FlagTab) :
    ∀ (n : Nomm) (s : Sock), WellFormed s → NoEdit0 n → (∀ c ∈ callB n, ∃ p, ft c = some p) →
      ∃ r, efGo ft s n = some r := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hp, hq]
  | n0 p =>
    intro s _ _ _
    by_cases h : p = 0
    · simp [efGo, h]
    · obtain ⟨t, ht⟩ := pull_ret s h
      simp [efGo, h, ht, haveO_ret s h]
  | n1 p => intro s _ _ _; exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro s hs hn hi
    cases info with
    | none =>
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
    | some i =>
      obtain ⟨b, k, a⟩ := i
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
      obtain ⟨⟨x1, x2⟩, hx⟩ := hi b (by simp [callB])
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases x1 <;> cases x2 <;> simp [efGo, hp, hq, andS, hx]
  | n3 p ihp =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hp]
  | n4 p _ => intro s _ _ _; exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
  | n6 p q r _ ihq ihr =>
    intro s hs hn hi
    obtain ⟨rq, hq⟩ := ihq s hs hn.2.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rr, hr⟩ := ihr s hs hn.2.2 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨t, ht⟩ := foldDark_some (wf_purr (efGo_wf ft q s rq hs hq) (efGo_wf ft r s rr hs hr))
    simp [efGo, hq, hr, ht]
  | n7 p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rq, hq⟩ := ihq rp.1 (efGo_wf ft p s rp hs hp) hn.2 (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hp, hq]
  | n10 a v q ihv ihq =>
    intro s hs hn hi
    obtain ⟨rv, hv⟩ := ihv s hs hn.2.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2.2 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨d, hd⟩ := darn_some rq.1 rv.1 hn.1
    obtain ⟨t, ht⟩ := foldDark_some (wf_darn (efGo_wf ft q s rq hs hq) (efGo_wf ft v s rv hs hv) hd)
    simp [efGo, hv, hq, haveO_ret _ hn.1, hd, ht]
  | n11s tag q body ihq =>
    intro s hs hn hi
    obtain ⟨rq, hq⟩ := ihq s hs hn (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hq]
  | n11d tag hh q body ihh ihq =>
    intro s hs hn hi
    obtain ⟨rh, hh'⟩ := ihh s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hh', hq]
  | n12 p q _ _ => intro s _ _ _; exact ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [callB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [callB, hc]))
    simp [efGo, hp, hq]

/-- The step of the fold of one SCC. -/
def efStep (nm : Bell → Option Nomm) (acc : Option FlagTab) (b : Bell) : Option FlagTab :=
  acc.bind fun f => (evalFin nm f b).map fun pt => fun c => if c = b then some pt else f c

/-- The fold of one SCC returns and keeps the set of bells with flags, when every member has flags, a well-formed
sock, a nomm with no `%10` at axis `0`, and callees with flags. -/
theorem efFold_ret (nm : Bell → Option Nomm) (D : Bell → Prop) :
    ∀ (l : List Bell) (f : FlagTab), (∀ c, (∃ p, f c = some p) ↔ D c) →
      (∀ b ∈ l, D b ∧ WellFormed b.less ∧ ∃ n, nm b = some n ∧ NoEdit0 n ∧ ∀ c ∈ callB n, D c) →
      ∃ G, l.foldl (efStep nm) (some f) = some G ∧ ∀ c, (∃ p, G c = some p) ↔ D c
  | [], f, hf, _ => ⟨f, rfl, hf⟩
  | b :: l, f, hf, hl => by
    obtain ⟨hDb, hwb, n, hn, hax, hc⟩ := hl b List.mem_cons_self
    obtain ⟨r, hr⟩ := efGo_ret f n b.less hwb hax (fun c hcc => (hf c).mpr (hc c hcc))
    have e : (b :: l).foldl (efStep nm) (some f) =
        l.foldl (efStep nm) (some fun c => if c = b then some r.2 else f c) := by
      simp [efStep, evalFin, hn, hr]
    rw [e]
    refine efFold_ret nm D l _ (fun c => ?_) (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
    by_cases h : c = b
    · subst h; simp [hDb]
    · simp only [h, ite_false]; exact hf c

/-- **One SCC of the loop returns**: its members get flags, the others keep theirs. -/
theorem sccStep_ret (nm : Bell → Option Nomm) (ft : FlagTab) (S : List Bell)
    (h : ∀ b ∈ S, WellFormed b.less ∧
      ∃ n, nm b = some n ∧ NoEdit0 n ∧ ∀ c ∈ callB n, (∃ p, ft c = some p) ∨ c ∈ S) :
    ∃ G, sccStep nm ft S = some G ∧ ∀ c, (∃ p, G c = some p) ↔ ((∃ p, ft c = some p) ∨ c ∈ S) := by
  have hf : ∀ c, (∃ p, (fun c => if c ∈ S then some (false, false) else ft c : FlagTab) c = some p) ↔
      ((∃ p, ft c = some p) ∨ c ∈ S) := by
    intro c
    by_cases hc : c ∈ S <;> simp [hc]
  exact efFold_ret nm (fun c => (∃ p, ft c = some p) ∨ c ∈ S) S _ hf
    (fun b hb => ⟨Or.inr hb, (h b hb).1, (h b hb).2⟩)

/-- **The SCC loop returns** on a list of lists of bells, callees first: every member has a well-formed sock and a
nomm with no `%10` at axis `0`, and every callee of a member (a direct call or a `%mean`) has flags before the
loop, or is a member of the same list or of an earlier one.  The loop gives flags to exactly the bells that had
them and the bells of the list. -/
theorem sccLoop_ret (nm : Bell → Option Nomm) :
    ∀ (L : List (List Bell)) (ft : FlagTab),
      (∀ D S rest, L = D ++ S :: rest → ∀ b ∈ S, WellFormed b.less ∧ ∃ n, nm b = some n ∧ NoEdit0 n ∧
        ∀ c ∈ callB n, (∃ p, ft c = some p) ∨ c ∈ S ∨ c ∈ D.flatten) →
      ∃ G, sccLoop nm ft L = some G ∧ ∀ c, (∃ p, G c = some p) ↔ ((∃ p, ft c = some p) ∨ c ∈ L.flatten)
  | [], ft, _ => ⟨ft, rfl, fun c => by simp⟩
  | S :: l, ft, h => by
    obtain ⟨G1, h1, hG1⟩ := sccStep_ret nm ft S (fun b hb => by
      obtain ⟨hwb, n, hn, hax, hc⟩ := h [] S l rfl b hb
      exact ⟨hwb, n, hn, hax, fun c hcc => (hc c hcc).elim Or.inl (fun x => x.elim Or.inr (by simp))⟩)
    obtain ⟨G, h2, hG⟩ := sccLoop_ret nm l G1 (fun D S' rest e b hb => by
      obtain ⟨hwb, n, hn, hax, hc⟩ := h (S :: D) S' rest (by rw [e]; rfl) b hb
      refine ⟨hwb, n, hn, hax, fun c hcc => ?_⟩
      rcases hc c hcc with h0 | h0 | h0
      · exact Or.inl ((hG1 c).mpr (Or.inl h0))
      · exact Or.inr (Or.inl h0)
      · simp only [List.flatten_cons, List.mem_append] at h0
        exact h0.elim (fun x => Or.inl ((hG1 c).mpr (Or.inr x))) (fun x => Or.inr (Or.inr x)))
    refine ⟨G, by simp [sccLoop, h1, h2], fun c => ?_⟩
    rw [hG c, hG1 c]
    simp only [List.flatten_cons, List.mem_append, or_assoc]

/-- A nomm that satisfies `Annot` has no `%10` at axis `0`. -/
theorem annot_noAx0' {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {n : Nomm}
    (h : Annot lib code P f n) : NoEdit0 n := by
  induction h <;> simp_all [NoEdit0]

end Formalization.SkaModel.Total
