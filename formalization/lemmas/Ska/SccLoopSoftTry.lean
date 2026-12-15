import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.SccLoopSoftFin
import lemmas.Ska.CompDirectM
import lemmas.Ska.SofModel
import lemmas.Ska.Opt
import lemmas.Ska.CoerceSoft
import lemmas.Run.Model.Ska.SccLoopSoftTry

/-! # `+soft-emit` with tries, `finishLFCS2` (README Gaps 21.20)

`softEmitT` (`SccLoopSoftFin.lean`) gives `none` where `+soft-emit` (line 5323) would make a
try.  `softEmit` here is the whole arm (`%tail` and `%call`, with the ring `rin`; since track I9
the kind `%mean`, `softEmitMean`), line by line:
* `+soft-cut` (line 5610) with `+soft-axis` / `+soft-pair` (lines 5558, 5584) and `+sure-at`
  (line 7682): a cell or `%both` that is not under one place of the callee's subject, or that
  the callee reads first thing, is fetched with `%cel` / `%hed` / `%tal` (registers by `re`);
* the moves of `tops` (`softMoves`) and the tries (`softTriesP`: `%both` cut to its pair);
* `+soft-cons` (`softConsM` of `Ska/CoerceSoft.lean`): the callee's subject in `rub`, from `tops`
  (`+malt`: the last entry wins), the registers of the need, and the sock's data where the need is
  `%none`;
* the subject-version call `pes` (`%jsp` for `%tail`; for `%call` the merge block, `%cal` into
  `plain`, `%csl`), `fail` (`+emit`, a plain `+oo` label);
* `+soft-free` (line 5490; fuel `softFuel`, `2 K + 2` for the `K` blocks of `gen`, which the walk
  never runs out of, `softFreeF_fuel`): on `&` the tries by
  `+mono-try-call` in front of the bond's last hop, on `|` the flag path (`softFlag`, the arm
  `flag` of line 5361 with `+soft-try` line 5517). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
















/-- The potential of the walk of `+soft-free`: the entries left to pop and twice the blocks not
yet seen. -/
def softPot [HoonMapKeys Map] (bs : Map Blob) (todo seen : List Nat) : Nat :=
  todo.length + 2 * ((HoonMapKeys.keys bs).filter fun k => decide (k ∉ seen)).length

theorem finNext_length (t : Termin) : (finNext t).length ≤ 2 := by
  cases t <;> simp [finNext]

theorem filter_len_mono (p q : Nat → Bool) (h : ∀ k, p k = true → q k = true) :
    ∀ l : List Nat, (l.filter p).length ≤ (l.filter q).length
  | [] => by simp
  | y :: ys => by
    have := filter_len_mono p q h ys
    cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> first | omega | (have := h y hp; simp_all)

/-- Seeing one more key that is not yet seen takes one off the count of the unseen. -/
theorem filter_unseen_lt (l : List Nat) (seen : List Nat) (i : Nat) (hi : i ∈ l) (hs : i ∉ seen) :
    (l.filter fun k => decide (k ∉ i :: seen)).length < (l.filter fun k => decide (k ∉ seen)).length := by
  induction l with
  | nil => simp at hi
  | cons y ys ih =>
    have hle := filter_len_mono (fun k => decide (k ∉ i :: seen)) (fun k => decide (k ∉ seen))
      (fun k hk => by simp at hk ⊢; exact hk.2) ys
    rw [List.filter_cons, List.filter_cons]
    by_cases hy : y = i
    · subst hy
      have h1 : decide (y ∉ y :: seen) = false := by simp
      have h2 : decide (y ∉ seen) = true := by simp [hs]
      rw [h1, h2]
      simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
      omega
    · have hi' : i ∈ ys := by
        rcases List.mem_cons.1 hi with e | e
        · exact absurd e.symm hy
        · exact e
      have := ih hi'
      have h1 : decide (y ∉ i :: seen) = decide (y ∉ seen) := by simp [hy]
      rw [h1]
      cases decide (y ∉ seen) <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- One step of the walk at a new block lowers the potential. -/
theorem softPot_step [HoonMapKeys Map] (bs : Map Blob) (i : Nat) (rest seen : List Nat) (b : Blob)
    (hb : HoonMap.get bs i = some b) (hs : i ∉ seen) :
    softPot bs (finNext b.fin ++ rest) (i :: seen) < softPot bs (i :: rest) seen := by
  have hi : i ∈ HoonMapKeys.keys bs := (HoonMapKeys.mem_keys bs i).2 (by simp [hb])
  have hlt := filter_unseen_lt (HoonMapKeys.keys bs) seen i hi hs
  have hn := finNext_length b.fin
  simp only [softPot, List.length_cons, List.length_append]
  omega

/-- **`+soft-free` does not depend on the fuel above the potential** (`softPot`): there the model's
`none` is a missing block (`+got:by`), never the fuel running out. -/
theorem softFreeF_fuel [HoonMapKeys Map] (bs : Map Blob) (las : Nat) (dfn : List Nat) :
    ∀ (F F' : Nat) (todo seen : List Nat), softPot bs todo seen < F → softPot bs todo seen < F' →
      softFreeF bs las dfn F todo seen = softFreeF bs las dfn F' todo seen := by
  intro F
  induction F with
  | zero => intro F' todo seen h; omega
  | succ n ih =>
    intro F' todo seen h h'
    obtain ⟨m, rfl⟩ : ∃ m, F' = m + 1 := ⟨F' - 1, by omega⟩
    cases todo with
    | nil => simp [softFreeF]
    | cons i rest =>
      simp only [softFreeF]
      by_cases hk : i = las ∨ i ∈ seen
      · simp only [hk, if_true]
        exact ih m rest seen (by simp only [softPot, List.length_cons] at h ⊢; omega)
          (by simp only [softPot, List.length_cons] at h' ⊢; omega)
      · simp only [hk, if_false]
        cases hb : HoonMap.get bs i with
        | none => rfl
        | some b =>
          have hp := softPot_step bs i rest seen b hb (fun e => hk (Or.inr e))
          by_cases h1 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
          · simp only [h1, if_true]
          · by_cases h2 : finNext b.fin = []
            · simp only [h1, h2, if_true, Bool.false_eq_true, if_false]
            · simp only [h1, h2, Bool.false_eq_true, if_false]
              exact ih m _ _ (by omega) (by omega)

/-- The start of the walk is below `softFuel`. -/
theorem softPot_start [HoonMapKeys Map] (bs : Map Blob) (o : Nat) : softPot bs [o] [] < softFuel bs := by
  have := List.length_filter_le (fun k => decide (k ∉ ([] : List Nat))) (HoonMapKeys.keys bs)
  simp only [softPot, softFuel, List.length_cons, List.length_nil] at this ⊢
  omega






/-- **The final pass with soft calls, fixed**: `finishLFCS` with `runLCS2` and `+soft-done` by
`softEmit` (`softDone softEmit`), ending at `pes` (`finPes`: `(finish ~)` at `none`, the default;
`+coerce-soft` at the bell and its pessimized need). -/
def finishLFCS2 [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (tapS : Map SoftCall → List (Nat × SoftCall)) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) (pes : Option (Bell × NeedOrd) := Option.none) :
    Option (Straight Map) :=
  (runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft, g1.sofp⟩).bind fun (_, g3) =>
        (softDone softEmit tapS g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          finPes env.ring pes bak.1 nex.th.there g4

/-! ## The need of a pessimized finish is the pessimized need -/

/-- **The walk of `+coerce-soft` returns a need of the pessimized shape.** -/
theorem coerceSoftW_need : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen Map)
    (r : Need × List (Nat × Need)) (g' : Gen Map), coerceSoftW np ned req g = some (r, g') → needToOrd r.1 = np
  | NeedOrd.none, ned, req, g, r, g', h => by
    unfold coerceSoftW at h
    split at h
    · cases h; rfl
    · cases h
  | NeedOrd.this, ned, req, g, r, g', h => by
    unfold coerceSoftW at h
    cases ned <;> cases h <;> rfl
  | NeedOrd.pair p q, ned, req, g, r, g', h => by
    have go : ∀ (a b : Need) (g0 : Gen Map), ((do
        let (hed, req1) ← coerceSoftW p a req
        let (tel, req2) ← coerceSoftW q b req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2) :
          CM Map (Need × List (Nat × Need))) g0 = some (r, g')) → needToOrd r.1 = NeedOrd.pair p q := by
      intro a b g0 h0
      rw [bind_apply] at h0
      cases e1 : coerceSoftW p a req g0 with
      | none => rw [e1] at h0; cases h0
      | some x1 =>
        obtain ⟨⟨hed, req1⟩, g1⟩ := x1
        rw [e1] at h0
        simp only [Option.bind_some] at h0
        rw [bind_apply] at h0
        cases e2 : coerceSoftW q b req1 g1 with
        | none => rw [e2] at h0; cases h0
        | some x2 =>
          obtain ⟨⟨tel, req2⟩, g2⟩ := x2
          rw [e2] at h0
          simp only [Option.bind_some] at h0
          split at h0
          · cases h0
          · cases h0
            simp only [needToOrd, coerceSoftW_need p a req g0 _ _ e1, coerceSoftW_need q b req1 g1 _ _ e2]
    unfold coerceSoftW at h
    cases ned with
    | none => exact go _ _ _ h
    | pair a b => exact go _ _ _ h
    | this _ => cases h
    | both _ _ _ => cases h
  | NeedOrd.both p q, ned, req, g, r, g', h => by
    have go : ∀ (x : Nat) (a b : Need) (g0 : Gen Map), ((do
        let (hed, req1) ← coerceSoftW p a req
        let (tel, req2) ← coerceSoftW q b req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both x hed tel, req2) :
          CM Map (Need × List (Nat × Need))) g0 = some (r, g')) → needToOrd r.1 = NeedOrd.both p q := by
      intro x a b g0 h0
      rw [bind_apply] at h0
      cases e1 : coerceSoftW p a req g0 with
      | none => rw [e1] at h0; cases h0
      | some x1 =>
        obtain ⟨⟨hed, req1⟩, g1⟩ := x1
        rw [e1] at h0
        simp only [Option.bind_some] at h0
        rw [bind_apply] at h0
        cases e2 : coerceSoftW q b req1 g1 with
        | none => rw [e2] at h0; cases h0
        | some x2 =>
          obtain ⟨⟨tel, req2⟩, g2⟩ := x2
          rw [e2] at h0
          simp only [Option.bind_some] at h0
          split at h0
          · cases h0
          · cases h0
            simp only [needToOrd, coerceSoftW_need p a req g0 _ _ e1, coerceSoftW_need q b req1 g1 _ _ e2]
    unfold coerceSoftW at h
    cases ned with
    | none => exact go _ _ _ _ h
    | this x => exact go _ _ _ _ h
    | pair a b => exact go _ _ _ _ h
    | both x a b => exact go _ _ _ _ h

/-- **`+coerce-soft` returns a need of the pessimized shape.** -/
theorem coerceSoftM_need (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) (g : Gen Map)
    (r : Need × Nat) (g' : Gen Map) (h : coerceSoftM b rin np ned o g = some (r, g')) : needToOrd r.1 = np := by
  unfold coerceSoftM at h
  rw [bind_apply] at h
  cases e1 : coerceSoftW np ned [] g with
  | none => rw [e1] at h; cases h
  | some x1 =>
    obtain ⟨⟨nd, req⟩, g1⟩ := x1
    have hn := coerceSoftW_need np ned [] g _ _ e1
    rw [e1] at h
    simp only [Option.bind_some] at h
    rw [bind_apply] at h
    simp only [get, getThe, MonadStateOf.get, StateT.get, Option.pure_def, Option.bind_some] at h
    by_cases hc : req = [] ∨ g1.drop = true
    · rw [if_pos hc] at h; cases h; exact hn
    · rw [if_neg hc, bind_apply] at h
      cases e2 : softConsM [] nd 1 b.less g1 with
      | none => rw [e2] at h; cases h
      | some x2 =>
        rw [e2] at h
        simp only [Option.bind_some] at h
        rw [bind_apply] at h
        cases e3 : emit ⟨[], x2.1.1, jumpOpR b rin (some x2.1.2) []⟩ x2.2 with
        | none => rw [e3] at h; cases h
        | some x3 =>
          rw [e3] at h
          simp only [Option.bind_some] at h
          rw [bind_apply] at h
          cases e4 : (req.foldlM (fun nxt (x : Nat × Need) => monoTryCall x.2 nxt x.1 x3.1) o : CM Map Nat) x3.2 with
          | none => rw [e4] at h; cases h
          | some x4 => rw [e4] at h; cases h; exact hn

/-- **The straight of a finish at `pes`**: its need is that of the block at `~`, the pessimized
need at one. -/
theorem finPes_need [HoonMapKeys Map] (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need)
    (o : Nat) (g : Gen Map) (s : Straight Map) (h : finPes ring pes ned o g = some s) :
    s.need = (pes.map Prod.snd).getD (needToOrd ned) := by
  cases pes with
  | none => exact SccLoop.toStraightF_need _ _ _ _ s h
  | some p =>
    obtain ⟨b, np⟩ := p
    change (coerceSoftM b (ring b) np ned o g).bind (fun x => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some s at h
    cases e : coerceSoftM b (ring b) np ned o g with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      exact (SccLoop.toStraightF_need _ _ _ _ s h).trans (coerceSoftM_need b (ring b) np ned o g _ _ e)

/-- **The straight of `finishLFCS2` at a pessimized need has that need.** -/
theorem finishLFCS2_pes_need [HoonMapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {b : Bell} {np : NeedOrd} {s : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake (some (b, np)) = some s) : s.need = np := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    obtain ⟨⟨nedF, g2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨⟨u, g3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨g3', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨u2, g4⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact finPes_need _ _ _ _ _ s h

end Comp
end SkaModel
end Formalization
