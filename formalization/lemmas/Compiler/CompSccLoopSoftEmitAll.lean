import lemmas.Compiler.CompSccLoopSoftEmitAxs
import lemmas.Compiler.CompSccLoopSoftCutAll
import lemmas.Compiler.CompSccLoopSoftEmitOps
import lemmas.Compiler.CompSccLoopSoftTryAnd

/-! # `+soft-emit` in the pill (README Gaps 21.17, 21.22)

**`seTry_gate`**: `(~(soft-emit comp gen) [o s])` is the model `softEmit o s` on every state, for a
call `%tail` / `%call` with any ring (`SoftKR`), or one whose requirements are all `%none` / `%this` (`SeOk`):
the pushes `seAxs` (`se_axs`), `seCut` (`se_cut`, `+soft-cut` on every need), `seOps`, `seTries`,
`seHed` (`se_ops`, `se_tries`, `se_hed`; `se_pre`), then the `?>` and `?~  tries` (`se_end`): `+emir`
without tries, the try path `seTryPath` (`ta_and`) with them, or the crash of the `?>` on a head block
of another shape (`se_bad`).  **`se_emit`** is its instance at requirements `%none` / `%this`, where
`softEmit` is `softEmitT` (`softEmit_eq_T`).  **`se_emit_hE`** is the hypothesis `hE` of `sd_tree`
for the soft maps whose calls all have such requirements. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-- A requirement of a soft call `+soft-emit` handles without tries. -/
def ReqTN (req : List (Nat × Need)) : Prop := ∀ p ∈ req, p.2 = Need.none ∨ ∃ r, p.2 = Need.this r

/-- On such requirements, the `tops` of `softCuts` are all `%this`. -/
theorem softCuts_tops (axs : List (Nat × Nat)) :
    ∀ (req : List (Nat × Need)) (acc c : List Pole × List (Nat × Nat × Need)), ReqTN req →
      (∀ t ∈ acc.2, ∃ r, t.2.2 = Need.this r) → softCuts axs req acc = some c →
      ∀ t ∈ c.2, ∃ r, t.2.2 = Need.this r
  | [], acc, c, _, ha, h => by
    simp only [softCuts, Option.some.injEq] at h
    subst h; exact ha
  | (src, ned) :: rest, acc, c, hr, ha, h => by
    simp only [softCuts] at h
    cases hc : softCutT src ned axs with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨o', t'⟩ := p
      simp only [hc, Option.bind_some] at h
      refine softCuts_tops axs rest _ c (fun p hp => hr p (List.mem_cons_of_mem _ hp)) ?_ h
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with ht | ht
      · rcases hr (src, ned) (List.mem_cons_self ..) with e | ⟨r, e⟩
        · simp only at e; subst e; simp [softCutT] at hc; obtain ⟨-, rfl⟩ := hc; simp at ht
        · simp only at e; subst e
          simp only [softCutT] at hc
          cases hl : axs.lookup r with
          | none =>
            simp only [hl] at hc
            split at hc
            · cases hc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨-, rfl⟩ := hc; simp at ht
          | some q =>
            simp only [hl, Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨-, rfl⟩ := hc
            simp only [List.mem_singleton] at ht
            subst ht; exact ⟨r, rfl⟩
      · exact ha t ht

theorem softTries_nil (tops : List (Nat × Nat × Need)) (h : ∀ t ∈ tops, ∃ r, t.2.2 = Need.this r) :
    softTries tops = [] := by
  unfold softTries
  rw [List.filter_eq_nil_iff]
  intro t ht
  obtain ⟨r, e⟩ := h t ht
  obtain ⟨q, r', n⟩ := t
  simp only at e
  subst e
  simp

/-- On a need `%none` / `%this` the cut keeps `gen`: `softCutM` is `softCutT`. -/
theorem softCutM_T (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need)
    (hned : ned = Need.none ∨ ∃ r, ned = Need.this r) (g : Gen (TreapMap mugF)) :
    softCutM axs sur k src ned g = (softCutT src ned axs).map (·, g) := by
  rcases hned with rfl | ⟨r, rfl⟩
  · simp [softCutM, softCutT, pure, StateT.pure]
  · cases hl : axs.lookup r with
    | none => by_cases e : src = r <;> simp [softCutM, softCutT, hl, e, pure, StateT.pure, crashM]
    | some q => simp [softCutM, softCutT, hl, pure, StateT.pure]

theorem softCutsM_T (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Gen (TreapMap mugF)), ReqTN req →
      softCutsM axs sur k req acc g = (softCuts axs req acc).map (·, g)
  | [], acc, g, _ => by simp [softCutsM, softCuts, pure, StateT.pure]
  | (src, ned) :: rest, acc, g, hr => by
    have hn := hr (src, ned) (List.mem_cons_self ..)
    have ih := softCutsM_T axs sur k rest
    simp only [softCutsM, softCuts, bind, StateT.bind, softCutM_T axs sur k src ned hn g]
    cases softCutT src ned axs with
    | none => rfl
    | some c => simp [ih _ g (fun p hp => hr p (List.mem_cons_of_mem _ hp))]

theorem softTriesP_nil (tops : List (Nat × Nat × Need)) (h : ∀ t ∈ tops, ∃ r, t.2.2 = Need.this r) :
    softTriesP tops = [] := by
  rw [softTriesP_eq, List.filterMap_eq_nil_iff]
  intro t ht
  obtain ⟨r, e⟩ := h t ht
  obtain ⟨q, r', n⟩ := t
  simp only at e
  subst e
  rfl

/-- **`softEmit` is `softEmitT`** on requirements `%none` / `%this` (no try is made). -/
theorem softEmit_eq_T (o : Nat) (s : SoftCall) (hreq : ReqTN s.req) (g : Gen (TreapMap mugF)) :
    softEmit o s g = softEmitT s g := by
  unfold softEmit softEmitT
  by_cases hr : s.req = []
  · simp [hr, pure, StateT.pure]
  simp only [hr, if_false, bind, StateT.bind, softCutsM_T _ _ _ s.req ([], []) g hreq]
  cases hcut : softCuts (softAxes s.ned 1 []) s.req ([], []) with
  | none => rfl
  | some c =>
    obtain ⟨ops, tops⟩ := c
    have htops := softCuts_tops _ s.req ([], []) (ops, tops) hreq (by simp) hcut
    simp only [Option.map_some, Option.bind_some, softTriesP_nil tops htops, softTries_nil tops htops, ne_eq,
      not_true_eq_false, if_false]
    unfold hopOf
    cases hg : HoonMap.get g.blocks s.head with
    | none => rfl
    | some hd =>
      simp only [Option.bind_some]
      by_cases h1 : hd.par = []
      · simp only [h1, true_or, and_self, if_true]
        cases hf : hd.fin with
        | hop t => by_cases ht : t.args = [] <;> simp [ht, hf]
        | _ => rfl
      · simp [h1]

/-- `?=(~ req.s)` on a soft call with requirements: `|`. -/
theorem se_t0 (ctx : Noun) (g : Gen (TreapMap mugF)) (x : GenRest) (o : Nat) (s : SoftCall)
    (hr : s.req ≠ []) : nock (seS0 g x ctx o s) seT0 = some (A 1) := by
  obtain ⟨⟨src, n⟩, rest, e⟩ : ∃ p rest, s.req = p :: rest := by
    cases h : s.req with
    | nil => exact absurd h hr
    | cons p rest => exact ⟨p, rest, rfl⟩
  simp only [seS0, compCore]
  generalize comp.door = Dr
  generalize genNoun g x = GN
  simp [nock_exec, seT0, Compiler.SoftCall.toNoun, e, eqCode]

/-- `seBat` with the formula after `seHed` left open. -/
def seBatOf (REST : Noun) : Noun :=
  (C (A 6) (C seT0 (C seNil (C (A 8) (C seAxs (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C seCut (C (A 7) (C seGenP (C (A 7) (C sePin (C (A 8) (C seOps (C (A 8) (C seTries (C (A 8) (C seHed REST)))))))))))))))))))

theorem seBat_eq : seBat = seBatOf (C (A 6) (C seHedT (C (C (A 7) (C seOpsW (C (A 6) (C seTriesT (C seEmir
    seTryPath))))) (C (A 0) (A 0))))) := rfl

/-- **The pushes of `seBat`** on a soft call with requirements: `seAxs` gives a map `M`, then
`seCut` (`softCutsM`, `gen` threaded), `seOps`, `seTries` (`softTriesP`), `seHed`, on to the subject
of the `?>`. -/
theorem se_pre (ctx : Noun) (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) (g : Gen (TreapMap mugF))
    (x : GenRest) (o : Nat) (s : SoftCall) (hr : s.req ≠ []) :
    ∃ M, ∀ REST, nock (seS0 g x ctx o s) (seBatOf REST) =
      (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) g).bind fun p =>
        (HoonMap.get p.2.blocks s.head).bind fun hd => nock (C hd.toNoun (C (listNoun seTopN (softTriesP p.1.2))
          (C (listNoun Pole.toNoun (p.1.1 ++ softMoves p.1.2)) (seS4 (seCutN p.1) M p.2 x ctx o s)))) REST := by
  have hT0 := se_t0 ctx g x o s hr
  obtain ⟨M, hAx, hM⟩ := se_axs ctx hc g x o s
  have hC := se_cut ctx hc h7 g x o s M _ hM
  refine ⟨M, fun REST => ?_⟩
  unfold seBatOf
  cases hcut : softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) g with
  | none =>
    rw [hcut] at hC
    simp only [Option.map_none] at hC
    simp only [Option.bind_none]
    simp only [seS0, seS1, compCore] at hT0 hAx hC ⊢
    generalize comp.door = Dr at hT0 hAx hC ⊢
    generalize genNoun g x = GN at hT0 hAx hC ⊢
    generalize Compiler.SoftCall.toNoun s = SN at hT0 hAx hC ⊢
    simp [nock_exec, hT0, hAx, hC]
  | some c =>
    obtain ⟨⟨ops, tops⟩, g1⟩ := c
    rw [hcut] at hC
    simp only [Option.map_some] at hC
    have hO := se_ops ctx hc g1 x o s M ops tops
    have hT := se_tries ctx hc g1 x o s M (listNoun Pole.toNoun (ops ++ softMoves tops)) ops tops
    have hH := se_hed ctx hc g1 x o s (seCutN (ops, tops)) M (listNoun Pole.toNoun (ops ++ softMoves tops))
      (listNoun seTopN (softTriesP tops))
    simp only [Option.bind_some]
    cases hg : HoonMap.get g1.blocks s.head with
    | none =>
      rw [hg] at hH
      simp only [Option.map_none] at hH
      simp only [Option.bind_none]
      simp only [seS0, seS1, seS4, compCore] at hT0 hAx hC hO hT hH ⊢
      generalize comp.door = Dr at hT0 hAx hC hO hT hH ⊢
      generalize Compiler.SoftCall.toNoun s = SN at hT0 hAx hC hO hT hH ⊢
      simp [nock_exec, hT0, hAx, hC, hO, hT, hH, seGenP, sePin]
    | some hd =>
      rw [hg] at hH
      simp only [Option.map_some] at hH
      simp only [Option.bind_some]
      simp only [seS0, seS1, seS4, compCore] at hT0 hAx hC hO hT hH ⊢
      generalize comp.door = Dr at hT0 hAx hC hO hT hH ⊢
      generalize Compiler.SoftCall.toNoun s = SN at hT0 hAx hC hO hT hH ⊢
      simp [nock_exec, hT0, hAx, hC, hO, hT, hH, seGenP, sePin]

theorem se_lib_of {ctx : Noun} (h7 : slot? 7 ctx = some compK) : slot? 255 ctx = some lib := by
  have h1 : slot? 7 ctx = slot? 1 compK := h7
  have := slot_spine (by omega) (by omega) h1 5
  simp only [show 2 ^ 5 * (7 + 1) - 1 = 255 from rfl, show 2 ^ 5 * (1 + 1) - 1 = 63 from rfl] at this
  rw [this]
  exact compK_lib

/-- **What the model's soft calls are**: a `%tail` (`1`) or `%call` (`0`) whose ring, if any, is the
noun of its `Ring` (`RinOk`; the compiler's `rin` is `(~(get by call.cole) b)`, `+soft-new` at lines
4007, 4019).  `+soft-bond` and `+soft-ask` keep it (they keep `kin` and `rin`). -/
def SoftKR (s : SoftCall) : Prop := (s.kin = 0 ∨ s.kin = 1) ∧ RinOk s.rin

/-- What `seTry_gate` asks of a soft call: a `%tail` / `%call` with its ring (`SoftKR`, the try path),
a `%mean` (kind 2, track I10: its branch is `tm_mean`), or requirements `%none` / `%this` only (no try
is made). -/
def SeOk (s : SoftCall) : Prop := (SoftKR s ∨ s.kin = 2) ∨ ReqTN s.req

/-- **`+soft-emit` is `softEmit`**, on every state (`SeOk`). -/
theorem seTry_gate {ctx : Noun} (h7 : slot? 7 ctx = some compK) (g : Gen (TreapMap mugF)) (x : GenRest) (o : Nat)
    (s : SoftCall) (hok : SeOk s) :
    nock (compCore g x ctx) (seCall (C (A o) (Compiler.SoftCall.toNoun s)))
      = (softEmit o s g).map fun p => genNoun p.2 x := by
  have hc := (comp_ctx_pill ctx h7).1
  have hl := se_lib_of h7
  have h15 := h15_of h7
  by_cases hr : s.req = []
  · rw [se_nil g x ctx o s hr]; simp [softEmit, hr, pure, StateT.pure]
  obtain ⟨M, hP⟩ := se_pre ctx hc h7 g x o s hr
  rw [se_slam]
  conv => { lhs; arg 2; rw [seBat_eq] }
  rw [hP, ta_tail_eq]
  simp only [hr, if_false, bind, StateT.bind]
  cases hcut : softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) g with
  | none => rfl
  | some c =>
    obtain ⟨⟨ops, tops⟩, g1⟩ := c
    simp only [Option.bind_some]
    cases hg : HoonMap.get g1.blocks s.head with
    | none => simp [hopOf, hg]
    | some hd =>
      simp only [Option.bind_some]
      by_cases hs : hd.par = [] ∧ ∃ t, hd.fin = Termin.hop t ∧ t.args = []
      · obtain ⟨hp, t, hf, ht⟩ := hs
        have hho : hopOf s.head true g1 = some ((hd, t), g1) := by simp [hopOf, hg, hp, hf, ht]
        rw [se_end g1 x ctx hc o s hd _ (ops ++ softMoves tops) (seCutN (ops, tops)) M hp t hf ht]
        simp only [hho, Option.bind_some]
        by_cases htr : softTriesP tops = []
        · simp [htr, listNoun, hf]
        · have hne : ¬ (listNoun seTopN (softTriesP tops) = A 0) := by
            cases e : softTriesP tops with
            | nil => exact absurd e htr
            | cons a l => simp [listNoun]
          rw [if_neg hne, if_neg htr, seTryPath_eq]
          have hkr : SoftKR s ∨ s.kin = 2 := by
            rcases hok with h | hreq
            · exact h
            · exfalso
              rw [softCutsM_T _ _ _ s.req ([], []) g hreq] at hcut
              cases hc' : softCuts (softAxes s.ned 1 []) s.req ([], []) with
              | none => rw [hc'] at hcut; cases hcut
              | some c =>
                rw [hc'] at hcut
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcut
                obtain ⟨rfl, -⟩ := hcut
                exact htr (softTriesP_nil _ (softCuts_tops _ s.req ([], []) _ hreq (by simp) hc'))
          have hta := ta_and hc hl h15 h7 x (fun g => softFuel g.blocks) o s hkr hd t
            (hd.body ++ (ops ++ softMoves tops)) ops tops M g1 (fun g => softPot_start g.blocks o) hf
          simp only [tpS0, seS0] at hta
          exact hta
      · rw [se_bad hd hs]
        have hho : hopOf s.head true g1 = none := by
          unfold hopOf
          rw [hg]
          simp only [Option.bind_some]
          by_cases h1 : hd.par = []
          · simp only [h1, true_or, and_self, if_true]
            cases hf : hd.fin with
            | hop t =>
              have : t.args ≠ [] := fun e => hs ⟨h1, t, hf, e⟩
              simp [this]
            | _ => rfl
          · simp [h1]
        simp [hho]

/-- **`+soft-emit` without tries**: on a soft call whose requirements are all `%none` or
`%this`, the pill's gate is the model `softEmitT` on every state (`seTry_gate`, `softEmit_eq_T`). -/
theorem se_emit (ctx : Noun) (h7 : slot? 7 ctx = some compK) (g : Gen (TreapMap mugF)) (x : GenRest) (o : Nat)
    (s : SoftCall) (hreq : ReqTN s.req) :
    nock (compCore g x ctx) (seCall (C (A o) (Compiler.SoftCall.toNoun s)))
      = (softEmitT s g).map fun p => genNoun p.2 x := by
  rw [seTry_gate h7 g x o s (Or.inr hreq), softEmit_eq_T o s hreq g]

/-- **`hE` of `sd_tree`** for a soft map whose calls all have requirements `%none` / `%this`:
`F g e` is `softEmitT` of the call the noun `e = [o s]` is. -/
theorem se_emit_hE (ctx : Noun) (h7 : slot? 7 ctx = some compK) (x : GenRest) (L : List (Nat × SoftCall))
    (hL : tapList x.soft = L.map fun p => C (A p.1) (Compiler.SoftCall.toNoun p.2))
    (hreq : ∀ p ∈ L, ReqTN p.2.req)
    (F : Gen (TreapMap mugF) → Noun → Option (Gen (TreapMap mugF)))
    (hF : ∀ g p, p ∈ L → F g (C (A p.1) (Compiler.SoftCall.toNoun p.2)) = (softEmitT p.2 g).map (·.2)) :
    ∀ g e, e ∈ tapList x.soft → nock (compCore g x ctx) (seCall e) = (F g e).map (genNoun · x) := by
  intro g e he
  rw [hL] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  rw [se_emit ctx h7 g x p.1 p.2 (hreq p hp), hF g p hp]
  cases softEmitT p.2 g <;> rfl

end Compiler
end Formalization
