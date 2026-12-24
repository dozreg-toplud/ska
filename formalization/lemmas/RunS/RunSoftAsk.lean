import lemmas.RunS.RunSoftHyb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The invariant `AllOK` behind one `softAsk`

(Track RN1, twenty-ninth run, Fable 5.2, 2026-12-17.)

`+soft-ask` (Hoon line 5397, `softAsk` of `CollapseSpecSoft.lean`) is the one writer of `soft.gen` behind
`+soft-bond`: it puts a request `(src, ned, node, pre)` in front of the recorded requests of one open call and
writes nothing else.  Its callers are the gates of `+run` at a soft entry (`kernGateS` and its like), `softRecord`
and the two sites of `+coerce-lazy` (`sureNoneS`, `sureLoopS`).

1. `softCutsM_cond`: the cuts read `cond.gen` at the sources of the requests only; `triesAt_of_eq`: so the
   clause (TRIES-ANY-RE) follows from its form with the state's own `cond.gen`.
2. `Reach`, `Before` of a state that differs in the recorded requests only.
3. `allOK_ask`: **the step per `softAsk` call**.  General in the request: the source is any register below
   `re-gen` of the state at the ask, the need any need over registers below it, the node and the prefix any.  The
   facts of the asked call behind the ask are hypotheses, and so are the facts of the new request against the
   other open calls from whose `out` the block of the asked call is reached.
4. `allOK_softAsk`: the step on the model's text (`softAsk_some` of `RunKernSoft.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The cuts read `cond.gen` at the sources only -/

/-- The step neither reads nor writes `cond.gen`. -/
def CBlind {α : Type} (m : CM TM α) : Prop :=
  ∀ (g : Gen TM) (a : α) (g' : Gen TM) (c : TM (Nat × List Nat)), m g = some (a, g') →
    m { g with cond := c } = some (a, { g' with cond := c })

theorem CBlind.pure {α : Type} (a : α) : CBlind (Pure.pure a : CM TM α) := fun g a' g' c h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; rfl

theorem CBlind.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : CBlind m) (hf : ∀ a, CBlind (f a)) :
    CBlind (m >>= f) := fun g b g' c h => by
  obtain ⟨a, g1, h1, h2⟩ := bindC_some h
  show (m { g with cond := c }).bind (fun p => f p.1 p.2) = _
  rw [hm g a g1 c h1]
  exact hf a g1 b g' c h2

theorem CBlind.crash {α : Type} : CBlind (crashM : CM TM α) := fun g a g' c h => by cases h

theorem CBlind.re : CBlind (re : CM TM Nat) := fun g a g' c h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'; rfl

/-- One step of the walk over the text. -/
macro "cblind_step" : tactic => `(tactic| first
  | exact CBlind.pure _ | exact CBlind.crash | exact CBlind.re
  | assumption | refine CBlind.bind ?_ (fun _ => ?_) | split)

theorem CBlind.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    CBlind (softCutM sur k org src ned x node pre got chk :
      CM TM (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact CBlind.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact CBlind.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat cblind_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | cblind_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | cblind_step)

theorem bind_mk {α β : Type} {x : CM TM α} {f : α → CM TM β} {g g' : Gen TM} {a : α} {r : β × Gen TM}
    (hx : x g = some (a, g')) (hf : f a g' = some r) : (x >>= f) g = some r := by
  show (x g).bind (fun p => f p.1 p.2) = _
  rw [hx]; exact hf

/-- **The cuts read `cond.gen` at the sources of the requests only**: on a state with another `cond.gen` that
agrees at every source they give the same ops and tops. -/
theorem softCutsM_cond (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen TM) (r : List Pole × List (Nat × Nat × Need))
      (c : TM (Nat × List Nat)),
      softCutsM axs sur k reqs got chk acc g = some (r, g') →
      (∀ q ∈ reqs, HoonMap.get c q.1 = HoonMap.get g.cond q.1) →
      softCutsM axs sur k reqs got chk acc { g with cond := c } = some (r, { g' with cond := c }) := by
  intro reqs
  induction reqs with
  | nil =>
    intro got chk acc g g' r c h _
    unfold Comp.softCutsM at h ⊢
    exact CBlind.pure _ g r g' c h
  | cons q rest ih =>
    intro got chk acc g g' r c h hq
    obtain ⟨src, ned, node, pre⟩ := q
    have e : HoonMap.get c src = HoonMap.get g.cond src := hq (src, ned, node, pre) (List.mem_cons_self ..)
    unfold Comp.softCutsM at h ⊢
    cases hf : softFits axs node pre ned 1 with
    | none => rw [hf] at h; cases h
    | some b =>
      cases b with
      | false => rw [hf] at h; cases h
      | true =>
        rw [hf] at h
        simp only at h ⊢
        obtain ⟨g0, g1, hget, h2⟩ := bindC_some h
        have hget' : some (g, g) = some (g0, g1) := hget
        cases hget'
        obtain ⟨⟨o, t, got', chk'⟩, g2, hcut, h3⟩ := bindC_some h2
        have hcut' := CBlind.softCutM sur k _ ned src 1 node pre got chk g _ g2 c hcut
        rw [← e] at hcut'
        have hc2 : g2.cond = g.cond := (KeepsCD.softCutM sur k _ ned src 1 node pre got chk g _ g2 hcut).1
        have h3' := ih got' chk' (acc.1 ++ o, acc.2 ++ t) g2 g' r c h3 (fun q' hq' => by
          rw [hc2]; exact hq q' (List.mem_cons_of_mem _ hq'))
        exact bind_mk (a := ({ g with cond := c } : Gen TM)) (g' := ({ g with cond := c } : Gen TM)) rfl
          (bind_mk hcut' h3')

/-- (TRIES-ANY-RE) from its form with the state's own `cond.gen` (the form of harness H50, rows `TriesShift*`):
the sources of the recorded requests are below `re-gen`. -/
theorem triesAt_of_eq {s : GenSf TM} {o : Nat} {e : SoftCall} (hsrc : ∀ q ∈ e.req, q.1 < s.g.re)
    (h : ∀ g0 : Gen TM, g0.cond = s.g.cond → s.g.re ≤ g0.re →
      ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 = some ((opsC, topsC), g1) →
      softTriesP topsC ≠ [] →
      (∀ bO, HoonMap.get s.g.blocks o = some bO →
        ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2) ∧
      coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
        ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true ∧
      (∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')) : TriesAt s o e := by
  intro g0 hg0 hre axs opsC topsC g1 hax hcut hne
  have hcut' := softCutsM_cond axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 g1 (opsC, topsC) s.g.cond hcut
    (fun q hq => (hg0 q.1 (hsrc q (List.mem_reverse.1 hq))).symm)
  exact h { g0 with cond := s.g.cond } rfl hre axs opsC topsC { g1 with cond := s.g.cond } hax hcut' hne

/-! ## 2. The label sets of a state that differs in the recorded requests -/

/-- `Reach` of a state whose blocks are old blocks with the same terminator and whose open calls are old ones
with the same `out` and kind. -/
theorem Reach.frame {s s' : GenSf TM}
    (hg : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin)
    (hs : ∀ x c', HoonMap.get s'.soft x = some c' →
      ∃ c, HoonMap.get s.soft x = some c ∧ c'.out = c.out ∧ c'.kin = c.kin)
    {a x : Nat} (h : Reach s' a x) : Reach s a x := by
  induction h with
  | refl => exact Reach.refl
  | jmp _ hb hj ih =>
    obtain ⟨b, hb0, e⟩ := hg _ _ hb
    exact Reach.jmp ih hb0 (by rw [← e]; exact hj)
  | soft _ hc hk ih =>
    obtain ⟨c, hc0, e1, e2⟩ := hs _ _ hc
    rw [e1]
    exact Reach.soft ih hc0 (by rw [← e2]; exact hk)

/-- `Before` of a state whose blocks are old blocks with the same terminator and whose open calls are old ones
with the same `out` and kind. -/
theorem Before.frame {s s' : GenSf TM}
    (hg : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin)
    (hs : ∀ x c', HoonMap.get s'.soft x = some c' →
      ∃ c, HoonMap.get s.soft x = some c ∧ c'.out = c.out ∧ c'.kin = c.kin)
    {o t x : Nat} (h : Before s' o t x) : Before s o t x := by
  induction h with
  | refl => exact Before.refl
  | jmp hx hb hj _ ih =>
    obtain ⟨b, hb0, e⟩ := hg _ _ hb
    exact Before.jmp hx hb0 (by rw [← e]; exact hj) ih
  | soft hx hc hk _ ih =>
    obtain ⟨c, hc0, e1, e2⟩ := hs _ _ hc
    rw [e1] at ih
    exact Before.soft hx hc0 (by rw [← e2]; exact hk) ih

/-! ## 3. The step per `softAsk` call -/

/-- The state behind an ask: the call `c` at `o` has the request `q` in front of its recorded requests. -/
def asked (s : GenSf TM) (o : Nat) (c : SoftCall) (q : Nat × Need × Nat × Nat) : GenSf TM :=
  ⟨s.g, HoonMap.put s.soft o { c with req := q :: c.req }, s.sofp⟩

section ask

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat}

theorem asked_soft (s : GenSf TM) (o : Nat) (c : SoftCall) (q : Nat × Need × Nat × Nat) (x : Nat) :
    HoonMap.get (asked s o c q).soft x = if x = o then some { c with req := q :: c.req } else HoonMap.get s.soft x :=
  HoonMap.get_put _ _ _ _

/-- An open call behind the ask is the asked call with its new request or an old call as it was. -/
theorem asked_old (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    (x = o ∧ e = { c with req := q :: c.req }) ∨ (x ≠ o ∧ HoonMap.get s.soft x = some e) := by
  rw [asked_soft] at h
  by_cases hx : x = o
  · rw [if_pos hx] at h; cases h; exact Or.inl ⟨hx, rfl⟩
  · rw [if_neg hx] at h; exact Or.inr ⟨hx, h⟩

theorem asked_none (hc : HoonMap.get s.soft o = some c) {x : Nat} (h : HoonMap.get s.soft x = none) :
    HoonMap.get (asked s o c q).soft x = none := by
  rw [asked_soft, if_neg (fun hx => by rw [hx, hc] at h; cases h)]; exact h

theorem asked_some (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    ∃ e0, HoonMap.get s.soft x = some e0 ∧ e.out = e0.out ∧ e.kin = e0.kin ∧ e.head = e0.head ∧
      e.last = e0.last ∧ e.plain = e0.plain ∧ e.ned = e0.ned ∧ e.sur = e0.sur ∧ e.b = e0.b ∧ e.pro = e0.pro ∧
      ownL x e = ownL x e0 := by
  rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
  · exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨e, h', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What (SHAPE) reads of a call is the same behind an ask. -/
theorem asked_shape (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    ∃ e0, HoonMap.get s.soft x = some e0 ∧ e.head = e0.head ∧ e.last = e0.last ∧ e.plain = e0.plain ∧
      e.ned = e0.ned ∧ e.sur = e0.sur ∧ e.b = e0.b ∧ e.kin = e0.kin ∧ e.key = e0.key ∧ e.rin = e0.rin ∧
      e.pro = e0.pro ∧ e.out = e0.out ∧ e.aux = e0.aux := by
  rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
  · exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨e, h', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem asked_reach (hc : HoonMap.get s.soft o = some c) {a x : Nat} (h : Reach (asked s o c q) a x) :
    Reach s a x :=
  Reach.frame (s := s) (s' := asked s o c q) (fun _ b' hb' => ⟨b', hb', rfl⟩) (fun _ _ h' => by
    obtain ⟨e0, h0, e1, e2, _⟩ := asked_some hc h'
    exact ⟨e0, h0, e1, e2⟩) h

theorem reach_asked (hc : HoonMap.get s.soft o = some c) {a x : Nat} (h : Reach s a x) :
    Reach (asked s o c q) a x := by
  induction h with
  | refl => exact Reach.refl
  | jmp _ hb hj ih => exact Reach.jmp ih hb hj
  | @soft x cc _ hcc hk ih =>
    by_cases hx : x = o
    · subst hx
      rw [hc] at hcc; cases hcc
      exact Reach.soft (c := { c with req := q :: c.req }) ih (by rw [asked_soft, if_pos rfl]) hk
    · exact Reach.soft ih (by rw [asked_soft, if_neg hx]; exact hcc) hk

/-- `StOK` behind an ask of a register and a need below `re-gen`. -/
theorem asked_stOK (hok : StOK s) (hc : HoonMap.get s.soft o = some c) (hq1 : q.1 < s.g.re)
    (hq2 : ∀ r ∈ flattenNeed q.2.1, r < s.g.re) : StOK (asked s o c q) := by
  have hsome := fun x e (h : HoonMap.get (asked s o c q).soft x = some e) => asked_some (q := q) hc h
  refine ⟨hok.nodrop, hok.lab, ?_, hok.defs, hok.cond, hok.uses, ?_, hok.tagl, ?_, ?_, hok.zero⟩
  · obtain ⟨rank, h1, h2⟩ := hok.acyc
    refine ⟨rank, h1, fun x e h hk => ?_⟩
    obtain ⟨e0, h0, e1, e2, _⟩ := hsome x e h
    rw [e1]; exact h2 x e0 h0 (by rw [← e2]; exact hk)
  · intro l p hl
    have := hok.sofp l p hl
    show (HoonMap.get (asked s o c q).soft p.o).isSome = true
    rw [asked_soft]
    split
    · rfl
    · exact this
  · refine hok.dom.mono (Nat.le_refl _) (fun x b' hb' => Or.inl ⟨b', hb', rfl, id⟩)
      (fun x e h => ?_) (fun x hx => asked_none hc hx) (fun l sp hl => ⟨l, sp, hl, rfl⟩) hok.dom.nodes
      (hok.dom.shape.soft rfl (fun x e h => ?_))
    · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, _, e11, e12⟩ := asked_shape hc h
      obtain ⟨_, h0', e1, e2, e3, e4, e5, _⟩ := hsome x e h
      rw [h0] at h0'; cases h0'
      exact ⟨e0, h0, e3, e1, e2, e5, e4, e12⟩
    · exact asked_shape hc h
  · refine ⟨fun x e h => ?_, fun x e h hk => ?_, fun x e h => ?_, fun x e h y hy => ?_, hok.soft.lab,
      fun x e h hk2 ep body ha => ?_⟩
    rotate_right
    · rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · exact hok.soft.epi _ c hc hk2 ep body ha
      · exact hok.soft.epi x e h' hk2 ep body ha
    · obtain ⟨e0, h0, _⟩ := hsome x e h
      exact hok.soft.key x e0 h0
    · obtain ⟨e0, h0, e1, e2, _⟩ := hsome x e h
      rw [e1]; exact hok.soft.out x e0 h0 (by rw [← e2]; exact hk)
    · obtain ⟨e0, h0, _, e2, _, _, _, e6, _, _, e9, _⟩ := hsome x e h
      rw [e6, e2, e9]; exact hok.soft.regs x e0 h0
    · rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact ⟨hq1, hq2⟩
        · exact hok.soft.req _ c hc y hy'
      · exact hok.soft.req x e h' y hy

/-- **THE STEP PER `softAsk` CALL.**  `s` is the state at the ask (its `g` is not written), `c` the open call
at `o` that is asked, `q = (src, ned, node, pre)` the request.  Hypotheses: the source and the registers of the
need are below `re-gen`; the facts of the asked call behind the ask (`hC`: its `CallOK`; `hT`: (TRIES-ANY-RE);
`hL`: (REQ-LIVE) with it as the first call); and for every other open call `e2` that is no tail call, has a
recorded request, and from whose `out` the block of the asked call is reached: the source of the request, seen
through `cond.gen`, and every register of its need are in `FailD` of `e2`. -/
theorem allOK_ask (hA : AllOK need s) (hc : HoonMap.get s.soft o = some c) (hq1 : q.1 < s.g.re)
    (hq2 : ∀ r ∈ flattenNeed q.2.1, r < s.g.re)
    (hC : CallOK need (asked s o c q) o { c with req := q :: c.req })
    (hT : TriesAt (asked s o c q) o { c with req := q :: c.req })
    (hL : ReqLiveAt (asked s o c q) o { c with req := q :: c.req })
    (hX : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → e2.kin ≠ 1 → e2.req ≠ [] →
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 → Reach s e2.out o →
        FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1) ∧
        ∀ r ∈ flattenNeed q.2.1, FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) r)
    (hN : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → ∀ r ∈ flattenNeed q.2.1, r ∉ flattenNeed e2.ned) :
    AllOK need (asked s o c q) := by
  have hsome := fun x e (h : HoonMap.get (asked s o c q).soft x = some e) => asked_some (q := q) hc h
  have hnone := fun x (h : HoonMap.get s.soft x = none) => asked_none (q := q) hc h
  -- the hooks of another call behind the ask
  have hooks : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → e2.kin ≠ 1 → e2.req ≠ [] →
      ∀ bO, HoonMap.get s.g.blocks o2 = some bO →
      (∀ x e', Reach s e2.out x → HoonMap.get s.soft x = some e' →
        (∀ q' ∈ e'.req, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q'.1)) ∧
        (∀ r ∈ flattenNeed e'.ned, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        (e'.kin = 0 → FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) e'.pro)) →
      ∀ x e', Reach (asked s o c q) e2.out x → HoonMap.get (asked s o c q).soft x = some e' →
        (∀ q' ∈ e'.req, FailD (asked s o c q) e2 (bO.body.map (renPole (unproxy s.g.cond)))
          (unproxy s.g.cond q'.1)) ∧
        (∀ r ∈ flattenNeed e'.ned, FailD (asked s o c q) e2 (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        (e'.kin = 0 → FailD (asked s o c q) e2 (bO.body.map (renPole (unproxy s.g.cond))) e'.pro) := by
    intro o2 e2 h2 hne hk hr bO hbO H x e' hR he'
    have hR' := asked_reach hc hR
    rcases asked_old hc he' with ⟨rfl, rfl⟩ | ⟨_, he0⟩
    · obtain ⟨a1, a2, a3⟩ := H _ c hR' hc
      refine ⟨fun q' hq' => ?_, a2, a3⟩
      rcases List.mem_cons.1 hq' with rfl | hq''
      · exact (hX o2 e2 h2 hne hk hr bO hbO hR').1
      · exact a1 q' hq''
    · exact H x e' hR' he0
  refine ⟨asked_stOK hA.ok hc hq1 hq2, fun o2 e2 h2 => ?_, ?_⟩
  · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · exact hC
    · have C := hA.call o2 e2 h2'
      refine ⟨⟨C.req.nprox, C.req.src, C.req.nodup⟩, C.kin, C.env, C.lastPred, C.nedNP, fun o' e' h hk => ?_,
        C.bond, C.tries, fun hk hr => ?_, fun hk hr => ?_⟩
      · obtain ⟨e0, h0, e1, e2', _⟩ := hsome o' e' h
        rw [e1]; exact C.outL o' e0 h0 (by rw [← e2']; exact hk)
      · have K := C.k0 hk hr
        exact ⟨K.plain, K.proNP, hnone _ K.plainNB, fun x hx => K.aftN x (asked_reach hc hx),
          fun bO hbO x b hx hb => K.live bO hbO x b (asked_reach hc hx) hb,
          fun bO hbO => hooks o2 e2 h2' hne (by rw [hk]; decide) hr bO hbO (K.hooks bO hbO)⟩
      · obtain ⟨ep, body, K⟩ := C.k2 hk hr
        refine ⟨ep, body, K.aux, K.plain, K.epi, K.epiN, hnone _ K.epiNB, hnone _ K.plainNB, K.plainPred,
          fun o' e' h hk' => ?_, fun x hx => K.aftN x (asked_reach hc hx),
          fun bO hbO x b hx hne' hb => K.live bO hbO x b (asked_reach hc hx) hne' hb,
          fun bO hbO => hooks o2 e2 h2' hne (by rw [hk]; decide) hr bO hbO (K.hooks bO hbO)⟩
        obtain ⟨e0, h0, e1, e2', _⟩ := hsome o' e' h
        rw [e1]; exact K.outP o' e0 h0 (by rw [← e2']; exact hk')
  · have E := hA.ex
    refine ⟨fun o2 e2 h2 => ?_, fun o2 e2 o3 e3 h2 h3 hne => ?_, fun o2 e2 h2 => ?_, fun o2 e2 h2 => ?_,
      fun o2 e2 h2 => ?_, fun o2 e2 h2 r hr z bz hbz => ?_, fun o2 e2 o3 e3 h2 h3 hne q' hq' r hr => ?_⟩
    · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
      rw [e10]; exact E.nodup o2 e0 h0
    · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
      obtain ⟨e0', h0', _, _, _, _, _, _, _, _, _, e10'⟩ := hsome o3 e3 h3
      rw [e10, e10']; exact E.disj o2 e0 o3 e0' h0 h0' hne
    · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
      rw [e10]; exact E.lt o2 e0 h0
    · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
      · exact hL
      · intro hk hr bO hbO x e' hR he' q' hq' r hrq
        have hR' := asked_reach hc hR
        rcases asked_old hc he' with ⟨rfl, rfl⟩ | ⟨_, he0⟩
        · rcases List.mem_cons.1 hq' with rfl | hq''
          · exact (hX o2 e2 h2' hne hk hr bO hbO hR').2 r hrq
          · exact E.reqLive o2 e2 h2' hk hr bO hbO _ c hR' hc q' hq'' r hrq
        · exact E.reqLive o2 e2 h2' hk hr bO hbO x e' hR' he0 q' hq' r hrq
    · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
      · exact hT
      · exact E.tries o2 e2 h2'
    · obtain ⟨e0, h0, _, _, _, _, _, e6, _⟩ := hsome o2 e2 h2
      rw [e6] at hr
      exact E.par o2 e0 h0 r hr z bz hbz
    · obtain ⟨e0, h0, _, _, _, _, _, e6, _⟩ := hsome o2 e2 h2
      rw [e6]
      rcases asked_old hc h3 with ⟨rfl, rfl⟩ | ⟨_, h3'⟩
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact hN o2 e0 h0 hne r hr
        · exact E.nedOth o2 e0 _ c h0 hc hne q' hq'' r hr
      · exact E.nedOth o2 e0 o3 e3 h0 h3' hne q' hq' r hr

end ask

/-! ## 4. The step on the model's text -/

/-- **The step per `softAsk` call, on the model's text**: `allOK_ask` at the call that the label names, with the
node and the prefix that `+soft-rel` gives. -/
theorem allOK_softAsk {need : Bell → Option NeedOrd} {s s' : GenSf TM} {l src x : Nat} {ned : Need}
    (hA : AllOK need s) (h : softAsk l src ned x s = some ((), s')) (hq1 : src < s.g.re)
    (hq2 : ∀ r ∈ flattenNeed ned, r < s.g.re)
    (hH : ∀ p node pre c, HoonMap.get s.sofp l = some p → softRel p.node p.pre x = some (node, pre) →
      HoonMap.get s.soft p.o = some c →
      CallOK need (asked s p.o c (src, ned, node, pre)) p.o { c with req := (src, ned, node, pre) :: c.req } ∧
      TriesAt (asked s p.o c (src, ned, node, pre)) p.o { c with req := (src, ned, node, pre) :: c.req } ∧
      ReqLiveAt (asked s p.o c (src, ned, node, pre)) p.o { c with req := (src, ned, node, pre) :: c.req } ∧
      ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ p.o → e2.kin ≠ 1 → e2.req ≠ [] →
        ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 → Reach s e2.out p.o →
          FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond src) ∧
          ∀ r ∈ flattenNeed ned, FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) r)
    (hN : ∀ p, HoonMap.get s.sofp l = some p → ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ p.o →
      ∀ r ∈ flattenNeed ned, r ∉ flattenNeed e2.ned) :
    AllOK need s' := by
  obtain ⟨p, node, pre, c, hp, hr, hc, rfl⟩ := softAsk_some h hA.ok.nodrop
  obtain ⟨hC, hT, hL, hX⟩ := hH p node pre c hp hr hc
  exact allOK_ask hA hc hq1 hq2 hC hT hL hX (hN p hp)

end Formalization.SkaModel.RunSpec
