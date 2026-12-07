import lemmas.Ska.TotInvGenRun
import lemmas.Ska.TotInvGenStraight
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.RawStFin
import lemmas.Ska.RawInvCLKURunM

/-!
# `ParNodup` and `ParLt` through the finish's `+soft-done` and `+coerce-soft` (track O30)

`AB g` (`ParNodup ∧ ParLt`, `ab_iff`) holds through every run of `runLCS2` (`ab_runLCS2`, track O28).
Here it goes on through the steps after the run, as a triple `Trip id AB KRe` (`re` grows):

* `NRK m`: a step that makes no parameter (`NP`), grows `re` and `bo` (`RB`) and keeps `cond` (`KC`);
  its calculus, and `NRK` of `+soft-cut`, `+soft-cons`, `reN`, `+mono-try-loop`, `+coerce-soft`;
* the blocks of `+soft-emit` that have parameters: the join of `%mean` (`[rum]`, fresh), the merge
  of the call (`[merged]`, fresh) and the merge of each `+soft-try` (`out ++ [f]`: the registers of
  the try's need, then its flag, fresh).  The try's need is a part of a need of the entry's `req`
  (`softCutM_nd`), so the premise is **`ReqLt R s`**: every need of `req` has distinct registers
  below `R` (the `re` at the start of `+soft-done`);
* **`abT_softEmit`**, **`ab_softDone`**: `AB` through `+soft-done` from `ReqLt` of every entry;
* `FinState`: the state `finishLFCS2` hands to `finPes`; **`ab_finState`**: `AB` there, from
  `CoerceOK` (for track L2: `+coerce-lazy` makes no parameter, grows `re`, keeps the req fact) and
  `SoftReqEnd` (the req fact at the end of the run, a run fact);
* **`parNodup_finishLFCS2`**: `ParNodup` of the straight from those and the proxy fact at the
  `FinState` (`KeyFree`: no parameter a key of `cond`, executed at the 483 by
  `checks/Ska/TotInvGenCheck.lean`, track O19): `+to-straight` renames registers through `unproxy`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Steps that make no parameter, grow `re`, keep `cond` -/

/-- **A step that makes no parameter, grows `re` and `bo`, and keeps `cond`.** -/
structure NRK {α : Type} (m : CM Map α) : Prop where
  np : NP m
  rb : RB m
  kc : KC m

namespace NRK

theorem pure' {α : Type} (a : α) : NRK (pure a : CM Map α) :=
  ⟨fun _ _ => BTrip.pure', rb_pure a, KC.pure' a⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : NRK m) (hf : ∀ a, NRK (f a)) :
    NRK (m >>= f) :=
  ⟨fun PB h0 => BTrip.bind' (hm.np PB h0) fun a => (hf a).np PB h0, rb_bind hm.rb fun a => (hf a).rb,
    KC.bind' hm.kc fun a => (hf a).kc⟩

theorem crash {α : Type} : NRK (crashM : CM Map α) :=
  ⟨fun _ _ => BTrip.fail, kum_crashM, KC.crash⟩

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : NRK a) (hb : NRK b) :
    NRK (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem re' : NRK (re : CM Map Nat) := ⟨np_qm QM.re', rb_re, KC.re'⟩

theorem get' : NRK (get : CM Map (Comp.Gen Map)) :=
  ⟨fun _ _ => BTrip.blk fun g x g' e => by rw [get_apply] at e; cases e; rfl, rb_get, KC.get'⟩

theorem emit' {b : Blob} (hb : b.par = []) : NRK (emit b : CM Map Nat) := ⟨np_emit hb, rb_emit b, KC.emit' b⟩

theorem emir' {o : Nat} {b : Blob} (hb : b.par = []) : NRK (emir o b : CM Map Unit) :=
  ⟨fun PB h0 => BTrip.emir' (by rw [hb]; exact h0 _), rb_emir o b, KC.emir' o b⟩

/-- A `+foldlM` of such steps. -/
theorem foldlM' {α β : Type} {F : α → β → CM Map α} (hF : ∀ a b, NRK (F a b)) :
    ∀ (l : List β) (init : α), NRK (l.foldlM F init : CM Map α)
  | [], init => by rw [List.foldlM_nil]; exact pure' init
  | b :: l, init => by rw [List.foldlM_cons]; exact bind' (hF init b) fun a => foldlM' hF l a

end NRK

theorem nrk_reN : ∀ n : Nat, NRK (reN n : CM Map (List Nat))
  | 0 => by unfold reN; exact NRK.pure' _
  | n + 1 => by unfold reN; exact NRK.bind' NRK.re' fun _ => NRK.bind' (nrk_reN n) fun _ => NRK.pure' _

theorem nrk_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat), NRK (monoTryLoop fail ned r o : CM Map Nat)
  | Need.none, r, o => by unfold monoTryLoop; exact NRK.pure' _
  | Need.this rn, r, o => by unfold monoTryLoop; exact NRK.ite' _ NRK.crash (NRK.emit' rfl)
  | Need.pair h t, r, o => by
    unfold monoTryLoop
    exact NRK.bind' NRK.re' fun rt => NRK.bind' NRK.re' fun rh => NRK.bind' (nrk_monoTryLoop fail t rt o) fun ot =>
      NRK.bind' (nrk_monoTryLoop fail h rh ot) fun oh => NRK.bind' (NRK.emit' rfl) fun os => NRK.emit' rfl
  | Need.both rn h t, r, o => by
    unfold monoTryLoop
    exact NRK.bind' NRK.re' fun rt => NRK.bind' NRK.re' fun rh => NRK.bind' (nrk_monoTryLoop fail t rt o) fun ot =>
      NRK.bind' (nrk_monoTryLoop fail h rh ot) fun oh =>
        NRK.ite' _ NRK.crash (NRK.bind' (NRK.emit' rfl) fun os => NRK.emit' rfl)

theorem nrk_monoTryCall (ned : Need) (opt sub pes : Nat) : NRK (monoTryCall ned opt sub pes : CM Map Nat) :=
  nrk_monoTryLoop pes ned sub opt

theorem nrk_needOrdAllocRegs (bNed : NeedOrd) : NRK (needOrdAllocRegs bNed : CM Map Need) :=
  ⟨np_qm (qm_needOrdAllocRegs bNed), kum_needOrdAllocRegs bNed, by
    induction bNed with
    | none => unfold needOrdAllocRegs; exact KC.pure' _
    | this => unfold needOrdAllocRegs; exact KC.bind' KC.re' fun _ => KC.pure' _
    | pair p q ihp ihq =>
      unfold needOrdAllocRegs
      exact KC.bind' ihp fun _ => KC.bind' ihq fun _ => KC.ite' _ KC.crash (KC.pure' _)
    | both p q ihp ihq =>
      unfold needOrdAllocRegs
      exact KC.bind' KC.re' fun _ => KC.bind' ihp fun _ => KC.bind' ihq fun _ => KC.ite' _ KC.crash (KC.pure' _)⟩

theorem nrk_softCutM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need), NRK (softCutM axs sur k src ned : CM Map (List Pole × List (Nat × Nat × Need)))
  | _, Need.none => by unfold softCutM; exact NRK.pure' _
  | src, Need.this r => by
    unfold softCutM
    split
    · exact NRK.pure' _
    · exact NRK.ite' _ NRK.crash (NRK.pure' _)
  | src, Need.pair h t => by
    have go : NRK ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      NRK.bind' NRK.re' fun rh => NRK.bind' NRK.re' fun rt => NRK.bind' (nrk_softCutM axs sur k rh h) fun _ =>
        NRK.bind' (nrk_softCutM axs sur k rt t) fun _ => NRK.pure' _
    unfold softCutM
    split
    · exact NRK.pure' _
    · split
      · exact NRK.crash
      · exact NRK.pure' _
      · exact go
    · exact go
  | src, Need.both r h t => by
    have go : NRK ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      NRK.ite' _ NRK.crash (NRK.bind' NRK.re' fun rh => NRK.bind' NRK.re' fun rt =>
        NRK.bind' (nrk_softCutM axs sur k rh h) fun _ => NRK.bind' (nrk_softCutM axs sur k rt t) fun _ => NRK.pure' _)
    unfold softCutM
    rcases hs : softAxis axs (Need.both r h t) with _ | _ | q
    · simp only [hs]; exact NRK.pure' _
    · simp only [hs]; exact go
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq]; exact NRK.crash
      · simp only [hs, hq]; exact NRK.pure' _
      · simp only [hs, hq]; exact go

theorem nrk_softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)),
      NRK (softCutsM axs sur k req acc : CM Map (List Pole × List (Nat × Nat × Need)))
  | [], _ => by unfold softCutsM; exact NRK.pure' _
  | (src, ned) :: rest, acc => by
    unfold softCutsM
    exact NRK.bind' (nrk_softCutM axs sur k src ned) fun _ => nrk_softCutsM axs sur k rest _

theorem nrk_softConsM (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), NRK (softConsM tom ned axe k : CM Map (List Pole × Nat))
  | ned, axe, k => by
    unfold softConsM
    split
    · exact NRK.pure' _
    · split
      · exact NRK.pure' _
      · exact NRK.pure' _
      · exact NRK.bind' NRK.re' fun r => by split <;> first | exact NRK.pure' _ | exact NRK.crash
      · exact NRK.bind' (nrk_softConsM tom _ _ _) fun _ => NRK.bind' (nrk_softConsM tom _ _ _) fun _ =>
          NRK.bind' NRK.re' fun _ => NRK.pure' _

theorem nrk_coerceSoftW : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)),
    NRK (coerceSoftW np ned req : CM Map (Need × List (Nat × Need)))
  | NeedOrd.none, ned, req => by unfold coerceSoftW; exact NRK.ite' _ (NRK.pure' _) NRK.crash
  | NeedOrd.this, ned, req => by
    unfold coerceSoftW
    cases ned <;> first | exact NRK.pure' _ | exact NRK.bind' NRK.re' fun _ => NRK.pure' _
  | NeedOrd.pair p q, ned, req => by
    have go : ∀ h t, NRK ((do
        let (hed, req1) ← coerceSoftW p h req
        let (tel, req2) ← coerceSoftW q t req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2)) :
          CM Map (Need × List (Nat × Need))) := fun h t =>
      NRK.bind' (nrk_coerceSoftW p h req) fun x =>
        NRK.bind' (nrk_coerceSoftW q t x.2) fun y => NRK.ite' _ NRK.crash (NRK.pure' _)
    unfold coerceSoftW
    cases ned <;> first | exact go _ _ | exact NRK.crash
  | NeedOrd.both p q, ned, req => by
    have go : ∀ r h t, NRK ((do
        let (hed, req1) ← coerceSoftW p h req
        let (tel, req2) ← coerceSoftW q t req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2)) :
          CM Map (Need × List (Nat × Need))) := fun r h t =>
      NRK.bind' (nrk_coerceSoftW p h req) fun x =>
        NRK.bind' (nrk_coerceSoftW q t x.2) fun y => NRK.ite' _ NRK.crash (NRK.pure' _)
    unfold coerceSoftW
    cases ned <;> first | exact go _ _ _ | exact NRK.bind' NRK.re' fun r => go r _ _

theorem nrk_addOps (o : Nat) (ops : List Pole) : NRK (addOps o ops : CM Map Unit) :=
  ⟨fun _ _ => BTrip.quiet (QuietOn.ofQM (QM.addOps' _ _)), rb_addOps _ _, ⟨fun g x g' e => by
    unfold addOps at e
    split at e
    · cases e; rfl
    · obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e; cases e; rfl⟩⟩

/-- **`+coerce-soft`** makes no parameter, grows `re`, keeps `cond`. -/
theorem nrk_coerceSoftM (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) :
    NRK (coerceSoftM b rin np ned o : CM Map (Need × Nat)) := by
  unfold coerceSoftM
  exact NRK.bind' (nrk_coerceSoftW _ _ _) fun ⟨nd, req⟩ => NRK.bind' NRK.get' fun g =>
    NRK.ite' _ (NRK.pure' _) (NRK.bind' (nrk_softConsM _ _ _ _) fun ⟨kon, rub⟩ =>
      NRK.bind' (NRK.emit' rfl) fun fail =>
        NRK.bind' (NRK.foldlM' (fun _ _ => nrk_monoTryCall _ _ _ _) _ _) fun _ => NRK.pure' _)

/-! ## The triple of `AB`, `re` growing -/

/-- `re` grows. -/
def KRe (g g' : Comp.Gen Map) : Prop := g.re ≤ g'.re

theorem kr_trans : ∀ g0 g1 g2 : Comp.Gen Map, KRe g0 g1 → KRe g1 g2 → KRe g0 g2 :=
  fun _ _ _ a b => Nat.le_trans a b

theorem kr_refl : ∀ g : Comp.Gen Map, KRe g g := fun _ => Nat.le_refl _

/-- **A step of `NRK` keeps `AB`**; its post from its runs. -/
theorem abT_of {α : Type} {P : Comp.Gen Map → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : NRK m) (hq : ∀ g x g', m g = some (x, g') → P g → Q x g') : Trip id AB KRe P m Q :=
  ⟨fun g x g' A p e => ⟨ab_of_le ((h.np (PBR g.re) (pbr_nil g.re)).run g x g' A trivial e).1 (h.rb g x g' e).1,
    (h.rb g x g' e).1, hq g x g' e p⟩⟩

/-- The same, a pre that `re`'s growth keeps riding along. -/
theorem abT_np {α : Type} {P : Comp.Gen Map → Prop} {m : CM Map α} (h : NRK m)
    (hP : ∀ g g', g.re ≤ g'.re → P g → P g') : Trip id AB KRe P m (fun _ => P) :=
  abT_of h fun g x g' e p => hP g g' (h.rb g x g' e).1 p

/-- **`+emit` of a block whose parameters are distinct and below `re`.** -/
theorem abT_emit {P : Comp.Gen Map → Prop} {Q : Nat → Comp.Gen Map → Prop} (b : Blob)
    (hb : ∀ g, P g → PBR g.re b.par b.fin)
    (hq : ∀ g x g', (emit b : CM Map Nat) g = some (x, g') → P g → Q x g') :
    Trip id AB KRe P (emit b : CM Map Nat) Q :=
  ⟨fun g x g' A p e => ⟨ab_of_le ((BTrip.emit' (hb g p)).run g x g' A trivial e).1 (rb_emit b g x g' e).1,
    (rb_emit b g x g' e).1, hq g x g' e p⟩⟩

/-- **`re`**: the register is below the new `re`. -/
theorem abT_re {P : Comp.Gen Map → Prop} {Q : Nat → Comp.Gen Map → Prop}
    (hq : ∀ g, P g → Q g.re { g with re := g.re + 1 }) : Trip id AB KRe P (re : CM Map Nat) Q :=
  abT_of NRK.re' fun g x g' e p => by
    rw [re_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hq g p

/-- A step that leaves the state. -/
theorem abT_same {α : Type} {P : Comp.Gen Map → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g' = g) (hq : ∀ g x, m g = some (x, g) → P g → Q x g) :
    Trip id AB KRe P m Q :=
  ⟨fun g x g' A p e => by
    obtain rfl := h g x g' e
    exact ⟨A, Nat.le_refl _, hq _ _ e p⟩⟩

/-- A pure premise of the pre. -/
theorem abT_pre {α : Type} {c : Prop} {P : Comp.Gen Map → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : c → Trip id AB KRe P m Q) : Trip id AB KRe (fun g => c ∧ P g) m Q :=
  ⟨fun g x g' A p e => (h p.1).run g x g' A p.2 e⟩

/-- A pre that `re`'s growth keeps rides along any triple. -/
theorem abT_frame {α : Type} {P F : Comp.Gen Map → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : Trip id AB KRe P m Q) (hF : ∀ g g', g.re ≤ g'.re → F g → F g') :
    Trip id AB KRe (fun g => P g ∧ F g) m (fun x g => Q x g ∧ F g) :=
  Trip.frame h fun s s' k f => hF s s' k f

/-! ## The needs of `req` -/

/-- **A need whose registers are distinct and below `R`.** -/
def NdLt (R : Nat) (n : Need) : Prop := (flattenNeed n).Nodup ∧ ∀ y ∈ flattenNeed n, y < R

/-- **The req fact of an entry**: every need of its `req` has distinct registers below `R`. -/
def ReqLt (R : Nat) (s : SoftCall) : Prop := ∀ p ∈ s.req, NdLt R p.2

theorem ndLt_sub {R : Nat} {a b : Need} (hs : (flattenNeed a).Sublist (flattenNeed b)) (H : NdLt R b) : NdLt R a :=
  ⟨H.1.sublist hs, fun y hy => H.2 y (hs.subset hy)⟩

theorem ndLt_mono {R R' : Nat} {a : Need} (H : NdLt R a) (hR : R ≤ R') : NdLt R' a :=
  ⟨H.1, fun y hy => Nat.lt_of_lt_of_le (H.2 y hy) hR⟩

theorem ndLt_pair {R : Nat} {a b : Need} (H : NdLt R (Need.pair a b)) : NdLt R a ∧ NdLt R b :=
  ⟨ndLt_sub (List.sublist_append_left _ _) H, ndLt_sub (List.sublist_append_right _ _) H⟩

theorem ndLt_both {R r : Nat} {a b : Need} (H : NdLt R (Need.both r a b)) :
    NdLt R a ∧ NdLt R b ∧ NdLt R (Need.pair a b) :=
  ⟨ndLt_sub ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)) H,
   ndLt_sub ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)) H,
   ndLt_sub (List.sublist_cons_self _ _) H⟩

/-- **Every need `+soft-cut` hands on is a part of its own.** -/
theorem softCutM_nd {R : Nat} (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need) (g : Comp.Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutM axs sur k src ned : CM Map _) g = some (x, g') → NdLt R ned → ∀ t ∈ x.2, NdLt R t.2.2
  | _, Need.none, g, x, g', e, hn => by
    unfold softCutM at e
    simp only [pure_apply] at e; cases e
    intro t ht; exact absurd ht List.not_mem_nil
  | src, Need.this r, g, x, g', e, hn => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q
    · simp only [hl] at e
      split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hl] at e
      simp only [pure_apply] at e; cases e
      intro t ht; rw [List.mem_singleton.mp ht]; exact hn
  | src, Need.pair a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, NdLt R t.2.2 := by
      intro g x g' e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_nd axs sur k rh a _ (oh, th) _ e3 (ndLt_pair hn).1 t ht
      · exact softCutM_nd axs sur k rt b _ (ot, tt) _ e4 (ndLt_pair hn).2 t ht
    unfold softCutM at e
    split at e
    · simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · exact go g x g' e
    · exact go g x g' e
  | src, Need.both r a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, NdLt R t.2.2 := by
      intro g x g' e
      split at e
      · cases e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_nd axs sur k rh a _ (oh, th) _ e3 (ndLt_both hn).1 t ht
      · exact softCutM_nd axs sur k rt b _ (ot, tt) _ e4 (ndLt_both hn).2.1 t ht
    unfold softCutM at e
    rcases hs : softAxis axs (Need.both r a b) with _ | _ | q
    · simp only [hs] at e; simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hs] at e; exact go g x g' e
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq] at e; cases e
      · simp only [hs, hq] at e; simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · simp only [hs, hq] at e; exact go g x g' e

/-- **The loop over `req`**: every need it hands on is a part of a need of `req`. -/
theorem softCutsM_nd {R : Nat} (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen Map)
      (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutsM axs sur k req acc : CM Map _) g = some (x, g') → (∀ p ∈ req, NdLt R p.2) →
        (∀ t ∈ acc.2, NdLt R t.2.2) → ∀ t ∈ x.2, NdLt R t.2.2
  | [], acc, g, x, g', e, _, ha => by
    unfold softCutsM at e
    simp only [pure_apply] at e; cases e; exact ha
  | (src, ned) :: rest, acc, g, x, g', e, hr, ha => by
    unfold softCutsM at e
    obtain ⟨⟨o, t⟩, g1, e1, e⟩ := bind_some e
    exact softCutsM_nd axs sur k rest _ g1 x g' e (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      fun p hp => (List.mem_append.mp hp).elim
        (softCutM_nd axs sur k src ned g (o, t) g1 e1 (hr _ List.mem_cons_self) p) (ha p)

/-- **The tries** are parts of the needs `+soft-cut` hands on. -/
theorem softTriesP_nd {R : Nat} {tops : List (Nat × Nat × Need)} (h : ∀ t ∈ tops, NdLt R t.2.2) :
    ∀ t ∈ softTriesP tops, NdLt R t.2.2 := by
  intro t ht
  unfold softTriesP at ht
  obtain ⟨⟨q, r, n⟩, ha, e⟩ := List.mem_filterMap.mp ht
  have hn := h _ ha
  cases n with
  | none => cases e
  | this _ => cases e
  | pair a b => cases e; exact hn
  | both _ a b => cases e; exact (ndLt_both hn).2.2

/-- `reN`'s registers are fresh, below the new `re`. -/
theorem reN_lt : ∀ (n : Nat) (g : Comp.Gen Map) (l : List Nat) (g' : Comp.Gen Map),
    (reN n : CM Map (List Nat)) g = some (l, g') → g.re ≤ g'.re ∧ ∀ y ∈ l, g.re ≤ y ∧ y < g'.re
  | 0, g, l, g', e => by
    unfold reN at e
    simp only [pure_apply] at e; cases e
    exact ⟨Nat.le_refl _, fun y hy => absurd hy List.not_mem_nil⟩
  | n + 1, g, l, g', e => by
    unfold reN at e
    obtain ⟨r, g1, e1, e⟩ := bind_some e
    rw [re_apply] at e1
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨rest, g2, e2, e⟩ := bind_some e
    simp only [pure_apply] at e; cases e
    obtain ⟨le2, h2⟩ := reN_lt n _ rest _ e2
    simp only at le2 h2
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨Nat.le_refl _, by omega⟩
    · have := h2 y hy; exact ⟨by omega, this.2⟩

/-! ## `+soft-emit` keeps `AB` -/

/-- **`+soft-try`**: its merge has the registers of the try's need, then the flag `f`, fresh. -/
theorem abT_softTry {R : Nat} (src : Nat) (ned : Need) (pre f nxt : Nat) (hn : NdLt R ned) :
    Trip id AB KRe (fun g => R ≤ f ∧ f < g.re) (softTry src ned pre f nxt : CM Map Nat) (fun _ _ => True) := by
  unfold softTry
  dsimp only
  refine Trip.bind' kr_trans (abT_emit (Q := fun _ _ => True) _ (fun g p => ⟨?_, ?_⟩) fun _ _ _ _ _ => trivial)
    fun merge => Trip.bind' kr_trans (abT_of (nrk_needOrdAllocRegs _) fun _ _ _ _ _ => trivial) fun tem =>
    Trip.bind' kr_trans (abT_of (NRK.emit' rfl) fun _ _ _ _ _ => trivial) fun good =>
    Trip.bind' kr_trans (abT_of NRK.re' fun _ _ _ _ _ => trivial) fun zero =>
    Trip.bind' kr_trans (abT_of NRK.re' fun _ _ _ _ _ => trivial) fun one =>
    Trip.bind' kr_trans (abT_of (NRK.emit' rfl) fun _ _ _ _ _ => trivial) fun bad =>
    abT_of (nrk_monoTryCall _ _ _ _) fun _ _ _ _ _ => trivial
  · refine List.nodup_append.mpr ⟨hn.1, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hn.2 a ha) p.1)
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact Nat.lt_of_lt_of_le (hn.2 y hy) (Nat.le_of_lt (Nat.lt_of_le_of_lt p.1 p.2))
    · rw [List.mem_singleton.mp hy]; exact p.2

/-- **The loop of `flag`**: each try with its flag, all flags fresh. -/
theorem abT_softFlagLoop {R : Nat} (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    (∀ t ∈ tops, NdLt R t.2.2) →
    Trip id AB KRe (fun g => ∀ y ∈ fla, R ≤ y ∧ y < g.re) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
      (fun _ _ => True)
  | [], fla, nxt, _ => by
    unfold softFlagLoop
    exact Trip.pure' kr_refl fun _ _ => trivial
  | (_, r, ned) :: tops, fl :: fla, nxt, hT => by
    unfold softFlagLoop
    dsimp only
    have hF : ∀ g g' : Comp.Gen Map, g.re ≤ g'.re → (∀ y ∈ fla, R ≤ y ∧ y < g.re) → ∀ y ∈ fla, R ≤ y ∧ y < g'.re :=
      fun g g' k h y hy => ⟨(h y hy).1, Nat.lt_of_lt_of_le (h y hy).2 k⟩
    exact Trip.bind' kr_trans
      (Trip.conseq (abT_frame (abT_softTry r ned _ fl nxt (hT _ List.mem_cons_self)) hF)
        (fun g p => ⟨p fl List.mem_cons_self, fun y hy => p y (List.mem_cons_of_mem _ hy)⟩) (fun _ _ q => q.2))
      fun n => Trip.bind' kr_trans (abT_softFlagLoop f0 tops fla n fun t ht => hT t (List.mem_cons_of_mem _ ht))
        fun _ => Trip.pure' kr_refl fun _ _ => trivial
  | _ :: _, [], _, _ => by
    unfold softFlagLoop
    exact Trip.fail

/-- **`flag`** of `+soft-emit`. -/
theorem abT_softFlag {R : Nat} (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) (hT : ∀ t ∈ tries, NdLt R t.2.2) :
    Trip id AB KRe (fun g => R ≤ g.re) (softFlag s ops tries ht lt fail : CM Map Nat) (fun _ _ => True) := by
  unfold softFlag
  refine Trip.bind' kr_trans (abT_re (Q := fun _ g => R ≤ g.re) fun g p => Nat.le_succ_of_le p) fun f0 => ?_
  refine Trip.bind' kr_trans (abT_of (Q := fun fla g => ∀ y ∈ fla.reverse, R ≤ y ∧ y < g.re) (nrk_reN _)
    fun g fla g' e p y hy => ?_) fun fla => ?_
  · have := (reN_lt _ g fla g' e).2 y (List.mem_reverse.mp hy)
    exact ⟨Nat.le_trans p this.1, this.2⟩
  · exact Trip.bind' kr_trans (abT_softFlagLoop f0 tries.reverse fla.reverse _ fun t ht => hT t (List.mem_reverse.mp ht))
      fun _ => Trip.bind' kr_trans (abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial) fun _ =>
        Trip.bind' kr_trans (abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial) fun _ => Trip.pure' kr_refl fun _ _ => trivial

/-- **The `%mean` branch**: its join has the fresh `[rum]`; the flag step is a parameter. -/
theorem abT_softEmitMean {P : Comp.Gen Map → Prop} (hP : ∀ g g', g.re ≤ g'.re → P g → P g')
    (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat) (kon : List Pole) (rub : Nat)
    (hf : ∀ fail, Trip id AB KRe P (flag fail) (fun _ _ => True)) :
    Trip id AB KRe P (softEmitMean aux out plain flag kon rub) (fun _ _ => True) := by
  unfold softEmitMean
  split
  · exact Trip.fail
  · refine Trip.bind' kr_trans (abT_re (Q := fun rum g => rum < g.re ∧ P g)
      fun g p => ⟨Nat.lt_succ_self _, hP g _ (Nat.le_succ _) p⟩) fun rum => ?_
    refine Trip.bind' kr_trans (abT_emit (Q := fun _ g => P g) _
      (fun g p => ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => by rw [List.mem_singleton.mp hy]; exact p.1⟩)
      fun g x g' e p => hP g g' (rb_emit _ g x g' e).1 p.2) fun join => ?_
    refine Trip.bind' kr_trans (abT_np (NRK.emit' rfl) hP) fun fail => ?_
    refine Trip.bind' kr_trans (abT_same (Q := fun _ => P) (fun g x g' e => (blobAt_eq e).1) fun _ _ _ p => p)
      fun pla => ?_
    refine Trip.ite' _ Trip.fail ?_
    refine Trip.bind' kr_trans (abT_np (NRK.emir' rfl) hP) fun _ => ?_
    refine Trip.bind' kr_trans (hf fail) fun f => ?_
    refine Trip.bind' kr_trans (abT_same (Q := fun _ _ => True) (fun g x g' e => (blobAt_eq e).1)
      fun _ _ _ _ => trivial) fun epi => ?_
    by_cases hc : epi.par ≠ [] ∨ hopJmp epi.fin = Option.none
    · rw [if_pos hc]; exact Trip.fail
    · rw [if_neg hc]
      have hp : epi.par = [] := Classical.byContradiction fun h => hc (Or.inl h)
      exact Trip.bind' kr_trans (abT_of (NRK.emit' hp) fun _ _ _ _ _ => trivial) fun _ =>
        Trip.bind' kr_trans (abT_of (NRK.emit' rfl) fun _ _ _ _ _ => trivial) fun _ =>
          abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial

/-- **`+soft-emit` keeps `AB`** from the req fact of the entry at a bound `R` below `re`. -/
theorem abT_softEmit {R : Nat} (o : Nat) (s : SoftCall) (hs : ReqLt R s) :
    Trip id AB KRe (fun g => R ≤ g.re) (softEmit (Map := Map) o s : CM Map Unit) (fun _ _ => True) := by
  have hP : ∀ g g' : Comp.Gen Map, g.re ≤ g'.re → R ≤ g.re → R ≤ g'.re := fun _ _ k p => Nat.le_trans p k
  unfold softEmit
  refine Trip.ite' _ (Trip.pure' kr_refl fun _ _ => trivial) ?_
  refine Trip.bind' kr_trans (abT_of (Q := fun x g => (∀ t ∈ x.2, NdLt R t.2.2) ∧ R ≤ g.re) (nrk_softCutsM _ _ _ _ _)
    fun g x g' e p => ⟨softCutsM_nd _ _ _ _ _ g x g' e hs fun t ht => absurd ht List.not_mem_nil,
      hP g g' ((nrk_softCutsM _ _ _ _ _).rb g x g' e).1 p⟩) fun ⟨opsC, topsC⟩ => abT_pre fun hT => ?_
  have hTr := softTriesP_nd hT
  dsimp only
  refine Trip.bind' kr_trans (abT_same (Q := fun _ g => R ≤ g.re)
    (fun g x g' e => by obtain ⟨b, t⟩ := x; exact (hopOf_eq e).1) fun _ _ _ p => p) fun ⟨hed, ht⟩ => ?_
  dsimp only
  refine Trip.ite' _ (abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial) ?_
  refine Trip.bind' kr_trans (abT_same (Q := fun _ g => R ≤ g.re)
    (fun g x g' e => by obtain ⟨b, t⟩ := x; exact (hopOf_eq e).1) fun _ _ _ p => p) fun ⟨_, lt⟩ => ?_
  dsimp only
  refine Trip.bind' kr_trans (abT_np (nrk_softConsM _ _ _ _) hP) fun ⟨kon, rub⟩ => ?_
  dsimp only
  refine Trip.ite' _ (abT_softEmitMean hP _ _ _ _ _ _ fun fail => abT_softFlag _ _ _ _ _ _ hTr) ?_
  have kin0 : Trip id AB KRe (fun g => R ≤ g.re) ((do
      let proOpt ← re
      let proPes ← re
      let merged ← re
      let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
      emir s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
        Termin.hop ⟨[some proOpt], merge⟩⟩
      emit ⟨[], [callOpR s.b s.rin Option.none (some rub) [] proPes], Termin.hop ⟨[some proPes], merge⟩⟩) :
        CM Map Nat) (fun _ g => R ≤ g.re) :=
    Trip.bind' kr_trans (abT_np NRK.re' hP) fun _ => Trip.bind' kr_trans (abT_np NRK.re' hP) fun _ =>
      Trip.bind' kr_trans (abT_re (Q := fun merged g => merged < g.re ∧ R ≤ g.re)
        fun g p => ⟨Nat.lt_succ_self _, Nat.le_succ_of_le p⟩) fun merged =>
      Trip.bind' kr_trans (abT_emit (Q := fun _ g => R ≤ g.re) _
        (fun g p => ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => by rw [List.mem_singleton.mp hy]; exact p.1⟩)
        fun g x g' e p => hP g g' (rb_emit _ g x g' e).1 p.2) fun merge =>
      Trip.bind' kr_trans (abT_np (NRK.emir' rfl) hP) fun _ => abT_np (NRK.emit' rfl) hP
  refine Trip.bind' kr_trans (Trip.ite' _ (abT_np (NRK.emit' rfl) hP) (Trip.ite' _ kin0 Trip.fail)) fun pes => ?_
  refine Trip.bind' kr_trans (abT_np (NRK.emit' rfl) hP) fun fail => ?_
  refine Trip.bind' kr_trans (abT_np NRK.get' hP) fun g => ?_
  split
  · exact Trip.fail
  · exact Trip.bind' kr_trans (abT_softFlag _ _ _ _ _ _ hTr) fun _ => Trip.pure' kr_refl fun _ _ => trivial
  · exact Trip.bind' kr_trans (abT_of (NRK.foldlM' (fun _ _ => nrk_monoTryCall _ _ _ _) _ _) fun _ _ _ _ _ => trivial)
      fun _ => Trip.bind' kr_trans (abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial) fun _ =>
        abT_of (NRK.emir' rfl) fun _ _ _ _ _ => trivial

/-- **`+soft-done`'s loop** keeps `AB` from the req fact of every listed entry at a bound below `re`. -/
theorem abT_softDoneL {R : Nat} : ∀ (l : List (Nat × SoftCall)), (∀ p ∈ l, ReqLt R p.2) →
    Trip id AB KRe (fun g => R ≤ g.re) (softDoneL softEmit l : CM Map Unit) (fun _ _ => True)
  | [], _ => by
    unfold softDoneL
    exact Trip.pure' kr_refl fun _ _ => trivial
  | (o, s) :: rest, h => by
    unfold softDoneL
    exact Trip.bind' kr_trans
      (Trip.conseq (abT_frame (F := fun g => R ≤ g.re) (abT_softEmit o s (h _ List.mem_cons_self))
        fun _ _ k p => Nat.le_trans p k) (fun g p => ⟨p, p⟩) (fun _ _ q => q.2))
      fun _ => abT_softDoneL rest fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- **`+soft-done` keeps `AB`.** -/
theorem ab_softDone {R : Nat} {tapS : Map SoftCall → List (Nat × SoftCall)} {st : GenSf Map} {g' : Comp.Gen Map}
    (h : softDone softEmit tapS st = some g') (A : AB st.g) (hR : R ≤ st.g.re)
    (hs : ∀ p ∈ tapS st.soft, ReqLt R p.2) : AB g' := by
  unfold softDone at h
  split at h
  · cases h; exact A
  · obtain ⟨⟨u, g''⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ((abT_softDoneL _ hs).run st.g u g'' A hR e).1

/-! ## The finish -/

/-- **The req fact on a soft map at `g`**: every need of every entry's `req` has distinct registers
below `re`. -/
def SoftReqLt (g : Comp.Gen Map) (sm : Map SoftCall) : Prop :=
  ∀ k e, HoonMap.get sm k = some e → ReqLt g.re e

variable {S : Type} [HoonSet S]

/-- **For track L2** (`+coerce-lazy`'s patch, not unfolded here): `+coerce-lazy` with soft calls makes
no block parameter (`np`, in the style of `neutral_ab`), grows `re`, and keeps the req fact when the
registers of its tree are distinct and below `re` (`+soft-ask` asks for parts of the tree's needs). -/
structure CoerceOK (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop where
  np : ∀ (ned : Need) (less : Cape) (o : Nat) (l : Lazy S) (PB : List Nat → Termin → Prop), (∀ f, PB [] f) →
    BTrip GenSf.g PB (coerceLazyLS (Map := Map) ned less o l)
  re : ∀ (ned : Need) (less : Cape) (o : Nat) (l : Lazy S) (s s' : GenSf Map) (u : Unit),
    coerceLazyLS ned less o l s = some (u, s') → s.g.re ≤ s'.g.re
  req : ∀ (ned : Need) (less : Cape) (o : Nat) (l : Lazy S) (s s' : GenSf Map) (u : Unit),
    coerceLazyLS ned less o l s = some (u, s') → GXL s.g.re l → SoftReqLt s.g s.soft → SoftReqLt s'.g s'.soft

/-- **The req fact at the end of the run** (a run fact, open): after `runLCS2` from `gen0`, every need
of every soft entry's `req` has distinct registers below `re`. -/
def SoftReqEnd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    SoftReqLt g1.g g1.soft

/-- **The state `finishLFCS2` hands to `finPes`**: after the run, `+need-ord-alloc-regs`,
`+coerce-lazy`, `+soft-done` and the baked immediates. -/
def FinState (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) (g4 : Comp.Gen Map) : Prop :=
  ∃ (nex : NextL S) (g1 : GenSf Map) (nedFinal : Need) (g2 : Comp.Gen Map) (g3 : GenSf Map) (g3' : Comp.Gen Map),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) ∧
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some ((), g3) ∧
    softDone softEmit tapS g3 = some g3' ∧
    (addOps nex.th.there ((bake nedFinal).2.map fun (r, v) => Pole.imm v r) : CM Map Unit) g3' = some ((), g4)

/-- **`finishLFCS2` ends in `finPes` at a `FinState`.** -/
theorem finState_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight Map} (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) :
    ∃ g4 ned o, FinState (S := S) env snd tapS nm ord less bake g4 ∧ finPes env.ring pes ned o g4 = some c := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedFinal, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨g4, _, _, ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩, h⟩

/-- **`AB` at the state handed to `finPes`**: through the run (`ab_runLCS2`), `+need-ord-alloc-regs`,
`+coerce-lazy` (`CoerceOK`), `+soft-done` (`ab_softDone`, its req fact from `SoftReqEnd` and
`CoerceOK.req` on the tree that `gx_runLCS2` gives), the baked immediates. -/
theorem ab_finState {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hC : CoerceOK S Map) (hR : SoftReqEnd (S := S) (Map := Map) env snd nm)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : AB g4 := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩ := hF
  have A0 : AB (GenSf.ofGen (gen0 : Comp.Gen Map)).g := fun k b hb => by
    simp only [GenSf.ofGen, gen0, HoonMap.get_empty] at hb; cases hb
  have A1 := ab_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial A0 h1
  have G1 := (gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have A2 : AB g2 := ((abT_of (P := fun _ => True) (nrk_needOrdAllocRegs ord) fun _ _ _ _ _ => trivial).run g1.g _ g2 A1 trivial h2).1
  have r2 := ((nrk_needOrdAllocRegs ord).rb g1.g _ g2 h2).1
  have A3 : AB g3.g := ab_of_le ((hC.np nedFinal less nex.th.there nex.laz (PBR g2.re) (pbr_nil _)).run ⟨g2, g1.soft⟩ _ _ A2 trivial h3).1
    (hC.re _ _ _ _ _ _ _ h3)
  have G2 : GXL g2.re nex.laz := ⟨G1.1, fun y hy => Nat.lt_of_lt_of_le (G1.2 y hy) r2⟩
  have R1 : SoftReqLt g2 g1.soft := fun k e he p hp => ndLt_mono (hR nex g1 h1 k e he p hp) r2
  have R3 := hC.req _ _ _ _ _ _ _ h3 G2 R1
  have A3' := ab_softDone (R := g3.g.re) h4 A3 (Nat.le_refl _) fun p hp => R3 p.1 p.2 (hT _ p hp)
  exact ((abT_of (P := fun _ => True) (nrk_addOps _ _) fun _ _ _ _ _ => trivial).run g3' _ g4 A3' trivial h5).1

/-- **The proxy fact at `g`**: no parameter is a key of `cond` (`+to-straight` renames a parameter
through `unproxy`). -/
def KeyFree (g : Comp.Gen Map) : Prop :=
  ∀ k b, HoonMap.get g.blocks k = some b → ∀ r ∈ b.par, HoonMap.get g.cond r = Option.none

/-- **`ParNodup` of the straight `finPes` returns** from `AB` and the proxy fact at its state: at a
pessimized need `+coerce-soft` makes no parameter and keeps `cond` (`nrk_coerceSoftM`). -/
theorem parNodup_finPes {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need} {o : Nat}
    {g : Comp.Gen Map} {c : Straight Map} (A : AB g) (hK : KeyFree g) (h : finPes ring pes ned o g = some c) :
    Opt.ParNodup c.blocks := by
  cases pes with
  | none => exact finPes_none_parNodup (ab_iff.mp A).1 hK h
  | some bp =>
    obtain ⟨b, np⟩ := bp
    unfold finPes at h
    obtain ⟨⟨⟨nd, first⟩, g'⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
    have N := nrk_coerceSoftM (Map := Map) b (ring b) np ned o
    have A' := ((abT_of (P := fun _ => True) N fun _ _ _ _ _ => trivial).run g _ g' A trivial e).1
    have kc := N.kc.keep g _ g' e
    have K' : AllB (fun par _ => ∀ r ∈ par, HoonMap.get g.cond r = Option.none) g' :=
      ((N.np _ fun _ r hr => absurd hr List.not_mem_nil).run g _ g' (fun k b hb => hK k b hb) trivial e).1
    exact toStraightF_parNodup (parNodupU_of (ab_iff.mp A').1 fun k b hb r hr => by rw [kc]; exact K' k b hb r hr) h

/-- **`ParNodup` of the n-ary soft straight** from `CoerceOK` (track L2), the req fact at the end of the
run (`SoftReqEnd`) and the proxy fact at the state handed to `finPes` (`KeyFree`, executed at the 483). -/
theorem parNodup_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hC : CoerceOK S Map) (hR : SoftReqEnd (S := S) (Map := Map) env snd nm)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hK : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → KeyFree g4)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : Opt.ParNodup c.blocks := by
  obtain ⟨g4, ned, o, hF, hp⟩ := finState_of h
  exact parNodup_finPes (ab_finState hC hR hT hF) (hK g4 hF) hp

#check @NRK
#check @nrk_coerceSoftM
#check @abT_of
#check @softCutM_nd
#check @softCutsM_nd
#check @softTriesP_nd
#check @reN_lt
#check @abT_softTry
#check @abT_softFlagLoop
#check @abT_softFlag
#check @abT_softEmitMean
#check @abT_softEmit
#check @abT_softDoneL
#check @ab_softDone
#check @CoerceOK
#check @SoftReqEnd
#check @FinState
#check @finState_of
#check @ab_finState
#check @KeyFree
#check @parNodup_finPes
#check @parNodup_finishLFCS2
#print axioms ab_softDone
#print axioms parNodup_finishLFCS2

end Raw
end SkaModel
end Formalization
