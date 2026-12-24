import lemmas.RunS.RunSoftEmitRel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The loop of `flag` of `+soft-emit` (Fable 5.2, 2026-12-17, track RN1)

Item B of the plan, debt D23, twenty-second Fable run.  `flag` of `+soft-emit` (the model `softFlag`) makes the
tries of a soft call in front of the block of its bond: `softFlagLoop` walks the tries last first, and each
try goes on to the one made before it; the last try goes on to the block of the bond.

1. `flagSem`: what the tries do to the store, in the order of the loop (the try that runs last is the head of
   the list): the registers of the need of a try receive the parts of its noun and its flag receives what the
   flag before it holds, where the noun fits; they receive 0 and the flag 1, where it does not.
2. `soft_flag_loop`: the law of `softFlagLoop`, from `soft_try`, on a state with no soft call open (the state
   `noSoft s` of `RunSoftTry.lean`): the blocks run from the first try to `nxt` and leave, below the bound `B`,
   the store of `flagSem`.
3. `freeSem`, `soft_free_loop`: the same for the tries that come last (`+soft-free` says yes: the fold of
   `monoTryCall`), from `mono_loopU`: the blocks run to `nxt` when every noun fits and to `fail` when one does
   not.

The premises are the facts of the tries that the harness rows `eTryNedIn`, `eTrySrc`, `eTryApart` (H35) stand
for, as hypotheses: OURS.  Nothing here is executed. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem optB_some {α β : Type} {x : Option α} {f : α → Option β} {r : β} (h : x.bind f = some r) :
    ∃ a, x = some a ∧ f a = some r := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem optM_some {α β : Type} {x : Option α} {f : α → β} {r : β} (h : x.map f = some r) :
    ∃ a, x = some a ∧ f a = r := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-! ## 1. The meaning of the tries of `flag` -/

/-- **What the tries of `flag` do to the store**, in the order of `softFlagLoop`: the head of the list is the
try that runs LAST, its flag is the head of the flags, and the flag before it is the next one (`f0` for the
try that runs first).  `u` is how a register is read (`unproxy cond`).  `none`: a register without a value. -/
def flagSem (u : Nat → Nat) (f0 : Nat) : List (Nat × Nat × Need) → List Nat → Regs → Option Regs
  | [], _, m => some m
  | _ :: _, [], _ => Option.none
  | (_, r, ned) :: tops, fl :: fla, m =>
    (flagSem u f0 tops fla m).bind fun m1 =>
      (read (u r) m1).bind fun x =>
        if fits ned x = true then
          (read (u (fla.headD f0)) m1).bind fun v =>
            (fillNeed whole ned x m1).map fun mF => HoonMap.put mF fl (some v)
        else some (HoonMap.put (rests (fun _ => A 0) (flattenNeed ned) m1) fl (some (A 1)))

/-! ## 2. The law of the loop -/

set_option maxHeartbeats 1600000 in
/-- **The law of the loop of `flag`** (`softFlagLoop`), from `soft_try`, on a state with no soft call open.
`B` is a bound at or below `re-gen` under which the flags, the registers of the needs and the sources (as they
are read) lie.  The blocks made run from the first try `fir` to `nxt` with no outcome of their own, and leave
below `B` the store of `flagSem`. -/
theorem soft_flag_loop (f0 B : Nat) : ∀ (L : List (Nat × Nat × Need)) (F : List Nat) (nxt : Nat)
    (s s' : GenSf TM) (fir f : Nat),
    liftS (softFlagLoop f0 L F nxt) s = some ((fir, f), s') → StOK s →
    (∀ o, HoonMap.get s.soft o = none) → nxt < s.g.bo → B ≤ s.g.re →
    f0 < B → HoonMap.get s.g.cond f0 = none →
    (∀ fl ∈ F, fl < B ∧ HoonMap.get s.g.cond fl = none) → F.Nodup → f0 ∉ F →
    (∀ t ∈ L, t.2.1 < s.g.re ∧ unproxy s.g.cond t.2.1 < B ∧
      ∀ k ∈ flattenNeed t.2.2, k < B ∧ HoonMap.get s.g.cond k = none ∧ k ≠ f0 ∧ k ∉ F) →
    MonoExt s s' ∧ (L = [] → f = f0 ∧ fir = nxt ∧ s' = s) ∧ (L ≠ [] → f = F.headD f0) ∧
    (L ≠ [] → s.g.bo ≤ fir ∧ fir < s'.g.bo) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        rq.filter (·.o == y) = []) →
      ∀ (st : σ) (m mS mE : Regs) (tr : Trace), Agree B mS m →
        flagSem (unproxy s.g.cond) f0 L F mS = some mE →
        ∃ m', runSoft O bl X rq scry st m tr ⟨[], fir⟩ = runSoft O bl X rq scry st m' tr ⟨[], nxt⟩ ∧
          Agree B mE m'
  | [], F, nxt, s, s', fir, f, h, hok, _, _, _, _, _, _, _, _, _ => by
    have e : some ((nxt, f0), s) = some ((fir, f), s') := h
    cases e
    refine ⟨MonoExt.refl hok, fun _ => ⟨rfl, rfl, rfl⟩, fun h => (h rfl).elim, fun h => (h rfl).elim, ?_⟩
    intro σ O scry bl X rq _ st m mS mE tr hag hsem
    have e : some mS = some mE := hsem
    cases e
    exact ⟨m, rfl, hag⟩
  | _ :: _, [], nxt, s, s', fir, f, h, _, _, _, _, _, _, _, _, _, _ => by
    have e : (Option.none : Option ((Nat × Nat) × GenSf TM)) = some ((fir, f), s') := h
    cases e
  | (q, r, ned) :: tops, fl :: fla, nxt, s, s', fir, f, h, hok, hns, hnxt, hB, hf0, hc0, hF, hnd, hf0F, hL => by
    obtain ⟨n, s1, h1, h⟩ := liftS_bind_some h
    obtain ⟨⟨fir', f'⟩, s2, h2, h⟩ := liftS_bind_some h
    have e : some ((fir', fl), s2) = some ((fir, f), s') := h
    cases e
    have h1' : liftS (softTry r ned (fla.headD f0) fl nxt) s = some (n, s1) := by cases fla <;> exact h1
    have hT := hL (q, r, ned) (List.mem_cons_self ..)
    have hfl := hF fl (List.mem_cons_self ..)
    have hpreB : fla.headD f0 < B ∧ HoonMap.get s.g.cond (fla.headD f0) = none ∧ fla.headD f0 ≠ fl ∧
        (∀ k ∈ flattenNeed ned, k ≠ fla.headD f0) := by
      cases fla with
      | nil =>
        exact ⟨hf0, hc0, fun e => hf0F (by rw [show f0 = fl from e]; exact List.mem_cons_self ..),
          fun k hk => (hT.2.2 k hk).2.2.1⟩
      | cons p fla' =>
        have hp := hF p (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨hp.1, hp.2,
          fun e => (List.nodup_cons.1 hnd).1 (by rw [← show p = fl from e]; exact List.mem_cons_self ..),
          fun k hk e => (hT.2.2 k hk).2.2.2
            (by rw [show k = p from e]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    have hup : unproxy s.g.cond (fla.headD f0) = fla.headD f0 := unproxy_fix hpreB.2.1
    obtain ⟨X1, ⟨hn1, hn2, _⟩, P1⟩ := soft_try r ned (fla.headD f0) fl nxt s s1 n h1' hok (hns nxt) hnxt hT.1
      (Nat.lt_of_lt_of_le hpreB.1 hB) (Nat.lt_of_lt_of_le hfl.1 hB)
      (fun k hk => Nat.lt_of_lt_of_le (hT.2.2 k hk).1 hB) (fun k hk => (hT.2.2 k hk).2.1) hfl.2
      (by rw [hup]; exact fun hin => hpreB.2.2.2 _ hin rfl) (by rw [hup]; exact hpreB.2.2.1)
    obtain ⟨X2, _, _, hfir, P2⟩ := soft_flag_loop f0 B tops fla n s1 s' fir f' h2 X1.ok
      (fun o => by rw [X1.soft]; exact hns o) hn2 (Nat.le_trans hB X1.re_le) hf0 (by rw [X1.cond]; exact hc0)
      (fun x hx => by rw [X1.cond]; exact hF x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.1 hnd).2
      (fun hin => hf0F (List.mem_cons_of_mem _ hin))
      (fun t ht => by
        have := hL t (List.mem_cons_of_mem _ ht)
        rw [X1.cond]
        exact ⟨Nat.lt_of_lt_of_le this.1 X1.re_le, this.2.1, fun k hk => ⟨(this.2.2 k hk).1, (this.2.2 k hk).2.1,
          (this.2.2 k hk).2.2.1, fun hin => (this.2.2 k hk).2.2.2 (List.mem_cons_of_mem _ hin)⟩⟩)
    have hfirB : s.g.bo ≤ fir ∧ fir < s'.g.bo := by
      cases tops with
      | nil =>
        have e : some ((n, f0), s1) = some ((fir, f'), s') := h2
        cases e
        exact ⟨Nat.le_of_lt hn1, hn2⟩
      | cons t tops' =>
        have := hfir (by simp)
        exact ⟨Nat.le_trans X1.bo_le this.1, this.2⟩
    refine ⟨X1.trans X2, fun e => (by cases e), fun _ => rfl, fun _ => hfirB, ?_⟩
    intro σ O scry bl X rq hbl st m mS mE tr hag hsem
    rw [flagSem] at hsem
    obtain ⟨m1, e1, hsem⟩ := optB_some hsem
    obtain ⟨x, ex, hsem⟩ := optB_some hsem
    obtain ⟨m1', hr1, hag1⟩ := P2 O scry bl X rq (fun y hy1 hy2 => hbl y (Nat.le_trans X1.bo_le hy1) hy2) st m mS
      m1 tr hag (by rw [X1.cond]; exact e1)
    have hrx : read (unproxy s.g.cond r) m1' = some x := (read_agree hag1 hT.2.1).trans ex
    have hbl1 : ∀ y, s.g.bo ≤ y → y < s1.g.bo → HoonMap.get bl y = HoonMap.get (unpM s1.g) y ∧ X.Inert y ∧
        (y ≠ n → rq.filter (·.o == y) = []) := fun y hy1 hy2 => by
      obtain ⟨a, b, c⟩ := hbl y hy1 (Nat.lt_of_lt_of_le hy2 X2.bo_le)
      exact ⟨a.trans (X2.frame y hy2), b, fun _ => c⟩
    have hfn : fills m1' (rq.filter (·.o == n)) = some m1' := by
      rw [(hbl n (Nat.le_of_lt hn1) (Nat.lt_of_lt_of_le hn2 X2.bo_le)).2.2]; rfl
    by_cases hfit : fits ned x = true
    · rw [if_pos hfit] at hsem
      obtain ⟨v, ev, hsem⟩ := optB_some hsem
      obtain ⟨mF, eF, hE⟩ := optM_some hsem
      have hrv : read (unproxy s.g.cond (fla.headD f0)) m1' = some v :=
        (read_agree hag1 (by rw [hup]; exact hpreB.1)).trans ev
      obtain ⟨m', hr2, hgood, _⟩ := P1 O scry bl X rq hbl1 st m1' m1' tr x v hfn hrx (fun _ => hrv)
      obtain ⟨mF', eF', hm'⟩ := hgood hfit
      obtain ⟨a, ea, haa⟩ := fillNeed_agree_some whole ned x hag1 eF'
      have hamF : a = mF := Option.some.inj (ea.symm.trans eF)
      subst hamF
      refine ⟨m', hr1.trans hr2, fun y hy => ?_⟩
      rw [hm' y (Nat.lt_of_lt_of_le hy hB), ← hE, HoonMap.get_put]
      by_cases e : y = fl
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]; exact haa y hy
    · rw [if_neg hfit] at hsem
      have hE := Option.some.inj hsem
      have hfit' : fits ned x = false := by
        cases hh : fits ned x with
        | false => rfl
        | true => exact absurd hh hfit
      obtain ⟨m', hr2, _, hbad⟩ := P1 O scry bl X rq hbl1 st m1' m1' tr x (A 0) hfn hrx (fun h => absurd h hfit)
      refine ⟨m', hr1.trans hr2, fun y hy => ?_⟩
      rw [hbad hfit' y (Nat.lt_of_lt_of_le hy hB), ← hE, HoonMap.get_put]
      by_cases e : y = fl
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]
        by_cases hin : y ∈ flattenNeed ned
        · rw [if_pos hin, rests_get_mem _ _ _ _ hin]
        · rw [if_neg hin, rests_get _ _ _ _ hin]; exact hag1 y hy

/-! ## 3. The tries that come last (`+soft-free` says yes) -/

/-- **What the tries of the free path do to the store**, in the order of the fold of `+soft-emit` (the head of
the list is the try that runs LAST): each try fills its need as far as its noun goes (`trim`); the first one
whose noun does not fit ends the walk (`false`: the run goes to `fail`). -/
def freeSem (u : Nat → Nat) : List (Nat × Nat × Need) → Regs → Option (Regs × Bool)
  | [], m => some (m, true)
  | (_, r, ned) :: L, m =>
    (freeSem u L m).bind fun p =>
      if p.2 = true then
        (read (u r) p.1).bind fun x => (fillNeed whole (trim ned x) x p.1).map fun mF => (mF, fits ned x)
      else some p

set_option maxHeartbeats 1600000 in
/-- **The law of the tries that come last** (the fold of `monoTryCall` of `+soft-emit`), from `mono_loopU`.
The blocks made run from `first` to `nxt` when every noun fits and to `fail` when one does not, and leave below
`B` the store of `freeSem`. -/
theorem soft_free_loop (fail B : Nat) : ∀ (L : List (Nat × Nat × Need)) (nxt : Nat) (s s' : GenSf TM)
    (first : Nat),
    liftS (L.foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) nxt) s = some (first, s') → StOK s →
    HoonMap.get s.soft nxt = none → HoonMap.get s.soft fail = none → nxt < s.g.bo → fail < s.g.bo →
    B ≤ s.g.re →
    (∀ t ∈ L, t.2.1 < s.g.re ∧ unproxy s.g.cond t.2.1 < B ∧
      ∀ k ∈ flattenNeed t.2.2, k < B ∧ HoonMap.get s.g.cond k = none) →
    MonoExt s s' ∧ (first = nxt ∨ (s.g.bo ≤ first ∧ first < s'.g.bo)) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        rq.filter (·.o == y) = []) →
      ∀ (st : σ) (m mS mE : Regs) (tr : Trace) (ok : Bool), Agree B mS m →
        freeSem (unproxy s.g.cond) L mS = some (mE, ok) →
        ∃ m', runSoft O bl X rq scry st m tr ⟨[], first⟩ =
            runSoft O bl X rq scry st m' tr ⟨[], if ok = true then nxt else fail⟩ ∧ Agree B mE m'
  | [], nxt, s, s', first, h, hok, _, _, _, _, _, _ => by
    have e : some (nxt, s) = some (first, s') := h
    cases e
    refine ⟨MonoExt.refl hok, Or.inl rfl, ?_⟩
    intro σ O scry bl X rq _ st m mS mE tr ok hag hsem
    have e : some (mS, true) = some (mE, ok) := hsem
    cases e
    exact ⟨m, rfl, hag⟩
  | (q, r, ned) :: L, nxt, s, s', first, h, hok, hsn, hsf, hnxt, hfail, hB, hL => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, s1, h1, h2⟩ := liftS_bind_some h
    have hT := hL (q, r, ned) (List.mem_cons_self ..)
    obtain ⟨⟨X1, _⟩, ho1, P1⟩ := mono_loopU fail ned r nxt s s1 o1 h1 hok ⟨hsn, hsf⟩ hT.1
      (fun k hk => Nat.lt_of_lt_of_le (hT.2.2 k hk).1 hB) (fun k hk => (hT.2.2 k hk).2) hnxt hfail
    have ho1' : o1 < s1.g.bo ∧ HoonMap.get s1.soft o1 = none := by
      rcases ho1 with ⟨e, _⟩ | ⟨a, b, _⟩
      · rw [e, X1.soft]; exact ⟨Nat.lt_of_lt_of_le hnxt X1.bo_le, hsn⟩
      · rw [X1.soft]; exact ⟨b, soft_none_of_ge hok a⟩
    obtain ⟨X2, hfirst, P2⟩ := soft_free_loop fail B L o1 s1 s' first h2 X1.ok ho1'.2
      (by rw [X1.soft]; exact hsf) ho1'.1 (Nat.lt_of_lt_of_le hfail X1.bo_le) (Nat.le_trans hB X1.re_le)
      (fun t ht => by
        have := hL t (List.mem_cons_of_mem _ ht)
        rw [X1.cond]
        exact ⟨Nat.lt_of_lt_of_le this.1 X1.re_le, this.2.1, this.2.2⟩)
    refine ⟨X1.trans X2, ?_, ?_⟩
    · rcases hfirst with e | ⟨a, b⟩
      · rw [e]
        rcases ho1 with ⟨e', _⟩ | ⟨a, b, _⟩
        · exact Or.inl e'
        · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b X2.bo_le⟩
      · exact Or.inr ⟨Nat.le_trans X1.bo_le a, b⟩
    · intro σ O scry bl X rq hbl st m mS mE tr ok hag hsem
      rw [freeSem] at hsem
      obtain ⟨⟨m1, ok1⟩, e1, hsem⟩ := optB_some hsem
      obtain ⟨m1', hr1, hag1⟩ := P2 O scry bl X rq (fun y hy1 hy2 => hbl y (Nat.le_trans X1.bo_le hy1) hy2) st m mS
        m1 tr ok1 hag (by rw [X1.cond]; exact e1)
      cases ok1 with
      | false =>
        have e : some (m1, false) = some (mE, ok) := hsem
        cases e
        exact ⟨m1', hr1, hag1⟩
      | true =>
        simp only [if_true] at hsem hr1
        obtain ⟨x, ex, hsem⟩ := optB_some hsem
        obtain ⟨mF, eF, hE⟩ := optM_some hsem
        cases hE
        have hrx : read (unproxy s.g.cond r) m1' = some x := (read_agree hag1 hT.2.1).trans ex
        have hbl1 : ∀ y, s.g.bo ≤ y → y < s1.g.bo → HoonMap.get bl y = HoonMap.get (unpM s1.g) y ∧ X.Inert y ∧
            (y ≠ o1 → rq.filter (·.o == y) = []) := fun y hy1 hy2 => by
          obtain ⟨a, b, c⟩ := hbl y hy1 (Nat.lt_of_lt_of_le hy2 X2.bo_le)
          exact ⟨a.trans (X2.frame y hy2), b, fun _ => c⟩
        obtain ⟨m', mF', hr2, eF', hag2⟩ := P1 O scry bl X rq hbl1 st m1' m1' tr x (fun _ => rfl)
          (fun hne => by
            rcases ho1 with ⟨e, _⟩ | ⟨a, b, _⟩
            · exact (hne e).elim
            · rw [(hbl o1 a (Nat.lt_of_lt_of_le b X2.bo_le)).2.2]; rfl) hrx
        obtain ⟨a, ea, haa⟩ := fillNeed_agree_some whole (trim ned x) x hag1 eF'
        have hamF : a = mE := Option.some.inj (ea.symm.trans eF)
        subst hamF
        exact ⟨m', hr1.trans hr2, haa.trans (hag2.le hB)⟩

end Formalization.SkaModel.RunSpec
