import lemmas.RunS.RunSoftEmitOne

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a call with no try (Fable 5.2, 2026-12-17, track RN1, twenty-third run)

Item B of the plan, debt D23.  `emit_head_le` of `RunSoftEmitOne.lean` is the frame: a closed code that has ops
`K` behind the body of the head of a call, against the open code with the hooks of the call at the block of its
bond.  Here its premises `hK` and `hJ` are proved for the ops of `+soft-emit` (the cuts of the recorded requests
and the moves of the parts handed on whole), where the cuts hand on no cell (`softTriesP topsC = []`), and
`softEmit` is unfolded there.

1. Lists, tops, moves: `hardCut_tops`, `hardCuts_tops` (what a top is), `softCuts_own_nodup` ((REQ-NODUP) from
   the needs), `soft_moves_this` (the moves).
2. `notry_fill` (`hK`) and `notry_jump` (`hJ`).
3. `soft_emit_notry`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Lists, tops, moves -/

/-- Every input of a `mapM` that answers has an answer. -/
theorem mapM_all_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [ha, hl] at h; cases h
      | some bs =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_all_some hl x hx'

theorem All2.imp_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    (∀ a ∈ l, ∀ b, R a b → S a b) → All2 S l l' := by
  induction h with
  | nil => intro _; exact All2.nil
  | cons hab _ ih =>
    intro hi
    exact All2.cons (hi _ (List.mem_cons.2 (Or.inl rfl)) _ hab) (ih (fun a ha b => hi a (List.mem_cons_of_mem _ ha) b))

/-- `condOrg` is `unproxy`. -/
theorem condOrg_eq (cond : TM (Nat × List Nat)) : condOrg cond = unproxy cond := by
  funext x; unfold condOrg unproxy; cases HoonMap.get cond x <;> rfl

/-- A need that a cut hands on: a `%this`, a pair or a `%both`. -/
def TopNeed (n : Need) : Prop :=
  (∃ d, n = Need.this d) ∨ (∃ h t, n = Need.pair h t) ∨ ∃ d h t, n = Need.both d h t

/-- A top of the cut of the ops names registers of the need, and its need is a `%this`, a pair or a `%both`. -/
theorem hardCut_tops (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (H : HCut),
    hardCut sur k ned v node pre = some H → ∀ t ∈ H.tops,
      (∀ r ∈ flattenNeed t.2.2, r ∈ flattenNeed ned) ∧ TopNeed t.2.2
  | Need.none, v, node, pre, H, h, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.lax _ _ _ _, v, node, pre, H, h, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.this r, v, node, pre, H, h, t, ht => by
    simp only [hardCut] at h
    split at h
    · cases h
      rcases List.mem_singleton.1 ht with rfl
      exact ⟨fun r hr => hr, Or.inl ⟨r, rfl⟩⟩
    · cases h; cases ht
  | Need.pair hh tt, v, node, pre, H, h, t, ht => by
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        rcases List.mem_singleton.1 ht with rfl
        exact ⟨fun r hr => hr, Or.inr (Or.inl ⟨hh, tt, rfl⟩)⟩
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        rcases List.mem_singleton.1 ht with rfl
        exact ⟨fun r hr => hr, Or.inr (Or.inl ⟨hh, tt, rfl⟩)⟩
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h2
        · obtain ⟨p1, p2⟩ := hardCut_tops sur k hh a _ _ X hX t h1
          exact ⟨fun r hr => by simp only [flattenNeed, List.mem_append]; exact Or.inl (p1 r hr), p2⟩
        · obtain ⟨p1, p2⟩ := hardCut_tops sur k tt b _ _ Y hY t h2
          exact ⟨fun r hr => by simp only [flattenNeed, List.mem_append]; exact Or.inr (p1 r hr), p2⟩
  | Need.both d hh tt, v, node, pre, H, h, t, ht => by
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        rcases List.mem_singleton.1 ht with rfl
        exact ⟨fun r hr => hr, Or.inr (Or.inr ⟨d, hh, tt, rfl⟩)⟩
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        rcases List.mem_singleton.1 ht with rfl
        exact ⟨fun r hr => hr, Or.inr (Or.inr ⟨d, hh, tt, rfl⟩)⟩
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h2
        · obtain ⟨p1, p2⟩ := hardCut_tops sur k hh a _ _ X hX t h1
          exact ⟨fun r hr => by
            simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (p1 r hr)), p2⟩
        · obtain ⟨p1, p2⟩ := hardCut_tops sur k tt b _ _ Y hY t h2
          exact ⟨fun r hr => by
            simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (p1 r hr)), p2⟩

/-- The same of the cuts of the requests in order. -/
theorem hardCuts_tops (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (H : HCut), hardCuts sur k og V reqs = some H → ∀ t ∈ H.tops,
      (∃ q ∈ reqs, ∀ r ∈ flattenNeed t.2.2, r ∈ flattenNeed q.2.1) ∧ TopNeed t.2.2
  | [], H, h, t, ht => by
    simp only [hardCuts, Option.some.injEq] at h; subst h; cases ht
  | q :: rest, H, h, t, ht => by
    simp only [hardCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    rcases List.mem_append.1 ht with h1 | h2
    · obtain ⟨p1, p2⟩ := hardCut_tops sur k _ _ _ _ X hX t h1
      exact ⟨⟨q, List.mem_cons.2 (Or.inl rfl), p1⟩, p2⟩
    · obtain ⟨⟨q', hq', p1⟩, p2⟩ := hardCuts_tops sur k og V rest Y hY t h2
      exact ⟨⟨q', List.mem_cons_of_mem _ hq', p1⟩, p2⟩

/-- (REQ-NODUP) from the needs: where no register is twice in the needs of the requests, none receives a noun
twice in the cuts of the meaning. -/
theorem softCuts_own_nodup (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (C : Cut), softCuts sur k og V reqs = some C →
      (reqs.flatMap fun q => flattenNeed q.2.1).Nodup →
      (C.own.map (·.1)).Nodup ∧ ∀ x ∈ C.own, ∃ q ∈ reqs, x.1 ∈ flattenNeed q.2.1
  | [], C, h, _ => by
    simp only [softCuts, Option.some.injEq] at h; subst h
    exact ⟨List.nodup_nil, fun x hx => by cases hx⟩
  | q :: rest, C, h, hn => by
    simp only [softCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    rw [List.flatMap_cons] at hn
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
    obtain ⟨i1, i2⟩ := softCuts_own_nodup sur k og V rest Y hY n2
    refine ⟨?_, fun x hx => ?_⟩
    · show ((X.own ++ Y.own).map (·.1)).Nodup
      rw [List.map_append]
      refine List.nodup_append.2 ⟨softCut_own_nodup sur k _ _ _ _ X hX n1, i1, ?_⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      obtain ⟨q', hq', hm⟩ := i2 y hy
      exact n3 _ (softCut_own_in X hX x hx) _ (List.mem_flatMap.2 ⟨q', hq', hm⟩)
    · rcases List.mem_append.1 hx with h1 | h2
      · exact ⟨q, List.mem_cons.2 (Or.inl rfl), softCut_own_in X hX x h1⟩
      · obtain ⟨q', hq', hm⟩ := i2 x h2
        exact ⟨q', List.mem_cons_of_mem _ hq', hm⟩

theorem runOps_mov_cons (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (s d : Nat) (rest : List Pole)
    (m : Regs) (x : Option Noun) (h : HoonMap.get m s = some x) :
    runOps O scry st m tr (Pole.mov s d :: rest) = runOps O scry st (HoonMap.put m d x) tr rest := by
  simp [runOps, execPole, localPole, move, h]

/-- **The moves of `+soft-emit`** (Hoon line 5338) where every part handed on is a `%this`: each register of a
need receives its noun, as `topsFill` has it. -/
theorem soft_moves_this (u : Nat → Nat) (N : Nat) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace)
    (reqs : List (Nat × Need × Nat × Nat)) :
    ∀ (tops : List (Nat × Nat × Need)) (ctops : List (Nat × Noun × Need)) (m mm : Regs),
      All2 (TopsOK u N reqs m) tops ctops →
      (∀ t ∈ tops, ∃ d, t.2.2 = Need.this d ∧ d < N ∧ u d = d) →
      (∀ t ∈ tops, ∀ t' ∈ tops, ∀ d, t'.2.2 = Need.this d → u t.2.1 ≠ d) →
      ∃ m', runOps O scry st m tr ((softMoves tops).map (renPole u)) = some (Tone.zero (A 0), m', tr, st) ∧
        ((∀ y, y < N → HoonMap.get m y = HoonMap.get mm y) →
          ∀ y, y < N → HoonMap.get m' y = HoonMap.get (topsFill ctops mm) y) := by
  intro tops
  induction tops with
  | nil =>
    intro ctops m mm h _ _
    cases h
    exact ⟨m, rfl, fun h => h⟩
  | cons a l ih =>
    intro ctops m mm h hD hS
    cases h with
    | @cons _ b _ l' hab hl =>
    obtain ⟨nd, r, ned⟩ := a
    obtain ⟨d, hd, hdN, hud⟩ := hD _ (List.mem_cons.2 (Or.inl rfl))
    have hd' : ned = Need.this d := hd
    subst hd'
    obtain ⟨t1, t2, t3, _⟩ := hab
    have hrd : u r ≠ d := hS _ (List.mem_cons.2 (Or.inl rfl)) _ (List.mem_cons.2 (Or.inl rfl)) d rfl
    have hne : r ≠ d := fun e => hrd (by rw [e]; exact hud)
    have hsm : softMoves ((nd, r, Need.this d) :: l) = Pole.mov r d :: softMoves l := by
      simp [softMoves, List.filterMap_cons, hne]
    have hl' : All2 (TopsOK u N reqs (HoonMap.put m d (some b.2.1))) l l' := by
      refine hl.imp_mem (fun a' ha' b' hab' => ?_)
      obtain ⟨s1, s2, s3, s4⟩ := hab'
      refine ⟨s1, s2, ?_, s4⟩
      have hx : u a'.2.1 ≠ d := hS _ (List.mem_cons_of_mem _ ha') _ (List.mem_cons.2 (Or.inl rfl)) d rfl
      rw [← s3]
      exact read_congr (by rw [HoonMap.get_put, if_neg hx])
    obtain ⟨m', hr, hf⟩ := ih l' (HoonMap.put m d (some b.2.1)) (HoonMap.put mm d (some b.2.1)) hl'
      (fun t ht => hD t (List.mem_cons_of_mem _ ht))
      (fun t ht t' ht' => hS t (List.mem_cons_of_mem _ ht) t' (List.mem_cons_of_mem _ ht'))
    refine ⟨m', ?_, fun hag => ?_⟩
    · rw [hsm, List.map_cons]
      show runOps O scry st m tr (Pole.mov (u r) (u d) :: _) = _
      rw [hud, runOps_mov_cons O scry st tr (u r) d _ m (some b.2.1) (get_of_read t3)]
      exact hr
    · have e : topsFill (b :: l') mm = topsFill l' (HoonMap.put mm d (some b.2.1)) := by
        have hb2 : b.2.2 = Need.this d := t2.symm
        show List.foldl _ ((fillNeed whole b.2.2 b.2.1 mm).getD mm) l' = _
        rw [hb2]
        rfl
      rw [e]
      refine hf (fun y hy => ?_)
      rw [HoonMap.get_put, HoonMap.get_put, hag y hy]

/-! ## 2. The hooks of a call against the cuts and the moves -/

theorem All2.mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), hab⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem All2.mem_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **The request clauses of an open soft call** that the law of its cuts reads ((REQ-B) and (REQ-NODUP) of
report 4.76; the rows `eNoProxy`, `eSrc`, `eReqNodup` of the harness): no register of the need of a recorded
request is a proxy; the source of a recorded request, seen through `cond.gen`, is no register of such a need; no
register is twice in those needs. -/
structure ReqOK (s : GenSf TM) (e : SoftCall) : Prop where
  nprox : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, HoonMap.get s.g.cond r = none
  src : ∀ q ∈ e.req, ∀ q' ∈ e.req, unproxy s.g.cond q.1 ∉ flattenNeed q'.2.1
  nodup : (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup

/-- The recorded requests that `takeRec` takes are read: the noun of the source `x` is `V x`. -/
theorem takeRec_reads {cond : TM (Nat × List Nat)} {m : Regs} {reqs : List (Nat × Need × Nat × Nat)}
    {ts : List Taken} (hm : reqs.mapM (takeRec (unproxy cond) m) = some ts) :
    ∀ q ∈ reqs, noLax q.2.1 = true ∧
      read (unproxy cond q.1) m = some ((fun x => (read x m).getD (A 0)) (condOrg cond q.1)) := by
  intro q hq
  obtain ⟨y, hy⟩ := mapM_all_some hm q hq
  unfold takeRec at hy
  split at hy
  · rename_i hl
    cases hv : read (unproxy cond q.1) m with
    | none => rw [hv] at hy; cases hy
    | some v =>
      refine ⟨hl, ?_⟩
      show _ = some ((read (condOrg cond q.1) m).getD (A 0))
      rw [condOrg_eq, hv]; rfl
  · cases hy

/-- **The ops of the cuts of an open call of a `StOK` state**, run on a store in which the source of every
recorded request holds its noun: `soft_cuts` there. -/
theorem cuts_run {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (rest : List Pole) (V : Nat → Noun)
    (hrd : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) m = some (V (condOrg s.g.cond q.1))) :
    g1 = { s.g with re := g1.re } ∧ s.g.re ≤ g1.re ∧
    CutRes O scry st tr m (opsC.map (renPole (unproxy s.g.cond)) ++ rest) rest
      (fun c m' => CutsPost (unproxy s.g.cond) s.g.re s.g.re e.req.reverse m m' c topsC)
      (hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse) := by
  have hreq := hok.soft.req o e he
  obtain ⟨e1, l1, ops', tops', eo, et, sem⟩ := soft_cuts (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy)
    axs e.sur e.b.less V e.req.reverse
    (fun q hq r hr => ⟨(hreq q (List.mem_reverse.1 hq)).2 r hr,
      unproxy_fix (hR.nprox q (List.mem_reverse.1 hq) r hr)⟩) [] [] ([], []) s.g g1 opsC topsC hc
  have eo' : opsC = ops' := by simpa using eo
  have et' : topsC = tops' := by simpa using et
  subst eo'; subst et'
  refine ⟨e1, l1, ?_⟩
  exact sem O scry st tr m rest (Nat.le_refl _)
    (fun q hq => unproxy_lt hok (hreq q (List.mem_reverse.1 hq)).1)
    (fun q hq q' hq' => hR.src q (List.mem_reverse.1 hq) q' (List.mem_reverse.1 hq'))
    (fun q hq _ => hrd q hq)
    (fun org y r _ hl => by simp at hl) (fun org y hy => by cases hy)

/-- With no cell handed on, every part handed on is a `%this`, of the static tops and of the cut. -/
theorem notry_tops {u : Nat → Nat} {B : Nat} {reqs : List (Nat × Need × Nat × Nat)} {m' : Regs}
    {topsC : List (Nat × Nat × Need)} {H : HCut} (hnt : softTriesP topsC = [])
    (hA : All2 (TopsOK u B reqs m') topsC H.tops) (hT : ∀ t ∈ H.tops, TopNeed t.2.2) :
    (∀ t ∈ topsC, ∃ d, t.2.2 = Need.this d) ∧ ∀ t ∈ H.tops, ∃ d, t.2.2 = Need.this d := by
  have key : ∀ t ∈ topsC, ∀ c ∈ H.tops, t.2.2 = c.2.2 → ∃ d, t.2.2 = Need.this d := by
    intro t ht c hc e
    have hn := List.filterMap_eq_nil_iff.1 hnt t ht
    obtain ⟨q, r, ned⟩ := t
    rcases hT c hc with ⟨d, hd⟩ | ⟨h, t', hd⟩ | ⟨d, h, t', hd⟩
    · exact ⟨d, e.trans hd⟩
    · have e' : ned = Need.pair h t' := e.trans hd
      subst e'; cases hn
    · have e' : ned = Need.both d h t' := e.trans hd
      subst e'; cases hn
  constructor
  · intro t ht
    obtain ⟨c, hc, hr⟩ := hA.mem_left t ht
    exact key t ht c hc hr.2.1
  · intro c hc
    obtain ⟨t, ht, hr⟩ := hA.mem_right c hc
    obtain ⟨d, hd⟩ := key t ht c hc hr.2.1
    exact ⟨d, hr.2.1.symm.trans hd⟩

/-- **`hK` for the ops of `+soft-emit` with no cell handed on**: where the entry to the block of the bond crashes
in `RunS` the ops crash; where it gives a store, the ops give one that agrees with it below `re-gen`. -/
theorem notry_fill {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC = []) {rq : List Req} (hp : rq.filter (atBond s o) = [])
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m3 m3' : Regs) (hA : Agree s.g.re m3 m3') :
    match softFill s rq o e m3 with
    | none => True
    | some none => ∃ mc, runOps O scry st m3' tr ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) =
        some (Tone.two tr, mc, tr, st)
    | some (some mf) => ∃ m'', runOps O scry st m3' tr
        ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) = some (Tone.zero (A 0), m'', tr, st) ∧
        Agree s.g.re mf m'' := by
  cases hm : e.req.reverse.mapM (takeRec (unproxy s.g.cond) m3) with
  | none =>
    have : softFill s rq o e m3 = none := by unfold softFill takenAt; rw [hm]; rfl
    rw [this]; trivial
  | some ts =>
    have hr := takeRec_reads hm
    generalize hV : (fun x => (read x m3).getD (A 0)) = V at hr
    have hreq := hok.soft.req o e he
    have hr' : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) m3' = some (V (condOrg s.g.cond q.1)) := by
      intro q hq
      rw [read_agree hA (unproxy_lt hok (hreq q (List.mem_reverse.1 hq)).1)]
      exact (hr q hq).2
    obtain ⟨_, _, R⟩ := cuts_run hok he hR hc O scry st tr m3' ((softMoves topsC).map (renPole (unproxy s.g.cond)))
      V hr'
    rw [List.map_append]
    cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
    | none =>
      rw [hH] at R
      rw [softFill_crashS hok he hp hr hH]
      exact R
    | some H =>
      rw [hH] at R
      obtain ⟨m1, er, P⟩ := R
      have P' : CutsPost (unproxy s.g.cond) s.g.re s.g.re e.req.reverse m3' m1 H topsC := P
      have hT := hardCuts_tops _ _ _ _ _ H hH
      obtain ⟨tC, tH⟩ := notry_tops hnt P'.tops (fun t ht => (hT t ht).2)
      have hfit : softFill s rq o e m3 = some (some (topsFill H.tops (fillOwn H.own m3))) :=
        softFill_fitS hok he hp hr hH
          (fun t ht => by obtain ⟨d, hd⟩ := tH t ht; rw [hd]; exact ⟨fits_this _ _, rfl⟩)
          (fun C hC => (softCuts_own_nodup _ _ _ _ _ C hC hR.nodup).1)
      rw [hfit]
      -- the register of a `%this` top is a register of the need of a request
      have hreg : ∀ t ∈ topsC, ∀ d, t.2.2 = Need.this d → ∃ q ∈ e.req, d ∈ flattenNeed q.2.1 := by
        intro t ht d hd
        obtain ⟨c, hc, hr1⟩ := P'.tops.mem_left t ht
        obtain ⟨⟨q, hq, hsub⟩, _⟩ := hT c hc
        exact ⟨q, List.mem_reverse.1 hq, hsub d (by rw [← hr1.2.1, hd]; simp [flattenNeed])⟩
      obtain ⟨m2, hr2, hf2⟩ := soft_moves_this (unproxy s.g.cond) s.g.re O scry st tr e.req.reverse topsC H.tops
        m1 (fillOwn H.own m3) P'.tops
        (fun t ht => by
          obtain ⟨d, hd⟩ := tC t ht
          obtain ⟨q, hq, hm⟩ := hreg t ht d hd
          exact ⟨d, hd, (hreq q hq).2 d hm, unproxy_fix (hR.nprox q hq d hm)⟩)
        (fun t ht t' ht' d hd => by
          obtain ⟨q', hq', hm'⟩ := hreg t' ht' d hd
          obtain ⟨c, hc, hr1⟩ := P'.tops.mem_left t ht
          rcases hr1.2.2.2 with ⟨q, hq, e1⟩ | hge
          · rw [e1]
            intro e2
            exact hR.src q (List.mem_reverse.1 hq) q' hq' (by rw [e2]; exact hm')
          · rw [unproxy_ge hok hge]
            have := (hreq q' hq').2 d hm'
            omega)
      refine ⟨m2, er.trans hr2, fun y hy => ?_⟩
      exact hf2 (fun y hy => (P'.frame y hy).trans (fillOwn_agree H.own m3 m3' hA y hy)) y hy

/-- **`hJ` for a call with no cell handed on**: after the body of the block of the bond `RunS` is stuck or goes
on to the plain call. -/
theorem notry_jump {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC = []) {rq : List Req} (hp : rq.filter (atBond s o) = [])
    (O : Oracle σ) (scry : Noun) (st : σ) (m : Regs) (tr : Trace) :
    softJump O scry s rq o e st m tr = none ∨ softJump O scry s rq o e st m tr = some none := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  cases hm : e.req.reverse.mapM (takeRec (unproxy s.g.cond) m) with
  | none =>
    left; unfold softJump takenAt; rw [hm]; rfl
  | some ts =>
    have hr := takeRec_reads hm
    generalize hV : (fun x => (read x m).getD (A 0)) = V at hr
    obtain ⟨_, _, R⟩ := cuts_run hok he hR hc O scry st tr m [] V (fun q hq => (hr q hq).2)
    cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
    | none =>
      left
      have hS := softCuts_noneS hok he hH
      unfold softJump takenAt
      generalize e.req.reverse = reqs at hr hS ⊢
      rw [takeRec_recs _ m _ V reqs hr, hp]
      simp [cutAll_recs, hS]
    | some H =>
      right
      rw [hH] at R
      obtain ⟨m1, _, P⟩ := R
      have P' : CutsPost (unproxy s.g.cond) s.g.re s.g.re e.req.reverse m m1 H topsC := P
      obtain ⟨_, tH⟩ := notry_tops hnt P'.tops (fun t ht => (hardCuts_tops _ _ _ _ _ H hH t ht).2)
      exact softJump_fitS O scry hok he st tr hp hr hH
        (fun t ht => by obtain ⟨d, hd⟩ := tH t ht; rw [hd]; exact fits_this _ _)

/-! ## 3. `+soft-emit` where no cell is handed on -/

/-- The cuts of the recorded requests of an open call change `re-gen` only. -/
theorem cuts_gen {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1)) :
    g1 = { s.g with re := g1.re } ∧ s.g.re ≤ g1.re := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hreq := hok.soft.req o e he
  obtain ⟨e1, l1, _⟩ := soft_cuts (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy)
    axs e.sur e.b.less (fun _ => A 0) e.req.reverse
    (fun q hq r hr => ⟨(hreq q (List.mem_reverse.1 hq)).2 r hr,
      unproxy_fix (hR.nprox q (List.mem_reverse.1 hq) r hr)⟩) [] [] ([], []) s.g g1 opsC topsC hc
  exact ⟨e1, l1⟩

/-- `hopOf` answers: the block is there, has no parameter, hops without arguments, and the state is the same. -/
theorem hopOf_some {o : Nat} {body : Bool} {g g1 : Gen TM} {b : Blob} {t : Jmp}
    (h : hopOf o body g = some ((b, t), g1)) :
    HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ t.args = [] ∧ g1 = g ∧
      (body = false → b.body = []) := by
  unfold hopOf at h
  obtain ⟨b0, hb0, h⟩ := optB_some h
  split at h
  · rename_i hc
    split at h
    · rename_i t0 hf
      split at h
      · rename_i ha
        cases h
        refine ⟨hb0, hc.1, hf, ha, rfl, fun hb => ?_⟩
        rcases hc.2 with h1 | h1
        · rw [hb] at h1; cases h1
        · exact h1
      · cases h
    · cases h
  · cases h

/-- The hooks of a call with no recorded request, with no request at its labels, do nothing. -/
theorem softX_noreq {O : Oracle σ} {scry : Noun} {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (hreq : e.req = []) (hp : rq.filter (atBond s o) = []) :
    (softX O scry s rq).Inert o := by
  constructor
  · intro m
    simp [softX, he, softFill, takenAt, hreq, hp, cutAll, fillTries, fillOwn]
  · intro st m tr
    simp [softX, he, softJump, takenAt, hreq, hp, cutAll]

set_option maxHeartbeats 1600000 in
/-- **`+soft-emit` for a call whose cuts hand on no cell** (the branch `tries = ~` of Hoon line 5331, and the
call with no recorded request): the closed code gives the result of the open code with the call open, where the
open code gives one.  `X` has the hooks of the state at the block of the bond; `X'` has none there; at every
other block the two respect the stores. -/
theorem soft_emit_notry {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g'))
    (hnt : ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) →
      softTriesP topsC = [])
    (O : Oracle σ) (scry : Noun) (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧ r = r' := by
  have sh := hok.dom.shape o e he
  obtain ⟨bH, hbH, hpH, hfH⟩ := sh.head
  obtain ⟨bO, hbO, hpO, hfO⟩ := sh.bond
  have hho : e.head ≠ o := fun eq => by
    have := (hok.dom.pred e.head bH hbH o (by rw [hfH]; simp [finTargets, jmp0]) e he).2
    rw [eq, he] at this; cases this
  have hlo : e.last ≠ o := fun eq => by
    have := (hok.dom.pred o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0]) e (by rw [eq]; exact he)).2
    rw [he] at this; cases this
  have uH : HoonMap.get (unpM s.g) e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 o)⟩ := by
    rw [get_unpM, hbH]
    show some (renBlob _ bH) = _
    unfold renBlob; rw [hpH, hfH]; rfl
  have uO : HoonMap.get (unpM s.g) o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [get_unpM, hbO]
    show some (renBlob _ bO) = _
    unfold renBlob; rw [hpO, hfO]; rfl
  -- the closed code: ops behind the body of the head
  have key : ∃ K : List Pole,
      HoonMap.get (unpM g') e.head =
        some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++ K, Termin.hop (jmp0 o)⟩ ∧
      (∀ x, x ≠ e.head → HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x) ∧
      (∀ (st : σ) (tr : Trace) (m3 m3' : Regs), Agree s.g.re m3 m3' →
        match softFill s rq o e m3 with
        | none => True
        | some none => ∃ mc, runOps O scry st m3' tr K = some (Tone.two tr, mc, tr, st)
        | some (some mf) => ∃ m'', runOps O scry st m3' tr K = some (Tone.zero (A 0), m'', tr, st) ∧
            Agree s.g.re mf m'') ∧
      ∀ (st : σ) (m : Regs) (tr : Trace),
        softJump O scry s rq o e st m tr = none ∨ softJump O scry s rq o e st m tr = some none := by
    by_cases hreq : e.req = []
    · have hg : g' = s.g := by
        unfold softEmit at hE
        rw [if_pos hreq] at hE
        cases hE; rfl
      have hin := softX_noreq (O := O) (scry := scry) he hreq hp
      refine ⟨[], ?_, fun _ _ => by rw [hg], fun st tr m3 m3' hA => ?_, fun st m tr => ?_⟩
      · rw [hg, List.append_nil]; exact uH
      · have := hin.1 m3
        simp only [softX, he] at this
        rw [this]
        exact ⟨m3', rfl, hA⟩
      · have := hin.2 st m tr
        simp only [softX, he] at this
        exact Or.inr this
    · unfold softEmit at hE
      rw [if_neg hreq] at hE
      cases hax : softAxes e.ned 1 [] with
      | none => rw [hax] at hE; cases hE
      | some axs =>
        rw [hax] at hE
        obtain ⟨⟨opsC, topsC⟩, gc, hc, hE⟩ := bindC_some hE
        have hnt' := hnt axs opsC topsC gc hax hc
        dsimp only at hE
        -- `split` reads `hnt'`: the branch `tries = ~` is taken
        split at hE
        · cases hE
        · obtain ⟨⟨hed, ht⟩, g1, hh, hE2⟩ := bindC_some hE
          clear hE
          obtain ⟨hb1, _, _, _, hg2, _⟩ := hopOf_some hh
          subst hg2
          obtain ⟨hg1, _⟩ := cuts_gen hok he hR hc
          have hbl : g1.blocks = s.g.blocks := by have := congrArg Gen.blocks hg1; exact this
          have hcd : g1.cond = s.g.cond := by have := congrArg Gen.cond hg1; exact this
          have hdr : g1.drop = false := by have := congrArg Gen.drop hg1; exact this.trans hok.nodrop
          have hE' : some ((), if g1.drop then g1 else { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (hed.body ++ (opsC ++ softMoves topsC)) hed.fin) }) = some ((), g') := hE2
          rw [hdr] at hE'
          cases hE'
          rw [hbl, hbH] at hb1
          cases hb1
          refine ⟨(opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)), ?_, ?_,
            fun st tr m3 m3' hA => notry_fill hok he hR hc hnt' hp O scry st tr m3 m3' hA,
            fun st m tr => notry_jump hok he hR hc hnt' hp O scry st m tr⟩
          · rw [get_unpM]
            simp only [HoonMap.get_put, if_true, Bool.false_eq_true, if_false, Option.map_some]
            unfold renBlob
            simp only [hcd, hfH, List.map_append, List.map_nil]
            rfl
          · intro x hx
            rw [get_unpM, get_unpM]
            simp only [HoonMap.get_put, if_neg hx, hbl, hcd, Bool.false_eq_true, if_false]
  obtain ⟨K, kH, kS, kK, kJ⟩ := key
  exact emit_head_le e.head o e.last _ _ K hho hlo uH kH uO kS
    (fun x b hb => unpM_regs hok hb)
    (fun x b hb hx j hj eq => hx ((hok.dom.predU x b hb j hj e (by rw [eq]; exact he)).1).symm)
    hX hXh hXh' hXo' hrqo
    (fun st tr m3 m3' hA => by
      have h := kK st tr m3 m3' hA
      rw [hXo.1 m3]
      simp only [softX, he]
      exact h)
    (fun st m tr => by
      rw [hXo.2 st m tr]
      simp only [softX, he]
      exact kJ st m tr)

end Formalization.SkaModel.RunSpec
