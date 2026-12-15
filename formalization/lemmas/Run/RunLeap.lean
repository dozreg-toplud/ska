import lemmas.Run.RunLeapReq
import lemmas.Run.RunForkS

/-! # (RUN) and the static law of `[%6 p q r]` on the path of `+leap` (track RN1, 2026-12-13)

The case `[%6 *]` of `$` under `[%next laz then]` when `+leap` (Hoon 6258) moves requests of the lazy need past
the nomm: `(leap lazy q r)` gives `[rest bys]`, the case runs again toward `[%next rest then]`, and each need of
`bys` (a need about the SUBJECT of the nomm, at the lazy blocks of the goal) is merged into the need handed back
by `+copy` (the model `copyAll`).

1. `SoftN`, `TidyN`, `LawS`: what the path assumes of the inner step `X`.  `LawS` is `LawN` and `StatLawN`
   together, with the last conjunct of the path theorems: the `then` handed back is a new block.
2. Lists: `riders_append`, `regsOf_entries`, `lazyRegs_entries`, `regsOf_ridersE_bys`, `pairwise_of_nodup_flatMap`,
   `map_fst_pairs`, `ridersApart_congr`, `ridersApart_bys`, `subR_bys` (the sure parts of the `bys` ask nothing).
3. `CopyAllPre`, `CopyAllPost`, **`copyAll_law`**: one `copy_law` per need of `bys`.  The premise of each merge
   (`MergeOK`) is `mergeOK_of_keys`: the needs are tidy, and `+copy` keeps tidy needs (`copyL_tidy`).
4. **`copyAll_stat`**: one `StructP.copy` per need.  A register that is accounted for is no register of a need of
   `bys`, so the requests of the need that is merged can be added to the segment by `StructP.congrR`.
5. **`leap_then`**: for any step `X` with `SoftN`, `TidyN` and `LawS` for `[%6 p q r]`, the step toward `rest`
   and then `copyAll` closes no soft call, hands back a tidy need, and has (RUN), `PostN`, `Struct`, `StatOK` and
   a new `then`.  (RUN): the `bys` ride on the inner call as riders about the subject; on the right `leap_spec`
   with `Pass.passN_nommF` (the parts that `+pass-both` names are the same nouns in the product and in the
   subject); on the left `copyAll_law`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. What the path assumes of the inner step -/

/-- The step closes no soft call. -/
def SoftN (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    X laz th region sa = some (nex, sb) → softFree sb = true → softFree sa = true

/-- The step hands back a tidy need when the goal's need is tidy. -/
def TidyN (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    X laz th region sa = some (nex, sb) → Tidy laz → Tidy nex.laz

/-- (RUN) and the static law of the step `X` toward `[%next laz th]` for the nomm `nm`, with no soft call open in
the final state, from a well formed state and goal: `PostN`, `RunEqN`, `Struct`, `StatOK`, and the `then` handed
back is a new block. -/
def LawS (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    X laz th region sa = some (nex, sb) → softFree sb = true → StOK sa → GoalN sa laz th →
    StatPre sa (CGoalL.next laz th) region →
    (PostN sa sb laz th region nex ∧ RunEqN env code nm laz th sa sb nex) ∧
      Struct sa.g sb.g [laz] (· = th.there) region nex ∧ StatOK sb.g ∧ sa.g.bo ≤ nex.th.there

theorem LawS.lawN {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {nm : Nomm} (hs : SoftN X) (h : LawS X env code nm) : LawN X env code nm :=
  fun laz th region sa sb nex hx =>
    ⟨hs laz th region sa sb nex hx, fun hsf hok hG hpre => (h laz th region sa sb nex hx hsf hok hG hpre).1⟩

theorem LawS.statN {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {nm : Nomm} (h : LawS X env code nm) : StatLawN X :=
  fun laz th region sa sb nex hx hsf hok hG hpre =>
    ⟨(h laz th region sa sb nex hx hsf hok hG hpre).2.1, (h laz th region sa sb nex hx hsf hok hG hpre).2.2.1⟩

/-! ## 2. Lists -/

theorem riders_append (t : Nat) (a b : List (Lazy LS × Noun)) : riders t (a ++ b) = riders t a ++ riders t b := by
  simp [riders]

theorem regsOf_entries (v : Noun) (l : Lazy LS) : regsOf (entries v l) = regsOf (entries (A 0) l) := by
  rw [entries_reV v, regsOf_reV]

/-- The registers of a need: those of its sure part, then those of its entries. -/
theorem lazyRegs_entries (l : Lazy LS) : lazyRegs l = flattenNeed l.sure.ned ++ regsOf (entries (A 0) l) := by
  rw [lazyRegs_eq]; unfold entries; rw [regsOf_append]

/-- An entry of a need of `bys` is an entry of the riders `bys` about `v`. -/
theorem mem_ridersE_bys {v : Noun} {bys : List (Lazy LS)} {b : Lazy LS} (hb : b ∈ bys) {q : Req}
    (hq : q ∈ entries v b) : q ∈ ridersE (bys.map fun b => (b, v)) := by
  unfold ridersE
  exact List.mem_flatMap.2 ⟨(b, v), List.mem_map.2 ⟨b, hb, rfl⟩, hq⟩

/-- The registers of needs whose sure parts ask nothing are the registers of their entries. -/
theorem regsOf_ridersE_bys (v : Noun) : ∀ (bys : List (Lazy LS)), (∀ b ∈ bys, Triv b.sure) →
    regsOf (ridersE (bys.map fun b => (b, v))) = bys.flatMap lazyRegs
  | [], _ => rfl
  | b :: rest, h => by
    rw [List.map_cons, ridersE_cons, regsOf_append, regsOf_entries, List.flatMap_cons,
      regsOf_ridersE_bys v rest (fun x hx => h x (List.mem_cons_of_mem _ hx)), lazyRegs_entries,
      (h b List.mem_cons_self).ned]
    simp [flattenNeed]

theorem pairwise_of_nodup_flatMap {α β : Type} (f : α → List β) : ∀ (L : List α), (L.flatMap f).Nodup →
    L.Pairwise fun a b => ∀ x ∈ f a, x ∉ f b
  | [], _ => List.Pairwise.nil
  | a :: rest, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨_, h2, h3⟩ := List.nodup_append.1 h
    exact List.pairwise_cons.2 ⟨fun b hb x hx hx' => h3 x hx x (List.mem_flatMap.2 ⟨b, hb, hx'⟩) rfl,
      pairwise_of_nodup_flatMap f rest h2⟩

theorem map_fst_pairs (u : Noun) (L : List (Lazy LS)) (rs : List (Lazy LS × Noun)) :
    (L.map (fun b => (b, u)) ++ rs).map (·.1) = L ++ rs.map (·.1) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- Whether riders are apart depends on their needs only. -/
theorem ridersApart_congr {rs rs' : List (Lazy LS × Noun)} (h : rs.map (·.1) = rs'.map (·.1)) :
    RidersApart rs → RidersApart rs' := by
  intro H
  rw [ridersApart_iff] at H ⊢
  rw [← h]; exact H

/-- A need, then needs `bys` about one noun, then riders: apart when each pair is. -/
theorem ridersApart_bys {l0 : Lazy LS} {bys : List (Lazy LS)} {rs : List (Lazy LS × Noun)} (u : Noun)
    (h0b : ∀ b ∈ bys, ∀ x ∈ lazyRegs l0, x ∉ lazyRegs b)
    (h0r : ∀ a ∈ rs, ∀ x ∈ lazyRegs l0, x ∉ lazyRegs a.1)
    (hbb : bys.Pairwise fun a b => ∀ x ∈ lazyRegs a, x ∉ lazyRegs b)
    (hbr : ∀ b ∈ bys, ∀ a ∈ rs, ∀ x ∈ lazyRegs b, x ∉ lazyRegs a.1)
    (hrr : RidersApart rs) : RidersApart ((l0, A 0) :: (bys.map (fun b => (b, u)) ++ rs)) := by
  unfold RidersApart at hrr ⊢
  refine List.pairwise_cons.2 ⟨fun a ha => ?_,
    List.pairwise_append.2 ⟨List.pairwise_map.2 hbb, hrr, fun a ha c hc => ?_⟩⟩
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact h0b b hb
    · exact h0r a h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hbr b hb c hc

/-- The requests of needs whose sure parts ask nothing are the requests of their entries. -/
theorem subR_bys (t : Nat) (v : Noun) : ∀ (bys : List (Lazy LS)), (∀ b ∈ bys, Triv b.sure) →
    SubR (ridersE (bys.map fun b => (b, v))) (riders t (bys.map fun b => (b, v)))
  | [], _ => SubR.refl _
  | b :: rest, h => by
    rw [List.map_cons, ridersE_cons, riders_cons, about_eq]
    have hb := h b List.mem_cons_self
    exact ((SubR.refl (entries v b)).drop (pre := [⟨t, b.sure, v⟩]) (by simp [regsOf, hb.ned, flattenNeed])
      (fun q hq m => by rw [List.mem_singleton.1 hq]; exact fillReq_triv hb m t v)).append
      (subR_bys t v rest (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-! ## 3. `+copy` of each need of `bys` -/

/-- What `+copy` of each of the needs `bys` into the `next` may assume in the state `s`: the `next` is a goal of
the state with a tidy need, the needs `bys` are tidy, their lazy blocks exist, their registers are below `re-gen`,
none is named twice or by the need of the `next`, none is a proxy. -/
structure CopyAllPre (s : GenSf TM) (first : NextL LS) (bys : List (Lazy LS)) : Prop where
  goal : GoalN s first.laz first.th
  tidy : Tidy first.laz
  tidys : ∀ b ∈ bys, Tidy b
  ent : ∀ b ∈ bys, ∀ q ∈ entries (A 0) b, (HoonMap.get (unpM s.g) q.o).isSome = true
  regs : ∀ b ∈ bys, ∀ x ∈ lazyRegs b, x < s.g.re
  ncond : ∀ b ∈ bys, ∀ x ∈ lazyRegs b, HoonMap.get s.g.cond x = none
  nodup : (lazyRegs first.laz ++ bys.flatMap lazyRegs).Nodup

/-- The first `+copy` may assume `CopyPre`. -/
theorem CopyAllPre.head {s : GenSf TM} {first : NextL LS} {b : Lazy LS} {rest : List (Lazy LS)}
    (C : CopyAllPre s first (b :: rest)) : CopyPre s first b := by
  have hb : b ∈ b :: rest := List.mem_cons_self
  refine ⟨C.goal, C.ent b hb, C.regs b hb, ?_, C.ncond b hb,
    mergeOK_of_keys C.tidy.1 (C.tidys b hb).1 (C.tidys b hb).2⟩
  have h := C.nodup
  rw [List.flatMap_cons, ← List.append_assoc] at h
  exact (List.nodup_append.1 h).1

/-- After the first `+copy` the rest may assume the same. -/
theorem CopyAllPre.tail {s s1 : GenSf TM} {first n1 : NextL LS} {b : Lazy LS} {rest : List (Lazy LS)}
    (C : CopyAllPre s first (b :: rest)) (h : liftS (copyL first b) s = some (n1, s1))
    (P : CopyPost s s1 first b n1) : CopyAllPre s1 n1 rest := by
  have hin : ∀ x ∈ rest, x ∈ b :: rest := fun x hx => List.mem_cons_of_mem _ hx
  have hnd := C.nodup
  rw [List.flatMap_cons] at hnd
  obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd
  obtain ⟨_, nd4, nd5⟩ := List.nodup_append.1 nd2
  refine ⟨⟨P.th_args, P.th_blk, fun q hq => (P.ent q hq).1, fun x hx => (P.regs x hx).1, P.nodup, P.ncond⟩,
    copyL_tidy (liftS_soft h).2 C.tidy (C.tidys b List.mem_cons_self), fun x hx => C.tidys x (hin x hx),
    ?ent, ?regs, ?ncond, ?nodup⟩
  case ent =>
    intro x hx q hq
    cases hb : HoonMap.get (unpM s.g) q.o with
    | none => have := C.ent x (hin x hx) q hq; rw [hb] at this; cases this
    | some bl =>
      obtain ⟨b', hb', _⟩ := P.keep q.o bl hb
      rw [hb']; rfl
  case regs =>
    intro x hx y hy
    exact Nat.lt_of_lt_of_le (C.regs x (hin x hx) y hy) P.re_le
  case ncond =>
    intro x hx y hy
    cases hc' : HoonMap.get s1.g.cond y with
    | none => rfl
    | some e =>
      rcases P.cond y e hc' with h1 | ⟨h1, _⟩
      · rw [C.ncond x (hin x hx) y hy] at h1; cases h1
      · have := C.regs x (hin x hx) y hy; omega
  case nodup =>
    refine List.nodup_append.2 ⟨P.nodup, nd4, fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.1 hy
    have hlt := C.regs z (hin z hz) x hxz
    rcases (P.regs x hx).2 with h1 | h1 | h1
    · omega
    · exact nd3 x h1 x (List.mem_append_right _ hy) rfl
    · exact nd5 x h1 x hy rfl

/-- What `+copy` of each of the needs `bys` hands back, from the state `s` to `s'` with `nex`. -/
structure CopyAllPost (s s' : GenSf TM) (first : NextL LS) (bys : List (Lazy LS)) (nex : NextL LS) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  bo_le : s.g.bo ≤ s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : s'.g.tags = s.g.tags
  /-- `+copy` makes no proxy -/
  cond : s'.g.cond = s.g.cond
  /-- frame: an old block that holds no entry of a need of `bys` has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ b ∈ bys, ∀ q ∈ entries (A 0) b, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  th_args : nex.th.args = []
  /-- `then.nex` is the `then` of the `next` (no need to merge) or a later block -/
  th_new : first.th.there ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s'.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ q ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s'.g) q.o).isSome = true ∧
    ∃ e, (e ∈ entries (A 0) first.laz ∨ ∃ b ∈ bys, e ∈ entries (A 0) b) ∧ e.o = q.o
  regs : ∀ x ∈ lazyRegs nex.laz,
    x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ ∃ b ∈ bys, x ∈ lazyRegs b)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s'.g.cond x = none
  stat : StatOK s.g → StatOK s'.g
  /-- (RUN): the new code under the need handed back, against the old code under all the needs -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)),
    WOld w s (first.laz :: (bys ++ rs.map (·.1))) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((first.laz, A 0) :: (bys.map (fun b => (b, A 0)) ++ rs)) →
    Run w s' nex.th (riders nex.th.there ((nex.laz, v) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v) :: (bys.map (fun b => (b, v)) ++ rs)))

/-- The first `+copy` of `copyAll`, and the rest. -/
theorem copyAll_cons {first nex : NextL LS} {b : Lazy LS} {rest : List (Lazy LS)} {s s' : GenSf TM}
    (h : liftS (copyAll first (b :: rest)) s = some (nex, s')) :
    ∃ n1 g1, copyL first b s.g = some (n1, g1) ∧ liftS (copyL first b) s = some (n1, ⟨g1, s.soft, s.sofp⟩) ∧
      liftS (copyAll n1 rest) ⟨g1, s.soft, s.sofp⟩ = some (nex, s') := by
  obtain ⟨hsoft, hc⟩ := liftS_soft h
  unfold copyAll at hc
  obtain ⟨n1, g1, hc1, hc2⟩ := bindC_some hc
  refine ⟨n1, g1, hc1, by unfold liftS; rw [hc1]; rfl, ?_⟩
  show (copyAll n1 rest g1).map (fun p => (p.1, (⟨p.2, s.soft, s.sofp⟩ : GenSf TM))) = _
  rw [hc2, ← hsoft]; rfl

set_option maxHeartbeats 800000 in
/-- **The law of `+copy` of each need of `bys`** (the model `copyAll`; Hoon lines 4202 to 4208), in a state with
no soft call open: the run of the new code under the need handed back is the run of the old code from the target
of the `next` under its need and all of `bys`. -/
theorem copyAll_law : ∀ (bys : List (Lazy LS)) {s s' : GenSf TM} {first nex : NextL LS},
    liftS (copyAll first bys) s = some (nex, s') → softFree s = true → StOK s → CopyAllPre s first bys →
    CopyAllPost s s' first bys nex
  | [], s, s', first, nex, h, _, hok, C => by
    obtain ⟨g', hc, rfl⟩ := liftS_some h
    obtain ⟨rfl, rfl⟩ := pureC_some hc
    exact
      { ok := hok
        soft := rfl
        bo_le := Nat.le_refl _
        re_le := Nat.le_refl _
        tags := rfl
        cond := rfl
        frame := fun _ _ _ => rfl
        keep := fun x b hb => ⟨b, hb, rfl⟩
        th_args := C.goal.th_args
        th_new := Nat.le_refl _
        th_blk := C.goal.th_blk
        ent := fun q hq => ⟨C.goal.ent q hq, q, Or.inl hq, rfl⟩
        regs := fun x hx => ⟨C.goal.regs x hx, Or.inr (Or.inl hx)⟩
        nodup := C.goal.nodup
        ncond := C.goal.ncond
        stat := id
        run := fun _ _ _ _ _ _ => rfl }
  | b :: rest, s, s', first, nex, h, hsf, hok, C => by
    obtain ⟨n1, g1, hc1, h1, h2⟩ := copyAll_cons h
    have hb : b ∈ b :: rest := List.mem_cons_self
    have hin : ∀ x ∈ rest, x ∈ b :: rest := fun x hx => List.mem_cons_of_mem _ hx
    have C1 := C.head
    have P := copy_law h1 hsf hok C1
    have hsf1 : softFree (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = true := hsf
    have IH := copyAll_law rest h2 hsf1 P.ok (C.tail h1 P)
    have hcond1 : g1.cond = s.g.cond := copy_cond hc1 hok C1
    obtain ⟨bt, hbt, _⟩ := C.goal.th_blk
    have htt : first.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
    refine
      { ok := IH.ok
        soft := IH.soft
        bo_le := Nat.le_trans P.bo_le IH.bo_le
        re_le := Nat.le_trans P.re_le IH.re_le
        tags := IH.tags.trans P.tags
        cond := IH.cond.trans hcond1
        frame := fun x hx hno => by
          rw [IH.frame x (Nat.lt_of_lt_of_le hx P.bo_le) (fun b' hb' => hno b' (hin b' hb')),
            P.frame x hx (hno b hb)]
        keep := fun x bl hbl => by
          obtain ⟨b1, hb1, hp1⟩ := P.keep x bl hbl
          obtain ⟨b2, hb2, hp2⟩ := IH.keep x b1 hb1
          exact ⟨b2, hb2, hp2.trans hp1⟩
        th_args := IH.th_args
        th_new := by have := P.th_new; have := IH.th_new; omega
        th_blk := IH.th_blk
        ent := fun q hq => ?ent
        regs := fun x hx => ?regs
        nodup := IH.nodup
        ncond := IH.ncond
        stat := fun hst => IH.stat (StatOK.copy hok hst hc1 C1)
        run := ?run }
    case ent =>
      obtain ⟨h3, e, he, heo⟩ := IH.ent q hq
      refine ⟨h3, ?_⟩
      rcases he with he | ⟨b', hb', he⟩
      · obtain ⟨_, e', he', heo'⟩ := P.ent e he
        exact ⟨e', he'.imp id (fun h => ⟨b, hb, h⟩), heo'.trans heo⟩
      · exact ⟨e, Or.inr ⟨b', hin b' hb', he⟩, heo⟩
    case regs =>
      obtain ⟨h3, h4⟩ := IH.regs x hx
      refine ⟨h3, ?_⟩
      rcases h4 with h4 | h4 | ⟨b', hb', h4⟩
      · exact Or.inl (Nat.le_trans P.re_le h4)
      · rcases (P.regs x h4).2 with h5 | h5 | h5
        · exact Or.inl h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr ⟨b, hb, h5⟩)
      · exact Or.inr (Or.inr ⟨b', hin b' hb', h4⟩)
    case run =>
      intro σ w v rs hW hN hRA
      obtain ⟨hA1, hA2⟩ := List.pairwise_cons.1 hRA
      rw [List.map_cons, List.cons_append] at hA2
      obtain ⟨hB1, hB2⟩ := List.pairwise_cons.1 hA2
      have lift : ∀ a, a ∈ rest.map (fun b => (b, A 0)) ++ rs → a ∈ (b :: rest).map (fun b => (b, A 0)) ++ rs :=
        fun a ha => by rw [List.map_cons, List.cons_append]; exact List.mem_cons_of_mem _ ha
      -- the first `+copy`, the rest of `bys` riding
      have hWa : WOld w s (first.laz :: b :: (rest.map (fun b => (b, v)) ++ rs).map (·.1)) := by
        rw [map_fst_pairs]; exact hW
      have hNa : NeedsOK s ((rest.map (fun b => (b, v)) ++ rs).map (·.1)) := by
        rw [map_fst_pairs]
        intro l hl
        rcases List.mem_append.1 hl with h | h
        · exact ⟨C.regs l (hin l h), C.ent l (hin l h)⟩
        · exact hN l h
      have hRAa : RidersApart ((first.laz, A 0) :: (b, A 0) :: (rest.map (fun b => (b, v)) ++ rs)) :=
        ridersApart_congr (by simp only [List.map_cons, List.cons_append, map_fst_pairs]) hRA
      have J1 := P.run w v (rest.map (fun b => (b, v)) ++ rs) hWa hNa hRAa
      -- the rest
      have hWb : WOld w ⟨g1, s.soft, s.sofp⟩ (n1.laz :: (rest ++ rs.map (·.1))) := by
        refine ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) P.re_le, fun q hq => ?_⟩
        obtain ⟨hqo, hqr⟩ := hW.frames q hq
        refine ⟨Nat.lt_of_lt_of_le hqo P.bo_le, fun x hx =>
          ⟨Nat.lt_of_lt_of_le (hqr x hx).1 P.re_le, fun l hl => ?_⟩⟩
        rcases List.mem_cons.1 hl with h | hl
        · rw [h]; intro hm
          rcases (P.regs x hm).2 with h5 | h5 | h5
          · have := (hqr x hx).1; omega
          · exact (hqr x hx).2 first.laz List.mem_cons_self h5
          · exact (hqr x hx).2 b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) h5
        · refine (hqr x hx).2 l (List.mem_cons_of_mem _ ?_)
          rcases List.mem_append.1 hl with h | h
          · exact List.mem_append_left _ (hin l h)
          · exact List.mem_append_right _ h
      have hNb : NeedsOK ⟨g1, s.soft, s.sofp⟩ (rs.map (·.1)) := fun l hl =>
        ⟨fun x hx => Nat.lt_of_lt_of_le ((hN l hl).1 x hx) P.re_le, fun q hq => by
          cases hbq : HoonMap.get (unpM s.g) q.o with
          | none => have := (hN l hl).2 q hq; rw [hbq] at this; cases this
          | some bl =>
            obtain ⟨b', hb', _⟩ := P.keep q.o bl hbq
            rw [hb']; rfl⟩
      have hRAb : RidersApart ((n1.laz, A 0) :: (rest.map (fun b => (b, A 0)) ++ rs)) := by
        refine List.pairwise_cons.2 ⟨fun a ha x hx hx' => ?_, hB2⟩
        rcases (P.regs x hx).2 with h5 | h5 | h5
        · rcases List.mem_append.1 ha with h | h
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h
            have := C.regs b' (hin b' hb') x hx'; omega
          · have := (hN a.1 (List.mem_map.2 ⟨a, h, rfl⟩)).1 x hx'; omega
        · exact hA1 a (lift a ha) x h5 hx'
        · exact hB1 a ha x h5 hx'
      rw [IH.run w v rs hWb hNb hRAb]
      exact J1

/-! ## 4. The shape of the code after `+copy` of each need of `bys` -/

set_option maxHeartbeats 800000 in
/-- **`+copy` of each need of `bys` after a segment whose head is the `then` of the `next`**, a new block, with
the need of the `next` pending there.  No register that is accounted for is a register of a need of `bys`
(`hOb`), so the requests of each need can be added to the segment before its `+copy` (`StructP.congrR`). -/
theorem copyAll_stat {sa : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {O : Nat → Prop} :
    ∀ (bys : List (Lazy LS)) {sb sc : GenSf TM} {first nex : NextL LS},
    liftS (copyAll first bys) sb = some (nex, sc) → softFree sb = true → StOK sb → StatOK sb.g →
    CopyAllPre sb first bys →
    StructP sa.g sb.g Ent Reg Sur tgt region (· = first.th.there) (ReqAt first) O →
    (∀ t, tgt t → t < sa.g.bo) → sa.g.bo ≤ first.th.there →
    (∀ x, x ∈ lazyRegs first.laz ∨ (∃ b ∈ bys, x ∈ lazyRegs b) → sa.g.re ≤ x ∨ Reg x) →
    (∀ b ∈ bys, ∀ q ∈ entries (A 0) b, sa.g.bo ≤ q.o ∨ Ent q.o) →
    (∀ d, O d → d < sb.g.re) → (∀ d, O d → ∀ b ∈ bys, d ∉ lazyRegs b) →
    StructP sa.g sc.g Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex) O
  | [], sb, sc, first, nex, h, _, _, _, _, S, _, _, _, _, _, _ => by
    obtain ⟨g', hc, rfl⟩ := liftS_some h
    obtain ⟨rfl, rfl⟩ := pureC_some hc
    exact S
  | b :: rest, sb, sc, first, nex, h, hsf, hok, hst, C, S, htgt, hnew, hregs, hent, hO, hOb => by
    obtain ⟨n1, g1, hc1, h1, h2⟩ := copyAll_cons h
    have hb : b ∈ b :: rest := List.mem_cons_self
    have hin : ∀ x ∈ rest, x ∈ b :: rest := fun x hx => List.mem_cons_of_mem _ hx
    have C1 := C.head
    have P := copy_law h1 hsf hok C1
    have hsf1 : softFree (⟨g1, sb.soft, sb.sofp⟩ : GenSf TM) = true := hsf
    have S' : StructP sa.g sb.g Ent Reg Sur tgt region (· = first.th.there)
        (fun x d => ReqAt first x d ∨
          ∃ q ∈ about (A 0) first.th.there b, q.o = x ∧ d ∈ flattenNeed q.sur.ned) O :=
      S.congrR (fun _ h => h) (fun x d hd =>
        ⟨Or.inl, fun h => h.elim id (fun ⟨q, hq, _, hdq⟩ => absurd (about_regs hq d hdq) (hOb d hd b hb))⟩)
    have S2 := StructP.copy hok hst S' hc1 C1 htgt
      (fun x hx => hregs x (hx.imp id (fun h => ⟨b, hb, h⟩)))
      (fun d _ ht => by have := htgt _ ht; omega) (hent b hb) hO
    exact copyAll_stat rest h2 hsf1 P.ok (StatOK.copy hok hst hc1 C1) (C.tail h1 P) S2 htgt
      (Nat.le_trans (Nat.le_trans hnew (Nat.le_of_lt (by
        obtain ⟨bt, hbt, _⟩ := C.goal.th_blk
        exact unpM_lt hok (by rw [hbt]; rfl)))) P.th_new)
      (fun x hx => by
        rcases hx with hx | ⟨b', hb', hx⟩
        · rcases (P.regs x hx).2 with h5 | h5 | h5
          · exact Or.inl (Nat.le_trans S.loc.re_le h5)
          · exact hregs x (Or.inl h5)
          · exact hregs x (Or.inr ⟨b, hb, h5⟩)
        · exact hregs x (Or.inr ⟨b', hin b' hb', hx⟩))
      (fun b' hb' => hent b' (hin b' hb'))
      (fun d hd => Nat.lt_of_lt_of_le (hO d hd) P.re_le)
      (fun d hd b' hb' => hOb d hd b' (hin b' hb'))

/-! ## 5. The path of `+leap` -/

/-- **`+leap` keeps tidy needs**: `rest` and every need of `bys` are tidy when the goal's need is. -/
theorem leap_tidy {laz : Lazy LS} {q r : Nomm} {rest : Lazy LS} {bys : List (Lazy LS)}
    (h : leap laz q r = some (some (rest, bys))) (T : Tidy laz) : Tidy rest ∧ ∀ b ∈ bys, Tidy b := by
  obtain ⟨pas, _, hsure, hbsure, hkeys, hL⟩ := leap_spec h
  have L0 := hL (A 0) (A 0)
  refine ⟨⟨(hkeys T.1).1, by rw [hsure]; exact T.2.1, fun x hx => L0.norm T.2.2 x (List.mem_append_left _ hx)⟩,
    fun b hb => ⟨(hkeys T.1).2 b hb, by rw [(hbsure b hb).ned]; simp [NoPNN],
      fun x hx => L0.norm T.2.2 x (List.mem_append_right _ (mem_ridersE_bys hb hx))⟩⟩

set_option maxHeartbeats 1600000 in
/-- **(RUN) and the static law of `[%6 p q r]` on the path of `+leap`** (Hoon lines 4196 to 4208:
`=/  leap  (leap lazy.goal q r)`, `=^  nex  gen  $(lazy.goal rest.leap)`, then `+copy` of each need of
`bys.leap`), for any step `X` that closes no soft call, keeps tidy needs and has (RUN) and the static law for
`[%6 p q r]`: so do the two.  The needs `bys` are about the subject of the nomm: they ride on the inner step,
and `+copy` merges them into the need handed back. -/
theorem leap_then {env : CallEnv} {code : Bell → Option Nomm} {p q r : Nomm}
    {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} (hXs : SoftN X) (hXt : TidyN X)
    (hX : LawS X env code (Nomm.n6 p q r)) (laz : Lazy LS) (th : Jmp) (region : List Nat) {rest : Lazy LS}
    {bys : List (Lazy LS)} (hleap : leap laz q r = some (some (rest, bys))) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : (do let nex ← X rest th region
             liftS (copyAll nex bys) : CMS TM (NextL LS)) s0 = some (nex, s7)) :
    (softFree s7 = true → softFree s0 = true) ∧ (Tidy laz → Tidy nex.laz) ∧
    (softFree s7 = true → StOK s0 → GoalN s0 laz th → StatPre s0 (CGoalL.next laz th) region →
      (PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex) ∧
        Struct s0.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s0.g.bo ≤ nex.th.there) := by
  obtain ⟨nex1, s1, hx, hca⟩ := bind_some h
  have hsoft71 : softFree s7 = softFree s1 := softFree_congr (liftS_soft hca).1
  have hT : Tidy laz → Tidy nex.laz := fun T => by
    obtain ⟨Tr, Tb⟩ := leap_tidy hleap T
    exact copyAll_tidy bys (liftS_soft hca).2 (hXt _ _ _ _ _ _ hx Tr) Tb
  refine ⟨fun hsf => hXs _ _ _ _ _ _ hx (by rw [← hsoft71]; exact hsf), hT, fun hsf7 hok0 hG hpre => ?_⟩
  have hsf1 : softFree s1 = true := by rw [← hsoft71]; exact hsf7
  have hsf0 : softFree s0 = true := hXs _ _ _ _ _ _ hx hsf1
  have hlaz : laz ∈ [laz] := List.mem_singleton.2 rfl
  have T : Tidy laz := ⟨hpre.keys laz hlaz, hpre.norm laz hlaz⟩
  obtain ⟨Tr, Tb⟩ := leap_tidy hleap T
  obtain ⟨pas, hpas, hsure, hbsure, hkeys, hL⟩ := leap_spec hleap
  have L0 := hL (A 0) (A 0)
  -- the registers and the blocks of `rest` and of `bys` are those of the goal's need
  have hP : (lazyRegs laz).Perm (lazyRegs rest ++ bys.flatMap lazyRegs) := by
    have hP0 := L0.perm
    rw [regsOf_ridersE_bys (A 0) bys hbsure] at hP0
    rw [lazyRegs_entries laz, lazyRegs_entries rest, hsure, List.append_assoc]
    exact hP0.append_left _
  have hndP : (lazyRegs rest ++ bys.flatMap lazyRegs).Nodup := hP.nodup hG.nodup
  obtain ⟨ndR, ndB, ndRB⟩ := List.nodup_append.1 hndP
  have hsubR : ∀ x ∈ lazyRegs rest, x ∈ lazyRegs laz := fun x hx => hP.mem_iff.2 (List.mem_append_left _ hx)
  have hsubB : ∀ b ∈ bys, ∀ x ∈ lazyRegs b, x ∈ lazyRegs laz := fun b hb x hx =>
    hP.mem_iff.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, hx⟩))
  have hblkR : ∀ x ∈ entries (A 0) rest, ∃ e ∈ entries (A 0) laz, e.o = x.o := fun x hx =>
    L0.blk x (List.mem_append_left _ hx)
  have hblkB : ∀ b ∈ bys, ∀ x ∈ entries (A 0) b, ∃ e ∈ entries (A 0) laz, e.o = x.o := fun b hb x hx =>
    L0.blk x (List.mem_append_right _ (mem_ridersE_bys hb hx))
  have notsur : ∀ b ∈ bys, ∀ d ∈ lazyRegs b, d ∉ flattenNeed laz.sure.ned := fun b hb d hd hs =>
    ndRB d (mem_lazyRegs.2 (Or.inl (by rw [hsure]; exact hs))) d (List.mem_flatMap.2 ⟨b, hb, hd⟩) rfl
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s0.g.bo := unpM_lt hok0 (by rw [hbt]; rfl)
  have htgt : ∀ t, t = th.there → t < s0.g.bo := fun t ht => by rw [ht]; exact htt
  -- the inner step toward `rest`
  have G1 : GoalN s0 rest th :=
    ⟨hG.th_args, hG.th_blk, fun x hx => by obtain ⟨e, he, heo⟩ := hblkR x hx; rw [← heo]; exact hG.ent e he,
      fun x hx => hG.regs x (hsubR x hx), ndR, fun x hx => hG.ncond x (hsubR x hx)⟩
  have pre1 : StatPre s0 (CGoalL.next rest th) region :=
    ⟨hpre.st, hpre.rid, fun d ⟨l, hl, hd⟩ => hpre.undef d ⟨laz, hlaz, hsubR d (by
        rw [List.mem_singleton.1 hl] at hd; exact hd)⟩,
      fun l hl => (by rw [List.mem_singleton.1 hl]; exact Tr.2),
      fun l hl => (by rw [List.mem_singleton.1 hl]; exact Tr.1),
      fun l hl x hx => (by
        rw [List.mem_singleton.1 hl] at hx
        obtain ⟨e, he, heo⟩ := hblkR x hx
        rw [← heo]; exact hpre.etag laz hlaz e he)⟩
  obtain ⟨⟨P, E⟩, S1, hst1, hnew1⟩ := hX _ _ _ _ _ _ hx hsf1 hok0 G1 pre1
  -- `+copy` of each need of `bys`
  have CAP : CopyAllPre s1 nex1 bys :=
    { goal := ⟨P.th_args, P.th_blk, fun x hx => (P.ent x hx).2, fun x hx => (P.regs x hx).2, P.nodup, P.ncond⟩
      tidy := hXt _ _ _ _ _ _ hx Tr
      tidys := Tb
      ent := fun b hb x hx => by
        obtain ⟨e, he, heo⟩ := hblkB b hb x hx
        rw [← heo]
        cases hbe : HoonMap.get (unpM s0.g) e.o with
        | none => have := hG.ent e he; rw [hbe] at this; cases this
        | some bl =>
          obtain ⟨b', hb', _⟩ := P.keep e.o bl hbe
          rw [hb']; rfl
      regs := fun b hb x hx => Nat.lt_of_lt_of_le (hG.regs x (hsubB b hb x hx)) P.re_le
      ncond := fun b hb x hx => by
        cases hc' : HoonMap.get s1.g.cond x with
        | none => rfl
        | some e =>
          rcases P.cond x e hc' with h1 | ⟨h1, _⟩
          · rw [hG.ncond x (hsubB b hb x hx)] at h1; cases h1
          · have := hG.regs x (hsubB b hb x hx); omega
      nodup := List.nodup_append.2 ⟨P.nodup, ndB, fun x hx y hy e => by
        subst e
        obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
        rcases (P.regs x hx).1 with h1 | h1
        · have := hG.regs x (hsubB b hb x hxb); omega
        · exact ndRB x h1 x hy rfl⟩ }
  have CA := copyAll_law bys hca hsf1 P.ok CAP
  -- the shape of the code
  have S1' : StructP s0.g s1.g (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
      (· = nex1.th.there) (ReqAt nex1) (fun d => OutDf s0.g s1.g region d ∨ SurOf [laz] d) :=
    ((S1.ent_mono (fun x ⟨l, hl, e, he, heo⟩ => by
        rw [List.mem_singleton.1 hl] at he
        obtain ⟨e', he', heo'⟩ := hblkR e he
        exact ⟨laz, hlaz, e', he', heo'.trans heo⟩)).congr (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl)
      (fun x ⟨l, hl, hx⟩ => ⟨laz, hlaz, hsubR x (by rw [List.mem_singleton.1 hl] at hx; exact hx)⟩)
      (fun x ⟨l, hl, hx⟩ => ⟨laz, hlaz, by rw [List.mem_singleton.1 hl, hsure] at hx; exact hx⟩)).congrR
      (fun d hd => hd.imp_right (fun ⟨l, hl, hx⟩ => ⟨rest, List.mem_singleton.2 rfl, by
        rw [List.mem_singleton.1 hl, ← hsure] at hx; exact hx⟩)) (fun _ _ _ => Iff.rfl)
  have S7 := copyAll_stat bys hca hsf1 P.ok hst1 CAP S1' htgt hnew1
    (fun x hx => by
      rcases hx with hx | ⟨b, hb, hx⟩
      · exact (P.regs x hx).1.imp id (fun h => ⟨laz, hlaz, hsubR x h⟩)
      · exact Or.inr ⟨laz, hlaz, hsubB b hb x hx⟩)
    (fun b hb x hx => by
      obtain ⟨e, he, heo⟩ := hblkB b hb x hx
      exact Or.inr ⟨laz, hlaz, e, he, heo⟩)
    (fun d hd => by
      rcases hd with ⟨k, tag, hk, _, _⟩ | ⟨l, hl, hd⟩
      · exact (P.ok.cond k (d, tag) hk).2
      · rw [List.mem_singleton.1 hl] at hd
        exact Nat.lt_of_lt_of_le (hG.regs d (mem_lazyRegs.2 (Or.inl hd))) P.re_le)
    (fun d hd b hb hdb => by
      rcases hd with ⟨k, tag, hk, hn, _⟩ | ⟨l, hl, hd⟩
      · rcases S1.cdef k (d, tag) hk hn with h1 | ⟨l, hl, h1⟩
        · have h2 : s0.g.re ≤ d := h1
          have := hG.regs d (hsubB b hb d hdb); omega
        · rw [List.mem_singleton.1 hl, hsure] at h1
          exact notsur b hb d hdb h1
      · rw [List.mem_singleton.1 hl] at hd
        exact notsur b hb d hdb hd)
  have hnew7 : s0.g.bo ≤ nex.th.there := Nat.le_trans hnew1 CA.th_new
  refine ⟨⟨⟨CA.ok, Nat.le_trans P.bo_le CA.bo_le, Nat.le_trans P.re_le CA.re_le, ?frame, ?keep, CA.th_args,
    Or.inl hnew7, CA.th_blk, ?ent, ?regs, CA.nodup, CA.ncond, ?cond, ?tags, ?enttag⟩, ?run⟩,
    S7.congrR (fun d hd => hd.imp_left (fun ⟨k, tag, hk, hn, ht⟩ => ⟨k, tag, by rw [← CA.cond]; exact hk, hn, ht⟩))
      (fun _ _ _ => Iff.rfl), CA.stat hst1, hnew7⟩
  case frame =>
    intro o ho hno
    rw [CA.frame o (Nat.lt_of_lt_of_le ho P.bo_le) (fun b hb x hx hxo => by
        obtain ⟨e, he, heo⟩ := hblkB b hb x hx
        exact hno e he (heo.trans hxo)),
      P.frame o ho (fun x hx hxo => by
        obtain ⟨e, he, heo⟩ := hblkR x hx
        exact hno e he (heo.trans hxo))]
  case keep =>
    intro o b hb
    obtain ⟨b1, hb1, hp1⟩ := P.keep o b hb
    obtain ⟨b2, hb2, hp2⟩ := CA.keep o b1 hb1
    exact ⟨b2, hb2, hp2.trans hp1⟩
  case ent =>
    intro x hx
    obtain ⟨h1, e, he, heo⟩ := CA.ent x hx
    refine ⟨?_, h1⟩
    rcases he with he | ⟨b, hb, he⟩
    · rcases (P.ent e he).1 with h2 | ⟨e', he', heo'⟩
      · exact Or.inl (by rw [← heo]; exact h2)
      · obtain ⟨e2, he2, heo2⟩ := hblkR e' he'
        exact Or.inr ⟨e2, he2, heo2.trans (heo'.trans heo)⟩
    · obtain ⟨e', he', heo'⟩ := hblkB b hb e he
      exact Or.inr ⟨e', he', heo'.trans heo⟩
  case regs =>
    intro x hx
    obtain ⟨h1, h2⟩ := CA.regs x hx
    refine ⟨?_, h1⟩
    rcases h2 with h2 | h2 | ⟨b, hb, h2⟩
    · exact Or.inl (Nat.le_trans P.re_le h2)
    · exact (P.regs x h2).1.imp id (hsubR x)
    · exact Or.inr (hsubB b hb x h2)
  case cond =>
    intro k e hke
    rw [CA.cond] at hke
    rcases P.cond k e hke with h1 | ⟨h1, h2 | ⟨x, hx, htag⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · obtain ⟨e', he', heo⟩ := hblkR x hx
      exact Or.inr ⟨h1, Or.inr ⟨e', he', by rw [heo]; exact htag⟩⟩
  case tags =>
    intro o t ho ht
    rw [CA.tags]; exact P.tags o t ho ht
  case enttag =>
    intro x hx
    obtain ⟨_, e, he, heo⟩ := CA.ent x hx
    rw [CA.tags, ← heo]
    rcases he with he | ⟨b, hb, he⟩
    · obtain ⟨t, ht, h1 | ⟨x', hx', htag⟩⟩ := P.ent_tag e he
      · exact ⟨t, ht, Or.inl h1⟩
      · obtain ⟨e', he', heo'⟩ := hblkR x' hx'
        exact ⟨t, ht, Or.inr ⟨e', he', by rw [heo']; exact htag⟩⟩
    · obtain ⟨e', he', heo'⟩ := hblkB b hb e he
      have htg := hpre.etag laz hlaz e' he'
      cases ht : HoonMap.get s0.g.tags e'.o with
      | none => rw [ht] at htg; cases htg
      | some t =>
        exact ⟨t, by rw [← heo']; exact P.tags e'.o t (unpM_lt hok0 (hG.ent e' he')) ht, Or.inr ⟨e', he', ht⟩⟩
  case run =>
    intro σ w subj rs fuel hW hN hRA hO hF hR hS
    obtain ⟨hR1, hRr⟩ := List.pairwise_cons.1 hRA
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    have hbb : bys.Pairwise fun a b => ∀ x ∈ lazyRegs a, x ∉ lazyRegs b :=
      pairwise_of_nodup_flatMap lazyRegs bys ndB
    -- the inner step, the needs `bys` riding about the subject
    have hW1 : WOld w s0 (rest :: (bys.map (fun b => (b, subj)) ++ rs).map (·.1)) := by
      rw [map_fst_pairs]
      refine ⟨hW.store, fun x hx => ?_⟩
      obtain ⟨hxo, hxr⟩ := hW.frames x hx
      refine ⟨hxo, fun y hy => ⟨(hxr y hy).1, fun l hl => ?_⟩⟩
      rcases List.mem_cons.1 hl with h | hl
      · rw [h]; exact fun hm => (hxr y hy).2 laz List.mem_cons_self (hsubR y hm)
      · rcases List.mem_append.1 hl with hl | hl
        · exact fun hm => (hxr y hy).2 laz List.mem_cons_self (hsubB l hl y hm)
        · exact (hxr y hy).2 l (List.mem_cons_of_mem _ hl)
    have hN1 : NeedsOK s0 ((bys.map (fun b => (b, subj)) ++ rs).map (·.1)) := by
      rw [map_fst_pairs]
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact ⟨fun x hx => hG.regs x (hsubB l hl x hx), fun x hx => by
          obtain ⟨e, he, heo⟩ := hblkB l hl x hx
          rw [← heo]; exact hG.ent e he⟩
      · exact hN l hl
    have hRA1 : RidersApart ((rest, A 0) :: (bys.map (fun b => (b, subj)) ++ rs)) :=
      ridersApart_bys subj (fun b hb x hx hxb => ndRB x hx x (List.mem_flatMap.2 ⟨b, hb, hxb⟩) rfl)
        (fun a ha x hx => hR1 a ha x (hsubR x hx)) hbb
        (fun b hb a ha x hx => hR1 a ha x (hsubB b hb x hx)) hRr
    have hR' : ∀ a ∈ bys.map (fun b => (b, subj)) ++ rs,
        ridesOn env.cod (Nomm.n6 p q r) a.1 a.2 = true := fun a ha => by
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        have hp : hasParts b.sure subj = true := by
          unfold hasParts; rw [fillReq_triv (hbsure b hb)]; rfl
        show (hasParts b.sure subj || hinted env.cod (Nomm.n6 p q r) == some false) = true
        rw [hp, Bool.true_or]
      · exact hR a h
    have E1 := E w subj (bys.map (fun b => (b, subj)) ++ rs) fuel hW1 hN1 hRA1 hO hF hR' hS
    -- `+copy` of each need of `bys`
    have hWb : WOld w s1 (nex1.laz :: (bys ++ rs.map (·.1))) := by
      refine ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) P.re_le, fun x hx => ?_⟩
      obtain ⟨hxo, hxr⟩ := hW.frames x hx
      refine ⟨Nat.lt_of_lt_of_le hxo P.bo_le, fun y hy =>
        ⟨Nat.lt_of_lt_of_le (hxr y hy).1 P.re_le, fun l hl => ?_⟩⟩
      rcases List.mem_cons.1 hl with h | hl
      · rw [h]; intro hm
        rcases (P.regs y hm).1 with h1 | h1
        · have := (hxr y hy).1; omega
        · exact (hxr y hy).2 laz List.mem_cons_self (hsubR y h1)
      · rcases List.mem_append.1 hl with hl | hl
        · exact fun hm => (hxr y hy).2 laz List.mem_cons_self (hsubB l hl y hm)
        · exact (hxr y hy).2 l (List.mem_cons_of_mem _ hl)
    have hNb : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => Nat.lt_of_lt_of_le (rlt l hl x hx) P.re_le, fun x hx => by
        cases hbx : HoonMap.get (unpM s0.g) x.o with
        | none => have := (hN l hl).2 x hx; rw [hbx] at this; cases this
        | some bl =>
          obtain ⟨b', hb', _⟩ := P.keep x.o bl hbx
          rw [hb']; rfl⟩
    have hRAb : RidersApart ((nex1.laz, A 0) :: (bys.map (fun b => (b, A 0)) ++ rs)) :=
      ridersApart_bys (A 0)
        (fun b hb x hx hxb => by
          rcases (P.regs x hx).1 with h1 | h1
          · have := hG.regs x (hsubB b hb x hxb); omega
          · exact ndRB x h1 x (List.mem_flatMap.2 ⟨b, hb, hxb⟩) rfl)
        (fun a ha x hx hxa => by
          rcases (P.regs x hx).1 with h1 | h1
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hxa; omega
          · exact hR1 a ha x (hsubR x h1) hxa)
        hbb (fun b hb a ha x hx => hR1 a ha x (hsubB b hb x hx)) hRr
    have J := CA.run w subj rs hWb hNb hRAb
    have hL7 : RunNex w s7 nex subj (riders nex.th.there rs) =
        RunNex w s1 nex1 subj (riders nex1.th.there (bys.map (fun b => (b, subj)) ++ rs)) := by
      unfold RunNex
      rw [← riders_cons, ← riders_cons]
      exact J
    show RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
        | some (Tone.zero v) => K w s0 (CGoalL.next laz th) v rs
        | x => x)
    have E1' : RunSpec.blur (RunNex w s1 nex1 subj
          (riders nex1.th.there (bys.map (fun b => (b, subj)) ++ rs))) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => K w s0 (CGoalL.next rest th) v (bys.map (fun b => (b, subj)) ++ rs)
          | x => x) := E1
    rw [hL7, E1']
    cases hnm : nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
    | none => rfl
    | some t =>
      cases t with
      | zero v =>
        -- the parts of `+pass-both` are the same nouns in the product and in the subject
        obtain ⟨P0, f0, hAn, _⟩ := hF
        have hax := Pass.annot_noAx0 hAn
        obtain ⟨pl, hpl, hpos⟩ := Pass.passN_posL _ hax
        have hpl' : passN (Nomm.n6 p q r) = some pas := hpas
        obtain rfl : pl = pas := Option.some.inj (hpl.symm.trans hpl')
        have hH : ∀ e ∈ pl, 1 ≤ e.2 ∧ slot? e.1 v = slot? e.2 subj := fun e he =>
          ⟨Nat.pos_of_ne_zero (hpos e he).2,
            Pass.passN_nommF libT (A 0) code fuel w.trace subj _ v pl hax hnm hpl e he⟩
        have hnd0 : (flattenNeed laz.sure.ned ++ regsOf (entries (A 0) laz)).Nodup := by
          rw [← lazyRegs_entries]; exact hG.nodup
        have hEq := (hL v subj).eq hH (by rw [regsOf_entries]; exact (List.nodup_append.1 hnd0).2.1)
          (fun x hx => by
            rw [entries_reV v] at hx
            obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
            exact T.2.2 x' hx')
        have e1 : about v th.there rest ++ riders th.there (bys.map (fun b => (b, subj)) ++ rs) =
            [⟨th.there, laz.sure, v⟩] ++
              ((entries v rest ++ riders th.there (bys.map fun b => (b, subj))) ++ riders th.there rs) := by
          rw [about_eq, hsure, riders_append]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
        have e2 : about v th.there laz ++ riders th.there rs =
            [⟨th.there, laz.sure, v⟩] ++ (entries v laz ++ riders th.there rs) := by
          rw [about_eq]; rfl
        show RunSpec.blur (Run w s0 th (about v th.there rest ++
            riders th.there (bys.map (fun b => (b, subj)) ++ rs))) =
          RunSpec.blur (Run w s0 th (about v th.there laz ++ riders th.there rs))
        rw [e1, e2]
        exact congrArg RunSpec.blur (Run_reqEq hsf0 w th ((ReqEq.refl _).append
          ((((ReqEq.refl _).append (subR_bys th.there subj bys hbsure).eq.symm).trans hEq.symm).append
            (ReqEq.refl _))))
      | _ => rfl

end Formalization.SkaModel.RunSpec
