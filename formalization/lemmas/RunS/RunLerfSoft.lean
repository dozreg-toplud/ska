import lemmas.RunS.RunBondOps
import lemmas.RunS.RunSixLaw
import lemmas.RunS.RunKernSoft
import lemmas.RunS.RunFamGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+lerf` at a need with entries at soft labels (track RN1, 2026-12-15)

`+lerf` (Hoon line 4896) meets an entry at a soft label by moves alone, in the block of the bond of its call, and
retires the label (lines 4912 to 4924).  In `RunS` the request at the label is cut on entry to that block.  This
file proves that the moves do what the cut does, under the invariant (PIECE) of SPEC-SOFT section 4: the live soft
entries of a call and its recorded requests hold disjoint pieces of the callee's need.

1. `softCut_holds`: the cut of a noun for a need without `%lax` that a store holds for the noun is there, none of
   its tries fails, and it fills the registers of the callee's need as the store has them.  `movesCut_one`: moves
   that leave such a need holding the noun are `MovesCut` for the entry.
2. `lerfGate_soft`: the gate of `+lerf` at an entry at a soft label.
3. `softG`, `pend_entries`, `LerfW`, `lerfWalkS_law`: the walk over entries at blocks and at soft labels.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 0. `+lerf` that answers `~` changes nothing -/

theorem liftO_state {α : Type} {x : Option α} {g g' : Gen TM} {a : α} (h : liftO x g = some (a, g')) : g' = g := by
  unfold liftO at h
  cases x with
  | none => cases h
  | some y => cases h; rfl

/-- The gate of `+lazy-soft-ok` changes no state. -/
theorem softOkEnt_state (lo : NeedOrd) (e : LazyEnt LS) {s s' : GenSf TM} {b : Bool}
    (h : softOkEnt lo e s = some (b, s')) : s' = s := by
  unfold softOkEnt at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  cases h1'
  cases hsof : HoonMap.get s.sofp e.o with
  | none =>
    simp only [hsof] at h
    have h' : some (true, s) = some (b, s') := h
    cases h'; rfl
  | some p =>
    simp only [hsof] at h
    obtain ⟨p', s2, h2, h⟩ := bind_some h
    have hs2 : s2 = s := by
      unfold softSaneGot at h2
      rw [hsof] at h2
      cases hl : softLook p e.sure.lok with
      | none =>
        have h2' : (match softLook p e.sure.lok with
          | some true => some (p, s)
          | _ => Option.none) = some (p', s2) := h2
        rw [hl] at h2'; cases h2'
      | some bb =>
        have h2' : (match softLook p e.sure.lok with
          | some true => some (p, s)
          | _ => Option.none) = some (p', s2) := h2
        rw [hl] at h2'
        cases bb with
        | false => cases h2'
        | true => cases h2'; rfl
    rw [hs2] at h
    cases hw : lookOrd (needToOrd e.sure.ned) e.sure.lok with
    | none => simp only [hw] at h; cases h
    | some w =>
      simp only [hw] at h
      have h' : some (movable lo w, s) = some (b, s') := h
      cases h'; rfl

/-- `+lazy-soft-ok` changes no state. -/
theorem lazySoftOk_state (lo : NeedOrd) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM) (b : Bool),
    lazySoftOk lo es s = some (b, s') → s' = s
  | [], s, s', b, h => by
    have h' : some (true, s) = some (b, s') := h
    cases h'; rfl
  | e :: rest, s, s', b, h => by
    simp only [lazySoftOk] at h
    obtain ⟨b1, s1, h1, h⟩ := bind_some h
    have e1 := softOkEnt_state lo e h1
    rw [e1] at h
    cases b1 with
    | true =>
      simp only [if_true] at h
      exact lazySoftOk_state lo rest s s' b h
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      have h' : some (false, s) = some (b, s') := h
      cases h'; rfl

/-- **`+lerf` that answers `~` has changed nothing**: the answer `~` comes right after `+lazy-soft-ok`. -/
theorem lerfS_none {nex : NextL LS} {q r : Nomm} {s s1 : GenSf TM}
    (h : lerfS nex q r s = some (Option.none, s1)) : s1 = s := by
  unfold lerfS at h
  dsimp only at h
  obtain ⟨lo, s0, h0, h⟩ := bind_some h
  have hs0 : s0 = s := by
    obtain ⟨g', hg', hs⟩ := liftS_some h0
    rw [hs, liftO_state hg']
  rw [hs0] at h
  obtain ⟨ok, s1', h1, h⟩ := bind_some h
  have hs1 := lazySoftOk_state lo _ _ _ _ h1
  rw [hs1] at h
  cases ok with
  | false =>
    simp only [Bool.not_false, if_true] at h
    have h' : some ((Option.none : Option (NextL LS)), s) = some (Option.none, s1) := h
    cases h'; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨l, s2, _, h⟩ := bind_some h
    obtain ⟨o, s3, _, h⟩ := bind_some h
    obtain ⟨sx, s4, _, h⟩ := bind_some h
    by_cases hd : sx.g.drop = true
    · rw [if_pos hd] at h
      obtain ⟨⟨ned, ops⟩, s6, _, h⟩ := bind_some h
      obtain ⟨u2, s7, _, h⟩ := bind_some h
      have h' : some (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS), s7) = some (Option.none, s1) := h
      cases h'
    · rw [if_neg hd] at h
      obtain ⟨u, s5, _, h⟩ := bind_some h
      obtain ⟨⟨ned, ops⟩, s6, _, h⟩ := bind_some h
      obtain ⟨u2, s7, _, h⟩ := bind_some h
      have h' : some (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS), s7) = some (Option.none, s1) := h
      cases h'

/-! ## 1. Moves that do what the cut of one noun does -/

/-- A need without `%lax` is filled the same in every form. -/
theorem fillNeed_noLax (f f' : Form) : ∀ (n : Need) (v : Noun) (m : Regs), noLax n = true →
    fillNeed f n v m = fillNeed f' n v m
  | Need.none, _, _, _ => by simp [fillNeed]
  | Need.this _, _, _, _ => by simp [fillNeed]
  | Need.pair p q, Noun.cell a b, m, h => by
    have h' : noLax p = true ∧ noLax q = true := by simpa [noLax] using h
    simp only [fillNeed]
    rw [fillNeed_noLax f f' p a m h'.1]
    cases fillNeed f' p a m with
    | none => rfl
    | some m1 => exact fillNeed_noLax f f' q b m1 h'.2
  | Need.pair _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.both r hh t, Noun.cell a b, m, h => by
    have h' : noLax hh = true ∧ noLax t = true := by simpa [noLax] using h
    simp only [fillNeed]
    rw [fillNeed_noLax f f' hh a _ h'.1]
    cases fillNeed f' hh a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rfl
    | some m1 => exact fillNeed_noLax f f' t b m1 h'.2
  | Need.both _ _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.lax _ _ _ _, _, _, h => by simp [noLax] at h

/-- **A need without `%lax` that a store holds for a noun, filled whole on any store**: its registers get what
the store has. -/
theorem fill_holds {n : Need} {v : Noun} {m3 m : Regs} (hnl : noLax n = true) (hh : Holds n v m3)
    (hnd : (flattenNeed n).Nodup) :
    ∃ a, fillNeed whole n v m = some a ∧ ∀ x ∈ flattenNeed n, HoonMap.get a x = HoonMap.get m3 x := by
  have hs := fillNeed_isSome whole n v m
  rw [Holds.fits n v m3 hh] at hs
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨a, ea, ?_⟩
  rw [fillNeed_noLax whole (formOf m3) n v m hnl] at ea
  exact holds_form n v m3 m a hh hnd ea

/-- A try on a noun that fits its need does not fail. -/
theorem tryFails_fits {node : Nat} {v : Noun} {n : Need} (h : fits n v = true) : tryFails (node, v, n) = false := by
  unfold tryFails
  have hs := fillNeed_isSome whole n v (HoonMap.empty : Regs)
  rw [h] at hs
  show (fillNeed whole n v HoonMap.empty).isNone = false
  cases e : fillNeed whole n v (HoonMap.empty : Regs) with
  | none => rw [e] at hs; cases hs
  | some _ => rfl

theorem fillOwnC_one_in (cal : List Nat) (r : Nat) (v : Noun) (m : Regs) (hr : r ∈ cal) :
    fillOwnC cal [(r, v)] m = HoonMap.put m r (some v) := by
  show (if cal.contains r then HoonMap.put m r (some v) else m) = _
  rw [if_pos (List.contains_iff_mem.2 hr)]

theorem fillTries_one (t : Nat × Noun × Need) (m : Regs) : fillTries [t] m = tryStep t m := rfl

/-- **The cut of a noun for a need without `%lax` that a store holds for the noun.**  The cut is there, none of
its tries fails, and on any store it leaves in every register of the need that is one of the callee's (`cal`)
what the store has there. -/
theorem softCut_holds (cal : List Nat) (sur : NeedOrd) (k : Sock) : ∀ (t : Need) (v : Noun) (node pre : Nat)
    (m3 : Regs), noLax t = true → Holds t v m3 → (flattenNeed t).Nodup →
    ∃ c, softCut sur k t v node pre = some c ∧ (∀ tr ∈ c.tries, tryFails tr = false) ∧
      ∀ m x, x ∈ flattenNeed t → x ∈ cal →
        HoonMap.get (fillTries c.tries (fillOwnC cal c.own m)) x = HoonMap.get m3 x
  | Need.none, v, node, pre, m3, _, _, _ =>
    ⟨⟨[], []⟩, by simp [softCut], fun _ h => (by cases h), fun _ x hx _ => (by simp [flattenNeed] at hx)⟩
  | Need.lax _ _ _ _, _, _, _, _, h, _, _ => by simp [noLax] at h
  | Need.this r, v, node, pre, m3, _, hh, _ => by
    refine ⟨⟨[(r, v)], []⟩, by simp [softCut], fun _ h => (by cases h), fun m x hx hc => ?_⟩
    have hx' : x = r := by simpa [flattenNeed] using hx
    subst hx'
    show HoonMap.get (fillOwnC cal [(x, v)] m) x = _
    rw [fillOwnC_one_in cal x v m hc, HoonMap.get_put, if_pos rfl]
    exact hh.symm
  | Need.pair hd tl, v, node, pre, m3, hnl, hh, hnd => by
    have hnl' : noLax hd = true ∧ noLax tl = true := by simpa [noLax] using hnl
    cases v with
    | atom j => exact hh.elim
    | cell a b =>
      obtain ⟨h1, h2⟩ : Holds hd a m3 ∧ Holds tl b m3 := hh
      have hnd' : (flattenNeed hd ++ flattenNeed tl).Nodup := hnd
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
      obtain ⟨x, hx, fx, vx⟩ := softCut_holds cal sur k hd a
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 m3
        hnl'.1 h1 n1
      obtain ⟨y, hy, fy, vy⟩ := softCut_holds cal sur k tl b
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 m3
        hnl'.2 h2 n2
      refine ⟨⟨x.own ++ y.own, x.tries ++ y.tries⟩, ?_, ?_, ?_⟩
      · unfold softCut
        simp only [hx, hy, Option.bind_some, Option.map_some]
      · intro tr htr
        rcases List.mem_append.1 htr with h | h
        · exact fx tr h
        · exact fy tr h
      · intro m z hz hc
        have rx := softCut_regs sur k hd a _ _ x hx
        have ry := softCut_regs sur k tl b _ _ y hy
        have oy : Loc (fun z => z ∈ flattenNeed tl) (fillOwnC cal y.own) :=
          (fillOwnC_loc cal y.own).mono (fun z ⟨w, hw, e⟩ => by rw [← e]; exact ry.1 w hw)
        have ty : Loc (fun z => z ∈ flattenNeed tl) (fillTries y.tries) :=
          (fillTries_loc y.tries).mono (fun z ⟨w, hw, e⟩ => ry.2 w hw z e)
        have tx : Loc (fun z => z ∈ flattenNeed hd) (fillTries x.tries) :=
          (fillTries_loc x.tries).mono (fun z ⟨w, hw, e⟩ => rx.2 w hw z e)
        have hap : ∀ z, z ∈ flattenNeed tl → ¬ z ∈ flattenNeed hd := fun z h2 h1 => n3 z h1 z h2 rfl
        have a1 : ∀ w, HoonMap.get (fillTries x.tries (fillOwnC cal y.own (fillOwnC cal x.own m))) w =
            HoonMap.get (fillOwnC cal y.own (fillTries x.tries (fillOwnC cal x.own m))) w :=
          fun w => Loc.swap oy tx hap _ w
        have E : HoonMap.get (fillTries (x.tries ++ y.tries) (fillOwnC cal (x.own ++ y.own) m)) z =
            HoonMap.get (fillTries y.tries (fillOwnC cal y.own (fillTries x.tries (fillOwnC cal x.own m)))) z := by
          rw [fillTries_append, fillOwnC_append]
          exact Loc.ctx ty a1 z
        show HoonMap.get (fillTries (x.tries ++ y.tries) (fillOwnC cal (x.own ++ y.own) m)) z = _
        rw [E]
        have hz' : z ∈ flattenNeed hd ∨ z ∈ flattenNeed tl := List.mem_append.1 hz
        rcases hz' with hz' | hz'
        · rw [(oy.comp ty).out _ z (fun h => hap z h hz')]
          exact vx m z hz' hc
        · exact vy _ z hz' hc
  | Need.both r hd tl, v, node, pre, m3, hnl, hh, hnd => by
    have hnl' : noLax hd = true ∧ noLax tl = true := by simpa [noLax] using hnl
    have hnd0 : (r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.1 hnd0
    cases v with
    | atom j => exact hh.elim
    | cell a b =>
      obtain ⟨h0, h1, h2⟩ : HoonMap.get m3 r = some (some (Noun.cell a b)) ∧ Holds hd a m3 ∧ Holds tl b m3 := hh
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
      obtain ⟨x, hx, fx, vx⟩ := softCut_holds cal sur k hd a
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 m3
        hnl'.1 h1 n1
      obtain ⟨y, hy, fy, vy⟩ := softCut_holds cal sur k tl b
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 m3
        hnl'.2 h2 n2
      refine ⟨⟨(r, Noun.cell a b) :: (x.own ++ y.own), x.tries ++ y.tries⟩, ?_, ?_, ?_⟩
      · unfold softCut
        simp only [hx, hy, Option.bind_some, Option.map_some]
      · intro tr htr
        rcases List.mem_append.1 htr with h | h
        · exact fx tr h
        · exact fy tr h
      · intro m z hz hc
        have rx := softCut_regs sur k hd a _ _ x hx
        have ry := softCut_regs sur k tl b _ _ y hy
        have ox : Loc (fun z => z ∈ flattenNeed hd) (fillOwnC cal x.own) :=
          (fillOwnC_loc cal x.own).mono (fun z ⟨w, hw, e⟩ => by rw [← e]; exact rx.1 w hw)
        have oy : Loc (fun z => z ∈ flattenNeed tl) (fillOwnC cal y.own) :=
          (fillOwnC_loc cal y.own).mono (fun z ⟨w, hw, e⟩ => by rw [← e]; exact ry.1 w hw)
        have ty : Loc (fun z => z ∈ flattenNeed tl) (fillTries y.tries) :=
          (fillTries_loc y.tries).mono (fun z ⟨w, hw, e⟩ => ry.2 w hw z e)
        have tx : Loc (fun z => z ∈ flattenNeed hd) (fillTries x.tries) :=
          (fillTries_loc x.tries).mono (fun z ⟨w, hw, e⟩ => rx.2 w hw z e)
        have hap : ∀ z, z ∈ flattenNeed tl → ¬ z ∈ flattenNeed hd := fun z h2 h1 => n3 z h1 z h2 rfl
        obtain ⟨m0, hm0⟩ : ∃ m0 : Regs, m0 = (if cal.contains r then HoonMap.put m r (some (Noun.cell a b)) else m) :=
          ⟨_, rfl⟩
        have a1 : ∀ w, HoonMap.get (fillTries x.tries (fillOwnC cal y.own (fillOwnC cal x.own m0))) w =
            HoonMap.get (fillOwnC cal y.own (fillTries x.tries (fillOwnC cal x.own m0))) w :=
          fun w => Loc.swap oy tx hap _ w
        have E : HoonMap.get (fillTries (x.tries ++ y.tries)
              (fillOwnC cal ((r, Noun.cell a b) :: (x.own ++ y.own)) m)) z =
            HoonMap.get (fillTries y.tries (fillOwnC cal y.own (fillTries x.tries (fillOwnC cal x.own m0)))) z := by
          rw [fillTries_append, fillOwnC_cons, fillOwnC_append, ← hm0]
          exact Loc.ctx ty a1 z
        show HoonMap.get (fillTries (x.tries ++ y.tries)
          (fillOwnC cal ((r, Noun.cell a b) :: (x.own ++ y.own)) m)) z = _
        rw [E]
        have hz' : z = r ∨ z ∈ flattenNeed hd ++ flattenNeed tl := List.mem_cons.1 hz
        rcases hz' with hz' | hz'
        · subst hz'
          have nh : ¬ z ∈ flattenNeed hd := fun h => hr (List.mem_append_left _ h)
          have nt : ¬ z ∈ flattenNeed tl := fun h => hr (List.mem_append_right _ h)
          rw [(oy.comp ty).out _ z nt, (ox.comp tx).out _ z nh, hm0, if_pos (List.contains_iff_mem.2 hc),
            HoonMap.get_put, if_pos rfl]
          exact h0.symm
        · rcases List.mem_append.1 hz' with hz' | hz'
          · rw [(oy.comp ty).out _ z (fun h => hap z h hz')]
            exact vx m0 z hz' hc
          · exact vy _ z hz' hc

/-- **Moves for one entry.**  The ops `K` are moves from registers of `l` into registers of `t`, and on a store
where `l` holds the noun `v` they leave `t` holding it.  The need `t` holds no `%lax`, its registers below `N` are
the callee's, and the cut of the entry's noun `T0` is the cut of `v` for `t`.  Then `K` does what the cut of `T0`
does. -/
theorem movesCut_one {N : Nat} {l t : Need} {K : List Pole} {v : Noun} {ml : Regs} {cal : List Nat}
    {sur : NeedOrd} {k : Sock} {T0 : Taken} {node pre : Nat}
    (hl : ∀ p ∈ K, LopIn (flattenNeed l) (flattenNeed t) p)
    (hK : ∀ m, Holds l v m → ∃ m3, lopS K m = some m3 ∧ Holds t v m3)
    (hh : Holds l v ml) (hnd : (flattenNeed t).Nodup) (hnl : noLax t = true)
    (hcal : ∀ x ∈ flattenNeed t, x < N → x ∈ cal) (hap : ∀ x ∈ flattenNeed l, x ∉ flattenNeed t)
    (hcut : CutR cal (cutOne sur k T0) (cutOne sur k ⟨v, t, [], node, pre⟩)) :
    MovesCut N (Pin l ml) cal sur k K [T0] := by
  obtain ⟨m30, _, hh30⟩ := hK ml hh
  obtain ⟨c, hc, hf, _⟩ := softCut_holds cal sur k t v node pre m30 hnl hh30 hnd
  have e1 : cutOne sur k ⟨v, t, [], node, pre⟩ = some c := by
    unfold cutOne
    simpa using hc
  rw [e1] at hcut
  cases e0 : cutOne sur k T0 with
  | none => rw [e0] at hcut; exact hcut.elim
  | some c0 =>
    rw [e0] at hcut
    obtain ⟨ht, ho⟩ := hcut
    refine ⟨⟨c0.own ++ [], c0.tries ++ []⟩, by rw [cutAll_one, e0]; rfl, ?_, ?_⟩
    · intro tr htr
      have htr' : tr ∈ c0.tries ++ [] := htr
      rw [List.append_nil, ← ht] at htr'
      exact hf tr htr'
    · intro m m' hA hp
      have hm' : Holds l v m' := Holds.congr l v ml m' hp hh
      obtain ⟨m3', e3, hh3⟩ := hK m' hm'
      have fr := (lopS_frame (Holds.defd l v m' hm') hl e3).2.2
      refine ⟨m3', e3, ?_, fun x hx => by rw [fr x (hap x hx)]; exact hp x hx⟩
      intro x hx
      show HoonMap.get m3' x = HoonMap.get (fillTries (c0.tries ++ []) (fillOwnC cal (c0.own ++ []) m)) x
      rw [List.append_nil, List.append_nil, ← ht, fillOwnC_ownC cal c0.own, ← ho, ← fillOwnC_ownC cal c.own]
      by_cases hxt : x ∈ flattenNeed t
      · obtain ⟨c', hc', _, hv'⟩ := softCut_holds cal sur k t v node pre m3' hnl hh3 hnd
        rw [hc] at hc'
        cases hc'
        exact (hv' m x hxt (hcal x hxt hx)).symm
      · have rc := softCut_regs sur k t v node pre c hc
        have o := (fillOwnC_loc cal c.own).out m x (fun ⟨y, hy, e⟩ => hxt (by rw [← e]; exact rc.1 y hy))
        have tt := (fillTries_loc c.tries).out (fillOwnC cal c.own m) x (fun ⟨tr, htr, hr⟩ => hxt (rc.2 tr htr x hr))
        rw [fr x hxt, tt, o]
        exact hA x hx

/-! ## 2. The gate at an entry at a soft label -/

/-- A well formed state with a soft label retired is well formed. -/
theorem StOK.retire {s : GenSf TM} (h : StOK s) (l : Nat) :
    StOK (⟨s.g, s.soft, HoonMap.del s.sofp l⟩ : GenSf TM) := by
  have hg : ∀ {x : Nat} {p : SoftPart}, HoonMap.get (HoonMap.del s.sofp l) x = some p →
      HoonMap.get s.sofp x = some p := by
    intro x p hx
    rw [HoonMap.get_del] at hx
    split at hx
    · cases hx
    · exact hx
  exact ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, fun x p hp => h.sofp x p (hg hp), h.tagl,
    h.dom.mono (Nat.le_refl _) (fun x b' hb' => Or.inl ⟨b', hb', rfl, id⟩) (fun o c hc => ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun o ho => ho)
      (fun l sp hl => ⟨l, sp, hg hl, rfl⟩) (h.dom.nodes.del l) h.dom.shape,
    ⟨h.soft.key, h.soft.out, h.soft.regs, h.soft.req, fun x p hp => h.soft.lab x p (hg hp), h.soft.epi⟩, h.zero⟩

/-- What the gate of `+lerf` may assume at an entry at the soft label `x`, whose record is `sp` and whose call is
`c`: a well formed state; the registers of `l` at or above `N` and in the state; those of the entry below `N`,
none twice, none a proxy; and the entry's need is a piece of the callee's need, with no `%lax`. -/
structure GPreS (N : Nat) (l : Need) (s : GenSf TM) (x : Nat) (sur : Sure LS) (sp : SoftPart) (c : SoftCall) :
    Prop where
  ok : StOK s
  hN : N ≤ s.g.re
  lreg : ∀ y ∈ flattenNeed l, N ≤ y ∧ y < s.g.re
  sreg : ∀ y ∈ flattenNeed sur.ned, y < N ∧ HoonMap.get s.g.cond y = none
  nodup : (flattenNeed sur.ned).Nodup
  lab : HoonMap.get s.sofp x = some sp
  call : HoonMap.get s.soft sp.o = some c
  nolax : noLax sur.ned = true
  /-- (since 2026-12-23, track W: `MPre.lnc`) the registers of `l` are no proxies -/
  lnc : ∀ y ∈ flattenNeed l, HoonMap.get s.g.cond y = none
  /-- (run 47, for the field `once` of `BlkShape`) no block defines a register of the entry's need -/
  snd : ∀ y ∈ flattenNeed sur.ned, NoDB s.g y

/-- **The law of the gate of `+lerf` at an entry at a soft label** (Hoon lines 4912 to 4924), with the registers
of the ops (thirty-fourth run, for (BOND-POS)): each is a register of the entry or at or above `N`.  The state takes a
step that changes the block of the bond of the call only, the label is retired, and the block of the bond has ops
in front of its body that do what the cut of the entry's noun does (`MovesCut`), for every noun that `l` holds.

Since the thirty-seventh run, for (FAM-HOME): the ops are moves from registers of `l` and constants, into the
registers `T` of the looked need; a register of `T` is none of `l`, and is one of the entry's need or NEW (a look
into a `%none` leaf gives a register and no op, `lookPath`) and no proxy; a new proxy stands for a register of
`l`; the old proxies and `bo-gen` are the same. -/
theorem lerfGate_softF {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c) :
    Step s.g s'.g (· = sp.o) (fun tag => HoonMap.get s.g.tags sp.o = some tag) ∧ StOK s' ∧
    s'.soft = s.soft ∧ s'.sofp = HoonMap.del s.sofp x ∧
    DefsG s.g s'.g (fun y => y ∈ flattenNeed sur.ned) ∧
    ∃ K, (∀ b, HoonMap.get (unpM s.g) sp.o = some b →
        HoonMap.get (unpM s'.g) sp.o = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
      (∀ v ml, Holds l v ml → MovesCut N (Pin l ml) (List.range N) c.sur c.b.less K
        [⟨v, sur.ned, HoonSet.toList sur.lok, sp.node, sp.pre⟩]) ∧
      (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y ∈ flattenNeed sur.ned ∨ N ≤ y) ∧
      ∃ T : List Nat, (∀ p ∈ K, LopIn (flattenNeed l) T p) ∧
        (∀ y ∈ T, y ∉ flattenNeed l ∧
          (y ∈ flattenNeed sur.ned ∨ (s.g.re ≤ y ∧ HoonMap.get s'.g.cond y = none))) ∧
        (∀ k d, HoonMap.get s'.g.cond k = some d →
          HoonMap.get s.g.cond k = some d ∨ (s.g.re ≤ k ∧ d.1 ∈ flattenNeed l)) ∧
        (∀ r, r < s.g.re → HoonMap.get s'.g.cond r = HoonMap.get s.g.cond r) ∧ s'.g.bo = s.g.bo := by
  unfold lerfGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp x, s) = some (sof, s1) := h0
  rw [pre.lab] at h0'
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  obtain ⟨hlook, hs2⟩ := softLookA_some hl
  rw [hs2] at h
  obtain ⟨⟨t, lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  have hok := pre.ok
  have hN := pre.hN
  have hd := hok.nodrop
  obtain ⟨hg1, hre1, hnd', hreg', _, _, _⟩ := sureRequireLook_sem sur s.g g1 t lop h3' pre.nodup
    (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hb1 : g1.bo = s.g.bo := by rw [hg1]
  have hU1 : unpM g1 = unpM s.g := by rw [hg1]; rfl
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have st1 : Step s.g g1 (· = sp.o) (fun tag => HoonMap.get s.g.tags sp.o = some tag) := by
    rw [hg1]; exact step_reN s.g hd _ hre1 _ _
  have ok1S : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [hg1]; exact StOK_prep hok (Prep.re s.g _ hre1) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hcalreg : ∀ r ∈ flattenNeed c.ned, r < s.g.re := (hok.soft.regs sp.o c pre.call).1
  have hspo : sp.o < s.g.bo := hok.key_lt pre.call
  have htreg : ∀ y ∈ flattenNeed t, y < g1.re ∧ HoonMap.get g1.cond y = none ∧ y ∉ flattenNeed l := by
    intro y hy
    rcases hreg' y hy with h1 | h1
    · have := pre.sreg y h1
      exact ⟨by omega, by rw [hc1]; exact this.2, fun hl => by have := (pre.lreg y hl).1; omega⟩
    · exact ⟨h1.2, by rw [hc1]; exact cond_none_of_ge hok h1.1,
        fun hl => by have := (pre.lreg y hl).2; omega⟩
  by_cases hne : t = Need.none
  · rw [if_pos hne] at h
    subst hne
    have hlop := sureRequireLook_none sur s.g g1 lop h3'
    subst hlop
    have hs' := softEnd_some h
    subst hs'
    refine ⟨st1, ok1S.retire x, rfl, rfl, (fun y _ _ hy => (by rw [hg1]; exact hy : NoDB g1 y)), [],
      fun b hb => ?_, fun v ml hh => ?_, (fun p hp => by cases hp), [], (fun p hp => by cases hp),
      (fun y hy => by cases hy),
      fun k d hk => Or.inl (by have hk' : HoonMap.get g1.cond k = some d := hk; rw [hc1] at hk'; exact hk'),
      fun r _ => (by rw [hc1] : HoonMap.get g1.cond r = HoonMap.get s.g.cond r), hb1⟩
    · show HoonMap.get (unpM g1) sp.o = _
      rw [hU1, hb]
      rfl
    · have hcut := sureRequireLook_cut (List.range N) c.sur c.b.less sur s.g g1 Need.none h3'
        (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hN) sp
        hlook v
      exact movesCut_one (t := Need.none) (fun p hp => by cases hp) (fun m _ => ⟨m, rfl, Holds.none v m⟩) hh
        List.nodup_nil rfl (fun y hy => by cases hy) (fun y _ hy => by cases hy) hcut.1
  · rw [if_neg hne] at h
    by_cases hlop : lop = []
    · subst hlop
      rw [if_neg (by simp)] at h
      obtain ⟨K, s4, hm, h⟩ := bind_some h
      obtain ⟨g2, hm', rfl⟩ := liftS_some hm
      obtain ⟨u2, s5, ha, h⟩ := bind_some h
      obtain ⟨g3, ha', rfl⟩ := liftS_some ha
      have hs' := softEnd_some h
      subst hs'
      have ok1 : GOK g1 := ok1S.gok
      have M := meetMoves_sem sp.o l t g1 g2 K hm' hd1 (fun k e hk => (ok1.cond_lt hk).1)
        (fun y hy => Nat.lt_of_lt_of_le (pre.lreg y hy).2 hre1) (fun y hy => (htreg y hy).1) hnd'
        (fun y hy hy' => (htreg y hy').2.2 hy)
      have hcn : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g1.cond k = some e ∨
          (g1.re ≤ k ∧ k < g2.re ∧ e.1 < g2.re ∧ HoonMap.get s.g.tags sp.o = some e.2) :=
        fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨a, b, c', d⟩ =>
          Or.inr ⟨a, b, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (pre.lreg _ c').2 hre1) M.re_le,
            by rw [← ht1]; exact d⟩)
      have hKc : OpsCel K := OpsCel.of_noSplit (meetMoves_cel sp.o l t g1 g2 K hm').1
      have hKp : NoPx g2.cond (opDsts K) := fun d hd => by
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        have hdt := (meetMoves_cel sp.o l t g1 g2 K hm').2 p hp d hpd
        rw [M.cond_old d (htreg d hdt).1]; exact (htreg d hdt).2.1
      obtain ⟨st, hc3, hr3, hu⟩ := leaf_ops (Tg := fun tag => HoonMap.get s.g.tags sp.o = some tag) ok1
        (by rw [hb1]; exact hspo) M.rest M.re_le M.cond_old hcn ha' M.kregs
        (fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨_, _, c', _⟩ => Or.inr (by
          rw [M.cond_old _ (Nat.lt_of_lt_of_le (pre.lreg _ c').2 hre1), hc1]; exact pre.lnc _ c')))
        hKc hKp (meetMoves_once sp.o l t g1 g2 K hm' hnd')
        (fun r hr o b hb => by
          have eb : g1.blocks = s.g.blocks := by rw [hg1]
          rw [eb] at hb
          rcases hreg' r (meetMoves_dst hm' r hr) with h1 | h1
          · exact (pre.snd r h1).fresh (pre.sreg r h1).2 o b hb
          · exact hok.gok.fresh_ge h1.1 o b hb)
      have ok2S : StOK (⟨g2, s.soft, s.sofp⟩ : GenSf TM) :=
        (step_cond (Tg := fun tag => HoonMap.get s.g.tags sp.o = some tag) ok1 M.rest M.re_le M.cond_old hcn
          (fun _ => False)
          (fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨_, _, c', _⟩ => Or.inr (by
          rw [M.cond_old _ (Nat.lt_of_lt_of_le (pre.lreg _ c').2 hre1), hc1]; exact pre.lnc _ c')))).okS ⟨g1, s.soft, s.sofp⟩ rfl ok1S (fun _ _ hf => hf.elim)
      have hd2 : g2.drop = false := ok2S.nodrop
      have ok3S : StOK (⟨g3, s.soft, s.sofp⟩ : GenSf TM) :=
        StOK_prep ok2S (prep_addOps g2 g3 sp.o K hd2 ha') (fun o p hp y hy => by
          by_cases ho : o = sp.o
          · rw [if_pos ho] at hp; rw [hr3]; exact M.kregs p hp y hy
          · rw [if_neg ho] at hp; cases hp)
          (NoPl.of_bond ok2S (fun x hx => by
            by_cases ho : x = sp.o
            · rw [ho]; show (HoonMap.get s.soft sp.o).isSome = true
              rw [pre.call]; rfl
            · exact absurd (if_neg ho) hx) (fun o _ _ q hq => by
            by_cases ho : o = sp.o
            · rw [if_pos ho] at hq
              have hL := (M.sem (unproxy g2.cond)
                (fun y hy => unproxy_fix (by rw [M.cond_old y (htreg y hy).1]; exact (htreg y hy).2.1))
                (fun k e _ he => by show unproxy g2.cond k = e.1; unfold unproxy; rw [he])).1 _
                (List.mem_map.2 ⟨q, hq, rfl⟩)
              rw [← pureOp_ren (unproxy g2.cond)]
              generalize renPole (unproxy g2.cond) q = q' at hL
              cases q' <;> first | rfl | exact hL.elim
            · rw [if_neg ho] at hq; cases hq))
      have D := M.sem (unproxy g2.cond)
        (fun y hy => unproxy_fix (by rw [M.cond_old y (htreg y hy).1]; exact (htreg y hy).2.1))
        (fun k e _ he => by show unproxy g2.cond k = e.1; unfold unproxy; rw [he])
      have DL : DefsG g1 g3 (fun y => y ∈ flattenNeed t) :=
        leaf_dfs ok1 M.rest M.re_le M.cond_old ha' _ (fun p hp d hd => Or.inr
          ((D.1 _ (List.mem_map_of_mem hp)).dst (by
            have e : Opt.aliasDst (renPole (unproxy g2.cond) p) = (Opt.aliasDst p).map (unproxy g2.cond) := by
              cases p <;> rfl
            rw [e, hd]; rfl)))
      have DG : DefsG s.g g3 (fun y => y ∈ flattenNeed sur.ned) := fun y hy hn hN =>
        DL y (Nat.lt_of_lt_of_le hy hre1) (fun ht => (hreg' y ht).elim hn (fun h' => by omega))
          (by rw [hg1]; exact hN)
      refine ⟨st1.trans st (fun _ _ hx => hx), ok3S.retire x, rfl, rfl, DG, K.map (renPole (unproxy g2.cond)),
        fun b hb => hu b (by rw [hU1]; exact hb), fun v ml hh => ?_, fun p hp y hy => ?_, flattenNeed t,
        fun p hp => D.1 p hp, fun y hy => ?_, fun k d hk => ?_, fun r hr => ?_, ?_⟩
      · have hcut := sureRequireLook_cut (List.range N) c.sur c.b.less sur s.g g1 t h3'
          (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hN) sp hlook v
        exact movesCut_one D.1 (fun m hm => D.2.2 v m hm) hh hnd' (by rw [hcut.2]; exact pre.nolax)
          (fun y _ hn => List.mem_range.2 hn) (fun y hy hy' => (htreg y hy').2.2 hy) hcut.1
      · rcases (D.1 p hp).regs y hy with h1 | h1
        · exact Or.inr (pre.lreg y h1).1
        · rcases hreg' y h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Nat.le_trans hN h2.1)
      · refine ⟨(htreg y hy).2.2, ?_⟩
        rcases hreg' y hy with h2 | h2
        · exact Or.inl h2
        · refine Or.inr ⟨h2.1, ?_⟩
          show HoonMap.get g3.cond y = none
          rw [hc3, M.cond_old y (htreg y hy).1]
          exact (htreg y hy).2.1
      · have hk' : HoonMap.get g2.cond k = some d := by rw [← hc3]; exact hk
        rcases M.cond_new k d hk' with h1 | ⟨a, _, c', _⟩
        · exact Or.inl (by rw [← hc1]; exact h1)
        · exact Or.inr ⟨Nat.le_trans hre1 a, c'⟩
      · show HoonMap.get g3.cond r = HoonMap.get s.g.cond r
        rw [hc3, M.cond_old r (Nat.lt_of_lt_of_le hr hre1), hc1]
      · show g3.bo = s.g.bo
        rw [(stepU_addOps ha' ok2S.gok M.kregs (fun _ => True)).2.2.2.1, M.rest]
        exact hb1
    · rw [if_pos hlop] at h
      cases h

/-- **The law of the gate of `+lerf` at an entry at a soft label**, with the registers of the ops (thirty-fourth
run, for (BOND-POS)): `lerfGate_softF` without the clauses of (FAM-HOME). -/
theorem lerfGate_softR {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c) :
    Step s.g s'.g (· = sp.o) (fun tag => HoonMap.get s.g.tags sp.o = some tag) ∧ StOK s' ∧
    s'.soft = s.soft ∧ s'.sofp = HoonMap.del s.sofp x ∧
    DefsG s.g s'.g (fun y => y ∈ flattenNeed sur.ned) ∧
    ∃ K, (∀ b, HoonMap.get (unpM s.g) sp.o = some b →
        HoonMap.get (unpM s'.g) sp.o = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
      (∀ v ml, Holds l v ml → MovesCut N (Pin l ml) (List.range N) c.sur c.b.less K
        [⟨v, sur.ned, HoonSet.toList sur.lok, sp.node, sp.pre⟩]) ∧
      ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y ∈ flattenNeed sur.ned ∨ N ≤ y := by
  obtain ⟨a, b, c1, d, e, K, f, g, i, _⟩ := lerfGate_softF h pre
  exact ⟨a, b, c1, d, e, K, f, g, i⟩

/-- **The law of the gate of `+lerf` at an entry at a soft label** (Hoon lines 4912 to 4924): `lerfGate_softR`
without the registers of the ops. -/
theorem lerfGate_soft {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c) :
    Step s.g s'.g (· = sp.o) (fun tag => HoonMap.get s.g.tags sp.o = some tag) ∧ StOK s' ∧
    s'.soft = s.soft ∧ s'.sofp = HoonMap.del s.sofp x ∧
    DefsG s.g s'.g (fun y => y ∈ flattenNeed sur.ned) ∧
    ∃ K, (∀ b, HoonMap.get (unpM s.g) sp.o = some b →
        HoonMap.get (unpM s'.g) sp.o = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
      ∀ v ml, Holds l v ml → MovesCut N (Pin l ml) (List.range N) c.sur c.b.less K
        [⟨v, sur.ned, HoonSet.toList sur.lok, sp.node, sp.pre⟩] := by
  obtain ⟨a1, a2, a3, a4, a5, K, a6, a7, _⟩ := lerfGate_softR h pre
  exact ⟨a1, a2, a3, a4, a5, K, a6, a7⟩

/-! ## 3. The walk over the entries -/

/-- The nouns that the entries of a list at the soft labels of the call `j` take apart, for the noun `v`. -/
def softG (s : GenSf TM) (j : Nat) (v : Noun) : List (LazyEnt LS) → List Taken
  | [] => []
  | e :: rest =>
    match HoonMap.get s.sofp e.o with
    | some p =>
      if p.o = j then ⟨v, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ :: softG s j v rest
      else softG s j v rest
    | Option.none => softG s j v rest

theorem softG_cons_none {s : GenSf TM} {e : LazyEnt LS} (hp : HoonMap.get s.sofp e.o = none) (j : Nat) (v : Noun)
    (rest : List (LazyEnt LS)) : softG s j v (e :: rest) = softG s j v rest := by
  simp only [softG, hp]

theorem softG_cons_some {s : GenSf TM} {e : LazyEnt LS} {p : SoftPart} (hp : HoonMap.get s.sofp e.o = some p)
    (j : Nat) (v : Noun) (rest : List (LazyEnt LS)) :
    softG s j v (e :: rest) =
      if p.o = j then ⟨v, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ :: softG s j v rest
      else softG s j v rest := by
  simp only [softG, hp]

theorem softG_append (s : GenSf TM) (j : Nat) (v : Noun) : ∀ (A B : List (LazyEnt LS)),
    softG s j v (A ++ B) = softG s j v A ++ softG s j v B
  | [], _ => rfl
  | e :: A, B => by
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [List.cons_append, softG_cons_none hp, softG_cons_none hp, softG_append s j v A B]
    | some p =>
      rw [List.cons_append, softG_cons_some hp, softG_cons_some hp, softG_append s j v A B]
      split <;> rfl

theorem softG_congr {s s' : GenSf TM} (j : Nat) (v : Noun) : ∀ (ents : List (LazyEnt LS)),
    (∀ e ∈ ents, HoonMap.get s'.sofp e.o = HoonMap.get s.sofp e.o) → softG s' j v ents = softG s j v ents
  | [], _ => rfl
  | e :: rest, h => by
    have ih := softG_congr (s := s) (s' := s') j v rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he := h e (List.mem_cons_self ..)
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [softG_cons_none hp, softG_cons_none (he.trans hp), ih]
    | some p => rw [softG_cons_some hp, softG_cons_some (he.trans hp), ih]

/-- A register of the nouns of `softG` is a register of an entry at a soft label of the call. -/
theorem softG_treg {s : GenSf TM} {j : Nat} {v : Noun} : ∀ {ents : List (LazyEnt LS)} {x : Nat},
    TReg (softG s j v ents) x →
      ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = j ∧ x ∈ flattenNeed e.sure.ned
  | [], _, ⟨_, ht, _⟩ => by cases ht
  | e :: rest, x, h => by
    cases hp : HoonMap.get s.sofp e.o with
    | none =>
      rw [softG_cons_none hp] at h
      obtain ⟨e', he', r⟩ := softG_treg h
      exact ⟨e', List.mem_cons_of_mem _ he', r⟩
    | some p =>
      rw [softG_cons_some hp] at h
      by_cases hj : p.o = j
      · rw [if_pos hj] at h
        obtain ⟨t, ht, hx⟩ := h
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨e, List.mem_cons_self .., p, hp, hj, hx⟩
        · obtain ⟨e', he', r⟩ := softG_treg ⟨t, ht, hx⟩
          exact ⟨e', List.mem_cons_of_mem _ he', r⟩
      · rw [if_neg hj] at h
        obtain ⟨e', he', r⟩ := softG_treg h
        exact ⟨e', List.mem_cons_of_mem _ he', r⟩

/-- **The requests of the entries of a need at the labels of the call `j`** are the nouns of `softG`, when no
entry at a soft label has a `%lax` in its need. -/
theorem pend_entries (s : GenSf TM) (j : Nat) (v : Noun) (f : Form) : ∀ (ents : List (LazyEnt LS)),
    (∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true) →
    pend s (ents.map fun e => (⟨e.o, e.sure, v, f⟩ : Req)) j = some (softG s j v ents)
  | [], _ => rfl
  | e :: rest, h => by
    have ih := pend_entries s j v f rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hsplit : (e :: rest).map (fun e => (⟨e.o, e.sure, v, f⟩ : Req)) =
        [(⟨e.o, e.sure, v, f⟩ : Req)] ++ rest.map (fun e => (⟨e.o, e.sure, v, f⟩ : Req)) := rfl
    rw [hsplit, pend_append, ih, pend_one]
    cases hp : HoonMap.get s.sofp e.o with
    | none =>
      have hb : atBond s j (⟨e.o, e.sure, v, f⟩ : Req) = false := by unfold atBond; rw [hp]
      rw [hb, softG_cons_none hp]
      rfl
    | some p =>
      have hq : HoonMap.get s.sofp (⟨e.o, e.sure, v, f⟩ : Req).o = some p := hp
      rw [atBond_at hq, takePend_at hq, softG_cons_some hp, if_pos (h e (List.mem_cons_self ..) p hp)]
      by_cases hj : p.o = j
      · rw [if_pos hj]; simp [hj]
      · rw [if_neg hj]; simp [hj]

/-- A request at a block that is no soft label is no request at a label. -/
theorem pend_cons_none {s : GenSf TM} {q : Req} (hq : HoonMap.get s.sofp q.o = none) (L : List Req) (j : Nat) :
    pend s (q :: L) j = pend s L j := by
  have hb : atBond s j q = false := by unfold atBond; rw [hq]
  unfold pend
  rw [List.filter_cons_of_neg (by rw [hb]; simp)]

/-- What the walk of `+lerf` may assume of the entries: they are at different places, each at a block of the
state that is no block of a bond or at a soft label; the gate may run at each; no register is in the needs of two;
and the need of an entry at a soft label is a piece of the callee's need, with no `%lax`. -/
structure WPreS (N : Nat) (l : Need) (s : GenSf TM) (ents : List (LazyEnt LS)) : Prop where
  ok : StOK s
  hN : N ≤ s.g.re
  lreg : ∀ y ∈ flattenNeed l, N ≤ y ∧ y < s.g.re
  keys : (ents.map (fun e => e.o)).Nodup
  ho : ∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e.o < s.g.bo ∧ HoonMap.get s.soft e.o = none
  sreg : ∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, y < N ∧ HoonMap.get s.g.cond y = none
  nodup : ∀ e ∈ ents, (flattenNeed e.sure.ned).Nodup
  lax : ∀ e ∈ ents, laxIn false e.sure.ned = true
  apart : ents.Pairwise (fun a b => ∀ y ∈ flattenNeed a.sure.ned, y ∉ flattenNeed b.sure.ned)
  piece : ∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    noLax e.sure.ned = true
  pl : ∀ e ∈ ents, ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ e.o ∧ c.last ≠ e.o
  /-- (since 2026-12-23, track W: `MPre.lnc`) the registers of `l` are no proxies -/
  lnc : ∀ y ∈ flattenNeed l, HoonMap.get s.g.cond y = none
  /-- (run 47, for the field `once` of `BlkShape`) no block defines a register of the need of an entry -/
  snd : ∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, NoDB s.g y

/-- The blocks that the walk changes: the block of an entry at a block, and the block of the bond of the call of
an entry at a soft label. -/
def WalkT (s : GenSf TM) (ents : List (LazyEnt LS)) (x : Nat) : Prop :=
  ∃ e ∈ ents, (HoonMap.get s.sofp e.o = none ∧ e.o = x) ∨ ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = x

/-- The tags of the blocks that the walk changes. -/
def WalkTg (s : GenSf TM) (ents : List (LazyEnt LS)) (tag : List Nat) : Prop :=
  ∃ e ∈ ents, (HoonMap.get s.sofp e.o = none ∧ HoonMap.get s.g.tags e.o = some tag) ∨
    ∃ p, HoonMap.get s.sofp e.o = some p ∧ HoonMap.get s.g.tags p.o = some tag

/-- **What the walk of `+lerf` over the entries leaves**, from the state `s` to `s'`.  A step that changes the
blocks of `WalkT` only; the soft calls are the same and the labels of the entries are retired; at an entry at a
block the gate's law (`GSem`); and the block of the bond of every open call has ops in front of its body that do
what the cut of the nouns of the entries at its labels does (`MovesCut`). -/
structure LerfW (N : Nat) (l : Need) (s s' : GenSf TM) (ents : List (LazyEnt LS)) : Prop where
  step : Step s.g s'.g (WalkT s ents) (WalkTg s ents)
  ok : StOK s'
  soft : s'.soft = s.soft
  sofp_in : ∀ e ∈ ents, HoonMap.get s'.sofp e.o = none
  sofp_out : ∀ x, (∀ e ∈ ents, e.o ≠ x) → HoonMap.get s'.sofp x = HoonMap.get s.sofp x
  sem : ∀ v ml, Holds l v ml → ∃ F : Nat → Form, ∀ e ∈ ents, HoonMap.get s.sofp e.o = none →
    GSem N l v ml s.g s'.g e.o e.sure (F e.o)
  bond : ∀ j c, HoonMap.get s.soft j = some c → ∃ K,
    (∀ b, HoonMap.get (unpM s.g) j = some b →
      HoonMap.get (unpM s'.g) j = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
    ∀ v ml, Holds l v ml → MovesCut N (Pin l ml) (List.range N) c.sur c.b.less K (softG s j v ents)
  /-- (DEFS), since 2026-12-17: the walk defines new registers and registers of the entries -/
  dfs : DefsG s.g s'.g (fun y => ∃ e ∈ ents, y ∈ flattenNeed e.sure.ned)
  /-- the registers of the ops put in front of the block of a bond (since 2026-12-21, run 34, for (BOND-POS)):
  each is at or above `N` (a register of `l`, a new register) or a register of an entry at a soft label of the
  call -/
  breg : ∀ j c, HoonMap.get s.soft j = some c → ∀ b b', HoonMap.get (unpM s.g) j = some b →
    HoonMap.get (unpM s'.g) j = some b' → ∃ K, b'.body = K ++ b.body ∧
      ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, N ≤ y ∨
        ∃ e ∈ ents, ∃ sp, HoonMap.get s.sofp e.o = some sp ∧ sp.o = j ∧ y ∈ flattenNeed e.sure.ned

theorem WPreS.head {N : Nat} {l : Need} {s : GenSf TM} {e : LazyEnt LS} {rest : List (LazyEnt LS)}
    (pre : WPreS N l s (e :: rest)) : WPreS N l s [e] := by
  have hm : ∀ e' ∈ [e], e' ∈ e :: rest := fun e' he' => by
    rw [List.mem_singleton.1 he']; exact List.mem_cons_self ..
  exact ⟨pre.ok, pre.hN, pre.lreg, by simp, fun e' he' => pre.ho e' (hm e' he'),
    fun e' he' => pre.sreg e' (hm e' he'), fun e' he' => pre.nodup e' (hm e' he'),
    fun e' he' => pre.lax e' (hm e' he'), List.pairwise_singleton _ _, fun e' he' => pre.piece e' (hm e' he'),
    fun e' he' => pre.pl e' (hm e' he'), pre.lnc, fun e' he' => pre.snd e' (hm e' he')⟩

theorem WPreS.tail {N : Nat} {l : Need} {s s1 : GenSf TM} {e : LazyEnt LS} {rest : List (LazyEnt LS)}
    (pre : WPreS N l s (e :: rest)) (w : LerfW N l s s1 [e]) : WPreS N l s1 rest := by
  obtain ⟨hko, hkr⟩ := List.nodup_cons.1 pre.keys
  have hne : ∀ e' ∈ rest, e'.o ≠ e.o := fun e' he' heq => hko (List.mem_map.2 ⟨e', he', heq⟩)
  have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' =>
    w.sofp_out e'.o (fun a ha => by rw [List.mem_singleton.1 ha]; exact (hne e' he').symm)
  have hre := w.step.re_le
  have hbo := w.step.bo_le
  have hN := pre.hN
  exact ⟨w.ok, by omega, fun y hy => ⟨(pre.lreg y hy).1, by have := (pre.lreg y hy).2; omega⟩, hkr,
    fun e' he' hp => by
      have := pre.ho e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp)
      exact ⟨by omega, by rw [w.soft]; exact this.2⟩,
    fun e' he' y hy => by
      have := pre.sreg e' (List.mem_cons_of_mem _ he') y hy
      exact ⟨this.1, by rw [w.step.cond_old y (by omega)]; exact this.2⟩,
    fun e' he' => pre.nodup e' (List.mem_cons_of_mem _ he'),
    fun e' he' => pre.lax e' (List.mem_cons_of_mem _ he'),
    (List.pairwise_cons.1 pre.apart).2,
    fun e' he' p hp c hc => pre.piece e' (List.mem_cons_of_mem _ he') p (by rw [← hsp e' he']; exact hp) c
      (by rw [← w.soft]; exact hc),
    fun e' he' o c hc => pre.pl e' (List.mem_cons_of_mem _ he') o c (by rw [← w.soft]; exact hc),
    fun y hy => by rw [w.step.cond_old y (pre.lreg y hy).2]; exact pre.lnc y hy,
    fun e' he' y hy => w.dfs y (by have := (pre.sreg e' (List.mem_cons_of_mem _ he') y hy).1; omega)
      (fun ⟨a, ha, hin⟩ => by
        rw [List.mem_singleton.1 ha] at hin
        exact (List.pairwise_cons.1 pre.apart).1 e' he' y hin hy)
      (pre.snd e' (List.mem_cons_of_mem _ he') y hy)⟩

/-- **The gate of `+lerf` at one entry**, at a block or at a soft label. -/
theorem lerfW_one {N : Nat} {l : Need} {s s1 : GenSf TM} {e : LazyEnt LS}
    (hg : lerfGateS l e.o e.sure s = some ((), s1)) (pre : WPreS N l s [e]) : LerfW N l s s1 [e] := by
  have hm : e ∈ [e] := List.mem_singleton.2 rfl
  have hok := pre.ok
  cases hp : HoonMap.get s.sofp e.o with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_lerfGate (D := fun x => x = e.o) l e.o e.sure rfl s () s1 hg
      (fun o ho => by rw [ho]; exact hp)
    obtain ⟨hlt, hso⟩ := pre.ho e hm hp
    obtain ⟨st1, S1, D1, _⟩ := lerfGate_law hg0
      ⟨hok.gok, hlt, pre.hN, pre.lreg, pre.sreg e hm, pre.nodup e hm, pre.lax e hm, pre.lnc, pre.snd e hm⟩
    have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
      cases s1 with
      | mk g1 a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        subst e1' e2'; rfl
    have ok1 : StOK s1 := by
      rw [← es]; exact st1.okS s rfl hok (fun x _ hx => by rw [hx]; exact ⟨hso, pre.pl e hm⟩)
    refine ⟨st1.mono (fun x _ hx => ⟨e, hm, Or.inl ⟨hp, hx.symm⟩⟩) (fun t ht => ⟨e, hm, Or.inl ⟨hp, ht⟩⟩), ok1, e1,
      fun e' he' => by rw [List.mem_singleton.1 he', e2]; exact hp, fun x _ => by rw [e2],
      fun v ml hh => ?_, fun j c hc => ?_, D1.wide (fun y _ hy => ⟨e, hm, hy⟩), fun j c hc b b' hb hb' => ?_⟩
    rotate_right
    · have hj : j < s.g.bo := hok.key_lt hc
      have hne : j ≠ e.o := fun h => by rw [h, hso] at hc; cases hc
      rw [st1.frameU hok.gok j hj hne, hb] at hb'
      cases hb'
      exact ⟨[], rfl, fun p hp => by cases hp⟩
    · obtain ⟨fe, G⟩ := S1 v ml hh
      exact ⟨fun _ => fe, fun e' he' _ => by rw [List.mem_singleton.1 he']; exact G⟩
    · have hj : j < s.g.bo := hok.key_lt hc
      have hne : j ≠ e.o := fun h => by rw [h, hso] at hc; cases hc
      refine ⟨[], fun b hb => ?_, fun v ml _ => ?_⟩
      · rw [st1.frameU hok.gok j hj hne, hb]; rfl
      · rw [softG_cons_none hp]; exact MovesCut.nil _ _ _ _ _
  | some sp =>
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o sp hp)
    have hnl := pre.piece e hm sp hp c0 hc0
    obtain ⟨st1, ok1, e1, e2, DG1, K1, hK1, M1, R1⟩ := lerfGate_softR hg
      ⟨hok, pre.hN, pre.lreg, pre.sreg e hm, pre.nodup e hm, hp, hc0, hnl, pre.lnc, pre.snd e hm⟩
    refine ⟨st1.mono (fun x _ hx => ⟨e, hm, Or.inr ⟨sp, hp, hx.symm⟩⟩)
        (fun t ht => ⟨e, hm, Or.inr ⟨sp, hp, ht⟩⟩), ok1, e1,
      fun e' he' => by rw [List.mem_singleton.1 he', e2, HoonMap.get_del, if_pos rfl],
      fun x hx => by rw [e2, HoonMap.get_del, if_neg (fun h => hx e hm h.symm)],
      fun v ml hh => ⟨fun _ => whole, fun e' he' hn => by
        rw [List.mem_singleton.1 he', hp] at hn; cases hn⟩, fun j c hc => ?_,
      DG1.wide (fun y _ hy => ⟨e, hm, hy⟩), fun j c hc b b' hb hb' => ?_⟩
    rotate_right
    · by_cases hj : sp.o = j
      · subst hj
        rw [hK1 b hb] at hb'
        cases hb'
        refine ⟨K1, rfl, fun p hp' y hy => ?_⟩
        rcases R1 p hp' y hy with h1 | h1
        · exact Or.inr ⟨e, hm, sp, hp, rfl, h1⟩
        · exact Or.inl h1
      · have hjlt : j < s.g.bo := hok.key_lt hc
        rw [st1.frameU hok.gok j hjlt (fun h => hj h.symm), hb] at hb'
        cases hb'
        exact ⟨[], rfl, fun p hp' => by cases hp'⟩
    by_cases hj : sp.o = j
    · subst hj
      rw [hc0] at hc
      cases hc
      refine ⟨K1, hK1, fun v ml hh => ?_⟩
      rw [softG_cons_some hp, if_pos rfl]
      exact M1 v ml hh
    · have hjlt : j < s.g.bo := hok.key_lt hc
      refine ⟨[], fun b hb => ?_, fun v ml _ => ?_⟩
      · rw [st1.frameU hok.gok j hjlt (fun h => hj h.symm), hb]; rfl
      · rw [softG_cons_some hp, if_neg hj]; exact MovesCut.nil _ _ _ _ _

/-- **Two walks one after the other.** -/
theorem LerfW.append {N : Nat} {l : Need} {s s1 s2 : GenSf TM} {A B : List (LazyEnt LS)}
    (w1 : LerfW N l s s1 A) (w2 : LerfW N l s1 s2 B) (pre : WPreS N l s (A ++ B)) : LerfW N l s s2 (A ++ B) := by
  have hok := pre.ok
  have ok1 := w1.ok
  have hkk : ∀ a ∈ A, ∀ b ∈ B, a.o ≠ b.o := by
    have := pre.keys
    rw [List.map_append, List.nodup_append] at this
    exact fun a ha b hb => this.2.2 a.o (List.mem_map_of_mem ha) b.o (List.mem_map_of_mem hb)
  have hspB : ∀ b ∈ B, HoonMap.get s1.sofp b.o = HoonMap.get s.sofp b.o := fun b hb =>
    w1.sofp_out b.o (fun a ha => hkk a ha b hb)
  have hbo1 := w1.step.bo_le
  have hbo2 := w2.step.bo_le
  have hTlt : ∀ x, WalkT s (A ++ B) x → x < s.g.bo := by
    intro x ⟨e, he, r⟩
    rcases r with ⟨hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (pre.ho e he hp).1
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o p hp)
      exact hok.key_lt hc
  have hT2 : ∀ x, WalkT s1 B x → WalkT s (A ++ B) x := fun x ⟨b, hb, r⟩ =>
    ⟨b, List.mem_append_right _ hb, by rw [← hspB b hb]; exact r⟩
  have hsoftT : ∀ (X : List (LazyEnt LS)) (x : Nat), (∀ e ∈ X, e.o ≠ x) → (∀ e ∈ X, e ∈ A ++ B) →
      HoonMap.get s.soft x = none → ¬ WalkT s X x := by
    intro X x hne hsub hso ⟨e, he, r⟩
    rcases r with ⟨_, heq⟩ | ⟨p, hp, heq⟩
    · exact hne e he heq
    · have := hok.sofp e.o p hp
      rw [heq, hso] at this
      cases this
  refine ⟨?_, w2.ok, w2.soft.trans w1.soft, ?_, ?_, ?_, ?_,
    (w1.dfs.wide (fun y _ ⟨e, he, hy⟩ => ⟨e, List.mem_append_left _ he, hy⟩)).trans w2.dfs w1.step.re_le
      (fun y _ ⟨e, he, hy⟩ => ⟨e, List.mem_append_right _ he, hy⟩), fun j c hc b b2 hb hb2 => ?_⟩
  rotate_right
  · obtain ⟨K0, hK0, _⟩ := w1.bond j c hc
    have hb1 := hK0 b hb
    obtain ⟨K1, e1, r1⟩ := w1.breg j c hc b _ hb hb1
    obtain ⟨K2, e2, r2⟩ := w2.breg j c (by rw [w1.soft]; exact hc) _ b2 hb1 hb2
    refine ⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], fun p hp y hy => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · rcases r2 p hp y hy with h | ⟨e, he, sp, hsp, ho, hy'⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_append_right _ he, sp, by rw [← hspB e he]; exact hsp, ho, hy'⟩
    · rcases r1 p hp y hy with h | ⟨e, he, sp, hsp, ho, hy'⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_append_left _ he, sp, hsp, ho, hy'⟩
  · refine (w1.step.mono (fun x _ ⟨a, ha, r⟩ => ⟨a, List.mem_append_left _ ha, r⟩)
      (fun t ⟨a, ha, r⟩ => ⟨a, List.mem_append_left _ ha, r⟩)).trans
      (w2.step.mono (T' := WalkT s1 B) (fun _ _ hx => hx) (fun t ⟨b, hb, r⟩ => ?_)) (fun x _ hx => hT2 x hx)
    refine ⟨b, List.mem_append_right _ hb, ?_⟩
    rcases r with ⟨hp, ht⟩ | ⟨p, hp, ht⟩
    · have hp' : HoonMap.get s.sofp b.o = none := by rw [← hspB b hb]; exact hp
      exact Or.inl ⟨hp', by
        rw [← w1.step.tags b.o (pre.ho b (List.mem_append_right _ hb) hp').1]; exact ht⟩
    · have hp' : HoonMap.get s.sofp b.o = some p := by rw [← hspB b hb]; exact hp
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp b.o p hp')
      exact Or.inr ⟨p, hp', by rw [← w1.step.tags p.o (hok.key_lt hc)]; exact ht⟩
  · intro e he
    rcases List.mem_append.1 he with ha | hb
    · rw [w2.sofp_out e.o (fun b hb h => hkk e ha b hb h.symm)]
      exact w1.sofp_in e ha
    · exact w2.sofp_in e hb
  · intro x hx
    rw [w2.sofp_out x (fun b hb => hx b (List.mem_append_right _ hb)),
      w1.sofp_out x (fun a ha => hx a (List.mem_append_left _ ha))]
  · intro v ml hh
    obtain ⟨F1, G1⟩ := w1.sem v ml hh
    obtain ⟨F2, G2⟩ := w2.sem v ml hh
    refine ⟨fun y => if y ∈ A.map (fun a => a.o) then F1 y else F2 y, fun e he hp => ?_⟩
    obtain ⟨hlt, hso⟩ := pre.ho e he hp
    rcases List.mem_append.1 he with ha | hb
    · dsimp only
      rw [if_pos (List.mem_map_of_mem ha)]
      have hnT : ¬ WalkT s1 B e.o := fun hT => by
        obtain ⟨b, hb, r⟩ := hT
        rcases r with ⟨_, heq⟩ | ⟨p, hp1, heq⟩
        · exact hkk e ha b hb heq.symm
        · have := hok.sofp b.o p (by rw [← hspB b hb]; exact hp1)
          rw [heq, hso] at this
          cases this
      intro b hb
      obtain ⟨b', hb', R⟩ := G1 e ha hp b hb
      have hsame : HoonMap.get (unpM s2.g) e.o = HoonMap.get (unpM s1.g) e.o :=
        w2.step.frameU ok1.gok e.o (by omega) hnT
      refine ⟨b', by rw [hsame]; exact hb', ?_⟩
      intro σ O scry bl Xh rq hE st tr a a' hA hpin
      refine R O scry bl Xh rq (fun y hy hy' => ?_) st tr a a' hA hpin
      have := hE y hy (Nat.lt_of_lt_of_le hy' hbo2)
      refine ⟨this.1.trans (w2.step.frameU ok1.gok y hy' (fun hT => ?_)), this.2⟩
      have := hTlt y (hT2 y hT)
      omega
    · have hnA : e.o ∉ A.map (fun a => a.o) := fun h => by
        obtain ⟨a, ha, heq⟩ := List.mem_map.1 h
        exact hkk a ha e hb heq
      dsimp only
      rw [if_neg hnA]
      have hp1 : HoonMap.get s1.sofp e.o = none := by rw [hspB e hb]; exact hp
      have hnT : ¬ WalkT s A e.o :=
        hsoftT A e.o (fun a ha => hkk a ha e hb) (fun a ha => List.mem_append_left _ ha) hso
      intro b hbk
      have hsame : HoonMap.get (unpM s1.g) e.o = HoonMap.get (unpM s.g) e.o :=
        w1.step.frameU hok.gok e.o hlt hnT
      obtain ⟨b', hb', R⟩ := G2 e hb hp1 b (by rw [hsame]; exact hbk)
      refine ⟨b', hb', ?_⟩
      intro σ O scry bl Xh rq hE st tr a a' hA hpin
      exact R O scry bl Xh rq (fun y hy hy' => hE y (Nat.le_trans hbo1 hy) hy') st tr a a' hA hpin
  · intro j c hc
    obtain ⟨K1, hK1, M1⟩ := w1.bond j c hc
    obtain ⟨K2, hK2, M2⟩ := w2.bond j c (by rw [w1.soft]; exact hc)
    refine ⟨K2 ++ K1, fun b hb => ?_, fun v ml hh => ?_⟩
    · rw [hK2 _ (hK1 b hb), List.append_assoc]
    · rw [softG_append]
      have h2 := M2 v ml hh
      rw [softG_congr j v B hspB] at h2
      refine MovesCut.append (M1 v ml hh) h2 (fun x h1 h2' => ?_)
      obtain ⟨a, ha, _, _, _, hxa⟩ := softG_treg h1
      obtain ⟨b, hb, _, _, _, hxb⟩ := softG_treg h2'
      exact (List.pairwise_append.1 pre.apart).2.2 a ha b hb x hxa hxb

/-- **The law of the walk of `+lerf` over the entries**, at blocks and at soft labels. -/
theorem lerfWalkS_law {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (lerfGateS l) ents s = some ((), s') → WPreS N l s ents → LerfW N l s s' ents
  | [], s, s', h, pre => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨Step.refl s.g pre.ok.nodrop _ _, pre.ok, rfl, fun e he => (by cases he), fun _ _ => rfl,
      fun v ml _ => ⟨fun _ => whole, fun e he => (by cases he)⟩,
      fun j c _ => ⟨[], fun b hb => (by rw [hb]; rfl), fun v ml _ => MovesCut.nil _ _ _ _ _⟩, DefsG.refl _ _,
      fun j c _ b b' hb hb' => ⟨[], by rw [hb] at hb'; cases hb'; rfl, fun p hp => by cases hp⟩⟩
  | e :: rest, s, s', h, pre => by
    have h' : (lerfGateS l e.o e.sure >>= fun _ => walkEntsS (lerfGateS l) rest) s = some ((), s') := h
    obtain ⟨u, s1, hg, hw⟩ := bind_some h'
    have w1 := lerfW_one hg pre.head
    have w2 := lerfWalkS_law rest s1 s' hw (pre.tail w1)
    exact w1.append w2 pre

/-! ## 3b. (FAM-HOME) across the gate and the walk (moved here from `RunFamLerf.lean` in the thirty-eighth run,
to stand in front of `lerf_lawS`, which proves the field `fam` of `LerfPost` with them) -/

/-- **(FAM-HOME) across the gate of `+lerf` at an entry at a soft label** (thirty-seventh run): the registers of
`l` are in no family, those of the entry's need are in the family of the call that the label names ((PEND-FAM)).
The moves go in front of the block of the bond of that call; their destinations are registers of the entry's
need, or NEW registers of the look (`lerfGate_softF`), which join the family: so (FAM-KEEP) holds but for
registers at or above `re-gen` of the state before, in the family of that call. -/
theorem FamHome.atLerfGateS {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : FamHome s) (hg : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c)
    (hl : ∀ y ∈ flattenNeed l, NoFam s y) (hs : ∀ y ∈ flattenNeed sur.ned, Fam s sp.o c y) :
    FamHome s' ∧ FamFr s s' ∧
      ∀ o c' y, HoonMap.get s'.soft o = some c' → Fam s' o c' y →
        (∃ c0, HoonMap.get s.soft o = some c0 ∧ Fam s o c0 y) ∨ (o = sp.o ∧ s.g.re ≤ y) := by
  have hok := pre.ok
  obtain ⟨st, ok', hso, _, _, K, hu, _, _, T, hT, hTr, hcn, hco, hbo⟩ := lerfGate_softF hg pre
  have hnone : ∀ t : GenSf TM, StOK t → ∀ y, t.g.bo ≤ y → HoonMap.get (unpM t.g) y = none := by
    intro t ht y hy
    rw [get_unpM]
    cases hb : HoonMap.get t.g.blocks y with
    | none => rfl
    | some b => have := (ht.lab y b hb).1; omega
  have hoth : ∀ y, y ≠ sp.o → HoonMap.get (unpM s'.g) y = HoonMap.get (unpM s.g) y := by
    intro y hy
    by_cases hlt : y < s.g.bo
    · exact st.frameU hok.gok y hlt hy
    · rw [hnone s hok y (Nat.le_of_not_lt hlt), hnone s' ok' y (by rw [hbo]; exact Nat.le_of_not_lt hlt)]
  have hpo : HoonMap.get (unpM s'.g) sp.o =
      (HoonMap.get (unpM s.g) sp.o).map fun b => ⟨b.par, K ++ b.body, b.fin⟩ := by
    cases hb : HoonMap.get (unpM s.g) sp.o with
    | none =>
      exfalso
      have hk := hok.soft.key sp.o c pre.call
      rw [get_unpM] at hb
      cases hb0 : HoonMap.get s.g.blocks sp.o with
      | none => rw [hb0] at hk; cases hk
      | some b0 => rw [hb0] at hb; cases hb
    | some b => rw [hu b hb]; rfl
  have hdst : ∀ p ∈ K, ∀ y ∈ famOp p, y ∈ T := by
    intro p hp y hy
    have L := hT p hp
    refine L.dst (d := y) ?_
    cases p <;> first
      | exact L.elim
      | (simp [famOp, Opt.aliasDst] at hy; simp [Opt.aliasDst, hy])
  have hTf : ∀ y ∈ T, Fam s sp.o c y ∨ (s.g.re ≤ y ∧ HoonMap.get s'.g.cond y = none) := fun y hy =>
    (hTr y hy).2.elim (fun h1 => Or.inl (hs y h1)) Or.inr
  have hK : ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, NoFam s y ∨ Fam s sp.o c y := by
    intro p hp y hy
    rcases (hT p hp).regs y hy with h1 | h1
    · exact Or.inl (hl y h1)
    · rcases hTf y h1 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl (NoFam.of_ge hok h2.1)
  have hKf : ∀ p ∈ K, ∀ y ∈ famOp p, Fam s sp.o c y ∨
      (s.g.re ≤ y ∧ HoonMap.get s'.g.cond y = none ∧ ∀ k d, HoonMap.get s'.g.cond k = some d → d.1 ≠ y) := by
    intro p hp y hy
    have hyT := hdst p hp y hy
    rcases hTf y hyT with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ⟨h2.1, h2.2, fun k d hk e => ?_⟩
      rcases hcn k d hk with h3 | h3
      · have := (hok.cond k d h3).2
        omega
      · exact (hTr y hyT).1 (e ▸ h3.2)
  have hcond : ∀ k d, HoonMap.get s'.g.cond k = some d →
      HoonMap.get s.g.cond k = some d ∨ (NoFam s k ∧ NoFam s d.1) := fun k d hk =>
    (hcn k d hk).elim Or.inl (fun h3 => Or.inr ⟨NoFam.of_ge hok h3.1, hl d.1 h3.2⟩)
  obtain ⟨a, b, k⟩ := h.bond hok hso pre.call hoth hpo hK hKf hcond (fun r hr => unproxy_congr (hco r hr))
  exact ⟨a, b, fun o c' y hc' hf => (k o c' y hc' hf).elim Or.inl (fun h4 => Or.inr ⟨h4.1, h4.2.1⟩)⟩

/-- **(FAM-HOME) across the walk of `+lerf` reading `sofp.gen`** (thirty-seventh run): the registers of `l` are
in no family; an entry at a block is at a home block of no open call and its need is of registers in no family
((OWN), (GOAL-FREE)); the need of an entry at a soft label is of registers of the family of the call that the
label names ((PEND-FAM)). -/
theorem FamHome.atLerfWalkS {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM),
    FamHome s → walkEntsS (lerfGateS l) ents s = some ((), s') → WPreS N l s ents →
    (∀ y ∈ flattenNeed l, NoFam s y) →
    (∀ e ∈ ents, HoonMap.get s.sofp e.o = none →
      (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) ∧ ∀ y ∈ flattenNeed e.sure.ned, NoFam s y) →
    (∀ e ∈ ents, ∀ sp, HoonMap.get s.sofp e.o = some sp → ∀ y ∈ flattenNeed e.sure.ned,
      ∃ c, HoonMap.get s.soft sp.o = some c ∧ Fam s sp.o c y) →
    FamHome s' ∧ FamFr s s'
  | [], s, s', h, hw, _, _, _, _ => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact ⟨h, FamFr.refl s⟩
  | e :: rest, s, s', h, hw, pre, hl, hB, hS => by
    have h' : (lerfGateS l e.o e.sure >>= fun _ => walkEntsS (lerfGateS l) rest) s = some ((), s') := hw
    obtain ⟨u, s1, hg, hw'⟩ := bind_some h'
    have hm : e ∈ [e] := List.mem_singleton.2 rfl
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    have hok := pre.ok
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    have w1 := lerfW_one hg pre.head
    have one : FamHome s1 ∧ FamFr s s1 := by
      cases hp : HoonMap.get s.sofp e.o with
      | none =>
        obtain ⟨e1, e2, hg0⟩ := twin_lerfGate (D := fun x => x = e.o) l e.o e.sure rfl s () s1 hg
          (fun o ho => by rw [ho]; exact hp)
        obtain ⟨hlt, _⟩ := pre.ho e hme hp
        have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
          cases s1 with
          | mk g1 a b =>
            have e1' : a = s.soft := e1
            have e2' : b = s.sofp := e2
            subst e1' e2'; rfl
        obtain ⟨a, b, _⟩ := h.atLerfGate hok hg0
          ⟨hok.gok, hlt, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, pre.lax e hme, pre.lnc, pre.snd e hme⟩
          (hB e hme hp).1 hl (hB e hme hp).2
        rw [es] at a b
        exact ⟨a, b⟩
      | some sp =>
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o sp hp)
        have hnl := pre.piece e hme sp hp c0 hc0
        obtain ⟨a, b, _⟩ := h.atLerfGateS hg
          ⟨hok, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, hp, hc0, hnl, pre.lnc, pre.snd e hme⟩ hl
          (fun y hy => by
            obtain ⟨c, hc, hf⟩ := hS e hme sp hp y hy
            rw [hc0] at hc
            cases hc
            exact hf)
        exact ⟨a, b⟩
    obtain ⟨h1, f1⟩ := one
    obtain ⟨hko, _⟩ := List.nodup_cons.1 pre.keys
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' =>
      w1.sofp_out e'.o (fun a ha => by
        rw [List.mem_singleton.1 ha]
        exact fun heq => hko (List.mem_map.2 ⟨e', he', heq.symm⟩))
    have hlt : ∀ e' ∈ rest, ∀ y ∈ flattenNeed e'.sure.ned, y < s.g.re := fun e' he' y hy =>
      Nat.lt_of_lt_of_le (pre.sreg e' (List.mem_cons_of_mem _ he') y hy).1 pre.hN
    obtain ⟨h2, f2⟩ := FamHome.atLerfWalkS rest s1 s' h1 hw' (pre.tail w1)
      (fun y hy => f1.noFam (hl y hy) (pre.lreg y hy).2)
      (fun e' he' hp' => by
        have hp0 : HoonMap.get s.sofp e'.o = none := by rw [← hsp e' he']; exact hp'
        obtain ⟨b1, b2⟩ := hB e' (List.mem_cons_of_mem _ he') hp0
        refine ⟨fun o' c hc => b1 o' c (by rw [← w1.soft]; exact hc), fun y hy => ?_⟩
        exact f1.noFam (b2 y hy) (hlt e' he' y hy))
      (fun e' he' sp' hp' y hy => by
        have hp0 : HoonMap.get s.sofp e'.o = some sp' := by rw [← hsp e' he']; exact hp'
        obtain ⟨c, hc, hf⟩ := hS e' (List.mem_cons_of_mem _ he') sp' hp0 y hy
        exact f1.grow sp'.o c y hc hf)
    exact ⟨h2, f1.trans f2 w1.step.re_le⟩

/-- **(QUIET) across the gate of `+lerf` at an entry at a soft label** (run 38, second part): the moves go in
front of the block of the bond of the call (which may be the block `ep`); they name registers of `l`, of the
entry's need, and new registers; a new proxy is a new register and stands for a register of `l`. -/
theorem Quiet.atLerfGateS {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (hg : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c) {ep z : Nat}
    (hz : z < s.g.re) (hzl : z ∉ flattenNeed l) (hzs : z ∉ flattenNeed sur.ned) (h : Quiet s ep z) :
    Quiet s' ep z := by
  have hok := pre.ok
  obtain ⟨st, ok', hso, _, _, K, hu, _, _, T, hT, hTr, hcn, hco, hbo⟩ := lerfGate_softF hg pre
  have hoth : ∀ y, y ≠ sp.o → HoonMap.get (unpM s'.g) y = HoonMap.get (unpM s.g) y := by
    intro y hy
    by_cases hlt : y < s.g.bo
    · exact st.frameU hok.gok y hlt hy
    · rw [hok.unpM_none (Nat.le_of_not_lt hlt), ok'.unpM_none (by rw [hbo]; exact Nat.le_of_not_lt hlt)]
  have hpo : HoonMap.get (unpM s'.g) sp.o =
      (HoonMap.get (unpM s.g) sp.o).map fun b => ⟨b.par, K ++ b.body, b.fin⟩ := by
    cases hb : HoonMap.get (unpM s.g) sp.o with
    | none =>
      exfalso
      have hk := hok.soft.key sp.o c pre.call
      rw [get_unpM] at hb
      cases hb0 : HoonMap.get s.g.blocks sp.o with
      | none => rw [hb0] at hk; cases hk
      | some b0 => rw [hb0] at hb; cases hb
    | some b => rw [hu b hb]; rfl
  refine h.prepC hok hso (K := fun y => if y = sp.o then K else []) (fun y => ?_) (fun y p hp hm => ?_)
    (fun k d hk => ?_) (fun r hr => unproxy_congr (hco r hr))
  · by_cases hy : y = sp.o
    · rw [hy, hpo, if_pos rfl]
    · rw [if_neg hy, hoth y hy]
      cases HoonMap.get (unpM s.g) y <;> rfl
  · by_cases hy : y = sp.o
    · rw [if_pos hy] at hp
      rcases (hT p hp).regs z hm with h1 | h1
      · exact hzl h1
      · rcases (hTr z h1).2 with h2 | h2
        · exact hzs h2
        · have := h2.1; omega
    · rw [if_neg hy] at hp; cases hp
  · rcases hcn k d hk with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨by have := h3.1; omega, fun e => hzl (e ▸ h3.2)⟩

/-- **(QUIET) across the walk of `+lerf` reading `sofp.gen`** (run 38, second part): a register that is none of
`l` and of the entries' needs stays quiet at a block that holds no entry at a block. -/
theorem Quiet.atLerfWalkS {N : Nat} {l : Need} {ep z : Nat} (hzl : z ∉ flattenNeed l) :
    ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (lerfGateS l) ents s = some ((), s') → WPreS N l s ents →
    z < s.g.re → (∀ e ∈ ents, z ∉ flattenNeed e.sure.ned) → ep < s.g.bo →
    (∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e.o ≠ ep) → Quiet s ep z → Quiet s' ep z
  | [], s, s', hw, _, _, _, _, _, h => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact h
  | e :: rest, s, s', hw, pre, hz, hze, hep, hne, h => by
    have h' : (lerfGateS l e.o e.sure >>= fun _ => walkEntsS (lerfGateS l) rest) s = some ((), s') := hw
    obtain ⟨u, s1, hg, hw'⟩ := bind_some h'
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    have hok := pre.ok
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    have w1 := lerfW_one hg pre.head
    have one : Quiet s1 ep z := by
      cases hp : HoonMap.get s.sofp e.o with
      | none =>
        obtain ⟨e1, e2, hg0⟩ := twin_lerfGate (D := fun x => x = e.o) l e.o e.sure rfl s () s1 hg
          (fun o ho => by rw [ho]; exact hp)
        obtain ⟨hlt, _⟩ := pre.ho e hme hp
        have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
          cases s1 with
          | mk g1 a b =>
            have e1' : a = s.soft := e1
            have e2' : b = s.sofp := e2
            subst e1' e2'; rfl
        have a := Quiet.atLerfGate hok hg0
          ⟨hok.gok, hlt, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, pre.lax e hme, pre.lnc, pre.snd e hme⟩
          hz hzl (hze e hme) (hne e hme hp) hep h
        rw [es] at a
        exact a
      | some sp =>
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o sp hp)
        have hnl := pre.piece e hme sp hp c0 hc0
        exact Quiet.atLerfGateS hg ⟨hok, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, hp, hc0, hnl, pre.lnc, pre.snd e hme⟩
          hz hzl (hze e hme) h
    obtain ⟨hko, _⟩ := List.nodup_cons.1 pre.keys
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' =>
      w1.sofp_out e'.o (fun a ha => by
        rw [List.mem_singleton.1 ha]
        exact fun heq => hko (List.mem_map.2 ⟨e', he', heq.symm⟩))
    exact Quiet.atLerfWalkS hzl rest s1 s' hw' (pre.tail w1) (Nat.lt_of_lt_of_le hz w1.step.re_le)
      (fun e' he' => hze e' (List.mem_cons_of_mem _ he')) (Nat.lt_of_lt_of_le hep w1.step.bo_le)
      (fun e' he' hp' => hne e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp')) one

/-! ## 4. `+lerf` -/

/-- **`+lerf` reading `sofp.gen`, where it answers a need, is its steps**: the shape, the one need in new
registers, the hop block, the walk over the entries, the merge with the sure need, and the moves of the merge in
the hop block. -/
theorem lerfS_open {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {n : NextL LS}
    (h : lerfS ⟨laz, th⟩ q r s = some (some n, s')) (hok : StOK s) :
    ∃ lo l g1 s3 ned K g4 g5, loOf laz q r = some lo ∧ needOrdAllocRegs lo s.g = some (l, g1) ∧
      walkEntsS (lerfGateS l) laz.ents (hopS ⟨g1, s.soft, s.sofp⟩ th) = some ((), s3) ∧
      copyNeed laz.sure.ned l [] s3.g = some ((ned, K), g4) ∧ addOps g1.bo K g4 = some ((), g5) ∧
      s' = ⟨g5, s3.soft, s3.sofp⟩ ∧ n = ⟨⟨⟨ned, laz.sure.lok⟩, []⟩, jmp0 g1.bo⟩ := by
  have hd := hok.nodrop
  unfold lerfS at h
  dsimp only at h
  obtain ⟨lo, s0, h0, h⟩ := bind_some h
  obtain ⟨g0, hg0, rfl⟩ := liftS_some h0
  have hg0e := liftO_state hg0
  subst hg0e
  have hlo : loOf laz q r = some lo := by
    unfold liftO at hg0
    unfold loOf
    cases hx : ((lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS)).bind fun w => (layOf q Lay.p).bind fun a =>
        (layOf r Lay.p).map fun b => laxOrd w a b) with
    | none => rw [hx] at hg0; cases hg0
    | some x =>
      rw [hx] at hg0
      have e : some (x, s.g) = some (lo, s.g) := hg0
      injection e with e
      injection e with e _
      rw [e]
  obtain ⟨ok, s1, h1, h⟩ := bind_some h
  have hs1 := lazySoftOk_state lo _ _ _ _ h1
  rw [hs1] at h
  cases ok with
  | false =>
    simp only [Bool.not_false, if_true] at h
    have h' : some ((Option.none : Option (NextL LS)), (⟨s.g, s.soft, s.sofp⟩ : GenSf TM)) = some (some n, s') := h
    cases h'
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨l, s2, h2, h⟩ := bind_some h
    obtain ⟨g1, hal, rfl⟩ := liftS_some h2
    have hd1 : g1.drop = false := by rw [(alloc_sem _ _ _ _ hal).1]; exact hd
    have hbo1 : g1.bo = s.g.bo := by rw [(alloc_sem _ _ _ _ hal).1]
    obtain ⟨o, s3a, hem, h⟩ := bind_some h
    rw [emit_eq (⟨g1, s.soft, s.sofp⟩ : GenSf TM) _ hd1] at hem
    cases hem
    obtain ⟨sx, s4, hget, h⟩ := bind_some h
    have hget' : some (emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩,
        emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩) = some (sx, s4) := hget
    cases hget'
    rw [if_neg (by show ¬ g1.drop = true; rw [hd1]; simp)] at h
    obtain ⟨u, s3, hw, h⟩ := bind_some h
    unfold walkLazyS at hw
    obtain ⟨u1, s2a, hb, hw⟩ := bind_some hw
    -- the gate at the sure part that asks for nothing does nothing
    have hs2a : s2a = emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩ := by
      obtain ⟨e1, e2, e3⟩ := twin_lerfGate (D := fun x => x = g1.bo) l g1.bo (Sure.bunt : Sure LS) rfl _ u1 s2a hb
        (fun o ho => by
          rw [ho]
          show HoonMap.get s.sofp g1.bo = none
          rw [hbo1]; exact hok.sofp_none (Nat.le_refl _))
      rw [lerfGate_bunt] at e3
      have e3' : s2a.g = (emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩).g := by
        injection e3 with e3
        injection e3 with _ e3
        exact e3.symm
      cases s2a with
      | mk ga a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        have e3'' : ga = (emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩).g := e3'
        subst e1' e2' e3''
        rfl
    rw [hs2a] at hw
    obtain ⟨⟨ned, ops⟩, s6, hc, h⟩ := bind_some h
    obtain ⟨g4, hc', rfl⟩ := liftS_some hc
    obtain ⟨u2, s7, ha, h⟩ := bind_some h
    obtain ⟨g5, ha', rfl⟩ := liftS_some ha
    have h' : some (some (⟨⟨⟨ned, laz.sure.lok⟩, []⟩, jmp0 g1.bo⟩ : NextL LS),
        (⟨g5, s3.soft, s3.sofp⟩ : GenSf TM)) = some (some n, s') := h
    cases h'
    exact ⟨lo, l, g1, s3, ned, ops, g4, g5, hlo, hal, hw, hc', ha', rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The law of `+lerf` reading `sofp.gen`** (Hoon line 4896), whatever soft calls are open, for a `next` that is
a goal of the state, its entries at blocks or at soft labels, with (TAG), (LAXIN), no pair of two `%none`s in its
sure need, and (PIECE) for its entries at soft labels.  The run takes clause 1 of (LABEL) (`LabApart`).  At a soft
label the moves of the gate, in front of the body of the block of the bond, do what the cut of the request at the
label does (`softX_respK`). -/
theorem lerf_lawS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {n : NextL LS}
    (h : lerfS ⟨laz, th⟩ q r s = some (some n, s')) (hpc : SoftPiece s laz) (hok : StOK s) (hG : GoalN s laz th)
    (hkeys : KeysOK laz) (hlax : laxOK laz = true) (hnorm : NoPNN laz.sure.ned)
    (hnormB : NoBNN laz.sure.ned) :
    ∃ lo, loOf laz q r = some lo ∧ LerfPost (gul := gul) s s' laz th lo n := by
  obtain ⟨lo, l, g1, s3, ned, K, g4, g', hlo, hal, hw, hc, ha, rfl, rfl⟩ := lerfS_open h hok
  refine ⟨lo, hlo, ?_⟩
  -- the one need, in new registers
  obtain ⟨hg1, hre1, hlnd, hlreg, hlord, hlnorm⟩ := alloc_sem lo s.g g1 l hal
  have hbo1 : g1.bo = s.g.bo := by rw [hg1]
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hU1 : unpM g1 = unpM s.g := by rw [hg1]; rfl
  rw [hbo1] at ha
  have hok1 : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [hg1]; exact StOK_prep hok (Prep.re s.g _ hre1) (fun _ p hp => by cases hp) (NoPl.nil _)
  -- the hop block
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨bt0, hbt0⟩ : ∃ b : Blob, b = renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩ := ⟨_, rfl⟩
  have hp0 : bt0.par = [] := by rw [hbt0]; rfl
  have hj0 : ∀ j ∈ Opt.getJmps bt0.fin, j.there = th.there ∧ j.args = [] := by
    intro j hj
    rw [hbt0] at hj
    simp only [renBlob, renFin, Opt.getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨rfl, by simp [renJmp, hG.th_args]⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : GenSf TM, s2 = hopS ⟨g1, s.soft, s.sofp⟩ th := ⟨_, rfl⟩
  rw [← hs2] at hw
  have hso2 : s2.soft = s.soft := by rw [hs2]; rfl
  have hsp2 : s2.sofp = s.sofp := by rw [hs2]; rfl
  have hre2 : s2.g.re = g1.re := by rw [hs2]; rfl
  have hbo2 : s2.g.bo = s.g.bo + 1 := by rw [hs2]; show g1.bo + 1 = _; rw [hbo1]
  have hc2 : s2.g.cond = s.g.cond := by rw [hs2]; exact hc1
  have ht2 : s2.g.tags = s.g.tags := by rw [hs2]; exact ht1
  have hok2 : StOK s2 := by
    rw [hs2]
    exact StOK_emit hok1 _ (by simp [finTargets]; omega) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U2 : ∀ x, HoonMap.get (unpM s2.g) x =
      if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x := by
    intro x
    have := get_unpM_emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩ x
    rw [hs2, hbt0]
    show HoonMap.get (unpM (emitS ⟨g1, s.soft, s.sofp⟩ ⟨[], [], Termin.hop th⟩).g) x = _
    rw [this]
    show (if x = g1.bo then some (renBlob (unproxy g1.cond) _) else HoonMap.get (unpM g1) x) = _
    rw [hbo1, hc1, hU1]
  -- the entries
  obtain ⟨hsnd, hend, hepw, hesn⟩ := lazyRegs_parts laz hG.nodup
  have hk : (laz.ents.map (fun e => e.o)).Nodup := by
    have := hkeys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  have hentlt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he =>
    (hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok
  have hentm : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  -- an entry at a block is not at the block of a bond
  have hentso : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none → HoonMap.get s.soft e.o = none := fun e he hn => by
    rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) with ⟨_, h⟩ | h
    · exact h
    · rw [hn] at h; cases h
  -- the block of the bond of the call of an entry at a soft label
  have hbond : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p →
      ∃ c, HoonMap.get s.soft p.o = some c ∧ p.o < s.g.bo ∧ (HoonMap.get (unpM s.g) p.o).isSome = true := by
    intro e he p hp
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o p hp)
    exact ⟨c, hc, hok.key_lt hc, by rw [isSome_unpM]; exact hok.soft.key p.o c hc⟩
  have hentreg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y ∈ lazyRegs laz := fun e he y hy =>
    mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hy⟩)
  have hsnreg : ∀ y ∈ flattenNeed laz.sure.ned, y ∈ lazyRegs laz := fun y hy => mem_lazyRegs.2 (Or.inl hy)
  have hlaxe : ∀ e ∈ laz.ents, laxIn false e.sure.ned = true := (laxOK_iff.1 hlax).2
  have hlaxs : laxIn false laz.sure.ned = true := (laxOK_iff.1 hlax).1
  -- the walk
  have wpre : WPreS s.g.re l s2 laz.ents :=
    ⟨hok2, by rw [hre2]; exact hre1, fun y hy => by rw [hre2]; exact hlreg y hy, hk,
      fun e he hn => ⟨by rw [hbo2]; exact Nat.lt_succ_of_lt (hentlt e he),
        by rw [hso2]; exact hentso e he (by rw [← hsp2]; exact hn)⟩,
      fun e he y hy => ⟨hG.regs y (hentreg e he y hy), by rw [hc2]; exact hG.ncond y (hentreg e he y hy)⟩,
      hend, hlaxe, hepw,
      fun e he p hp c hc' => by
        have := hpc ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) p (by rw [← hsp2]; exact hp) c
          (by rw [← hso2]; exact hc')
        exact this.1,
      fun e he o c hc => by
        rw [hso2] at hc
        have hO := hG.own.ent _ (hentm e he) o c hc
        exact ⟨fun e' => hO.2.1 e'.symm, fun e' => hO.1 e'.symm⟩,
      fun y hy => by rw [hc2]; exact cond_none_of_ge hok (hlreg y hy).1,
      fun e he y hy => by
        rw [hs2]
        exact NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩)
          (by rw [hg1]; exact fun o b hb => (hG.once y (hentreg e he y hy)).blk_raw hb) _
          (by simp [Opt.blockDefs])⟩
  have W := lerfWalkS_law (N := s.g.re) laz.ents s2 s3 hw wpre
  have sw := W.step
  have hsoL : s3.soft = s.soft := W.soft.trans hso2
  -- the blocks that the walk changes, said of the state before
  have hWT : ∀ x, WalkT s2 laz.ents x →
      (∃ e ∈ laz.ents, HoonMap.get s.sofp e.o = none ∧ e.o = x) ∨
      ∃ e ∈ laz.ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = x := by
    intro x ⟨e, he, r⟩
    rw [hsp2] at r
    rcases r with r | r
    · exact Or.inl ⟨e, he, r⟩
    · exact Or.inr ⟨e, he, r⟩
  have ok3 : GOK s3.g := W.ok.gok
  have h3re : g1.re ≤ s3.g.re := by have := sw.re_le; rw [hre2] at this; exact this
  have h3bo : s.g.bo + 1 ≤ s3.g.bo := by have := sw.bo_le; rw [hbo2] at this; exact this
  -- the merge with the sure need
  obtain ⟨wn, la, lb, hla, hlb, hlo3⟩ := loOf_parts hlo
  have hlx : laxIn false l = true := by rw [laxIn_ord, hlord, hlo3]; exact laxOrd_laxIn wn la lb
  have hndsl : (flattenNeed laz.sure.ned ++ flattenNeed l).Nodup :=
    List.nodup_append.2 ⟨hsnd, hlnd, fun a ha b hb hab => by
      have h1 := hG.regs a (hsnreg a ha)
      have h2 := (hlreg b hb).1
      omega⟩
  have hltsl : ∀ x ∈ flattenNeed laz.sure.ned ++ flattenNeed l, x < s3.g.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hG.regs x (hsnreg x hx); omega
    · have := (hlreg x hx).2; omega
  obtain ⟨K', hK', C⟩ := copyNeed_sem laz.sure.ned l [] s3.g g4 ned K hc (pairOK_of_noPNN _ _ hlnorm) hlaxs hlx
    hndsl hltsl
  rw [List.append_nil] at hK'
  subst hK'
  have h4re := C.re_le
  have hU4 : unpM g4 = unpM s3.g := by rw [C.rest]; rfl
  have hc4 : g4.cond = s3.g.cond := by rw [C.rest]
  have hbo4 : g4.bo = s3.g.bo := by rw [C.rest]
  have ht4 : g4.tags = s3.g.tags := by rw [C.rest]
  have ok4 : GOK g4 := by rw [C.rest]; exact ok3.re _ C.re_le
  have hcn : ∀ x, (x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ (s3.g.re ≤ x ∧ x < g4.re)) →
      x < g4.re ∧ HoonMap.get g4.cond x = none := by
    intro x hx
    rw [hc4]
    rcases hx with h1 | h1 | h1
    · have := hG.regs x (hsnreg x h1)
      refine ⟨by omega, ?_⟩
      rw [sw.cond_old x (by rw [hre2]; omega), hc2]; exact hG.ncond x (hsnreg x h1)
    · have := hlreg x h1
      refine ⟨by omega, ?_⟩
      rw [sw.cond_old x (by rw [hre2]; exact this.2), hc2]; exact cond_none_of_ge hok this.1
    · exact ⟨h1.2, ok3.cond_none h1.1⟩
  have ND2 : ∀ y, NoDef s y → NoDef s2 y := fun y h => by
    rw [hs2]
    exact (h.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1]) (by rw [hg1]) rfl).emit _ (by simp [Opt.blockDefs])
  have ND3 : ∀ y, y < g1.re → (∀ e ∈ laz.ents, y ∉ flattenNeed e.sure.ned) → NoDef s2 y → NoDef s3 y :=
    fun y hy hn h => DefsG.defs W.dfs W.soft y (by rw [hre2]; exact hy) (fun ⟨e, he, hm⟩ => hn e he hm) h
  -- the moves in the hop block
  obtain ⟨sa, hc5, hre5, hbo5, hu5⟩ := step_addOps (Tg := fun _ => False) ha ok4
    (fun p hp x hx => (hcn x (C.kregs p hp x hx)).1)
    (OpsCel.of_noSplit (copyNeed_noSplit _ _ _ _ _ _ _ hc (fun p hp => by cases hp)))
    (fun d hd => by
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      exact (hcn d (C.kregs p hp d (aliasDst_mem hpd))).2)
    C.dnd
    (fun d hd o b hb => by
      have hb3 : HoonMap.get s3.g.blocks o = some b := by rw [C.rest] at hb; exact hb
      have hm := List.mem_append.1 (lop_dst C.lop d hd)
      have hcd : HoonMap.get s3.g.cond d = none := by
        rw [← hc4]; exact (hcn d (hm.elim Or.inl (fun h' => Or.inr (Or.inl h')))).2
      have h2 : NoDef s2 d ∧ (∀ e ∈ laz.ents, d ∉ flattenNeed e.sure.ned) ∧ d < g1.re := by
        rcases hm with h1 | h1
        · exact ⟨ND2 d (hG.once d (hsnreg d h1)), fun e he hm' => hesn e he d hm' h1,
            by have := hG.regs d (hsnreg d h1); omega⟩
        · exact ⟨ND2 d (NoDef.of_ge hok (hlreg d h1).1), fun e he hm' => by
            have := hG.regs d (hentreg e he d hm'); have := (hlreg d h1).1; omega, (hlreg d h1).2⟩
      exact (ND3 d h2.2.2 h2.2.1 h2.1).fresh1 (s := s3) hcd o b hb3)
  have hKfix : K.map (renPole (unproxy g4.cond)) = K :=
    (List.map_congr_left (g := id) fun p hp => renPole_id _ p fun y hy =>
      unproxy_fix (hcn y (C.kregs p hp y hy)).2).trans (List.map_id _)
  rw [hKfix] at hu5
  have ok5 : GOK g' := sa.ok ok4
  -- the state stays well formed with its soft calls
  have ok3S : StOK s3 := W.ok
  have ok4S : StOK (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) := by
    rw [C.rest]; exact StOK_prep ok3S (Prep.re s3.g _ C.re_le) (fun _ p hp => by cases hp) (NoPl.nil _)
  have ok5S : StOK (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) :=
    sa.okS ⟨g4, s3.soft, s3.sofp⟩ rfl ok4S (fun x _ hx => by
      show Bare s3 x
      rw [hx]
      exact ⟨by rw [hsoL]; exact hok.soft_none (Nat.le_refl _), fun o c hc => by
        rw [hsoL] at hc
        have := hok.plain_lt hc
        have := hok.last_lt hc
        omega⟩)
  -- the open code after `+lerf`
  have frB : ∀ x, x ≠ s.g.bo → x < s3.g.bo → HoonMap.get (unpM g') x = HoonMap.get (unpM s3.g) x := by
    intro x hx hlt
    rw [sa.frameU ok4 x (by rw [hbo4]; exact hlt) hx, hU4]
  have fr : ∀ x, x < s.g.bo → ¬ WalkT s2 laz.ents x →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x hx hne
    rw [frB x (Nat.ne_of_lt hx) (by omega), sw.frameU hok2.gok x (by rw [hbo2]; omega) hne, U2,
      if_neg (Nat.ne_of_lt hx)]
  have hbN : HoonMap.get (unpM g') s.g.bo = some ⟨bt0.par, K ++ bt0.body, bt0.fin⟩ := by
    refine hu5 bt0 ?_
    rw [hU4, sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun hT => by
      rcases hWT _ hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
      · have := hentlt e he; omega
      · obtain ⟨_, _, hlt, _⟩ := hbond e he p hp
        omega), U2, if_pos rfl]
  have frontG : ∀ x b, HoonMap.get (unpM s.g) x = some b → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
      ∃ K, HoonMap.get (unpM g') x = some ⟨b.par, K ++ b.body, b.fin⟩ := by
    intro x b hb hne
    have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
    by_cases hT : WalkT s2 laz.ents x
    · rcases hWT _ hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
      · exact (hne _ (hentm e he) heq).elim
      · obtain ⟨c, hc, _, _⟩ := hbond e he p hp
        obtain ⟨K, hK, _⟩ := W.bond x c (by rw [hso2, ← heq]; exact hc)
        refine ⟨K, ?_⟩
        rw [frB x (Nat.ne_of_lt hx) (by omega)]
        exact hK b (by rw [U2, if_neg (Nat.ne_of_lt hx)]; exact hb)
    · exact front_of_eq (fr x hx hT) hb
  have keepG : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := by
    intro x b hb
    have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
    obtain ⟨b3, hb3, e3⟩ := sw.keepU hok2.gok x b (by rw [U2, if_neg (Nat.ne_of_lt hx)]; exact hb)
    obtain ⟨b5, hb5, e5⟩ := sa.keepU ok4 x b3 (by rw [hU4]; exact hb3)
    exact ⟨b5, hb5, e5.trans e3⟩
  have cr := copyNeed_rel _ _ _ _ _ _ _ hc
  -- (DEFS): the hop block, the walk, the moves
  have ND5 : ∀ y, y ∉ K.filterMap Opt.aliasDst → NoDef s3 y →
      NoDef (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) y := fun y hy h =>
    NoDef.of_raw (s := ⟨g', s3.soft, s3.sofp⟩)
      (noDB_addOps ha ok4.nodrop
        (fun _ _ hb => (h.same (s' := ⟨g4, s3.soft, s3.sofp⟩) (by rw [C.rest]) hc4 rfl).blk_raw hb)
        (fun p hp d hd => by
          rw [unproxy_fix (hcn d (C.kregs p hp d (aliasDst_mem hd))).2]
          exact fun e => hy (e ▸ List.mem_filterMap.2 ⟨p, hp, hd⟩)))
      h.pro h.req
  -- (G), (K), run 46: the gates run at the blocks of the entries and, with a soft call open, at blocks of
  -- bonds; the moves go into the new block
  have hE2 : (∀ t, HoonMap.get s2.soft t = none) → ∀ x, x < s2.g.bo → WalkT s2 laz.ents x → CelLab s2 x := by
    intro hs x _ ⟨e, he, hx⟩
    rcases hx with ⟨_, hx⟩ | ⟨p, hp, _⟩
    · subst hx; rw [hs2]
      exact ((hG.cel.entC ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).same
        (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old
        (by show e.o < g1.bo; rw [hbo1]; exact hentlt e he) _
    · have := hok2.sofp e.o p hp
      rw [hs p.o] at this
      cases this
  have hK3 : CelKeep s2 s3 := sw.celK hok2.gok s2 s3 rfl rfl
  have hN2 : CelLab s2 s.g.bo := by
    have := CelLab.emitS_new (⟨g1, s.soft, s.sofp⟩ : GenSf TM) (b := ⟨[], [], Termin.hop th⟩) opsCel_nil
    rw [hs2, ← hbo1]; exact this
  have hE4 : ∀ x, x < g4.bo → x = s.g.bo → CelLab (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) x := fun x _ hx => by
    subst hx; exact (hK3 _ (by rw [hbo2]; omega) hN2).same (by rw [C.rest])
  have hK5 : CelKeep (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) :=
    sa.celK ok4 ⟨g4, s3.soft, s3.sofp⟩ ⟨g', s3.soft, s3.sofp⟩ rfl rfl
  have hKeep : CelKeep s (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) := fun x hx hc =>
    hK5 x (by show x < g4.bo; omega) ((hK3 x (by rw [hbo2]; omega) (by
      rw [hs2]
      exact (hc.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old
        (by show x < g1.bo; rw [hbo1]; exact hx) _)).same (by rw [C.rest]))
  have hPK3 : ParKeep s2 s3 := sw.parK hok2.gok s2 s3 rfl rfl
  have hPK5 : ParKeep (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) :=
    sa.parK ok4 ⟨g4, s3.soft, s3.sofp⟩ ⟨g', s3.soft, s3.sofp⟩ rfl rfl
  have hPKeep : ParKeep s (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) := fun x hx hc =>
    hPK5 x (by show x < g4.bo; omega) ((hPK3 x (by rw [hbo2]; omega) (by
      rw [hs2]
      exact (hc.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old
        (by show x < g1.bo; rw [hbo1]; exact hx) _)).same (by rw [C.rest]))
  have hNew : CelLab (⟨g', s3.soft, s3.sofp⟩ : GenSf TM) s.g.bo :=
    hK5 _ (by show s.g.bo < g4.bo; omega) (hE4 _ (by omega) rfl)
  refine
    { ok := ok5S
      celKeep := hKeep
      parKeep := hPKeep
      cel_o := hNew
      shape := fun hS => by
        have h1 : BlkShape (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := hS.same (by rw [hg1]) hc1
        have h2 : BlkShape s2 := by
          rw [hs2]
          exact h1.emitHop hok1.toLab [] hG.th_args
            (by show th.there < g1.bo; rw [hbo1]; exact unpM_lt hok (by rw [hbt]; rfl))
            (fun b2 hb2 => par_nil_of_unp hG.th_blk b2 (by rw [hg1] at hb2; exact hb2))
            (hG.cel.thC.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1]))
        have h3 : BlkShape s3 :=
          sw.shp hok2.gok s2 s3 rfl rfl (fun h t => by rw [hso2, ← hsoL]; exact h t) hE2 h2
        exact sa.shp ok4 ⟨g4, s3.soft, s3.sofp⟩ _ rfl rfl (fun h => h) (fun _ => hE4)
          (h3.same (by rw [C.rest]) hc4)
      defs := fun y hy hn h => ND5 y (fun hm => by
          obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hm
          rcases List.mem_append.1 ((C.lop p hp).dst hd) with h1 | h1
          · exact hn (hsnreg y h1)
          · have := (hlreg y h1).1; omega)
        (ND3 y (by omega) (fun e he hm => hn (hentreg e he y hm)) (ND2 y h))
      once := fun x hx => ND5 x (C.ndst x hx) (by
        rcases C.regs x hx with h1 | h1 | h1
        · exact ND3 x (by have := hG.regs x (hsnreg x h1); omega) (fun e he hm => hesn e he x hm h1)
            (ND2 x (hG.once x (hsnreg x h1)))
        · exact ND3 x (hlreg x h1).2 (fun e he hm => by
            have := hG.regs x (hentreg e he x hm); have := (hlreg x h1).1; omega)
            (ND2 x (NoDef.of_ge hok (hlreg x h1).1))
        · exact NoDef.of_ge ok3S h1.1)
      fam := lerf_famP (s3 := s3) (s' := ⟨g', s3.soft, s3.sofp⟩) hok hso2 hsp2 hc2 (by rw [hre2]; exact hre1) U2
          (fun x hx => by
            rw [hbt0] at hx
            simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, hG.th_args] at hx)
          hp0
          (fun y hy => by rw [hre2]; exact hlreg y hy) (fun y hy => hG.regs y (hsnreg y hy))
          (fun h2 hl2 hGF2 hPF2 => FamHome.atLerfWalkS laz.ents s2 s3 h2 hw wpre hl2
            (fun e he hp => ⟨fun o' c hc => Own.noHome (hG.own.ent ⟨e.o, e.sure, A 0, whole⟩ (hentm e he))
                (hentso e he (by rw [← hsp2]; exact hp)) o' c (by rw [← hso2]; exact hc),
              fun y hy => hGF2 y (Or.inr ⟨e, he, hp, hy⟩)⟩)
            hPF2)
          ok3S sw.re_le hsoL ok5S rfl (hc5.trans hc4) (hbo5.trans hbo4)
          (by
            rw [sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun hT => by
              rcases hWT _ hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
              · have := hentlt e he; omega
              · obtain ⟨_, _, hlt, _⟩ := hbond e he p hp
                omega), U2, if_pos rfl])
          hbN frB (fun p hp x hx => (C.kregs p hp x hx).imp id (Or.imp id (·.1)))
          (fun x hx => (C.regs x hx).imp id (Or.imp id (·.1)))
      names := lerf_names (s3 := s3) (s' := ⟨g', s3.soft, s3.sofp⟩) hok hso2 hc2
          (by rw [hre2]; exact hre1) (by rw [hbo2]; omega) U2
          (fun x hx => by
            rw [hbt0] at hx
            simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, hG.th_args] at hx)
          (fun y hy => by rw [hre2]; exact hlreg y hy)
          (fun ep x hx hxl hxz hep hne hq => Quiet.atLerfWalkS hxl laz.ents s2 s3 hw wpre hx
            (fun e he hm => hxz (hentreg e he x hm)) hep (fun e he _ => hne e he) hq)
          ok3S sw.re_le ok5S rfl (hc5.trans hc4) (hbo5.trans hbo4)
          (by
            rw [sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun hT => by
              rcases hWT _ hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
              · have := hentlt e he; omega
              · obtain ⟨_, _, hlt, _⟩ := hbond e he p hp
                omega), U2, if_pos rfl])
          hbN frB (fun p hp x hx => (C.kregs p hp x hx).imp id (Or.imp id (·.1)))
      soft := hsoL
      sofp_old := fun x hx => by
        show HoonMap.get s3.sofp x = HoonMap.get s.sofp x
        rw [W.sofp_out x (fun e he => hx ⟨e.o, e.sure, A 0, whole⟩ (hentm e he)), hsp2]
      sofp_sub := fun l p hl => by
        have hl' : HoonMap.get s3.sofp l = some p := hl
        by_cases hx : ∀ e ∈ laz.ents, e.o ≠ l
        · rw [W.sofp_out l hx, hsp2] at hl'; exact hl'
        · have hex : ∃ e ∈ laz.ents, e.o = l :=
            Classical.byContradiction fun hne => hx fun e he heq => hne ⟨e, he, heq⟩
          obtain ⟨e, he, rfl⟩ := hex
          rw [W.sofp_in e he] at hl'; cases hl'
      sofp_in := fun q hq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact W.sofp_in e he
      breg := fun j c hc b b' hb hb' => by
        have hj : j < s.g.bo := hok.key_lt hc
        have hb2 : HoonMap.get (unpM g') j = some b' := hb'
        rw [frB j (Nat.ne_of_lt hj) (by omega)] at hb2
        obtain ⟨K0, e0, r0⟩ := W.breg j c (by rw [hso2]; exact hc) b b'
          (by rw [U2, if_neg (Nat.ne_of_lt hj)]; exact hb) hb2
        refine ⟨K0, e0, fun p hp y hy => ?_⟩
        rcases r0 p hp y hy with h | ⟨e, he, sp, hsp, ho, hy'⟩
        · exact Or.inl h
        · exact Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, hentm e he, sp, by rw [← hsp2]; exact hsp, ho, hy'⟩
      th_eq := by show jmp0 g1.bo = jmp0 s.g.bo; rw [hbo1]
      ents := rfl
      lok := rfl
      bo_lt := by show s.g.bo < g'.bo; omega
      re_le := by show s.g.re ≤ g'.re; omega
      tags := fun x hx => by
        show HoonMap.get g'.tags x = _
        rw [sa.tags x (by omega), ht4, sw.tags x (by rw [hbo2]; omega), ht2]
      frame := fun x hx hq hsb => fr x hx (fun hT => by
        rcases hWT x hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
        · exact hq ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) heq
        · exact hsb ⟨⟨e.o, e.sure, A 0, whole⟩, hentm e he, p, hp, Or.inl heq⟩)
      keep := keepG
      front := frontG
      blk := ⟨_, hbN, hp0⟩
      regs := fun x hx => by
        show (s.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned) ∧ x < g'.re
        rcases C.regs x hx with h1 | h1 | h1
        · have := hG.regs x (hsnreg x h1); exact ⟨Or.inr h1, by omega⟩
        · have := hlreg x h1; exact ⟨Or.inl this.1, by omega⟩
        · exact ⟨Or.inl (by omega), by omega⟩
      nodup := C.nodup
      ncond := fun x hx => by
        show HoonMap.get g'.cond x = none
        rw [hc5]; exact (hcn x (C.regs x hx)).2
      cond := fun k e hk => by
        have hk' : HoonMap.get s3.g.cond k = some e := by rw [← hc4, ← hc5]; exact hk
        rcases sw.cond_new k e hk' with h1 | ⟨a, _, _, e', he', r⟩
        · exact Or.inl (by rw [← hc2]; exact h1)
        · refine Or.inr ⟨by rw [hre2] at a; omega, ⟨e'.o, e'.sure, A 0, whole⟩, hentm e' he', ?_⟩
          rcases r with ⟨_, htag⟩ | ⟨p, hp, htag⟩
          · exact Or.inl (by rw [← ht2]; exact htag)
          · exact Or.inr ⟨p, by rw [← hsp2]; exact hp, by rw [← ht2]; exact htag⟩
      cond_old := fun k hk => by
        show HoonMap.get g'.cond k = _
        rw [hc5, hc4, sw.cond_old k (by rw [hre2]; omega), hc2]
      lax := cr.laxIn false hlaxs hlx
      norm := (cr.norm hnorm hlnorm).1
      normB := cr.normB hnorm hlnorm hnormB (alloc_noBNN lo s.g g1 l hal)
      jumps := fun t ht hn hj => by
        have h1 : NoJmp (⟨g1, s.soft, s.sofp⟩ : GenSf TM) t := hj.same (by rw [hg1]) rfl
        have h2 : NoJmp s2 t := by rw [hs2]; exact h1.emit _ (by simp [finTargets]; exact hn)
        have h3 : NoJmp s3 t := ⟨sw.jmp t (by rw [hbo2]; omega) h2.blk,
          fun o e he => h2.out o e (by rw [← W.soft]; exact he)⟩
        have h4 : NoJmp (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) t := h3.same (by rw [C.rest]) rfl
        exact sa.noJmp (by rw [hbo4]; omega) h4
      edges := by
        have e1 : EJ s.g.bo s (⟨g1, s.soft, s.sofp⟩ : GenSf TM) (fun t => t = th.there) :=
          EJ.same hok.elt _ (by rw [hg1]) rfl
        have e2 : EJ g1.bo (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s2 (fun t => t = th.there) := by
          rw [hs2]
          exact EJ.emit hok1 _ (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)
        have e3 : EJ s2.g.bo s2 s3 (fun _ => False) := sw.ej hok2 W.soft _
        have e4 : EJ s3.g.bo s3 (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) (fun _ => False) :=
          EJ.same ok3S.elt _ (by rw [C.rest]) rfl
        have e5 : EJ g4.bo (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) ⟨g', s3.soft, s3.sofp⟩ (fun _ => False) :=
          sa.ej (s := ⟨g4, s3.soft, s3.sofp⟩) (s' := ⟨g', s3.soft, s3.sofp⟩) ok4S rfl _
        exact (((e1.trans e2 (Nat.le_of_eq hbo1.symm) (fun t h => Or.inl ⟨by rw [h]; exact ht, h⟩)).trans e3
          (by rw [hbo2]; omega) (fun _ hf => hf.elim)).trans e4 (by omega) (fun _ hf => hf.elim)).trans e5
          (by rw [hbo4]; omega) (fun _ hf => hf.elim)
      nojmp := by
        have h1 : NoJmp (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s.g.bo := NoJmp.of_ge hok1 (Nat.le_of_eq hbo1)
        have h2 : NoJmp s2 s.g.bo := by rw [hs2]; exact h1.emit _ (by simp [finTargets]; omega)
        have h3 : NoJmp s3 s.g.bo := ⟨sw.jmp s.g.bo (by rw [hbo2]; omega) h2.blk,
          fun o e he => h2.out o e (by rw [← W.soft]; exact he)⟩
        have h4 : NoJmp (⟨g4, s3.soft, s3.sofp⟩ : GenSf TM) s.g.bo := h3.same (by rw [C.rest]) rfl
        exact sa.noJmp (by rw [hbo4]; omega) h4
      run := ?_ }
  intro σ w v f rs hW hN hRA hLA hparts
  -- the one need holds the noun
  have hfit : fits l v = true := by rw [fits_ord, hlord]; exact hparts
  obtain ⟨cf, hcf⟩ : ∃ cf, cf = copyForm f ned K v := ⟨_, rfl⟩
  have hsome := fillNeed_isSome cf l v (HoonMap.empty : Regs)
  rw [hfit] at hsome
  obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 hsome
  have hholds : Holds l v ml := holds_fill cf l v _ ml hml hlnd
  obtain ⟨F, hF⟩ := W.sem v ml hholds
  refine ⟨glueF F laz.ents cf, ?_⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = glueF F laz.ents cf := ⟨_, rfl⟩
  rw [← hf']
  have hf'sn : ∀ y ∈ flattenNeed laz.sure.ned, f'.isWhole y = cf.isWhole y ∧ f'.rest y = cf.rest y :=
    fun y hy => by rw [hf']; exact glueF_out F cf y laz.ents (fun e he hin => hesn e he y hin hy)
  have hf'e : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned,
      f'.isWhole y = (F e.o).isWhole y ∧ f'.rest y = (F e.o).rest y :=
    fun e he y hy => by rw [hf']; exact glueF_in F cf y laz.ents hepw e he hy
  -- the reference side from the hop block
  have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
  have hRA' : RidersApart ((laz, v, f') :: rs) :=
    (ridersApart_iff ((laz, v, f') :: rs)).2 ((ridersApart_iff ((laz, A 0, whole) :: rs)).1 hRA)
  have hE : ∀ q ∈ ridersE ((laz, v, f') :: rs), q.o < s.g.bo := by
    intro q hq
    rw [ridersE_cons] at hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨q', hq', ho, _⟩ := entries_o h
      rw [← ho]; exact (hG.ent q' hq').lt hok
    · exact hN.ridersE_lt hok q h
  show RunS (gul := gul) w ⟨g', s3.soft, s3.sofp⟩ (jmp0 s.g.bo)
    (riders s.g.bo (((⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS), v, f) :: rs)) = _
  rw [← hop_law hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  show runSoft w.O (unpM (emitS s ⟨[], [], Termin.hop th⟩).g)
      (softX w.O gul (emitS s ⟨[], [], Termin.hop th⟩)
        ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames) gul w.st w.store w.trace (jmp0 s.g.bo) =
    runSoft w.O (unpM g')
      (softX w.O gul (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) gul w.st
      w.store w.trace (jmp0 s.g.bo)
  -- the hooks: nothing at the new block, the same at the block of a bond
  have n1 : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hso0 : HoonMap.get s.soft s.g.bo = none := hok.soft_none (Nat.le_refl _)
  have inR : ∀ {x : Nat}, HoonMap.get s.soft x = none →
      (softX w.O gul (emitS s ⟨[], [], Termin.hop th⟩)
        ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames)).Inert x :=
    fun h => softX_inert (s := emitS s ⟨[], [], Termin.hop th⟩) h
  have inL : ∀ {x : Nat}, HoonMap.get s.soft x = none →
      (softX w.O gul (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames)).Inert x :=
    fun h => softX_inert (s := (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)) (by
      show HoonMap.get s3.soft _ = none
      rw [hsoL]; exact h)
  have UR : ∀ x, HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) x =
      if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x := by
    intro x; rw [hbt0]; exact get_unpM_emitS s _ x
  have hokh : StOK (emitS s ⟨[], [], Termin.hop th⟩) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have hbR : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) s.g.bo = some bt0 := by
    rw [UR, if_pos rfl]
  have hregR : RegsBelow s.g.re bt0 := unpM_regs hokh hbR
  -- the registers of the riders and of the other frames
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  have outR : ∀ t, ∀ e ∈ riders t rs, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro t e he x hx
    obtain ⟨r, hr, hin⟩ := riders_regs he
    exact ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (hin x hx), fun hl => hRl r hr x hl (hin x hx)⟩
  have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := fun e he x hx =>
    ⟨((hW.frames e he).2 x hx).1, ((hW.frames e he).2 x hx).2 laz (by simp)⟩
  have outM : ∀ (x : Nat), ∀ e ∈ (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y < s.g.re ∧ y ∉ lazyRegs laz := by
    intro x e he y hy
    rcases List.mem_append.1 he with he | he
    · exact outR s.g.bo e (List.mem_filter.1 he).1 y hy
    · exact outF e (List.mem_filter.1 he).1 y hy
  have outMl : ∀ (x : Nat), ∀ e ∈ (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y ∉ flattenNeed l := fun x e he y hy hl => by
    have h1 := (outM x e he y hy).1
    have h2 := (hlreg y hl).1
    omega
  have hridle : ∀ q ∈ riders s.g.bo rs, q.o ≤ s.g.bo := by
    intro q hq
    simp only [riders, List.mem_flatMap] at hq
    obtain ⟨r, hr, hq⟩ := hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · obtain ⟨q', hq', ho, _⟩ := entries_o hq
      have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
      omega
  -- the requests at each block
  have hentne : ∀ q ∈ entries v laz f', q.o ≠ s.g.bo := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact Nat.ne_of_lt (hentlt e he)
  have habout : about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f =
      [⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩] := rfl
  have fqo : ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames).filter (·.o == s.g.bo) =
      ⟨s.g.bo, laz.sure, v, f'⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo)) := by
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨s.g.bo, laz.sure, v, f'⟩ : Req)]
    show _ :: List.filter (fun (x : Req) => x.o == s.g.bo) _ = _
    rw [List.filter_append, List.filter_append, filter_o_nil hentne, List.nil_append]
  have fq'o : ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames).filter
      (·.o == s.g.bo) = ⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ : Req), List.filter_append]
  have fqx : ∀ x, x ≠ s.g.bo → ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames).filter (·.o == x) =
      (entries v laz f').filter (·.o == x) ++
        ((riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x hx
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
      List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ s.g.bo →
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames).filter (·.o == x) =
        (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have hStable : Stable s.g.re (Pin l ml) := by
    intro a a' ha hab y hy
    rw [hab y (hlreg y hy).1]; exact ha y hy
  -- the new code holds the blocks of the walk, and no request is at one of them
  have hExt : Ext s2.g s3.g (unpM g')
      (softX w.O gul (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) := by
    intro y hy1 hy2
    rw [hbo2] at hy1
    have hyo : y ≠ s.g.bo := by omega
    refine ⟨frB y hyo hy2, filter_o_nil (fun q hq => ?_), inL (hok.soft_none (by omega))⟩
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · rw [habout] at hq
        rw [List.mem_singleton.1 hq]; exact Ne.symm hyo
      · have := hridle q hq; omega
    · have := bF q hq; omega
  -- the entry of the new block
  have hentry : EntryRel w.O gul s.g.re (Pin l ml) K w.st w.trace
      (fills w.store (⟨s.g.bo, laz.sure, v, f'⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))))
      w.store (⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) := by
    have hap : ∀ q ∈ (riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo),
        ∀ x ∈ flattenNeed q.sur.ned, x < s3.g.re ∧ x ∉ flattenNeed laz.sure.ned ∧ x ∉ flattenNeed l := by
      intro q hq x hx
      have := outM s.g.bo q hq x hx
      exact ⟨by omega, fun h => this.2 (hsnreg x h), outMl s.g.bo q hq x hx⟩
    have hce := copy_entry C hndsl hltsl laz.sure.lok (HoonSet.empty : LS) v s.g.bo f _ hap w.O gul w.st
      w.trace w.store w.store (Agree.refl _ _)
    rw [uni_empty, ← hcf] at hce
    have h1 := entryRel_more (N := s.g.re) (N' := s3.g.re) (by omega)
      (fun y hy => ⟨(hlreg y hy).1, by have := (hlreg y hy).2; omega⟩) hml
      ⟨s.g.bo, ⟨laz.sure.ned, laz.sure.lok⟩, v, cf⟩ _ (outMl s.g.bo) w.O gul K w.st w.trace w.store w.store _
      hce
    have hq : fills w.store (⟨s.g.bo, laz.sure, v, f'⟩ ::
          ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) =
        fills w.store (⟨s.g.bo, ⟨laz.sure.ned, laz.sure.lok⟩, v, cf⟩ ::
          ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) := by
      rw [fills_cons, fills_cons, fillReq_congr w.store s.g.bo s.g.bo laz.sure v f' cf hf'sn]
      all_goals rfl
    rw [hq]; exact h1
  refine runSoft_step_rel (R := fun a a' => Agree s.g.re a a' ∧ Pin l ml a')
    (J := fun j => j ∈ Opt.getJmps bt0.fin) (j := ⟨[], s.g.bo⟩) (j' := ⟨[], s.g.bo⟩) hbR hbN ?_ ?_
  · rw [stepX_inert (j := ⟨[], s.g.bo⟩) (inR hso0), stepX_inert (j := ⟨[], s.g.bo⟩) (inL hso0),
      blockStep_nopar w.O gul _ hp0, blockStep_nopar w.O gul ⟨bt0.par, K ++ bt0.body, bt0.fin⟩ hp0,
      fqo, fq'o]
    exact blockRest_pre hStable w.O gul bt0 K hregR.body hregR.fin _ _ w.st w.trace w.store w.store hentry
  · intro st1 a a' tr1 j1 hR hJ
    obtain ⟨hj1, hj1a⟩ := hj0 j1 hJ
    refine runSoft_lead (fun j => j.there < s.g.bo ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re)
      (fun a a' => Agree s.g.re a a' ∧ Pin l ml a') ?_ st1 a a' tr1 j1
      ⟨by rw [hj1]; exact ht, by rw [hj1a]; intro r hr; cases hr⟩ hR
    intro j hC st m m' tr hRm
    obtain ⟨hjlt, hjargs⟩ := hC
    have hjo : j.there ≠ s.g.bo := Nat.ne_of_lt hjlt
    cases hbj : HoonMap.get (unpM s.g) j.there with
    | none =>
      have hne : ¬ WalkT s2 laz.ents j.there := fun hT => by
        rcases hWT _ hT with ⟨e, he, hn, heq⟩ | ⟨e, he, p, hp, heq⟩
        · rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) with ⟨h1, _⟩ | h1
          · have h1' : (HoonMap.get (unpM s.g) e.o).isSome = true := h1
            rw [heq, hbj] at h1'; cases h1'
          · rw [hn] at h1; cases h1
        · obtain ⟨_, _, _, hb⟩ := hbond e he p hp
          rw [heq, hbj] at hb; cases hb
      refine Or.inl ⟨?_, ?_⟩
      · rw [UR, if_neg hjo, hbj]; rfl
      · rw [runSoft_eq, fr j.there hjlt hne, hbj]; rfl
    | some b =>
      have hR1 : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) j.there = some b := by
        rw [UR, if_neg hjo]; exact hbj
      have hregb : RegsBelow s.g.re b := unpM_regs hok hbj
      obtain ⟨rank, hrank, _⟩ := hok.acyc
      have htl := unpM_targets hok rank hrank hbj
      have hcl : ∀ j' ∈ Opt.getJmps b.fin, j'.there < s.g.bo ∧ ∀ r ∈ j'.args.filterMap id, r < s.g.re :=
        fun j' hj' => ⟨(htl.2 j'.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj')).1,
          fun r hr => hregb.fin r (jmpRegs_finRegs hj' r hr)⟩
      obtain ⟨b', hb', hpar'⟩ := keepG j.there b hbj
      cases hsoj : HoonMap.get s.soft j.there with
      | some ej =>
        -- the block of a bond: it holds no entry; the code side has the moves of the walk in front of its body,
        -- and the reference side has the nouns of the entries at its labels among those that it cuts
        obtain ⟨Kj, hKj, MJ⟩ := W.bond j.there ej (by rw [hso2]; exact hsoj)
        have hbL : HoonMap.get (unpM g') j.there = some ⟨b.par, Kj ++ b.body, b.fin⟩ := by
          rw [frB j.there hjo (by omega)]
          exact hKj b (by rw [U2, if_neg hjo]; exact hbj)
        have hE0 : (entries v laz f').filter (·.o == j.there) = [] := filter_o_nil (fun q hq heq => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
          have heq' : e.o = j.there := heq
          rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) with ⟨_, h1⟩ | h1
          · have h1' : HoonMap.get s.soft e.o = none := h1
            rw [heq', hsoj] at h1'; cases h1'
          · have h2 : HoonMap.get s.sofp e.o = none := hok.not_label (by rw [heq', hbj]; rfl)
            have h1' : (HoonMap.get s.sofp e.o).isSome = true := h1
            rw [h2] at h1'; cases h1')
        -- the labels of the state after `+lerf`
        have nL : HoonMap.get s3.sofp s.g.bo = none := by
          rw [W.sofp_out s.g.bo (fun e he h => by have := hentlt e he; omega), hsp2]; exact n1
        have hLsame : ∀ q ∈ riders s.g.bo rs ++ w.frames, HoonMap.get s3.sofp q.o = HoonMap.get s.sofp q.o := by
          intro q hq
          by_cases hx : ∃ e ∈ laz.ents, e.o = q.o
          · obtain ⟨e, he, heq⟩ := hx
            rw [← heq, W.sofp_in e he]
            cases hp : HoonMap.get s.sofp e.o with
            | none => rfl
            | some p =>
              exfalso
              have hla := hLA ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) (by
                show (HoonMap.get s.sofp e.o).isSome = true
                rw [hp]; rfl)
              rcases List.mem_append.1 hq with hq | hq
              · rcases mem_riders hq with h1 | h1
                · have := hentlt e he; omega
                · exact hla q (List.mem_append_left _ h1) heq.symm
              · exact hla q (List.mem_append_right _ hq) heq.symm
          · rw [W.sofp_out q.o (fun e he h => hx ⟨e, he, h⟩), hsp2]
        have hnolax : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true := by
          intro e he p hp
          obtain ⟨c, hc, _, _⟩ := hbond e he p hp
          exact (hpc ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) p hp c hc).1
        have hpR : pend (emitS s ⟨[], [], Termin.hop th⟩)
            ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames) j.there =
            (pend s (riders s.g.bo rs ++ w.frames) j.there).map fun R => softG s j.there v laz.ents ++ R := by
          rw [pend_sofp (s' := emitS s ⟨[], [], Termin.hop th⟩) (s := s) rfl, about_eq, List.cons_append,
            List.cons_append, pend_cons_none n1, List.append_assoc, pend_append]
          have := pend_entries s j.there v f' laz.ents hnolax
          rw [show entries v laz f' = laz.ents.map (fun e => (⟨e.o, e.sure, v, f'⟩ : Req)) from rfl, this]
          rfl
        have hpL : pend (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)
            ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) j.there =
            pend s (riders s.g.bo rs ++ w.frames) j.there := by
          rw [habout, List.cons_append, List.nil_append, List.cons_append,
            pend_cons_none (s := (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)) nL]
          exact pend_congr (s' := (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)) (s := s) hLsame j.there
        have hRFreg : ∀ ts, pend s (riders s.g.bo rs ++ w.frames) j.there = some ts → ∀ t ∈ ts,
            ∀ x ∈ flattenNeed t.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
          intro ts hts t ht x hx
          obtain ⟨q, hq, hn⟩ := pend_regs hts t ht
          rw [hn] at hx
          rcases List.mem_append.1 (mem_labs hq) with hq | hq
          · exact outR s.g.bo q hq x hx
          · exact outF q hq x hx
        have hGreg : ∀ x, TReg (softG s j.there v laz.ents) x →
            ∃ e ∈ laz.ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = j.there ∧ x ∈ flattenNeed e.sure.ned :=
          fun x hx => softG_treg hx
        refine lead_hookK hStable (fun x => x < s.g.bo) _ j b Kj hR1 hbL hregb hjargs hcl
          (fun j' h1 h2 => ⟨h1, by rw [h2]; intro r hr; cases hr⟩) ?_ st m m' tr hRm.1 hRm.2 ?_
        · refine softX_respK hStable w.O gul (s := emitS s ⟨[], [], Termin.hop th⟩)
            (s' := (⟨g', s3.soft, s3.sofp⟩ : GenSf TM)) (o := j.there) (e := ej) (K := Kj)
            (G := softG s j.there v laz.ents) hsoj
            (by show HoonMap.get s3.soft j.there = some ej; rw [hsoL]; exact hsoj)
            (fun x hx => unproxy_congr (by
              show HoonMap.get g'.cond x.1 = HoonMap.get s.g.cond x.1
              have := (hok.soft.req j.there ej hsoj x hx).1
              rw [hc5, hc4, sw.cond_old x.1 (by rw [hre2]; omega), hc2]))
            (by rw [hpR, hpL])
            (fun x hx => unproxy_lt hok (hok.soft.req j.there ej hsoj x hx).1)
            (hok.soft.regs j.there ej hsoj).1 (hok.soft.regs j.there ej hsoj).2
            (fun x hx => (hok.soft.req j.there ej hsoj x hx).2)
            (fun ts hts t ht x hx => (hRFreg ts (by rw [← hpL]; exact hts) t ht x hx).1)
            (by
              have := MJ v ml hholds
              rw [softG_congr (s := s) (s' := s2) j.there v laz.ents (fun e _ => by rw [hsp2])] at this
              exact this)
            (fun x hx y hy hxy => by
              obtain ⟨e, he, p, hp, hpj, hxe⟩ := hGreg x hx
              exact (hpc ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) p hp ej (by rw [hpj]; exact hsoj)).2 y hy x hxe
                hxy)
            (fun ts hts x hx ⟨t, ht, hxt⟩ => by
              obtain ⟨e, he, p, hp, hpj, hxe⟩ := hGreg x hx
              exact (hRFreg ts (by rw [← hpL]; exact hts) t ht x hxt).2 (hentreg e he x hxe))
            (fun j' => j'.there < s.g.bo ∧ j'.args = []) (fun hk => ⟨hok.soft.out j.there ej hsoj hk, rfl⟩)
        · intro a0 a0' hA hP
          rw [fqx j.there hjo, fq'x j.there hjo, hE0, List.nil_append]
          have hfr := FRel.fills (N := s.g.re)
            ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) hA
          unfold EntryRel
          cases e1 : fills a0 ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
          | none =>
            rw [e1] at hfr
            exact Or.inl (FRel.none_left hfr)
          | some a2 =>
            rw [e1] at hfr
            obtain ⟨a2', e2, hA2⟩ := FRel.some_left hfr
            have hP2 : Pin l ml a2' := fun y hy => by
              rw [fills_get _ a0' a2' e2 y (fun q hq hin => outMl j.there q hq y hin hy)]
              exact hP y hy
            exact ⟨a2', a2', e2, rfl, hA2, hP2⟩
      | none =>
      refine lead_step hStable _ j b b' hR1 hb' hpar' hregb hjargs hcl (inR hsoj) (inL hsoj)
        st m m' tr hRm.1 hRm.2 ?_
      intro a0 a0' hA hP
      rw [fqx j.there hjo, fq'x j.there hjo]
      have hsw : fills a0 ((entries v laz f').filter (·.o == j.there) ++
            ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there))) =
          fills a0 (((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) ++
            (entries v laz f').filter (·.o == j.there)) :=
        fills_swap _ _ a0 (fun q hq e he y hy hy' =>
          (outM j.there e he y hy').2 (entries_regs (List.mem_filter.1 hq).1 y hy))
      rw [hsw, fills_append]
      have hfr := FRel.fills (N := s.g.re)
        ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) hA
      cases e1 : fills a0 ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
      | none =>
        rw [e1] at hfr
        cases e2 : fills a0' ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
        | some y => rw [e2] at hfr; exact hfr.elim
        | none => exact Or.inl e2
      | some a2 =>
        rw [e1] at hfr
        obtain ⟨a2', e2, hA2⟩ := FRel.some_left hfr
        have hP2 : Pin l ml a2' := fun y hy => by
          rw [fills_get _ a0' a2' e2 y (fun q hq hin => outMl j.there q hq y hin hy)]
          exact hP y hy
        show LeadRel w.O gul _ _ _ s.g.re (Pin l ml) b' b st tr
          (fills a2 ((entries v laz f').filter (·.o == j.there))) a0' _
        by_cases hent : ∃ e ∈ laz.ents, e.o = j.there
        · -- the block of an entry: the gate's law
          obtain ⟨e, he, heq⟩ := hent
          have hE1 : (entries v laz f').filter (·.o == j.there) = [⟨e.o, e.sure, v, f'⟩] := by
            rw [← heq]; exact ents_filter_one v f' laz.ents hk e he
          rw [hE1]
          have hfe : fills a2 [⟨e.o, e.sure, v, f'⟩] = fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ := by
            rw [fills_cons, fillReq_congr a2 e.o e.o e.sure v f' (F e.o) (hf'e e he)]
            cases fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ <;> rfl
          rw [hfe]
          have hb2 : HoonMap.get (unpM s2.g) e.o = some b := by
            rw [U2, heq, if_neg hjo]; exact hbj
          have hn2 : HoonMap.get s2.sofp e.o = none := by
            rw [hsp2]; exact hok.not_label (by rw [heq, hbj]; rfl)
          obtain ⟨b3, hb3, R3⟩ := hF e he hn2 b hb2
          have hb'3 : b' = b3 := by
            have h5 := frB j.there hjo (by omega)
            rw [h5, ← heq, hb3] at hb'
            exact (Option.some.inj hb').symm
          subst hb'3
          have R := R3 w.O gul (unpM g') _ _ hExt st tr a2 a2' hA2 hP2
          unfold LeadRel
          cases e3 : fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ with
          | none => rw [e3] at R; exact Or.inr ⟨a2', e2, R⟩
          | some a3 =>
            rw [e3] at R
            obtain ⟨a3', hp, hA3, hP3⟩ := R
            exact ⟨a2', a3', e2, hp, hA3, hP3⟩
        · -- another block: the same content
          have hE0 : (entries v laz f').filter (·.o == j.there) = [] := filter_o_nil (fun q hq heq => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
            exact hent ⟨e, he, heq⟩)
          rw [hE0]
          have hb'b : b' = b := by
            have h5 := fr j.there hjlt (fun hT => by
              rcases hWT _ hT with ⟨e, he, _, heq⟩ | ⟨e, he, p, hp, heq⟩
              · exact hent ⟨e, he, heq⟩
              · obtain ⟨c, hc, _, _⟩ := hbond e he p hp
                rw [heq, hsoj] at hc; cases hc)
            rw [h5, hbj] at hb'
            exact (Option.some.inj hb').symm
          subst hb'b
          have hfn : fills a2 [] = some a2 := rfl
          rw [hfn]
          unfold LeadRel
          exact ⟨a2', a2', e2, Path.refl _ _ _ _ _ _ _ _ _, hA2, hP2⟩

end Formalization.SkaModel.RunSpec
