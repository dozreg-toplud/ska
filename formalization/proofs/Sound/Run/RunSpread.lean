import proofs.Sound.Run.RunDirect

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# A product received in parts: what `+spread` leaves, and the ops that receive

* `NedOf ret n`: the need `n` has the pairs of the shape `ret` and a register at each leaf.  A noun with the parts
  of `ret` fills it, and its registers, in the order of `+flatten-need`, hold the parts (`fillNeed_ret`).
* `SpreadPostS`: what `+spread` leaves, as a step from the goal's need to the need of the parts at a new block.  At
  the shape `~` it is what `+kerf` leaves.  `SpreadLaw` is the law of `+spread`: a statement here, proven behind
  the law of `+split` and passed to the laws of the direct calls.
* `takeCall_rtls`: the call op of a callee that returns in the parts of `ret`, with the `%rtl` ops behind it, stores
  the parts in the registers.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The need of the parts -/

/-- The need `n` has the pairs of the shape `ret`, and one register at each leaf. -/
def NedOf : Rets → Need → Prop
  | Rets.one, Need.this _ => True
  | Rets.pair p q, Need.pair a b => NedOf p a ∧ NedOf q b
  | _, _ => False

theorem NedOf.one {n : Need} (h : NedOf Rets.one n) : ∃ r, n = Need.this r := by
  cases n with
  | this r => exact ⟨r, rfl⟩
  | _ => exact h.elim

theorem NedOf.pair {p q : Rets} {n : Need} (h : NedOf (Rets.pair p q) n) :
    ∃ a b, n = Need.pair a b ∧ NedOf p a ∧ NedOf q b := by
  cases n with
  | pair a b => exact ⟨a, b, rfl, h.1, h.2⟩
  | _ => exact h.elim

theorem NedOf.size : ∀ {ret : Rets} {n : Need}, NedOf ret n → (flattenNeed n).length = ret.size
  | Rets.one, n, h => by obtain ⟨r, rfl⟩ := h.one; rfl
  | Rets.pair p q, n, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.pair
    show (flattenNeed a ++ flattenNeed b).length = p.size + q.size
    rw [List.length_append, ha.size, hb.size]

theorem Rets.size_pos : ∀ (ret : Rets), 0 < ret.size
  | Rets.one => Nat.one_pos
  | Rets.pair p q => Nat.lt_of_lt_of_le (Rets.size_pos p) (Nat.le_add_right _ _)

theorem Rets.parts_length : ∀ {ret : Rets} {v : Noun} {vs : List Noun}, ret.parts v = some vs →
    vs.length = ret.size
  | Rets.one, v, vs, h => by
    have h' : some [v] = some vs := by cases v <;> exact h
    cases h'; rfl
  | Rets.pair _ _, Noun.atom _, vs, h => by cases h
  | Rets.pair p q, Noun.cell a b, vs, h => by
    have h' : ((Rets.parts p a).bind fun x => (Rets.parts q b).map fun y => x ++ y) = some vs := h
    cases hp : Rets.parts p a with
    | none => rw [hp] at h'; cases h'
    | some x =>
      cases hq : Rets.parts q b with
      | none => rw [hp, hq] at h'; cases h'
      | some y =>
        rw [hp, hq] at h'
        cases h'
        show (x ++ y).length = p.size + q.size
        rw [List.length_append, Rets.parts_length hp, Rets.parts_length hq]

theorem storeParts_append : ∀ (a b : List Nat) (x y : List Noun) (m : Regs), a.length = x.length →
    storeParts (a ++ b) (x ++ y) m = storeParts b y (storeParts a x m)
  | [], b, [], y, m, _ => rfl
  | r :: a, b, v :: x, y, m, h => storeParts_append a b x y (store r v m) (Nat.succ.inj h)

/-- **A noun with the parts of a shape fills a need of the shape**: the registers of the need receive the parts, in
their order. -/
theorem fillNeed_ret (f : Form) : ∀ {ret : Rets} {n : Need} {v : Noun} {vs : List Noun} (m : Regs), NedOf ret n →
    ret.parts v = some vs → fillNeed f n v m = some (storeParts (flattenNeed n) vs m)
  | Rets.one, n, v, vs, m, h, hv => by
    obtain ⟨r, rfl⟩ := h.one
    have h' : some [v] = some vs := by cases v <;> exact hv
    cases h'
    rw [fillNeed_this]; rfl
  | Rets.pair _ _, _, Noun.atom _, vs, m, _, hv => by cases hv
  | Rets.pair p q, n, Noun.cell x y, vs, m, h, hv => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.pair
    have h' : ((Rets.parts p x).bind fun u => (Rets.parts q y).map fun w => u ++ w) = some vs := hv
    cases hp : Rets.parts p x with
    | none => rw [hp] at h'; cases h'
    | some u =>
      cases hq : Rets.parts q y with
      | none => rw [hp, hq] at h'; cases h'
      | some w =>
        rw [hp, hq] at h'
        cases h'
        simp only [fillNeed, fillNeed_ret f m ha hp]
        show fillNeed f b y (storeParts (flattenNeed a) u m) = _
        rw [fillNeed_ret f _ hb hq]
        show _ = some (storeParts (flattenNeed a ++ flattenNeed b) (u ++ w) m)
        rw [storeParts_append _ _ _ _ _ (by rw [ha.size, Rets.parts_length hp])]

/-! ## 2. What `+spread` leaves -/

/-- **What `+spread` leaves**, from the state `s` to `s'`, for the `next` of the need `laz` and the target `th` and
a product of the shape `ret`: a step from the goal's need to the need `pn` of the parts at the new block `out`
(`PostN`), the registers of the parts new.  The run from `out` with the parts of `v` is the run of the old code
from `th` with the need about `v`, met in ONE form `F` for every world, product and rider list.
`F` is not `whole`: at the shape `[%c ~ ~]`, the need `[%lax 2 3 [%this 4] [%this 5]]` and a target that returns register 2,
`+split` meets the `%lax` in parts (the flag is 1), and the form `whole` would put 0 there. -/
structure SpreadPostS (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (ret : Rets) (pn : Need)
    (out : Nat) (gul : Noun := A 0) : Prop where
  ned : NedOf ret pn
  post : PostN s s' laz th region ⟨ofSure ⟨pn, HoonSet.empty⟩, jmp0 out⟩
  out_ge : s.g.bo ≤ out
  regs_ge : ∀ r ∈ flattenNeed pn, s.g.re ≤ r
  /-- no soft call is opened -/
  soft_keys : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none
  unused : ∀ x, x < s.g.re → x ∉ lazyRegs laz → Unused s x → Unused s' x
  run : ∃ F : Form, ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List Rider), (ret.parts v).isSome = true →
    WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart s laz (ridersE rs ++ w.frames) →
    RunSpec.blur (RunS (gul := gul) w s' (jmp0 out) (riders out ((ofSure ⟨pn, HoonSet.empty⟩, v, whole) :: rs))) =
      RunSpec.blur (RunS (gul := gul) w s th (riders th.there ((laz, v, F) :: rs)))

/-- **The law of `+spread`** at the shape `ret`, in the class `G` of needs and from the states `pre`. -/
def SpreadLaw (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop) (ret : Rets) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (s s' : GenSf TM) (regs : List Nat) (out : Nat),
    spreadS ⟨laz, th⟩ ret s = some ((regs, out), s') → pre s → StOK s → GoalN s laz th → G s laz →
    StatPre s (CGoalL.next laz th) region →
    ∃ pn, flattenNeed pn = regs ∧ SpreadPostS (gul := gul) s s' laz th region ret pn out

/-! ## 3. The ops that receive a product in parts -/

theorem rtlLoop_rtls (parts : List Noun) : ∀ (rest : List Nat) (i : Nat) (m : Regs),
    rest.length + i = parts.length →
    rtlLoop parts m (rtlsFrom i rest) = some (storeParts rest (parts.drop i) m, [])
  | [], i, m, _ => rfl
  | r :: rest, i, m, h => by
    have hi : i < parts.length := by simp only [List.length_cons] at h; omega
    show (parts[i]?).bind (fun v => rtlLoop parts (store r v m) (rtlsFrom (i + 1) rest)) = _
    rw [List.getElem?_eq_getElem hi, Option.bind_some,
      rtlLoop_rtls parts rest (i + 1) _ (by simp only [List.length_cons] at h; omega), List.drop_eq_getElem_cons hi]
    rfl

theorem store_store (m : Regs) (k : Nat) (a b : Noun) : store k b (store k a m) = store k b m := by
  unfold store
  apply TreapMap.ext
  intro x
  have e : ∀ (m : Regs) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e]
  simp only [HoonMap.get_put]
  split <;> rfl

/-- **Behind the call op**: the product `v` of the shape `ret`, whole in `r0`, is taken apart into `r0` and the
registers of the `%rtl` ops. -/
theorem takeCall_rtls {ret : Rets} {v : Noun} {vs : List Noun} (hv : ret.parts v = some vs) (r0 : Nat)
    (rest : List Nat) (hl : (r0 :: rest).length = ret.size) (m : Regs) :
    takeCall ret r0 (store r0 v m) (rtls rest) = some (storeParts (r0 :: rest) vs m, []) := by
  cases ret with
  | one =>
    have h' : some [v] = some vs := by cases v <;> exact hv
    cases h'
    have hr : rest = [] := List.length_eq_zero_iff.1 (Nat.succ.inj hl)
    subst hr
    rfl
  | pair p q =>
    have hlen := Rets.parts_length hv
    cases vs with
    | nil => rw [← hlen] at hl; cases hl
    | cons v0 vs =>
      simp only [takeCall]
      rw [show read r0 (store r0 v m) = some v from read_put _ _ _, Option.bind_some, hv, Option.bind_some]
      show rtlLoop (v0 :: vs) (store r0 v0 (store r0 v m)) (rtlsFrom 1 rest) = _
      rw [rtlLoop_rtls (v0 :: vs) rest 1 _ (by rw [hlen, ← hl]; rfl), store_store]
      rfl

end Formalization.SkaModel.RunSpec
