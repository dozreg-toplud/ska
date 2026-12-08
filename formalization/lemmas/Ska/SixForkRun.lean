import lemmas.Ska.CompGenSixNone
import lemmas.Ska.CompDirectMGo

/-!
# The `%6` head forking at the parked goal (track BF1)

`Glue.SixForkPark` asks a `%6` head at the parked goal `[bunt ~ [o ofSure u]]` whose first step is
`+fork` (`ForkStep`, `sixNextForkC`) in `RunG7 (fun _ => True)`: the run re-points the parked block
`o` (`insertHop`: `o -> [brz p] -> k0 / k1 -> join(params of u) -> o2 = old body`), so its front at
`o` is `RepointG` with `FrontRG`.  Here the NEW piece, the entry's `FrontRG`, is proved from the kids'
fronts:

* `movsOf`, `runs_movsOf`: the join's parameter passing as `mov` ops (`evalPassLoop` moves in order).
* **`entA_join`**: a kid block that fills `n` (the kid's half of `u`) and hops with `n`'s registers
  into the join `barg` (parameters `u`, then `hop o2`) has the entry semantics of `u` with `o2`'s body.
* **`entA_repoint`**: a re-pointed block `[hop o1]`, `o1 = [brz rc k0 k1]`, has the entry semantics of
  the kid that the test's value `w` (read from `rc`, held by the input) selects.
* **`frontRG_fork`**: `FrontRG` at the re-pointed label from the final state's layout of the fork
  blocks (`ForkLay`), the witness holding the test's register (`d = this rc`), and the kids' fronts
  under every agreeing program (`KidFronts`).
* **`runG7_sixFork`**: `SixForkPark`'s body (the `%6` head at the parked goal where it forks, in
  `RunG7 (fun _ => True)`) from the NAMED PREMISE `SixForkRest` (the run's frame, `nec`, `sem`, `semB`,
  growth, `ResG`, tags, the fork's layout and the kids' fronts); the front at `o` is proved.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The join's parameter passing as ops**: `mov s d` for each argument `s` and parameter `d`, in
order. -/
def movsOf : List Nat → List Nat → List Pole
  | s :: ss, d :: ds => Pole.mov s d :: movsOf ss ds
  | _, _ => []

section Join
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}

/-- **`evalPassLoop` of register arguments is a run of `mov`s.** -/
theorem runs_movsOf : ∀ (ss ds : List Nat) (R R' : Map (Option Noun)),
    evalPassLoop (ss.map some) ds R = some R' → Runs lib O c gul st t (movsOf ss ds) R R'
  | [], [], R, R', h => by
    simp only [List.map_nil, evalPassLoop, if_true, Option.some.injEq] at h
    subst h; exact Runs.nil R
  | [], _ :: _, R, R', h => by simp [evalPassLoop] at h
  | _ :: _, [], R, R', h => by simp [evalPassLoop] at h
  | s :: ss, d :: ds, R, R', h => by
    simp only [List.map_cons, evalPassLoop] at h
    cases hm : move s d R with
    | none => rw [hm] at h; cases h
    | some R1 =>
      rw [hm, Option.bind_some] at h
      intro rest fin
      rw [movsOf, List.cons_append, execBlob_mov_cons hm]
      exact runs_movsOf ss ds R1 R' h rest fin

/-- The jump of a kid into the join: with `n`'s registers moved into `u`'s (`R1` to `R2`), the hop
into `barg` is the hop into `o2` from `R2`. -/
theorem execBlob_join {n ned : Need} {barg o2 : Nat} {R1 R2 : Map (Option Noun)}
    (hb : HoonMap.get c.blocks barg = some ⟨flattenNeed ned, [], Termin.hop (jmp0 o2)⟩)
    (hj : ∀ x, NMem n x → ¬ NMem ned x)
    (e : evalPassLoop ((flattenNeed n).map some) (flattenNeed ned) R1 = some R2) :
    execBlob lib O c gul st R1 t ⟨[], [], Termin.hop ⟨(flattenNeed n).map some, barg⟩⟩ [] =
      goJ lib O c gul st R2 t (jmp0 o2) := by
  have ep : evalPass ((flattenNeed n).map some) (flattenNeed ned) R1 = some R2 := by
    unfold evalPass
    rw [if_pos, e]
    simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro x hx
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hm
    exact hj x ((mem_flatten n x).mp hx) ((mem_flatten ned x).mp (by simpa using hm))
  rw [execBlob_hop]
  simp only [goJ, hb, Option.bind_some]
  rw [execBlob]
  split
  · rw [ep]
    exact execBlob_hop _ _ _
  · rename_i hn
    simp only [ne_eq, not_or, Decidable.not_not] at hn
    rw [hn.1] at ep
    simp only [evalPass, List.all_nil, if_true, evalPassLoop, hn.2] at ep
    cases ep
    rfl

/-- **A kid block and the join** (`+fork`'s `forkNeed`): a jump into `k` that fills the kid's half `n`
of `u` and hops with `n`'s registers into `barg` (parameters `u`, then `hop o2`), `o2` the old body,
has the entry semantics of `u` with that body: the fill is the kid's followed by the moves of the
join (`movsOf`).  `n`'s registers are fresh: not the input's, not below `lo`, not `u`'s. -/
theorem entA_join {N : Need} {lo : Nat} {k barg o2 : Nat} {n : Need} {u : Sure S} {B : List Pole}
    {fin : Termin} {x v : Noun}
    (E : EntA lib O c gul st t N lo [(⟨n, u.lok⟩ : Sure S)] k [] (Termin.hop ⟨(flattenNeed n).map some, barg⟩) x v)
    (hb : HoonMap.get c.blocks barg = some ⟨flattenNeed u.ned, [], Termin.hop (jmp0 o2)⟩)
    (h2 : HoonMap.get c.blocks o2 = some ⟨[], B, fin⟩)
    (hc : NCopy u.ned n) (hd : Distinct u.ned) (hj : ∀ y, NMem n y → ¬ NMem u.ned y)
    (hn : ∀ y, NMem n y → ¬ NMem N y ∧ lo ≤ y) :
    EntA lib O c gul st t N lo [u] k B fin x v := by
  obtain ⟨A, hf, hg⟩ := E
  have fitsIff : FitsS u v ↔ FitsS (⟨n, u.lok⟩ : Sure S) v := by
    simp only [FitsS, hc.fits v]
  refine ⟨A ++ movsOf (flattenNeed n) (flattenNeed u.ned), fun R hR => ⟨fun f => ?_, fun nf => ?_⟩,
    fun R hR => ?_⟩
  · have fu : FitsS u v := f u (List.mem_singleton.mpr rfl)
    obtain ⟨R1, r1, hh1, k1⟩ := (hf R hR).1 (fun L hL => by
      rw [List.mem_singleton.mp hL]; exact fitsIff.mp fu)
    have h1 := hh1 _ (List.mem_singleton.mpr rfl)
    obtain ⟨R2, e2, hh2, k2⟩ := evalPassLoop_copy u.ned n hc R1 v h1.1 hd hj
    refine ⟨R2, r1.append (runs_movsOf _ _ _ _ e2), fun L hL => ?_, fun y hy hno => ?_⟩
    · rw [List.mem_singleton.mp hL]; exact ⟨hh2, h1.2⟩
    · have hnu : ¬ NMem u.ned y := hno u (List.mem_singleton.mpr rfl)
      rw [k2 y hnu]
      refine k1 y hy (fun L hL => ?_)
      rw [List.mem_singleton.mp hL]
      intro hny
      rcases hy with hy | hy
      · exact (hn y hny).1 hy
      · have := (hn y hny).2; omega
  · obtain ⟨L, hL, nL⟩ := nf
    rw [List.mem_singleton.mp hL] at nL
    exact Crashes.append_left ((hf R hR).2 ⟨_, List.mem_singleton.mpr rfl, fun h => nL (fitsIff.mpr h)⟩)
  · rw [hg R hR]
    by_cases fk : FitsS (⟨n, u.lok⟩ : Sure S) v
    · obtain ⟨R1, r1, hh1, _⟩ := (hf R hR).1 (fun L hL => by rw [List.mem_singleton.mp hL]; exact fk)
      have h1 := hh1 _ (List.mem_singleton.mpr rfl)
      obtain ⟨R2, e2, _, _⟩ := evalPassLoop_copy u.ned n hc R1 v h1.1 hd hj
      rw [r1, List.append_assoc, r1, runs_movsOf _ _ _ _ e2, execBlob_join hb hj e2, goJ_jmp0 _ _ _ _ h2]
    · have cr := (hf R hR).2 ⟨_, List.mem_singleton.mpr rfl, fk⟩
      rw [cr, List.append_assoc, cr]

/-- `brz` on a register holding `w`. -/
theorem execBlob_brz {R : Map (Option Noun)} {r : Nat} {w : Noun} (h : SkaModel.read r R = some w) (z o : Jmp) :
    execBlob lib O c gul st R t ⟨[], [], Termin.brz r z o⟩ [] =
      goJ lib O c gul st R t (if w = A 0 then z else o) := by
  rw [execBlob]
  simp only [ne_eq, not_true_eq_false, or_self, if_false, h, goJ]
  rfl

/-- **A block that `+fork` re-pointed** (`insertHop`): a jump into `a` runs the result's fill at `a`
(none asked: `[]`) and `[hop o1]`, `o1 = [brz rc k0 k1]`; the input holds the test's value `w` in
`rc`; the kid it selects has the entry semantics of `Ls` with the body `B`: so has `a`.  The fill is
the result's (it keeps the input's registers and those below `lo1`) followed by the kid's. -/
theorem entA_repoint {ned N : Need} {lo1 lo : Nat} {a o1 k0 k1 rc : Nat} {s0 s x v w : Noun}
    {Ls : List (Sure S)} {B : List Pole} {fin : Termin}
    (Ea : EntA lib O c gul st t ned lo1 ([] : List (Sure S)) a [] (Termin.hop (jmp0 o1)) s0 s)
    (h1 : HoonMap.get c.blocks o1 = some ⟨[], [], Termin.brz rc (jmp0 k0) (jmp0 k1)⟩)
    (hN : ∀ R : Map (Option Noun), HoldsN N R x → HoldsN ned R s0)
    (hk : ∀ y, NMem N y ∨ y < lo → NMem ned y ∨ y < lo1)
    (hrc : ∀ R : Map (Option Noun), HoldsN N R x → SkaModel.read rc R = some w)
    (E0 : w = A 0 → EntA lib O c gul st t N lo Ls k0 B fin x v)
    (E1 : w ≠ A 0 → EntA lib O c gul st t N lo Ls k1 B fin x v) :
    EntA lib O c gul st t N lo Ls a B fin x v := by
  obtain ⟨A', hf', hg'⟩ := Ea
  have run' : ∀ R : Map (Option Noun), HoldsN N R x → ∃ R', Runs lib O c gul st t A' R R' ∧
      ∀ y, (NMem ned y ∨ y < lo1) → SkaModel.read y R' = SkaModel.read y R := fun R hR => by
    obtain ⟨R', r, _, k⟩ := (hf' R (hN R hR)).1 (fun _ h => by cases h)
    exact ⟨R', r, fun y hy => k y hy (fun _ h => by cases h)⟩
  have hold' : ∀ R R' : Map (Option Noun), HoldsN N R x → (∀ y, (NMem ned y ∨ y < lo1) → SkaModel.read y R' = SkaModel.read y R) →
      HoldsN N R' x := fun R R' hR k => HoldsN.agree N (fun y hy => k y (hk y (Or.inl hy))) hR
  have main : ∀ {k : Nat}, (∀ R : Map (Option Noun), HoldsN N R x →
      goJ lib O c gul st R t (if w = A 0 then jmp0 k0 else jmp0 k1) = goJ lib O c gul st R t (jmp0 k)) →
      EntA lib O c gul st t N lo Ls k B fin x v → EntA lib O c gul st t N lo Ls a B fin x v := by
    intro k hsel Ek
    obtain ⟨Ak, hfk, hgk⟩ := Ek
    refine ⟨A' ++ Ak, fun R hR => ?_, fun R hR => ?_⟩
    · obtain ⟨R', r', k'⟩ := run' R hR
      have hR' := hold' R R' hR k'
      refine ⟨fun f => ?_, fun nf => Crashes.append_right r' ((hfk R' hR').2 nf)⟩
      obtain ⟨R'', r'', hh'', k''⟩ := (hfk R' hR').1 f
      exact ⟨R'', r'.append r'', hh'', fun y hy hno => by rw [k'' y hy hno, k' y (hk y hy)]⟩
    · obtain ⟨R', r', k'⟩ := run' R hR
      have hR' := hold' R R' hR k'
      rw [hg' R (hN R hR), r', List.append_assoc, r', execBlob_hop, goJ_jmp0 _ _ _ _ h1,
        execBlob_brz (hrc R' hR'), hsel R' hR', hgk R' hR']
  by_cases hw : w = A 0
  · exact main (fun R _ => by rw [if_pos hw]) (E0 hw)
  · exact main (fun R _ => by rw [if_neg hw]) (E1 hw)

end Join

/-! ## The front at the re-pointed label -/

/-- **The fork blocks of a re-pointed goal label in the final state** (`+fork`'s `forkBonds` on the
bond `(o, ofSure u)`: `insertHop o o1 o2`, `forkNeed u.ned o2 k0 k1`, `proxy rc o`): `o` is `[hop o1]`,
`o1` is `[brz p k0 k1]` with `p` a proxy of the test's register `rc`, `barg` the join (parameters
`u`, then `hop o2`), `o2` the old body of `o`; these three fresh and no result entry, nor is `o`;
`u`'s registers old and no proxy; the kids' halves `n0`, `n1` copies of `u` with fresh registers. -/
structure ForkLay (g0 g1 : Gen Map) (laz : Lazy S) (o : Nat) (u : Sure S) (rc o1 k0 k1 barg o2 p : Nat)
    (n0 n1 : Need) (B : List Pole) (fin : Termin) : Prop where
  old : HoonMap.get g0.blocks o = some ⟨[], B, fin⟩
  blk : HoonMap.get g1.blocks o = some ⟨[], [], Termin.hop (jmp0 o1)⟩
  brz : HoonMap.get g1.blocks o1 = some ⟨[], [], Termin.brz p (jmp0 k0) (jmp0 k1)⟩
  join : HoonMap.get g1.blocks barg = some ⟨flattenNeed u.ned, [], Termin.hop (jmp0 o2)⟩
  body : HoonMap.get g1.blocks o2 = some ⟨[], B, fin⟩
  fresh : ∀ y, (y = o1 ∨ y = barg ∨ y = o2) → g0.bo ≤ y ∧ y < g1.bo ∧ y ∉ (entries laz).map Prod.fst
  nent : o ∉ (entries laz).map Prod.fst
  prx : p < g1.re ∧ ∃ tag, HoonMap.get g1.cond p = some (rc, tag)
  ureg : ∀ y, NMem u.ned y → y < g0.re ∧ HoonMap.get g1.cond y = Option.none
  udist : Distinct u.ned
  cp0 : NCopy u.ned n0
  cp1 : NCopy u.ned n1
  kreg : ∀ y, (NMem n0 y ∨ NMem n1 y) → g0.re ≤ y ∧ y < g1.re

/-- The fork's layout re-points `o` (`RepointG`, no ops in front of either block). -/
theorem ForkLay.repoint {g0 g1 : Gen Map} {laz : Lazy S} {o : Nat} {u : Sure S} {rc o1 k0 k1 barg o2 p : Nat}
    {n0 n1 : Need} {B : List Pole} {fin : Termin} (Ly : ForkLay g0 g1 laz o u rc o1 k0 k1 barg o2 p n0 n1 B fin) :
    RepointG g0 g1 o :=
  ⟨B, fin, [], o1, o2, [], Ly.old, Ly.blk, (Ly.fresh o1 (Or.inl rfl)).1, (Ly.fresh o1 (Or.inl rfl)).2.1,
    (Ly.fresh o2 (Or.inr (Or.inr rfl))).1, (Ly.fresh o2 (Or.inr (Or.inr rfl))).2.1,
    by rw [List.nil_append]; exact Ly.body⟩

/-- **The kids' fronts** (what `frontRG_fork` asks): under `FrontRG`'s context (a program agreeing
with the final state, the needs `ned` of `NedOK`, the witness), the witness holds some `wt` in the
test's register `rc`, and the kid that `wt` selects (`k0` at `0`, else `k1`) fills its half of `u`
for the product `v` and hops into the join with its registers: the branch's front at its goal entry
(`k0`, `k1` are the entries of the branches' goals), carried through `+sect`, `+lazy-shut` and
`+copy` to the final state. -/
def KidFronts (Q : Wit) (E : Need) (Go : Nat → Prop) (g0 g1 : Gen Map) (nex : NextL S) (u : Sure S)
    (rc k0 k1 barg : Nat) (n0 n1 : Need) : Prop :=
  ∀ cf : Map (Nat × List Nat), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
  ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) (gul : Noun) (ned : Need) (s0 s v : Noun)
    (d : Need) (w : Noun), NedOK g0.re g1.re (SuOf nex.laz) Go ned → Q s v d w →
    (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
    ∃ wt : Noun, (∀ R : Map (Option Noun), HoldsN d R w → SkaModel.read rc R = some wt) ∧
      ∀ (st : σ) (t : Trace),
        (wt = A 0 → EntA lib O c gul st t (Need.pair (Need.pair ned d) E) g0.re [(⟨n0, u.lok⟩ : Sure S)] k0 []
          (Termin.hop ⟨(flattenNeed n0).map some, barg⟩) (C (C s0 w) v) v) ∧
        (wt ≠ A 0 → EntA lib O c gul st t (Need.pair (Need.pair ned d) E) g0.re [(⟨n1, u.lok⟩ : Sure S)] k1 []
          (Termin.hop ⟨(flattenNeed n1).map some, barg⟩) (C (C s0 w) v) v)

/-- **The entry's front at a label that `+fork` re-pointed** (`FrontRG`; the new piece of
`Glue.SixForkPark`): from the fork's layout in the final state, the witness's registers below the
run's end and apart from the kids' halves, the goal's sure registers `E` old, and the kids' fronts: a
jump into `o` runs the result's (empty) fill at `o`, `[hop o1]`, `[brz rc k0 k1]` on the test's value
held by the witness, the kid's fill of its half of `u`, the join's moves into `u`'s registers
(`entA_join`), and `o`'s old body (`entA_repoint`). -/
theorem frontRG_fork {Q : Wit} {E : Need} {Go : Nat → Prop} {g0 g1 : Gen Map} {nex : NextL S} {o : Nat}
    {u : Sure S} {rc o1 k0 k1 barg o2 p : Nat} {n0 n1 : Need} {B : List Pole} {fin : Termin}
    (Ly : ForkLay g0 g1 nex.laz o u rc o1 k0 k1 barg o2 p n0 n1 B fin) (hre : g0.re ≤ g1.re)
    (hQd : ∀ s v d w y, Q s v d w → NMem d y → y < g1.re ∧ ¬ NMem n0 y ∧ ¬ NMem n1 y)
    (hE : ∀ y, NMem E y → y < g0.re)
    (K : KidFronts Q E Go g0 g1 nex u rc k0 k1 barg n0 n1) :
    FrontRG (Map := Map) Q E Go g0 g1 nex o [u] := by
  refine ⟨B, fin, Ly.old, fun cf hcf lib σ O c gul ned s0 s v d w hned hq ag ha st t => ?_⟩
  obtain ⟨wt, hwt, KE⟩ := K cf hcf lib σ O c gul ned s0 s v d w hned hq ag
  have cblk : ∀ y, (y = o1 ∨ y = barg ∨ y = o2) →
      HoonMap.get c.blocks y = (HoonMap.get g1.blocks y).map (unproxyBlob cf) :=
    fun y hy => (ag st t).1 y (Ly.fresh y hy).1 (Ly.fresh y hy).2.1 (Ly.fresh y hy).2.2
  obtain ⟨tag, htag⟩ := Ly.prx.2
  have hp : unproxy cf p = rc := by simp [unproxy, hcf p Ly.prx.1, htag]
  have h1 : HoonMap.get c.blocks o1 = some ⟨[], [], Termin.brz rc (jmp0 k0) (jmp0 k1)⟩ := by
    rw [cblk o1 (Or.inl rfl), Ly.brz]
    simp [unproxyBlob, renBlob, renFin, renJmp, jmp0, hp]
  have hid : ∀ y ∈ flattenNeed u.ned, unproxy cf y = y := fun y hy => by
    have h := Ly.ureg y ((mem_flatten _ _).mp hy)
    simp [unproxy, hcf y (by omega), h.2]
  have hb : HoonMap.get c.blocks barg = some ⟨flattenNeed u.ned, [], Termin.hop (jmp0 o2)⟩ := by
    rw [cblk barg (Or.inr (Or.inl rfl)), Ly.join]
    simp only [Option.map_some, unproxyBlob, renBlob, renFin, renJmp, jmp0, List.map_nil,
      List.map_congr_left (g := id) hid, List.map_id]
  have h2 : HoonMap.get c.blocks o2 =
      some ⟨[], (unproxyBlob cf ⟨[], B, fin⟩).body, (unproxyBlob cf ⟨[], B, fin⟩).fin⟩ := by
    rw [cblk o2 (Or.inr (Or.inr rfl)), Ly.body]; rfl
  obtain ⟨b, hb1, Ea⟩ := ha st t
  rw [Ly.blk] at hb1
  cases hb1
  rw [suresAt_nil Ly.nent] at Ea
  have Ea' : EntA lib O c gul st t ned g1.re ([] : List (Sure S)) o [] (Termin.hop (jmp0 o1)) s0 s := Ea
  have hnk : ∀ {n : Need}, (∀ y, NMem n y → NMem n0 y ∨ NMem n1 y) →
      ∀ y, NMem n y → ¬ NMem (Need.pair (Need.pair ned d) E) y ∧ g0.re ≤ y := fun {n} hn y hy => by
    have k := Ly.kreg y (hn y hy)
    refine ⟨fun hm => ?_, k.1⟩
    rcases hm with (hm | hm) | hm
    · rcases hned y hm with h | h | h
      · omega
      · exact h
      · omega
    · rcases hn y hy with h | h
      · exact (hQd s v d w y hq hm).2.1 h
      · exact (hQd s v d w y hq hm).2.2 h
    · have := hE y hm; omega
  have hju : ∀ {n : Need}, (∀ y, NMem n y → NMem n0 y ∨ NMem n1 y) → ∀ y, NMem n y → ¬ NMem u.ned y :=
    fun {n} hn y hy hu => by
      have := (Ly.kreg y (hn y hy)).1; have := (Ly.ureg y hu).1; omega
  refine entA_repoint Ea' h1 (fun R h => h.1.1) (fun y hy => ?_) (fun R h => hwt R h.1.2)
    (fun h0 => entA_join ((KE st t).1 h0) hb h2 Ly.cp0 Ly.udist (hju fun y h => Or.inl h)
      (hnk fun y h => Or.inl h))
    (fun h0 => entA_join ((KE st t).2 h0) hb h2 Ly.cp1 Ly.udist (hju fun y h => Or.inr h)
      (hnk fun y h => Or.inr h))
  rcases hy with ((hy | hy) | hy) | hy
  · exact Or.inl hy
  · exact Or.inr (hQd s v d w y hq hy).1
  · have := hE y hy; exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-! ## The `%6` head at the parked goal where it forks -/

theorem suresAt_park (u : Sure S) (o : Nat) : suresAt (mk (Sure.bunt : Sure S) [] [(o, ofSure u)]) o = [u] := by
  simp only [suresAt, entries_park]
  simp [ofSure]

/-- **The `%6` head forking at the parked goal, but its entry's front** (NAMED PREMISE, kind C, NOT
PROVED; track BF1): `[6 c a b]` at the parked goal `[bunt ~ [o ofSure u]]` whose first step is `+fork`
(`ForkStep`) meets `RunOKGen`'s frame, `nec`, `sem` and `semB`, grows as `GrowFrom` from a base below
`o`, meets `ResG` and the tag clauses, with the fork's layout in the final state (`ForkLay`), the
witness's registers apart from the kids' halves, and the kids' fronts (`KidFronts`).  The front at
`o` (`RepointG` with `FrontRG`) is the theorem `frontRG_fork`: `runG7_sixFork` gives `RunG7`. -/
def SixForkRest (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (c a b : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S}
    {u : Sure S} {o : Nat}, PremG (Map := Map) L th g0 → L = mk Sure.bunt [] [(o, ofSure u)] → ForkStep L a b →
    (∀ e ∈ entries L, TagOK region g0 e.1) →
    runLC env sup (Nomm.n6 c a b) (CGoalL.next L th) region g0 = some (nex, g1) →
    ∃ (Q : Wit) (rc o1 k0 k1 barg o2 p : Nat) (n0 n1 : Need) (B : List Pole) (fin : Termin),
      FrameG (Map := Map) L th Q g0 g1 nex ∧
      (∀ s, P s → ¬ FitsS nex.laz.sure s → NecC lib f (CGoal.next L.sure th) s) ∧
      SemG lib N P f L th Q g0 g1 nex ∧ SemGW lib N P f L th Q g0 g1 nex ∧
      GrowFrom (fun _ => True) ((entries L).map Prod.fst) g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ (∀ e ∈ entries nex.laz, TagOK region g1 e.1) ∧
      ForkLay g0 g1 nex.laz o u rc o1 k0 k1 barg o2 p n0 n1 B fin ∧
      (∀ s v d w y, Q s v d w → NMem d y → ¬ NMem n0 y ∧ ¬ NMem n1 y) ∧
      KidFronts Q Need.none (GoalReg L) g0 g1 nex u rc k0 k1 barg n0 n1

/-- **`Glue.SixForkPark`'s body from `SixForkRest`**: the `%6` head at the parked goal where it forks
is in `RunG7 (fun _ => True)`; its front at the parked label is `RepointG` (`ForkLay.repoint`) with
`FrontRG` (`frontRG_fork`). -/
theorem runG7_sixFork {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {c a b : Nomm}
    (H : SixForkRest (S := S) (Map := Map) lib N env P f c a b) {sup : Option Nomm} :
    RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure u)]) ∧ ForkStep L a b)
      lib N P f (runLC env sup (Nomm.n6 c a b)) := by
  intro _ _ _ _ _ _ G hE hT hr
  obtain ⟨⟨u, o, hL⟩, hF⟩ := hE
  subst hL
  obtain ⟨Q, rc, o1, k0, k1, barg, o2, p, n0, n1, B, fin, Fr, nec, sem, semB, Gf, Res, T, Et, Ly, hQd, K⟩ :=
    H G rfl hF hT hr
  refine ⟨Q, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, Gf,
    fun _ _ _ => trivial, Res, T, Et⟩
  intro a' ha'
  rw [entries_park] at ha'
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha'
  subst ha'
  right
  refine ⟨Ly.repoint, ?_⟩
  rw [suresAt_park]
  exact frontRG_fork Ly Fr.re (fun s v d w y hq hy => ⟨(Fr.dreg s v d w y hq hy).2, hQd s v d w y hq hy⟩)
    (fun y hy => by simp [gsE, NMem] at hy) K

#check @runs_movsOf
#check @execBlob_join
#check @entA_join
#check @execBlob_brz
#check @entA_repoint
#check @ForkLay
#check @ForkLay.repoint
#check @KidFronts
#check @frontRG_fork

#check @suresAt_park
#check @SixForkRest
#check @runG7_sixFork

end Comp
end SkaModel
end Formalization
