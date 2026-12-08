import lemmas.Ska.DownParVSect
import lemmas.Ska.RawInvCLKUDefs
import lemmas.Ska.RawStSix

/-!
# `+sect`'s cond fact from `DefUniq`'s count (track C3)

`downParV_sectThread` asks `SectCondOK`: each definition `df` that `+sect` threads to the join (a
proxy a branch made, read outside the branch's region) is below `re` and is no parameter or virtual
parameter of a label the join's target reaches.  It is not a compiler assumption: `df` sits in the
branch (defined there, or a register of the branch's result tree), above the join, and a register sits
at one place only (`DefUniq`, with the trees' registers counted: `GXD defD`).

* `CondSite` (open, a run fact about `cond`): each such `df` is a virtual parameter of, or defined in,
  a label `o` the join's target does not reach.
* **`sectCondOK_of_site`**: `SectCondOK` from `SectCnt` (track C13; `sectCnt_of_gxd`: from `GXD defD`, the potential of `kur_sect`'s count at
  `defD`), the virtual parameters read off the counted trees, and `CondSite`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- **Where `+sect`'s threaded definitions sit** (a run fact about `cond`, open): the definition `df`
of each proxy a branch made and reads outside the branch's region `rid` is a virtual parameter of a
label `o`, or defined in the block `o`, where the join's target `t` does not reach `o`.  Track U11: `o` at or
above a bound `b` (the arm's start: the branches made `o`), which `sectCondOK_of_site` reads against a register
at two labels below `b` (a rider of an outer `%pick` goal sits at both its targets); the old fact is `b = 0`.
Track CU2 (CU1's finding, `checks/Ska/SectCondDead.lean`): or `df` is an ORPHAN: below `re`, defined in no block, a
virtual parameter of no label (at `diSectCond_at`, where `V` is the soft map's and the whole stack's, this is
`Orph` of `Ska/DFEndStep.lean` at the blocks: a register `+collapse-lazy-atom` dropped at a sure crash, which a
proxy of an inner `%6` keeps as its definition). -/
def CondSite [HoonMapKeys Map] (g : Comp.Gen Map) (V : Nat → List Nat) (rid t : Nat)
    (cb cw : Map (Nat × List Nat)) (b : Nat := 0) : Prop :=
  ∀ k df tag, (HoonMap.get (difM g.cond cw) k = some (df, tag) ∨ HoonMap.get (difM cw cb) k = some (df, tag)) →
    tag.any (· == rid) = false →
    (∃ o, b ≤ o ∧ ¬ RFrom g.blocks t o ∧ (df ∈ V o ∨ ∃ i, DefSite g.blocks df (o, i))) ∨
    (df < g.re ∧ ¬ Defd g.blocks df ∧ ∀ z, df ∉ V z)

/-- **What `sectCondOK_of_site` reads at a state beside `CondSite`** (track C13): the definitions unique (`DefUniq`) and
below `re`, every virtual parameter below `re` and defined nowhere, and a virtual parameter at two labels only below
the sites' bound `b`.  `sectCnt_of_gxd`: from the old form (`GXD defD` over a list `l` holding the virtual parameters,
a register at two labels counted twice there). -/
def SectCnt (g : Comp.Gen Map) (V : Nat → List Nat) (b : Nat) : Prop :=
  DefUniq g.blocks ∧ (∀ y, Defd g.blocks y → y < g.re) ∧ (∀ z r, r ∈ V z → r < g.re ∧ ¬ Defd g.blocks r) ∧
    ∀ z z' r, r ∈ V z → r ∈ V z' → z = z' ∨ (z < b ∧ z' < b)

/-- **`SectCnt` from `DefUniq`'s count** (the form of track C3 / U11): `GXD defD` over `l`, every virtual parameter
in `l`, a register at two labels counted twice there or below `b`. -/
theorem sectCnt_of_gxd [HoonMapKeys Map] [MapKeys Map] {g : Comp.Gen Map} {l : List Nat} {V : Nat → List Nat} {b : Nat}
    (hG : GXD defD g l) (hVl : ∀ z r, r ∈ V z → r ∈ l)
    (hVu : ∀ z z' r, r ∈ V z → r ∈ V z' → z = z' ∨ 2 ≤ l.count r ∨ (z < b ∧ z' < b)) : SectCnt g V b := by
  obtain ⟨du, dlt, dl⟩ := du_of_gxd hG
  refine ⟨du, dlt, fun z r hr => ⟨?_, dl r (hVl z r hr)⟩, fun z z' r h h' => ?_⟩
  · have := List.count_pos_iff.mpr (hVl z r hr)
    have := hG r
    split at this <;> omega
  · rcases hVu z z' r h h' with e | h2 | h3
    · exact Or.inl e
    · have := hG r; omega
    · exact Or.inr h3

/-- **`SectCondOK` from `DefUniq`'s count**: at a state whose definitions are unique and below `re`, whose virtual
parameters are below `re` and defined nowhere, a register at two labels only below the sites' bound `b`
(`SectCnt`), the cond fact of `+sect` is where its definitions sit (`CondSite`).  Track U11: a register may sit at
two labels both below the sites' bound `b` (a rider of an outer `%pick` goal, at both its targets); the old statement
is `b = 0`.  Track C13: over `SectCnt` (what the proof reads; the old premises give it, `sectCnt_of_gxd`), so that a
run that counts the stack at `noD` (`gxd_tieD`) supplies it with the definitions read separately. -/
theorem sectCondOK_of_site [HoonMapKeys Map] [MapKeys Map] {g : Comp.Gen Map} {V : Nat → List Nat}
    {rid t : Nat} {cb cw : Map (Nat × List Nat)} {b : Nat} (hc : SectCnt g V b)
    (hs : CondSite g V rid t cb cw b) : SectCondOK g V rid t cb cw := by
  obtain ⟨du, dlt, hVd, hVu⟩ := hc
  intro k df tag hk ht
  rcases hs k df tag hk ht with ⟨o, hbo, hno, hso⟩ | ⟨hlt, hnd, hnv⟩
  case inr =>
    exact ⟨hlt, fun z _ => ⟨hnv z, fun bz hbz hp =>
      hnd ⟨(z, Option.none), (⟨bz, hbz, hp⟩ : ∃ b, HoonMap.get g.blocks z = some b ∧ df ∈ b.par)⟩⟩⟩
  have hlt : df < g.re := by
    rcases hso with hv | ⟨i, hd⟩
    · exact (hVd o df hv).1
    · exact dlt df ⟨_, hd⟩
  refine ⟨hlt, fun z hz => ⟨fun hv => ?_, fun bz hbz hp => ?_⟩⟩
  · rcases hso with hv' | ⟨i, hd⟩
    · rcases hVu z o df hv hv' with rfl | ⟨-, h3⟩
      · exact hno hz
      · omega
    · exact (hVd z df hv).2 ⟨_, hd⟩
  · have hz' : DefSite g.blocks df (z, Option.none) := ⟨bz, hbz, hp⟩
    rcases hso with hv' | ⟨i, hd⟩
    · exact (hVd o df hv').2 ⟨_, hz'⟩
    · have := du df _ _ hz' hd
      cases this
      exact hno hz

/-! ## `CondSite` from the run clause of the two branches (track C8)

At `%6` for a goal `%next` the fork step is followed by the run of branch 1 (from `s1`, where `cond`
is `cb`, to `s0`, where it is `cw`), the run of branch 0 (from `s0` to `g`), then `+sect` at `g`.
`RunCond` is the run clause behind `CondSite` (C4's `runCondB`, EXECUTED at every sub-run of the
registered corpus by `checks/Ska/DownParCondCheck.lean`, bits `256` / `512`), `BodyKeep` the body frame
of a sub-run (bit `1024`, track C8).  Then
* an entry branch 0 put is defined in a block branch 0 made that its goal's target does not reach,
  and that target hops to the join's target `t`;
* an entry branch 1 put is defined in a block `o` branch 1 made that no entry of its goal's tree
  reaches; an old label reaches a new one only through such an entry (`Keep`), so no label older
  than branch 1 reaches `o` (`noReach_old`); branch 0 jumps anew into old labels only at its goal's
  target and the old targets of its entries (`Fr`), all older than branch 1, so `t` does not reach `o`
  after branch 0 either (`noReach_frame`); `o` keeps its parameters (`Keep`) and its body up to ops put
  in front (`BodyKeep`), so the definition stays there. -/

/-- **The run clause behind `CondSite`** (C4's `runCondB`, EXECUTED at every sub-run, open as a run
fact): a sub-run from `s` to `s'` for the goal `%next laz th` in the region `rid :: _` that does not
drop puts no entry of `cond` (new or changed) whose tag does not hold `rid` unless its definition is
defined in a block the sub-run made (a label in `[s.bo, s'.bo)`) that neither the goal's target nor an
entry of the goal's tree reaches. -/
def RunCond [HoonMapKeys Map] {S : Type} [HoonSet S] (s s' : Comp.Gen Map) (laz : Lazy S) (th : Jmp)
    (rid : Nat) : Prop :=
  s'.drop = false → ∀ k df tag, HoonMap.get s'.cond k = some (df, tag) → HoonMap.get s.cond k ≠ some (df, tag) →
    tag.any (· == rid) = false →
    ∃ o i, s.bo ≤ o ∧ o < s'.bo ∧ DefSite s'.blocks df (o, i) ∧ ¬ RFrom s'.blocks th.there o ∧
      ∀ e ∈ Labs (entries laz), ¬ RFrom s'.blocks e o

/-- **The body frame of a sub-run** (EXECUTED at every sub-run, bit `1024` of
`checks/Ska/DownParCondCheck.lean`, open as a run fact): every block at an old label off `E` (the
goal's entries) keeps its body up to ops put in front. -/
def BodyKeep (E : Nat → Prop) (s s' : Comp.Gen Map) : Prop :=
  ∀ o b, o < s.bo → ¬ E o → HoonMap.get s.blocks o = some b →
    ∃ b' pre, HoonMap.get s'.blocks o = some b' ∧ b'.body = pre ++ b.body

theorem get_difM [HoonMapKeys Map] {ν : Type} {a b : Map ν} {k : Nat} {v : ν}
    (h : HoonMap.get (difM a b) k = some v) : HoonMap.get a k = some v ∧ HoonMap.get b k = Option.none := by
  have key : ∀ (ks : List Nat) (a : Map ν), HoonMap.get (ks.foldl HoonMap.del a) k = some v →
      HoonMap.get a k = some v ∧ k ∉ ks := by
    intro ks
    induction ks with
    | nil => exact fun a h => ⟨h, List.not_mem_nil⟩
    | cons x ks ih =>
      intro a h
      obtain ⟨h1, h2⟩ := ih _ h
      rw [HoonMap.get_del] at h1
      split at h1
      · cases h1
      · rename_i hx
        exact ⟨h1, fun hm => (List.mem_cons.mp hm).elim hx h2⟩
  obtain ⟨h1, h2⟩ := key _ a h
  refine ⟨h1, ?_⟩
  cases e : HoonMap.get b k with
  | none => rfl
  | some w => exact absurd ((HoonMapKeys.mem_keys b k).mpr (by rw [e]; rfl)) h2

/-- **No old label reaches a block a sub-run made, when no entry of its goal does**: an old label off
the entries keeps its end (`Keep`), whose jumps go to old labels (`RG`). -/
theorem noReach_old {s s' : Comp.Gen Map} {E : Nat → Prop} {o : Nat} (r : RG s) (k : Keep E s s')
    (ho : s.bo ≤ o) (hE : ∀ e, E e → ¬ RFrom s'.blocks e o) : ∀ x, RFrom s'.blocks x o → x < s.bo → False := by
  intro x h
  induction h with
  | refl => intro hx; omega
  | @step x z b j hb hj hr ih =>
    intro hx
    by_cases hx' : E x
    · exact hE x hx' (RFrom.step hb hj hr)
    · obtain ⟨hs1, hs2⟩ := k x hx hx'
      cases hb0 : HoonMap.get s.blocks x with
      | none => rw [hs2 hb0] at hb; cases hb
      | some b0 =>
        obtain ⟨b1, hb1, -, hf⟩ := hs1 b0 hb0
        rw [hb] at hb1; cases hb1
        rw [hf] at hj
        exact ih ho hE (r.rk.2.2 x b0 hb0 j (by rw [← getJmps_eq]; exact hj))

/-- **Paths through a frame**: after a step with the frame `Fr T`, a path to an old label `o` from an
old label is an old path, and no new label reaches `o`, when no old label in `T` reached `o`. -/
theorem noReach_frame {s g : Comp.Gen Map} {T : Nat → Prop} {o : Nat} (r : RG s) (f : Fr T s g)
    (hT : ∀ y, T y → y < s.bo → ¬ RFrom s.blocks y o) (ho : o < s.bo) :
    ∀ x, RFrom g.blocks x o → (x < s.bo → RFrom s.blocks x o) ∧ ¬ s.bo ≤ x := by
  intro x h
  induction h with
  | refl x => exact ⟨fun _ => RFrom.refl _, by omega⟩
  | @step x z b j hb hj hr ih =>
    have ih := ih hT ho
    have hy : j.there < s.bo := Nat.lt_of_not_le ih.2
    rcases f.pred x b hb j (by rw [← getJmps_eq]; exact hj) hy with ht | ⟨b0, hb0, hj0⟩
    · exact absurd (ih.1 hy) (hT _ ht hy)
    · have hx : x < s.bo := r.lab x b0 hb0
      exact ⟨fun _ => RFrom.step hb0 (by rw [getJmps_eq]; exact hj0) (ih.1 hy), by omega⟩

/-- **`CondSite` at `+sect` from the run clause of the two branches** (the frame step through branch
0): branch 1 runs from `s1` to `s0` for the goal `%next laz1 th1`, branch 0 from `s0` to `g` for
`%next laz0 th0` (their `RunPost`s give `RG`, `Keep` and `Fr`), both with the run clause in the region
`rid :: _`, branch 0 with the body frame; the join's target `t`, branch 0's target and its entries are
older than branch 1, and branch 0's target hops to `t`.  Track U11: the sites at or above any bound `b` below branch 1's
start (`hbb`). -/
theorem condSite_of_runs [HoonMapKeys Map] {S : Type} [HoonSet S] {s1 s0 g : Comp.Gen Map}
    {laz1 laz0 : Lazy S} {th1 th0 : Jmp} {V : Nat → List Nat} {rid t b : Nat} (hbb : b ≤ s1.bo)
    (c1 : RunCond s1 s0 laz1 th1 rid) (c0 : RunCond s0 g laz0 th0 rid)
    (r1 : RG s1) (r0 : RG s0) (hd : g.drop = false)
    (k1 : Keep (fun x => x ∈ Labs (entries laz1)) s1 s0)
    (f0 : Fr (fun y => y = th0.there ∨ TE s0 (entries laz0) y) s0 g)
    (k0 : Keep (fun x => x ∈ Labs (entries laz0)) s0 g)
    (b0 : BodyKeep (fun x => x ∈ Labs (entries laz0)) s0 g) (hb : s1.bo ≤ s0.bo)
    (he0 : ∀ e ∈ Labs (entries laz0), e < s1.bo) (ht0 : th0.there < s1.bo) (ht : t < s1.bo)
    (hj0 : ∃ b a, HoonMap.get g.blocks th0.there = some b ∧ b.fin = Termin.hop ⟨a, t⟩) :
    CondSite g V rid t s1.cond s0.cond b := by
  intro k df tag hk htag
  rcases hk with hk | hk
  · -- made by branch 0
    obtain ⟨hg, hw⟩ := get_difM hk
    obtain ⟨o, i, ho0, -, hds, hno, -⟩ := c0 hd k df tag hg (by rw [hw]; exact fun h => by cases h) htag
    refine Or.inl ⟨o, by omega, fun hr => hno ?_, Or.inr ⟨i, hds⟩⟩
    obtain ⟨b, a, hb0, hf⟩ := hj0
    exact RFrom.step (j := ⟨a, t⟩) hb0 (by rw [hf]; simp [getJmps]) hr
  · -- made by branch 1
    obtain ⟨hg, hw⟩ := get_difM hk
    obtain ⟨o, i, ho1, ho0, hds, -, hne⟩ := c1 r0.drop k df tag hg (by rw [hw]; exact fun h => by cases h) htag
    have A := noReach_old r1 k1 ho1 hne
    have B := noReach_frame (o := o) r0 f0 (fun y hy hy0 hr => by
      rcases hy with rfl | ⟨e, he, be, hbe, j, hj, rfl⟩
      · exact A _ hr ht0
      · exact A e (RFrom.step hbe (by rw [getJmps_eq]; exact hj) hr) (he0 e he)) ho0
    have hoE : ¬ o ∈ Labs (entries laz0) := fun h => by have := he0 o h; omega
    refine Or.inl ⟨o, by omega, fun hr => A t ((B t hr).1 (by omega)) ht, Or.inr ?_⟩
    cases i with
    | none =>
      obtain ⟨bo, hbo, hp⟩ := hds
      obtain ⟨b', hb', hp', -⟩ := (k0 o ho0 hoE).1 bo hbo
      exact ⟨Option.none, b', hb', by rw [hp']; exact hp⟩
    | some i =>
      obtain ⟨bo, op, hbo, hop, hdst⟩ := hds
      obtain ⟨b', pre, hb', hbody⟩ := b0 o bo ho0 hoE hbo
      refine ⟨some (pre.length + i), b', op, hb', ?_, hdst⟩
      rw [hbody, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hop

#check @CondSite
#check @SectCnt
#check @sectCnt_of_gxd
#check @sectCondOK_of_site
#check @RunCond
#check @BodyKeep
#check @get_difM
#check @noReach_old
#check @noReach_frame
#check @condSite_of_runs
#print axioms condSite_of_runs

end Raw
end SkaModel
end Formalization
