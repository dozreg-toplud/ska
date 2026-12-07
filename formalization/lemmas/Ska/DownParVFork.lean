import lemmas.Ska.DownParVSoft
import lemmas.Ska.RawStFork

/-!
# `DPV` through `+fork` (track C7)

C4's `downParV_insertHop` keeps `DPV` from four region facts `F1`..`F4` at the state `+insert-hop`
starts from.  Here they are facts of `+fork`'s run: each entry's `%brz`, its two kids and their join
(`barg`) are an island (`Isl`, track O7) whose only exit is the reserved `o2` (`Pend`), so

* `F1` (the `o1` region does not reach the entry) and `F2` (its old target reaches neither the entry
  nor `o2`): the island (`Isl.reach`) and the rank (`noCyc_of_rank`);
* `F3` (every jump that reaches the entry is safe at the island): the island's only parameters are the
  join's, the sure need of the entry's subtree, a virtual parameter at the entry (`TreeV`), so `DPV`
  at the entry gives it;
* `F4` (every jump that reaches `o2` is safe below the entry's old target): those jumps are the kids'
  (`Isl` backward), which pass registers from `R` on, the `re` where the fork began, and every
  parameter and virtual parameter is below `R` (`FS`).

* `FS` (the state fact: `DPV` at a fixed `V`, every parameter below `R`, `R ≤ re`), `FS.same`,
  `FS.emitNil`; `TreeV`; `Pend`, `PC` (the island), `Pend.args`, `Pend.into`.
* **`fs_pendHop`**: `+insert-hop` at a pending entry keeps `FS` and `RG`, no premise beyond `Pend`,
  the island, and the entry's sure need virtual at the entry.
* `forkNeed_post`; **`fs_forkLoop`**, `fs_forkForks`, `fs_forkBonds` (mutual, with `rg_forkLoop`'s
  facts for the shape); **`fs_forkL`**, **`downParV_forkL`**: `+fork` keeps `DPV` at every `V` below `re`
  with no virtual parameter at a new label whose entries' sure needs are virtual at their entries.

The `W` extension (track C8): after `+fork` the result trees' registers (each kid's sure need at the
kid, `treeEs` / `TW`, `virtTree` of `checks/Ska/DownParV.lean`) are virtual parameters too.  `FS`
carries `kj` (every register from `R` on that a jump passes is a kids' register `W` at the jump's own
label), the loop adds its kids to `W`, fresh and each at one label (`KW`, from `forkNeedGo_spec`), so a
jump passing a kid's register is that kid's hop, which does not reach back to the kid (`NoCyc`):
`FS.dpvW`.  The premise is `ArgLt` at `re` where `+fork` starts (`kj` at `W` empty).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A path is a path of `JReach`. -/
theorem rfrom_jreach {bl : Map Blob} {x z : Nat} (h : RFrom bl x z) : JReach bl x z := by
  induction h with
  | refl x => exact JReach.refl x
  | step hb hj _ ih => exact JReach.step ⟨_, hb, _, by rw [← getJmps_eq]; exact hj, rfl⟩ ih

/-! ## The state fact -/

/-- **The state fact of `+fork`**: `DPV` at `V`, every parameter of a block below `R`, `R ≤ re`, and
every register from `R` on that a jump passes is a kids' register `W` at the jump's own label (`kj`;
at the start of `+fork`, `W` is empty: `ArgLt` at `R`). -/
structure FS (V : Nat → List Nat) (R : Nat) (W : Nat → Nat → Prop) (g : Comp.Gen Map) : Prop where
  dpv : DownParV g.blocks V
  pl : ∀ k b, HoonMap.get g.blocks k = some b → ∀ p ∈ b.par, p < R
  re : R ≤ g.re
  kj : ∀ y b j r, HoonMap.get g.blocks y = some b → j ∈ getJmps b.fin → some r ∈ j.args → R ≤ r → W y r

theorem FS.mono {V : Nat → List Nat} {R : Nat} {W W' : Nat → Nat → Prop} {g : Comp.Gen Map} (h : FS V R W g)
    (hW : ∀ z r, W z r → W' z r) : FS V R W' g :=
  ⟨h.dpv, h.pl, h.re, fun y b j r hb hj hr hR => hW y r (h.kj y b j r hb hj hr hR)⟩

theorem FS.same {V : Nat → List Nat} {R : Nat} {W : Nat → Nat → Prop} {g g' : Comp.Gen Map} (h : FS V R W g)
    (hs : ∀ y, SameAt y g.blocks g'.blocks) (hr : g.re ≤ g'.re) : FS V R W g' where
  dpv := downParV_grow h.dpv (fun x _ _ => hs x) (fun _ _ j _ _ => hs j.there) (fun _ _ _ h => h)
    fun y b' j hb' hn _ => by rw [(hs y).2 hn] at hb'; cases hb'
  pl k b hb := by
    cases e : HoonMap.get g.blocks k with
    | none => rw [(hs k).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b1, h1, hp, -⟩ := (hs k).1 b0 e
      rw [hb] at h1; cases h1; rw [hp]; exact h.pl k b0 e
  re := Nat.le_trans h.re hr
  kj y b j r hb hj hr hR := by
    cases e : HoonMap.get g.blocks y with
    | none => rw [(hs y).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b1, h1, -, hf⟩ := (hs y).1 b0 e
      rw [hb] at h1; cases h1; rw [hf] at hj; exact h.kj y b0 j r e hj hr hR

/-- A new block at `bo` with no parameter whose jumps pass nothing keeps `FS`. -/
theorem FS.emitNil {V : Nat → List Nat} {R : Nat} {W : Nat → Nat → Prop} {g : Comp.Gen Map} {b : Blob}
    (h : FS V R W g) (hR : RG g)
    (hp : b.par = []) (hj : ∀ j ∈ getJmps b.fin, ∀ r, some r ∉ j.args) : FS V R W (g.emitted b) := by
  have hbl : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by simp [Gen.emitted, hR.drop]
  refine ⟨?_, fun k c hc => ?_, h.re, fun y c j r hc hj' hr hR' => ?_⟩
  · rw [hbl]
    refine downParV_fresh h.dpv hR.lab (fun k c j hc hj => hR.rk.2.2 k c hc j (by rw [← getJmps_eq]; exact hj))
      (fun x hx => by rw [HoonMap.get_put, if_neg (by omega)]) fun y b' j hb' hy hj' => ?_
    rw [HoonMap.get_put] at hb'
    split at hb'
    · cases hb'; exact safeV_nil (hj j hj')
    · exact absurd (hR.lab y b' hb') (by omega)
  · rw [hbl, HoonMap.get_put] at hc
    split at hc
    · cases hc; rw [hp]; intro p hp'; cases hp'
    · exact h.pl k c hc
  · rw [hbl, HoonMap.get_put] at hc
    split at hc
    · cases hc; exact absurd hr (hj j hj' r)
    · exact h.kj y c j r hc hj' hr hR'

/-- **The kids' registers join `DPV`**: where `FS` holds at `W`, no jump reaches back to its own block,
and `W`'s registers are from `R` on and each at one label, `DPV` holds with `W`'s registers as virtual
parameters too.  A jump that passes such a register passes it at its own label (`kj`), the register's
only label, and does not reach back there. -/
theorem FS.dpvW {V : Nat → List Nat} {R : Nat} {W : Nat → Nat → Prop} {g : Comp.Gen Map} (h : FS V R W g)
    (nc : NoCyc g.blocks) (hWR : ∀ z r, W z r → R ≤ r) (hW1 : ∀ z z' r, W z r → W z' r → z = z')
    {V' : Nat → List Nat} (hV : ∀ z r, r ∈ V' z → r ∈ V z ∨ W z r) : DownParV g.blocks V' := by
  intro y b j hb hj r hr z hz
  refine ⟨fun hm => ?_, (h.dpv y b j hb hj r hr z hz).2⟩
  rcases hV z r hm with hv | hw
  · exact (h.dpv y b j hb hj r hr z hz).1 hv
  · have e := hW1 z y r hw (h.kj y b j r hb hj hr (hWR z r hw))
    subst e
    exact nc _ b j hb hj hz

variable {S : Type} [HoonSet S]

/-- **The sure need of every entry is virtual at its label** (the tree part of `DPV`, without the root). -/
def TreeV (V : Nat → List Nat) (es : List (Nat × Lazy S)) : Prop :=
  ∀ e ∈ es, ∀ q ∈ flattenNeed e.2.sure.ned, q ∈ V e.1

theorem TreeV.mono {V : Nat → List Nat} {es es' : List (Nat × Lazy S)} (h : TreeV V es)
    (hs : ∀ e ∈ es', e ∈ es) : TreeV V es' := fun e he => h e (hs e he)

/-! ## The kids' registers (the result trees' virtual parameters) -/

/-- **A goal's tree with its target**: the root at `th`, then every entry. -/
def treeEs (l : Lazy S) (th : Nat) : List (Nat × Lazy S) := (th, l) :: entries l

/-- **`r` is a register of the sure need of an entry of `es` at the label `z`** (`virtTree` of
`checks/Ska/DownParV.lean`, at `es = treeEs l th`). -/
def TW (es : List (Nat × Lazy S)) (z r : Nat) : Prop := ∃ e ∈ es, e.1 = z ∧ r ∈ flattenNeed e.2.sure.ned

theorem TW.mono {es es' : List (Nat × Lazy S)} (hs : ∀ e ∈ es, e ∈ es') {z r : Nat} (h : TW es z r) :
    TW es' z r := by
  obtain ⟨e, he, h1, h2⟩ := h; exact ⟨e, hs e he, h1, h2⟩

theorem TW.split {es es1 es2 : List (Nat × Lazy S)} (hs : ∀ e ∈ es, e ∈ es1 ∨ e ∈ es2) {z r : Nat}
    (h : TW es z r) : TW es1 z r ∨ TW es2 z r := by
  obtain ⟨e, he, h1, h2⟩ := h
  rcases hs e he with h' | h'
  · exact Or.inl ⟨e, h', h1, h2⟩
  · exact Or.inr ⟨e, h', h1, h2⟩

theorem mem_treeEs_mk {e : Nat × Lazy S} {o : Nat} {s : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)} :
    e ∈ treeEs (mk s f b) o ↔ e = (o, mk s f b) ∨ e ∈ bondEntries b ∨ e ∈ forkEntries f := by
  simp [treeEs, entries]

theorem mem_forkEntries_cons {e : Nat × Lazy S} {oy on : Nat} {y n : Lazy S} {rest : List (ForkE S)} :
    e ∈ forkEntries (((oy, y), (on, n)) :: rest) ↔ e ∈ treeEs y oy ∨ e ∈ treeEs n on ∨ e ∈ forkEntries rest := by
  simp only [forkEntries, treeEs, List.mem_append, or_assoc]

theorem mem_bondEntries_cons {e : Nat × Lazy S} {ob : Nat} {lb : Lazy S} {rest : List (Nat × Lazy S)} :
    e ∈ bondEntries ((ob, lb) :: rest) ↔ e ∈ treeEs lb ob ∨ e ∈ bondEntries rest := by
  simp only [bondEntries, treeEs, List.mem_append]

/-- **What a piece of `+fork`'s loop makes** (the kids `es`): their registers lie in `[lo, hi)` (fresh),
each at one label, every label from `B` on (new). -/
structure KW (B lo hi : Nat) (es : List (Nat × Lazy S)) : Prop where
  le : lo ≤ hi
  rng : ∀ z r, TW es z r → lo ≤ r ∧ r < hi
  one : ∀ z z' r, TW es z r → TW es z' r → z = z'
  lab : ∀ z r, TW es z r → B ≤ z

/-- Fewer kids' registers (`TW.mono` for fewer entries). -/
theorem KW.sub {B lo hi : Nat} {es es' : List (Nat × Lazy S)} (h : KW B lo hi es')
    (hs : ∀ z r, TW es z r → TW es' z r) : KW B lo hi es :=
  ⟨h.le, fun z r hw => h.rng z r (hs z r hw), fun z z' r hw hw' => h.one z z' r (hs z r hw) (hs z' r hw'),
    fun z r hw => h.lab z r (hs z r hw)⟩

theorem KW.nil {B lo hi : Nat} {es : List (Nat × Lazy S)} (hl : lo ≤ hi) (hs : ∀ e, e ∉ es) : KW B lo hi es :=
  ⟨hl, fun _ _ ⟨e, he, _⟩ => absurd he (hs e), fun _ _ _ ⟨e, he, _⟩ => absurd he (hs e),
    fun _ _ ⟨e, he, _⟩ => absurd he (hs e)⟩

theorem KW.wid {B lo hi lo' hi' : Nat} {es : List (Nat × Lazy S)} (h : KW B lo hi es) (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : KW B lo' hi' es :=
  ⟨by have := h.le; omega, fun z r hw => by have := h.rng z r hw; omega, h.one, h.lab⟩

/-- **Two pieces in a row** (the second starting at or after the end of the first). -/
theorem KW.join {B lo mid mid' hi : Nat} {es es1 es2 : List (Nat × Lazy S)} (h1 : KW B lo mid es1)
    (h2 : KW B mid' hi es2) (hm : mid ≤ mid') (hs : ∀ e ∈ es, e ∈ es1 ∨ e ∈ es2) : KW B lo hi es where
  le := by have := h1.le; have := h2.le; omega
  rng z r h := by
    have := h1.le; have := h2.le
    rcases TW.split hs h with h | h
    · have := h1.rng z r h; omega
    · have := h2.rng z r h; omega
  one z z' r h h' := by
    rcases TW.split hs h with h | h <;> rcases TW.split hs h' with h' | h'
    · exact h1.one z z' r h h'
    · have := h1.rng z r h; have := h2.rng z' r h'; omega
    · have := h2.rng z r h; have := h1.rng z' r h'; omega
    · exact h2.one z z' r h h'
  lab z r h := by
    rcases TW.split hs h with h | h
    · exact h1.lab z r h
    · exact h2.lab z r h

/-! ## A pending entry -/

/-- **A fork entry right before its `+insert-hop`**: the `%brz` at `i1` to the kids `k0`, `k1`, which
hop to the join `bj` passing registers from `R` on; `bj` (parameters `P`) hops to the reserved `o2`,
which has no block. -/
structure Pend (bl : Map Blob) (R i1 k0 k1 bj o2 : Nat) (P : List Nat) : Prop where
  i1 : ∃ c, EndAt bl i1 [] (Termin.brz c (jmp0 k0) (jmp0 k1))
  k0 : ∃ a, EndAt bl k0 [] (Termin.hop ⟨a, bj⟩) ∧ ∀ r, some r ∈ a → R ≤ r
  k1 : ∃ a, EndAt bl k1 [] (Termin.hop ⟨a, bj⟩) ∧ ∀ r, some r ∈ a → R ≤ r
  bj : EndAt bl bj P (Termin.hop (jmp0 o2))
  o2 : HoonMap.get bl o2 = Option.none

/-- The island of a pending entry (as `Isl.ofFJ` and `Isl.grow` build it). -/
abbrev PC (i1 k0 k1 bj o2 : Nat) (x : Nat) : Prop := (x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2) ∨ x = i1

/-- Every register a jump of the island passes is at least `R`. -/
theorem Pend.args {bl : Map Blob} {R i1 k0 k1 bj o2 : Nat} {P : List Nat} (hp : Pend bl R i1 k0 k1 bj o2 P)
    {y : Nat} (hy : PC i1 k0 k1 bj o2 y) {b : Blob} {j : Jmp} (hb : HoonMap.get bl y = some b)
    (hj : j ∈ getJmps b.fin) {r : Nat} (hr : some r ∈ j.args) : R ≤ r := by
  rcases hy with (rfl | rfl | rfl | rfl) | rfl
  · obtain ⟨a, ⟨b', hb', -, hf⟩, ha⟩ := hp.k0
    rw [hb] at hb'; cases hb'; rw [hf] at hj
    simp only [getJmps, List.mem_singleton] at hj; subst hj
    exact ha r hr
  · obtain ⟨a, ⟨b', hb', -, hf⟩, ha⟩ := hp.k1
    rw [hb] at hb'; cases hb'; rw [hf] at hj
    simp only [getJmps, List.mem_singleton] at hj; subst hj
    exact ha r hr
  · obtain ⟨b', hb', -, hf⟩ := hp.bj
    rw [hb] at hb'; cases hb'; rw [hf] at hj
    simp only [getJmps, List.mem_singleton] at hj; subst hj
    simp [jmp0] at hr
  · rw [hp.o2] at hb; cases hb
  · obtain ⟨c, b', hb', -, hf⟩ := hp.i1
    rw [hb] at hb'; cases hb'; rw [hf] at hj
    simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [jmp0] at hr

/-- Every jump into `o2` passes nothing (the island is closed backward). -/
theorem Pend.into {bl : Map Blob} {R i1 k0 k1 bj o2 bo : Nat} {P : List Nat} (hp : Pend bl R i1 k0 k1 bj o2 P)
    (I : Isl (PC i1 k0 k1 bj o2) bl bo) {k : Nat} {c : Blob} {j : Jmp} (hc : HoonMap.get bl k = some c)
    (hj : j ∈ finJumps c.fin) (ex : j.there = o2) : j.args = [] := by
  have hk := I.bwd o2 (Or.inl (Or.inr (Or.inr (Or.inr rfl)))) k c hc j hj ex
  have nb : ∀ b', HoonMap.get bl bj = some b' → bj ≠ o2 := fun b' hb' e => by rw [e, hp.o2] at hb'; cases hb'
  obtain ⟨b'', hbj, -, -⟩ := hp.bj
  rcases hk with (rfl | rfl | rfl | rfl) | rfl
  · obtain ⟨a, ⟨b', hb', -, hf⟩, -⟩ := hp.k0
    rw [hc] at hb'; cases hb'; rw [hf] at hj
    simp only [finJumps, List.mem_singleton] at hj; subst hj
    exact absurd ex (nb _ hbj)
  · obtain ⟨a, ⟨b', hb', -, hf⟩, -⟩ := hp.k1
    rw [hc] at hb'; cases hb'; rw [hf] at hj
    simp only [finJumps, List.mem_singleton] at hj; subst hj
    exact absurd ex (nb _ hbj)
  · rw [hc] at hbj; cases hbj
    obtain ⟨b', hb', -, hf⟩ := hp.bj
    rw [hc] at hb'; cases hb'; rw [hf] at hj
    simp only [finJumps, List.mem_singleton] at hj; subst hj; rfl
  · rw [hp.o2] at hc; cases hc
  · obtain ⟨c', b', hb', -, hf⟩ := hp.i1
    rw [hc] at hb'; cases hb'; rw [hf] at hj
    simp only [finJumps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl

/-! ## Kept paths (track C9d) -/

/-- **Every path of `bl` is a path of `bl'`** (the soft map's key clause `SoftKey` reads paths). -/
def RPres (bl bl' : Map Blob) : Prop := ∀ x z, RFrom bl x z → RFrom bl' x z

theorem RPres.refl (bl : Map Blob) : RPres bl bl := fun _ _ h => h

theorem RPres.trans {a b c : Map Blob} (h1 : RPres a b) (h2 : RPres b c) : RPres a c := fun x z h => h2 x z (h1 x z h)

/-- **Blocks that keep their jump targets** keep every path (track C9i: `+sect`'s threading changes the
arguments of two hops). -/
theorem rpres_ofThere {bl bl' : Map Blob}
    (h : ∀ x b, HoonMap.get bl x = some b → ∃ b', HoonMap.get bl' x = some b' ∧
      ∀ j ∈ getJmps b.fin, ∃ j' ∈ getJmps b'.fin, j'.there = j.there) : RPres bl bl' := by
  intro x z hr
  induction hr with
  | refl => exact RFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨b', hb', hj'⟩ := h _ _ hb
    obtain ⟨j', hj1, e⟩ := hj' _ hj
    exact RFrom.step hb' hj1 (e ▸ ih)

/-- **Blocks that keep their ends** keep every path. -/
theorem rpres_of {bl bl' : Map Blob}
    (h : ∀ x b, HoonMap.get bl x = some b → ∃ b', HoonMap.get bl' x = some b' ∧ b'.fin = b.fin) : RPres bl bl' :=
  rpres_ofThere fun x b hb => by
    obtain ⟨b', hb', hf⟩ := h x b hb
    exact ⟨b', hb', fun j hj => ⟨j, by rw [hf]; exact hj, rfl⟩⟩

/-- Every label keeps its block's end (`SameAt` at the labels that have a block). -/
theorem rpres_sameAt {bl bl' : Map Blob} (h : ∀ x b, HoonMap.get bl x = some b → SameAt x bl bl') : RPres bl bl' :=
  rpres_of fun x b hb => by obtain ⟨b', hb', -, hf⟩ := (h x b hb).1 b hb; exact ⟨b', hb', hf⟩

/-- A block put at a label that had none. -/
theorem rpres_put {bl : Map Blob} {k : Nat} {b : Blob} (hk : HoonMap.get bl k = Option.none) :
    RPres bl (HoonMap.put bl k b) :=
  rpres_of fun x b0 hb => ⟨b0, by rw [HoonMap.get_put, if_neg (fun e => by rw [e, hk] at hb; cases hb)]; exact hb, rfl⟩

/-- **`+insert-hop` at a pending entry keeps every path**: the entry `a` now hops to the `%brz` at
`i1`, which reaches `o2` through the kid `k0` and the join `bj`, and `o2` has the entry's old end. -/
theorem rpres_pendHop {g g' : Comp.Gen Map} {R a i1 k0 k1 bj o2 : Nat} {P : List Nat} {u : Unit}
    (hp : Pend g.blocks R i1 k0 k1 bj o2 P) (h1 : a ≠ i1) (h2 : a ≠ k0) (h3 : a ≠ bj)
    (e : (insertHop a i1 o2 : CM Map Unit) g = some (u, g')) : RPres g.blocks g'.blocks := by
  by_cases hd : g.drop = true
  · unfold insertHop at e; simp only [hd, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact RPres.refl _
  obtain ⟨b, t, hb, hf, -, -, -, hbl⟩ := insertHop_eq (Bool.eq_false_iff.mpr hd) e
  have hno : ∀ x, HoonMap.get g.blocks x ≠ Option.none → x ≠ o2 := fun x hx hx2 => hx (by rw [hx2]; exact hp.o2)
  have ag : ∀ x, x ≠ a → HoonMap.get g.blocks x ≠ Option.none → HoonMap.get g'.blocks x = HoonMap.get g.blocks x :=
    fun x hxa hx => by rw [hbl, HoonMap.get_put, if_neg hxa, HoonMap.get_put, if_neg (hno x hx)]
  have hao2 : a ≠ o2 := hno a (by rw [hb]; simp)
  obtain ⟨c, bi, hbi, -, hfi⟩ := hp.i1
  obtain ⟨a0, ⟨bk, hbk, -, hfk⟩, -⟩ := hp.k0
  obtain ⟨bb, hbb, -, hfb⟩ := hp.bj
  -- the detour from `a` to its old target
  have det : ∀ z, RFrom g'.blocks t.there z → RFrom g'.blocks a z := by
    intro z hz
    have ga : HoonMap.get g'.blocks a = some { b with body := [], fin := Termin.hop ⟨[], i1⟩ } := by
      rw [hbl, HoonMap.get_put, if_pos rfl]
    have go : HoonMap.get g'.blocks o2 = some ⟨[], b.body, b.fin⟩ := by
      rw [hbl, HoonMap.get_put, if_neg (Ne.symm hao2), HoonMap.get_put, if_pos rfl]
    have s4 : RFrom g'.blocks o2 z := RFrom.step go (by show t ∈ getJmps b.fin; rw [hf]; simp [getJmps]) hz
    have s3 : RFrom g'.blocks bj z := RFrom.step (j := jmp0 o2) (by rw [ag bj (Ne.symm h3) (by rw [hbb]; simp)]; exact hbb)
      (by rw [hfb]; simp [getJmps, jmp0]) s4
    have s2 : RFrom g'.blocks k0 z := RFrom.step (j := ⟨a0, bj⟩) (by rw [ag k0 (Ne.symm h2) (by rw [hbk]; simp)]; exact hbk)
      (by rw [hfk]; simp [getJmps]) s3
    have s1 : RFrom g'.blocks i1 z := RFrom.step (j := jmp0 k0) (by rw [ag i1 (Ne.symm h1) (by rw [hbi]; simp)]; exact hbi)
      (by rw [hfi]; simp [getJmps, jmp0]) s2
    exact RFrom.step (j := ⟨[], i1⟩) ga (by simp [getJmps]) s1
  intro x z hr
  induction hr with
  | refl => exact RFrom.refl _
  | @step x z bx j hbx hj _ ih =>
    by_cases hxa : x = a
    · subst hxa; rw [hb] at hbx; cases hbx
      rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact det z ih
    · exact RFrom.step (by rw [ag x hxa (by rw [hbx]; simp)]; exact hbx) hj ih

/-- **`+insert-hop` at a pending entry keeps `FS` and `RG`**: `F1`..`F4` from the island, the rank, `DPV`
at the entry (whose virtual parameters hold the join's parameters `P`), and `R` above every parameter
and virtual parameter; `V` has nothing at the island's labels. -/
theorem fs_pendHop {V : Nat → List Nat} {R B : Nat} (hVR : ∀ z p, p ∈ V z → p < R)
    (hVB : ∀ z, B ≤ z → V z = []) {W : Nat → Nat → Prop} {g g' : Comp.Gen Map}
    {a i1 k0 k1 bj o2 : Nat} {P : List Nat} {u : Unit}
    (h : FS V R W g) (hWB : ∀ z r, W z r → B ≤ z) (hR : RG g) (hp : Pend g.blocks R i1 k0 k1 bj o2 P)
    (I : Isl (PC i1 k0 k1 bj o2) g.blocks g.bo) (hCB : ∀ x, PC i1 k0 k1 bj o2 x → B ≤ x) (hB1 : 1 ≤ B)
    (ha : a < B) (hP : ∀ q ∈ P, q ∈ V a)
    (e : (insertHop a i1 o2 : CM Map Unit) g = some (u, g')) : FS V R W g' ∧ RG g' ∧ g'.bo = g.bo := by
  have hd := hR.drop
  have nC : ¬ PC i1 k0 k1 bj o2 a := fun hx => by have := hCB a hx; omega
  have co2 : PC i1 k0 k1 bj o2 o2 := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have rch := I.reach nC (Or.inr rfl) co2
  obtain ⟨-, ⟨ρ, hρ⟩, -⟩ := hR.rk
  have nc := noCyc_of_rank hρ
  have hF : ∀ b t, HoonMap.get g.blocks a = some b → b.fin = Termin.hop t →
      ¬ RFrom g.blocks i1 a ∧ ¬ RFrom g.blocks t.there a ∧ ¬ RFrom g.blocks t.there o2 ∧
      (∀ y by' j r, HoonMap.get g.blocks y = some by' → j ∈ getJmps by'.fin → RFrom g.blocks j.there a →
        some r ∈ j.args → ∀ z, RFrom g.blocks i1 z → OkAt g.blocks V r z) ∧
      (∀ y by' j r, HoonMap.get g.blocks y = some by' → j ∈ getJmps by'.fin → RFrom g.blocks j.there o2 →
        some r ∈ j.args → ∀ z, RFrom g.blocks t.there z → OkAt g.blocks V r z) := by
    intro b t hb hf
    refine ⟨fun r => rch.1 (rfrom_jreach r), nc a b t hb (by rw [hf]; simp [getJmps]),
      fun r => rch.2 b t hb hf (rfrom_jreach r), ?_, ?_⟩
    · intro y by' j r hy hj hra hr z hz
      have hzC := jreach_fwd I.fwd (rfrom_jreach hz) (Or.inr rfl)
      refine ⟨by rw [hVB z (hCB z hzC)]; exact List.not_mem_nil, fun bz hbz hm => ?_⟩
      have sa := h.dpv y by' j hy hj r hr a hra
      rcases hzC with (rfl | rfl | rfl | rfl) | rfl
      · obtain ⟨a', ⟨b', hb', hp', -⟩, -⟩ := hp.k0
        rw [hbz] at hb'; cases hb'; rw [hp'] at hm; cases hm
      · obtain ⟨a', ⟨b', hb', hp', -⟩, -⟩ := hp.k1
        rw [hbz] at hb'; cases hb'; rw [hp'] at hm; cases hm
      · obtain ⟨b', hb', hp', -⟩ := hp.bj
        rw [hbz] at hb'; cases hb'; rw [hp'] at hm
        exact sa.1 (hP r hm)
      · rw [hp.o2] at hbz; cases hbz
      · obtain ⟨c, b', hb', hp', -⟩ := hp.i1
        rw [hbz] at hb'; cases hb'; rw [hp'] at hm; cases hm
    · intro y by' j r hy hj hro hr z hz
      have hthC := jreach_bwd I.bwd (rfrom_jreach hro) co2
      have hyC := I.bwd _ hthC y by' hy j (by rw [← getJmps_eq]; exact hj) rfl
      have hRr := hp.args hyC hy hj hr
      exact ⟨fun hm => by have := hVR z r hm; omega, fun bz hbz hm => by have := h.pl z bz hbz r hm; omega⟩
  have D := downParV_insertHop e h.dpv hp.o2 hF
  obtain ⟨b, t, hb, hf, hpar, hbo, -, hbl⟩ := insertHop_eq hd e
  have hre : g.re ≤ g'.re := (rb_insertHop a i1 o2 g u g' e).1
  refine ⟨⟨D, fun k c hc => ?_, Nat.le_trans h.re hre, fun y c j r hc hj hr hRr => ?_⟩, ?_, hbo⟩
  · rw [hbl, HoonMap.get_put, HoonMap.get_put] at hc
    split at hc
    · cases hc; intro q hq; rw [hpar] at hq; cases hq
    · split at hc
      · cases hc; intro q hq; cases hq
      · exact h.pl k c hc
  · rw [hbl, HoonMap.get_put, HoonMap.get_put] at hc
    split at hc
    · cases hc; simp only [getJmps, List.mem_singleton] at hj; subst hj; cases hr
    · split at hc
      · cases hc; have := hWB a r (h.kj a b j r hb hj hr hRr); omega
      · exact h.kj y c j r hc hj hr hRr
  · obtain ⟨c, hc⟩ := hp.i1
    exact (rg_insertHop (T := fun _ => True) hR e (by have := hCB i1 (Or.inr rfl); omega) hc.hasPar
      (by have := hCB o2 co2; omega) (I.lt o2 co2) hp.o2
      (fun k c j hc hj ex => hp.into I hc hj ex) rch.1 (fun b t hb hf => ⟨rch.2 b t hb hf, trivial⟩) trivial).1

/-! ## `+fork-need`, then the loop -/

/-- **What `+fork-need` leaves**: the kids `o0`, `o1` hop to the join `bo` passing the new needs'
registers (from `re` on), the join's parameters are the old need's and it hops to `o`. -/
theorem forkNeed_post {ned : Need} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Need × Need}
    (hd : g.drop = false) (h0 : o0 ≠ g.bo) (h1 : o1 ≠ g.bo) (h01 : o0 ≠ o1)
    (e : (forkNeed ned o o0 o1 : CM Map (Need × Need)) g = some (p, g')) :
    g.re ≤ g'.re ∧
    HoonMap.get g'.blocks o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed p.1).map some, g.bo⟩⟩ ∧
    HoonMap.get g'.blocks o1 = some ⟨[], [], Termin.hop ⟨(flattenNeed p.2).map some, g.bo⟩⟩ ∧
    HoonMap.get g'.blocks g.bo = some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ ∧
    (∀ x, x ∈ flattenNeed p.1 ∨ x ∈ flattenNeed p.2 → g.re ≤ x ∧ x < g'.re) ∧
    ∀ x, x ∈ flattenNeed p.1 → x ∉ flattenNeed p.2 := by
  unfold forkNeed at e
  obtain ⟨⟨n0, n1⟩, ga, ea, e⟩ := bind_some e
  obtain ⟨⟨k, rfl⟩, -, -, -, -, hdis, hfr⟩ := forkNeedGo_spec ned g ga n0 n1 ea
  dsimp only at e
  obtain ⟨barg, gb, eb, e⟩ := bind_some e
  obtain ⟨u0, gc, ec, e⟩ := bind_some e
  obtain ⟨u1, gd, ed, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at eb
  obtain ⟨rfl, rfl⟩ := eb
  have db : (Gen.emitted ({ g with re := g.re + k } : Comp.Gen Map) ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩).drop =
    false := hd
  obtain ⟨bc, -, dc⟩ := emir_eq db ec
  obtain ⟨bd, -, -⟩ := emir_eq (dc.trans db) ed
  have rc := (rb_emir _ _ _ _ _ ec).1
  have rd := (rb_emir _ _ _ _ _ ed).1
  have bb : (({ g with re := g.re + k } : Comp.Gen Map).emitted ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩).blocks =
      HoonMap.put g.blocks g.bo ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ := by simp [Gen.emitted, hd]
  rw [bd, bc, bb]
  have hk : g.re + k ≤ gd.re := by simp [Gen.emitted] at rc; omega
  refine ⟨by omega, ?_, ?_, ?_, fun x hx => ?_,
    fun x h0 h1 => hdis x ((mem_flatten n0 x).mp h0) ((mem_flatten n1 x).mp h1)⟩
  · rw [HoonMap.get_put, HoonMap.get_put, if_neg h01, if_pos rfl]
  · rw [HoonMap.get_put, if_pos rfl]
  · rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, if_neg (Ne.symm h1), if_neg (Ne.symm h0), if_pos rfl]
  · have hm : NMem n0 x ∨ NMem n1 x := by
      rcases hx with hx | hx
      · exact Or.inl ((mem_flatten n0 x).mp hx)
      · exact Or.inr ((mem_flatten n1 x).mp hx)
    have := hfr x hm
    dsimp only at this
    omega

/-- The jumps of a `%brz` to two hops with no arguments pass nothing. -/
theorem brz0_nil (c a b : Nat) : ∀ j ∈ getJmps (Termin.brz c (jmp0 a) (jmp0 b)), ∀ r, some r ∉ j.args := by
  intro j hj r hr
  simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> simp [jmp0] at hr

/-- The join of a fork entry, as two `EndAt` of one label name one target. -/
theorem endAt_there {bl : Map Blob} {x t t' : Nat} {p p' : List Nat} {a a' : List (Option Nat)}
    (h : EndAt bl x p (Termin.hop ⟨a, t⟩)) (h' : EndAt bl x p' (Termin.hop ⟨a', t'⟩)) : t = t' := by
  obtain ⟨b1, hb1, -, hf1⟩ := h
  obtain ⟨b2, hb2, -, hf2⟩ := h'
  rw [hb1] at hb2; cases hb2; rw [hf1] at hf2
  simp only [Termin.hop.injEq, Jmp.mk.injEq] at hf2
  exact hf2.2

/-- **What `+fork`'s loop on `l` (target `o`, kids `o0`, `o1`) leaves**, from `g` to `g'` with the
result trees `p`: `FS` with the result trees' registers added to `W`, those registers fresh, each at one
label, at labels from `B` on (`KW`), the kids hopping to the join `g.bo` passing registers from `R` on,
the join's parameters `l`'s sure need. -/
structure FLPost (V : Nat → List Nat) (R B : Nat) (W : Nat → Nat → Prop) (l : Lazy S) (o o0 o1 : Nat)
    (g g' : Comp.Gen Map) (p : Lazy S × Lazy S) : Prop where
  fs : FS V R (fun z r => W z r ∨ TW (treeEs p.1 o0 ++ treeEs p.2 o1) z r) g'
  kw : KW B g.re g'.re (treeEs p.1 o0 ++ treeEs p.2 o1)
  k0 : ∃ a, EndAt g'.blocks o0 [] (Termin.hop ⟨a, g.bo⟩) ∧ ∀ r, some r ∈ a → R ≤ r
  k1 : ∃ a, EndAt g'.blocks o1 [] (Termin.hop ⟨a, g.bo⟩) ∧ ∀ r, some r ∈ a → R ≤ r
  bj : EndAt g'.blocks g.bo (flattenNeed l.sure.ned) (Termin.hop (jmp0 o))
  /-- Track C9d: every path is kept (`rpres_pendHop` at each entry). -/
  rp : RPres g.blocks g'.blocks

/-- **`+fork-sure` keeps `FS`, its two kids' registers joining `W`** (fresh, each at one label: `KW`):
from `RG`, `FS`, `o0`, `o1` reserved (`FPre`) at labels from `B` on, `V` and the sure need below `R`.
The kids hop to the join passing the two new needs, the only jumps that pass a register from `R` on. -/
theorem fs_forkSure {V : Nat → List Nat} {R B : Nat} {W : Nat → Nat → Prop} {sur : Sure S} {o o0 o1 : Nat}
    {g g' : Comp.Gen Map} {p : Sure S × Sure S} (hVR : ∀ z q, q ∈ V z → q < R) (h : RG g) (hf : FS V R W g)
    (P : FPre o o0 o1 g) (hB0 : B ≤ o0) (hB1 : B ≤ o1) (hroot : ∀ q ∈ flattenNeed sur.ned, q < R)
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    FS V R (fun z r => W z r ∨ TW [(o0, ofSure p.1), (o1, ofSure p.2)] z r) g' ∧
      KW B g.re g'.re [(o0, ofSure p.1), (o1, ofSure p.2)] := by
  have hd := h.drop
  have ol : o < g.bo := P.jo.2.1
  have pb0 := P.b0
  have pb1 := P.b1
  obtain ⟨-, -, -, -, -, gets⟩ := rg_forkSure h P e
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, gn, en, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rn, g0e, g1e, gbe, fre, fdis⟩ := forkNeed_post hd (by omega) (by omega) P.ne en
  have Ds := downParV_forkNeed hf.dpv h.lab (fun k b j hb hj => h.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj))
    (fun k b hb q hq => Nat.lt_of_lt_of_le (hf.pl k b hb q hq) hf.re) (fun z q hq => Nat.lt_of_lt_of_le (hVR z q hq) hf.re)
    (fun q hq => Nat.lt_of_lt_of_le (hroot q hq) hf.re) ol P.b0 P.b1 P.ne0 P.ne1 P.n0 P.n1
    (fun k b j hb hj ex => P.i0 k b hb j (by rw [← getJmps_eq]; exact hj) ex)
    (fun k b j hb hj ex => P.i1 k b hb j (by rw [← getJmps_eq]; exact hj) ex) en
  refine ⟨⟨Ds, fun k b hb q hq => ?_, Nat.le_trans hf.re rn, fun y b j r hb hj hr hRr => ?_⟩, ?_⟩
  · by_cases k0 : k = o0
    · subst k0; rw [g0e] at hb; cases hb; cases hq
    by_cases k1 : k = o1
    · subst k1; rw [g1e] at hb; cases hb; cases hq
    by_cases kb : k = g.bo
    · subst kb; rw [gbe] at hb; cases hb; exact hroot q hq
    · rw [gets k k0 k1 kb] at hb; exact hf.pl k b hb q hq
  · by_cases k0 : y = o0
    · rw [k0, g0e] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp hr
      have := Option.some.inj ex; subst this
      exact Or.inr ⟨_, List.mem_cons_self .., k0.symm, hx⟩
    by_cases k1 : y = o1
    · rw [k1, g1e] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp hr
      have := Option.some.inj ex; subst this
      exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), k1.symm, hx⟩
    by_cases kb : y = g.bo
    · rw [kb, gbe] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
    · rw [gets y k0 k1 kb] at hb; exact Or.inl (hf.kj y b j r hb hj hr hRr)
  · refine ⟨rn, fun z r hz => ?_, fun z z' r hz hz' => ?_, fun z r hz => ?_⟩
    · obtain ⟨e, he, rfl, hr⟩ := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact fre r (Or.inl hr)
      · exact fre r (Or.inr hr)
    · obtain ⟨e, he, rfl, hr⟩ := hz
      obtain ⟨e', he', rfl, hr'⟩ := hz'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      · rfl
      · exact absurd hr' (fdis r hr)
      · exact absurd hr (fdis r hr')
      · rfl
    · obtain ⟨e, he, rfl, hr⟩ := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hB0
      · exact hB1

section Fork
variable (rc : Nat)

set_option maxRecDepth 4096 in
mutual
/-- **`+fork`'s loop keeps `FS`** (the facts of the shape from `rg_forkLoop`), the result trees'
registers joining `W`: from `RG`, `FS`, `W` at labels from `B` on, `o0`, `o1` reserved (`FPre`) and new
(at least `B`), the entries below `B`, the root's sure need below `R` and the entries' sure needs
virtual at the entries. -/
theorem fs_forkLoop {V : Nat → List Nat} {R B : Nat} (hVR : ∀ z p, p ∈ V z → p < R)
    (hVB : ∀ z, B ≤ z → V z = []) (hB1 : 1 ≤ B) :
    ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Comp.Gen Map) (p : Lazy S × Lazy S) (W : Nat → Nat → Prop), RG g →
    FS V R W g → (∀ z r, W z r → B ≤ z) → B ≤ g.bo →
    FPre o o0 o1 g → B ≤ o0 → B ≤ o1 → (∀ e, e ∈ Labs (entries l) → e < B) →
    (∀ q ∈ flattenNeed l.sure.ned, q < R) → TreeV V (entries l) →
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (p, g') → FLPost V R B W l o o0 o1 g g' p
  | mk sur fk bd, o, o0, o1, g, g', p, W, h, hf, hWB, hB, P, hB0, hB1', E, hroot, hT, e => by
    have hd := h.drop
    have ol : o < g.bo := P.jo.2.1
    have pb0 := P.b0
    have pb1 := P.b1
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, gs, es, e⟩ := bind_some e
    obtain ⟨Rs, -, -, bos, -, gets⟩ := rg_forkSure h P es
    have FSs := fs_forkSure hVR h hf P hB0 hB1' hroot es
    unfold forkSure at es
    obtain ⟨⟨n0, n1⟩, gn, en, es⟩ := bind_some es
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at es
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := es
    obtain ⟨rn, g0e, g1e, gbe, fre, fdis⟩ := forkNeed_post hd (by omega) (by omega) P.ne en
    have Fs := FSs.1
    have hWB1 : ∀ z r, (W z r ∨ TW [(o0, ofSure ⟨n0, sur.lok⟩), (o1, ofSure ⟨n1, sur.lok⟩)] z r) → B ≤ z :=
      fun z r hz => Or.elim hz (hWB z r) (FSs.2.lab z r)
    dsimp only at e
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have EF : ∀ x, x ∈ Labs (forkEntries fk) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inr hx)
    have EBd : ∀ x, x ∈ Labs (bondEntries bd) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inl hx)
    have TF : TreeV V (forkEntries fk) := hT.mono fun e he => by rw [entries]; exact List.mem_append_right _ he
    have TB : TreeV V (bondEntries bd) := hT.mono fun e he => by rw [entries]; exact List.mem_append_left _ he
    have F2P := rg_forkForks rc fk gn g2 _ Rs (fun x hx => by have := E x (EF x hx); omega) e2
    have F2f := fs_forkForks hVR hVB hB1 fk gn g2 _ _ Rs Fs hWB1 (by omega) (fun x hx => E x (EF x hx)) TF e2
    have bo2 := F2P.fr.bo
    have F3P := rg_forkBonds rc bd g2 g3 _ F2P.rg (fun x hx => by have := E x (EBd x hx); omega) e3
    have F3f := fs_forkBonds hVR hVB hB1 bd g2 g3 _ _ F2P.rg F2f.1 (fun z r hz => Or.elim hz (hWB1 z r) (F2f.2.1.lab z r))
      (by omega) (fun x hx => E x (EBd x hx)) TB e3
    have K : ∀ x, x < gn.bo → B ≤ x → SameAt x gn.blocks g3.blocks := fun x hx hBx =>
      (F2P.keep x hx fun hA => by have := E x (EF x hA); omega).trans
        (F3P.keep x (by omega) fun hA => by have := E x (EBd x hA); omega)
    have hfr : ∀ (m : Need), (∀ x, x ∈ flattenNeed m → g.re ≤ x) → ∀ r, some r ∈ (flattenNeed m).map some → R ≤ r :=
      fun m hm r hr => by
        obtain ⟨x, hx, ex⟩ := List.mem_map.mp hr
        have := Option.some.inj ex; subst this
        exact Nat.le_trans hf.re (hm x hx)
    -- the result trees' registers: the two roots' (`+fork-need`), then the forks' and the bonds'
    have hk : ∀ e, e ∈ treeEs (mk ⟨n0, sur.lok⟩ f0 b0) o0 ++ treeEs (mk ⟨n1, sur.lok⟩ f1 b1) o1 →
        e ∈ [(o0, mk ⟨n0, sur.lok⟩ f0 b0), (o1, mk ⟨n1, sur.lok⟩ f1 b1)] ∨
        e ∈ (forkEntries f0 ++ forkEntries f1) ++ (bondEntries b0 ++ bondEntries b1) := by
      intro e he
      simp only [List.mem_append, mem_treeEs_mk] at he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases he with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
    have K0 : KW B g.re gn.re [(o0, mk ⟨n0, sur.lok⟩ f0 b0), (o1, mk ⟨n1, sur.lok⟩ f1 b1)] :=
      FSs.2.sub fun z r hz => by
        obtain ⟨e, he, rfl, hr⟩ := hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., rfl, hr⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, hr⟩
    have K23 : KW B gn.re g3.re ((forkEntries f0 ++ forkEntries f1) ++ (bondEntries b0 ++ bondEntries b1)) :=
      F2f.2.1.join F3f.2.1 (Nat.le_refl _) fun e he => List.mem_append.mp he
    have hmemF : ∀ e, e ∈ forkEntries f0 ++ forkEntries f1 →
        e ∈ treeEs (mk ⟨n0, sur.lok⟩ f0 b0) o0 ++ treeEs (mk ⟨n1, sur.lok⟩ f1 b1) o1 := by
      intro e he
      rcases List.mem_append.mp he with h | h <;> simp [List.mem_append, mem_treeEs_mk, h]
    have hmemB : ∀ e, e ∈ bondEntries b0 ++ bondEntries b1 →
        e ∈ treeEs (mk ⟨n0, sur.lok⟩ f0 b0) o0 ++ treeEs (mk ⟨n1, sur.lok⟩ f1 b1) o1 := by
      intro e he
      rcases List.mem_append.mp he with h | h <;> simp [List.mem_append, mem_treeEs_mk, h]
    refine ⟨F3f.1.mono fun z r hz => ?_, K0.join K23 (Nat.le_refl _) hk,
      ⟨_, EndAt.same ⟨_, g0e, rfl, rfl⟩ (K o0 (by omega) hB0), hfr n0 fun x hx => (fre x (Or.inl hx)).1⟩,
      ⟨_, EndAt.same ⟨_, g1e, rfl, rfl⟩ (K o1 (by omega) hB1'), hfr n1 fun x hx => (fre x (Or.inr hx)).1⟩,
      EndAt.same ⟨_, gbe, rfl, rfl⟩ (K g.bo (by omega) (by omega)),
      ((rpres_of fun x b hb => ⟨b, by
          rw [gets x (fun e => by rw [e, P.n0] at hb; cases hb) (fun e => by rw [e, P.n1] at hb; cases hb)
            (fun e => by rw [e, h.none (Nat.le_refl _)] at hb; cases hb)]; exact hb, rfl⟩).trans F2f.2.2).trans F3f.2.2⟩
    rcases hz with ((hz | hz) | hz) | hz
    · exact Or.inl hz
    · obtain ⟨e, he, rfl, hr⟩ := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr ⟨_, List.mem_append_left _ (List.mem_cons_self ..), rfl, hr⟩
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl, hr⟩
    · exact Or.inr (hz.mono hmemF)
    · exact Or.inr (hz.mono hmemB)

/-- **`+fork`'s loop over the forks keeps `FS`**: per entry, the two kids' loops, the proxies, the two
`%brz`, then `+insert-hop` at each entry by `fs_pendHop` (the islands as in `rg_forkForks`); the result
trees' registers join `W`. -/
theorem fs_forkForks {V : Nat → List Nat} {R B : Nat} (hVR : ∀ z p, p ∈ V z → p < R)
    (hVB : ∀ z, B ≤ z → V z = []) (hB1 : 1 ≤ B) :
    ∀ (fk : List (ForkE S)) (g g' : Comp.Gen Map) (p : List (ForkE S) × List (ForkE S)) (W : Nat → Nat → Prop),
    RG g → FS V R W g → (∀ z r, W z r → B ≤ z) →
    B ≤ g.bo → (∀ e, e ∈ Labs (forkEntries fk) → e < B) → TreeV V (forkEntries fk) →
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (p, g') →
    FS V R (fun z r => W z r ∨ TW (forkEntries p.1 ++ forkEntries p.2) z r) g' ∧
      KW B g.re g'.re (forkEntries p.1 ++ forkEntries p.2) ∧ RPres g.blocks g'.blocks
  | [], g, g', p, W, h, hf, hWB, hB, E, hT, e => by
    rw [forkForks] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hf.mono fun _ _ h => Or.inl h, KW.nil (Nat.le_refl _) fun e he => by simp [forkEntries] at he, RPres.refl _⟩
  | ((oy, y), (on, n)) :: rest, g, g', p, W, h, hf, hWB, hB, E, hT, e => by
    have hd := h.drop
    have hb1 := h.rk.1
    have EL := labs_forkCons oy on y n rest
    have Eoy : oy < B := E oy ((EL oy).2 (Or.inl rfl))
    have Eon : on < B := E on ((EL on).2 (Or.inr (Or.inr (Or.inl rfl))))
    have Ey : ∀ x, x ∈ Labs (entries y) → x < B := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have En : ∀ x, x ∈ Labs (entries n) → x < B := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    have Er : ∀ x, x ∈ Labs (forkEntries rest) → x < B := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
    have TY : ∀ q ∈ flattenNeed y.sure.ned, q ∈ V oy := hT (oy, y) (by simp [forkEntries])
    have TN : ∀ q ∈ flattenNeed n.sure.ned, q ∈ V on := hT (on, n) (by simp [forkEntries])
    have TYs : TreeV V (entries y) := hT.mono fun e he => by simp [forkEntries, he]
    have TNs : TreeV V (entries n) := hT.mono fun e he => by simp [forkEntries, he]
    have TRs : TreeV V (forkEntries rest) := hT.mono fun e he => by simp [forkEntries, he]
    rw [forkForks] at e
    -- six `+oo`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    have r1 := (rb_oo _ _ _ e1).1
    obtain ⟨R1, -, rfl, bo1, bl1, d1⟩ := rg_oo (T := fun _ => True) h e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    have r2 := (rb_oo _ _ _ e2).1
    obtain ⟨R2, -, rfl, bo2, bl2, d2⟩ := rg_oo (T := fun _ => True) R1 e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    have r3 := (rb_oo _ _ _ e3).1
    obtain ⟨R3, -, rfl, bo3, bl3, d3⟩ := rg_oo (T := fun _ => True) R2 e3
    obtain ⟨a4, g4, e4, e⟩ := bind_some e
    have r4 := (rb_oo _ _ _ e4).1
    obtain ⟨R4, -, rfl, bo4, bl4, d4⟩ := rg_oo (T := fun _ => True) R3 e4
    obtain ⟨a5, g5, e5, e⟩ := bind_some e
    have r5 := (rb_oo _ _ _ e5).1
    obtain ⟨R5, -, rfl, bo5, bl5, d5⟩ := rg_oo (T := fun _ => True) R4 e5
    obtain ⟨a6, g6, e6, e⟩ := bind_some e
    have r6 := (rb_oo _ _ _ e6).1
    obtain ⟨R6, -, rfl, bo6, bl6, d6⟩ := rg_oo (T := fun _ => True) R5 e6
    -- two `+copy-tag`
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    have r7 := (rb_copyTag _ _ _ _ _ e7).1
    obtain ⟨R7, -, bo7, S7⟩ := rg_qm (T := fun _ => True) (QM.copyTag' _ _) R6 e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    have r8 := (rb_copyTag _ _ _ _ _ e8).1
    obtain ⟨R8, -, bo8, S8⟩ := rg_qm (T := fun _ => True) (QM.copyTag' _ _) R7 e8
    have B6 : g6.blocks = g.blocks := by rw [bl6, bl5, bl4, bl3, bl2, bl1]
    have S08 : ∀ x, SameAt x g.blocks g8.blocks := fun x => by rw [← B6]; exact (S7 x).trans (S8 x)
    have n8 : ∀ x, g.bo ≤ x → HoonMap.get g8.blocks x = Option.none := fun x hx => (S08 x).2 (h.none hx)
    have i8 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g8.blocks := fun x R hx => (jin_fresh h hx R).same S08
    have F8 : FS V R W g8 := hf.same S08 (by omega)
    -- the yes kid
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    have PY : FPre g4.bo g.bo g1.bo g8 :=
      ⟨by omega, by omega, n8 _ (by omega), i8 _ _ (by omega), by omega, by omega, n8 _ (by omega), i8 _ _ (by omega),
        by omega, jfit0 (by omega) (by omega) (fun b hb => by rw [n8 _ (by omega)] at hb; cases hb), by omega, by omega⟩
    have LY := rg_forkLoop rc y g4.bo g.bo g1.bo g8 g9 (ly0, ly1) R8 PY (fun x hx => by have := Ey x hx; omega) e9
    have LYf := fs_forkLoop hVR hVB hB1 y g4.bo g.bo g1.bo g8 g9 (ly0, ly1) W R8 F8 hWB (by omega) PY (by omega)
      (by omega) Ey (fun q hq => hVR oy q (TY q hq)) TYs e9
    obtain ⟨bY, JY⟩ := LY.fj
    have eY : bY = g8.bo := by
      obtain ⟨a, ha⟩ := JY.b0; obtain ⟨a', ha', -⟩ := LYf.k0; exact endAt_there ha ha'
    subst eY
    have bo9 := LY.fr.bo
    have lY := JY.lo
    have hY := JY.hi
    have notY : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g.bo → x ≠ g1.bo → SameAt x g8.blocks g9.blocks := fun x h1 h2 h3 h4 =>
      LY.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := Ey x hA; omega
    have tY : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g4.bo → JIn x (fun _ _ => False) g9.blocks := fun x h1 h2 h3 =>
      (i8 x _ h1).fr LY.fr h2 fun ht => ht.elim h3 fun ht => by obtain ⟨e, -, j, f⟩ := ht.jin (i8 x _ h1); exact f
    -- the no kid
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    dsimp only at e
    have n9 : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g.bo → x ≠ g1.bo → HoonMap.get g9.blocks x = Option.none :=
      fun x h1 h2 h3 h4 => (notY x h1 h2 h3 h4).2 (n8 x h1)
    have PN : FPre g5.bo g2.bo g3.bo g9 :=
      ⟨by omega, by omega, n9 _ (by omega) (by omega) (by omega) (by omega), tY _ (by omega) (by omega) (by omega),
        by omega, by omega, n9 _ (by omega) (by omega) (by omega) (by omega), tY _ (by omega) (by omega) (by omega),
        by omega, (jfit0 (g := g8) (by omega) (by omega) (fun b hb => by rw [n8 _ (by omega)] at hb; cases hb)).fr LY.fr,
        by omega, by omega⟩
    have LN := rg_forkLoop rc n g5.bo g2.bo g3.bo g9 g10 (ln0, ln1) LY.rg PN
      (fun x hx => by have := En x hx; omega) e10
    have LNf := fs_forkLoop hVR hVB hB1 n g5.bo g2.bo g3.bo g9 g10 (ln0, ln1) _ LY.rg LYf.fs
      (fun z r hz => Or.elim hz (hWB z r) (LYf.kw.lab z r)) (by omega) PN (by omega)
      (by omega) En (fun q hq => hVR on q (TN q hq)) TNs e10
    have hWBN : ∀ z r, ((W z r ∨ TW (treeEs ly0 g.bo ++ treeEs ly1 g1.bo) z r) ∨
        TW (treeEs ln0 g2.bo ++ treeEs ln1 g3.bo) z r) → B ≤ z := fun z r hz =>
      Or.elim hz (fun hz => Or.elim hz (hWB z r) (LYf.kw.lab z r)) (LNf.kw.lab z r)
    obtain ⟨bN, JN⟩ := LN.fj
    have eN : bN = g9.bo := by
      obtain ⟨a, ha⟩ := JN.b0; obtain ⟨a', ha', -⟩ := LNf.k0; exact endAt_there ha ha'
    subst eN
    have bo10 := LN.fr.bo
    have lN := JN.lo
    have hN := JN.hi
    have notN : ∀ x, g.bo ≤ x → x < g9.bo → x ≠ g2.bo → x ≠ g3.bo → SameAt x g9.blocks g10.blocks :=
      fun x h1 h2 h3 h4 => LN.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := En x hA; omega
    -- the two proxies
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    have r11 := (rb_proxy _ _ _ _ _ e11).1
    obtain ⟨R11, -, bo11, S11⟩ := rg_qm (T := fun _ => True) (QM.proxy' _ _) LN.rg e11
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    have r12 := (rb_proxy _ _ _ _ _ e12).1
    obtain ⟨R12, -, bo12, S12⟩ := rg_qm (T := fun _ => True) (QM.proxy' _ _) R11 e12
    have S1012 : ∀ x, SameAt x g10.blocks g12.blocks := fun x => (S11 x).trans (S12 x)
    have F12 := LNf.fs.same S1012 (by omega)
    have ky0 : ∃ args, EndAt g12.blocks g.bo [] (Termin.hop ⟨args, g8.bo⟩) := by
      obtain ⟨a, ha⟩ := JY.b0; exact ⟨a, (ha.same (notN _ (by omega) (by omega) (by omega) (by omega))).same (S1012 _)⟩
    have ky1 : ∃ args, EndAt g12.blocks g1.bo [] (Termin.hop ⟨args, g8.bo⟩) := by
      obtain ⟨a, ha⟩ := JY.b1; exact ⟨a, (ha.same (notN _ (by omega) (by omega) (by omega) (by omega))).same (S1012 _)⟩
    have kn0 : ∃ args, EndAt g12.blocks g2.bo [] (Termin.hop ⟨args, g9.bo⟩) := by
      obtain ⟨a, ha⟩ := JN.b0; exact ⟨a, ha.same (S1012 _)⟩
    have kn1 : ∃ args, EndAt g12.blocks g3.bo [] (Termin.hop ⟨args, g9.bo⟩) := by
      obtain ⟨a, ha⟩ := JN.b1; exact ⟨a, ha.same (S1012 _)⟩
    have jfk : ∀ x a t, EndAt g12.blocks x [] (Termin.hop ⟨a, t⟩) → JFit g12 (jmp0 x) := fun x a t ha => by
      obtain ⟨b, hb, hp, -⟩ := ha; exact jfit_of_get R12 hb (by rw [hp]; rfl)
    -- the two `%brz`
    obtain ⟨oi1y, g13, e13, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e13
    obtain ⟨rfl, hg13⟩ := e13
    obtain ⟨R13, Fr13, bl13, bo13, d13⟩ := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩) R12
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := ky0; exact jfk _ _ _ ha
        · obtain ⟨a, ha⟩ := ky1; exact jfk _ _ _ ha)
      (fun _ _ => trivial) (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    have F13 := F12.emitNil (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩) R12 rfl (brz0_nil py g.bo g1.bo)
    rw [hg13] at R13 Fr13 bl13 bo13 d13 F13
    obtain ⟨oi1n, g14, e14, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e14
    obtain ⟨rfl, hg14⟩ := e14
    have S1213 : ∀ x, x ≠ g12.bo → SameAt x g12.blocks g13.blocks := fun x hx => by rw [bl13]; exact SameAt.put hx
    obtain ⟨R14, -, bl14, bo14, d14⟩ := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩) R13
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := kn0; exact (jfk _ _ _ ha).fr Fr13
        · obtain ⟨a, ha⟩ := kn1; exact (jfk _ _ _ ha).fr Fr13)
      (fun _ _ => trivial) (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    have F14 := F13.emitNil (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩) R13 rfl (brz0_nil pn g2.bo g3.bo)
    rw [hg14] at R14 bl14 bo14 d14 F14
    have S1314 : ∀ x, x ≠ g13.bo → SameAt x g13.blocks g14.blocks := fun x hx => by rw [bl14]; exact SameAt.put hx
    have dd14 : g14.drop = false := R14.drop
    -- the yes island
    have IY9 := Isl.ofFJ JY (n9 _ (by omega) (by omega) (by omega) (by omega)) (i8 _ _ (by omega))
      (by omega) (by omega) (by omega)
    have cY : ∀ x, (x = g.bo ∨ x = g1.bo ∨ x = g8.bo ∨ x = g4.bo) → g.bo ≤ x ∧ x ≠ g2.bo ∧ x ≠ g3.bo ∧ x ≠ g5.bo := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
    have IY10 := IY9.fr LN.fr (fun x hx => notN x (cY x hx).1 (IY9.lt x hx) (cY x hx).2.1 (cY x hx).2.2.1)
      (fun x hx ht => ht.elim (cY x hx).2.2.2 fun ht => by
        obtain ⟨e, he, j, hj⟩ := ht.jin (IY9.bwd x hx)
        have := En e he; have := (cY e hj).1; omega)
    have IY13 := (IY10.same (bo' := g12.bo) (by omega) S1012).grow (bo' := g13.bo) (p := g12.bo)
      (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩)
      (by omega) (by omega) (jin_fresh R12 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl13] at IY13
    have IY14 := IY13.put (bl := g13.blocks) (bo' := g14.bo) (p := g13.bo)
      (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩) (by omega)
      (fun hx => by have := IY13.lt _ hx; omega)
      (fun j hj hx => by
        rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at hx); rcases hx with (hx | hx | hx | hx) | hx <;> omega))
    rw [← bl14] at IY14
    -- the no island
    have IN10 := Isl.ofFJ JN ((notN _ (by omega) (by omega) (by omega) (by omega)).2
        (n9 _ (by omega) (by omega) (by omega) (by omega))) (tY _ (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    have IN13 := (IN10.same (bo' := g12.bo) (by omega) S1012).put (bo' := g13.bo) (p := g12.bo)
      (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩) (by omega)
      (fun hx => by rcases hx with hx | hx | hx | hx <;> omega)
      (fun j hj hx => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at hx); rcases hx with hx | hx | hx | hx <;> omega))
    rw [← bl13] at IN13
    have IN14 := IN13.grow (bo' := g14.bo) (p := g13.bo) (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩)
      (by omega) (by omega) (jin_fresh R13 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl14] at IN14
    have nY14 : HoonMap.get g14.blocks g4.bo = Option.none :=
      (S1314 _ (by omega)).2 ((S1213 _ (by omega)).2 ((S1012 _).2
        ((notN _ (by omega) (by omega) (by omega) (by omega)).2 (n9 _ (by omega) (by omega) (by omega) (by omega)))))
    have nN14 : HoonMap.get g14.blocks g5.bo = Option.none :=
      (S1314 _ (by omega)).2 ((S1213 _ (by omega)).2 ((S1012 _).2
        ((notN _ (by omega) (by omega) (by omega) (by omega)).2 (n9 _ (by omega) (by omega) (by omega) (by omega)))))
    -- `+insert-hop` at the yes entry
    have kyT : ∀ x, x = g.bo ∨ x = g1.bo ∨ x = g8.bo → SameAt x g9.blocks g14.blocks := fun x hx => by
      have : g.bo ≤ x ∧ x < g9.bo ∧ x ≠ g2.bo ∧ x ≠ g3.bo ∧ x ≠ g12.bo ∧ x ≠ g13.bo := by
        rcases hx with rfl | rfl | rfl <;> omega
      exact (notN x this.1 this.2.1 this.2.2.1 this.2.2.2.1).trans ((S1012 x).trans
        ((S1213 x this.2.2.2.2.1).trans (S1314 x this.2.2.2.2.2)))
    have PDY : Pend g14.blocks R g12.bo g.bo g1.bo g8.bo g4.bo (flattenNeed y.sure.ned) :=
      ⟨⟨py, _, by rw [bl14, HoonMap.get_put, if_neg (by omega), bl13, HoonMap.get_put, if_pos rfl], rfl, rfl⟩,
        by obtain ⟨a, ha, hr⟩ := LYf.k0; exact ⟨a, ha.same (kyT _ (Or.inl rfl)), hr⟩,
        by obtain ⟨a, ha, hr⟩ := LYf.k1; exact ⟨a, ha.same (kyT _ (Or.inr (Or.inl rfl))), hr⟩,
        LYf.bj.same (kyT _ (Or.inr (Or.inr rfl))), nY14⟩
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    obtain ⟨F15, R15, bo15⟩ := fs_pendHop hVR hVB F14 hWBN R14 PDY IY14
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega) hB1 Eoy TY e15
    -- `+insert-hop` at the no entry
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    have IN15 := IN14.insertHop dd14 e15 (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
    have knT : ∀ x, x = g2.bo ∨ x = g3.bo ∨ x = g9.bo → SameAt x g10.blocks g15.blocks := fun x hx => by
      have : x ≠ g12.bo ∧ x ≠ g13.bo ∧ x ≠ oy ∧ x ≠ g4.bo := by rcases hx with rfl | rfl | rfl <;> omega
      exact (S1012 x).trans ((S1213 x this.1).trans ((S1314 x this.2.1).trans
        (SameAt.insertHop dd14 e15 this.2.2.1 this.2.2.2)))
    have PDN : Pend g15.blocks R g13.bo g2.bo g3.bo g9.bo g5.bo (flattenNeed n.sure.ned) :=
      ⟨⟨pn, EndAt.same ⟨_, by rw [bl14, HoonMap.get_put, if_pos rfl], rfl, rfl⟩
          (SameAt.insertHop dd14 e15 (by omega) (by omega))⟩,
        by obtain ⟨a, ha, hr⟩ := LNf.k0; exact ⟨a, ha.same (knT _ (Or.inl rfl)), hr⟩,
        by obtain ⟨a, ha, hr⟩ := LNf.k1; exact ⟨a, ha.same (knT _ (Or.inr (Or.inl rfl))), hr⟩,
        LNf.bj.same (knT _ (Or.inr (Or.inr rfl))), (SameAt.insertHop dd14 e15 (by omega) (by omega)).2 nN14⟩
    obtain ⟨F16, R16, bo16⟩ := fs_pendHop hVR hVB F15 hWBN R15 PDN IN15
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega) hB1 Eon TN e16
    -- the rest
    obtain ⟨⟨r0, r1⟩, g17, e17, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have FR := fs_forkForks hVR hVB hB1 rest g16 g17 (r0, r1) _ R16 F16 hWBN (by omega) Er TRs e17
    -- the result trees' registers: the yes kid's, the no kid's, the rest's
    have r15 := (rb_insertHop _ _ _ _ _ _ e15).1
    have r16 := (rb_insertHop _ _ _ _ _ _ e16).1
    have r1314 : g14.re = g12.re := by rw [← hg14, ← hg13]; rfl
    have hY : ∀ e, e ∈ treeEs ly0 g.bo ++ treeEs ly1 g1.bo →
        e ∈ forkEntries (((g.bo, ly0), (g2.bo, ln0)) :: r0) ++ forkEntries (((g1.bo, ly1), (g3.bo, ln1)) :: r1) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_forkEntries_cons.mpr (Or.inl h))
      · exact List.mem_append_right _ (mem_forkEntries_cons.mpr (Or.inl h))
    have hN : ∀ e, e ∈ treeEs ln0 g2.bo ++ treeEs ln1 g3.bo →
        e ∈ forkEntries (((g.bo, ly0), (g2.bo, ln0)) :: r0) ++ forkEntries (((g1.bo, ly1), (g3.bo, ln1)) :: r1) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_forkEntries_cons.mpr (Or.inr (Or.inl h)))
      · exact List.mem_append_right _ (mem_forkEntries_cons.mpr (Or.inr (Or.inl h)))
    have hR : ∀ e, e ∈ forkEntries r0 ++ forkEntries r1 →
        e ∈ forkEntries (((g.bo, ly0), (g2.bo, ln0)) :: r0) ++ forkEntries (((g1.bo, ly1), (g3.bo, ln1)) :: r1) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_forkEntries_cons.mpr (Or.inr (Or.inr h)))
      · exact List.mem_append_right _ (mem_forkEntries_cons.mpr (Or.inr (Or.inr h)))
    have hL : ∀ e, e ∈ forkEntries (((g.bo, ly0), (g2.bo, ln0)) :: r0) ++
        forkEntries (((g1.bo, ly1), (g3.bo, ln1)) :: r1) →
        e ∈ (treeEs ly0 g.bo ++ treeEs ly1 g1.bo) ++ (treeEs ln0 g2.bo ++ treeEs ln1 g3.bo) ∨
          e ∈ forkEntries r0 ++ forkEntries r1 := by
      intro e he
      rcases List.mem_append.mp he with h | h <;> rcases mem_forkEntries_cons.mp h with h | h | h
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ h))
      · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ h))
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ h))
      · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ h))
      · exact Or.inr (List.mem_append_right _ h)
    have KYN : KW B g8.re g10.re ((treeEs ly0 g.bo ++ treeEs ly1 g1.bo) ++ (treeEs ln0 g2.bo ++ treeEs ln1 g3.bo)) :=
      LYf.kw.join LNf.kw (Nat.le_refl _) fun e he => List.mem_append.mp he
    have RP : RPres g.blocks g17.blocks :=
      ((((((rpres_sameAt fun x _ _ => S08 x).trans LYf.rp).trans LNf.rp).trans (rpres_sameAt fun x _ _ => S1012 x)).trans
        (show RPres g12.blocks g13.blocks by rw [bl13]; exact rpres_put (R12.none (Nat.le_refl _)))).trans
        (show RPres g13.blocks g14.blocks by rw [bl14]; exact rpres_put (R13.none (Nat.le_refl _)))).trans
        (((rpres_pendHop PDY (by omega) (by omega) (by omega) e15).trans
          (rpres_pendHop PDN (by omega) (by omega) (by omega) e16)).trans FR.2.2)
    refine ⟨FR.1.mono fun z r hz => ?_, (KYN.join FR.2.1 (by omega) hL).wid (by omega) (Nat.le_refl _), RP⟩
    rcases hz with ((hz | hz) | hz) | hz
    · exact Or.inl hz
    · exact Or.inr (hz.mono hY)
    · exact Or.inr (hz.mono hN)
    · exact Or.inr (hz.mono hR)

/-- **`+fork`'s loop over the bonds keeps `FS`**: the same with one kid pair per entry. -/
theorem fs_forkBonds {V : Nat → List Nat} {R B : Nat} (hVR : ∀ z p, p ∈ V z → p < R)
    (hVB : ∀ z, B ≤ z → V z = []) (hB1 : 1 ≤ B) :
    ∀ (bd : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (p : List (Nat × Lazy S) × List (Nat × Lazy S))
    (W : Nat → Nat → Prop), RG g →
    FS V R W g → (∀ z r, W z r → B ≤ z) → B ≤ g.bo → (∀ e, e ∈ Labs (bondEntries bd) → e < B) →
    TreeV V (bondEntries bd) →
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (p, g') →
    FS V R (fun z r => W z r ∨ TW (bondEntries p.1 ++ bondEntries p.2) z r) g' ∧
      KW B g.re g'.re (bondEntries p.1 ++ bondEntries p.2) ∧ RPres g.blocks g'.blocks
  | [], g, g', p, W, h, hf, hWB, hB, E, hT, e => by
    rw [forkBonds] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hf.mono fun _ _ h => Or.inl h, KW.nil (Nat.le_refl _) fun e he => by simp [bondEntries] at he, RPres.refl _⟩
  | (ob, lb) :: rest, g, g', p, W, h, hf, hWB, hB, E, hT, e => by
    have hd := h.drop
    have hb1 := h.rk.1
    have EL := labs_bondCons ob lb rest
    have Eob : ob < B := E ob ((EL ob).2 (Or.inl rfl))
    have El : ∀ x, x ∈ Labs (entries lb) → x < B := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have Er : ∀ x, x ∈ Labs (bondEntries rest) → x < B := fun x hx => E x ((EL x).2 (Or.inr (Or.inr hx)))
    have TL : ∀ q ∈ flattenNeed lb.sure.ned, q ∈ V ob := hT (ob, lb) (by simp [bondEntries])
    have TLs : TreeV V (entries lb) := hT.mono fun e he => by simp [bondEntries, he]
    have TRs : TreeV V (bondEntries rest) := hT.mono fun e he => by simp [bondEntries, he]
    rw [forkBonds] at e
    -- three `+oo`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    have r1 := (rb_oo _ _ _ e1).1
    obtain ⟨R1, -, rfl, bo1, bl1, d1⟩ := rg_oo (T := fun _ => True) h e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    have r2 := (rb_oo _ _ _ e2).1
    obtain ⟨R2, -, rfl, bo2, bl2, d2⟩ := rg_oo (T := fun _ => True) R1 e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    have r3 := (rb_oo _ _ _ e3).1
    obtain ⟨R3, -, rfl, bo3, bl3, d3⟩ := rg_oo (T := fun _ => True) R2 e3
    -- `+copy-tag`
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    have r4 := (rb_copyTag _ _ _ _ _ e4).1
    obtain ⟨R4, -, bo4, S4⟩ := rg_qm (T := fun _ => True) (QM.copyTag' _ _) R3 e4
    have B3 : g3.blocks = g.blocks := by rw [bl3, bl2, bl1]
    have S04 : ∀ x, SameAt x g.blocks g4.blocks := fun x => by rw [← B3]; exact S4 x
    have n4 : ∀ x, g.bo ≤ x → HoonMap.get g4.blocks x = Option.none := fun x hx => (S04 x).2 (h.none hx)
    have i4 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g4.blocks := fun x R hx => (jin_fresh h hx R).same S04
    have F4 : FS V R W g4 := hf.same S04 (by omega)
    -- the kid
    obtain ⟨⟨l0, l1⟩, g5, e5, e⟩ := bind_some e
    dsimp only at e
    have PB : FPre g2.bo g.bo g1.bo g4 :=
      ⟨by omega, by omega, n4 _ (by omega), i4 _ _ (by omega), by omega, by omega, n4 _ (by omega), i4 _ _ (by omega),
        by omega, jfit0 (by omega) (by omega) (fun b hb => by rw [n4 _ (by omega)] at hb; cases hb), by omega, by omega⟩
    have LB := rg_forkLoop rc lb g2.bo g.bo g1.bo g4 g5 (l0, l1) R4 PB (fun x hx => by have := El x hx; omega) e5
    have LBf := fs_forkLoop hVR hVB hB1 lb g2.bo g.bo g1.bo g4 g5 (l0, l1) W R4 F4 hWB (by omega) PB (by omega)
      (by omega) El (fun q hq => hVR ob q (TL q hq)) TLs e5
    have hWBL : ∀ z r, (W z r ∨ TW (treeEs l0 g.bo ++ treeEs l1 g1.bo) z r) → B ≤ z := fun z r hz =>
      Or.elim hz (hWB z r) (LBf.kw.lab z r)
    obtain ⟨bB, JB⟩ := LB.fj
    have eB : bB = g4.bo := by
      obtain ⟨a, ha⟩ := JB.b0; obtain ⟨a', ha', -⟩ := LBf.k0; exact endAt_there ha ha'
    subst eB
    have bo5 := LB.fr.bo
    have lB := JB.lo
    have hB' := JB.hi
    have notB : ∀ x, g.bo ≤ x → x < g4.bo → x ≠ g.bo → x ≠ g1.bo → SameAt x g4.blocks g5.blocks := fun x h1 h2 h3 h4 =>
      LB.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := El x hA; omega
    -- the proxy
    obtain ⟨pb, g6, e6, e⟩ := bind_some e
    have r6 := (rb_proxy _ _ _ _ _ e6).1
    obtain ⟨R6, -, bo6, S6⟩ := rg_qm (T := fun _ => True) (QM.proxy' _ _) LB.rg e6
    have F6 := LBf.fs.same S6 (by omega)
    have kb0 : ∃ args, EndAt g6.blocks g.bo [] (Termin.hop ⟨args, g4.bo⟩) := by
      obtain ⟨a, ha⟩ := JB.b0; exact ⟨a, ha.same (S6 _)⟩
    have kb1 : ∃ args, EndAt g6.blocks g1.bo [] (Termin.hop ⟨args, g4.bo⟩) := by
      obtain ⟨a, ha⟩ := JB.b1; exact ⟨a, ha.same (S6 _)⟩
    have jfk : ∀ x a t, EndAt g6.blocks x [] (Termin.hop ⟨a, t⟩) → JFit g6 (jmp0 x) := fun x a t ha => by
      obtain ⟨b, hb, hp, -⟩ := ha; exact jfit_of_get R6 hb (by rw [hp]; rfl)
    -- the `%brz`
    obtain ⟨oi1, g7, e7, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e7
    obtain ⟨rfl, hg7⟩ := e7
    obtain ⟨R7, -, bl7, bo7, d7⟩ := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.brz pb (jmp0 g.bo) (jmp0 g1.bo)⟩) R6
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := kb0; exact jfk _ _ _ ha
        · obtain ⟨a, ha⟩ := kb1; exact jfk _ _ _ ha)
      (fun _ _ => trivial) (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    have F7 := F6.emitNil (b := ⟨[], [], Termin.brz pb (jmp0 g.bo) (jmp0 g1.bo)⟩) R6 rfl (brz0_nil pb g.bo g1.bo)
    rw [hg7] at R7 bl7 bo7 d7 F7
    have S67 : ∀ x, x ≠ g6.bo → SameAt x g6.blocks g7.blocks := fun x hx => by rw [bl7]; exact SameAt.put hx
    -- the island
    have IB5 := Isl.ofFJ JB ((notB _ (by omega) (by omega) (by omega) (by omega)).2 (n4 _ (by omega)))
      (i4 _ _ (by omega)) (by omega) (by omega) (by omega)
    have IB7 := (IB5.same (bo' := g6.bo) (by omega) S6).grow (bo' := g7.bo) (p := g6.bo)
      (b := ⟨[], [], Termin.brz pb (jmp0 g.bo) (jmp0 g1.bo)⟩)
      (by omega) (by omega) (jin_fresh R6 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl7] at IB7
    have nB7 : HoonMap.get g7.blocks g2.bo = Option.none :=
      (S67 _ (by omega)).2 ((S6 _).2 ((notB _ (by omega) (by omega) (by omega) (by omega)).2 (n4 _ (by omega))))
    -- `+insert-hop` at the entry
    have kbT : ∀ x, x = g.bo ∨ x = g1.bo ∨ x = g4.bo → SameAt x g5.blocks g7.blocks := fun x hx => by
      have : x ≠ g6.bo := by rcases hx with rfl | rfl | rfl <;> omega
      exact (S6 x).trans (S67 x this)
    have PDB : Pend g7.blocks R g6.bo g.bo g1.bo g4.bo g2.bo (flattenNeed lb.sure.ned) :=
      ⟨⟨pb, _, by rw [bl7, HoonMap.get_put, if_pos rfl], rfl, rfl⟩,
        by obtain ⟨a, ha, hr⟩ := LBf.k0; exact ⟨a, ha.same (kbT _ (Or.inl rfl)), hr⟩,
        by obtain ⟨a, ha, hr⟩ := LBf.k1; exact ⟨a, ha.same (kbT _ (Or.inr (Or.inl rfl))), hr⟩,
        LBf.bj.same (kbT _ (Or.inr (Or.inr rfl))), nB7⟩
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨F8, R8, bo8⟩ := fs_pendHop hVR hVB F7 hWBL R7 PDB IB7
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega) hB1 Eob TL e8
    -- the rest
    obtain ⟨⟨r0, r1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have FR := fs_forkBonds hVR hVB hB1 rest g8 g9 (r0, r1) _ R8 F8 hWBL (by omega) Er TRs e9
    -- the result trees' registers: the kid's, the rest's
    have r8 := (rb_insertHop _ _ _ _ _ _ e8).1
    have r67 : g7.re = g6.re := by rw [← hg7]; rfl
    have hK : ∀ e, e ∈ treeEs l0 g.bo ++ treeEs l1 g1.bo →
        e ∈ bondEntries ((g.bo, l0) :: r0) ++ bondEntries ((g1.bo, l1) :: r1) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_bondEntries_cons.mpr (Or.inl h))
      · exact List.mem_append_right _ (mem_bondEntries_cons.mpr (Or.inl h))
    have hR : ∀ e, e ∈ bondEntries r0 ++ bondEntries r1 →
        e ∈ bondEntries ((g.bo, l0) :: r0) ++ bondEntries ((g1.bo, l1) :: r1) := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_bondEntries_cons.mpr (Or.inr h))
      · exact List.mem_append_right _ (mem_bondEntries_cons.mpr (Or.inr h))
    have hL : ∀ e, e ∈ bondEntries ((g.bo, l0) :: r0) ++ bondEntries ((g1.bo, l1) :: r1) →
        e ∈ treeEs l0 g.bo ++ treeEs l1 g1.bo ∨ e ∈ bondEntries r0 ++ bondEntries r1 := by
      intro e he
      rcases List.mem_append.mp he with h | h <;> rcases mem_bondEntries_cons.mp h with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (List.mem_append_right _ h)
    have RP : RPres g.blocks g9.blocks :=
      ((((rpres_sameAt fun x _ _ => S04 x).trans LBf.rp).trans (rpres_sameAt fun x _ _ => S6 x)).trans
        (show RPres g6.blocks g7.blocks by rw [bl7]; exact rpres_put (R6.none (Nat.le_refl _)))).trans
        ((rpres_pendHop PDB (by omega) (by omega) (by omega) e8).trans FR.2.2)
    refine ⟨FR.1.mono fun z r hz => ?_, (LBf.kw.join FR.2.1 (by omega) hL).wid (by omega) (Nat.le_refl _), RP⟩
    rcases hz with (hz | hz) | hz
    · exact Or.inl hz
    · exact Or.inr (hz.mono hK)
    · exact Or.inr (hz.mono hR)
end

end Fork

/-- **`+fork` keeps `FS`** (`rg_forkL`'s shape), the result trees' registers joining `W` fresh, each at
one label (`KW`): from `RG`, `W` at labels from `B` on, the goal's target a jump with no argument
(`JFit`), its tree's entries below `B`, the root's sure need below `R`, the entries' sure needs virtual
at the entries. -/
theorem fs_forkL {V : Nat → List Nat} {R B : Nat} (hVR : ∀ z p, p ∈ V z → p < R) (hVB : ∀ z, B ≤ z → V z = [])
    (hB1 : 1 ≤ B) (nex : NextL S) (rc : Nat) {g g' : Comp.Gen Map} {p : NextL S × NextL S}
    {W : Nat → Nat → Prop} (h : RG g)
    (hf : FS V R W g) (hWB : ∀ z r, W z r → B ≤ z) (hB : B ≤ g.bo) (hj : JFit g nex.th)
    (hE : ∀ e, e ∈ Labs (entries nex.laz) → e < B)
    (hroot : ∀ q ∈ flattenNeed nex.laz.sure.ned, q < R) (hT : TreeV V (entries nex.laz))
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (p, g')) :
    FS V R (fun z r => W z r ∨ TW (treeEs p.1.laz p.1.th.there ++ treeEs p.2.laz p.2.th.there) z r) g' ∧
      KW B g.re g'.re (treeEs p.1.laz p.1.th.there ++ treeEs p.2.laz p.2.th.there) ∧ RPres g.blocks g'.blocks := by
  have hd := h.drop
  unfold forkL at e
  obtain ⟨a1, g1, e1, e⟩ := bind_some e
  have r1 := (rb_oo _ _ _ e1).1
  obtain ⟨R1, F1, rfl, bo1, bl1, d1⟩ := rg_oo (T := fun _ => True) h e1
  obtain ⟨a2, g2, e2, e⟩ := bind_some e
  have r2 := (rb_oo _ _ _ e2).1
  obtain ⟨R2, F2, rfl, bo2, bl2, d2⟩ := rg_oo (T := fun _ => True) R1 e2
  have B2 : g2.blocks = g.blocks := by rw [bl2, bl1]
  have ha : nex.th.args = [] := Classical.byContradiction fun hn => by
    simp only [ne_eq, hn, not_false_eq_true, if_true] at e; cases e
  simp only [ne_eq, ha, not_true_eq_false, if_false] at e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hb1 := h.rk.1
  have jl := hj.2.1
  have n2 : ∀ x, g.bo ≤ x → HoonMap.get g2.blocks x = Option.none := fun x hx => by rw [B2]; exact h.none hx
  have i2 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g2.blocks := fun x R hx => by
    rw [B2]; exact jin_fresh h hx R
  have th0 : nex.th = jmp0 nex.th.there := by
    cases h' : nex.th with
    | mk args there => rw [h'] at ha; simp only at ha; subst ha; rfl
  have P : FPre nex.th.there g.bo g1.bo g2 :=
    ⟨by omega, by omega, n2 _ (by omega), i2 _ _ (by omega), by omega, by omega, n2 _ (by omega), i2 _ _ (by omega),
      by omega, by
        have := (hj.fr (F1.trans F2)); rw [th0] at this; exact this, by omega, by omega⟩
  have F2s : FS V R W g2 := hf.same (fun x => by rw [B2]; exact SameAt.refl _ _) (by omega)
  have L := fs_forkLoop rc hVR hVB hB1 nex.laz nex.th.there g.bo g1.bo g2 g3 (l0, l1) W R2 F2s hWB (by omega) P
    (by omega) (by omega) hE hroot hT e3
  exact ⟨L.fs, L.kw.wid (by omega) (Nat.le_refl _), by rw [← B2]; exact L.rp⟩

/-- **`+fork` keeps `DPV`, and the result trees' virtual parameters join it** (`F1`..`F4` discharged,
and C7's `W` extension): at a state with `RG`, every parameter and virtual parameter below `re`, no
virtual parameter from `bo` on, every argument below `re` (`ArgLt`, the premise (iv)), the goal's jump
fit with no argument, its tree's entries below `bo`, the root's sure need below `re`, and each entry's
sure need virtual at its entry (the tree part of `DPV`), `DPV` holds after `+fork` at every `V'` whose
registers at `z` are `V z`'s or a result tree's at `z` (the sure need of a root or entry at `z`,
`treeEs`; `V' = V` is the old statement).  The kids' registers are fresh and each at one label, so a
jump passing one is the kid's own hop, which does not reach back to the kid. -/
theorem downParV_forkL {V : Nat → List Nat} (nex : NextL S) (rc : Nat) {g g' : Comp.Gen Map}
    {p : NextL S × NextL S} (h : RG g) (hd : DownParV g.blocks V) (hp : ParLt g) (hA : ArgLt g.blocks g.re)
    (hVR : ∀ z q, q ∈ V z → q < g.re) (hVB : ∀ z, g.bo ≤ z → V z = []) (hj : JFit g nex.th)
    (hE : ∀ e, e ∈ Labs (entries nex.laz) → e < g.bo) (hroot : ∀ q ∈ flattenNeed nex.laz.sure.ned, q < g.re)
    (hT : TreeV V (entries nex.laz)) (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (p, g'))
    {V' : Nat → List Nat}
    (hV : ∀ z r, r ∈ V' z → r ∈ V z ∨ TW (treeEs p.1.laz p.1.th.there ++ treeEs p.2.laz p.2.th.there) z r) :
    DownParV g'.blocks V' := by
  obtain ⟨F, K, -⟩ := fs_forkL (W := fun _ _ => False) hVR hVB h.rk.1 nex rc h
    ⟨hd, hp, Nat.le_refl _, fun y b j r hb hj hr hR => absurd (hA y b j r hb hj hr) (by omega)⟩
    (fun _ _ f => f.elim) (Nat.le_refl _) hj hE hroot hT e
  obtain ⟨-, ⟨ρ, hρ⟩, -⟩ := (rg_forkL nex rc h hj hE e).1.rk
  exact F.dpvW (noCyc_of_rank hρ) (fun z r hz => Or.elim hz False.elim fun hz => (K.rng z r hz).1)
    (fun z z' r hz hz' => K.one z z' r (Or.resolve_left hz id) (Or.resolve_left hz' id))
    fun z r hm => Or.imp_right Or.inr (hV z r hm)

/-- **`+fork-sure` keeps `DPV`, and its two kids' needs join it** (the `forkSure` field; the same `W`
extension as `downParV_forkL`): at a state with `RG`, every parameter, argument (`ArgLt`) and virtual
parameter below `re`, `o0`, `o1` reserved (`FPre`), the sure need below `re`, `DPV` holds after
`+fork-sure` at every `V'` whose registers at `z` are `V z`'s or the new need's at the kid `z`. -/
theorem downParV_forkSureW {V : Nat → List Nat} {sur : Sure S} {o o0 o1 : Nat} {g g' : Comp.Gen Map}
    {p : Sure S × Sure S} (h : RG g) (hd : DownParV g.blocks V) (hp : ParLt g) (hA : ArgLt g.blocks g.re)
    (hVR : ∀ z q, q ∈ V z → q < g.re) (P : FPre o o0 o1 g) (hroot : ∀ q ∈ flattenNeed sur.ned, q < g.re)
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) {V' : Nat → List Nat}
    (hV : ∀ z r, r ∈ V' z → r ∈ V z ∨ TW [(o0, ofSure p.1), (o1, ofSure p.2)] z r) : DownParV g'.blocks V' := by
  obtain ⟨F, K⟩ := fs_forkSure (W := fun _ _ => False) (B := 0) hVR h
    ⟨hd, hp, Nat.le_refl _, fun y b j r hb hj hr hR => absurd (hA y b j r hb hj hr) (by omega)⟩ P
    (Nat.zero_le _) (Nat.zero_le _) hroot e
  obtain ⟨-, ⟨ρ, hρ⟩, -⟩ := (rg_forkSure h P e).1.rk
  exact F.dpvW (noCyc_of_rank hρ) (fun z r hz => Or.elim hz False.elim fun hz => (K.rng z r hz).1)
    (fun z z' r hz hz' => K.one z z' r (Or.resolve_left hz id) (Or.resolve_left hz' id))
    fun z r hm => Or.imp_right Or.inr (hV z r hm)

/-! ## The goal-stack form of the `+fork` field (track C8, section 7 of its report)

`RunEndDPV` needs `DPV` along the run with the virtual parameters of every tree still to be met: the
goal's, and the pending ones (at `%6`, the other branch's result tree while one branch runs).  So the
run invariant is indexed by a stack of goals `Gs` (`stackV`: each goal's tree, `virtTree` of
`checks/Ska/DownParV.lean`), and `+fork` replaces the goal on top by its two result goals. -/

/-- **The tree of a goal** with its target (`goalT` of `checks/Ska/DownParV.lean`): a `%next` goal's,
none for `%pick` and `%done`. -/
def gTree : CGoalL S → List (Nat × Lazy S)
  | CGoalL.next laz th => treeEs laz th.there
  | _ => []

/-- **The virtual parameters of a stack of goals**: at `z`, the registers at `z` of each goal's tree. -/
def stackV (Gs : List (CGoalL S)) (z : Nat) : List Nat :=
  Gs.flatMap fun G => (gTree G).flatMap fun e => if e.1 = z then flattenNeed e.2.sure.ned else []

theorem mem_stackV {Gs : List (CGoalL S)} {z r : Nat} : r ∈ stackV Gs z ↔ ∃ G ∈ Gs, TW (gTree G) z r := by
  simp only [stackV, List.mem_flatMap, TW]
  constructor
  · rintro ⟨G, hG, e, he, hr⟩
    by_cases hz : e.1 = z
    · rw [if_pos hz] at hr; exact ⟨G, hG, e, he, hz, hr⟩
    · rw [if_neg hz] at hr; cases hr
  · rintro ⟨G, hG, e, he, hz, hr⟩
    exact ⟨G, hG, e, he, by rw [if_pos hz]; exact hr⟩

/-- **The `+fork` field of the goal-stack invariant**: `DPV` with `Vs` (the soft map's virtual
parameters, say) and the stack `next laz th :: Gs` before `+fork`, and with the stack of its two result
goals on `Gs` after; the side facts are `downParV_forkL`'s (`ArgLt` the named premise (iv)). -/
theorem downParV_forkStack {Vs : Nat → List Nat} {Gs : List (CGoalL S)} (nex : NextL S) (rc : Nat)
    {g g' : Comp.Gen Map} {p : NextL S × NextL S} (h : RG g) (hp : ParLt g) (hA : ArgLt g.blocks g.re)
    (hd : DownParV g.blocks (fun z => Vs z ++ stackV (CGoalL.next nex.laz nex.th :: Gs) z))
    (hVR : ∀ z q, q ∈ Vs z ∨ q ∈ stackV (CGoalL.next nex.laz nex.th :: Gs) z → q < g.re)
    (hVB : ∀ z, g.bo ≤ z → Vs z = [] ∧ stackV (CGoalL.next nex.laz nex.th :: Gs) z = [])
    (hj : JFit g nex.th) (hE : ∀ e, e ∈ Labs (entries nex.laz) → e < g.bo)
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (p, g')) :
    DownParV g'.blocks
      (fun z => Vs z ++ stackV (CGoalL.next p.1.laz p.1.th :: CGoalL.next p.2.laz p.2.th :: Gs) z) := by
  have top : ∀ x q, TW (treeEs nex.laz nex.th.there) x q → q ∈ Vs x ++ stackV (CGoalL.next nex.laz nex.th :: Gs) x :=
    fun x q hw => List.mem_append_right _ (mem_stackV.mpr ⟨_, List.mem_cons_self .., hw⟩)
  refine downParV_forkL nex rc h hd hp hA (fun z q hq => hVR z q (List.mem_append.mp hq))
    (fun z hz => by obtain ⟨a, b⟩ := hVB z hz; simp [a, b]) hj hE
    (fun q hq => hVR _ q (List.mem_append.mp (top nex.th.there q ⟨_, List.mem_cons_self .., rfl, hq⟩)))
    (fun x hx q hq => top x.1 q ⟨x, List.mem_cons_of_mem _ hx, rfl, hq⟩) e fun z r hm => ?_
  rcases List.mem_append.mp hm with hm | hm
  · exact Or.inl (List.mem_append_left _ hm)
  obtain ⟨G, hG, hw⟩ := mem_stackV.mp hm
  simp only [List.mem_cons] at hG
  rcases hG with rfl | rfl | hG
  · exact Or.inr (hw.mono fun e he => List.mem_append_left _ he)
  · exact Or.inr (hw.mono fun e he => List.mem_append_right _ he)
  · exact Or.inl (List.mem_append_right _ (mem_stackV.mpr ⟨G, List.mem_cons_of_mem _ hG, hw⟩))

#check @fs_forkSure
#check @downParV_forkSureW
#print axioms downParV_forkSureW
#check @gTree
#check @stackV
#check @mem_stackV
#check @downParV_forkStack
#print axioms downParV_forkStack

#check @rfrom_jreach
#check @FS
#check @FS.same
#check @FS.emitNil
#check @TreeV
#check @treeEs
#check @TW
#check @TW.mono
#check @TW.split
#check @mem_treeEs_mk
#check @mem_forkEntries_cons
#check @mem_bondEntries_cons
#check @KW
#check @KW.sub
#check @KW.nil
#check @KW.wid
#check @KW.join
#check @FS.mono
#check @FS.dpvW
#check @Pend
#check @Pend.args
#check @Pend.into
#check @fs_pendHop
#check @forkNeed_post
#check @brz0_nil
#check @endAt_there
#check @FLPost
#check @fs_forkLoop
#check @fs_forkForks
#check @fs_forkBonds
#check @fs_forkL
#check @RPres
#check @rpres_of
#check @rpres_sameAt
#check @rpres_put
#check @rpres_pendHop
#check @downParV_forkL
#print axioms fs_pendHop
#print axioms downParV_forkL
#print axioms fs_forkL
#print axioms rpres_pendHop

end Raw
end SkaModel
end Formalization
