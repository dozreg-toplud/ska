import lemmas.Ska.DownParVSoft
import lemmas.Ska.RawStFork

/-!
# `DPV` through `+fork` (track C7; track M34: from the exact spec)

`+fork` keeps `DPV` (`fs_forkL`).  Since track M34 every fact is a projection of `+fork`'s exact spec
(`forkLoop_specX`, `Ska/ForkSpec.lean`): a label at the end is old (its block kept, or re-pointed by an
empty hop to a label it owns), one of the root's kids and join, or an exact put (`PutX`), and every new
block is `Made` (its parameters a sure need of the input tree at its owner, each register a jump passes a
returned tree's, or the jump is the one of the owner's old block).  So

* a register from `R` on (a returned tree's, fresh by the loop's `FkOut`) is no parameter and no virtual
  parameter, and a jump that passes a register below `R` is an old block's;
* a path from an old label stays off the root's three labels and its owners make a path of the old
  blocks, so an old jump keeps `DPV`, the input tree's sure needs being virtual at their entries
  (`TreeV`).  No rank;
* every old path is kept (`RPres`): a re-pointed entry reaches its old target through the labels it
  owns, by induction on the rank of `rg_forkL`, the only use of the rank in `fs_forkL`.

* `FS` (the state fact: `DPV` at a fixed `V`, every parameter below `R`, `R ≤ re`), `FS.mono`; `TreeV`;
  `treeEs`, `TW`, `KW`; `PC` (the island of a fork entry, `Ska/DFEndIsland.lean`); `RPres`.
* `forkNeed_post`, **`fs_forkSure`**; `two_le_count_flatMap`; **`fs_forkL`**, **`downParV_forkL`**:
  `+fork` keeps `DPV` at every `V` below `re` with no virtual parameter at a new label whose entries'
  sure needs are virtual at their entries.

The `W` extension (track C8): after `+fork` the result trees' registers (each kid's sure need at the
kid, `treeEs` / `TW`, `virtTree` of `checks/Ska/DownParV.lean`) are virtual parameters too.  `FS`
carries `kj` (every register from `R` on that a jump passes is a kids' register `W` at the jump's own
label), the loop adds its kids to `W`, fresh and each at one label (`KW`, from the loop's `FkOut`), so a
jump passing a kid's register is that kid's hop, which does not reach back to the kid (`NoCyc`, the
rank's): `FS.dpvW`.  The premise is `ArgLt` at `re` where `+fork` starts (`kj` at `W` empty).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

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

/-! ## The island of a fork entry -/

/-- The island of a pending entry: the kids `k0`, `k1`, their join `bj`, the moved label `o2` and the `%brz` `i1`. -/
abbrev PC (i1 k0 k1 bj o2 : Nat) (x : Nat) : Prop := (x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2) ∨ x = i1

/-! ## Kept paths (track C9d) -/

/-- **Every path of `bl` is a path of `bl'`** (the soft map's key clause `SoftKey` reads paths). -/
def RPres (bl bl' : Map Blob) : Prop := ∀ x z, RFrom bl x z → RFrom bl' x z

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
  have rc := ((UpM.emir' _ _).up _ _ _ ec).re
  have rd := ((UpM.emir' _ _).up _ _ _ ed).re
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


/-- Two members of a list, both of whose images hold `x`, are one, or `x` is twice in the `flatMap`. -/
theorem two_le_count_flatMap {α : Type} {L : List α} {f : α → List Nat} {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hne : a ≠ b) {x : Nat} (hxa : x ∈ f a) (hxb : x ∈ f b) : 2 ≤ (L.flatMap f).count x := by
  induction L with
  | nil => cases ha
  | cons c L ih =>
    rw [List.flatMap_cons, List.count_append]
    have hm : ∀ d ∈ L, x ∈ f d → 1 ≤ (L.flatMap f).count x := fun d hd hx =>
      List.count_pos_iff.2 (List.mem_flatMap.2 ⟨d, hd, hx⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · have := List.count_pos_iff.2 hxa; have := hm b hb' hxb; omega
    · have := List.count_pos_iff.2 hxb; have := hm a ha' hxa; omega
    · have := ih ha' hb'; omega

/-- **`+fork` keeps `FS`**, the result trees' registers joining `W` fresh, each at one label (`KW`), and every
path (track M34: projections of `+fork`'s exact spec `forkLoop_specX`, `Ska/ForkSpec.lean`): from `RG`, `W` at
labels from `B` on, the goal's target a jump with no argument (`JFit`), its tree's entries below `B`, the root's
sure need below `R`, the entries' sure needs virtual at the entries.  A new block's parameters are a sure need of
the input tree at its owner (`Made`), and a jump passes a returned tree's registers (fresh, so from `R` on) or is
the jump of the owner's old block; a path from an old label stays off the root's three labels and its owners
make a path of `g` (no rank), so an old jump keeps `DPV`.  Only the kept paths use the rank (`rg_forkL`): a
re-pointed entry reaches its old target through the labels it owns. -/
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
  have htl : nex.th.there < g.bo := hj.2.1
  obtain ⟨-, ⟨ρr, hρr⟩, -⟩ := (rg_forkL nex rc h hj (fun x hx => Nat.lt_of_lt_of_le (hE x hx) hB) e).1.rk
  unfold forkL at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, ⟨r1, bo1, -, d1⟩, S1⟩ := FkSp.oo_eq e1
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, ⟨r2, bo2, -, d2⟩, S2⟩ := FkSp.oo_eq e2
  split at e
  · cases e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [bo1] at e3
  -- the exact spec of the loop, against `g2` with the `bo` of `g` (as `kpa_forkL`)
  have B2 : g2.blocks = g.blocks := by rw [S2.bl, S1.bl]
  have n2 : ∀ u, g.bo ≤ u → HoonMap.get g2.blocks u = none := fun u hu => by rw [B2]; exact h.none hu
  obtain ⟨g0, q0, S0, s0⟩ : ∃ g0 : Comp.Gen Map, g0.bo = g.bo ∧ Comp.Same g0 g2 ∧ g0.re = g2.re :=
    ⟨{ g2 with bo := g.bo }, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨ρ1, h1a, h1b⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧ ∀ u, g.bo ≤ u → ρ1 u = nex.th.there :=
    ⟨fun u => if u < g.bo then u else nex.th.there, fun u hu => if_pos hu, fun u hu => if_neg (by omega)⟩
  have X0 := FkX.init rc (fun a => a ∈ Labs (entries nex.laz)) nex.th.there (g0 := g0)
    (fun u b e => by rw [q0]; exact h.lab u b (by rw [← B2, S0.bl]; exact e)) fun u hu => h1a u (by omega)
  have X2 := (X0.same (g' := g2) (ρ' := ρ1) S0 (by omega) (by omega) fun _ _ => rfl).1
  obtain ⟨⟨⟨r3, -, -, -⟩, -, Rg3, Lb3, -⟩, St⟩ := forkLoop_specX rc (fun a => a ∈ Labs (entries nex.laz))
    nex.th.there g0 nex.laz nex.th.there g.bo (g.bo + 1) g2 g3 l0 l1 e3
  have hEl : ∀ e ∈ entries nex.laz, e.1 < B := fun e he => hE _ (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨ρ, X, Y, -, -, N⟩ := St (by rw [d2, d1, hd]) ρ1 (g.bo + 3) g2.blocks X2 (FkY.init X2.lab (by omega))
    (fun e he => ⟨List.mem_map.2 ⟨e, he, rfl⟩, by have := hEl e he; omega⟩) (Or.inl (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (n2 _ (Nat.le_refl _)) (n2 _ (by omega))
    (by rw [h1b _ (Nat.le_refl _), h1a _ htl]) (by rw [h1b _ (by omega), h1a _ htl]) (Or.inr (by omega)) (by omega)
  have hid : ∀ u, u < g.bo → ρ u = u := fun u hu => X.id u (by omega)
  have ht3 : ∀ k b, HoonMap.get g.blocks k = some b → ∀ j ∈ getJmps b.fin, j.there < g.bo :=
    fun k b hb j hj => h.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  show FS V R (fun z r => W z r ∨ TW (treeEs l0 g.bo ++ treeEs l1 g1.bo) z r) g3 ∧
    KW B g.re g3.re (treeEs l0 g.bo ++ treeEs l1 g1.bo) ∧ RPres g.blocks g3.blocks
  generalize hks : treeEs l0 g.bo ++ treeEs l1 g1.bo = ks
  have mks : ∀ e, e = (g.bo, l0) ∨ e = (g.bo + 1, l1) ∨ e ∈ entries l0 ∨ e ∈ entries l1 → e ∈ ks := fun e he => by
    rw [← hks]; rcases he with h | h | h | h <;> simp [treeEs, h, bo1]
  -- the blocks at the end: an old label's is its old block or that block re-pointed by an empty hop
  have oldB : ∀ y b, HoonMap.get g3.blocks y = some b → y < g.bo → HoonMap.get g.blocks y = some b ∨
      ∃ b0 jt v, HoonMap.get g.blocks y = some b0 ∧ b0.fin = Termin.hop jt ∧
        b = { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧ g.bo + 3 ≤ v ∧ v < g3.bo ∧ ρ v = y :=
    fun y b hb hy => by
      rcases Y.old y (by omega) with e' | ⟨b0, jt, v, e0, e1, e2, e3, e4, e5⟩
      · rw [e', B2] at hb; exact Or.inl hb
      · rw [e2] at hb; cases hb; rw [B2] at e0; exact Or.inr ⟨b0, jt, v, e0, e1, rfl, e3, e4, e5⟩
  -- a new label's is made (`Made`): the root's two kids and join, then the loop's
  have MA : Made g2.blocks ρ ((nex.th.there, nex.laz) :: entries nex.laz) ks g.bo g3.bo g3.blocks :=
    (((Made.one N.kid0 (MadeB.kid (mks _ (Or.inl rfl)))).app
      (Made.one N.kid1 (MadeB.kid (mks _ (Or.inr (Or.inl rfl))))) (Nat.le_refl _)).app
      (Made.one N.join (MadeB.join (List.mem_cons_self ..) (by rw [N.own, h1a _ htl]))) (by omega)).app
      (N.made.up (fun _ _ _ e => e) (fun _ _ => rfl) (fun e he => List.mem_cons_of_mem _ he)
        (fun e he => mks e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (by omega)
  have newB : ∀ y b, HoonMap.get g3.blocks y = some b → g.bo ≤ y →
      MadeB g2.blocks ρ ((nex.th.there, nex.laz) :: entries nex.laz) ks y b := fun y b hb hy => by
    obtain ⟨b', hb', m⟩ := MA y hy (X.lab y b hb)
    rw [hb] at hb'; cases hb'; exact m
  -- the root's three pass no register into an old label
  have three : ∀ y b, HoonMap.get g3.blocks y = some b → g.bo ≤ y → y < g.bo + 3 →
      ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → g.bo ≤ j.there := fun y b hb h1 h2 j hj r hr => by
    have : y = g.bo ∨ y = g.bo + 1 ∨ y = g2.bo := by omega
    rcases this with rfl | rfl | rfl
    · rw [N.kid0] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj; show g.bo ≤ g2.bo; omega
    · rw [N.kid1] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj; show g.bo ≤ g2.bo; omega
    · rw [N.join] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
  have pl : ∀ k b, HoonMap.get g3.blocks k = some b → ∀ q ∈ b.par, q < R := fun k b hb q hq => by
    rcases Nat.lt_or_ge k g.bo with hk | hk
    · rcases oldB k b hb hk with e' | ⟨b0, jt, v, e0, -, rfl, -⟩
      · exact hf.pl k b e' q hq
      · exact hf.pl k b0 e0 q hq
    · obtain ⟨e, he, -, hq'⟩ := (newB k b hb hk).1 q hq
      rcases List.mem_cons.1 he with rfl | he
      · exact hroot q hq'
      · exact hVR _ q (hT e he q hq')
  -- the returned trees' registers: fresh and each at one label (the loop's `FkOut`), at new labels
  have hc : ∀ r, (regsL ks).count r = (Compiler.lregs l0 ++ Compiler.lregs l1).count r := fun r => by
    rw [← hks]
    simp only [treeEs, regsL_append, regsL_cons, List.count_append, lregs_count, sarR] <;> omega
  have rng : ∀ z r, TW ks z r → g2.re ≤ r ∧ r < g3.re := fun z r ⟨e, he, _, hr⟩ =>
    Rg3.2 r (List.count_pos_iff.1 (by rw [← hc]; exact List.count_pos_iff.2 (List.mem_flatMap.2 ⟨e, he, hr⟩)))
  have one : ∀ z z' r, TW ks z r → TW ks z' r → z = z' := fun z z' r ⟨e, he, h1, hr⟩ ⟨e', he', h1', hr'⟩ => by
    by_cases hne : e = e'
    · subst hne; exact h1.symm.trans h1'
    · have h2 : 2 ≤ (regsL ks).count r :=
        two_le_count_flatMap (f := fun e : Nat × Lazy S => flattenNeed e.2.sure.ned) he he' hne hr hr'
      have := List.nodup_iff_count.1 Rg3.1 r
      have := hc r
      omega
  have lab : ∀ z r, TW ks z r → B ≤ z := fun z r ⟨e, he, h1, _⟩ => by
    rw [← h1]; rw [← hks] at he
    simp only [treeEs, List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | (rfl | he)
    · exact hB
    · have := (Lb3.2 e.1 (List.mem_append_left _ ((llabs_perm l0).mem_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩)))).1
      omega
    · show B ≤ g1.bo; omega
    · have := (Lb3.2 e.1 (List.mem_append_right _ ((llabs_perm l1).mem_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩)))).1
      omega
  -- a path from an old label or one past the root's three stays there, and its owners make a path of `g`
  have proj : ∀ x z, RFrom g3.blocks x z → (x < g.bo ∨ g.bo + 3 ≤ x) →
      (z < g.bo ∨ g.bo + 3 ≤ z) ∧ RFrom g.blocks (ρ x) (ρ z) := by
    intro x z p
    induction p with
    | refl x => exact fun hx => ⟨hx, RFrom.refl _⟩
    | @step x z b j hb hj _ ih =>
      intro hx
      rcases hx with hx | hx
      · rcases oldB x b hb hx with e' | ⟨b0, jt, v, -, -, rfl, hv, -, e5⟩
        · have ht := ht3 x b e' j hj
          obtain ⟨h1, h2⟩ := ih (Or.inl ht)
          rw [hid _ ht] at h2
          exact ⟨h1, by rw [hid x hx]; exact RFrom.step e' hj h2⟩
        · simp only [getJmps, List.mem_singleton] at hj; subst hj
          obtain ⟨h1, h2⟩ := ih (Or.inr hv)
          exact ⟨h1, by rw [hid x hx, ← e5]; exact h2⟩
      · rcases (Y.new x b hx hb).jumps (by rw [← getJmps_eq]; exact hj) with ⟨f1, -, f3⟩ | ⟨c, hc, hcf⟩
        · obtain ⟨h1, h2⟩ := ih (Or.inr f1); exact ⟨h1, by rw [← f3]; exact h2⟩
        · rw [B2] at hc
          have ht := ht3 _ c hc j (by rw [hcf]; simp [getJmps])
          obtain ⟨h1, h2⟩ := ih (Or.inl ht)
          rw [hid _ ht] at h2
          exact ⟨h1, RFrom.step hc (by rw [hcf]; simp [getJmps]) h2⟩
  -- so a jump of an old block (kept, or moved to a label it owns) is safe at the end
  have okOld : ∀ w c j, HoonMap.get g.blocks w = some c → j ∈ getJmps c.fin → SafeV g3.blocks V j := by
    intro w c j hc hj r hr z hz
    have ht := ht3 w c hc j hj
    obtain ⟨hzI, hp⟩ := proj _ _ hz (Or.inl ht)
    rw [hid _ ht] at hp
    have D := hf.dpv w c j hc hj r hr (ρ z) hp
    rcases hzI with hz' | hz'
    · rw [hid z hz'] at D
      refine ⟨D.1, fun bz hbz => ?_⟩
      rcases oldB z bz hbz hz' with e' | ⟨b0, jt, v, e0, -, rfl, -⟩
      · exact D.2 bz e'
      · exact D.2 b0 e0
    · refine ⟨by rw [hVB z (by omega)]; exact List.not_mem_nil, fun bz hbz hm => ?_⟩
      obtain ⟨b', hb', m⟩ := N.made z (by omega) (X.lab z bz hbz)
      rw [hbz] at hb'; cases hb'
      obtain ⟨e, he, h1, h2⟩ := m.1 r hm
      exact D.1 (by rw [← h1]; exact hT e he r h2)
  -- every old path is kept: a re-pointed entry reaches its old target through the labels it owns (the rank)
  have reach : ∀ x c jt, HoonMap.get g.blocks x = some c → c.fin = Termin.hop jt →
      ∀ n u, ρr u = n → g.bo + 3 ≤ u → u < g3.bo → ρ u = x → RFrom g3.blocks u jt.there := by
    intro x c jt hc hcf n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hn h1 h2 hu
      obtain ⟨b, hb, -⟩ := N.made u (by omega) h2
      have P := Y.new u b h1 hb
      obtain ⟨j, hj⟩ : ∃ j, j ∈ getJmps b.fin := by
        rcases P with ⟨_, t, rfl, -⟩ | ⟨_, n, k, _, -, rfl, -⟩ | ⟨_, k0, _, rfl, -⟩ | ⟨v, rfl, -⟩ | ⟨c', jt', rfl, -, hf'⟩
        · exact ⟨jmp0 t, by simp [getJmps]⟩
        · exact ⟨⟨(flattenNeed n).map some, k⟩, by simp [getJmps]⟩
        · exact ⟨jmp0 k0, by simp [getJmps]⟩
        · exact ⟨jmp0 v, by simp [getJmps]⟩
        · exact ⟨jt', by simp [getJmps, hf']⟩
      rcases P.jumps (by rw [← getJmps_eq]; exact hj) with ⟨f1, f2, f3⟩ | ⟨c', hc', hcf'⟩
      · have hlt := ((hρr u b hb).2 j (by rw [← getJmps_eq]; exact hj)).2
        exact RFrom.step hb hj (ih _ (by omega) _ rfl f1 f2 (by rw [f3, hu]))
      · rw [B2, hu, hc] at hc'; cases hc'
        rw [hcf] at hcf'; cases hcf'
        exact RFrom.step hb hj (RFrom.refl _)
  have rp : RPres g.blocks g3.blocks := by
    intro x z p
    induction p with
    | refl => exact RFrom.refl _
    | @step x z b j hb hj _ ih =>
      rcases Y.old x (by have := h.lab x b hb; omega) with e' | ⟨b0, jt, v, e0, e1, e2, e3, e4, e5⟩
      · exact RFrom.step (by rw [e', B2]; exact hb) hj ih
      · rw [B2, hb] at e0; cases e0
        rw [e1] at hj; simp only [getJmps, List.mem_singleton] at hj; rw [hj] at ih
        exact RFrom.step (j := jmp0 v) e2 (by simp [getJmps])
          ((reach x b jt hb e1 _ v rfl e3 e4 e5).trans ih)
  refine ⟨⟨fun y b j hb hj r hr z hz => ?_, pl, by have := hf.re; omega, fun y b j r hb hj hr hR => ?_⟩,
    ⟨by omega, fun z r hw => by have := rng z r hw; omega, one, lab⟩, rp⟩
  · -- `DPV`: a register from `R` on is none of a parameter's, a jump below `R` is an old block's
    by_cases hR : R ≤ r
    · exact ⟨fun hm => by have := hVR z r hm; omega, fun bz hbz hm => by have := pl z bz hbz r hm; omega⟩
    rcases Nat.lt_or_ge y g.bo with hy | hy
    · rcases oldB y b hb hy with e' | ⟨b0, jt, v, -, -, rfl, -⟩
      · exact okOld y b j e' hj r hr z hz
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
    · rcases (newB y b hb hy).2 j (by rw [← getJmps_eq]; exact hj) r hr with hw | ⟨c, hc, hcf⟩
      · have := (rng y r hw).1; have := hf.re; omega
      · rw [B2] at hc; exact okOld _ c j hc (by rw [hcf]; simp [getJmps]) r hr z hz
  · -- `kj`: a kids' register, or the old block's, which is `W` at a label from `B` on, never an owner
    rcases Nat.lt_or_ge y g.bo with hy | hy
    · rcases oldB y b hb hy with e' | ⟨b0, jt, v, -, -, rfl, -⟩
      · exact Or.inl (hf.kj y b j r e' hj hr hR)
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
    · rcases (newB y b hb hy).2 j (by rw [← getJmps_eq]; exact hj) r hr with hw | ⟨c, hc, hcf⟩
      · exact Or.inr hw
      · rw [B2] at hc
        have hjc : j ∈ getJmps c.fin := by rw [hcf]; simp [getJmps]
        rcases Nat.lt_or_ge y (g.bo + 3) with h3 | h3
        · have := three y b hb hy h3 j hj r hr; have := ht3 _ c hc j hjc; omega
        · have := hWB _ r (hf.kj _ c j r hc hjc hr hR)
          have := hE _ (Y.ownE y h3 (X.lab y b hb)); omega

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

#check @FS
#check @TreeV
#check @treeEs
#check @TW
#check @TW.mono
#check @TW.split
#check @mem_treeEs_mk
#check @KW
#check @KW.sub
#check @FS.mono
#check @FS.dpvW
#check @forkNeed_post
#check @two_le_count_flatMap
#check @fs_forkL
#check @RPres
#check @rpres_of
#check @rpres_sameAt
#check @downParV_forkL
#print axioms downParV_forkL
#print axioms fs_forkL

end Raw
end SkaModel
end Formalization
