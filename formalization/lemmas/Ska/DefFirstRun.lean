import lemmas.Ska.RawInvLiveK
import lemmas.Ska.RawInvCLSpec
import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.CompMede
import lemmas.Ska.DownParVEmit

/-!
# `DefFirst` at `finishLFCS2` as a run invariant (track O49)

`Compiler.optTotal_finishLFCS2_treap` asks `Opt.DefFirst c.blocks` of the n-ary soft straight;
`defFirst_of_live` gives it from "no register with a definition is live at `0`" (`NoDefLive`).
What the run must hand to the finish was found by EXECUTION (`checks/Ska/DefFirstRunCheck.lean`, at
every sub-run of `runLCS2` and every stage of the finish, 501 registered compiles):

* the state form `NoDefLive` at the goal's target holds at every goal and answer, but does not
  compose: a register of a lazy entry's need is undefined during the run and live at the target on
  a path that avoids the entry, and `+coerce-lazy` defines it there;
* track D's relational `LiveC` (the kills of the trees' entries, blocks read modulo `unproxy`)
  FAILS in the soft run (14 / 70 / 20 / 8 records): the soft calls' callee registers are read by the
  call's plain block and defined by `+soft-emit` at the head, after the run;
* with the soft kills (C8's `softV`, the virtual parameters of `DPV`: each soft head first defines
  its req needs) it fails at 2 `%mean` compiles only: there a join's branch passes a register that
  nothing defines, statically reached through a second test of a register whose first test chose
  the other branch;
* with that register counted (`Orphan`: below `re`, undefined, no register of a kill) the relational
  form holds at every sub-run, and at the end of the top run every live register is an orphan
  (`DFRunEnd`, the run's own induction, open).

Proved here: **`noDefLive_prep`** (ops in front of one block that read nothing first keep
`NoDefLive` there), `noDefLive_prep_at`, **`noDefLive_addOps`** and **`noDefLive_unpM_addOps`**
(`+add-ops` of ops that read nothing, raw and modulo `unproxy`: the baked immediates, `imms_reads`),
`needOrdAllocRegs_blocks`, `defFirst_of_noDefLive`; the run's end `DFRunEnd` (`DFCoEnd` after the top
run: the orphan form and, since track O49c, four state facts) and the stage facts `DFStages`
(`+soft-done`, `+coerce-soft` at a pessimized need: open, executed); `DefFirstRunCoerce.lean` has the
soft `+coerce-lazy` (`dfStages_coerce`, track O49c), `DefFirstRunStraight.lean` `+to-straight` and
**`defFirst_finishLFCS2_of`**.

The frame of a soft step for (LCO) (the `FB` pattern of W27b): **`LFrame s s'`** (with any outer
kills and each state's soft kills, modulo `unproxy`, liveness at every label only shrinks), `LF m`
(every run of `m` has it), `LF.pure'`, `LF.bind'`, `LFrame.of_grow`, **`lf_softAsk`** (`+soft-ask`
grows a head's kills), **`lf_liftS`** (a `Gen` step that keeps the blocks and `cond`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-! ## The form -/

/-- **No register with a definition in `bl` is live at `t`.** -/
def NoDefLive (bl : Map Blob) (t : Nat) : Prop := ∀ r, Live bl t r → ¬ Defd bl r

/-- **`DefFirst` from `NoDefLive` at `0`.** -/
theorem defFirst_of_noDefLive [MapKeys Map] {bl : Map Blob} (h : NoDefLive bl 0) : DefFirst bl :=
  defFirst_of_live h

/-- A register live with kills is not killed where the path starts. -/
theorem LiveK.not_kill {bl : Map Blob} {K : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K k r) : ¬ K k r := by
  cases h with
  | here _ _ hk => exact hk
  | next _ _ _ _ hk => exact hk

/-! ## Ops in front of the entry -/

/-- **Ops in front of the block at `o` only, that read nothing before they define it, keep
`NoDefLive` at `o`**: a register live after them is live before them and not one of theirs. -/
theorem noDefLive_prep {P : Nat → List Pole} {bl bl' : Map Blob} {o : Nat} (hP : Prep P bl bl')
    (hP0 : ∀ k, k ≠ o → P k = []) (hA : ∀ r, ¬ OpsRF (P o) r) (h : NoDefLive bl o) : NoDefLive bl' o := by
  intro r hl hd
  rcases live_prep hP (K := fun k y => k = o ∧ y ∈ defsOf (P o))
      (fun k y hk => by obtain ⟨rfl, m⟩ := hk; exact m) hl with h' | ⟨k, h'⟩
  · have hk := h'.not_kill
    obtain ⟨k, b', hb', m⟩ := (defd_prep hP).mp hd
    rcases m with m | m
    · exact h r h'.live (defd_iff.mpr ⟨k, b', hb', m⟩)
    · by_cases e : k = o
      · subst e; exact hk ⟨rfl, m⟩
      · rw [hP0 k e] at m; simp [defsOf] at m
  · by_cases e : k = o
    · subst e; exact hA r h'
    · rw [hP0 k e] at h'; exact h'

theorem noDefLive_prep_at {bl : Map Blob} {o : Nat} {b : Blob} {A : List Pole}
    (hb : HoonMap.get bl o = some b) (hA : ∀ r, ¬ OpsRF A r) (h : NoDefLive bl o) :
    NoDefLive (HoonMap.put bl o (pre A b)) o :=
  noDefLive_prep (prep_put hb) (fun k e => if_neg e) (by simpa using hA) h

/-- **`+add-ops` at `o` keeps `NoDefLive` at `o`** when its ops read nothing before they define it. -/
theorem noDefLive_addOps {g g' : Comp.Gen Map} {o : Nat} {A : List Pole} {u : Unit}
    (h : addOps o A g = some (u, g')) (hA : ∀ r, ¬ OpsRF A r) (hN : NoDefLive g.blocks o) :
    NoDefLive g'.blocks o := by
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec h hd
    exact noDefLive_prep_at hb hA hN
  · unfold addOps at h
    rw [if_pos hd] at h
    cases h
    exact hN

/-- Ops whose reads all meet `P` read first only registers meeting `P` (track O49d). -/
theorem opsRF_reads (P : Nat → Prop) : ∀ (A : List Pole), (∀ op ∈ A, ∀ z ∈ aliasReads op, P z) →
    ∀ y, OpsRF A y → P y
  | [], _, _, h => h.elim
  | op :: A, hA, y, h => h.elim (hA op List.mem_cons_self y)
      fun h => opsRF_reads P A (fun op' h' => hA op' (List.mem_cons_of_mem _ h')) y h.2

/-- Ops that read nothing read nothing first (`opsRF_reads` at `False`). -/
theorem not_opsRF_of_reads (A : List Pole) (h : ∀ op ∈ A, aliasReads op = []) (r : Nat) : ¬ OpsRF A r :=
  opsRF_reads (fun _ => False) A (fun op hop z hz => by rw [h op hop] at hz; simp at hz) r

/-- The baked immediates of the finish read nothing. -/
theorem imms_reads (l : List (Nat × Noun)) : ∀ op ∈ (l.map fun (r, v) => Pole.imm v r), aliasReads op = [] :=
  fun op hop => by
    obtain ⟨⟨r, v⟩, -, rfl⟩ := List.mem_map.mp hop
    simp [aliasReads, aliasDst, Opt.poleRegs]

/-- **`+need-ord-alloc-regs` keeps the blocks.** -/
theorem needOrdAllocRegs_blocks {ord : NeedOrd} {g g' : Comp.Gen Map} {ned : Need}
    (h : (needOrdAllocRegs ord : CM Map Need) g = some (ned, g')) : g'.blocks = g.blocks := by
  obtain ⟨⟨k, rfl⟩, -⟩ := needOrdAllocRegs_spec ord g g' ned h
  rfl

/-! ## The kills of the finish -/

section Fin

variable {S : Type} [HoonSet S] [HoonMapKeys Map] [MapKeys Map]

/-- **`+add-ops` at `o` of ops that read nothing keeps `NoDefLive` at `o` in the blocks read modulo
`unproxy`** (`+add-ops` keeps `cond`). -/
theorem noDefLive_unpM_addOps {g g' : Comp.Gen Map} {o : Nat} {A : List Pole} {u : Unit}
    (h : addOps o A g = some (u, g')) (hA : ∀ op ∈ A, aliasReads op = [])
    (hN : NoDefLive (unpM g) o) : NoDefLive (unpM g') o := by
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec h hd
    have hP := prep_mapVals (prep_put (A := A) hb) (unproxy g.cond)
    refine noDefLive_prep hP (fun k e => by simp [e]) (fun y hy => ?_) hN
    simp only [if_true] at hy
    obtain ⟨x, -, hx⟩ := opsRF_ren_back _ hy
    exact not_opsRF_of_reads A hA x hx
  · unfold addOps at h
    rw [if_pos hd] at h
    cases h
    exact hN

/-! ## The liveness frame of a soft step (the `FB` pattern) -/

/-- **The liveness frame**: at a state whose jumps all go below `bo` (`JmpLt`, kept), `bo` only grows
and, with any outer kills `K` and each state's soft kills (the head of each soft call first defines
the registers of its req needs: C8's virtual parameters `softV`, which `+soft-emit` moves in there;
`softV_mem` is the relation form), in the blocks read modulo `unproxy`, a register live at an OLD
label (below `bo`) after the step was live there before.  (Track O49b: the old labels and `JmpLt`
are the parameter that lets `+emit` at a fresh label in.) -/
def LFrame (s s' : GenSf Map) : Prop :=
  JmpLt s.g → JmpLt s'.g ∧ s.g.bo ≤ s'.g.bo ∧ ∀ (K : Nat → Nat → Prop) k r, k < s.g.bo →
    LiveK (unpM s'.g) (fun x y => K x y ∨ y ∈ softV s'.soft x) k r →
    LiveK (unpM s.g) (fun x y => K x y ∨ y ∈ softV s.soft x) k r

theorem LFrame.refl (s : GenSf Map) : LFrame s s := fun h => ⟨h, Nat.le_refl _, fun _ _ _ _ h => h⟩

theorem LFrame.trans {s0 s1 s2 : GenSf Map} (a : LFrame s0 s1) (b : LFrame s1 s2) : LFrame s0 s2 := fun h0 => by
  obtain ⟨h1, l1, f1⟩ := a h0
  obtain ⟨h2, l2, f2⟩ := b h1
  exact ⟨h2, Nat.le_trans l1 l2, fun K k r hk h => f1 K k r hk (f2 K k r (Nat.lt_of_lt_of_le hk l1) h)⟩

/-- **The frame from the old labels**: `JmpLt` kept, `bo` growing, every old label read the same
modulo `unproxy`, soft kills that only grow. -/
theorem lframe_of_same {s s' : GenSf Map} (hJ : JmpLt s.g → JmpLt s'.g) (hbo : s.g.bo ≤ s'.g.bo)
    (hb : JmpLt s.g → ∀ k, k < s.g.bo → HoonMap.get (unpM s'.g) k = HoonMap.get (unpM s.g) k)
    (hk : ∀ x y, y ∈ softV s.soft x → y ∈ softV s'.soft x) : LFrame s s' := fun h0 => by
  refine ⟨hJ h0, hbo, fun K k r hk0 hl => ?_⟩
  have kill : ∀ x y, ¬ (K x y ∨ y ∈ softV s'.soft x) → ¬ (K x y ∨ y ∈ softV s.soft x) :=
    fun x y h h' => h (h'.imp id (hk x y))
  revert hk0
  induction hl with
  | @here k b r hb' hr hn =>
    intro hk0
    exact LiveK.here (by rw [← hb h0 _ hk0]; exact hb') hr (kill _ _ hn)
  | @next k b j r hb' hj _ hd hn ih =>
    intro hk0
    have hb2 : HoonMap.get (unpM s.g) k = some b := by rw [← hb h0 _ hk0]; exact hb'
    have hlt : j.there < s.g.bo := by
      have hb3 := hb2
      rw [unpM, get_mapVals, Option.map_eq_some_iff] at hb3
      obtain ⟨b0, hb0, rfl⟩ := hb3
      simp only [renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      exact h0 k b0 j0 hb0 hj0
    exact LiveK.next hb2 hj (ih hlt) hd (kill _ _ hn)

/-- Same blocks and `cond`, `bo` growing, soft kills that only grow: the frame. -/
theorem LFrame.of_grow {s s' : GenSf Map} (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond)
    (hbo : s.g.bo ≤ s'.g.bo) (hk : ∀ x y, y ∈ softV s.soft x → y ∈ softV s'.soft x) : LFrame s s' :=
  lframe_of_same (fun h k b j hk hj => Nat.lt_of_lt_of_le (h k b j (hb ▸ hk) hj) hbo) hbo
    (fun _ _ _ => by simp only [unpM, hb, hc]) hk

/-- **Every run of `m` has the liveness frame.** -/
def LF {α : Type} (m : CMS Map α) : Prop := ∀ s x s', m s = some (x, s') → LFrame s s'

theorem LF.pure' {α : Type} (a : α) : LF (pure a : CMS Map α) := fun s x s' e => by
  cases e; exact LFrame.refl s

theorem LF.bind' {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (hm : LF m) (hf : ∀ a, LF (f a)) :
    LF (m >>= f) := fun s x s' h => by
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (hm s a s1 h1).trans (hf a s1 x s' h2)

/-- **`+soft-ask` has the frame**: it adds a req need at an entry, so its head's kills grow. -/
theorem lf_softAsk (o src : Nat) (ned : Need) : LF (softAsk o src ned : CMS Map Unit) := fun s x s' h => by
  unfold softAsk at h
  by_cases hd : s.g.drop = true
  · rw [if_pos hd] at h; cases h; exact LFrame.refl s
  rw [if_neg hd] at h
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  refine LFrame.of_grow rfl rfl (Nat.le_refl _) fun x y hy => ?_
  obtain ⟨k, c0, hk, hh, p, hp, hm⟩ := softV_mem.mp hy
  show y ∈ softV (HoonMap.put s.soft o { c with req := (src, ned) :: c.req }) x
  refine softV_mem.mpr ?_
  by_cases e : k = o
  · subst e
    rw [hc] at hk; cases hk
    exact ⟨k, { c with req := (src, ned) :: c.req }, by simp [HoonMap.get_put], hh, p, List.mem_cons_of_mem _ hp, hm⟩
  · exact ⟨k, c0, by simp [HoonMap.get_put, e]; exact hk, hh, p, hp, hm⟩

/-- **A step of `Gen` that keeps the blocks and `cond` has the frame** (`liftS`: the soft map kept). -/
theorem lf_liftS {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g.bo ≤ g'.bo) : LF (liftS m) :=
  fun s x s' e => by
    obtain ⟨⟨y, g'⟩, h1, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    obtain ⟨hb, hc, hbo⟩ := h s.g y g' h1
    exact LFrame.of_grow hb hc hbo fun _ _ h => h

/-- **`+emit` at a fresh label has the frame** when the new block jumps below the new `bo`: the old
labels keep their blocks (`emit_apply`). -/
theorem lframe_emit {s s' : GenSf Map} {b : Blob} {o : Nat} (e : (liftS (emit b) : CMS Map Nat) s = some (o, s'))
    (hb : ∀ j ∈ getJmps b.fin, j.there ≤ s.g.bo) : o = s.g.bo ∧ s'.g.bo = s.g.bo + 1 ∧ s'.soft = s.soft ∧
      LFrame s s' := by
  obtain ⟨⟨y, g'⟩, h1, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'
  rw [emit_apply] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have get : ∀ k, HoonMap.get (s.g.emitted b).blocks k = if k = s.g.bo ∧ s.g.drop = false then some b
      else HoonMap.get s.g.blocks k := fun k => by
    unfold Gen.emitted
    cases hd : s.g.drop <;> by_cases hk : k = s.g.bo <;> simp [HoonMap.get_put, hk]
  refine ⟨rfl, rfl, rfl, lframe_of_same (fun h k b' j hk hj => ?_) (Nat.le_succ _) (fun _ k hk => ?_) fun _ _ h => h⟩
  · rw [get] at hk
    show j.there < s.g.bo + 1
    split at hk
    · cases hk; exact Nat.lt_succ_of_le (hb j hj)
    · exact Nat.lt_succ_of_lt (h k b' j hk hj)
  · simp only [unpM, get_mapVals, get, emitted_cond]
    rw [if_neg fun h => Nat.lt_irrefl _ (h.1 ▸ hk)]

/-- **`+proxy` has the frame** when every register of every block is below `re`: its fresh key is
read nowhere, so the blocks read modulo `unproxy` are the same. -/
theorem lf_proxy (r o : Nat) {s s' : GenSf Map} {p : Nat} (e : (liftS (proxy r o) : CMS Map Nat) s = some (p, s'))
    (hB : ∀ k b, HoonMap.get s.g.blocks k = some b → BlobIn (· < s.g.re) b) : LFrame s s' := by
  obtain ⟨⟨y, g'⟩, h1, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'
  unfold proxy at h1
  simp only at h1
  split at h1
  · cases h1; exact LFrame.of_grow rfl rfl (Nat.le_refl _) fun _ _ h => h
  · obtain ⟨tag, -, e1⟩ := Option.map_eq_some_iff.mp h1
    cases e1
    refine lframe_of_same (fun h => h) (Nat.le_refl _) (fun _ k _ => ?_) fun _ _ h => h
    simp only [unpM, get_mapVals]
    cases hk : HoonMap.get s.g.blocks k with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.some.injEq]
      refine (renBlob_congr (P := (· < s.g.re)) (fun x hx => ?_) (hB k b hk))
      have : x ≠ s.g.re := Nat.ne_of_lt hx
      simp only [unproxy, HoonMap.get_put, if_neg this]

/-- **`+soft-bond` has the frame** when the goal's target is an old label, the entry it moves has no
req need yet (`+soft-new` made it with `req = []`), and every key of the soft map is an old label:
its three hop blocks are at fresh labels (`lframe_emit`), `+set-tag` keeps the blocks, and the move
of the entry to its middle block takes no kill from an old head. -/
theorem lframe_softBond {nex : NextL S} {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : softBond nex region s = some (x, s')) (hth : nex.th.there < s.g.bo)
    (hreq : ∀ c, HoonMap.get s.soft nex.th.there = some c → c.req = [])
    (hkeys : ∀ k c, HoonMap.get s.soft k = some c → k < s.g.bo) : LFrame s s' := by
  unfold softBond at e
  simp only [bind, StateT.bind] at e
  obtain ⟨⟨l, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨o, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨h, s3⟩, e3, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨u, s4⟩, e4, e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e1 e2 e3 e4 e
  obtain ⟨rfl, bo1, sf1, F1⟩ := lframe_emit e1 (by simp [getJmps]; omega)
  obtain ⟨rfl, bo2, sf2, F2⟩ := lframe_emit e2 (by simp [getJmps, jmp0]; omega)
  obtain ⟨rfl, bo3, sf3, F3⟩ := lframe_emit e3 (by simp [getJmps, jmp0]; omega)
  obtain ⟨⟨u', g4⟩, h4, e4'⟩ := Option.map_eq_some_iff.mp e4
  cases e4'
  have G4 : g4.blocks = s3.g.blocks ∧ g4.cond = s3.g.cond ∧ g4.bo = s3.g.bo := by
    unfold setTag at h4
    simp only [Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    split <;> exact ⟨rfl, rfl, rfl⟩
  have F4 : LFrame s3 ⟨g4, s3.soft⟩ := LFrame.of_grow G4.1 G4.2.1 (Nat.le_of_eq G4.2.2.symm) fun _ _ h => h
  obtain ⟨c, hc, e5⟩ := Option.map_eq_some_iff.mp e
  cases e5
  have hs3 : s3.soft = s.soft := by rw [sf3, sf2, sf1]
  refine F1.trans (F2.trans (F3.trans (F4.trans (LFrame.of_grow rfl rfl (Nat.le_refl _) fun z y hy => ?_))))
  obtain ⟨k, c0, hk, hh, q, hq, hm⟩ := softV_mem.mp hy
  simp only at hk
  rw [hs3] at hk hc
  refine softV_mem.mpr ⟨k, c0, ?_, hh, q, hq, hm⟩
  by_cases ek : k = nex.th.there
  · subst ek; rw [hc] at hk; cases hk; rw [hreq _ hc] at hq; cases hq
  · have hko : k ≠ s1.g.bo := fun e' => by have := hkeys k c0 hk; omega
    simp only [HoonMap.get_put, HoonMap.get_del, if_neg hko, if_neg ek, hs3]
    exact hk

/-- **The kills at a run's answer**: each entry of its tree (the root at its target) first defines
its sure need (`lazK`), each soft call's head its req needs (`softV`). -/
def RunK (nex : NextL S) (sf : Map SoftCall) (x r : Nat) : Prop :=
  lazK nex.th.there nex.laz x r ∨ r ∈ softV sf x

/-- **An orphan** of the state `s` at the answer `nex`: a register below `re` with no definition
(in the blocks read modulo `unproxy`) and no kill (of no node of the answer's tree, of no req need).
Code made later defines fresh registers and registers of needs only, so an orphan stays undefined.
Orphans exist: in two `%mean` compiles of the corpus a join's branch passes a register that nothing
defines, reached statically only through a second test of a register whose first test already
chose the other branch (`checks/Ska/DefFirstRunCheck.lean`). -/
def Orphan (s : GenSf Map) (nex : NextL S) (r : Nat) : Prop :=
  r < s.g.re ∧ ¬ Defd (unpM s.g) r ∧ ∀ x, ¬ RunK nex s.soft x r

/-- **What the run's end owes the finish** (OPEN; the orphan form EXECUTED), at the top run's answer
`nex` and state `g1`:
* `orphan`: every register live at the answer's target, each entry of its tree defining its sure
  need first and each soft head its req needs (`RunK`), in the blocks read modulo `unproxy`, is an
  orphan (`checks/Ska/DefFirstRunCheck.lean`, (LCO) at every sub-run);
* (track O49c, the state facts the stage `coerce` reads, `Ska/DefFirstRunCoerce.lean`) `defLt`: the
  registers with a definition (modulo `unproxy`) are below `re`; `unp`: `unproxy` keeps the fresh
  registers and those of the tree's needs (no key of `cond`: the `ncond` / `econd` of the plain
  runs' posts); `into`: every jump into a key of the soft map comes from the key's head
  (`+soft-bond` makes `head -> key -> last`, `+insert-hop` re-points the key's own block only);
  `ent`: the run's entry is no key of the soft map. -/
structure DFCoEnd (nex : NextL S) (g1 : GenSf Map) : Prop where
  orphan : ∀ r, LiveK (unpM g1.g) (RunK nex g1.soft) nex.th.there r → Orphan g1 nex r
  defLt : ∀ y, Defd (unpM g1.g) y → y < g1.g.re
  unp : ∀ y, (g1.g.re ≤ y ∨ ∃ x, lazK nex.th.there nex.laz x y) → unproxy g1.g.cond y = y
  into : ∀ k b (j : Jmp) c, HoonMap.get (unpM g1.g) k = some b → j ∈ getJmps b.fin →
    HoonMap.get g1.soft j.there = some c → k = c.head
  ent : HoonMap.get g1.soft nex.th.there = Option.none

/-- **The run's end (the run's own induction, OPEN)**: `DFCoEnd` after the top run (its orphan form
EXECUTED: after the top run every live register is an orphan; at every sub-run its relational form
holds, `checks/Ska/DefFirstRunCheck.lean`, (LCO)). -/
def DFRunEnd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (nex : NextL S) (g1 : GenSf Map),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    DFCoEnd nex g1

/-- **What `+coerce-soft` owes at a pessimized need** (open): it keeps "no defined register live",
from the entry `o` to the first try `first`.  At `~` there is nothing to owe. -/
def DFPes (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need) (o : Nat)
    (g : Comp.Gen Map) : Prop :=
  match pes with
  | Option.none => True
  | some (b, np) => ∀ nd first g', coerceSoftM b (ring b) np ned o g = some ((nd, first), g') →
      NoDefLive (unpM g') first

/-- **The stage facts of the finish** (OPEN; `softDone` EXECUTED at the 501 registered compiles,
`checks/Ska/DefFirstRunCheck.lean`), along the states of `finishLFCS2` (`e` the run's entry, `nedF`
the input need), on the blocks read modulo `unproxy`:
* `softDone`: from "after `+coerce-lazy` every register live at `e` with the soft kills is undefined
  and no req register", after `+soft-done` no defined register is live at `e`;
* `pes`: at a pessimized need, `+coerce-soft` keeps it (`DFPes`; nothing at `~`).
`+to-straight` is a theorem (`defFirst_finPes`, `DefFirstRunStraight.lean`, track O49b), and so is
the stage `+coerce-lazy` from `DFCoEnd` (`dfStages_coerce`, `DefFirstRunCoerce.lean`, track O49c). -/
structure DFStages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) : Prop where
  softDone : ∀ (nex : NextL S) (g1 : GenSf Map) nedF g2 u g3 g3',
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2) →
    coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' →
    (∀ r, LiveK (unpM g3.g) (fun x y => y ∈ softV g3.soft x) nex.th.there r →
      ¬ Defd (unpM g3.g) r ∧ ∀ x, r ∉ softV g3.soft x) →
    NoDefLive (unpM g3') nex.th.there
  pes : ∀ (nex : NextL S) (g1 : GenSf Map) nedF g2 u g3 g3' u' g4,
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2) →
    coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    Comp.softDone softEmit tapS g3 = some g3' →
    addOps nex.th.there ((bake nedF).2.map fun (r, v) => Pole.imm v r) g3' = some (u', g4) →
    NoDefLive (unpM g4) nex.th.there → DFPes env.ring pes (bake nedF).1 nex.th.there g4

end Fin

#check @noDefLive_prep_at
#check @opsRF_reads
#check @noDefLive_addOps
#check @imms_reads
#check @noDefLive_prep
#check @noDefLive_unpM_addOps
#check @DFRunEnd
#check @DFCoEnd
#check @LFrame.of_grow
#check @LF.bind'
#check @lf_softAsk
#check @lf_liftS
#check @lframe_of_same
#check @lframe_emit
#check @lf_proxy
#check @lframe_softBond
#check @LFrame.trans
#check @DFStages
#check @needOrdAllocRegs_blocks
#check @defFirst_of_noDefLive
#check @DFPes

end Raw
end SkaModel
end Formalization
