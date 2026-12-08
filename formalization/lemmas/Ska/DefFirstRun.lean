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

/-! ## The virtual blocks of `+soft-emit` (track O49e)

`+soft-emit` puts the ops of `+soft-cut` AFTER the body of each soft call's head (the immediates of
`+crash-need` are there): they read the req sources first and define the registers of the req needs.
The run and the finish are stated on the blocks with those ops made VIRTUAL at every head (`Post`,
`vOpsL`): a `%cel` of each source, then an `%imm` of each req register, renamed as the blocks are
read (`unproxy`).  Then `+soft-emit` of an entry without tries is a simulation (`liveK_sim`): its ops
read first only sources and define the req registers (and fresh ones), as the virtual ops do. -/

/-- The block `b` with the ops `A` after its body. -/
def post (A : List Pole) (b : Blob) : Blob := ⟨b.par, b.body ++ A, b.fin⟩

/-- `bl'` is `bl` with the ops `T k` after the body of the block at every `k`. -/
def Post (T : Nat → List Pole) (bl bl' : Map Blob) : Prop :=
  ∀ k, HoonMap.get bl' k = (HoonMap.get bl k).map (post (T k))

/-- **Such blocks exist** (built over the keys). -/
theorem post_exists [HoonMapKeys Map] (T : Nat → List Pole) (bl : Map Blob) : ∃ bl', Post T bl bl' := by
  have key : ∀ ks : List Nat, ∃ m : Map Blob, ∀ k,
      HoonMap.get m k = if k ∈ ks then (HoonMap.get bl k).map (post (T k)) else Option.none := by
    intro ks
    induction ks with
    | nil => exact ⟨HoonMap.empty, fun k => by simp [HoonMap.get_empty]⟩
    | cons k0 ks ih =>
      obtain ⟨m, hm⟩ := ih
      cases h0 : HoonMap.get bl k0 with
      | none =>
        refine ⟨m, fun k => ?_⟩
        rw [hm]; by_cases e : k = k0
        · subst e; simp [h0]
        · simp [e]
      | some b =>
        refine ⟨HoonMap.put m k0 (post (T k0) b), fun k => ?_⟩
        rw [HoonMap.get_put, hm]; by_cases e : k = k0
        · subst e; simp [h0]
        · simp [e]
  obtain ⟨m, hm⟩ := key (HoonMapKeys.keys bl)
  refine ⟨m, fun k => ?_⟩
  rw [hm]
  by_cases e : k ∈ HoonMapKeys.keys bl
  · rw [if_pos e]
  · rw [if_neg e]
    have : HoonMap.get bl k = Option.none := by
      cases h : HoonMap.get bl k with
      | none => rfl
      | some _ => exact absurd ((HoonMapKeys.mem_keys bl k).mpr (by simp [h])) e
    rw [this]; rfl

/-- The virtual reads of soft calls, through `u`: a `%cel` of each req source. -/
def vCels (u : Nat → Nat) (cs : List SoftCall) : List Pole := cs.flatMap fun c => c.req.map fun p => Pole.cel (u p.1)

/-- The virtual definitions of soft calls, through `u`: an `%imm` of each register of each req need. -/
def vImms (u : Nat → Nat) (cs : List SoftCall) : List Pole :=
  cs.flatMap fun c => c.req.flatMap fun p => (flattenNeed p.2).map fun y => Pole.imm (A 0) (u y)

/-- **The virtual ops at the label `k`** of a list of soft calls: those whose head is `k` read their
sources, then define their req registers (sets: the order of the calls does not matter). -/
def vOpsL (u : Nat → Nat) (cs : List SoftCall) (k : Nat) : List Pole :=
  vCels u (cs.filter (·.head = k)) ++ vImms u (cs.filter (·.head = k))

/-- The soft calls of a soft map with their keys, in the order of its keys (track O49g: keyed). -/
def softCalls [HoonMapKeys Map] (sf : Map SoftCall) : List (Nat × SoftCall) :=
  (HoonMapKeys.keys sf).filterMap fun k => (HoonMap.get sf k).map (k, ·)

theorem mem_softCalls [HoonMapKeys Map] {sf : Map SoftCall} {k : Nat} {c : SoftCall} :
    (k, c) ∈ softCalls sf ↔ HoonMap.get sf k = some c := by
  unfold softCalls
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, -, h⟩
    obtain ⟨c', h', e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact h'
  · intro h; exact ⟨k, (HoonMapKeys.mem_keys sf k).mpr (by simp [h]), by simp [h]⟩

theorem mem_softCalls_map [HoonMapKeys Map] {sf : Map SoftCall} {c : SoftCall} :
    c ∈ (softCalls sf).map Prod.snd ↔ ∃ x, HoonMap.get sf x = some c := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, c'⟩, h, rfl⟩; exact ⟨x, mem_softCalls.mp h⟩
  · rintro ⟨x, h⟩; exact ⟨(x, c), mem_softCalls.mpr h, rfl⟩

/-- Ops in front and ops after a body commute. -/
theorem pre_post (A T : List Pole) (b : Blob) : pre A (post T b) = post T (pre A b) := by
  cases b; simp [pre, post]

/-- Ops that define nothing read first what they read. -/
theorem opsRF_nodef : ∀ (A : List Pole), (∀ op ∈ A, aliasDst op = Option.none) →
    ∀ r, OpsRF A r ↔ ∃ op ∈ A, r ∈ aliasReads op
  | [], _, r => by simp [OpsRF]
  | op :: A, h, r => by
    have ih := opsRF_nodef A (fun o ho => h o (List.mem_cons_of_mem _ ho)) r
    simp only [OpsRF, h op List.mem_cons_self, ih, List.mem_cons]
    constructor
    · rintro (e | ⟨-, o, ho, e⟩)
      · exact ⟨op, Or.inl rfl, e⟩
      · exact ⟨o, Or.inr ho, e⟩
    · rintro ⟨o, rfl | ho, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨by simp, o, ho, e⟩

theorem defsOf_nodef : ∀ (A : List Pole), (∀ op ∈ A, aliasDst op = Option.none) → defsOf A = []
  | [], _ => rfl
  | op :: A, h => by
    rw [defsOf_cons, h op List.mem_cons_self, defsOf_nodef A (fun o ho => h o (List.mem_cons_of_mem _ ho))]; rfl

theorem vCels_nodef (u : Nat → Nat) (cs : List SoftCall) : ∀ op ∈ vCels u cs, aliasDst op = Option.none := by
  intro op h
  obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
  rfl

theorem opsRF_vCels {u : Nat → Nat} {cs : List SoftCall} {r : Nat} :
    OpsRF (vCels u cs) r ↔ ∃ c ∈ cs, ∃ p ∈ c.req, r = u p.1 := by
  rw [opsRF_nodef _ (vCels_nodef u cs)]
  constructor
  · rintro ⟨op, h, e⟩
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨c, hc, p, hp, by simpa [aliasReads, aliasDst, Opt.poleRegs] using e⟩
  · rintro ⟨c, hc, p, hp, rfl⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨p, hp, rfl⟩⟩, by simp [aliasReads, aliasDst, Opt.poleRegs]⟩

theorem mem_defsOf_vImms {u : Nat → Nat} {cs : List SoftCall} {r : Nat} :
    r ∈ defsOf (vImms u cs) ↔ ∃ c ∈ cs, ∃ p ∈ c.req, ∃ y ∈ flattenNeed p.2, r = u y := by
  unfold defsOf vImms
  simp only [List.mem_filterMap, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨op, ⟨c, hc, p, hp, y, hy, rfl⟩, e⟩
    exact ⟨c, hc, p, hp, y, hy, by simpa [aliasDst] using e.symm⟩
  · rintro ⟨c, hc, p, hp, y, hy, rfl⟩
    exact ⟨_, ⟨c, hc, p, hp, y, hy, rfl⟩, rfl⟩

theorem not_opsRF_vImms (u : Nat → Nat) (cs : List SoftCall) (r : Nat) : ¬ OpsRF (vImms u cs) r :=
  opsRF_reads (fun _ => False) _ (fun op hop z hz => by
    obtain ⟨c, -, hop⟩ := List.mem_flatMap.mp hop
    obtain ⟨p, -, hop⟩ := List.mem_flatMap.mp hop
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hop
    simp [aliasReads, aliasDst, Opt.poleRegs] at hz) r

/-- **The virtual ops read first exactly the sources of the calls at `k`.** -/
theorem opsRF_vOpsL {u : Nat → Nat} {cs : List SoftCall} {k r : Nat} :
    OpsRF (vOpsL u cs k) r ↔ ∃ c ∈ cs, c.head = k ∧ ∃ p ∈ c.req, r = u p.1 := by
  unfold vOpsL
  rw [opsRF_append, defsOf_nodef _ (vCels_nodef _ _), opsRF_vCels]
  simp only [List.mem_filter, decide_eq_true_eq, List.not_mem_nil, not_false_eq_true, true_and,
    not_opsRF_vImms, or_false]
  constructor
  · rintro ⟨c, ⟨hc, e⟩, h⟩; exact ⟨c, hc, e, h⟩
  · rintro ⟨c, hc, e, h⟩; exact ⟨c, ⟨hc, e⟩, h⟩

/-- **The virtual ops define exactly the req registers of the calls at `k`.** -/
theorem mem_defsOf_vOpsL {u : Nat → Nat} {cs : List SoftCall} {k r : Nat} :
    r ∈ defsOf (vOpsL u cs k) ↔ ∃ c ∈ cs, c.head = k ∧ ∃ p ∈ c.req, ∃ y ∈ flattenNeed p.2, r = u y := by
  unfold vOpsL
  rw [defsOf_append, defsOf_nodef _ (vCels_nodef _ _), List.nil_append, mem_defsOf_vImms]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, e⟩, h⟩; exact ⟨c, hc, e, h⟩
  · rintro ⟨c, hc, e, h⟩; exact ⟨c, ⟨hc, e⟩, h⟩

/-- **Liveness in other blocks** (track O49e; O49c's `liveK_move` is the instance at `bl1 = bl2`,
`X = False`): each block of `bl2` is one of `bl1` with the same parameters and end, whose body reads
first what `bl2`'s does (or a register of `X`) and defines no more but what it reads first; a kill of
`K1` is one of `K2` or of `M`, and a block of `bl2` that jumps to a label defines (or kills in `K2`)
what `M` kills there.  Then a register live in `bl2` with `K2` at a label where `M` does not kill it
is live in `bl1` with `K1`, or in `X`. -/
theorem liveK_sim {bl1 bl2 : Map Blob} {K1 K2 M : Nat → Nat → Prop} {X : Nat → Prop}
    (hb : ∀ k b2, HoonMap.get bl2 k = some b2 → ∃ b1, HoonMap.get bl1 k = some b1 ∧ b1.par = b2.par ∧
      b1.fin = b2.fin ∧ (∀ r, OpsRF b2.body r → OpsRF b1.body r ∨ X r) ∧
      ∀ r, r ∈ defsOf b1.body → r ∈ defsOf b2.body ∨ OpsRF b1.body r)
    (hK : ∀ x y, K1 x y → K2 x y ∨ M x y)
    (hM : ∀ k b j y, HoonMap.get bl2 k = some b → j ∈ getJmps b.fin → M j.there y → y ∈ blockDefs b ∨ K2 k y)
    {k r : Nat} (h : LiveK bl2 K2 k r) : ¬ M k r → LiveK bl1 K1 k r ∨ X r := by
  induction h with
  | @here k b2 r hb2 hr hk =>
    intro hm
    obtain ⟨b1, h1, ep, ef, rf, df⟩ := hb k b2 hb2
    obtain ⟨hp, hr⟩ := hr
    have hp1 : r ∉ b1.par := by rw [ep]; exact hp
    have hk1 : ¬ K1 k r := fun h => (hK k r h).elim hk hm
    rcases hr with hr | ⟨hd, hf⟩
    · rcases rf r hr with hr | hx
      · exact Or.inl (LiveK.here h1 ⟨hp1, Or.inl hr⟩ hk1)
      · exact Or.inr hx
    · by_cases d : r ∈ defsOf b1.body
      · rcases df r d with d | d
        · exact absurd d hd
        · exact Or.inl (LiveK.here h1 ⟨hp1, Or.inl d⟩ hk1)
      · exact Or.inl (LiveK.here h1 ⟨hp1, Or.inr ⟨d, by rw [ef]; exact hf⟩⟩ hk1)
  | @next k b2 j r hb2 hj _ hd hk ih =>
    intro hm
    obtain ⟨b1, h1, ep, ef, -, df⟩ := hb k b2 hb2
    have hp1 : r ∉ b1.par := fun e => hd (mem_blockDefs.mpr (Or.inl (by rw [← ep]; exact e)))
    have hk1 : ¬ K1 k r := fun h => (hK k r h).elim hk hm
    by_cases d : r ∈ defsOf b1.body
    · rcases df r d with d | d
      · exact absurd (mem_blockDefs.mpr (Or.inr d)) hd
      · exact Or.inl (LiveK.here h1 ⟨hp1, Or.inl d⟩ hk1)
    rcases ih (fun h => (hM k b2 j r hb2 hj h).elim hd hk) with h | hx
    · refine Or.inl (LiveK.next h1 (by rw [ef]; exact hj) h ?_ hk1)
      rw [mem_blockDefs]
      exact fun e => e.elim hp1 d
    · exact Or.inr hx

/-- **The region of a soft call** (track O49g): the labels reached by jumps from its key `o` before its
`last` (`las`); `+soft-free` walks it. -/
inductive SoftReg (bl : Map Blob) (o las : Nat) : Nat → Prop
  | key : o ≠ las → SoftReg bl o las o
  | step {k : Nat} {b : Blob} {j : Jmp} : SoftReg bl o las k → HoonMap.get bl k = some b →
      j ∈ getJmps b.fin → j.there ≠ las → SoftReg bl o las j.there

/-- **The structural facts of a soft entry `(o, c)` still to emit** (track O49g; EXECUTED,
`checks/Ska/DefFirstRunCheck.lean` [24] [25]): the head hops to the key; the run's entry `e` is not in
the region nor `last` nor `plain`; every jump into the region or into `last` comes from the region or
is the head's into the key; every jump into `plain` comes from `last`.  So every path from `e` to
`last` passes the head (the tries put after `last` read what the head's cut defines) and every path
to `plain` passes `last`.  (Track O49j, [24] [25] [22]) the head is not `last` and not in the region
(`+soft-bond`'s three fresh labels). -/
structure SoftSese (bl : Map Blob) (e o : Nat) (c : SoftCall) : Prop where
  head : ∃ b j, HoonMap.get bl c.head = some b ∧ b.fin = Termin.hop j ∧ j.there = o
  hd : c.head ≠ c.last ∧ ¬ SoftReg bl o c.last c.head
  ent : ¬ SoftReg bl o c.last e ∧ e ≠ c.last ∧ e ≠ c.plain
  into : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin →
    (SoftReg bl o c.last j.there ∨ j.there = c.last) → SoftReg bl o c.last k ∨ (k = c.head ∧ j.there = o)
  plain : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there = c.plain → k = c.last

/-- The region depends on the blocks' ends only. -/
theorem SoftReg.of_fin {bl bl' : Map Blob} (hf : ∀ k, (HoonMap.get bl' k).map Blob.fin = (HoonMap.get bl k).map Blob.fin)
    {o las k : Nat} (h : SoftReg bl o las k) : SoftReg bl' o las k := by
  induction h with
  | key hn => exact SoftReg.key hn
  | @step k b j _ hb hj hn ih =>
    have e := hf k
    rw [hb] at e
    obtain ⟨b', hb', ef⟩ := Option.map_eq_some_iff.mp e
    exact SoftReg.step ih hb' (by rw [ef]; exact hj) hn

theorem softReg_fin_iff {bl bl' : Map Blob} (hf : ∀ k, (HoonMap.get bl' k).map Blob.fin = (HoonMap.get bl k).map Blob.fin)
    {o las k : Nat} : SoftReg bl' o las k ↔ SoftReg bl o las k :=
  ⟨SoftReg.of_fin fun k => (hf k).symm, SoftReg.of_fin hf⟩

/-- **The structural facts depend on the blocks' ends and on the call's head, `last` and `plain`
only.** -/
theorem SoftSese.transfer {bl bl' : Map Blob}
    (hf : ∀ k, (HoonMap.get bl' k).map Blob.fin = (HoonMap.get bl k).map Blob.fin) {e o : Nat} {c c' : SoftCall}
    (hh : c'.head = c.head) (hl : c'.last = c.last) (hp : c'.plain = c.plain) (h : SoftSese bl e o c) :
    SoftSese bl' e o c' := by
  have back : ∀ {k b'}, HoonMap.get bl' k = some b' → ∃ b, HoonMap.get bl k = some b ∧ b.fin = b'.fin := by
    intro k b' hb'
    have e := hf k
    rw [hb'] at e
    obtain ⟨b, hb, ef⟩ := Option.map_eq_some_iff.mp e.symm
    exact ⟨b, hb, ef⟩
  obtain ⟨⟨b, j, hb, ef, ej⟩, ⟨d1, d2⟩, ⟨n1, n2, n3⟩, hi, hpl⟩ := h
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun k b' j' hb' hj r => ?_, fun k b' j' hb' hj r => ?_⟩
  · rw [hh]
    have e := hf c.head
    rw [hb] at e
    obtain ⟨b', hb', ef'⟩ := Option.map_eq_some_iff.mp e
    exact ⟨b', j, hb', by rw [ef', ef], ej⟩
  · rw [hh, hl]; exact d1
  · rw [hh, hl]; exact fun r => d2 ((softReg_fin_iff hf).mp r)
  · rw [hl]; exact fun r => n1 ((softReg_fin_iff hf).mp r)
  · rw [hl]; exact n2
  · rw [hp]; exact n3
  · obtain ⟨b0, hb0, ef0⟩ := back hb'
    rw [hl] at r ⊢; rw [hh]
    simp only [softReg_fin_iff hf] at r ⊢
    exact hi k b0 j' hb0 (by rw [ef0]; exact hj) r
  · obtain ⟨b0, hb0, ef0⟩ := back hb'
    rw [hp] at r; rw [hl]
    exact hpl k b0 j' hb0 (by rw [ef0]; exact hj) r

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

/-- **What the run's end owes the finish** (OPEN; every field EXECUTED), at the top run's answer
`nex` and state `g1`:
* `orphan` (track O49e: in the VIRTUAL form, `checks/Ska/DefFirstRunCheck.lean` [20]): in the blocks
  read modulo `unproxy` with each soft head's virtual ops after its body (`Post`, `vOpsL`: it reads
  its req sources, then defines its req registers), every register live at the answer's target, each
  entry of its tree defining its sure need first (`lazK`), is an orphan (O49d's soft-kill form, which
  says nothing of the sources, was [17]; the relational form at every sub-run is (LCO));
* (track O49c, the state facts the stage `coerce` reads, `Ska/DefFirstRunCoerce.lean`) `defLt`: the
  registers with a definition (modulo `unproxy`) are below `re`; `unp`: `unproxy` keeps the fresh
  registers, those of the tree's needs (no key of `cond`: the `ncond` / `econd` of the plain runs'
  posts) and (track O49e, [21]) those of the req needs; `into`: every jump into a key of the soft map
  comes from the key's head (`+soft-bond` makes `head -> key -> last`, `+insert-hop` re-points the
  key's own block only); `ent`: the run's entry is no key of the soft map; (track O49g, [24]) `sese`:
  the structural facts `SoftSese` of every soft entry (the head hops to the key, every path from the
  entry to `last` passes the head, every path to `plain` passes `last`). -/
structure DFCoEnd (nex : NextL S) (g1 : GenSf Map) : Prop where
  orphan : ∀ bl, Post (vOpsL (unproxy g1.g.cond) ((softCalls g1.soft).map Prod.snd)) (unpM g1.g) bl →
    ∀ r, LiveK bl (lazK nex.th.there nex.laz) nex.th.there r → Orphan g1 nex r
  defLt : ∀ y, Defd (unpM g1.g) y → y < g1.g.re
  unp : ∀ y, (g1.g.re ≤ y ∨ ∃ x, RunK nex g1.soft x y) → unproxy g1.g.cond y = y
  into : ∀ k b (j : Jmp) c, HoonMap.get (unpM g1.g) k = some b → j ∈ getJmps b.fin →
    HoonMap.get g1.soft j.there = some c → k = c.head
  ent : HoonMap.get g1.soft nex.th.there = Option.none
  sese : ∀ o c, HoonMap.get g1.soft o = some c → SoftSese g1.g.blocks nex.th.there o c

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

/-- **The facts where `+coerce-soft` starts that the run does not give yet** (track O49i; OPEN; EXECUTED,
`checks/Ska/DefFirstRunSoftCheck.lean` [26], 0 failures at the 501 registered compiles, at `pes = ~`
too: they are facts of the state): at the input need `ned` and the state `g`, the need's registers
are undefined; the defined registers are below `re`; labels and jumps are below `bo` (`LabLt`,
`JmpLt`: open library-wide as run facts). -/
structure PesOpen (ned : Need) (g : Comp.Gen Map) : Prop where
  nedUndef : ∀ y, NMem ned y → ¬ Defd (unpM g) y
  defLt : ∀ y, Defd (unpM g) y → y < g.re
  labLt : LabLt g
  jmpLt : JmpLt g

/-- **The facts `+coerce-soft` needs where it starts** (track O49h; EXECUTED,
`checks/Ska/DefFirstRunSoftCheck.lean` [26]): `PesOpen`; the need's registers are distinct, below
`re` and fixed by `unproxy`; the entry `e` is a label below `bo`; `unproxy` fixes every register from
`re` on; the registers live at `e` are below `re`.  All but `PesOpen` are theorems at `g4` (track O49i,
`pesStart_of`, `DefFirstRunPes.lean`: from `+soft-done`'s invariant at its end, the immediates read
nothing, and in `defFirst_finishLFCS2_of` the fresh input need, `BakeRegs`, `cond` kept and `re`
grown).  `dfPes_of` gives `DFPes` from `PesStart` and `NoDefLive` at `e`. -/
structure PesStart (ned : Need) (e : Nat) (g : Comp.Gen Map) : Prop extends PesOpen ned g where
  dist : Distinct ned
  nedLt : ∀ y, NMem ned y → y < g.re
  nedUnp : ∀ y, NMem ned y → unproxy g.cond y = y
  ent : e < g.bo
  unpRe : ∀ y, g.re ≤ y → unproxy g.cond y = y
  liveLt : ∀ y, Live (unpM g) e y → y < g.re

/-- **The invariant of `+soft-done`** at the entry `e` with the calls `cs` still to emit (track O49f):
not dropping; `unproxy` keeps the fresh registers and the req registers of `cs`; every register live
at `e` in the virtual form of `cs` (`Post`, `vOpsL`) is below `re`, undefined, and no req register of
`cs`; (track O49g) the calls are keyed, and each still to emit has its structural facts (`SoftSese`,
on the raw blocks), which the entries with tries need.  At the start it is the stage's premise
(`coerce_live`, over `softCalls`); at `[]` it is `NoDefLive` (`softDone_inv`, `SoftInv.noDefLive_nil`,
`DefFirstRunSoft.lean`). -/
structure SoftInv (e : Nat) (cs : List (Nat × SoftCall)) (g : Comp.Gen Map) : Prop where
  drop : g.drop = false
  unp : ∀ y, (g.re ≤ y ∨ ∃ c ∈ cs.map Prod.snd, ∃ p ∈ c.req, y ∈ flattenNeed p.2) → unproxy g.cond y = y
  live : ∀ bl, Post (vOpsL (unproxy g.cond) (cs.map Prod.snd)) (unpM g) bl → ∀ r, Live bl e r →
    r < g.re ∧ ¬ Defd (unpM g) r ∧ ∀ c ∈ cs.map Prod.snd, ∀ p ∈ c.req, r ∉ flattenNeed p.2
  sese : ∀ c ∈ cs, SoftSese g.blocks e c.1 c.2

/-- **An entry with tries** at `g`: its loop over `req` gives a `tops` entry with a cell need. -/
def SoftTries (s : SoftCall) (g : Comp.Gen Map) : Prop :=
  ∃ ops tops g1, (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
    CM Map (List Pole × List (Nat × Nat × Need))) g = some ((ops, tops), g1) ∧ softTriesP tops ≠ []

/-- (track O49i; moved here by track O49j) **The three gaps** between `+soft-free` (raw bodies) and the region fact, over the region
(`SoftReg`) of the raw blocks `bs`: the blocks' ends mention no try register (`fin`); the heads of the
other entries `cs` in the region read no try register virtually (`heads`); `unproxy` renames into a
try register only a try register, among the registers the region's blocks mention (`unp`). -/
structure SoftGaps (bs : Map Blob) (u : Nat → Nat) (cs : List SoftCall) (o las : Nat) (dfn : List Nat) : Prop where
  fin : ∀ k b, SoftReg bs o las k → HoonMap.get bs k = some b → ∀ z ∈ finRegs b.fin, z ∉ dfn
  heads : ∀ c ∈ cs, SoftReg bs o las c.head → ∀ p ∈ c.req, u p.1 ∉ dfn
  unp : ∀ k b, SoftReg bs o las k → HoonMap.get bs k = some b →
    ∀ z, (z ∈ finRegs b.fin ∨ ∃ op ∈ b.body, z ∈ Opt.poleRegs op) → u z ∈ dfn → z ∈ dfn

/-- **The try registers of `+soft-emit`** (its `def`): the registers of the tried needs. -/
def softDfn (tops : List (Nat × Nat × Need)) : List Nat :=
  ((softTriesP tops).map fun (_, _, n) => flattenNeed n).flatten

/-- **The case of `+soft-emit` that is a theorem** (track O49j, `softInv_k1`, `DefFirstRunK1.lean`; track
O49k: both branches of `+soft-free`, the tries after `last` or before the key with a flag; track O49l:
kind 0 too): an entry of kind 1 (`%jsp` / `%jsf` at `pes`) or kind 0 (`%call`: `+soft-emit` re-emits
`plain` into a fresh register and joins it with the call at `pes` at a fresh `merge`) with tries. -/
def SoftK1 (s : SoftCall) (g : Comp.Gen Map) : Prop := s.kin ≤ 1 ∧ SoftTries s g

/-- **What the case `SoftK1` asks** (track O49j; OPEN; EXECUTED, `checks/Ska/DefFirstRunK1Check.lean`
[30], 0 failures; `sese` is part of [22]), before the entry (`g`, `u` its `unproxy`) and after it (`g'`):
`lab` `jmp` labels and jumps below `bo`, `ent` the run's entry too; `heads` no later entry has its head at
`last`; `gaps`: at the cut, when `+soft-free` holds before the entry (track O49k; the flag branch
needs none of it), the three gaps of the region (`SoftGaps`, [29]), the tops' sources modulo
`u` are no try register, and what `+soft-cons` reads and its answer, modulo `u`, are no try register
(`u` does not keep every try's source: it moves some in six entries of the fourth set); `ned` every register of the call's need modulo `u` is live at
`last` in the virtual form of the entry and those after it (track O49l: asked at kind 1 only; at kind
0 the old `plain`, which `last` hops to, reads them); `sese` the structural facts of the
entries after it at `g'`.  (track O49l; EXECUTED, `checks/Ska/DefFirstRunK1Check.lean` [33]) At kind 0:
`k0` `last` hops to `plain`, `plain` is the call `+soft-emit` re-emits (into `pro`, hopping to `out`),
it is not the head; and in `gaps`, no try register but `u pro`
is live at `out` in the virtual form (the fail block's call joins `plain`'s at `merge`, then `out`).
Track DF1: `lab`, `jmp`, `ent`, `heads` and "no later entry has its head at `plain`" LEFT this record: they are
theorems at every state of `+soft-done`'s loop (`softPre_facts`, `DefFirstRunStraight.lean`: `RG` through the loop,
the run's entry by `JFit`, the heads by the map's `SoftApart`), and `softInv_k1` takes them as hypotheses.  So did
`k0`'s "`last` hops to `plain`" (`SoftEntG.last` and `SoftEnt.last` where `+soft-done` starts, kept by
`softDoneL_keep`) and "`plain` is not the head" (`SoftCntEnt.plain`), and then the exact call block at `plain`
(`SoftEntP.callX`, a new clause of the soft run's family kept by its body frame `FrB`, `Ska/RunTotalSoft.lean`):
the field `k0` LEFT this record; so did `ned`: at kind 1 the old `plain` is the tail jump on the need's registers
(`SoftEntP.jmpX`), which `last` hops to (`SoftEntG.lastTo`), so they are live at `last` as at kind 0; and so did
`sese` (`softEmit_sese`, `Ska/DFEndSese.lean`: a graph argument on what `+soft-emit` re-points, with no nesting fact
about two entries).  `gaps` is the one field left. -/
structure SoftK1Facts (e o : Nat) (s : SoftCall) (rest : List (Nat × SoftCall)) (g g' : Comp.Gen Map) : Prop where
  gaps : ∀ opsC topsC g1, (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
    CM Map (List Pole × List (Nat × Nat × Need))) g = some ((opsC, topsC), g1) →
    softFreeF g.blocks s.last (softDfn topsC) (softFuel g.blocks) [o] [] = some true →
    SoftGaps g.blocks (unproxy g.cond) (rest.map Prod.snd) o s.last (softDfn topsC) ∧
    (∀ t ∈ topsC, unproxy g.cond t.2.1 ∉ softDfn topsC) ∧
    (∀ kon rub g2, (softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) s.ned 1 s.b.less :
      CM Map (List Pole × Nat)) g1 = some ((kon, rub), g2) →
      ∀ y, (OpsRF kon y ∨ y = rub) → unproxy g.cond y ∉ softDfn topsC) ∧
    (s.kin = 0 → ∀ bl, Post (vOpsL (unproxy g.cond) (s :: rest.map Prod.snd)) (unpM g) bl →
      ∀ y, Live bl s.out y → y ≠ unproxy g.cond s.pro → y ∉ softDfn topsC)

/-- **The stage facts of the finish** (OPEN), along the states of `finishLFCS2` (`e` the run's
entry, `nedF` the input need), on the blocks read modulo `unproxy`:
* `softTry` (track O49f; it was `softDone`, the whole stage, whose entries without tries are now a
  theorem, `softInv_noTry`, and whose loop is `softInv_softDoneL`, `DefFirstRunSoft.lean`; track O49j:
  narrowed to the entries that are not `SoftK1`, which ask the facts `SoftK1Facts` instead, and keep
  `SoftInv` by `softInv_k1`, `DefFirstRunK1.lean`; track O49l: `SoftK1` now covers kind 0, so the
  first part is asked at kind 2 only): an entry
  of `+soft-done` WITH tries (`SoftTries`), at a state the loop over `tapS` reaches from the stage's
  start, keeps `SoftInv` (the virtual form of the entries still to do: each soft head reads its req
  sources and defines its req registers after its body).  EXECUTED: `SoftInv` after every entry of
  `+soft-done`, `checks/Ska/DefFirstRunCheck.lean` [22], 0 failures at the 501 registered compiles,
  68 of which have entries with tries ([23]); at the start it is [19] (track O49g: with the
  structural facts `SoftSese` of the entries still to do, [25] at the start, part of [22] after);
* `pes` (restated by track O49h, narrowed by track O49i): the facts `+coerce-soft` needs where it
  starts that the run does not give yet (`PesOpen`, at `g4`, EXECUTED [26]: the need undefined, the
  definitions below `re`, `LabLt`, `JmpLt`); `pesStart_of` adds the rest of `PesStart`, and
  `dfPes_of` (`DefFirstRunPes.lean`) gives from them that `+coerce-soft` keeps `NoDefLive` (`DFPes`;
  nothing at `~`).
`+to-straight` is a theorem (`defFirst_finPes`, `DefFirstRunStraight.lean`, track O49b), and so is
the stage `+coerce-lazy` from `DFCoEnd` (`dfStages_coerce`, `DefFirstRunCoerce.lean`, track O49c).
Track DF1: the field `pes` LEFT this record: `PesOpen` at `g4` is a theorem (`pesOpen_finStages`,
`DefFirstRunStraight.lean`) from the count of `+soft-done` (`SoftDoneCnt`: `GXD keyDK` at `g4`, `gxd_finStages`, so
no defined register is a key and none is a register of the residual need) and `RG` there (`SoftDoneSt`). -/
structure DFStages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) : Prop where
  softTry : ∀ (nex : NextL S) (g1 : GenSf Map) nedF g2 u g3 pre o s rest g g' (x : Unit),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2) →
    coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    tapS g3.soft = pre ++ (o, s) :: rest →
    (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) →
    (softEmit o s : CM Map Unit) g = some (x, g') → SoftTries s g →
    SoftInv nex.th.there ((o, s) :: rest) g →
    (¬ SoftK1 s g → SoftInv nex.th.there rest g') ∧ (SoftK1 s g → SoftK1Facts nex.th.there o s rest g g')

/-- A register defined modulo `unproxy` is the image of one defined in the blocks as they are. -/
theorem defd_unpM_back {g : Comp.Gen Map} {r : Nat} (h : Defd (unpM g) r) :
    ∃ y, unproxy g.cond y = r ∧ Defd g.blocks y := by
  obtain ⟨⟨o, i⟩, hd⟩ := h
  cases i with
  | none =>
    obtain ⟨b, hb, hr⟩ := hd
    rw [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, List.mem_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, rfl, ⟨(o, Option.none), b0, hb0, hy⟩⟩
  | some i =>
    obtain ⟨b, op, hb, hop, hr⟩ := hd
    rw [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, List.getElem?_map, Option.map_eq_some_iff] at hop
    obtain ⟨op0, hop0, rfl⟩ := hop
    rw [dst_ren, Option.map_eq_some_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, rfl, ⟨(o, some i), b0, op0, hb0, hop0, hy⟩⟩

end Fin

#check @defd_unpM_back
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
#check @PesStart
#check @PesOpen
#check @SoftInv
#check @SoftReg
#check @SoftSese
#check @SoftReg.of_fin
#check @softReg_fin_iff
#check @SoftSese.transfer
#check @SoftGaps
#check @softDfn
#check @SoftK1
#check @SoftK1Facts
#check @mem_softCalls_map
#check @SoftTries
#check @needOrdAllocRegs_blocks
#check @defFirst_of_noDefLive
#check @DFPes
#check @post
#check @Post
#check @post_exists
#check @vCels
#check @vImms
#check @vOpsL
#check @softCalls
#check @opsRF_nodef
#check @defsOf_nodef
#check @vCels_nodef
#check @opsRF_vCels
#check @mem_defsOf_vImms
#check @not_opsRF_vImms
#check @opsRF_vOpsL
#check @mem_defsOf_vOpsL
#check @liveK_sim
#check @mem_softCalls
#check @pre_post

end Raw
end SkaModel
end Formalization
