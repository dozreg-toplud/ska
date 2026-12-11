import lemmas.Run.RunOps
import lemmas.Run.RunNext

/-! # The shape of the code that a call leaves (track RN1, 2026-12-11)

(RUN) says what the code of a call computes.  The threading of `+sect` (`RunThread.lean`) needs more of the two
branches of a `%6`: WHERE the blocks of a branch lie and WHEN a register is written.  A move from a register that
was never written is stuck in the interpreter of the model, and the equation of (RUN) does not carry that.  The
clauses here are static: sets of blocks closed under jumps, no runs.  Each was executed on the corpus at every
call of `$` before it was stated (report, section 4.13 items 7 and 9).

1. `Loc`: a step changes the code locally: new blocks, and the old blocks of a set `Ent`; where the changed blocks
   jump, which registers they name, which proxies change.  `Loc.trans`: steps compose.
2. `Prox`: no register that a block defines or passes is a proxy.  `StatOK`: what the static clauses assume of
   a state and keep.
3. `DefTo`: a register is defined on every way from a block to the blocks where the ways end.  `defTo_step`: what
   a block step makes of it (`blockStep_present`: a block step writes its parameters, its destinations and the
   registers of its requests, and what holds something keeps holding something).  `DefTo.unp` (the open code),
   `DefTo.congr_on` (another code with the same blocks where the ways go).
4. `Seg`, `StructP`, `Struct`: what a step, and a call of `$`, hands back beside `PostN`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. A local change of the code -/

/-- Every register that a raw block names. -/
def blobRegs (b : Blob) : List Nat := b.par ++ (b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)

/-- **A step that changes the code locally**, from `ga` to `gb`.  An old block outside `Ent` is the same raw
block.  A new block or a block of `Ent` jumps to new blocks or to blocks of `T`, and names new registers or
registers of `G`.  A proxy below `re-gen` of `ga` that is not in `K` is as before, and no proxy is made below.
The tag of an old label is as before (also when it has none). -/
structure Loc (ga gb : Gen TM) (Ent K T G : Nat → Prop) : Prop where
  bo_le : ga.bo ≤ gb.bo
  re_le : ga.re ≤ gb.re
  id_le : ga.id ≤ gb.id
  tags : ∀ x, x < ga.bo → HoonMap.get gb.tags x = HoonMap.get ga.tags x
  raw : ∀ x, x < ga.bo → ¬ Ent x → HoonMap.get gb.blocks x = HoonMap.get ga.blocks x
  edge : ∀ x b, HoonMap.get gb.blocks x = some b → (ga.bo ≤ x ∨ Ent x) → ∀ t ∈ finTargets b.fin, ga.bo ≤ t ∨ T t
  names : ∀ x b, HoonMap.get gb.blocks x = some b → (ga.bo ≤ x ∨ Ent x) → ∀ r ∈ blobRegs b, ga.re ≤ r ∨ G r
  cond : ∀ k, k < ga.re → ¬ K k → HoonMap.get gb.cond k = HoonMap.get ga.cond k

/-- **Local steps compose**: the second may change what the first made, and what the first may change. -/
theorem Loc.trans {ga gb gc : Gen TM} {Ent K T G Ent' K' T' G' : Nat → Prop} (h1 : Loc ga gb Ent K T G)
    (h2 : Loc gb gc Ent' K' T' G') (hE : ∀ x, Ent' x → ga.bo ≤ x ∨ Ent x) (hK : ∀ k, K' k → ga.re ≤ k ∨ K k)
    (hT : ∀ t, T' t → ga.bo ≤ t ∨ T t) (hG : ∀ r, G' r → ga.re ≤ r ∨ G r) : Loc ga gc Ent K T G where
  bo_le := Nat.le_trans h1.bo_le h2.bo_le
  re_le := Nat.le_trans h1.re_le h2.re_le
  id_le := Nat.le_trans h1.id_le h2.id_le
  tags := fun x hx => by rw [h2.tags x (Nat.lt_of_lt_of_le hx h1.bo_le), h1.tags x hx]
  raw := fun x hx hE' => by
    rw [h2.raw x (Nat.lt_of_lt_of_le hx h1.bo_le) (fun h => by
      rcases hE x h with h | h
      · omega
      · exact hE' h), h1.raw x hx hE']
  edge := fun x b hb hx t ht => by
    by_cases h : gb.bo ≤ x ∨ Ent' x
    · rcases h2.edge x b hb h t ht with h | h
      · left; have := h1.bo_le; omega
      · exact hT t h
    · have hlt : x < gb.bo := Nat.lt_of_not_le (fun h' => h (Or.inl h'))
      rw [h2.raw x hlt (fun h' => h (Or.inr h'))] at hb
      exact h1.edge x b hb hx t ht
  names := fun x b hb hx r hr => by
    by_cases h : gb.bo ≤ x ∨ Ent' x
    · rcases h2.names x b hb h r hr with h | h
      · left; have := h1.re_le; omega
      · exact hG r h
    · have hlt : x < gb.bo := Nat.lt_of_not_le (fun h' => h (Or.inl h'))
      rw [h2.raw x hlt (fun h' => h (Or.inr h'))] at hb
      exact h1.names x b hb hx r hr
  cond := fun k hk hK' => by
    rw [h2.cond k (Nat.lt_of_lt_of_le hk h1.re_le) (fun h => by
      rcases hK k h with h | h
      · omega
      · exact hK' h), h1.cond k hk hK']

/-- More proxies may change, more targets and more registers are allowed. -/
theorem Loc.mono {ga gb : Gen TM} {Ent K T G K' T' G' : Nat → Prop} (h : Loc ga gb Ent K T G)
    (hK : ∀ k, K k → K' k) (hT : ∀ t, T t → T' t) (hG : ∀ r, G r → G' r) : Loc ga gb Ent K' T' G' where
  bo_le := h.bo_le
  re_le := h.re_le
  id_le := h.id_le
  tags := h.tags
  raw := h.raw
  edge := fun x b hb hx t ht => (h.edge x b hb hx t ht).imp_right (hT t)
  names := fun x b hb hx r hr => (h.names x b hb hx r hr).imp_right (hG r)
  cond := fun k hk hK' => h.cond k hk (fun hk' => hK' (hK k hk'))

/-- A step that leaves the blocks and the proxies. -/
theorem Loc.same {ga gb : Gen TM} (hlab : ∀ x b, HoonMap.get ga.blocks x = some b → x < ga.bo)
    (hbo : ga.bo ≤ gb.bo) (hre : ga.re ≤ gb.re) (hid : ga.id ≤ gb.id)
    (htg : ∀ x, x < ga.bo → HoonMap.get gb.tags x = HoonMap.get ga.tags x) (hbl : gb.blocks = ga.blocks)
    (hco : gb.cond = ga.cond) (K T G : Nat → Prop) : Loc ga gb (fun _ => False) K T G where
  bo_le := hbo
  re_le := hre
  id_le := hid
  tags := htg
  raw := fun x _ _ => by rw [hbl]
  edge := fun x b hb hx t _ => by
    rw [hbl] at hb
    have := hlab x b hb
    rcases hx with hx | hx
    · omega
    · exact hx.elim
  names := fun x b hb hx r _ => by
    rw [hbl] at hb
    have := hlab x b hb
    rcases hx with hx | hx
    · omega
    · exact hx.elim
  cond := fun k _ _ => by rw [hco]

/-- A new block at `bo-gen`. -/
theorem Loc.emit {ga : Gen TM} (hlab : ∀ x b, HoonMap.get ga.blocks x = some b → x < ga.bo) (b : Blob)
    (K : Nat → Prop) {T G : Nat → Prop} (hT : ∀ t ∈ finTargets b.fin, ga.bo ≤ t ∨ T t)
    (hG : ∀ r ∈ blobRegs b, ga.re ≤ r ∨ G r) :
    Loc ga { ga with bo := ga.bo + 1, blocks := HoonMap.put ga.blocks ga.bo b } (fun _ => False) K T G where
  bo_le := Nat.le_succ _
  re_le := Nat.le_refl _
  id_le := Nat.le_refl _
  tags := fun _ _ => rfl
  raw := fun x hx _ => by
    show HoonMap.get (HoonMap.put ga.blocks ga.bo b) x = _
    rw [HoonMap.get_put, if_neg (by omega)]
  edge := fun x b' hb hx t ht => by
    have hb' : HoonMap.get (HoonMap.put ga.blocks ga.bo b) x = some b' := hb
    rw [HoonMap.get_put] at hb'
    split at hb'
    · cases hb'; exact hT t ht
    · have := hlab x b' hb'
      rcases hx with hx | hx
      · omega
      · exact hx.elim
  names := fun x b' hb hx r hr => by
    have hb' : HoonMap.get (HoonMap.put ga.blocks ga.bo b) x = some b' := hb
    rw [HoonMap.get_put] at hb'
    split at hb'
    · cases hb'; exact hG r hr
    · have := hlab x b' hb'
      rcases hx with hx | hx
      · omega
      · exact hx.elim
  cond := fun _ _ _ => rfl

/-! ## 2. No register defined or passed is a proxy -/

/-- No parameter, no destination of an op and no argument of a jump of a block is a key of `cond`. -/
def Prox (g : Gen TM) : Prop :=
  ∀ x b, HoonMap.get g.blocks x = some b →
    ∀ r ∈ Opt.blockDefs b ++ (Opt.getJmps b.fin).flatMap Opt.jmpRegs, HoonMap.get g.cond r = none

/-- **What the static clauses assume of a state and keep.**  `Prox`; no `def` of a proxy is a proxy (a read
through the proxies is one step); every label with a tag is below `bo-gen`; every id in the tag of a block or of
a proxy is below `id-gen`. -/
structure StatOK (g : Gen TM) : Prop where
  prox : Prox g
  prox2 : ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get g.cond e.1 = none
  taglab : ∀ o t, HoonMap.get g.tags o = some t → o < g.bo
  tagb : ∀ o t, HoonMap.get g.tags o = some t → ∀ i ∈ t, i < g.id
  tagc : ∀ k e, HoonMap.get g.cond k = some e → ∀ i ∈ e.2, i < g.id

/-- No block defines the register `d`. -/
def Undef (g : Gen TM) (d : Nat) : Prop := ∀ x b, HoonMap.get g.blocks x = some b → d ∉ Opt.blockDefs b

/-! ## 3. A register defined on every way -/

/-- **On every way from the block `x` to a block of `Stop`, the register `d` is defined**: by a parameter or an
op of a block on the way, or by a request at it (`R x d`: a request at `x` names `d`).  A way ends at a block of
`Stop`, where `d` must be defined at the latest. -/
inductive DefTo (bl : TM Blob) (R : Nat → Nat → Prop) (Stop : Nat → Prop) (d : Nat) : Nat → Prop
  | here {x : Nat} {b : Blob} : HoonMap.get bl x = some b → (d ∈ Opt.blockDefs b ∨ R x d) → DefTo bl R Stop d x
  | step {x : Nat} {b : Blob} : HoonMap.get bl x = some b → ¬ Stop x →
      (∀ t ∈ finTargets b.fin, DefTo bl R Stop d t) → DefTo bl R Stop d x

/-- Induction over a code without cycles: what holds of a block when it holds of every block it jumps to holds of
every block. -/
theorem rank_ind {bl : TM Blob} {rank : Nat → Nat}
    (hrank : ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) (P : Nat → Prop)
    (h : ∀ x, (∀ b, HoonMap.get bl x = some b → ∀ t ∈ finTargets b.fin, P t) → P x) : ∀ x, P x := by
  have key : ∀ n x, rank x < n → P x := by
    intro n
    induction n with
    | zero => intro x hx; omega
    | succ n ih =>
      intro x hx
      exact h x (fun b hb t ht => ih t (by have := hrank x b hb t ht; omega))
  exact fun x => key (rank x + 1) x (Nat.lt_succ_self _)

theorem evalPassLoop_present : ∀ (args : List (Option Nat)) (par : List Nat) (m a : Regs),
    evalPassLoop args par m = some a →
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      ∀ p ∈ par, (HoonMap.get a p).isSome = true
  | [], par, m, a, h => by
    simp only [evalPassLoop] at h
    split at h
    · cases h
      rename_i hp
      exact ⟨fun _ hx => hx, fun p hp' => by rw [hp] at hp'; cases hp'⟩
    · cases h
  | _ :: _, [], _, _, h => by simp [evalPassLoop] at h
  | x :: args, p :: par, m, a, h => by
    have key : ∀ (m1 : Regs), (∀ y, (HoonMap.get m y).isSome = true → (HoonMap.get m1 y).isSome = true) →
        (HoonMap.get m1 p).isSome = true → evalPassLoop args par m1 = some a →
        (∀ y, (HoonMap.get m y).isSome = true → (HoonMap.get a y).isSome = true) ∧
          ∀ q ∈ p :: par, (HoonMap.get a q).isSome = true := by
      intro m1 h1 hp h'
      obtain ⟨i1, i2⟩ := evalPassLoop_present args par m1 a h'
      refine ⟨fun y hy => i1 y (h1 y hy), fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact i1 _ hp
      · exact i2 q hq
    simp only [evalPassLoop] at h
    cases x with
    | none =>
      simp only [Option.bind_some] at h
      refine key (poison p m) (fun y hy => ?_) ?_ h
      · unfold poison; rw [HoonMap.get_put]; split
        · rfl
        · exact hy
      · unfold poison; rw [HoonMap.get_put, if_pos rfl]; rfl
    | some r =>
      simp only [move] at h
      cases e : HoonMap.get m r with
      | none => rw [e] at h; cases h
      | some v =>
        rw [e] at h
        simp only [Option.map_some, Option.bind_some] at h
        refine key _ (fun y hy => ?_) ?_ h
        · rw [HoonMap.get_put]; split
          · rfl
          · exact hy
        · rw [HoonMap.get_put, if_pos rfl]; rfl

/-- The passing of arguments writes every parameter, and what holds something keeps holding something. -/
theorem evalPass_present {args : List (Option Nat)} {par : List Nat} {m a : Regs} (h : evalPass args par m = some a) :
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      ∀ p ∈ par, (HoonMap.get a p).isSome = true := by
  unfold evalPass at h
  split at h
  · exact evalPassLoop_present args par m a h
  · cases h

theorem fillNeed_present : ∀ (n : Need) (v : Noun) (m a : Regs), fillNeed n v m = some a →
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      ∀ r ∈ flattenNeed n, (HoonMap.get a r).isSome = true
  | Need.none, _, m, a, h => by cases h; exact ⟨fun _ hx => hx, fun r hr => by cases hr⟩
  | Need.this r, v, m, a, h => by
    cases h
    refine ⟨fun x hx => ?_, fun r' hr' => ?_⟩
    · rw [HoonMap.get_put]; split
      · rfl
      · exact hx
    · have e : r' = r := by simpa [flattenNeed] using hr'
      rw [e, HoonMap.get_put, if_pos rfl]; rfl
  | Need.pair p q, Noun.cell c d, m, a, h => by
    simp only [fillNeed] at h
    cases e1 : fillNeed p c m with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      obtain ⟨i1, i2⟩ := fillNeed_present p c m y e1
      obtain ⟨j1, j2⟩ := fillNeed_present q d y a h
      refine ⟨fun x hx => j1 x (i1 x hx), fun r hr => ?_⟩
      rcases List.mem_append.1 (by simpa [flattenNeed] using hr) with hr | hr
      · exact j1 r (i2 r hr)
      · exact j2 r hr
  | Need.pair _ _, Noun.atom _, _, _, h => by cases h
  | Need.both r hh t, Noun.cell c d, m, a, h => by
    simp only [fillNeed] at h
    cases e1 : fillNeed hh c (HoonMap.put m r (some (Noun.cell c d))) with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      obtain ⟨i1, i2⟩ := fillNeed_present hh c _ y e1
      obtain ⟨j1, j2⟩ := fillNeed_present t d y a h
      have hput : ∀ x, (HoonMap.get m x).isSome = true →
          (HoonMap.get (HoonMap.put m r (some (Noun.cell c d))) x).isSome = true := by
        intro x hx
        rw [HoonMap.get_put]; split
        · rfl
        · exact hx
      refine ⟨fun x hx => j1 x (i1 x (hput x hx)), fun r' hr' => ?_⟩
      have hr2 : r' = r ∨ r' ∈ flattenNeed hh ∨ r' ∈ flattenNeed t := by simpa [flattenNeed] using hr'
      rcases hr2 with rfl | hr2 | hr2
      · exact j1 _ (i1 _ (by rw [HoonMap.get_put, if_pos rfl]; rfl))
      · exact j1 _ (i2 _ hr2)
      · exact j2 _ hr2
  | Need.both _ _ _, Noun.atom _, _, _, h => by cases h

/-- Requests honoured write every register they name, and what holds something keeps holding something. -/
theorem fills_present : ∀ (l : List Req) (m a : Regs), fills m l = some a →
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      ∀ q ∈ l, ∀ r ∈ flattenNeed q.sur.ned, (HoonMap.get a r).isSome = true
  | [], m, a, h => by cases h; exact ⟨fun _ hx => hx, fun q hq => by cases hq⟩
  | q :: l, m, a, h => by
    rw [fills_cons] at h
    cases e1 : fillReq m q with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      obtain ⟨j1, j2⟩ := fills_present l y a h
      have hq : (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get y x).isSome = true) ∧
          ∀ r ∈ flattenNeed q.sur.ned, (HoonMap.get y r).isSome = true := by
        unfold fillReq at e1
        split at e1
        · exact fillNeed_present _ _ _ _ e1
        · cases e1
      refine ⟨fun x hx => j1 x (hq.1 x hx), fun q' hq' r hr => ?_⟩
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact j1 r (hq.2 r hr)
      · exact j2 q' hq' r hr

/-- **A block step that goes on has written the parameters of the block, the destinations of its ops and the
registers of the requests at it, and what held something holds something.** -/
theorem blockStep_present {O : Oracle σ} {scry : Noun} {b : Blob} {rqs : List Req} {st : σ} {m : Regs} {tr : Trace}
    {j : Jmp} {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : blockStep O scry b rqs st m tr j = some (.inr (st', m', tr', j'))) :
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get m' x).isSome = true) ∧
      (∀ d ∈ Opt.blockDefs b, (HoonMap.get m' d).isSome = true) ∧
      ∀ q ∈ rqs, ∀ r ∈ flattenNeed q.sur.ned, (HoonMap.get m' r).isSome = true := by
  unfold blockStep at h
  cases h1 : evalPass j.args b.par m with
  | none => rw [h1] at h; cases h
  | some m1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq m1 rqs with
    | none => rw [h2] at h; cases h
    | some m2 =>
      rw [h2] at h
      simp only [] at h
      cases h3 : runOps O scry st m2 tr b.body with
      | none => rw [h3] at h; cases h
      | some y =>
        obtain ⟨ton, rg, tr1, s1⟩ := y
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases ton with
        | zero p =>
          simp only [] at h
          have e3 := finStep_store h
          subst e3
          obtain ⟨a1, a2⟩ := evalPass_present h1
          obtain ⟨b1, b2⟩ := fills_present rqs m1 m2 h2
          obtain ⟨_, c2, c3⟩ := runOps_wrote _ _ _ _ _ _ _ _ h3
          refine ⟨fun x hx => c2 x (b1 x (a1 x hx)), fun d hd => ?_, fun q hq r hr => c2 r (b2 q hq r hr)⟩
          rcases List.mem_append.1 hd with hd | hd
          · exact c2 d (b1 d (a2 d hd))
          · exact c3 p rfl d hd
        | _ => cases h

/-- **What a block step makes of `DefTo`.**  A register that is written or will be defined on every way from the
block is, after a step of the block, written or will be defined on every way from the block jumped to; at a block
of `Stop` it is written. -/
theorem defTo_step {O : Oracle σ} {scry : Noun} {bl : TM Blob} {R : Nat → Nat → Prop} {Stop : Nat → Prop}
    {d x : Nat} {b : Blob} (hb : HoonMap.get bl x = some b) {rqs : List Req}
    (hR : R x d → ∃ q ∈ rqs, d ∈ flattenNeed q.sur.ned) {st : σ} {m : Regs} {tr : Trace} {j : Jmp} {st' : σ}
    {m' : Regs} {tr' : Trace} {j' : Jmp}
    (hI : (HoonMap.get m d).isSome = true ∨ DefTo bl R Stop d x)
    (h : blockStep O scry b rqs st m tr j = some (.inr (st', m', tr', j'))) :
    (HoonMap.get m' d).isSome = true ∨ (¬ Stop x ∧ DefTo bl R Stop d j'.there) := by
  obtain ⟨p1, p2, p3⟩ := blockStep_present h
  rcases hI with hI | hI
  · exact Or.inl (p1 d hI)
  · cases hI with
    | here hb' hd =>
      rw [hb] at hb'; cases hb'
      rcases hd with hd | hd
      · exact Or.inl (p2 d hd)
      · obtain ⟨q, hq, hdq⟩ := hR hd
        exact Or.inl (p3 q hq d hdq)
    | step hb' hs hn =>
      rw [hb] at hb'; cases hb'
      exact Or.inr ⟨hs, hn _ (blockStep_target h)⟩

theorem filterMap_dst_ren (u : Nat → Nat) : ∀ (l : List Pole),
    (l.map (renPole u)).filterMap Opt.aliasDst = (l.filterMap Opt.aliasDst).map u
  | [] => rfl
  | p :: l => by
    simp only [List.map_cons, List.filterMap_cons, aliasDst_renPole]
    cases Opt.aliasDst p with
    | none => exact filterMap_dst_ren u l
    | some d =>
      simp only [Option.map_some, List.map_cons]
      rw [filterMap_dst_ren u l]

/-- The registers that a renamed block defines. -/
theorem blockDefs_renBlob (u : Nat → Nat) (b : Blob) : Opt.blockDefs (renBlob u b) = (Opt.blockDefs b).map u := by
  simp only [Opt.blockDefs, renBlob, List.map_append, filterMap_dst_ren]

/-- A block that does not define a register keeps it. -/
theorem keeps_of_defs {x : Nat} {b : Blob} (h : x ∉ Opt.blockDefs b) : Keeps x b :=
  ⟨fun hp => h (List.mem_append_left _ hp), fun hd => h (List.mem_append_right _ hd)⟩

/-- `DefTo` of the raw blocks is `DefTo` of the open code, where no register defined is a proxy. -/
theorem DefTo.unp {g : Gen TM} (hp : Prox g) {R : Nat → Nat → Prop} {Stop : Nat → Prop} {d x : Nat}
    (h : DefTo g.blocks R Stop d x) : DefTo (unpM g) R Stop d x := by
  induction h with
  | @here x b hb hd =>
    refine DefTo.here (b := renBlob (unproxy g.cond) b) (by rw [get_unpM, hb]; rfl) ?_
    rcases hd with hd | hd
    · left
      rw [blockDefs_renBlob]
      refine List.mem_map.2 ⟨d, hd, ?_⟩
      unfold unproxy
      rw [hp x b hb d (List.mem_append_left _ hd)]
    · exact Or.inr hd
  | @step x b hb hs _ ih =>
    refine DefTo.step (b := renBlob (unproxy g.cond) b) (by rw [get_unpM, hb]; rfl) hs (fun t ht => ih t ?_)
    have ht' : t ∈ finTargets (renFin (unproxy g.cond) b.fin) := ht
    rwa [finTargets_renFin] at ht'

/-- `DefTo` in another code that has the same blocks on a set `C` that the ways do not leave. -/
theorem DefTo.congr_on {bl bl' : TM Blob} {R R' : Nat → Nat → Prop} {Stop : Nat → Prop} {d : Nat} (C : Nat → Prop)
    (hcl : ∀ y b, C y → HoonMap.get bl y = some b → ¬ Stop y → ∀ t ∈ finTargets b.fin, C t)
    (hbl : ∀ y b, C y → HoonMap.get bl y = some b → HoonMap.get bl' y = some b)
    (hR : ∀ y, C y → R y d → R' y d) {x : Nat} (h : DefTo bl R Stop d x) : C x → DefTo bl' R' Stop d x := by
  induction h with
  | @here x b hb hd =>
    intro hC
    exact DefTo.here (hbl x b hC hb) (hd.imp_right (hR x hC))
  | @step x b hb hs _ ih =>
    intro hC
    exact DefTo.step (hbl x b hC hb) hs (fun t ht => ih t ht (hcl x b hC hb hs t ht))

/-! ## 4. What a call hands back -/

/-- The block `x` holds an entry of a need of `ls`. -/
def EntOf (ls : List (Lazy LS)) (x : Nat) : Prop := ∃ l ∈ ls, ∃ q ∈ entries (A 0) l, q.o = x

/-- A register of a need of `ls`. -/
def RegOf (ls : List (Lazy LS)) (r : Nat) : Prop := ∃ l ∈ ls, r ∈ lazyRegs l

/-- A block that a block of `Ent` jumps to in the state `g`. -/
def OldT (g : Gen TM) (Ent : Nat → Prop) (t : Nat) : Prop :=
  ∃ e b, Ent e ∧ HoonMap.get g.blocks e = some b ∧ t ∈ finTargets b.fin

/-- A register that a block of `Ent` names in the state `g`. -/
def OldG (g : Gen TM) (Ent : Nat → Prop) (r : Nat) : Prop :=
  ∃ e b, Ent e ∧ HoonMap.get g.blocks e = some b ∧ r ∈ blobRegs b

/-- `d` is the `def` of a proxy that was made from `ga` to `gb` with a tag that does not end in `region`: a proxy
for a block outside the region of the call. -/
def OutDf (ga gb : Gen TM) (region : List Nat) (d : Nat) : Prop :=
  ∃ k tag, HoonMap.get gb.cond k = some (d, tag) ∧ HoonMap.get ga.cond k = none ∧ ¬ region <:+ tag

/-- A request of the need handed back, at the block `x`, names the register `d`. -/
def ReqAt (nex : NextL LS) (x d : Nat) : Prop :=
  ∃ q ∈ about (A 0) nex.th.there nex.laz, q.o = x ∧ d ∈ flattenNeed q.sur.ned

/-- A register of the sure part of a need of `ls`. -/
def SurOf (ls : List (Lazy LS)) (r : Nat) : Prop := ∃ l ∈ ls, r ∈ flattenNeed l.sure.ned

/-- **A segment of code**, a set `M` of new blocks: the code between the heads `Hd` and the targets `tgt`, under
the requests `R` (`R x d`: a request at the block `x` names the register `d`).

* `new`, `ex`: the blocks of `M` are new blocks.
* `hd`, `into`, `closed`: a head is in `M` or is a target; a block of `M` jumps into `M` or to a target; no other
  block jumps into `M`.
* `side`: a new block or entry block outside `M` jumps to a new block or to a block that an entry block jumped to
  before (never straight to a target).
* `prox`, `tags`: a proxy named in `M` was made by the step with a tag that ends in the region; the tag of a block
  of `M` ends in the region.
* For a register `d` of `O` (the registers to account for: the `def`s of proxies made for blocks outside the
  region, the registers of the sure part of the goal's need): `dfm` it is defined on every way from a head to the
  targets; `n2` only blocks of `M` define it; `oreq` a request that names it is at a block of `M` or at a head. -/
structure Seg (ga gb : Gen TM) (Ent tgt : Nat → Prop) (region : List Nat) (Hd : Nat → Prop)
    (R : Nat → Nat → Prop) (O M : Nat → Prop) : Prop where
  new : ∀ x, M x → ga.bo ≤ x ∧ x < gb.bo
  ex : ∀ x, M x → (HoonMap.get gb.blocks x).isSome = true
  hd : ∀ h, Hd h → M h ∨ tgt h
  into : ∀ x b, M x → HoonMap.get gb.blocks x = some b → ∀ t ∈ finTargets b.fin, M t ∨ tgt t
  closed : ∀ x b, ¬ M x → HoonMap.get gb.blocks x = some b → ∀ t ∈ finTargets b.fin, ¬ M t
  side : ∀ x b, ¬ M x → (ga.bo ≤ x ∨ Ent x) → HoonMap.get gb.blocks x = some b →
    ∀ t ∈ finTargets b.fin, ga.bo ≤ t ∨ OldT ga Ent t
  prox : ∀ x b, M x → HoonMap.get gb.blocks x = some b → ∀ k ∈ blobRegs b, ∀ e,
    HoonMap.get gb.cond k = some e → HoonMap.get ga.cond k = none ∧ region <:+ e.2
  tags : ∀ x t, M x → HoonMap.get gb.tags x = some t → region <:+ t
  dfm : ∀ d, O d → ∀ h, Hd h → DefTo gb.blocks R tgt d h
  n2 : ∀ d, O d → ∀ x b, HoonMap.get gb.blocks x = some b → d ∈ Opt.blockDefs b → M x
  oreq : ∀ d, O d → ∀ x, R x d → M x ∨ Hd x

/-- **The shape of the code that a step leaves**, from `ga` to `gb`: `Ent` the old blocks it may change, `Reg` the
old registers its blocks may name, `Sur` the old registers that may be the `def` of a proxy it makes.

* `loc`: the step changes new blocks and blocks of `Ent` only; these jump to new blocks, to a target or to a
  block that a block of `Ent` jumped to before, and name new registers, registers of `Reg` and registers that a
  block of `Ent` named before; no old proxy changes; no old tag changes.
* `cdef`: the `def` of a new proxy is a new register or a register of `Sur`.
* `ctag`: the tag of a new proxy ends in the region or is the tag of a block of `Ent` before.
* `dfr`: the frame of definitions: an old register outside `Reg` that a block defines after was defined before by
  the block at the same label or by a block of `Ent` (`+fork` moves the code of an entry block to a new block; the
  same-label form alone failed in execution, report 4.15).  So the step defines new registers and registers of
  `Reg` only.
* `spine`: the code between the heads and the targets (`Seg`). -/
structure StructP (ga gb : Gen TM) (Ent Reg Sur tgt : Nat → Prop) (region : List Nat) (Hd : Nat → Prop)
    (R : Nat → Nat → Prop) (O : Nat → Prop) : Prop where
  loc : Loc ga gb Ent (fun _ => False) (fun t => tgt t ∨ OldT ga Ent t) (fun r => Reg r ∨ OldG ga Ent r)
  cdef : ∀ k e, HoonMap.get gb.cond k = some e → HoonMap.get ga.cond k = none → ga.re ≤ e.1 ∨ Sur e.1
  ctag : ∀ k e, HoonMap.get gb.cond k = some e → HoonMap.get ga.cond k = none →
    region <:+ e.2 ∨ ∃ x, Ent x ∧ HoonMap.get ga.tags x = some e.2
  dfr : ∀ x b, HoonMap.get gb.blocks x = some b → ∀ d ∈ Opt.blockDefs b, d < ga.re → ¬ Reg d →
    ∃ x0 b0, (x0 = x ∨ Ent x0) ∧ HoonMap.get ga.blocks x0 = some b0 ∧ d ∈ Opt.blockDefs b0
  spine : ∃ M, Seg ga gb Ent tgt region Hd R O M

/-- **What a call of `$` hands back about the shape of its code**, from `ga` to `gb` toward a goal with the needs
`ls` and the targets `tgt`, in the region `region`, with `nex`: `StructP` for the blocks of the entries of the
goal's need, its registers, the head `then.nex` and the requests of the need handed back; the registers to
account for are the `def`s of the proxies made for blocks outside the region and the registers of the sure part
of the goal's need. -/
abbrev Struct (ga gb : Gen TM) (ls : List (Lazy LS)) (tgt : Nat → Prop) (region : List Nat) (nex : NextL LS) :
    Prop :=
  StructP ga gb (EntOf ls) (RegOf ls) (SurOf ls) tgt region (· = nex.th.there) (ReqAt nex)
    (fun d => OutDf ga gb region d ∨ SurOf ls d)

end Formalization.SkaModel.RunSpec
