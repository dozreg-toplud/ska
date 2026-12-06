import lemmas.Ska.OptAliasStatic

/-!
# `KidGate`: the blocks that read a register defined nowhere, and why `+alias` drops them (track O23)

Track X17 (`checks/Ska/KidGateCheck.lean`, the Bool `kidGate`) found the fact of the generator's code
that makes the walk of `+alias` drop every block that reads a register defined nowhere: such a block
`B` is a `+fork` kid with one predecessor `q`, whose test of `s` has `B` on one side only, and either
DIRECT (`q` lies BEHIND the side `s = v` of a test of `s` that dominates it) or COPY (`s` is a `+sect`
join copy, every value edge into the join passes a register behind its side `v`, and every `~` edge
leaves a block behind the side of ONE guard conditional that `q` is gated against).  Here, as Props
over the block map:

* **`Dom bl L q`**: every path of blocks from `0` to `q` passes `L`;
* **`TestSide all s v L f`**: the end `f` tests `s` (`%brn` / `%brz`) and has `L` on its side `s = v`
  only (`all = false`: only the sides where `+alias` refines, not the second side of a `%brz`);
* **`Behind bl q s v`** (the PATH form of X17's `behind`): some `L` dominating `q` has one reachable
  predecessor `X`, whose end has `L` on its refining side `s = v`;
* **`KidDirect`**, **`KidCopy`**, **`KidGate n bl`**: every reachable block that reads a register
  that is not defined and not below `n` (`BadAt`) is DIRECT or COPY.

**DIRECT is proved** (`kidDirect_dropped`): on a block map with `DInvS` and `TopoInvR`, for any `pick`
that picks a member, the walk of `+alias` reaches a DIRECT kid with an empty `rev.gen` (so it drops
it).  The walk invariant **`KInv`** (`kinv_walk`) carries, for the one `(L, X, s, v)`: every walked
jumping block that `L` dominates and the walk kept knows that `old s` holds the immediate `v`, its new
end tests no register named `old s`, and a test of `s` there has been folded to its side `v`; and the
start of `L` after `X` (when `X` still jumps to `L`) refines `old s` to `v`.  The rules used: the
refinement after an undecided `%brn` / `%brz` (R1, `kg_start_ref`), the meet keeps an equal
`has-imm` (R2, `kg_start_imm`), a decided test folds and a block whose predecessors are all dropped is
dropped (R4, `kg_fin_cut`, `SInv.live`); the renaming `old` is fixed at `s` after `X`
(`kg_read_stable`), and no parameter or op of a later jumping block writes the name `old s`
(`awi_par_notDefW`, `awi_dst_notDefW`, the name being in `DefW` by `SInv.ends`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The Prop -/

/-- **`L` dominates `q`**: every path of blocks from `0` to `q` passes `L`. -/
def Dom (bl : Map Blob) (L q : Nat) : Prop := ∀ p, BPath bl (q :: p) → L ∈ q :: p

/-- **`X` is the only reachable predecessor of `L`.** -/
def OnlyPred (bl : Map Blob) (L X : Nat) : Prop :=
  ∀ p b j, Reach bl p → HoonMap.get bl p = some b → j ∈ getJmps b.fin → j.there = L → p = X

/-- **The end `f` tests `s` and has `L` on its side `s = v` only** (the other target is another
block).  `all = false` admits only the sides where `+alias` refines (8443-8466): both sides of a
`%brn`, the first side of a `%brz`. -/
def TestSide (all : Bool) (s v L : Nat) : Termin → Prop
  | Termin.brn s' z o => s' = s ∧ ((v = 0 ∧ z.there = L ∧ o.there ≠ L) ∨ (v = 1 ∧ o.there = L ∧ z.there ≠ L))
  | Termin.brz s' z o => s' = s ∧
      ((v = 0 ∧ z.there = L ∧ o.there ≠ L) ∨ (all = true ∧ v = 1 ∧ o.there = L ∧ z.there ≠ L))
  | _ => False

/-- **`q` lies behind the side `s = v`** (X17's `behind`, as a path fact): some `L` that dominates `q`
has one reachable predecessor `X`, whose end has `L` on its refining side `s = v`. -/
def Behind (bl : Map Blob) (q s v : Nat) : Prop :=
  ∃ L X bX, Dom bl L q ∧ OnlyPred bl L X ∧ Reach bl X ∧ HoonMap.get bl X = some bX ∧
    TestSide false s v L bX.fin

/-- **DIRECT**: `B` has one reachable predecessor `q`, whose end tests `s` with `B` on its side
`s = 1 - v` only, and `q` lies behind the side `s = v`. -/
def KidDirect (bl : Map Blob) (B : Nat) : Prop :=
  ∃ q bq s v, Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl B q ∧ TestSide true s (1 - v) B bq.fin ∧
    Behind bl q s v

/-- An edge into `J` from the reachable block `E`, passing `a` at the parameter position `k` (`~` for
a missing argument too, as X17's `insAt`). -/
def EdgeIn (bl : Map Blob) (J k E : Nat) (a : Option Nat) : Prop :=
  ∃ bE j, Reach bl E ∧ HoonMap.get bl E = some bE ∧ j ∈ getJmps bE.fin ∧ j.there = J ∧ (j.args[k]?).join = a

/-- **The GUARD at `q`** of the `~` edges `sig` into `J`: `q` lies behind the side `c = w` of a test of
one register `c` at a block `X` that `J` dominates, while every block of `sig` lies behind the side
`c = 1 - w`. -/
def Guard (bl : Map Blob) (q J : Nat) (sig : Nat → Prop) : Prop :=
  ∃ L X bX c w, Dom bl L q ∧ OnlyPred bl L X ∧ Reach bl X ∧ Dom bl J X ∧ HoonMap.get bl X = some bX ∧
    TestSide true c w L bX.fin ∧ ∀ E, sig E → Behind bl E c (1 - w)

/-- **COPY**: as DIRECT at `q`, but `s` is the parameter `k` of a join `J` that dominates `q`: every
edge into `J` that passes a register `u` there leaves a block behind the side `u = v`, and the `~`
edges, if any, are guarded. -/
def KidCopy (bl : Map Blob) (B : Nat) : Prop :=
  ∃ q bq s v J bJ k, Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl B q ∧
    TestSide true s (1 - v) B bq.fin ∧ Dom bl J q ∧ HoonMap.get bl J = some bJ ∧ bJ.par[k]? = some s ∧
    (∀ E u, EdgeIn bl J k E (some u) → Behind bl E u v) ∧
    ((∀ E, ¬ EdgeIn bl J k E none) ∨ Guard bl q J (fun E => EdgeIn bl J k E none))

/-- **`B` reads a register that is not defined and not below `n`.** -/
def BadAt (n : Nat) (bl : Map Blob) (B : Nat) : Prop :=
  ∃ b i r, HoonMap.get bl B = some b ∧ ReadAt b i r ∧ r ∉ allDefs bl ∧ ¬ r < n

/-- **`KidGate`** (X17's `kidGate`): every reachable block that reads a register that is not defined
and not below `n` is a DIRECT or a COPY kid. -/
def KidGate (n : Nat) (bl : Map Blob) : Prop :=
  ∀ B, Reach bl B → BadAt n bl B → KidDirect bl B ∨ KidCopy bl B

/-! ## `has-imm` through one block -/

/-- The immediate `+alias` knows of `c` (`none`: no facts at all). -/
abbrev immAt (loc : AInfo) (c : Nat) : Option (Option Noun) := (loc c).map InfoReg.hasImm

theorem kg_jab {m m' : AInfo} {k : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m')
    (hf : ∀ i, (f i).hasImm = i.hasImm) (c : Nat) : immAt m' c = immAt m c := by
  unfold jabA at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases e : c = k
  · subst e; simp [immAt, updA, hx, hf]
  · simp [immAt, updA, e]

theorem kg_jab_other {m m' : AInfo} {k c : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m')
    (hc : c ≠ k) : m' c = m c := by
  unfold jabA at h
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact as_upd_other _ _ hc

/-- **An op keeps `has-imm` of every register but its destination** (its `jab`s change other
fields). -/
theorem kg_op_imm {pick : List Nat → Nat} {st st2 : ABody} {op : Pole} {res : Option Pole}
    (h : aliasOp pick st op = some (res, st2)) (c : Nat) (hc : aliasDst op ≠ some c) :
    immAt st2.loc c = immAt st.loc c := by
  have upd : ∀ d y, aliasDst op = some d → immAt (updA st.loc d y) c = immAt st.loc c := fun d y hd => by
    have : c ≠ d := fun e => hc (by rw [hd, e])
    simp [immAt, updA, this]
  cases op
  case imm n d =>
    simp only [aliasOp] at h
    split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
    · rfl
    · exact upd d _ rfl
  case mov s d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
  case inc s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case con h0 t0 d =>
    simp only [aliasOp] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨l1, hl1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l2, hl2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl2 (fun _ => rfl) c).trans ((kg_jab hl1 (fun _ => rfl) c).trans (upd d _ rfl))
  case hed s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case tal s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case cel p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact kg_jab hl (fun _ => rfl) c
  case lob p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact kg_jab hl (fun _ => rfl) c
  case equ l r =>
    simp only [aliasOp] at h
    split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)
  case spy e p d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case nok u f d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case cal a v d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case caf a v d n =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case cam a v d k =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csl a s d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csf a s d n =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csm a s d k =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  all_goals (simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)

/-- **A body keeps `has-imm` of every register that none of its ops writes.** -/
theorem kg_body_imm {pick : List Nat → Nat} : ∀ (ops : List Pole) (st : ABody) (out : List Pole) (st' : ABody),
    aliasBody pick ops st = some (out, st') → ∀ c, c ∉ ops.filterMap aliasDst → immAt st'.loc c = immAt st.loc c
  | [], st, out, st', h, c, _ => by
    simp only [aliasBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | op :: l, st, out, st', h, c, hc => by
    simp only [aliasBody] at h
    obtain ⟨⟨res, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out2, st2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have hx1 : aliasDst op ≠ some c := fun e => hc (by simp [e])
    have hx2 : c ∉ l.filterMap aliasDst := fun hm => hc (by
      rw [List.filterMap_cons]; split
      · exact hm
      · exact List.mem_cons_of_mem _ hm)
    rw [kg_body_imm l st1 out2 st2 h2 c hx2, kg_op_imm h1 c hx1]

/-- **The parameter loop writes only the parameters.** -/
theorem kg_pars_other {g : AGen Map} : ∀ (ps : List Nat) (edges : List (Nat × List (Option Nat))) (loc loc' : AInfo),
    aliasPars g ps edges loc = some loc' → ∀ c, c ∉ ps → loc' c = loc c
  | [], _, loc, loc', h, c, _ => by simp only [aliasPars, Option.some.injEq] at h; rw [h]
  | x :: ps, edges, loc, loc', h, c, hc => by
    simp only [aliasPars] at h
    obtain ⟨ins, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [kg_pars_other ps _ _ loc' h c (fun m => hc (List.mem_cons_of_mem _ m))]
    exact as_upd_other _ _ (fun e => hc (e ▸ List.mem_cons_self))

/-! ## `has-imm` at the start of a block (R1, R2) -/

/-- **R2: the meet keeps an equal `has-imm`.** -/
theorem kg_join_imm {a b : AInfo} {c : Nat} {w : Option Noun} (ha : immAt a c = some w)
    (hb : immAt b c = some w) : immAt (joinInfoA a b) c = some w := by
  unfold immAt at *
  cases hx : a c with
  | none => rw [hx] at ha; cases ha
  | some x =>
    cases hy : b c with
    | none => rw [hy] at hb; cases hb
    | some y =>
      rw [hx] at ha; rw [hy] at hb
      simp only [Option.map_some, Option.some.injEq] at ha hb
      simp only [joinInfoA, hx, hy, Option.map_some, Option.some.injEq, joinRegE]
      split
      · exact ha
      · simp [joinReg, ha, hb]

theorem kg_fold_imm {g : AGen Map} {c : Nat} {w : Option Noun} : ∀ (t : List Nat) (acc res : AInfo),
    immAt acc c = some w → (∀ p ∈ t, ∀ i, g.info p = some i → immAt i c = some w) →
    t.foldlM (fun acc o1 => (g.info o1).map fun i1 => joinInfoA acc i1) acc = some res → immAt res c = some w
  | [], acc, res, ha, _, h => by
    simp only [List.foldlM_nil] at h
    cases h; exact ha
  | p :: t, acc, res, ha, hall, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i1, hi1, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact kg_fold_imm t _ res (kg_join_imm ha (hall p List.mem_cons_self i1 hi1))
      (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')) h

/-- **The start of a block keeps an equal `has-imm` of `c`** of all its listed predecessors, when the
new end of a single one tests another register (a refinement writes only the tested register). -/
theorem kg_start_imm {g : AGen Map} {o c : Nat} {w : Option Noun} {ps : List Nat} {info : AInfo}
    (h : aliasStart g o ps = some info) (hall : ∀ p ∈ ps, ∀ i, g.info p = some i → immAt i c = some w)
    (hfin : ∀ p ∈ ps, ∀ pb c' z o', HoonMap.get g.new p = some pb →
      (pb.fin = Termin.brn c' z o' ∨ pb.fin = Termin.brz c' z o') → c' ≠ c) :
    immAt info c = some w := by
  cases ps with
  | nil => simp [aliasStart] at h
  | cons p t =>
    simp only [aliasStart] at h
    obtain ⟨i0, hi0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨info0, hf, h⟩ := Option.bind_eq_some_iff.mp h
    have h0 : immAt info0 c = some w := kg_fold_imm t i0 info0 (hall p List.mem_cons_self i0 hi0)
      (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')) hf
    split at h
    · cases h; exact h0
    · obtain ⟨pb, hpb, h⟩ := Option.bind_eq_some_iff.mp h
      have hne : ∀ c' z o', (pb.fin = Termin.brn c' z o' ∨ pb.fin = Termin.brz c' z o') → c' ≠ c :=
        fun c' z o' e => hfin p List.mem_cons_self pb c' z o' hpb e
      split at h
      · rename_i s z o' hfe
        have hs : c ≠ s := fun e => hne s z o' (Or.inl hfe) e.symm
        split at h
        · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
        · split at h
          · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
          · split at h
            · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
            · cases h
      · rename_i s z o' hfe
        have hs : c ≠ s := fun e => hne s z o' (Or.inr hfe) e.symm
        split at h
        · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
        · split at h
          · obtain ⟨si, -, h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
            · cases h; exact h0
          · cases h; exact h0
      · rename_i s z o' hfe
        split at h
        · rw [← h0]; exact kg_jab h (fun _ => rfl) c
        · split at h
          · cases h; exact h0
          · cases h
      · cases h; exact h0


/-! ## The end of a block (R1, R4) -/

theorem kg_jab_set {m m' : AInfo} {k : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m') :
    ∃ i, m k = some i ∧ m' k = some (f i) := by
  unfold jabA at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, hx, by simp [updA]⟩

/-- **A test `aliasFin` leaves knows no immediate of its register.** -/
theorem kg_fin_test {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {rf : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some rf) {c' : Nat} {z o' : Jmp}
    (he : rf.1 = Termin.brn c' z o' ∨ rf.1 = Termin.brz c' z o') : immAt loc c' = some none := by
  cases fin with
  | brn s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isLoob <;> simp [hh, hl] at he <;> (obtain ⟨rfl, -⟩ := he; simp [immAt, hic, hh])
      | some w =>
        rcases w with (_ | _ | n) | ⟨a, b⟩ <;> simp [hh, aliasFold] at he
  | brz s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isCell <;> simp [hh, hl, aliasFold] at he
        obtain ⟨rfl, -⟩ := he; simp [immAt, hic, hh]
      | some w =>
        by_cases hw : w = Noun.atom 0 <;> simp [hh, hw, aliasFold] at he
  | clq s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases he with he | he <;> split at he <;> (try split at he) <;> simp [aliasFold] at he
  | eqq l r z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · split at h <;> (simp only [Option.some.injEq] at h; subst h; simp [aliasFold] at he)
  | hop t => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jmp a w => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jmf a w n => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jsp a s => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jsf a s n => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | don s => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | bom b => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | lti n s z0 o0 => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he

/-- **R4: a test of `s` whose register holds the immediate `v` is folded to its side `v`**: the new
end jumps nowhere on the side `1 - v`. -/
theorem kg_fin_cut {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {rf : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some rf) {s v B : Nat}
    (hT : TestSide true s (1 - v) B fin) (hi : immAt loc (old s) = some (some (Noun.atom v))) :
    ∀ j ∈ getJmps rf.1, j.there ≠ B := by
  obtain ⟨ic, hic, hh⟩ := Option.map_eq_some_iff.mp hi
  cases fin with
  | brn s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at h
    split at h
    · cases h
    · rw [hic] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [hh]
      rcases v with _ | _ | v <;> simp [aliasFold, getJmps] at hT ⊢ <;> omega
  | brz s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at h
    split at h
    · cases h
    · rw [hic] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [hh]
      rcases v with _ | v <;> simp [aliasFold, getJmps] at hT ⊢ <;> omega
  | _ => exact hT.elim

/-- **R1 after `X`**: when the new end of `X` (from `aliasFin` on an end with `L` on its refining side
`s = v`) still jumps to `L`, the start of `L` from `X` alone gives `old s` the immediate `v`: the
refinement of an undecided test, or the facts of a test folded to `L`. -/
theorem kg_start_ref {g : AGen Map} {X L s v : Nat} {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat}
    {f : Bool} {fin : Termin} {rf : Termin × (Nat → List Nat) × Bool} {pb : Blob} {info : AInfo}
    (hf : aliasFin old loc rev f X fin = some rf) (hT : TestSide false s v L fin)
    (hi : g.info X = some loc) (hn : HoonMap.get g.new X = some pb) (hpf : pb.fin = rf.1)
    (hj : ∃ j ∈ getJmps rf.1, j.there = L) (h : aliasStart g L [X] = some info) :
    immAt info (old s) = some (some (Noun.atom v)) := by
  simp only [aliasStart, hi, hn, List.foldlM_nil, Option.pure_def, Option.bind_some, ne_eq,
    not_true_eq_false, if_false, hpf] at h
  have set0 : ∀ w, jabA loc (old s) (fun i => { i with hasImm := some w }) = some info →
      immAt info (old s) = some (some w) := fun w hj => by
    obtain ⟨i, -, e⟩ := kg_jab_set hj
    simp [immAt, e]
  cases fin with
  | brn s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at hf
    split at hf
    · cases hf
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp hf
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isLoob
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rcases hT with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
          · rw [if_neg (fun e => h2 e.1), if_pos ⟨h1, h2⟩] at h; exact set0 _ h
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rcases hT with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
          · rw [if_neg (fun e => h2 e.1), if_pos ⟨h1, h2⟩, hic] at h
            simp only [Option.bind_some, hl, if_true] at h
            exact set0 _ h
      | some w =>
        rcases w with (_ | _ | n) | ⟨a, b⟩
        · simp only [hh, aliasFold] at h hj; try dsimp only at h hj
          simp [getJmps] at hj
          cases h
          rcases hT with ⟨rfl, -, -⟩ | ⟨rfl, -, h2⟩
          · simp [immAt, hic, hh]
          · exact absurd hj h2
        · simp only [hh, aliasFold] at h hj; try dsimp only at h hj
          simp [getJmps] at hj
          cases h
          rcases hT with ⟨rfl, -, h2⟩ | ⟨rfl, -, -⟩
          · exact absurd hj h2
          · simp [immAt, hic, hh]
        · simp [hh, getJmps] at hj
        · simp [hh, getJmps] at hj
  | brz s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    have hT' : v = 0 ∧ z0.there = L ∧ o0.there ≠ L := by
      rcases hT with hT | ⟨e, -⟩
      · exact hT
      · cases e
    obtain ⟨rfl, h1, h2⟩ := hT'
    simp only [aliasFin] at hf
    split at hf
    · cases hf
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp hf
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isCell
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
        · simp [hh, hl, aliasFold, getJmps] at hj
          exact absurd hj h2
      | some w =>
        by_cases hw : w = Noun.atom 0
        · subst hw
          simp only [hh, aliasFold] at h; try dsimp only at h
          simp at h
          cases h
          simp [immAt, hic, hh]
        · simp [hh, hw, aliasFold, getJmps] at hj
          exact absurd hj h2
  | _ => exact hT.elim

/-! ## The shape of one step -/

theorem kg_block_drop {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (h0 : g.rev o = []) (ho : o ≠ 0) :
    g'.info = g.info ∧ g'.new = g.new ∧ g'.old = g.old := by
  unfold aliasBlock at h
  dsimp only at h
  rw [if_pos ⟨h0, ho⟩] at h
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

/-- **A kept step**, all its parts. -/
theorem kg_block {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (hk : ¬ (g.rev o = [] ∧ o ≠ 0)) :
    ∃ info imms b edges loc0 rb rf,
      (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)) = some info ∧
      HoonMap.get bl o = some b ∧ aliasPars g b.par edges info = some loc0 ∧
      aliasBody pick b.body { old := g.old, loc := loc0, imml := imms } = some rb ∧
      aliasFin rb.2.old rb.2.loc g.rev g.folded o b.fin = some rf ∧
      g'.old = rb.2.old ∧ g'.info o = some rb.2.loc ∧
      HoonMap.get g'.new o = some { par := b.par, body := rb.1, fin := rf.1 } := by
  unfold aliasBlock at h
  dsimp only at h
  rw [if_neg hk] at h
  obtain ⟨info, hinfo, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨edges, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨loc0, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rb, hrb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rf, hrf, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, hl, hrb, hrf, rfl, by simp [updA],
    by simp [HoonMap.get_put]⟩

theorem kg_start_one {g g' : AGen Map} {X L : Nat} (h1 : g'.info X = g.info X)
    (h2 : HoonMap.get g'.new X = HoonMap.get g.new X) : aliasStart g' L [X] = aliasStart g L [X] := by
  simp only [aliasStart, h1, h2, List.foldlM_nil]

/-! ## Paths -/

theorem kg_side_jmp {all : Bool} {s v L : Nat} {f : Termin} (h : TestSide all s v L f) :
    (∃ j ∈ getJmps f, j.there = L) ∧ s ∈ finRegs f := by
  cases f with
  | brn s' z o =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp [finRegs]⟩
    rcases h with ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact ⟨z, by simp [getJmps], e⟩
    · exact ⟨o, by simp [getJmps], e⟩
  | brz s' z o =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp [finRegs]⟩
    rcases h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · exact ⟨z, by simp [getJmps], e⟩
    · exact ⟨o, by simp [getJmps], e⟩
  | _ => exact h.elim

/-- A block that `L` dominates, other than `L`, has its predecessors dominated by `L`. -/
theorem kg_dom_pred {bl : Map Blob} {L o p : Nat} {b : Blob} {j : Jmp} (hL : Dom bl L o) (hne : L ≠ o)
    (hb : HoonMap.get bl p = some b) (hj : j ∈ getJmps b.fin) (he : j.there = o) : Dom bl L p := by
  intro π hπ
  have h := hL (p :: π) (he ▸ BPath.step hπ hb hj)
  rcases List.mem_cons.mp h with e | h
  · exact absurd e hne
  · exact h

/-- A walked reachable block dominated by `L` has `L` walked. -/
theorem kg_dom_pre {bl : Map Blob} {pre l : List Nat} (ht : TopoOK bl (pre ++ l)) {L p : Nat} (hp : p ∈ pre)
    (hR : Reach bl p) (hL : Dom bl L p) : L ∈ pre := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hR
  rcases List.mem_cons.mp (hL π hπ) with rfl | h
  · exact hp
  · exact awi_path_pre ht hπ hp L h

/-- A reachable predecessor of a walked block is walked. -/
theorem kg_pred_pre {bl : Map Blob} {pre l : List Nat} (ht : TopoOK bl (pre ++ l)) {L X : Nat} {bX : Blob}
    {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin) (he : j.there = L)
    (hL : L ∈ pre) : X ∈ pre := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hR
  exact awi_path_pre ht (he ▸ BPath.step hπ hb hj) hL X List.mem_cons_self

/-- The block after a non-empty walked part is not `0`. -/
theorem kg_ne_zero {bl : Map Blob} {pre l : List Nat} {o p : Nat} (ht : TopoOK bl (pre ++ o :: l)) (hp : p ∈ pre) :
    o ≠ 0 := by
  rintro rfl
  obtain ⟨hnd, h0, -⟩ := ht
  cases pre with
  | nil => cases hp
  | cons a t =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
    subst h0
    exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ List.mem_cons_self)

theorem kg_single {l : List Nat} {X : Nat} (h0 : l ≠ []) (hn : l.Nodup) (h : ∀ p ∈ l, p = X) : l = [X] := by
  cases l with
  | nil => exact absurd rfl h0
  | cons a t =>
    have ha := h a List.mem_cons_self
    subst ha
    cases t with
    | nil => rfl
    | cons b t' =>
      have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hb
      exact absurd List.mem_cons_self (List.nodup_cons.mp hn).1

/-! ## The register `s` read by `X`'s end -/

/-- **`s`, read by the end of the walked jumping block `X`**, has no definition or a definition that
counts in a walked jumping block (`DefFirst`: in `X` or on a path to it). -/
theorem kg_read_site {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) :
    s ∉ allDefs bl ∨ ∃ st, LiveDef bl s st ∧ st.1 ∈ pre ∧ ∃ b j, HoonMap.get bl st.1 = some b ∧ j ∈ getJmps b.fin := by
  by_cases hd : s ∈ allDefs bl
  · right
    obtain ⟨π, hπ⟩ := awi_reach_bpath hR
    rcases hS.2 X π bX hπ hb bX.body.length s (Or.inr ⟨rfl, hs⟩) hd with hd | hd | ⟨o', ho', b2, hb2, hd⟩
    · exact ⟨(X, none), awi_par_live hR hb hd, hX, bX, j, hb, hj⟩
    · rw [List.take_length] at hd
      obtain ⟨i, op, hi, he⟩ := bdef_idx hd
      exact ⟨(X, some i), awi_jump_live hR hb hj hi he, hX, bX, j, hb, hj⟩
    · have hR' := ssk_bpath_reach hπ o' (List.mem_cons_of_mem _ ho')
      have ho'pre := awi_path_pre ht hπ hX o' ho'
      obtain ⟨b3, j3, hb3, hj3⟩ := bdef_jumps hπ rfl o' ho'
      rw [hb2] at hb3; cases hb3
      rcases List.mem_append.mp hd with hd | hd
      · exact ⟨(o', none), awi_par_live hR' hb2 hd, ho'pre, b2, j3, hb2, hj3⟩
      · obtain ⟨i, op, hi, he⟩ := bdef_idx hd
        exact ⟨(o', some i), awi_jump_live hR' hb2 hj3 hi he, ho'pre, b2, j3, hb2, hj3⟩
  · exact Or.inl hd

/-- **No reachable block walked after `X` writes `s`** (`DefOnceB`; a dead fill would need every read
of `s` in its block). -/
theorem kg_read_later {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) :
    ∀ o ∈ l, Reach bl o → ∀ b', HoonMap.get bl o = some b' → s ∉ b'.body.filterMap aliasDst := by
  intro o ho hRo b' hb' hm
  have hdisj : ∀ a ∈ pre, a ≠ o := fun a ha e => (List.nodup_append.mp ht.1).2.2 a ha o ho e
  obtain ⟨k, op, hk, he⟩ := bdef_idx hm
  have hlive : LiveDef bl s (o, some k) := ⟨hRo, ⟨b', op, hb', hk, he⟩, fun i hi hdf => by
    obtain ⟨-, -, -, -, -, hrd⟩ := hdf
    exact hdisj X hX (hrd X bX bX.body.length hR hb (Or.inr ⟨rfl, hs⟩)).1⟩
  rcases kg_read_site hS ht hR hb hj hX hs with hd | ⟨st, hst, hsp, -⟩
  · exact hd (bdef_allDefs hb' (List.mem_append_right _ hm))
  · have e := hS.1 s _ _ hlive hst
    rw [← e] at hsp
    exact hdisj o hsp rfl

/-- **`s` is in `DoneW`** once `X` is walked. -/
theorem kg_doneW {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) : DoneW bl pre s := by
  refine ⟨?_, Or.inr ⟨X, bX, bX.body.length, hR, hb, Or.inr ⟨rfl, hs⟩⟩, fun o' i hdf => ?_⟩
  · rcases kg_read_site hS ht hR hb hj hX hs with hd | ⟨st, hst, hsp, hjs⟩
    · exact Or.inl hd
    · exact Or.inr ⟨st, hst, hsp, Or.inr hjs⟩
  · obtain ⟨b2, hb2, ⟨u, hu⟩, -, -, hrd⟩ := hdf
    have e := (hrd X bX bX.body.length hR hb (Or.inr ⟨rfl, hs⟩)).1
    subst e
    rw [hb] at hb2; cases hb2
    rw [hu] at hj; simp [getJmps] at hj


/-! ## The walk invariant below `L` -/

/-- **The walk invariant for one `(L, X, s, v)`** at the point `pre` with state `g`: a block with
facts or a new block was walked and kept (and is reachable); while `X` still jumps to `L`, the start
of `L` from `X` gives `old s` the immediate `v` (R1); and every walked jumping block `L` dominates
that the walk kept knows that immediate at `old s`, its new end tests no register named `old s`, and
its new end jumps to no side `1 - v` of a test of `s` (R4). -/
structure KInv (bl : Map Blob) (L X s v : Nat) (pre : List Nat) (g : AGen Map) : Prop where
  kept : ∀ t, ((g.info t).isSome ∨ (HoonMap.get g.new t).isSome) →
    t ∈ pre ∧ Reach bl t ∧ (g.info t).isSome ∧ (HoonMap.get g.new t).isSome
  xref : ∀ iX pbX, X ∈ pre → g.info X = some iX → HoonMap.get g.new X = some pbX →
    (∃ j ∈ getJmps pbX.fin, j.there = L) → ∀ info, aliasStart g L [X] = some info →
      immAt info (g.old s) = some (some (Noun.atom v))
  below : ∀ p i b j, p ∈ pre → Dom bl L p → g.info p = some i → HoonMap.get bl p = some b →
    j ∈ getJmps b.fin → immAt i (g.old s) = some (some (Noun.atom v)) ∧
      ∀ pb, HoonMap.get g.new p = some pb →
        (∀ c z o, (pb.fin = Termin.brn c z o ∨ pb.fin = Termin.brz c z o) → c ≠ g.old s) ∧
        ∀ B, TestSide true s (1 - v) B b.fin → ∀ j' ∈ getJmps pb.fin, j'.there ≠ B

theorem kinv_init {bl : Map Blob} {L X s v : Nat} (rev : Map (List Nat)) :
    KInv bl L X s v [] (aliasInit (Map := Map) rev) where
  kept := fun t h => by simp [aliasInit, HoonMap.get_empty] at h
  xref := fun _ _ h => absurd h List.not_mem_nil
  below := fun _ _ _ _ h => absurd h List.not_mem_nil

/-- **One block of the walk keeps `KInv`.** -/
theorem kinv_step {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br)
    {L X s v : Nat} {bX : Blob} (hLX : OnlyPred bl L X) (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hside : TestSide false s v L bX.fin) {pre l : List Nat} {o : Nat} {g g' : AGen Map}
    (ht : TopoOK bl (pre ++ o :: l)) (hI : SInv bl (pre ++ o :: l) pre g) (hK : KInv bl L X s v pre g)
    (h : aliasBlock pick nargs bl g o = some g') : KInv bl L X s v (pre ++ [o]) g' := by
  have hS : AliasSSAB bl := hD.2.1
  have hopre : o ∉ pre := fun h' => (List.nodup_append.mp ht.1).2.2 o h' o List.mem_cons_self rfl
  obtain ⟨⟨jL, hjL, heL⟩, hsX⟩ := kg_side_jmp hside
  have ht' : TopoOK bl ((pre ++ [o]) ++ l) := by simpa using ht
  have hstable : X ∈ pre → g'.old s = g.old s := fun hX =>
    awi_frame_step ht hI.rev h (fun hRo b hb => kg_read_later hS ht hRX hbX hjL hX hsX o List.mem_cons_self hRo b hb)
  have hXpre : ∀ p, p ∈ pre → Reach bl p → Dom bl L p → X ∈ pre := fun p hp hR hL =>
    kg_pred_pre ht hRX hbX hjL heL (kg_dom_pre ht hp hR hL)
  have mem1 : ∀ {x}, x ∈ pre → x ∈ pre ++ [o] := fun hx => List.mem_append_left _ hx
  have memo : ∀ {x}, x ∈ pre ++ [o] → x ≠ o → x ∈ pre := fun hx hne => by
    rcases List.mem_append.mp hx with h' | h'
    · exact h'
    · exact absurd (List.mem_singleton.mp h') hne
  by_cases hdrop : g.rev o = [] ∧ o ≠ 0
  · obtain ⟨hi, hn, hol⟩ := kg_block_drop h hdrop.1 hdrop.2
    refine ⟨fun t ht0 => ?_, fun iX pbX hX hiX hnX hj info hinfo => ?_, fun p i b j hp hL hip hb hj => ?_⟩
    · rw [hi, hn] at ht0 ⊢
      obtain ⟨a, b, c, d⟩ := hK.kept t ht0
      exact ⟨mem1 a, b, c, d⟩
    · rw [hi] at hiX; rw [hn] at hnX
      have hX' := (hK.kept X (Or.inl (by rw [hiX]; rfl))).1
      rw [hol]
      exact hK.xref iX pbX hX' hiX hnX hj info
        (by rw [← kg_start_one (g := g) (g' := g') (by rw [hi]) (by rw [hn])]; exact hinfo)
    · rw [hi] at hip
      have hp' := (hK.kept p (Or.inl (by rw [hip]; rfl))).1
      rw [hol, hn]
      exact hK.below p i b j hp' hL hip hb hj
  · obtain ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, hl, hrb, hrf, hold, hio, hno⟩ := kg_block h hdrop
    obtain ⟨-, hfr⟩ := awk_block h
    have hRo : Reach bl o := by
      rcases (arev_step ht hI.rev h).2 with ⟨h0, ho, -⟩ | ⟨hR, -⟩
      · exact absurd ⟨h0, ho⟩ hdrop
      · exact hR
    refine ⟨fun t ht0 => ?_, fun iX pbX hX hiX hnX hj info' hinfo' => ?_, fun p i b' j hp hL hip hb' hj => ?_⟩
    · by_cases e : t = o
      · rw [e]
        exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), hRo, by rw [hio]; rfl, by rw [hno]; rfl⟩
      · obtain ⟨e1, -, e3⟩ := hfr t e
        rw [e1, e3] at ht0 ⊢
        obtain ⟨a, b, c, d⟩ := hK.kept t ht0
        exact ⟨mem1 a, b, c, d⟩
    · by_cases e : X = o
      · rw [e] at hiX hnX hinfo'
        have hbo : HoonMap.get bl o = some bX := e ▸ hbX
        rw [hb] at hbo; cases hbo
        rw [hio] at hiX; cases hiX
        rw [hno] at hnX; cases hnX
        rw [hold]
        exact kg_start_ref hrf hside hio hno rfl hj hinfo'
      · obtain ⟨e1, -, e3⟩ := hfr X e
        have hX' : X ∈ pre := memo hX e
        rw [e1] at hiX; rw [e3] at hnX
        rw [hstable hX']
        exact hK.xref iX pbX hX' hiX hnX hj info' (by rw [← kg_start_one (g := g) (g' := g') e1 e3]; exact hinfo')
    · by_cases e : p = o
      · rw [e] at hip hb' hL ⊢
        rw [hio] at hip; cases hip
        rw [hb] at hb'; cases hb'
        obtain ⟨π, hπ⟩ := awi_reach_bpath hRo
        have hLo : L = o ∨ L ∈ pre := by
          rcases List.mem_cons.mp (hL π hπ) with h' | h'
          · exact Or.inl h'
          · have := awi_path_pre ht' hπ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) L h'
            by_cases e' : L = o
            · exact Or.inl e'
            · exact Or.inr (memo this e')
        have hX : X ∈ pre := by
          rcases hLo with hLo | hLp
          · exact awr_pre ht (ht.2.2.2.1 X hRX) hbX hjL (heL.trans hLo)
          · exact kg_pred_pre ht hRX hbX hjL heL hLp
        have hst : rb.2.old s = g.old s := by rw [← hold]; exact hstable hX
        have hdw : DefW bl pre (g.old s) := hI.glob s (kg_doneW hS ht hRX hbX hjL hX hsX)
        have hstart : immAt info (g.old s) = some (some (Noun.atom v)) := by
          have hne : g.rev o ≠ [] := fun h0 => hdrop ⟨h0, kg_ne_zero ht hX⟩
          rw [if_neg hne] at hinfo
          have hps : ∀ p ∈ g.rev o, p ∈ pre ∧ Reach bl p ∧
              ∃ bp jp, HoonMap.get bl p = some bp ∧ jp ∈ getJmps bp.fin ∧ jp.there = o := fun p hp => by
            obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound o p hp
            have hpp := awr_pre ht hpT hbp hjp hep
            exact ⟨hpp, hI.rev.reach o p hp hpp, bp, jp, hbp, hjp, hep⟩
          rcases hLo with hLo | hLp
          · have hrX : g.rev o = [X] := kg_single hne (hI.rev.nodup o) (fun p hp => by
              obtain ⟨-, hRp, bp, jp, hbp, hjp, hep⟩ := hps p hp
              exact hLX p bp jp hRp hbp hjp (hep.trans hLo.symm))
            rw [hrX] at hinfo
            obtain ⟨pbX, jx, hnX, hjx, hex⟩ := hI.live o X (by rw [hrX]; exact List.mem_singleton.mpr rfl) hX
            obtain ⟨-, -, hiX, -⟩ := hK.kept X (Or.inr (by rw [hnX]; rfl))
            obtain ⟨iX, hiX⟩ := Option.isSome_iff_exists.mp hiX
            exact hK.xref iX pbX hX hiX hnX ⟨jx, hjx, hex.trans hLo.symm⟩ info (by rw [hLo]; exact hinfo)
          · have hLne : L ≠ o := fun e => hopre (e ▸ hLp)
            refine kg_start_imm hinfo (fun p hp i hip => ?_) (fun p hp pb c' z o' hpb hf => ?_)
            · obtain ⟨hpp, hRp, bp, jp, hbp, hjp, hep⟩ := hps p hp
              exact (hK.below p i bp jp hpp (kg_dom_pred hL hLne hbp hjp hep) hip hbp hjp).1
            · obtain ⟨hpp, hRp, bp, jp, hbp, hjp, hep⟩ := hps p hp
              obtain ⟨-, -, hip, -⟩ := hK.kept p (Or.inr (by rw [hpb]; rfl))
              obtain ⟨i, hip⟩ := Option.isSome_iff_exists.mp hip
              exact ((hK.below p i bp jp hpp (kg_dom_pred hL hLne hbp hjp hep) hip hbp hjp).2 pb hpb).1 c' z o' hf
        have hpar : g.old s ∉ b.par := fun hm => awi_par_notDefW hS.1 hRo hb hm hopre hdw
        have hloc0 : immAt loc0 (g.old s) = some (some (Noun.atom v)) := by
          rw [← hstart]; unfold immAt; rw [kg_pars_other b.par edges info loc0 hl _ hpar]
        have hdst : g.old s ∉ b.body.filterMap aliasDst := fun hm => by
          obtain ⟨k, op, hk, he⟩ := bdef_idx hm
          refine (awi_dst_notDefW hS.1 hRo hb hk he (fun hdf => ?_) hopre).1 hdw
          obtain ⟨b2, hb2, ⟨u, hu⟩, -⟩ := hdf
          rw [hb] at hb2; cases hb2
          rw [hu] at hj; simp [getJmps] at hj
        have hloc : immAt rb.2.loc (g.old s) = some (some (Noun.atom v)) := by
          rw [kg_body_imm b.body _ rb.1 rb.2 (by rw [hrb]) _ hdst]; exact hloc0
        refine ⟨by rw [hold, hst]; exact hloc, fun pb hpb => ?_⟩
        rw [hno] at hpb; cases hpb
        refine ⟨fun c' z o' hf e => ?_, fun B hT j' hj' => ?_⟩
        · have h1 := kg_fin_test hrf hf
          rw [e, hold, hst, hloc] at h1
          simp at h1
        · exact kg_fin_cut hrf hT (by rw [hst]; exact hloc) j' hj'
      · obtain ⟨e1, -, e3⟩ := hfr p e
        have hp' : p ∈ pre := memo hp e
        rw [e1] at hip
        have hRp := (hK.kept p (Or.inl (by rw [hip]; rfl))).2.1
        rw [hstable (hXpre p hp' hRp hL), e3]
        exact hK.below p i b' j hp' hL hip hb' hj

/-- **`KInv` along the walk.** -/
theorem kinv_walk {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {L X s v : Nat} {bX : Blob} (hLX : OnlyPred bl L X)
    (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX) (hside : TestSide false s v L bX.fin) :
    ∀ (l pre r : List Nat) (g g' : AGen Map), TopoOK bl (pre ++ l ++ r) →
      SInv bl (pre ++ l ++ r) pre g → KInv bl L X s v pre g → aliasWalk pick nargs bl l g = some g' →
      KInv bl L X s v (pre ++ l) g'
  | [], pre, r, g, g', _, _, hK, h => by
    simp only [aliasWalk, Option.some.injEq] at h; subst h
    simpa using hK
  | o :: l, pre, r, g, g', ht, hI, hK, h => by
    simp only [aliasWalk] at h
    obtain ⟨g1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have ht0 : TopoOK bl (pre ++ o :: (l ++ r)) := by simpa using ht
    have hI0 : SInv bl (pre ++ o :: (l ++ r)) pre g := by simpa using hI
    have hI1 := sst_step hpick hD ht0 hI0 h1
    have hK1 := kinv_step hD hLX hRX hbX hside ht0 hI0 hK h1
    have ht' : TopoOK bl ((pre ++ [o]) ++ l ++ r) := by simpa using ht
    have hI1' : SInv bl ((pre ++ [o]) ++ l ++ r) (pre ++ [o]) g1 := by simpa using hI1
    have := kinv_walk hpick hD hLX hRX hbX hside l (pre ++ [o]) r g1 g' ht' hI1' hK1 h
    simpa using this

/-- **DIRECT: the walk of `+alias` drops a DIRECT kid**: on a block map with `DInvS` and `TopoInvR`,
for a `pick` that picks a member, the walk reaches a DIRECT kid `B` with an empty `rev.gen`, and
`B ≠ 0`, so `aliasBlock` drops it (`KeptBy` fails at `B`). -/
theorem kidDirect_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {B : Nat} (hK : KidDirect bl B) {pre l : List Nat} {g : AGen Map}
    (hto : topo = pre ++ B :: l) (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) :
    g.rev B = [] ∧ B ≠ 0 := by
  obtain ⟨q, bq, s, v, hRq, hbq, hOnly, hcut, L, X, bX, hdom, hLX, hRX, hbX, hside⟩ := hK
  subst hto
  have ht : TopoOK bl (pre ++ B :: l) := hT.1.1
  have hI : SInv bl (pre ++ B :: l) pre g := by
    have := sst_walk_part hpick hD pre [] (B :: l) _ g (by simpa using ht) (by simpa using sst_init (Map := Map) hT) hw
    simpa using this
  have hKI : KInv bl L X s v pre g := by
    have := kinv_walk hpick hD hLX hRX hbX hside pre [] (B :: l) _ g (by simpa using ht)
      (by simpa using sst_init (Map := Map) hT) (kinv_init rev) hw
    simpa using this
  obtain ⟨⟨jq, hjq, heq⟩, -⟩ := kg_side_jmp hcut
  have hq : q ∈ pre := awr_pre ht (ht.2.2.2.1 q hRq) hbq hjq heq
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_, kg_ne_zero ht hq⟩
  obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound B p hp
  have hpp := awr_pre ht hpT hbp hjp hep
  have e := hOnly p bp jp (hI.rev.reach B p hp hpp) hbp hjp hep
  rw [e] at hp hpp
  obtain ⟨pb, j, hpb, hj, he⟩ := hI.live B q hp hpp
  obtain ⟨-, -, hiq, -⟩ := hKI.kept q (Or.inr (by rw [hpb]; rfl))
  obtain ⟨i, hiq⟩ := Option.isSome_iff_exists.mp hiq
  exact ((hKI.below q i bq jq hpp hdom hiq hbq hjq).2 pb hpb).2 B hcut j hj he

#check @kidDirect_dropped
#check @KidGate

end Opt
end SkaModel
end Formalization
