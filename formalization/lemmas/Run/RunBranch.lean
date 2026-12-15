import lemmas.Run.RunSect

/-! # A branch of `%6` on the path of `+fork`, seen from the state after both branches (track RN1, 2026-12-11)

The threading of `+sect` (`thread_state` of `RunSect.lean`) asks raw facts about the state `gM` after the two
branches: which blocks are the spine of a branch, which blocks the run meets after the join, which of them name a
proxy.  This file derives them.

1. The raw code after `+fork` (`ForkedL.raw_three`, `raw_keeps`, `taken`): the copies and the join are as
   `+fork-sure` left them, no block defines the register forked on, and a run that holds it keeps out of the kids
   not taken and of the three blocks.
2. `BranchAt`: a branch (a call toward a copy) seen from a later state: the clauses of `Struct`, with the ranges
   of labels and registers of the call.  `BranchAt.of_struct` (right after the call), `BranchAt.later` (after a
   later step that changes other blocks).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The raw code after `+fork` -/

/-- A new label of a link is no block before the links. -/
theorem valid_not_block : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → ∀ d ∈ L, ∀ x ∈ d.news,
    HoonMap.get bl x = none
  | [], _, _, _, hd, _, _ => by cases hd
  | e :: L, bl, hV, d, hd, x, hx => by
    obtain ⟨_, hF, hV'⟩ := hV
    rcases List.mem_cons.1 hd with rfl | hdL
    · exact (hF x hx).1
    · have h := valid_not_block L _ hV' d hdL x hx
      cases hb : HoonMap.get bl x with
      | none => rfl
      | some b =>
        have := isSome_applyLink (d := e) (show (HoonMap.get bl x).isSome = true by rw [hb]; rfl)
        rw [h] at this; cases this

/-- No label is new in two links. -/
theorem news_inj : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → ∀ {d d' : LinkD}, d ∈ L → d' ∈ L →
    ∀ x, x ∈ d.news → x ∈ d'.news → d = d'
  | [], _, _, _, _, hd, _, _, _, _ => by cases hd
  | e :: L, bl, hV, d, d', hd, hd', x, hx, hx' => by
    obtain ⟨⟨body, fin, hob⟩, _, hV'⟩ := hV
    rcases List.mem_cons.1 hd with e1 | hdL
    · rcases List.mem_cons.1 hd' with e2 | hd'L
      · rw [e1, e2]
      · subst e1
        have h1 := isSome_applyLink_news hob hx
        rw [valid_not_block L _ hV' d' hd'L x hx'] at h1; cases h1
    · rcases List.mem_cons.1 hd' with e2 | hd'L
      · subst e2
        have h1 := isSome_applyLink_news hob hx'
        rw [valid_not_block L _ hV' d hdL x hx] at h1; cases h1
      · exact news_inj L _ hV' hdL hd'L x hx hx'

/-- The raw blocks of the two kids of a link, after all the links. -/
theorem get_applyLinks_kids {B : Nat} : ∀ (L : List LinkD) (bl : TM Blob), Valid bl L → (∀ d ∈ L, d.Lab B) →
    ∀ d ∈ L,
      HoonMap.get (applyLinks bl L) d.k0 = some ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩ ∧
      HoonMap.get (applyLinks bl L) d.k1 = some ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩
  | [], _, _, _, _, hd => by cases hd
  | e :: L, bl, hV, hL, d, hd => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    rw [applyLinks_cons]
    rcases List.mem_cons.1 hd with e1 | hdL
    · subst e1
      have hl := hL d (by simp)
      obtain ⟨a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, e1, e2, e3, e4, e5⟩ := hl.ne
      have hoth : ∀ x ∈ d.news, ∀ d' ∈ L, x ≠ d'.ob ∧ x ∉ d'.news := fun x hx d' hd' =>
        ⟨by have := hl.ge x hx; have := (hL d' (by simp [hd'])).ob; omega, fun hn => by
          have h1 := isSome_applyLink_news hob hx
          rw [valid_not_block L _ hV' d' hd' x hn] at h1; cases h1⟩
      refine ⟨?_, ?_⟩
      · rw [get_applyLinks_other L _ (hoth d.k0 (by simp [LinkD.news])), get_applyLink hob,
          if_neg (Ne.symm e2), if_neg b3, if_neg b2, if_neg b1, if_pos rfl]
      · rw [get_applyLinks_other L _ (hoth d.k1 (by simp [LinkD.news])), get_applyLink hob,
          if_neg (Ne.symm e3), if_neg c2, if_neg c1, if_pos rfl]
    · exact get_applyLinks_kids L _ hV' (fun d' hd' => hL d' (by simp [hd'])) d hdL

section rawF

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-- A label of no link has, after `+fork`, the raw block of after `+fork-sure`. -/
theorem ForkedL.raw_other (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {x : Nat}
    (hx : ∀ d ∈ L, x ≠ d.ob ∧ x ∉ d.news) : HoonMap.get gF.blocks x = HoonMap.get gm.blocks x := by
  rw [F.spun.blocks]; exact get_applyLinks_other L _ hx

/-- The three blocks of `+fork-sure` are no blocks of links. -/
theorem ForkedL.three_other (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {x : Nat} (h1 : s.g.bo ≤ x)
    (h2 : x < s.g.bo + 3) : ∀ d ∈ L, x ≠ d.ob ∧ x ∉ d.news := fun d hd =>
  ⟨by have := (F.lab hd).1.ob; omega, fun hn => by have := ((F.lab hd).2 x hn).1; omega⟩

/-- **The raw blocks of the copies and of the join after `+fork`.** -/
theorem ForkedL.raw_three (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) :
    HoonMap.get gF.blocks s.g.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩ ∧
    HoonMap.get gF.blocks (s.g.bo + 1) = some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩ ∧
    HoonMap.get gF.blocks (s.g.bo + 2) = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
  have hr := F.forked.raw
  refine ⟨?_, ?_, ?_⟩
  · rw [F.raw_other (F.three_other (Nat.le_refl _) (by omega))]
    have := hr s.g.bo
    rw [if_neg (by omega), if_pos rfl] at this
    exact this
  · rw [F.raw_other (F.three_other (by omega) (by omega))]
    have := hr (s.g.bo + 1)
    rw [if_pos rfl] at this
    exact this
  · rw [F.raw_other (F.three_other (by omega) (by omega))]
    have := hr (s.g.bo + 2)
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at this
    exact this

/-- The raw blocks of the kids after `+fork`. -/
theorem ForkedL.raw_kids (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    HoonMap.get gF.blocks d.k0 = some ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩ ∧
    HoonMap.get gF.blocks d.k1 = some ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩ := by
  rw [F.spun.blocks]
  exact get_applyLinks_kids L _ F.spun.valid (fun d' hd' => (F.lab hd').1) d hd

/-- **No raw block after `+fork` defines the register forked on.** -/
theorem ForkedL.raw_keeps (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) :
    ∀ x b, HoonMap.get gF.blocks x = some b → s.g.re ∉ Opt.blockDefs b := by
  intro x b hb
  rw [F.spun.blocks] at hb
  refine all_applyLinks (B := s.g.bo) (fun b => s.g.re ∉ Opt.blockDefs b) L _ F.spun.valid ?_ ?_ x b hb
  · intro d hd
    refine ⟨(F.lab hd).1, by simp [Opt.blockDefs], by simp [Opt.blockDefs], by simp [Opt.blockDefs],
      by simp [Opt.blockDefs], ?_⟩
    intro h
    simp only [Opt.blockDefs, List.filterMap_nil, List.append_nil] at h
    exact Nat.lt_irrefl _ (hG.regs _ (F.ned_regs hd _ h))
  · intro o bo hbo
    have hr := F.forked.raw o
    rw [show HoonMap.get (⟨gm, s.soft, s.sofp⟩ : GenSf TM).g.blocks o = HoonMap.get gm.blocks o from rfl, hbo] at hr
    intro h
    split at hr
    · cases hr; simp [Opt.blockDefs] at h
    · split at hr
      · cases hr; simp [Opt.blockDefs] at h
      · split at hr
        · cases hr
          simp only [Opt.blockDefs, List.filterMap_nil, List.append_nil] at h
          exact Nat.lt_irrefl _ (hG.regs _ (mem_lazyRegs.2 (Or.inl h)))
        · exact Nat.lt_irrefl _ (hok.defs o bo hr.symm _ (List.mem_append_right _ h))

/-- **A run that holds the register forked on keeps out of the kids not taken and of the three blocks of
`+fork-sure`**: in the open code after `+fork`, a block that is none of them jumps to none of them, or is a branch
on the register whose side taken is none of them. -/
theorem ForkedL.taken (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) (c : Noun) :
    Taken s.g.re c (fun x => (s.g.bo ≤ x ∧ x < s.g.bo + 3) ∨ ∃ d ∈ L, x = d.other c) (unpM gF) := by
  obtain ⟨hcode, hV⟩ := F.code hG
  have hokm : StOK (⟨gm, s.soft, s.sofp⟩ : GenSf TM) := F.forked.ok
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have hT := taken_applyLinks (rc := s.g.re) (B := s.g.bo) c _ (unpM gm)
    (fun x => s.g.bo ≤ x ∧ x < s.g.bo + 3) hV
    (fun d' hd' => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      have hl := (F.lab hd).1
      exact ⟨⟨hl.ob, hl.ge, hl.nd⟩, rfl⟩)
    (fun x hx => ⟨hx.1, by
      have hcase : x = s.g.bo ∨ x = s.g.bo + 1 ∨ x = s.g.bo + 2 := by omega
      rcases hcase with e | e | e
      · rw [e, F.forked.b0]; rfl
      · rw [e, F.forked.b1]; rfl
      · rw [e, F.forked.bj]; rfl⟩)
    (fun x b hb hD => Or.inl (fun t ht hDt => by
      have hlt : x < gm.bo := unpM_lt hokm (by rw [hb]; rfl)
      have hx : x < s.g.bo := by omega
      have hb' : HoonMap.get (unpM (⟨gm, s.soft, s.sofp⟩ : GenSf TM).g) x = some b := hb
      rw [F.forked.frame x hx] at hb'
      have := unpM_closed hok x b hx hb' t ht
      omega))
  rw [← hcode] at hT
  intro x b hb hD
  have conv : ∀ t, ((s.g.bo ≤ t ∧ t < s.g.bo + 3) ∨
      ∃ d' ∈ (L.map fun d => ({ d with p := s.g.re } : LinkD)), t = d'.other c) →
      ((s.g.bo ≤ t ∧ t < s.g.bo + 3) ∨ ∃ d ∈ L, t = d.other c) := by
    intro t ht
    rcases ht with ht | ⟨d', hd', ht⟩
    · exact Or.inl ht
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact Or.inr ⟨d, hd, ht⟩
  have conv' : ∀ t, ((s.g.bo ≤ t ∧ t < s.g.bo + 3) ∨ ∃ d ∈ L, t = d.other c) →
      ((s.g.bo ≤ t ∧ t < s.g.bo + 3) ∨
        ∃ d' ∈ (L.map fun d => ({ d with p := s.g.re } : LinkD)), t = d'.other c) := by
    intro t ht
    rcases ht with ht | ⟨d, hd, ht⟩
    · exact Or.inl ht
    · exact Or.inr ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, ht⟩
  rcases hT x b hb (fun h => hD (conv x h)) with h | ⟨z, o, e, h⟩
  · exact Or.inl (fun t ht hDt => h t ht (conv' t hDt))
  · exact Or.inr ⟨z, o, e, fun hDt => h (conv' _ hDt)⟩

end rawF

/-! ## 2. A branch seen from a later state -/

/-- Every register that a raw block of a well-formed state names is below `re-gen`. -/
theorem blobRegs_lt {s : GenSf TM} (h : StOK s) {x : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks x = some b) :
    ∀ r ∈ blobRegs b, r < s.g.re := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h.defs x b hb r (List.mem_append_left _ hr)
  · exact h.uses x b hb r hr

/-- A register that a block defines is a register that it names. -/
theorem blockDefs_sub {b : Blob} {d : Nat} (h : d ∈ Opt.blockDefs b) : d ∈ blobRegs b := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, aliasDst_mem hd⟩))

/-- `d` is the `def` of a proxy among the registers from `re-gen` of `ga` to `hiRe`, in the state `g`, whose tag
does not end in `rb`. -/
def OutAt (ga g : Gen TM) (hiRe : Nat) (rb : List Nat) (d : Nat) : Prop :=
  ∃ k tag, ga.re ≤ k ∧ k < hiRe ∧ HoonMap.get g.cond k = some (d, tag) ∧ ¬ rb <:+ tag

/-- **A call toward `[%next l E]` in the region `rb`, seen from a later state `g`.**  The call began in `ga`; its
new labels are from `bo-gen` of `ga` to `hi`, its new registers from `re-gen` of `ga` to `hiRe`; `Ent` are the
blocks of the entries of its goal's need, `G` the old registers its blocks may name, `Gd` the old registers that
may be the `def` of a proxy of it.  `M` is its spine.  The clauses are those of `Seg` and `StructP`
(`RunStruct.lean`), read in `g`. -/
structure BranchAt (ga g : Gen TM) (hi hiRe : Nat) (Ent : Nat → Prop) (E : Nat) (rb : List Nat) (nex : NextL LS)
    (G Gd M : Nat → Prop) : Prop where
  new : ∀ x, M x → ga.bo ≤ x ∧ x < hi
  th : M nex.th.there ∨ nex.th.there = E
  into : ∀ x b, M x → HoonMap.get g.blocks x = some b → ∀ t ∈ finTargets b.fin, M t ∨ t = E
  closed : ∀ x b, ¬ M x → HoonMap.get g.blocks x = some b → ∀ t ∈ finTargets b.fin, ¬ M t
  side : ∀ x b, ¬ M x → ((ga.bo ≤ x ∧ x < hi) ∨ Ent x) → HoonMap.get g.blocks x = some b →
    ∀ t ∈ finTargets b.fin, (ga.bo ≤ t ∧ t < hi) ∨ OldT ga Ent t
  names : ∀ x b, ((ga.bo ≤ x ∧ x < hi) ∨ Ent x) → HoonMap.get g.blocks x = some b →
    ∀ r ∈ blobRegs b, (ga.re ≤ r ∧ r < hiRe) ∨ G r
  prox : ∀ x b, M x → HoonMap.get g.blocks x = some b → ∀ k ∈ blobRegs b, ∀ e,
    HoonMap.get g.cond k = some e → rb <:+ e.2
  dfm : ∀ d, OutAt ga g hiRe rb d → DefTo g.blocks (ReqAt nex) (· = E) d nex.th.there
  n2 : ∀ d, OutAt ga g hiRe rb d → ∀ x b, HoonMap.get g.blocks x = some b → d ∈ Opt.blockDefs b → M x
  oreq : ∀ d, OutAt ga g hiRe rb d → ∀ q ∈ about (A 0) nex.th.there nex.laz, d ∈ flattenNeed q.sur.ned →
    M q.o ∨ q.o = nex.th.there
  cdef : ∀ d, OutAt ga g hiRe rb d → (ga.re ≤ d ∧ d < hiRe) ∨ Gd d

/-- **Right after the call**, from `Struct`. -/
theorem BranchAt.of_struct {sa sb : GenSf TM} {l : Lazy LS} {E : Nat} {rb : List Nat} {nex : NextL LS}
    (hoka : StOK sa) (hokb : StOK sb) (S : Struct sa.g sb.g [l] (· = E) rb nex) :
    ∃ M, BranchAt sa.g sb.g sb.g.bo sb.g.re (EntOf [l]) E rb nex
      (fun r => RegOf [l] r ∨ OldG sa.g (EntOf [l]) r) (fun r => r ∈ flattenNeed l.sure.ned) M := by
  obtain ⟨M, Sp⟩ := S.spine
  have hout : ∀ d, OutAt sa.g sb.g sb.g.re rb d → OutDf sa.g sb.g rb d := fun d ⟨k, tag, h1, _, h3, h4⟩ =>
    ⟨k, tag, h3, cond_none_of_ge hoka h1, h4⟩
  exact ⟨M,
    { new := Sp.new
      th := Sp.hd _ rfl
      into := Sp.into
      closed := Sp.closed
      side := fun x b hM hx hb t ht => by
        rcases Sp.side x b hM (hx.imp_left (·.1)) hb t ht with h | h
        · exact Or.inl ⟨h, (hokb.lab x b hb).2 t ht⟩
        · exact Or.inr h
      names := fun x b hx hb r hr => by
        rcases S.loc.names x b hb (hx.imp_left (·.1)) r hr with h | h
        · exact Or.inl ⟨h, blobRegs_lt hokb hb r hr⟩
        · exact Or.inr h
      prox := fun x b hM hb k hk e he => (Sp.prox x b hM hb k hk e he).2
      dfm := fun d hd => Sp.dfm d (Or.inl (hout d hd)) _ rfl
      n2 := fun d hd => Sp.n2 d (Or.inl (hout d hd))
      oreq := fun d hd q hq hdq => Sp.oreq d (Or.inl (hout d hd)) q.o ⟨q, hq, rfl, hdq⟩
      cdef := fun d ⟨k, tag, h1, _, h3, _⟩ => by
        rcases S.cdef k (d, tag) h3 (cond_none_of_ge hoka h1) with h | ⟨l', hl', h⟩
        · exact Or.inl ⟨h, (hokb.cond k _ h3).2⟩
        · rw [List.mem_singleton] at hl'
          subst hl'
          exact Or.inr h }⟩

/-- **After a later step** from `g` to `g'` that changes new blocks and the blocks of `Ent'` only, none of them a
block of this call or the target `E`, that makes no jump into the spine, changes no proxy, and whose blocks
define no register that may be the `def` of a proxy of this call. -/
theorem BranchAt.later {ga g g' : Gen TM} {hi hiRe : Nat} {Ent : Nat → Prop} {E : Nat} {rb : List Nat}
    {nex : NextL LS} {G Gd M : Nat → Prop} (B : BranchAt ga g hi hiRe Ent E rb nex G Gd M)
    {Ent' T' G' : Nat → Prop} (hL : Loc g g' Ent' (fun _ => False) T' G') (hhi : hi ≤ g.bo)
    (hhiRe : hiRe ≤ g.re) (hEnt : ∀ x, Ent x → x < g.bo ∧ ¬ Ent' x)
    (hnew : ∀ x, ga.bo ≤ x → x < hi → ¬ Ent' x) (hE : E < g.bo ∧ ¬ Ent' E) (hT' : ∀ t, T' t → ¬ M t)
    (hG : ∀ r, G r → r < g.re) (hGd : ∀ r, Gd r → r < g.re)
    (hG' : ∀ r, G' r → ¬ (ga.re ≤ r ∧ r < hiRe) ∧ ¬ Gd r) :
    BranchAt ga g' hi hiRe Ent E rb nex G Gd M := by
  have hw : ∀ x, ((ga.bo ≤ x ∧ x < hi) ∨ Ent x) → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
    intro x hx
    rcases hx with hx | hx
    · exact hL.raw x (by omega) (hnew x hx.1 hx.2)
    · exact hL.raw x (hEnt x hx).1 (hEnt x hx).2
  have hMraw : ∀ x, M x → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := fun x hx =>
    hw x (Or.inl (B.new x hx))
  have hout : ∀ d, OutAt ga g' hiRe rb d → OutAt ga g hiRe rb d := fun d ⟨k, tag, h1, h2, h3, h4⟩ =>
    ⟨k, tag, h1, h2, by rw [← hL.cond k (by omega) (fun h => h)]; exact h3, h4⟩
  exact
    { new := B.new
      th := B.th
      into := fun x b hM hb => B.into x b hM (by rw [← hMraw x hM]; exact hb)
      closed := fun x b hM hb t ht hMt => by
        by_cases hx : g.bo ≤ x ∨ Ent' x
        · rcases hL.edge x b hb hx t ht with h | h
          · have := (B.new t hMt).2; omega
          · exact hT' t h hMt
        · have hlt : x < g.bo := Nat.lt_of_not_le (fun h => hx (Or.inl h))
          rw [hL.raw x hlt (fun h => hx (Or.inr h))] at hb
          exact B.closed x b hM hb t ht hMt
      side := fun x b hM hx hb => B.side x b hM hx (by rw [← hw x hx]; exact hb)
      names := fun x b hx hb => B.names x b hx (by rw [← hw x hx]; exact hb)
      prox := fun x b hM hb k hk e he => by
        have hb' : HoonMap.get g.blocks x = some b := by rw [← hMraw x hM]; exact hb
        have hk' : k < g.re := by
          rcases B.names x b (Or.inl (B.new x hM)) hb' k hk with h | h
          · omega
          · exact hG k h
        exact B.prox x b hM hb' k hk e (by rw [← hL.cond k hk' (fun h => h)]; exact he)
      dfm := fun d hd => by
        refine DefTo.congr_on (fun y => M y ∨ y = E) ?_ ?_ (fun _ _ h => h) (B.dfm d (hout d hd)) B.th
        · intro y b hC hb hne t ht
          rcases hC with hC | hC
          · exact B.into y b hC hb t ht
          · exact (hne hC).elim
        · intro y b hC hb
          rcases hC with hC | hC
          · rw [hMraw y hC]; exact hb
          · rw [hC, hL.raw E hE.1 hE.2, ← hC]; exact hb
      n2 := fun d hd x b hb hdb => by
        by_cases hx : g.bo ≤ x ∨ Ent' x
        · rcases hL.names x b hb hx d (blockDefs_sub hdb) with h | h
          · rcases B.cdef d (hout d hd) with h' | h'
            · omega
            · have := hGd d h'; omega
          · rcases B.cdef d (hout d hd) with h' | h'
            · exact ((hG' d h).1 h').elim
            · exact ((hG' d h).2 h').elim
        · have hlt : x < g.bo := Nat.lt_of_not_le (fun h => hx (Or.inl h))
          rw [hL.raw x hlt (fun h => hx (Or.inr h))] at hb
          exact B.n2 d (hout d hd) x b hb hdb
      oreq := fun d hd => B.oreq d (hout d hd)
      cdef := fun d hd => B.cdef d (hout d hd) }

/-! ## 3. The threading, for one branch -/

/-- A tag that ends in a region holds the id of the region. -/
theorem any_of_suffix {rid : Nat} {region tag : List Nat} (h : (rid :: region) <:+ tag) :
    tag.any (· == rid) = true := by
  obtain ⟨pre, rfl⟩ := h
  simp

/-- The two kids of a link are the kid taken and the kid not taken. -/
theorem kid_other (c : Noun) (d : LinkD) :
    (d.kid c = d.k0 ∧ d.other c = d.k1) ∨ (d.kid c = d.k1 ∧ d.other c = d.k0) := by
  unfold LinkD.kid LinkD.other
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

set_option maxHeartbeats 3200000 in
/-- **The threading of `+sect` does not change the run of a branch.**  After `+fork` on the register `re-gen` of
`s` (`F`), two calls toward the copies, the blocks `yes` and `nuh` (`sixMid`), and the threading (`hsect`): from
the block `yb` of the branch `y` (`yes` or `nuh`), on a store where the register forked on holds `c` (`0` on the
yes branch), the threaded code runs as the code before the threading.

This branch is given by `BranchAt` in the state `sQ` after both calls (`B`); of the other one only the ranges of
its labels and registers and where the `def`s of its proxies lie.  The two ranges of labels cover what was made
since `+fork` and are apart, as the ranges of registers are.  `Ent` are the kids taken.  The blocks made by
`+fork`, the kids apart, are raw and open as `+fork` left them.  A proxy made by a branch (`sectMade`) is in the
state and in the range of its branch.

The requests `rq`: none at the join; a request of the need handed back is among them, the sure part at `yb`;
a request at an old block or at `yb`, outside the blocks of the other branch, names registers of the state other
than the register forked on, and names a `def` passed to the join only at a block of the spine or at `yb`. -/
theorem thread_core {s : GenSf TM} {gF gm : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need}
    {L : List LinkD} (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th)
    (y : Bool) (c : Noun) {sQ : GenSf TM} (hokQ : StOK sQ) (hproxQ : Prox sQ.g)
    (hprox2 : ∀ k e, HoonMap.get sQ.g.cond k = some e → HoonMap.get sQ.g.cond e.1 = none)
    {j0 j1 : Jmp} (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < sQ.g.bo) (ht1 : j1.there < sQ.g.bo)
    {rid : Nat} {region : List Nat} {cB cW : TM (Nat × List Nat)} {gS : Gen TM}
    (hsect : sectThread rid s.g.bo (s.g.bo + 1) cB cW (sixMid sQ j0 j1 (rid :: region)).g = some ((), gS))
    {ga ga' : Gen TM} {hi hiRe hi' hiRe' : Nat} {Ent : Nat → Prop} {nex : NextL LS} {G Gd Gd' M : Nat → Prop}
    {E E' yb : Nat} {nE : Need}
    (hyE : (y = true ∧ E = s.g.bo ∧ E' = s.g.bo + 1 ∧ nE = n0 ∧ yb = sQ.g.bo ∧ nex.th = j0) ∨
      (y = false ∧ E = s.g.bo + 1 ∧ E' = s.g.bo ∧ nE = n1 ∧ yb = sQ.g.bo + 1 ∧ nex.th = j1))
    (B : BranchAt ga sQ.g hi hiRe Ent E (rid :: region) nex G Gd M)
    (hFQ : gF.bo ≤ sQ.g.bo ∧ gF.re ≤ sQ.g.re)
    (hbo : gF.bo ≤ ga.bo ∧ hi ≤ sQ.g.bo ∧ gF.bo ≤ ga'.bo ∧ hi' ≤ sQ.g.bo)
    (hre : gF.re ≤ ga.re ∧ hiRe ≤ sQ.g.re ∧ gF.re ≤ ga'.re ∧ hiRe' ≤ sQ.g.re)
    (hdisj : hi ≤ ga'.bo ∨ hi' ≤ ga.bo) (hdisjR : hiRe ≤ ga'.re ∨ hiRe' ≤ ga.re)
    (hcover : ∀ x, gF.bo ≤ x → x < sQ.g.bo → (ga.bo ≤ x ∧ x < hi) ∨ (ga'.bo ≤ x ∧ x < hi'))
    (hGr : ∀ r, G r → s.g.re < r ∧ r < gF.re) (hGdr : ∀ r, Gd r → s.g.re < r ∧ r < gF.re)
    (hGd'r : ∀ r, Gd' r → s.g.re < r ∧ r < gF.re) (hGdd : ∀ r, Gd r → ¬ Gd' r)
    (hEnt : ∀ x, Ent x ↔ ∃ d ∈ L, x = d.kid c)
    (hold : ∀ x, Ent x → HoonMap.get ga.blocks x = HoonMap.get gF.blocks x)
    (hrawF : ∀ x, x < gF.bo → (∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) →
      HoonMap.get sQ.g.blocks x = HoonMap.get gF.blocks x)
    (hfrU : ∀ x, x < gF.bo → (∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) →
      HoonMap.get (unpM sQ.g) x = HoonMap.get (unpM gF) x)
    (hncE : ∀ r ∈ flattenNeed nE, HoonMap.get sQ.g.cond r = none)
    (hMade : ∀ y1 k e, HoonMap.get (sectMade (sixMid sQ j0 j1 (rid :: region)).g cB cW y1) k = some e →
      HoonMap.get sQ.g.cond k = some e ∧
        (if y1 = y then ga.re ≤ k ∧ k < hiRe else ga'.re ≤ k ∧ k < hiRe'))
    (hcdefO : ∀ k d tag, ga'.re ≤ k → k < hiRe' → HoonMap.get sQ.g.cond k = some (d, tag) →
      (ga'.re ≤ d ∧ d < hiRe') ∨ Gd' d)
    {O : Oracle σ} {scry : Noun} {rq : List Req} (hrqJ : rq.filter (·.o == s.g.bo + 2) = [])
    (hreq : ∀ x d, ReqAt nex x d → (∃ q ∈ rq, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨
      (x = nex.th.there ∧ ∃ q ∈ rq, q.o = yb ∧ d ∈ flattenNeed q.sur.ned))
    (hrqc : ∀ q ∈ rq, (q.o < sQ.g.bo ∨ q.o = yb) →
      ¬ ((ga'.bo ≤ q.o ∧ q.o < hi') ∨ ∃ d ∈ L, q.o = d.other c) →
      ∀ r ∈ flattenNeed q.sur.ned, r < sQ.g.re ∧ r ≠ s.g.re ∧
        (OutAt ga sQ.g hiRe (rid :: region) r → M q.o ∨ q.o = yb))
    (st : σ) (m : Regs) (tr : Trace) (hm : HoonMap.get m s.g.re = some (some c)) :
    runFrom O (unpM gS) rq scry st m tr (jmp0 yb) =
      runFrom O (unpM (sixMid sQ j0 j1 (rid :: region)).g) rq scry st m tr (jmp0 yb) := by
  obtain ⟨sM, hsM⟩ : ∃ sM, sM = sixMid sQ j0 j1 (rid :: region) := ⟨_, rfl⟩
  rw [← hsM] at hsect hMade ⊢
  have hcoM : sM.g.cond = sQ.g.cond := by rw [hsM]; rfl
  have hreM : sM.g.re = sQ.g.re := by rw [hsM]; rfl
  have hokM : StOK sM := by rw [hsM]; exact sixMid_ok hokQ j0 j1 _ ht0 ht1 ha0 ha1
  have hblM : ∀ x, HoonMap.get sM.g.blocks x =
      if x = sQ.g.bo + 1 then some ⟨[], [], Termin.hop j1⟩
      else if x = sQ.g.bo then some ⟨[], [], Termin.hop j0⟩ else HoonMap.get sQ.g.blocks x := by
    intro x
    rw [hsM]
    show HoonMap.get (HoonMap.put (HoonMap.put sQ.g.blocks sQ.g.bo _) (sQ.g.bo + 1) _) x = _
    rw [HoonMap.get_put, HoonMap.get_put]
  have hblQ : ∀ x, x < sQ.g.bo → HoonMap.get sM.g.blocks x = HoonMap.get sQ.g.blocks x := fun x hx => by
    rw [hblM, if_neg (by omega), if_neg (by omega)]
  have hEb : s.g.bo ≤ E ∧ E ≤ s.g.bo + 1 ∧ s.g.bo ≤ E' ∧ E' ≤ s.g.bo + 1 ∧ E ≠ E' ∧
      (yb = sQ.g.bo ∨ yb = sQ.g.bo + 1) := by
    rcases hyE with ⟨_, h1, h2, _, h3, _⟩ | ⟨_, h1, h2, _, h3, _⟩ <;> omega
  have hnexargs : nex.th.args = [] := by
    rcases hyE with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
    · rw [h]; exact ha0
    · rw [h]; exact ha1
  have hbyb : HoonMap.get sM.g.blocks yb = some ⟨[], [], Termin.hop nex.th⟩ := by
    rcases hyE with ⟨_, _, _, _, h3, h⟩ | ⟨_, _, _, _, h3, h⟩
    · rw [hblM, h3, h, if_neg (by omega), if_pos rfl]
    · rw [hblM, h3, h, if_pos rfl]
  -- the code after `+fork`
  obtain ⟨r0, r1, rj⟩ := F.raw_three
  have hokF : StOK (⟨gF, s.soft, s.sofp⟩ : GenSf TM) := F.ok hG
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have hbF : s.g.bo + 3 ≤ gF.bo := by have := F.spun.bo_le; omega
  have hreF : s.g.re < gF.re := by have := F.re_lt; have := F.spun.re_le; omega
  have hkids : ∀ d ∈ L, s.g.bo + 3 ≤ d.k0 ∧ d.k0 < gF.bo ∧ s.g.bo + 3 ≤ d.k1 ∧ d.k1 < gF.bo := fun d hd =>
    ⟨((F.lab hd).2 d.k0 (by simp [LinkD.news])).1, ((F.lab hd).2 d.k0 (by simp [LinkD.news])).2,
      ((F.lab hd).2 d.k1 (by simp [LinkD.news])).1, ((F.lab hd).2 d.k1 (by simp [LinkD.news])).2⟩
  have hothk : ∀ d ∈ L, s.g.bo + 3 ≤ d.other c ∧ d.other c < gF.bo := fun d hd =>
    (F.lab hd).2 _ (other_mem_news c d)
  have h3 : ∀ x, s.g.bo ≤ x → x < s.g.bo + 3 → x < gF.bo ∧ ∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1 := fun x h1 h2 =>
    ⟨by omega, fun d hd => by have := hkids d hd; omega⟩
  have hthlt : th.there < s.g.bo := by
    obtain ⟨bt, hbt, _⟩ := hG.th_blk
    exact unpM_lt hok (by rw [hbt]; rfl)
  have e0 : HoonMap.get sM.g.blocks s.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩ := by
    rw [hblQ _ (by omega), hrawF _ (h3 _ (Nat.le_refl _) (by omega)).1 (h3 _ (Nat.le_refl _) (by omega)).2, r0]
  have e1 : HoonMap.get sM.g.blocks (s.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩ := by
    rw [hblQ _ (by omega), hrawF _ (h3 _ (by omega) (by omega)).1 (h3 _ (by omega) (by omega)).2, r1]
  have ej : HoonMap.get sM.g.blocks (s.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [hblQ _ (by omega), hrawF _ (h3 _ (by omega) (by omega)).1 (h3 _ (by omega) (by omega)).2, rj]
  -- the threading
  obtain ⟨W, SO⟩ := sectThread_law rid s.g.bo (s.g.bo + 1) cB cW sM.g gS hsect e0 rfl e1 rfl ej
    (by show s.g.bo ≠ s.g.bo + 2; omega) (by show s.g.bo + 1 ≠ s.g.bo + 2; omega) (by omega)
  have gSget : ∀ x, HoonMap.get gS.blocks x =
      if x = s.g.bo + 1 then
        some ⟨[], [], Termin.hop ⟨W.map (wArg false) ++ (flattenNeed n1).map some, s.g.bo + 2⟩⟩
      else if x = s.g.bo then
        some ⟨[], [], Termin.hop ⟨W.map (wArg true) ++ (flattenNeed n0).map some, s.g.bo + 2⟩⟩
      else if x = s.g.bo + 2 then
        some ⟨W.map (·.2.2) ++ flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
      else HoonMap.get sM.g.blocks x := by
    intro x
    rw [SO.blocks, HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
  -- the sets
  obtain ⟨Key, hKey⟩ : ∃ Key : Bool → Nat → Prop, ∀ y' k, Key y' k ↔
      ∃ d tag, HoonMap.get (sectMade sM.g cB cW y') k = some (d, tag) ∧ tag.any (· == rid) = false :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Nat → Prop, ∀ x, D x ↔ ((ga'.bo ≤ x ∧ x < hi') ∨ ∃ d ∈ L, x = d.other c) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Mts, hMts⟩ : ∃ Mts : Nat → Prop, ∀ x, Mts x ↔ (M x ∨ x = yb ∨ x = E) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Nat → Prop, ∀ x, V x ↔
      (x < sQ.g.bo ∧ ¬ (s.g.bo ≤ x ∧ x < s.g.bo + 3) ∧ ¬ D x ∧ ¬ M x) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : Nat → Nat → Prop, ∀ x d, R x d ↔ ∃ q ∈ rq, q.o = x ∧ d ∈ flattenNeed q.sur.ned :=
    ⟨_, fun _ _ => Iff.rfl⟩
  -- which branch a `def` passed to the join is of
  have hP : ∀ y1 k d tag, HoonMap.get (sectMade sM.g cB cW y1) k = some (d, tag) → tag.any (· == rid) = false →
      (y1 = y → OutAt ga sQ.g hiRe (rid :: region) d) ∧ (y1 ≠ y → (ga'.re ≤ d ∧ d < hiRe') ∨ Gd' d) := by
    intro y1 k d tag hk hany
    obtain ⟨h1, h2⟩ := hMade y1 k _ hk
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [if_pos e] at h2
      exact ⟨k, tag, h2.1, h2.2, h1, fun hs => by rw [any_of_suffix hs] at hany; cases hany⟩
    · rw [if_neg e] at h2
      exact hcdefO k d tag h2.1 h2.2 h1
  have hsideEq : ∀ d, OutAt ga sQ.g hiRe (rid :: region) d → ((ga'.re ≤ d ∧ d < hiRe') ∨ Gd' d) → False := by
    intro d h1 h2
    rcases B.cdef d h1 with a | a <;> rcases h2 with b | b
    · omega
    · have := hGd'r d b; omega
    · have := hGdr d a; omega
    · exact hGdd d a b
  have hWside : ∀ e ∈ W, (e.2.1 = y → OutAt ga sQ.g hiRe (rid :: region) e.1) ∧
      (e.2.1 ≠ y → (ga'.re ≤ e.1 ∧ e.1 < hiRe') ∨ Gd' e.1) := by
    intro e he
    obtain ⟨_, _, k, tag, hk, hany⟩ := SO.w e he
    exact hP e.2.1 k e.1 tag hk hany
  have hWgt : ∀ e ∈ W, s.g.re < e.1 := by
    intro e he
    by_cases hey : e.2.1 = y
    · rcases B.cdef e.1 ((hWside e he).1 hey) with a | a
      · omega
      · exact (hGdr _ a).1
    · rcases (hWside e he).2 hey with a | a
      · omega
      · exact (hGd'r _ a).1
  have hw : ∀ e ∈ W, sM.g.re ≤ e.2.2 ∧ e.1 ∉ flattenNeed laz.sure.ned ∧
      ∃ k tag, HoonMap.get sM.g.cond k = some (e.1, tag) := by
    intro e he
    obtain ⟨h1, _, k, tag, hk, _⟩ := SO.w e he
    refine ⟨h1, fun hmem => ?_, k, tag, by rw [hcoM]; exact (hMade _ k _ hk).1⟩
    have := hG.regs _ (mem_lazyRegs.2 (Or.inl hmem))
    have := hWgt e he
    omega
  have hkey : ∀ y' k, Key y' k → ∃ d tag t', HoonMap.get sM.g.cond k = some (d, tag) ∧
      HoonMap.get gS.cond k = some (t', tag) ∧ (d, y', t') ∈ W := by
    intro y' k hk
    obtain ⟨d, tag, hmk, hany⟩ := (hKey y' k).1 hk
    obtain ⟨t', y'', hmem, hc⟩ := SO.cond_in y' k d tag hmk hany
    have a := hP y' k d tag hmk hany
    have b := hWside _ hmem
    have hy : y'' = y' := by
      by_cases h1 : y' = y
      · by_cases h2 : y'' = y
        · rw [h1, h2]
        · exact (hsideEq d (a.1 h1) (b.2 h2)).elim
      · by_cases h2 : y'' = y
        · exact (hsideEq d (b.1 h2) (a.2 h1)).elim
        · cases y <;> cases y' <;> cases y'' <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
    rw [hy] at hmem
    exact ⟨d, tag, t', by rw [hcoM]; exact (hMade _ k _ hmk).1, hc, hmem⟩
  have hnokey : ∀ k, (∀ y', ¬ Key y' k) → HoonMap.get gS.cond k = HoonMap.get sM.g.cond k := fun k hk =>
    SO.cond_out k (fun y1 d tag hmk => by
      cases ha : tag.any (· == rid) with
      | true => rfl
      | false => exact (hk y1 ((hKey y1 k).2 ⟨d, tag, hmk, ha⟩)).elim)
  -- the three blocks
  have hbE : HoonMap.get sM.g.blocks E = some ⟨[], [], Termin.hop ⟨(flattenNeed nE).map some, s.g.bo + 2⟩⟩ := by
    rcases hyE with ⟨_, h1, _, h2, _, _⟩ | ⟨_, h1, _, h2, _, _⟩
    · rw [h1, h2]; exact e0
    · rw [h1, h2]; exact e1
  have hbE' : HoonMap.get gS.blocks E =
      some ⟨[], [], Termin.hop ⟨W.map (wArg y) ++ (flattenNeed nE).map some, s.g.bo + 2⟩⟩ := by
    rcases hyE with ⟨h0, h1, _, h2, _, _⟩ | ⟨h0, h1, _, h2, _, _⟩
    · rw [h0, h1, h2, gSget, if_neg (by omega), if_pos rfl]
    · rw [h0, h1, h2, gSget, if_pos rfl]
  have hbJ' : HoonMap.get gS.blocks (s.g.bo + 2) =
      some ⟨W.map (·.2.2) ++ flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [gSget, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hraw : ∀ x, x ≠ E → x ≠ E' → x ≠ s.g.bo + 2 → HoonMap.get gS.blocks x = HoonMap.get sM.g.blocks x := by
    intro x n1 n2 n3
    rw [gSget, if_neg (by omega), if_neg (by omega), if_neg n3]
  -- the spine
  have hMn : ∀ x, Mts x → x ≠ E' ∧ x ≠ s.g.bo + 2 := by
    intro x hx
    rcases (hMts x).1 hx with hM | h | h
    · have := (B.new x hM).1; omega
    · omega
    · omega
  have hMk : ∀ x b, Mts x → HoonMap.get sM.g.blocks x = some b → ∀ k ∈ blobRegs b, ∀ y', ¬ Key y' k := by
    intro x b hx hb k hk y' hKy
    obtain ⟨d, tag, hmk, hany⟩ := (hKey y' k).1 hKy
    have hcq := (hMade y' k _ hmk).1
    rcases (hMts x).1 hx with hM | h | h
    · rw [hblQ x (by have := (B.new x hM).2; omega)] at hb
      have := any_of_suffix (B.prox x b hM hb k hk _ hcq)
      rw [this] at hany; cases hany
    · rw [h, hbyb] at hb; cases hb
      simp [blobRegs, Opt.finRegs, Opt.jmpRegs, hnexargs] at hk
    · rw [h, hbE] at hb; cases hb
      simp only [blobRegs, List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs,
        filterMap_id_map_some] at hk
      rw [hncE k hk] at hcq; cases hcq
  have hMin : ∀ x b, Mts x → x ≠ E → HoonMap.get sM.g.blocks x = some b → ∀ t' ∈ finTargets b.fin, Mts t' := by
    intro x b hx hne hb t' ht'
    rcases (hMts x).1 hx with hM | h | h
    · rw [hblQ x (by have := (B.new x hM).2; omega)] at hb
      rcases B.into x b hM hb t' ht' with h | h
      · exact (hMts t').2 (Or.inl h)
      · exact (hMts t').2 (Or.inr (Or.inr h))
    · rw [h, hbyb] at hb; cases hb
      simp only [finTargets, List.mem_singleton] at ht'
      rw [ht']
      rcases B.th with h | h
      · exact (hMts _).2 (Or.inl h)
      · exact (hMts _).2 (Or.inr (Or.inr h))
    · exact (hne h).elim
  have hRR : ∀ x d, R x d → ∃ q ∈ rq.filter (·.o == x), d ∈ flattenNeed q.sur.ned := fun x d h => by
    obtain ⟨q, hq, ho, hd⟩ := (hRd x d).1 h
    exact ⟨q, List.mem_filter.2 ⟨hq, by simp [ho]⟩, hd⟩
  -- after the join
  have hVt : V th.there := (hV _).2 ⟨by omega, by omega, fun hd => by
    rcases (hD _).1 hd with h | ⟨d, hd', h⟩
    · omega
    · have := hothk d hd'; omega, fun hM => by have := (B.new _ hM).1; omega⟩
  have hVn : ∀ x, V x → x ≠ E ∧ x ≠ E' ∧ x ≠ s.g.bo + 2 := by
    intro x hx
    have := ((hV x).1 hx).2.1
    omega
  have hVcase : ∀ x, V x → ((ga.bo ≤ x ∧ x < hi) ∨ Ent x) ∨ (x < gF.bo ∧ ∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) := by
    intro x hx
    obtain ⟨h1, _, h3', _⟩ := (hV x).1 hx
    by_cases hlt : x < gF.bo
    · by_cases he : Ent x
      · exact Or.inl (Or.inr he)
      · right
        refine ⟨hlt, fun d hd => ?_⟩
        have a : x ≠ d.kid c := fun e => he ((hEnt x).2 ⟨d, hd, e⟩)
        have b : x ≠ d.other c := fun e => h3' ((hD x).2 (Or.inr ⟨d, hd, e⟩))
        rcases kid_other c d with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · rw [k1] at a; rw [k2] at b; exact ⟨a, b⟩
        · rw [k1] at a; rw [k2] at b; exact ⟨b, a⟩
    · rcases hcover x (by omega) h1 with h | h
      · exact Or.inl (Or.inl h)
      · exact (h3' ((hD x).2 (Or.inl h))).elim
  have hVk : ∀ x b, V x → HoonMap.get sM.g.blocks x = some b → ∀ k ∈ blobRegs b, ¬ Key (!y) k := by
    intro x b hx hb k hk hKy
    obtain ⟨d, tag, hmk, _⟩ := (hKey _ k).1 hKy
    have hr := (hMade (!y) k _ hmk).2
    rw [if_neg (by cases y <;> simp)] at hr
    rw [hblQ x ((hV x).1 hx).1] at hb
    rcases hVcase x hx with hw' | ⟨hlt, hnk⟩
    · rcases B.names x b hw' hb k hk with h | h
      · omega
      · have := hGr k h; omega
    · rw [hrawF x hlt hnk] at hb
      have := blobRegs_lt hokF hb k hk
      have : k < gF.re := this
      omega
  have hVd : ∀ x b, V x → HoonMap.get sM.g.blocks x = some b → ∀ e ∈ W, e.2.1 = y → e.1 ∉ Opt.blockDefs b := by
    intro x b hx hb e he hey hdef
    rw [hblQ x ((hV x).1 hx).1] at hb
    exact ((hV x).1 hx).2.2.2 (B.n2 e.1 ((hWside e he).1 hey) x b hb hdef)
  have hVrq : ∀ q ∈ rq, V q.o → ∀ r ∈ flattenNeed q.sur.ned, r < sM.g.re ∧ ∀ e ∈ W, e.2.1 = y → r ≠ e.1 := by
    intro q hq hVq r hr
    obtain ⟨h1, _, h3', h4⟩ := (hV _).1 hVq
    obtain ⟨a, _, cc⟩ := hrqc q hq (Or.inl h1) (fun h => h3' ((hD _).2 h)) r hr
    refine ⟨by rw [hreM]; exact a, fun e he hey heq => ?_⟩
    rcases cc (by rw [heq]; exact (hWside e he).1 hey) with h | h
    · exact h4 h
    · omega
  have hVcl : ∀ x b, V x → HoonMap.get (unpM sM.g) x = some b → (∀ t' ∈ finTargets b.fin, V t') ∨
      ∃ z o, b = ⟨[], [], Termin.brz s.g.re z o⟩ ∧ V (if c = A 0 then z else o).there := by
    intro x b hx hb
    obtain ⟨h1, h2, h3', h4⟩ := (hV x).1 hx
    have hbQ : HoonMap.get (unpM sQ.g) x = some b := by
      rw [hsM, sixMid_get, if_neg (by omega), if_neg (by omega)] at hb; exact hb
    have hVlow : ∀ t, t < gF.bo → ¬ ((s.g.bo ≤ t ∧ t < s.g.bo + 3) ∨ ∃ d ∈ L, t = d.other c) → V t :=
      fun t ht hn => (hV t).2 ⟨by omega, fun h => hn (Or.inl h), fun hd => by
        rcases (hD t).1 hd with h | h
        · omega
        · exact hn (Or.inr h), fun hM => by have := (B.new t hM).1; omega⟩
    rcases hVcase x hx with hw' | ⟨hlt, hnk⟩
    · left
      rw [get_unpM] at hbQ
      cases hraw' : HoonMap.get sQ.g.blocks x with
      | none => rw [hraw'] at hbQ; cases hbQ
      | some b0 =>
        rw [hraw'] at hbQ
        simp only [Option.map_some, Option.some.injEq] at hbQ
        subst hbQ
        intro t' ht'
        rw [show (renBlob (unproxy sQ.g.cond) b0).fin = renFin (unproxy sQ.g.cond) b0.fin from rfl,
          finTargets_renFin] at ht'
        rcases B.side x b0 h4 hw' hraw' t' ht' with h | ⟨e, be, hEe, hbe, hte⟩
        · exact (hV t').2 ⟨by omega, by omega, fun hd => by
            rcases (hD t').1 hd with h' | ⟨d, hd', h'⟩
            · omega
            · have := hothk d hd'; omega, B.closed x b0 h4 hraw' t' ht'⟩
        · obtain ⟨d, hd, hed⟩ := (hEnt e).1 hEe
          rw [hold _ hEe, hed] at hbe
          have hbarg : t' = d.barg := by
            obtain ⟨k0b, k1b⟩ := F.raw_kids hd
            rcases kid_other c d with ⟨k1, _⟩ | ⟨k1, _⟩
            · rw [k1, k0b] at hbe; cases hbe; simpa [finTargets] using hte
            · rw [k1, k1b] at hbe; cases hbe; simpa [finTargets] using hte
          rw [hbarg]
          have hbl := (F.lab hd).2 d.barg (by simp [LinkD.news])
          refine hVlow _ hbl.2 (fun hn => ?_)
          rcases hn with hn | ⟨d', hd', hn⟩
          · omega
          · have hdd : d = d' := news_inj L _ F.spun.valid hd hd' d.barg (by simp [LinkD.news])
              (by rw [hn]; exact other_mem_news c d')
            rw [← hdd] at hn
            obtain ⟨a1, a2, _⟩ := (F.lab hd).1.ne
            unfold LinkD.other at hn
            split at hn <;> omega
    · rw [hfrU x hlt hnk] at hbQ
      have hnD : ¬ ((s.g.bo ≤ x ∧ x < s.g.bo + 3) ∨ ∃ d ∈ L, x = d.other c) := fun h => by
        rcases h with h | ⟨d, hd, h⟩
        · exact h2 h
        · exact h3' ((hD x).2 (Or.inr ⟨d, hd, h⟩))
      have hcl : ∀ t ∈ finTargets b.fin, t < gF.bo := unpM_closed hokF x b hlt hbQ
      rcases F.taken hok hG c x b hbQ hnD with h | ⟨z, o, e, h⟩
      · exact Or.inl (fun t' ht' => hVlow t' (hcl t' ht') (h t' ht'))
      · exact Or.inr ⟨z, o, e, hVlow _ (hcl _ (by rw [e]; exact finTargets_brz_mem _ c z o)) h⟩
  -- the register forked on
  have hthisw : ∀ x b, ((ga.bo ≤ x ∧ x < hi) ∨ Ent x) → HoonMap.get sQ.g.blocks x = some b →
      s.g.re ∉ Opt.blockDefs b := fun x b hw' hb hdef => by
    rcases B.names x b hw' hb _ (blockDefs_sub hdef) with h | h
    · omega
    · have := (hGr _ h).1; omega
  have hrcb : ∀ x b, (Mts x ∨ V x) → HoonMap.get sM.g.blocks x = some b → s.g.re ∉ Opt.blockDefs b := by
    intro x b hx hb hdef
    rcases hx with hx | hx
    · rcases (hMts x).1 hx with hM | h | h
      · rw [hblQ x (by have := (B.new x hM).2; omega)] at hb
        exact hthisw x b (Or.inl (B.new x hM)) hb hdef
      · rw [h, hbyb] at hb; cases hb; simp [Opt.blockDefs] at hdef
      · rw [h, hbE] at hb; cases hb; simp [Opt.blockDefs] at hdef
    · rw [hblQ x ((hV x).1 hx).1] at hb
      rcases hVcase x hx with hw' | ⟨hlt, hnk⟩
      · exact hthisw x b hw' hb hdef
      · rw [hrawF x hlt hnk] at hb
        exact F.raw_keeps hok hG x b hb hdef
  have hrcp : s.g.re ∉ flattenNeed laz.sure.ned := fun h =>
    Nat.lt_irrefl _ (hG.regs _ (mem_lazyRegs.2 (Or.inl h)))
  have hrcq : ∀ q ∈ rq, (Mts q.o ∨ V q.o) → s.g.re ∉ flattenNeed q.sur.ned := by
    intro q hq hx hr
    have key : (q.o < sQ.g.bo ∨ q.o = yb) ∧ ¬ D q.o := by
      rcases hx with hx | hx
      · rcases (hMts _).1 hx with hM | h | h
        · have := B.new _ hM
          exact ⟨Or.inl (by omega), fun hd => by
            rcases (hD _).1 hd with h' | ⟨d, hd', h'⟩
            · omega
            · have := hothk d hd'; omega⟩
        · exact ⟨Or.inr h, fun hd => by
            rcases (hD _).1 hd with h' | ⟨d, hd', h'⟩
            · omega
            · have := hothk d hd'; omega⟩
        · exact ⟨Or.inl (by omega), fun hd => by
            rcases (hD _).1 hd with h' | ⟨d, hd', h'⟩
            · omega
            · have := hothk d hd'; omega⟩
      · obtain ⟨h1, _, h3', _⟩ := (hV _).1 hx
        exact ⟨Or.inl h1, h3'⟩
    exact (hrqc q hq key.1 (fun h => key.2 ((hD _).2 h)) _ hr).2.1 rfl
  -- the `def`s passed are defined on every way to the end block
  have hdef : ∀ e ∈ W, e.2.1 = y → (HoonMap.get m e.1).isSome = true ∨
      DefTo sM.g.blocks R (· = E) e.1 (jmp0 yb).there := by
    intro e he hey
    right
    show DefTo sM.g.blocks R (· = E) e.1 yb
    have hD0 := B.dfm e.1 ((hWside e he).1 hey)
    by_cases hPy : R yb e.1
    · exact DefTo.here hbyb (Or.inr hPy)
    · refine DefTo.step hbyb (show ¬ yb = E by omega) (fun t ht => ?_)
      simp only [finTargets, List.mem_singleton] at ht
      rw [ht]
      refine DefTo.congr_on (fun z => M z ∨ z = E) ?_ ?_ ?_ hD0 B.th
      · intro z b hC hb hne t' ht'
        rcases hC with hC | hC
        · exact B.into z b hC hb t' ht'
        · exact (hne hC).elim
      · intro z b hC hb
        rw [hblQ z (by
          rcases hC with hC | hC
          · have := (B.new z hC).2; omega
          · omega)]
        exact hb
      · intro z _ hr
        rcases hreq z e.1 hr with h | ⟨_, h⟩
        · exact (hRd z e.1).2 h
        · exact (hPy ((hRd yb e.1).2 h)).elim
  have hproxM : Prox sM.g := by
    intro x b hb r hr
    rw [hcoM]
    rw [hblM] at hb
    split at hb
    · cases hb; simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, ha1] at hr
    · split at hb
      · cases hb; simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, ha0] at hr
      · exact hproxQ x b hb r hr
  exact thread_state y c Key Mts V E E' (s.g.bo + 2) th.there ((flattenNeed nE).map some)
    (flattenNeed laz.sure.ned) R (fun x b hb => blobRegs_lt hokM hb) hokM.cond hproxM
    (fun k e h => by rw [hcoM] at h ⊢; exact hprox2 k e h) hw SO.nd hkey hnokey hbE hbE' ej hbJ' hraw hrqJ
    ((hMts E).2 (Or.inr (Or.inr rfl))) hMn hMk hMin hRR hVt hVn hVk hVd hVrq hVcl hrcb hrcp hrcq st m tr
    (jmp0 yb) ((hMts _).2 (Or.inr (Or.inl rfl))) hm hdef

end Formalization.SkaModel.RunSpec
