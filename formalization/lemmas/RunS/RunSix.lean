import lemmas.RunS.RunCopyLaw
import lemmas.RunS.RunVwSix
import lemmas.RunS.RunVwCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%6 p q r]` toward a goal without a need (track RN1, 2026-12-15)

The case `[%6 *]` of `$` of `+run` for a goal `%done` or `%pick`, `mono` `|` (`runLCS2`) and `mono` `&`
(`runLCHR`), on the compiler of the lax join (the flat lazy need).

**`six_flat`**, **`six_flat_H`**: (RUN) for `[%6 p q r]` toward every goal without a need (`RunLawGA`) from (RUN)
for `p`, `q` and `r`, with no other premise.

**`six_tail`**: the part of the case after its two branches, proved once for every goal; the case under
`[%next ..]` (`RunSixNext.lean`) reads it too.

The steps of the model:
* `nex-1`, `nex-0` from `$` on `r` and on `q` toward the goal itself.
* The blocks `yes` and `nuh`, empty hops to `then.nex-0` and `then.nex-1`, and the need of the fork
  (`sideNeed`): no sure part, and for each branch (`+side`) its sure need as the entry of its block (unless it
  asks for nothing) and its entries.
* `$` on `p` toward `[%pick yes nuh]`.  The need of the fork rides on that run.
* `(copy nex-cond lazy)`.  No block holds an entry of both needs, so `+copy-lazy` merges the sure needs only.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## Requests at soft labels, by the calls that the labels name -/

theorem labs_sofp {s' s : GenSf TM} (h : s'.sofp = s.sofp) (L : List Req) : labs s' L = labs s L := by
  unfold labs; rw [h]

theorem mem_labs {s : GenSf TM} {L : List Req} {q : Req} (h : q ∈ labs s L) : q ∈ L := (List.mem_filter.1 h).1

theorem labs_about {s : GenSf TM} {t : Nat} (h : HoonMap.get s.sofp t = none) (v : Noun) (l : Lazy LS) (f : Form) :
    labs s (about v t l f) = labs s (entries v l f) := by
  rw [about_eq]
  show labs s ([⟨t, l.sure, v, f⟩] ++ entries v l f) = _
  rw [labs_append, labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact h), List.nil_append]

/-- A request of the riders at the block `t` is at `t` or is the request of an entry. -/
theorem mem_riders {t : Nat} {rs : List Rider} {q : Req} (h : q ∈ riders t rs) : q.o = t ∨ q ∈ ridersE rs := by
  simp only [riders, List.mem_flatMap] at h
  obtain ⟨r, hr, hq⟩ := h
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact Or.inl rfl
  · exact Or.inr (by simp only [ridersE, List.mem_flatMap]; exact ⟨r, hr, hq⟩)

/-- The soft call that a soft label names has the block of its bond below `bo-gen`. -/
theorem StOK.lab_lt {s : GenSf TM} (hok : StOK s) {l : Nat} {p : SoftPart} (hp : HoonMap.get s.sofp l = some p) :
    p.o < s.g.bo := by
  have := hok.sofp l p hp
  cases he : HoonMap.get s.soft p.o with
  | none => rw [he] at this; cases this
  | some e => exact hok.key_lt he

/-- No request of the list is at a soft label of the call `o`. -/
theorem atBond_nil {s : GenSf TM} {L : List Req} {o : Nat}
    (h : ∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ o) : L.filter (atBond s o) = [] :=
  List.filter_eq_nil_iff.2 fun q hq => by
    unfold atBond
    cases hp : HoonMap.get s.sofp q.o with
    | none => simp
    | some p => simpa using h q hq p hp

/-- Two states with the same soft labels at the blocks of the requests read the requests the same. -/
theorem pend_congr {s' s : GenSf TM} {L : List Req}
    (h : ∀ q ∈ L, HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o) (o : Nat) : pend s' L o = pend s L o := by
  unfold pend
  rw [List.filter_congr (fun q hq => (by simp only [atBond, h q hq] : atBond s' o q = atBond s o q))]
  exact mapM_congr_mem (fun q hq => by simp only [takePend, h q (List.mem_filter.1 hq).1])

/-- Requests at no soft label of the call `o` do not count. -/
theorem pend_skip {s : GenSf TM} (A E F : List Req) (o : Nat) (hE : E.filter (atBond s o) = []) :
    pend s (A ++ (E ++ F)) o = pend s (A ++ F) o := by
  unfold pend; simp only [List.filter_append, hE, List.nil_append]

/-- Two groups of requests change places when one of them has no request at a soft label of the call. -/
theorem pend_swap {s : GenSf TM} (A B C D : List Req) (o : Nat)
    (h : B.filter (atBond s o) = [] ∨ C.filter (atBond s o) = []) :
    pend s (A ++ (B ++ (C ++ D))) o = pend s (A ++ (C ++ (B ++ D))) o := by
  unfold pend
  simp only [List.filter_append]
  rcases h with h | h <;> rw [h] <;> simp

/-- A group of requests moves behind two others when it, or both of them, have no request at a soft label of the
call. -/
theorem pend_rot {s : GenSf TM} (A B C D : List Req) (o : Nat)
    (h : A.filter (atBond s o) = [] ∨ (B.filter (atBond s o) = [] ∧ C.filter (atBond s o) = [])) :
    pend s (A ++ (B ++ (C ++ D))) o = pend s (B ++ (C ++ (A ++ D))) o := by
  unfold pend
  simp only [List.filter_append]
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; simp
  · rw [h1, h2]; simp

/-- The hooks of a state with the soft calls, soft labels and proxies of another, under requests that the calls
read the same. -/
theorem HSame.of_pend {s' s : GenSf TM} {rq' rq : List Req} (h1 : s'.soft = s.soft) (h2 : s'.sofp = s.sofp)
    (h3 : s'.g.cond = s.g.cond) {o : Nat} (hp : pend s rq' o = pend s rq o) : HSame s' s rq' rq o :=
  ⟨by rw [h1], fun _ _ => ⟨fun _ _ => by rw [h3], by rw [pend_sofp h2, hp]⟩⟩

theorem RunNexS_eta (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (f : Form) (more : List Req)
    (h : nex.th.args = []) :
    RunNexS (gul := gul) w s nex v f more = RunS (gul := gul) w s ⟨[], nex.th.there⟩ (about v nex.th.there nex.laz f ++ more) := by
  unfold RunNexS
  rw [← jmp_eta nex.th h]

/-- A block or a soft label of the state before a call toward a goal without a need is one of the state
after. -/
theorem Post.entAt {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hok : StOK sa) {o : Nat} (h : EntAt sa o) : EntAt sb o := by
  have ho := h.lt hok
  rcases h with ⟨hb, hs⟩ | hl
  · exact Or.inl ⟨by rw [P.frame o ho]; exact hb, by rw [P.soft_old o ho]; exact hs⟩
  · exact Or.inr (by rw [P.sofp_old o ho]; exact hl)

/-! ## `+copy` reading `sofp.gen` -/

/-- A step that reads a soft label and crashes on one goes on as for no label. -/
theorem Twin.sofpCrash {α : Type} {D : Nat → Prop} (o : Nat) {k : Option SoftPart → CMS TM α} {k0 : CM TM α}
    (h0 : Twin D (k Option.none) k0) (h1 : ∀ sp s, k (some sp) s = none) : Twin D (sofpGet o >>= k) k0 := by
  intro s a s' h hl
  have h' : k (HoonMap.get s.sofp o) s = some (a, s') := h
  cases hp : HoonMap.get s.sofp o with
  | none => rw [hp] at h'; exact h0 s a s' h' hl
  | some sp => rw [hp, h1] at h'; cases h'

/-- The gate of the `spin` of `+copy-lazy` reading `sofp.gen` is the gate: on a soft label it crashes. -/
theorem twin_mergeEntS {D : Nat → Prop} (idx : TM (LazyEnt LS)) (e : LazyEnt LS) :
    Twin D (mergeEntS idx e) (mergeEnt idx e) := by
  unfold mergeEntS mergeEnt
  cases HoonMap.get idx e.o with
  | none => exact Twin.pure e
  | some m => exact Twin.sofpCrash e.o (Twin.lift _) (fun sp s => rfl)

theorem twin_mergeEntsS {D : Nat → Prop} (idx : TM (LazyEnt LS)) :
    ∀ (l : List (LazyEnt LS)), Twin D (mergeEntsS idx l) (mergeEnts idx l)
  | [] => Twin.pure []
  | e :: rest => Twin.bind (twin_mergeEntS idx e) fun e' => Twin.bind (twin_mergeEntsS idx rest) fun r =>
      Twin.pure (e' :: r)

/-- **`+copy` reading `sofp.gen` is `+copy`**: where a block that holds an entry of both needs is a soft label
it crashes. -/
theorem twin_copyLS {D : Nat → Prop} (first : NextL LS) (second : Lazy LS) :
    Twin D (copyLS first second) (copyL first second) := by
  unfold copyLS copyL
  refine Twin.bind (Twin.lift _) (fun o => Twin.bind ?_ (fun laz => Twin.pure _))
  unfold copyLazyLS copyLazyL
  refine Twin.bind (Twin.lift _) (fun p => ?_)
  obtain ⟨ned, ops⟩ := p
  refine Twin.bind (Twin.lift _) (fun _ => ?_)
  simp only
  split
  · exact Twin.pure _
  · split
    · exact Twin.pure _
    · split
      · exact Twin.crash
      · exact Twin.bind (twin_mergeEntsS _ _) (fun m => Twin.pure _)

/-- What a consumer reads off a twin that reads no soft label: the step is the step of `CM`, lifted. -/
theorem Twin.toLift {α : Type} {f : CMS TM α} {f0 : CM TM α} (hT : Twin (fun _ => False) f f0) {s s' : GenSf TM}
    {a : α} (h : f s = some (a, s')) : liftS f0 s = some (a, s') := by
  obtain ⟨h1, h2, h3⟩ := hT s a s' h (fun _ hf => hf.elim)
  unfold liftS
  rw [h3]
  obtain ⟨g', so, sp⟩ := s'
  simp only at h1 h2
  subst h1 h2
  rfl

/-! ## The state between the branches and the test -/

/-- The state after the blocks `yes` and `nuh` and their tags. -/
def sixMid (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : GenSf TM :=
  tagS (tagS (emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) s.g.bo region) (s.g.bo + 1) region

theorem sixMid_get (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (unpM (sixMid s j0 j1 region).g) o =
      if o = s.g.bo + 1 then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop j1⟩)
      else if o = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop j0⟩)
      else HoonMap.get (unpM s.g) o := by
  show HoonMap.get (unpM (emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩).g) o = _
  rw [get_unpM_emitS, get_unpM_emitS]
  rfl

/-- A target of the goal `%pick` of two blocks. -/
theorem pickT_new {a b t : Nat} (h : PickT (CGoalL.pick (jmp0 a) (jmp0 b) : CGoalL LS) t) : t = a ∨ t = b := h

/-- (JUMPS) of the two blocks of the test. -/
theorem sixMid_defs (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (R : Nat → Prop) :
    Defs s (sixMid s j0 j1 region) R :=
  fun _ _ _ h => NoDef.same (s := emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩)
    ((h.emit _ (by simp [Opt.blockDefs])).emit _ (by simp [Opt.blockDefs])) rfl rfl rfl

theorem sixMid_jmps (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) :
    Jmps s (sixMid s j0 j1 region) (fun t => t = j0.there ∨ t = j1.there) :=
  fun t _ hn h => NoJmp.same (s := emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩)
    ((h.emit _ (by simp [finTargets]; exact fun e => hn (Or.inl e))).emit _
      (by simp [finTargets]; exact fun e => hn (Or.inr e))) rfl rfl

/-- (EPI-DOM) of the two blocks of the test: each hops to its target. -/
theorem sixMid_ej {s : GenSf TM} (h : StOK s) (j0 j1 : Jmp) (region : List Nat) (h0 : j0.there < s.g.bo)
    (h1 : j1.there < s.g.bo) (a0 : j0.args = []) (hs0 : HoonMap.get s.soft j0.there = none) :
    EJ s.g.bo s (sixMid s j0 j1 region) (fun t => t = j0.there ∨ t = j1.there) := by
  have a := StOK_emit h ⟨[], [], Termin.hop j0⟩ (by simp [finTargets]; exact h0) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a0]) (by simp [finTargets]; exact hs0)
  have e1 := EJ.emit h (T := fun t => t = j0.there ∨ t = j1.there) ⟨[], [], Termin.hop j0⟩
    (fun t ht => by simp [finTargets] at ht; exact Or.inr (Or.inl ht))
  have e2 := EJ.emit a (T := fun t => t = j0.there ∨ t = j1.there) ⟨[], [], Termin.hop j1⟩
    (fun t ht => by simp [finTargets] at ht; exact Or.inr (Or.inr ht))
  exact (e1.trans e2 (Nat.le_succ _)
    (fun t ht => Or.inl ⟨by rcases ht with e | e <;> rw [e] <;> assumption, ht⟩)).tail
    (sb' := sixMid s j0 j1 region) rfl rfl

/-- Nothing jumps to a new label behind the two blocks of the test. -/
theorem sixMid_noJmp {s : GenSf TM} (h : StOK s) (j0 j1 : Jmp) (region : List Nat) (h0 : j0.there < s.g.bo)
    (h1 : j1.there < s.g.bo) {t : Nat} (ht : s.g.bo ≤ t) : NoJmp (sixMid s j0 j1 region) t :=
  NoJmp.same (s := emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩)
    (((NoJmp.of_ge h ht).emit _ (by simp [finTargets]; omega)).emit _ (by simp [finTargets]; omega)) rfl rfl

/-- (EPI-DOM) of the two blocks of the test: each is behind no epilogue when its target is behind none. -/
theorem sixMid_born {s : GenSf TM} (h : StOK s) (j0 j1 : Jmp) (region : List Nat) (h0 : j0.there < s.g.bo)
    (h1 : j1.there < s.g.bo) (a0 : j0.args = []) (hs0 : HoonMap.get s.soft j0.there = none) {n : Nat}
    (b0 : BornP n s j0.there) (b1 : BornP n s j1.there) :
    BornP n (sixMid s j0 j1 region) s.g.bo ∧ BornP n (sixMid s j0 j1 region) (s.g.bo + 1) := by
  have a := StOK_emit h ⟨[], [], Termin.hop j0⟩ (by simp [finTargets]; exact h0) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a0]) (by simp [finTargets]; exact hs0)
  have e1 : BornP n (emitS s ⟨[], [], Termin.hop j0⟩) s.g.bo :=
    BornP.emit h b0 _ (fun t ht => by simp [finTargets] at ht; rw [ht]; exact ⟨h0, b0⟩)
  have b1' : BornP n (emitS s ⟨[], [], Termin.hop j0⟩) j1.there := BornP.emitOld h b1 h1 _
  have e2 : BornP n (emitS (emitS s ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) (s.g.bo + 1) :=
    BornP.emit a b1' _ (fun t ht => by
      simp [finTargets] at ht; rw [ht]; exact ⟨Nat.lt_succ_of_lt h1, b1'⟩)
  exact ⟨(BornP.emitOld a e1 (Nat.lt_succ_self _) _).tail (s' := sixMid s j0 j1 region) rfl rfl,
    e2.tail (s' := sixMid s j0 j1 region) rfl rfl⟩

theorem sixMid_ok {s : GenSf TM} (h : StOK s) (j0 j1 : Jmp) (region : List Nat) (h0 : j0.there < s.g.bo)
    (h1 : j1.there < s.g.bo) (a0 : j0.args = []) (a1 : j1.args = [])
    (hs0 : HoonMap.get s.soft j0.there = none) (hs1 : HoonMap.get s.soft j1.there = none) :
    StOK (sixMid s j0 j1 region) := by
  have a := StOK_emit h ⟨[], [], Termin.hop j0⟩ (by simp [finTargets]; exact h0) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a0]) (by simp [finTargets]; exact hs0)
  have b := StOK_emit a ⟨[], [], Termin.hop j1⟩
    (by simp [finTargets]; show j1.there < s.g.bo + 1; omega) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, a1]) (by simp [finTargets]; exact hs1)
  have d1 := b.dom.tagged s.g.bo region (fun b0 hb t' ht' => by
    have hb' : HoonMap.get (HoonMap.put (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop j0⟩) (s.g.bo + 1)
      ⟨[], [], Termin.hop j1⟩) s.g.bo = some b0 := hb
    rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl] at hb'
    cases hb'
    simp [finTargets] at ht'
    subst ht'; exact hs0) (fun k c hc => ⟨Nat.ne_of_lt (h.last_lt hc), h.plain_lt hc⟩)
  have d2 := d1.tagged (s.g.bo + 1) region (fun b0 hb t' ht' => by
    have hb' : HoonMap.get (HoonMap.put (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop j0⟩) (s.g.bo + 1)
      ⟨[], [], Termin.hop j1⟩) (s.g.bo + 1) = some b0 := hb
    rw [HoonMap.get_put, if_pos rfl] at hb'
    cases hb'
    simp [finTargets] at ht'
    subst ht'; exact hs1) (fun k c hc => ⟨Nat.ne_of_lt (Nat.lt_succ_of_lt (h.last_lt hc)),
      Nat.lt_succ_of_lt (h.plain_lt hc)⟩)
  refine ⟨b.nodrop, b.lab, b.acyc, b.defs, b.cond, b.uses, b.sofp, ?_, d2, ?_, b.zero⟩
  rotate_left
  · exact ⟨b.soft.key, b.soft.out, b.soft.regs, b.soft.req, b.soft.lab, b.soft.epi⟩
  exact
    (fun o t ht => by
      have ht' : HoonMap.get (HoonMap.put (HoonMap.put s.g.tags s.g.bo region) (s.g.bo + 1) region) o = some t := ht
      rw [HoonMap.get_put, HoonMap.get_put] at ht'
      show o < s.g.bo + 1 + 1
      by_cases h1' : o = s.g.bo + 1
      · omega
      · by_cases h2' : o = s.g.bo
        · omega
        · rw [if_neg h1', if_neg h2'] at ht'
          have := h.tagl o t ht'; omega)

theorem sixMid_tags (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (sixMid s j0 j1 region).g.tags o =
      if o = s.g.bo + 1 then some region else if o = s.g.bo then some region else HoonMap.get s.g.tags o := by
  show HoonMap.get (HoonMap.put (HoonMap.put s.g.tags s.g.bo region) (s.g.bo + 1) region) o = _
  rw [HoonMap.get_put, HoonMap.get_put]

/-- (BLK-SHAPE) `+sect` in the walk (the state of `sect_plain`): the blocks `yes` and `nuh` hop to the two ways
of the branches, without arguments.  Owed by the caller: the two targets are below `bo-gen` and have no parameter
if they are blocks (`Post.th_blk` of the two branches through `par_nil_of_unp`). -/
theorem sixMid_shape {s : GenSf TM} (h : BlkShape s) (hok : Lab s) {j0 j1 : Jmp}
    (region : List Nat) (a0 : j0.args = []) (a1 : j1.args = []) (l0 : j0.there < s.g.bo) (l1 : j1.there < s.g.bo)
    (b0 : ∀ b2, HoonMap.get s.g.blocks j0.there = some b2 → b2.par = [])
    (b1 : ∀ b2, HoonMap.get s.g.blocks j1.there = some b2 → b2.par = [])
    (c0 : CelLab s j0.there) (c1 : CelLab s j1.there) :
    BlkShape (sixMid s j0 j1 region) := by
  have h1 := h.emitHop hok [] a0 l0 b0 c0
  have L1 := hok.emitS (b := ⟨[], [], Termin.hop j0⟩)
    (fun t ht => by simp only [finTargets, List.mem_singleton] at ht; subst ht; exact l0)
  have h2 := h1.emitHop L1 [] (th := j1) a1 (by show j1.there < s.g.bo + 1; omega)
    (fun b2 h2 => b1 b2 (by rw [← get_emitS_lt s ⟨[], [], Termin.hop j0⟩ l1]; exact h2)) (c1.emitS_old l1 _)
  exact h2.same rfl

/-- (K) over the two hop blocks of `+sect`, and the two blocks are guarded (they have no op). -/
theorem sixMid_celKeep (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : CelKeep s (sixMid s j0 j1 region) :=
  fun o ho h => ((h.emitS_old ho ⟨[], [], Termin.hop j0⟩).emitS_old
    (show o < (emitS s ⟨[], [], Termin.hop j0⟩).g.bo from Nat.lt_succ_of_lt ho) ⟨[], [], Termin.hop j1⟩).same rfl

/-- (PAR-KEEP) over the two hop blocks of `+sect`, and the two blocks have no parameter. -/
theorem sixMid_parKeep (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : ParKeep s (sixMid s j0 j1 region) :=
  fun o ho h => ((h.emitS_old ho ⟨[], [], Termin.hop j0⟩).emitS_old
    (show o < (emitS s ⟨[], [], Termin.hop j0⟩).g.bo from Nat.lt_succ_of_lt ho) ⟨[], [], Termin.hop j1⟩).same rfl

theorem sixMid_par0 (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : NoPar (sixMid s j0 j1 region) s.g.bo :=
  ((NoPar.emitS_new s (b := ⟨[], [], Termin.hop j0⟩) rfl).emitS_old
    (show s.g.bo < (emitS s ⟨[], [], Termin.hop j0⟩).g.bo from Nat.lt_succ_self _) ⟨[], [], Termin.hop j1⟩).same rfl

theorem sixMid_par1 (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) :
    NoPar (sixMid s j0 j1 region) (s.g.bo + 1) :=
  (NoPar.emitS_new (emitS s ⟨[], [], Termin.hop j0⟩) (b := ⟨[], [], Termin.hop j1⟩) rfl).same rfl

theorem sixMid_cel0 (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) : CelLab (sixMid s j0 j1 region) s.g.bo :=
  ((CelLab.emitS_new s (b := ⟨[], [], Termin.hop j0⟩) opsCel_nil).emitS_old
    (show s.g.bo < (emitS s ⟨[], [], Termin.hop j0⟩).g.bo from Nat.lt_succ_self _) ⟨[], [], Termin.hop j1⟩).same rfl

theorem sixMid_cel1 (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) :
    CelLab (sixMid s j0 j1 region) (s.g.bo + 1) :=
  (CelLab.emitS_new (emitS s ⟨[], [], Termin.hop j0⟩) (b := ⟨[], [], Termin.hop j1⟩) opsCel_nil).same rfl

/-- The blocks `yes` and `nuh` are a goal `%pick` of the state `sixMid`. -/
theorem sixMid_goal {s : GenSf TM} (hok : StOK s) (j0 j1 : Jmp) (region : List Nat) :
    GoalOK (sixMid s j0 j1 region) (CGoalL.pick (jmp0 s.g.bo) (jmp0 (s.g.bo + 1)) : CGoalL LS) :=
  ⟨rfl, rfl,
    ⟨_, by show HoonMap.get (unpM (sixMid s j0 j1 region).g) s.g.bo = _
           rw [sixMid_get, if_neg (by omega), if_pos rfl], rfl⟩,
    ⟨_, by show HoonMap.get (unpM (sixMid s j0 j1 region).g) (s.g.bo + 1) = _
           rw [sixMid_get, if_pos rfl], rfl⟩,
    hok.soft_none (Nat.le_refl _), hok.soft_none (Nat.le_succ _), sixMid_cel0 s j0 j1 region,
    sixMid_cel1 s j0 j1 region⟩

/-! ## The need of the fork -/

/-- The need of the fork of two branches (`+side` twice, the fork named by the block of its yes branch): no sure
part; the sure need of each branch as the entry of its block, unless it asks for nothing, and the entries of the
branch. -/
def sideNeed (yes nuh : Nat) (l0 l1 : Lazy LS) : Lazy LS :=
  ⟨Sure.bunt, Lazy.side yes true yes l0 ++ Lazy.side yes false nuh l1⟩

theorem entries_side (v : Noun) (f : Form) (fk : Nat) (y : Bool) (o : Nat) (l : Lazy LS) :
    (Lazy.side fk y o l).map (fun e => (⟨e.o, e.sure, v, f⟩ : Req)) =
      (if sureEmpty l.sure then [] else [⟨o, l.sure, v, f⟩]) ++ entries v l f := by
  unfold Lazy.side entIf entries
  rw [List.map_append, List.map_map]
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The requests of the entries of the need of the fork. -/
theorem entries_sideNeed (v : Noun) (f : Form) (yes nuh : Nat) (l0 l1 : Lazy LS) :
    entries v (sideNeed yes nuh l0 l1) f =
      ((if sureEmpty l0.sure then [] else [⟨yes, l0.sure, v, f⟩]) ++ entries v l0 f) ++
      ((if sureEmpty l1.sure then [] else [⟨nuh, l1.sure, v, f⟩]) ++ entries v l1 f) := by
  show (Lazy.side yes true yes l0 ++ Lazy.side yes false nuh l1).map _ = _
  rw [List.map_append, entries_side, entries_side]

theorem mem_sideNeed {v : Noun} {f : Form} {yes nuh : Nat} {l0 l1 : Lazy LS} {q : Req}
    (h : q ∈ entries v (sideNeed yes nuh l0 l1) f) :
    q = ⟨yes, l0.sure, v, f⟩ ∨ q ∈ entries v l0 f ∨ q = ⟨nuh, l1.sure, v, f⟩ ∨ q ∈ entries v l1 f := by
  rw [entries_sideNeed] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact Or.inl (List.mem_singleton.1 h)
    · exact Or.inr (Or.inl h)
  · rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.1 h)))
    · exact Or.inr (Or.inr (Or.inr h))

/-- An entry of the need of the fork: the sure part of a branch at its block, or an entry of a branch. -/
theorem mem_sideNeed_ents {yes nuh : Nat} {l0 l1 : Lazy LS} {e : LazyEnt LS}
    (h : e ∈ (sideNeed yes nuh l0 l1).ents) :
    (e.o = yes ∧ e.sure = l0.sure) ∨ (∃ e0 ∈ l0.ents, e.o = e0.o ∧ e.sure = e0.sure) ∨
      (e.o = nuh ∧ e.sure = l1.sure) ∨ (∃ e0 ∈ l1.ents, e.o = e0.o ∧ e.sure = e0.sure) := by
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) (sideNeed yes nuh l0 l1) whole :=
    List.mem_map.2 ⟨e, h, rfl⟩
  rcases mem_sideNeed hq with h1 | h1 | h1 | h1
  · injection h1 with a b
    exact Or.inl ⟨a, b⟩
  · obtain ⟨e0, he0, heq⟩ := List.mem_map.1 h1
    injection heq with a b
    exact Or.inr (Or.inl ⟨e0, he0, a.symm, b.symm⟩)
  · injection h1 with a b
    exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
  · obtain ⟨e0, he0, heq⟩ := List.mem_map.1 h1
    injection heq with a b
    exact Or.inr (Or.inr (Or.inr ⟨e0, he0, a.symm, b.symm⟩))

/-- **The entries of the need of the fork, for the view** (`ForkEnts` of `RunVwSix.lean`): every entry of a
branch is in it at its place with its need (`+side` changes the way only); an entry of it is the sure need of a
branch at its hop block or an entry of a branch; the sure need of a branch that names a register is in it. -/
theorem sideNeed_forkEnts (yes : Nat) (l0 l1 : Lazy LS) :
    Total.ForkEnts yes l0.ents l1.ents (sideNeed yes (yes + 1) l0 l1).ents l0.sure l1.sure := by
  have hS : (sideNeed yes (yes + 1) l0 l1).ents =
      (entIf yes [(yes, true)] l0.sure ++ l0.ents.map fun e => { e with way := (yes, true) :: e.way }) ++
        (entIf (yes + 1) [(yes, false)] l1.sure ++ l1.ents.map fun e => { e with way := (yes, false) :: e.way }) :=
    rfl
  have hE : ∀ (sur : Sure LS), ∀ r ∈ flattenNeed sur.ned, ¬ sureEmpty sur = true := fun sur r hr hs => by
    have hned : sur.ned = Need.none := by
      simp only [sureEmpty, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1
    rw [hned] at hr
    simp [flattenNeed] at hr
  refine ⟨fun e he => ?_, fun e' he' => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hS]
    rcases List.mem_append.1 he with h | h
    · exact ⟨{ e with way := (yes, true) :: e.way },
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, h, rfl⟩)), rfl, rfl⟩
    · exact ⟨{ e with way := (yes, false) :: e.way },
        List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨e, h, rfl⟩)), rfl, rfl⟩
  · rcases mem_sideNeed_ents he' with h | ⟨e0, he0, a, c⟩ | h | ⟨e0, he0, a, c⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨e0, List.mem_append_left _ he0, a.symm, c.symm⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e0, List.mem_append_right _ he0, a.symm, c.symm⟩)
  · refine ⟨⟨yes, [(yes, true)], l0.sure⟩, ?_, rfl, rfl⟩
    rw [hS]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [entIf, if_neg (hE l0.sure r hr)]
    exact List.mem_singleton.2 rfl
  · refine ⟨⟨yes + 1, [(yes, false)], l1.sure⟩, ?_, rfl, rfl⟩
    rw [hS]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    rw [entIf, if_neg (hE l1.sure r hr)]
    exact List.mem_singleton.2 rfl

/-- The view of the state behind the two hop blocks: the tags are not read. -/
theorem sixMid_view (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (ents : List (LazyEnt LS)) :
    Total.viewE ents (sixMid s j0 j1 region) = Total.viewE ents (Total.mid2 s j0 j1) :=
  Total.viewE_eq rfl rfl rfl rfl

/-- The blocks of the entries of the need of the fork. -/
theorem sideNeed_blocks {v : Noun} {f : Form} {yes nuh : Nat} {l0 l1 : Lazy LS} {q : Req}
    (h : q ∈ entries v (sideNeed yes nuh l0 l1) f) :
    q.o = yes ∨ q.o = nuh ∨ q ∈ entries v l0 f ∨ q ∈ entries v l1 f := by
  rcases mem_sideNeed h with h | h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Requests that do nothing, in front. -/
theorem reqEq_noop {pre E : List Req} (h : ∀ q ∈ pre, ∀ m, fillReq m q = some m) : ReqEq (pre ++ E) E := by
  intro x m
  rw [List.filter_append]
  exact fills_noop _ _ m (fun q hq => h q (List.mem_filter.1 hq).1)

theorem entIf_reqEq (o : Nat) (v : Noun) (f : Form) (l : Lazy LS) :
    ReqEq ((if sureEmpty l.sure then [] else [(⟨o, l.sure, v, f⟩ : Req)]) ++ entries v l f) (about v o l f) := by
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h, about_eq]
    exact (reqEq_noop (pre := [⟨o, l.sure, v, f⟩]) (E := entries v l f)
      (fun q hq m => by rw [List.mem_singleton.1 hq]; exact sureEmpty_noop _ h o v f m)).symm
  · rw [if_neg h]; exact ReqEq.refl _

/-- **The entries of the need of the fork do what the two needs do**, each sure need at the block of its
branch: a sure need that `+side` drops asks for nothing. -/
theorem side_reqEq (v : Noun) (f : Form) (yes nuh : Nat) (l0 l1 : Lazy LS) :
    ReqEq (entries v (sideNeed yes nuh l0 l1) f) (about v yes l0 f ++ about v nuh l1 f) := by
  rw [entries_sideNeed]
  exact ReqEq.append (entIf_reqEq yes v f l0) (entIf_reqEq nuh v f l1)

theorem entIf_regs (o : Nat) (l : Lazy LS) :
    regsOf ((if sureEmpty l.sure then [] else [(⟨o, l.sure, A 0, whole⟩ : Req)]) ++ entries (A 0) l whole) =
      lazyRegs l := by
  rw [lazyRegs_eq, regsOf_append]
  by_cases h : sureEmpty l.sure = true
  · rw [if_pos h]
    have hn : l.sure.ned = Need.none := by
      unfold sureEmpty at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    rw [hn]; rfl
  · rw [if_neg h]; simp [regsOf]

/-- The registers of the need of the fork are those of the two needs. -/
theorem sideNeed_regs (yes nuh : Nat) (l0 l1 : Lazy LS) :
    lazyRegs (sideNeed yes nuh l0 l1) = lazyRegs l0 ++ lazyRegs l1 := by
  rw [lazyRegs_eq, entries_sideNeed, regsOf_append, entIf_regs, entIf_regs]
  rfl

theorem mem_ents_o {l : Lazy LS} {x : Nat} (h : x ∈ l.ents.map (fun e => e.o)) :
    ∃ q ∈ entries (A 0) l whole, q.o = x := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩

/-! ## The steps of the model -/

/-- The steps between the branches and the test, as the model takes them. -/
def MidSteps (j0 j1 : Jmp) (region : List Nat) (s2 s5 : GenSf TM) (yes nuh : Nat) : Prop :=
  ∃ s3 s4 s4a, liftS (emit ⟨[], [], Termin.hop j0⟩) s2 = some (yes, s3) ∧
    liftS (emit ⟨[], [], Termin.hop j1⟩) s3 = some (nuh, s4) ∧
    liftS (setTag yes region) s4 = some ((), s4a) ∧ liftS (setTag nuh region) s4a = some ((), s5)

theorem MidSteps.soft {j0 j1 : Jmp} {region : List Nat} {s2 s5 : GenSf TM} {yes nuh : Nat}
    (h : MidSteps j0 j1 region s2 s5 yes nuh) : s5.soft = s2.soft := by
  obtain ⟨s3, s4, s4a, e1, e2, e3, e4⟩ := h
  rw [(liftS_soft e4).1, (liftS_soft e3).1, (liftS_soft e2).1, (liftS_soft e1).1]

/-- In a state that emits code they give `sixMid`. -/
theorem MidSteps.eval {j0 j1 : Jmp} {region : List Nat} {s2 s5 : GenSf TM} {yes nuh : Nat}
    (h : MidSteps j0 j1 region s2 s5 yes nuh) (hd : s2.g.drop = false) :
    yes = s2.g.bo ∧ nuh = s2.g.bo + 1 ∧ s5 = sixMid s2 j0 j1 region := by
  obtain ⟨s3, s4, s4a, e1, e2, e3, e4⟩ := h
  rw [emit_eq s2 _ hd] at e1
  cases e1
  rw [emit_eq (emitS s2 ⟨[], [], Termin.hop j0⟩) _ hd] at e2
  cases e2
  rw [setTag_eq (emitS (emitS s2 ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) _ _ hd] at e3
  cases e3
  rw [setTag_eq (tagS (emitS (emitS s2 ⟨[], [], Termin.hop j0⟩) ⟨[], [], Termin.hop j1⟩) _ _) _ _ hd] at e4
  cases e4
  exact ⟨rfl, rfl, rfl⟩

/-- The steps of the case before `+copy`: the two branches, the blocks `yes` and `nuh`, the test. -/
structure SixSteps (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) (nex1 : NextL LS) (s1 : GenSf TM) (nex0 : NextL LS)
    (s2 s5 : GenSf TM) (yes nuh : Nat) (nexCond : NextL LS) (s6 : GenSf TM) : Prop where
  h1 : rr goal region s0 = some (nex1, s1)
  h0 : rq goal region s1 = some (nex0, s2)
  hmid : MidSteps nex0.th nex1.th region s2 s5 yes nuh
  ha0 : nex0.th.args = []
  ha1 : nex1.th.args = []
  hc : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s5 = some (nexCond, s6)

/-- The case `[%6 p q r]` of the model under a goal without a need, step by step. -/
theorem six_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh nexCond s6,
      SixSteps (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) goal region s0 nex1 s1
        nex0 s2 s5 yes nuh nexCond s6 ∧
      copyLS nexCond (sideNeed yes nuh nex0.laz nex1.laz) s6 = some (nex, s7) := by
  cases goal
  case next laz th => cases hflat
  all_goals
    simp only [runLCS2] at h
    obtain ⟨nex1, s1, h1, h⟩ := bind_some h
    obtain ⟨nex0, s2, h0, h⟩ := bind_some h
    obtain ⟨yes, s3, hy, h⟩ := bind_some h
    obtain ⟨nuh, s4, hn, h⟩ := bind_some h
    obtain ⟨u1, s4a, ht1, h⟩ := bind_some h
    obtain ⟨u2, s5, ht2, h⟩ := bind_some h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [if_pos ha0] at h; cases h
    rw [if_neg ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [if_pos ha1] at h; cases h
    rw [if_neg ha1] at h
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hc⟩, h⟩

/-- The same at `mono` `&` (`runLCHR`): the last step is `+copy` on the code alone. -/
theorem six_steps_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh nexCond s6,
      SixSteps (runH env snd sup p) (runH env snd sup q) (runH env snd sup r) goal region s0 nex1 s1
        nex0 s2 s5 yes nuh nexCond s6 ∧
      liftS (copyL nexCond (sideNeed yes nuh nex0.laz nex1.laz)) s6 = some (nex, s7) := by
  cases goal
  case next laz th => cases hflat
  all_goals
    simp only [runH, runLCHR, runLCHG, runLCX] at h
    rw [liftS_bind] at h
    obtain ⟨nex1, s1, h1, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨nex0, s2, h0, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨yes, s3, hy, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨nuh, s4, hn, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨u1, s4a, ht1, h⟩ := bind_some h
    rw [liftS_bind] at h
    obtain ⟨u2, s5, ht2, h⟩ := bind_some h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [if_pos ha0] at h; simp [liftS] at h
    rw [if_neg ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [if_pos ha1] at h; simp [liftS] at h
    rw [if_neg ha1] at h
    rw [liftS_bind] at h
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hc⟩, h⟩

/-- `Fits` of a `%6` gives `Fits` of its three parts: the annotation of the `%6` holds those of the parts, on
the same subjects (through `%memo` and through a `%6` that `+know` folded). -/
theorem annot_six {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q r : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n6 p q r →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) ∧ (∃ d, Annot libT code P d r) := by
  induction h with
  | n6 hb hc hd => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩, ⟨_, hd⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a `%6` gives `Fits` of its three parts on the same subject. -/
theorem Fits.six {code : Bell → Option Nomm} {p q r : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n6 p q r) subj) : Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj ∧ Fits (gul := gul) code r subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, ⟨_, hAq⟩, _, hAr⟩ := annot_six hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj ∧ FolAt (gul := gul) code r subj := by
    simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2.1⟩, ⟨⟨P, _, hAr, hP⟩, hF'.2.2⟩⟩

theorem FitsS.six {code : Bell → Option Nomm} {sup : Option Nomm} {p q r : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) :
    FitsS (gul := gul) code sup p subj ∧ FitsS (gul := gul) code sup q subj ∧ FitsS (gul := gul) code sup r subj :=
  ⟨⟨h.1.six.1, h.2⟩, ⟨h.1.six.2.1, h.2⟩, ⟨h.1.six.2.2, h.2⟩⟩

/-! ## The two branches and the rest of the case

After its two branches, the case goes on in the same way under every goal: the blocks `yes` and `nuh`, the need of
the fork, the test toward `[%pick yes nuh]`, `+copy`.  `six_tail` is that part, once, for the goals without a need
and for the goal `%next` (`+sect`). -/

/-- What the two branches hand to the rest of the case: the state `s2` after both, from the state `s0` the case
began in, and their two `next`s.  Their targets are blocks without parameters; their entries are at blocks made
since `s0` and their registers were made since `s0`; no register is in both needs, none twice in one, none is a
proxy; no entry of one need is at the target of the other or at the block of an entry of the other; both needs
are tidy and keep (LAXIN). -/
structure Branches (s0 s2 : GenSf TM) (nex0 nex1 : NextL LS) : Prop where
  ok : StOK s2
  bo_le : s0.g.bo ≤ s2.g.bo
  re_le : s0.g.re ≤ s2.g.re
  keep : ∀ o, (HoonMap.get (unpM s0.g) o).isSome = true → (HoonMap.get (unpM s2.g) o).isSome = true
  a0 : nex0.th.args = []
  a1 : nex1.th.args = []
  b0 : ∃ b, HoonMap.get (unpM s2.g) nex0.th.there = some b ∧ b.par = []
  b1 : ∃ b, HoonMap.get (unpM s2.g) nex1.th.there = some b ∧ b.par = []
  e0 : ∀ q ∈ entries (A 0) nex0.laz whole, s0.g.bo ≤ q.o ∧ EntAt s2 q.o
  e1 : ∀ q ∈ entries (A 0) nex1.laz whole, s0.g.bo ≤ q.o ∧ EntAt s2 q.o
  /-- an old soft label is the same -/
  sofp_old : ∀ l, l < s0.g.bo → HoonMap.get s2.sofp l = HoonMap.get s0.sofp l
  /-- the soft labels of the no branch name calls with the block of the bond from `bo-gen` of `s0` to a block
  `mid`, those of the yes branch calls with the block of the bond from `mid` on -/
  labs : ∃ mid, s0.g.bo ≤ mid ∧
    (∀ q ∈ entries (A 0) nex1.laz whole, ∀ p, HoonMap.get s2.sofp q.o = some p → s0.g.bo ≤ p.o ∧ p.o < mid) ∧
    (∀ q ∈ entries (A 0) nex0.laz whole, ∀ p, HoonMap.get s2.sofp q.o = some p → mid ≤ p.o)
  x01 : ∀ q ∈ entries (A 0) nex1.laz whole, q.o ≠ nex0.th.there
  x10 : ∀ q ∈ entries (A 0) nex0.laz whole, q.o ≠ nex1.th.there
  xe : ∀ q ∈ entries (A 0) nex0.laz whole, ∀ e ∈ entries (A 0) nex1.laz whole, q.o ≠ e.o
  r0 : ∀ x ∈ lazyRegs nex0.laz, s0.g.re ≤ x ∧ x < s2.g.re
  r1 : ∀ x ∈ lazyRegs nex1.laz, s0.g.re ≤ x ∧ x < s2.g.re
  nd0 : (lazyRegs nex0.laz).Nodup
  nd1 : (lazyRegs nex1.laz).Nodup
  apart : ∀ x ∈ lazyRegs nex0.laz, x ∉ lazyRegs nex1.laz
  nc0 : ∀ x ∈ lazyRegs nex0.laz, HoonMap.get s2.g.cond x = none
  nc1 : ∀ x ∈ lazyRegs nex1.laz, HoonMap.get s2.g.cond x = none
  t0 : Tidy nex0.laz
  t1 : Tidy nex1.laz
  l0 : laxOK nex0.laz = true
  l1 : laxOK nex1.laz = true
  /-- (NORM-B), since 2026-12-23 (run 44) -/
  nb0 : NormB nex0.laz
  nb1 : NormB nex1.laz
  /-- the two targets are no blocks of a bond (since the fold of (DOM), 2026-12-16) -/
  ns0 : HoonMap.get s2.soft nex0.th.there = none
  ns1 : HoonMap.get s2.soft nex1.th.there = none
  /-- (ONCE) of the needs of the two branches -/
  o0 : Once s2 nex0.laz
  o1 : Once s2 nex1.laz
  /-- (OWN), since 2026-12-20: the frame, and the entries of the needs of the two branches -/
  owns : Owns s0 s2
  w0 : ∀ q ∈ entries (A 0) nex0.laz whole, Own s2 q.o
  w1 : ∀ q ∈ entries (A 0) nex1.laz whole, Own s2 q.o
  /-- (CEL-G), (CEL-KEEP), since 2026-12-23 (run 46): the goals of the two branches name guarded blocks; an
  old guarded block stays one over the two branches -/
  c0 : CelG s2 nex0.laz nex0.th
  c1 : CelG s2 nex1.laz nex1.th
  celK : CelKeep s0 s2
  parK : ParKeep s0 s2

/-- What the rest of the case hands back, from the state `s2` after the branches to `s7` with `nex`.  An old
block that holds no entry of the needs of the branches has the same open code; a new proxy has a tag that ends
in the region or is the tag of the block of such an entry. -/
structure Tail (s2 s7 : GenSf TM) (nex0 nex1 : NextL LS) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK s7
  bo_le : s2.g.bo ≤ s7.g.bo
  re_le : s2.g.re ≤ s7.g.re
  frame : ∀ o, o < s2.g.bo → (∀ q ∈ entries (A 0) nex0.laz whole, q.o ≠ o) →
    (∀ q ∈ entries (A 0) nex1.laz whole, q.o ≠ o) → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s2.g) o
  keep : ∀ o b, HoonMap.get (unpM s2.g) o = some b → ∃ b', HoonMap.get (unpM s7.g) o = some b' ∧ b'.par = b.par
  th_args : nex.th.args = []
  th_new : s2.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s7.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ x ∈ entries (A 0) nex.laz whole, EntAt s7 x.o ∧
    (s2.g.bo ≤ x.o ∨ ∃ e, (e ∈ entries (A 0) nex0.laz whole ∨ e ∈ entries (A 0) nex1.laz whole) ∧ e.o = x.o)
  regs : ∀ x ∈ lazyRegs nex.laz, x < s7.g.re ∧ (s2.g.re ≤ x ∨ x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s7.g.cond x = none
  cond : ∀ k e, HoonMap.get s7.g.cond k = some e → HoonMap.get s2.g.cond k = some e ∨
    (s2.g.re ≤ k ∧ (region <:+ e.2 ∨
      ∃ q, (q ∈ entries (A 0) nex0.laz whole ∨ q ∈ entries (A 0) nex1.laz whole) ∧
        HoonMap.get s2.g.tags q.o = some e.2))
  tags : ∀ o, o < s2.g.bo → HoonMap.get s7.g.tags o = HoonMap.get s2.g.tags o
  /-- a tag at an entry of the need handed back, or at the block of the bond of the soft call that the entry is
  a label of, ends in the region or is such a tag of an entry of a branch -/
  ent_tag : ∀ x ∈ entries (A 0) nex.laz whole, ∀ t, (HoonMap.get s7.g.tags x.o = some t ∨
      ∃ p, HoonMap.get s7.sofp x.o = some p ∧ HoonMap.get s7.g.tags p.o = some t) →
    region <:+ t ∨ ∃ e, (e ∈ entries (A 0) nex0.laz whole ∨ e ∈ entries (A 0) nex1.laz whole) ∧
      (HoonMap.get s2.g.tags e.o = some t ∨
        ∃ p, HoonMap.get s2.sofp e.o = some p ∧ HoonMap.get s2.g.tags p.o = some t)
  /-- an old block that is the block of the bond or the head of the soft call of an entry of the need handed back
  is that of an entry of a branch -/
  blk : ∀ o, o < s2.g.bo → SoftBlk s7 nex.laz o → SoftBlk s2 nex0.laz o ∨ SoftBlk s2 nex1.laz o
  lax : laxOK nex.laz = true
  norm : NormA nex.laz
  normB : NormB nex.laz
  keys : KeysOK nex.laz
  /-- the soft calls: an old soft call, an old soft label and an old proxy are the same; `then.nex` is no block
  of a bond; a soft label of the need handed back names a call opened since `s2`, or is a label of a branch -/
  soft_old : ∀ o, o < s2.g.bo → HoonMap.get s7.soft o = HoonMap.get s2.soft o
  sofp_old : ∀ l, l < s2.g.bo → HoonMap.get s7.sofp l = HoonMap.get s2.sofp l
  cond_old : ∀ k, k < s2.g.re → HoonMap.get s7.g.cond k = HoonMap.get s2.g.cond k
  th_soft : HoonMap.get s7.soft nex.th.there = none
  lab_new : ∀ x ∈ entries (A 0) nex.laz whole, ∀ p, HoonMap.get s7.sofp x.o = some p → s2.g.bo ≤ p.o ∨
    ∃ e, (e ∈ entries (A 0) nex0.laz whole ∨ e ∈ entries (A 0) nex1.laz whole) ∧ e.o = x.o
  /-- (JUMPS), since 2026-12-17: the two blocks of the test hop to the `then`s of the branches -/
  jumps : Jmps s2 s7 (fun t => t = nex0.th.there ∨ t = nex1.th.there)
  /-- (TH-NOJMP), since 2026-12-20: `then.nex`, the new block of `+copy`, is no jump target -/
  th_nojmp : NoJmp s7 nex.th.there
  /-- (DEFS) and (ONCE) -/
  defs : Defs s2 s7 (fun x => x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
  once : Once s7 nex.laz
  /-- (OWN), since 2026-12-20 -/
  own : OwnP s2 s7 nex
  /-- (EPI-DOM), since 2026-12-21 (run 34): the two blocks of the test hop to the `then`s of the branches -/
  edges : EJ s2.g.bo s2 s7 (fun t => t = nex0.th.there ∨ t = nex1.th.there)
  /-- (EPI-DOM), since 2026-12-21 (run 34): `then.nex` is behind no epilogue of a deferred `%mean` open at or
  above `n` when the `then`s of the two branches are behind none -/
  born : ∀ n, n ≤ s2.g.bo → BornP n s2 nex0.th.there → BornP n s2 nex1.th.there → BornP n s7 nex.th.there
  /-- (FAM-HOME), since 2026-12-22 (run 38): the rest of the case as a step of the families, toward the needs of
  BOTH branches -/
  fam : FamHome s2 → GFree s2 nex0.laz ∧ PendFam s2 nex0.laz → GFree s2 nex1.laz ∧ PendFam s2 nex1.laz →
    FamG s7 nex.laz ∧ FamFr s2 s7
  /-- (NAMES), since 2026-12-22 (run 38), proved at every site since run 39: the registers
  and the blocks of the entries of the needs of the two branches are excused -/
  names : Names s2 s7 (fun x => x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
    (fun o => ∃ q, (q ∈ entries (A 0) nex0.laz whole ∨ q ∈ entries (A 0) nex1.laz whole) ∧ q.o = o)
  /-- (CHAIN), since 2026-12-22 (run 40): the clause of the posts behind the rest of the case, when the `then`s
  of the two branches at or above `n` are `last` and `plain` of no open call -/
  chain : ∀ n, n ≤ s2.g.bo → ChainN n s2 →
    (n ≤ nex0.th.there → nex0.th.there < s2.g.bo → OwnLP s2 nex0.th.there) →
    (n ≤ nex1.th.there → nex1.th.there < s2.g.bo → OwnLP s2 nex1.th.there) → ChainN n s7
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s2 → BlkShape s7
  /-- (CEL-KEEP), (CEL-G), since 2026-12-23 (run 46) -/
  celKeep : CelKeep s2 s7
  parKeep : ParKeep s2 s7
  celG : CelG s7 nex.laz nex.th
  /-- the three view clauses of the rest of the case, since 2026-12-23 (track VL), toward the two sides of the
  branches (`Total.VwFork` of `RunVwSix.lean`); the scaffold is handed to the test's own field alone -/
  vw : Total.VwTodo → Total.VwFork s2 s7 nex0.laz.ents nex0.th.there (flattenNeed nex0.laz.sure.ned)
    nex1.laz.ents nex1.th.there (flattenNeed nex1.laz.sure.ned) nex

theorem Branches.eb0 {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) (v : Noun)
    (f : Form) (q : Req) (hq : q ∈ entries v nex0.laz f) : s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := B.e0 q' hq'
  rw [ho] at this
  exact ⟨this.1, EntAt.lt B.ok this.2⟩

theorem Branches.eb1 {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) (v : Noun)
    (f : Form) (q : Req) (hq : q ∈ entries v nex1.laz f) : s0.g.bo ≤ q.o ∧ q.o < s2.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := B.e1 q' hq'
  rw [ho] at this
  exact ⟨this.1, EntAt.lt B.ok this.2⟩

theorem ent_lazyRegs {v : Noun} {l : Lazy LS} {f : Form} {q : Req} (hq : q ∈ entries v l f) :
    ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs l := fun x hx => by
  obtain ⟨q', hq', _, hs⟩ := entries_o hq
  exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)

/-- The need of the fork of the two branches keeps the `%both` half of the normal form. -/
theorem Branches.normB {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) :
    NormB (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) :=
  normB_side s2.g.bo s2.g.bo (s2.g.bo + 1) B.nb0 B.nb1

/-- The need of the fork of the two branches is tidy and keeps (LAXIN). -/
theorem Branches.tidy {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) :
    Tidy (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) ∧
      laxOK (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) = true := by
  refine tidy_side s2.g.bo s2.g.bo (s2.g.bo + 1) B.t0 B.t1 B.l0 B.l1 ?_
  have lt0 : ∀ x ∈ nex0.laz.ents.map (fun e => e.o), x < s2.g.bo := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_ents_o hx
    exact (B.eb0 _ _ q hq).2
  have lt1 : ∀ x ∈ nex1.laz.ents.map (fun e => e.o), x < s2.g.bo := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_ents_o hx
    exact (B.eb1 _ _ q hq).2
  refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun h => Nat.lt_irrefl _ (lt0 _ h), keysOK_iff.1 B.t0.1⟩,
    List.nodup_cons.2 ⟨fun h => by have := lt1 _ h; omega, keysOK_iff.1 B.t1.1⟩, fun a ha b hb e => ?_⟩
  rcases List.mem_cons.1 ha with ha | ha
  · rcases List.mem_cons.1 hb with hb | hb
    · omega
    · have := lt1 _ hb; omega
  · rcases List.mem_cons.1 hb with hb | hb
    · have := lt0 _ ha; omega
    · obtain ⟨q, hq, rfl⟩ := mem_ents_o ha
      obtain ⟨q', hq', hqo⟩ := mem_ents_o hb
      exact B.xe q hq q' hq' (by rw [hqo]; exact e)

/-- The requests at soft labels of the need of the fork: those of the two needs. -/
theorem labs_sideNeed {s : GenSf TM} {yes nuh : Nat} (hy : HoonMap.get s.sofp yes = none)
    (hn : HoonMap.get s.sofp nuh = none) (v : Noun) (f : Form) (l0 l1 : Lazy LS) :
    labs s (entries v (sideNeed yes nuh l0 l1) f) = labs s (entries v l0 f) ++ labs s (entries v l1 f) := by
  rw [entries_sideNeed, labs_append, labs_append, labs_append]
  have a : labs s (if sureEmpty l0.sure then [] else [(⟨yes, l0.sure, v, f⟩ : Req)]) = [] :=
    labs_nil_of (fun q hq => by
      split at hq
      · cases hq
      · rw [List.mem_singleton.1 hq]; exact hy)
  have b : labs s (if sureEmpty l1.sure then [] else [(⟨nuh, l1.sure, v, f⟩ : Req)]) = [] :=
    labs_nil_of (fun q hq => by
      split at hq
      · cases hq
      · rw [List.mem_singleton.1 hq]; exact hn)
  rw [a, b, List.nil_append, List.nil_append]

set_option maxHeartbeats 1600000 in
/-- **The blocks `yes` and `nuh`** of the state between the branches and the test (`sixMid`).  The run from
`yes` under the need of the fork and the riders is the run of the state after the branches from `then` of the yes
branch under its need and the riders, the entries of the no branch held by another frame; and the same from `nuh`
for the no branch.  All requests of the two needs are in one form `fb`.  A soft call reads the same requests at
its labels on both sides: the labels of the no branch name calls that the no branch opened, those of the yes
branch calls that the yes branch opened, those of the riders and of the other frames older calls. -/
theorem mid_runs {s0 s2 : GenSf TM} (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1)
    {rb : List Nat} {s5 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (w : World σ) (subj : Noun)
    (fb : Form) (rs : List Rider) (hN : NeedsOK s0 (rs.map (·.1))) (bF : ∀ x ∈ w.frames, x.o < s0.g.bo)
    (hRA : RidersApart rs) :
    (RunS (gul := gul) w s5 (jmp0 s2.g.bo)
        (riders s2.g.bo ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
        RunNexS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s2 nex0 subj fb
          (riders nex0.th.there rs)) ∧
    (RunS (gul := gul) w s5 (jmp0 (s2.g.bo + 1))
        (riders (s2.g.bo + 1) ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
        RunNexS (gul := gul) { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
          (riders nex1.th.there rs)) := by
  obtain ⟨bk0, hbk0, hpar0⟩ := B.b0
  obtain ⟨bk1, hbk1, hpar1⟩ := B.b1
  obtain ⟨mid, hmid0, lab1, lab0⟩ := B.labs
  have ha0 := B.a0
  have ha1 := B.a1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  have hle02 := B.bo_le
  have hre02 := B.re_le
  have so5 : s5.soft = s2.soft := by rw [hs5]; rfl
  have sp5 : s5.sofp = s2.sofp := by rw [hs5]; rfl
  have cd5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have eb0 := B.eb0
  have eb1 := B.eb1
  have bR := hN.ridersE_lt hok0
  have rR := hN.sure_lt
  -- the blocks that are no soft labels
  have ny : HoonMap.get s2.sofp s2.g.bo = none := B.ok.sofp_none (Nat.le_refl _)
  have nn : HoonMap.get s2.sofp (s2.g.bo + 1) = none := B.ok.sofp_none (Nat.le_succ _)
  have nt0 : HoonMap.get s2.sofp nex0.th.there = none := B.ok.not_label (by rw [hbk0]; rfl)
  have nt1 : HoonMap.get s2.sofp nex1.th.there = none := B.ok.not_label (by rw [hbk1]; rfl)
  -- the requests of the need of the fork, each sure need at the block of its branch
  have hEq : ∀ t, ReqEq (riders t ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs))
      ([(⟨t, Sure.bunt, subj, fb⟩ : Req)] ++
        ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders t rs)) := fun t => by
    rw [riders_cons, about_eq]
    exact ReqEq.append (A := [(⟨t, Sure.bunt, subj, fb⟩ : Req)]) (ReqEq.refl _)
      (ReqEq.append (side_reqEq subj fb _ _ _ _) (ReqEq.refl _))
  -- the requests at soft labels: those of the yes branch, of the no branch, of the riders
  have hbl : ∀ t, HoonMap.get s2.sofp t = none → labs s2 [(⟨t, Sure.bunt, subj, fb⟩ : Req)] = [] := fun t ht =>
    labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact ht)
  have hLab : ∀ t, HoonMap.get s2.sofp t = none →
      labs s2 (riders t ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
        labs s2 (entries subj nex0.laz fb) ++ (labs s2 (entries subj nex1.laz fb) ++ labs s2 (ridersE rs)) :=
    fun t ht => by
      rw [riders_cons, labs_append, labs_about ht, labs_sideNeed ny nn, labs_riders ht, List.append_assoc]
  have hLab' : ∀ t, HoonMap.get s2.sofp t = none →
      labs s2 ([(⟨t, Sure.bunt, subj, fb⟩ : Req)] ++
        ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders t rs)) =
        labs s2 (entries subj nex0.laz fb) ++ (labs s2 (entries subj nex1.laz fb) ++ labs s2 (ridersE rs)) :=
    fun t ht => by
      rw [labs_append, labs_append, labs_append, labs_about ny, labs_about nn, labs_riders ht, hbl t ht,
        List.nil_append, List.append_assoc]
  have hU : ∀ t, HoonMap.get s2.sofp t = none →
      labsU s5 (riders t ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fb) :: rs)) =
      labsU s5 ([(⟨t, Sure.bunt, subj, fb⟩ : Req)] ++
        ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders t rs)) := fun t ht =>
    labsU_of_labs (by rw [labs_sofp sp5, labs_sofp sp5, hLab t ht, hLab' t ht])
  -- the calls that the labels name
  have f1 : ∀ x, x < s0.g.bo → (labs s2 (entries subj nex1.laz fb)).filter (atBond s2 x) = [] := fun x hx =>
    atBond_nil (fun q hq p hp => by
      obtain ⟨q', hq', ho, _⟩ := entries_o (mem_labs hq)
      have := (lab1 q' hq' p (by rw [ho]; exact hp)).1
      omega)
  have f1' : ∀ x, mid ≤ x → (labs s2 (entries subj nex1.laz fb)).filter (atBond s2 x) = [] := fun x hx =>
    atBond_nil (fun q hq p hp => by
      obtain ⟨q', hq', ho, _⟩ := entries_o (mem_labs hq)
      have := (lab1 q' hq' p (by rw [ho]; exact hp)).2
      omega)
  have f0 : ∀ x, x < mid → (labs s2 (entries subj nex0.laz fb)).filter (atBond s2 x) = [] := fun x hx =>
    atBond_nil (fun q hq p hp => by
      obtain ⟨q', hq', ho, _⟩ := entries_o (mem_labs hq)
      have := lab0 q' hq' p (by rw [ho]; exact hp)
      omega)
  have fR : ∀ x, s0.g.bo ≤ x → (labs s2 (ridersE rs)).filter (atBond s2 x) = [] := fun x hx =>
    atBond_nil (fun q hq p hp => by
      have a := bR q (mem_labs hq)
      rw [B.sofp_old q.o a] at hp
      have := hok0.lab_lt hp
      omega)
  have hb1 : (s2.g.bo + 1 == s2.g.bo) = false := by simp
  have hb2 : (s2.g.bo == s2.g.bo + 1) = false := by simp
  have y0 : (entries subj nex0.laz fb).filter (·.o == s2.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := eb0 _ _ x hx; omega)
  have y1 : (entries subj nex1.laz fb).filter (·.o == s2.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := eb1 _ _ x hx; omega)
  have n0 : (entries subj nex0.laz fb).filter (·.o == s2.g.bo + 1) = [] :=
    filter_o_nil (fun x hx => by have := eb0 _ _ x hx; omega)
  have n1 : (entries subj nex1.laz fb).filter (·.o == s2.g.bo + 1) = [] :=
    filter_o_nil (fun x hx => by have := eb1 _ _ x hx; omega)
  refine ⟨?_, ?_⟩
  · -- the block `yes`: the need of the yes branch, the entries of the other branch held by another frame
      rw [show jmp0 s2.g.bo = (⟨[], s2.g.bo⟩ : Jmp) from rfl, RunS_reqEqU w _ (hEq s2.g.bo) (hU _ ny)]
      have n2 : (riders s2.g.bo rs).filter (·.o == s2.g.bo) = ridersS s2.g.bo rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo) = [] := filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k1 : (entries subj nex1.laz fb).filter (·.o == nex0.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x01 q' hq')
      have r0 : (riders s2.g.bo rs).filter (·.o == nex0.th.there) =
          (ridersE rs).filter (·.o == nex0.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo = nex0.th.there := by omega
      have hne' : ¬ s2.g.bo + 1 = nex0.th.there := by omega
      have eL : labs s2 (([(⟨s2.g.bo, Sure.bunt, subj, fb⟩ : Req)] ++
            ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders s2.g.bo rs)) ++
            w.frames) =
          labs s2 (entries subj nex0.laz fb) ++ (labs s2 (entries subj nex1.laz fb) ++
            (labs s2 (ridersE rs) ++ labs s2 w.frames)) := by
        rw [labs_append, hLab' _ ny, List.append_assoc, List.append_assoc]
      have eR : labs s2 ((about subj nex0.th.there nex0.laz fb ++ ([] ++ riders nex0.th.there rs)) ++
            (entries subj nex1.laz fb ++ w.frames)) =
          labs s2 (entries subj nex0.laz fb) ++ (labs s2 (ridersE rs) ++
            (labs s2 (entries subj nex1.laz fb) ++ labs s2 w.frames)) := by
        rw [List.nil_append, labs_append, labs_append, labs_append, labs_about nt0, labs_riders nt0,
          List.append_assoc]
      have := RunS_hop_need (gul := gul) B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) s2.g.bo nex0.th.there bk0
        (by rw [U5, if_neg (by omega), if_pos rfl, renBlob_hop _ _ ha0])
        (by rw [so5]; exact B.ok.soft_none (Nat.le_refl _)) hbk0 hpar0 w
        (entries subj nex1.laz fb ++ w.frames) subj fb nex0.laz rs
        ([(⟨s2.g.bo, Sure.bunt, subj, fb⟩ : Req)] ++
          ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++ riders s2.g.bo rs)) []
        [⟨s2.g.bo, Sure.bunt, subj, fb⟩] [] ⟨s2.g.bo, nex0.laz.sure, subj, fb⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, y0, y1, n2, n3, hb1])
        (fun x hx m => by rw [List.mem_singleton.1 hx]; exact fillReq_bunt m _ _ _)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, k1, r0, hne, hne'])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r0 x (ent_lazyRegs (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders s2.g.bo rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex0.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have hne1 : ¬ s2.g.bo = x := by omega
          have hne1' : ¬ s2.g.bo + 1 = x := by omega
          have hne2 : ¬ nex0.th.there = x := fun e => hxt e.symm
          congr 1
          by_cases hx0 : x < s0.g.bo
          · have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z1, hne1, hne1', hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z2, hne1, hne1', hne2])
        (fun x hx => HSame.of_pend so5 sp5 cd5 (by
          rw [pend_labs s2 (_ ++ w.frames), eL, pend_labs s2 (_ ++ (entries subj nex1.laz fb ++ w.frames)), eR]
          refine pend_swap _ _ _ _ x ?_
          by_cases hx0 : x < s0.g.bo
          · exact Or.inl (f1 x hx0)
          · exact Or.inr (fR x (by omega))))
      rw [RunNexS_eta _ s2 nex0 subj fb _ ha0]
      exact this
  · -- the block `nuh`: the need of the no branch, the entries of the other branch held by another frame
      rw [show jmp0 (s2.g.bo + 1) = (⟨[], s2.g.bo + 1⟩ : Jmp) from rfl,
        RunS_reqEqU w _ (hEq (s2.g.bo + 1)) (hU _ nn)]
      have n2 : (riders (s2.g.bo + 1) rs).filter (·.o == s2.g.bo + 1) = ridersS (s2.g.bo + 1) rs :=
        riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
      have n3 : w.frames.filter (·.o == s2.g.bo + 1) = [] :=
        filter_o_nil (fun x hx => by have := bF x hx; omega)
      have k1 : (entries subj nex0.laz fb).filter (·.o == nex1.th.there) = [] :=
        filter_o_nil (fun x hx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hx
          rw [← ho]; exact B.x10 q' hq')
      have r0 : (riders (s2.g.bo + 1) rs).filter (·.o == nex1.th.there) =
          (ridersE rs).filter (·.o == nex1.th.there) := riders_at_other _ _ rs (by omega)
      have hne : ¬ s2.g.bo + 1 = nex1.th.there := by omega
      have hne' : ¬ s2.g.bo = nex1.th.there := by omega
      have eL : labs s2 (([(⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩ : Req)] ++
            ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++
              riders (s2.g.bo + 1) rs)) ++ w.frames) =
          labs s2 (entries subj nex0.laz fb) ++ (labs s2 (entries subj nex1.laz fb) ++
            (labs s2 (ridersE rs) ++ labs s2 w.frames)) := by
        rw [labs_append, hLab' _ nn, List.append_assoc, List.append_assoc]
      have eR : labs s2 ((about subj nex1.th.there nex1.laz fb ++ ([] ++ riders nex1.th.there rs)) ++
            (entries subj nex0.laz fb ++ w.frames)) =
          labs s2 (entries subj nex1.laz fb) ++ (labs s2 (ridersE rs) ++
            (labs s2 (entries subj nex0.laz fb) ++ labs s2 w.frames)) := by
        rw [List.nil_append, labs_append, labs_append, labs_append, labs_about nt1, labs_riders nt1,
          List.append_assoc]
      have := RunS_hop_need (gul := gul) B.ok
        (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)]) (s2.g.bo + 1)
        nex1.th.there bk1 (by rw [U5, if_pos rfl, renBlob_hop _ _ ha1])
        (by rw [so5]; exact B.ok.soft_none (Nat.le_succ _)) hbk1 hpar1 w
        (entries subj nex0.laz fb ++ w.frames) subj fb nex1.laz rs
        ([(⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩ : Req)] ++
          ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++
            riders (s2.g.bo + 1) rs)) []
        [⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩] [] ⟨s2.g.bo + 1, nex1.laz.sure, subj, fb⟩
        (by simp [List.filter_append, List.filter_cons, about_eq, n0, n1, n2, n3, hb2])
        (fun x hx m => by rw [List.mem_singleton.1 hx]; exact fillReq_bunt m _ _ _)
        (fun m => rfl)
        (by simp [List.filter_append, List.filter_cons, about_eq, k1, r0, hne, hne'])
        (fun m => rfl)
        hRA
        (fun r hr e he x hx hx' => by
          rw [List.append_nil] at he
          have a := rR r hr x hx
          have b := B.r1 x (ent_lazyRegs (List.mem_filter.1 he).1 x hx')
          omega)
        (fun x hx hxt m => by
          have r1 : (riders (s2.g.bo + 1) rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs (by omega)
          have r2 : (riders nex1.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
            riders_at_other _ _ rs hxt
          have hne1 : ¬ s2.g.bo + 1 = x := by omega
          have hne1' : ¬ s2.g.bo = x := by omega
          have hne2 : ¬ nex1.th.there = x := fun e => hxt e.symm
          by_cases hx0 : x < s0.g.bo
          · have z0 : (entries subj nex0.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb0 _ _ y hy; omega)
            have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
            congr 1
            simp [List.filter_append, List.filter_cons, about_eq, r1, r2, z0, z1, hne1, hne1', hne2]
          · have z2 : (ridersE rs).filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bR y hy; omega)
            have z3 : w.frames.filter (·.o == x) = [] :=
              filter_o_nil (fun y hy => by have := bF y hy; omega)
            have e1 : (([(⟨s2.g.bo + 1, Sure.bunt, subj, fb⟩ : Req)] ++
                ((about subj s2.g.bo nex0.laz fb ++ about subj (s2.g.bo + 1) nex1.laz fb) ++
                  riders (s2.g.bo + 1) rs)) ++ w.frames).filter (·.o == x) =
                (entries subj nex0.laz fb).filter (·.o == x) ++ (entries subj nex1.laz fb).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, r1, z2, z3, hne1, hne1']
            have e2' : ((about subj nex1.th.there nex1.laz fb ++ ([] ++ riders nex1.th.there rs)) ++
                (entries subj nex0.laz fb ++ w.frames)).filter (·.o == x) =
                (entries subj nex1.laz fb).filter (·.o == x) ++ (entries subj nex0.laz fb).filter (·.o == x) := by
              simp [List.filter_append, List.filter_cons, about_eq, r2, z2, z3, hne2]
            rw [e1, e2']
            exact fills_swap _ _ m (fun a ha b hb y hy hy' =>
              B.apart y (ent_lazyRegs (List.mem_filter.1 ha).1 y hy) (ent_lazyRegs (List.mem_filter.1 hb).1 y hy')))
        (fun x hx => HSame.of_pend so5 sp5 cd5 (by
          rw [pend_labs s2 (_ ++ w.frames), eL, pend_labs s2 (_ ++ (entries subj nex0.laz fb ++ w.frames)), eR]
          refine pend_rot _ _ _ _ x ?_
          by_cases hxm : x < mid
          · exact Or.inl (f0 x hxm)
          · exact Or.inr ⟨f1' x (by omega), fR x (by omega)⟩))
      rw [RunNexS_eta _ s2 nex1 subj fb _ ha1]
      exact this

/-- **What `+copy` may assume at the last step**: the `next` of the test and the need of the fork, in the state
after the test. -/
theorem tail_copyPre {s0 s2 s5 s6 : GenSf TM} {nex0 nex1 nexCond : NextL LS} {region rb : List Nat}
    (B : Branches s0 s2 nex0 nex1) (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hok5 : StOK s5)
    (PC : Post s5 s6 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region nexCond) :
    CopyPre s6 nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) := by
  have hb5 : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
  have hr5 : s5.g.re = s2.g.re := by rw [hs5]; rfl
  have hc5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have so5 : s5.soft = s2.soft := by rw [hs5]; rfl
  have sp5 : s5.sofp = s2.sofp := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have hle56 : s2.g.bo + 2 ≤ s6.g.bo := by have := PC.bo_le; omega
  have hre56 : s2.g.re ≤ s6.g.re := by have := PC.re_le; omega
  have eb0 := B.eb0
  have eb1 := B.eb1
  have ebC : ∀ v f q, q ∈ entries v nexCond.laz f → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v f q hq => by
    have := PC.ent_o v f q hq; omega
  have ebP : ∀ v f q, q ∈ entries v (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) f → q.o < s2.g.bo + 2 :=
    fun v f q hq => by
      rcases sideNeed_blocks hq with h | h | h | h
      · omega
      · omega
      · have := eb0 v f q h; omega
      · have := eb1 v f q h; omega
  have rP : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rw [sideNeed_regs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  have up5 : ∀ o, EntAt s2 o → EntAt s5 o := fun o h => by
    have b := h.lt B.ok
    rcases h with ⟨hb, hs⟩ | hl
    · exact Or.inl ⟨by rw [U5, if_neg (by omega), if_neg (by omega)]; exact hb, by rw [so5]; exact hs⟩
    · exact Or.inr (by rw [sp5]; exact hl)
  have hL5 : ∀ y ∈ entries (A 0) (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) whole, EntAt s5 y.o := by
    intro y hy
    rcases sideNeed_blocks hy with h | h | h | h
    · exact Or.inl ⟨by rw [h, U5, if_neg (by omega), if_pos rfl]; rfl,
        by rw [h, so5]; exact B.ok.soft_none (Nat.le_refl _)⟩
    · exact Or.inl ⟨by rw [h, U5, if_pos rfl]; rfl, by rw [h, so5]; exact B.ok.soft_none (Nat.le_succ _)⟩
    · exact up5 _ (B.e0 y h).2
    · exact up5 _ (B.e1 y h).2
  have thS : HoonMap.get s6.soft nexCond.th.there = none := by
    rcases PC.th_new with h | h | h
    · exact PC.th_soft h
    · have h' : nexCond.th.there = s2.g.bo := h
      rw [h', PC.soft_old _ (by omega), so5]; exact B.ok.soft_none (Nat.le_refl _)
    · have h' : nexCond.th.there = s2.g.bo + 1 := h
      rw [h', PC.soft_old _ (by omega), so5]; exact B.ok.soft_none (Nat.le_succ _)
  have old6 : ∀ x, x < s2.g.re → HoonMap.get s2.g.cond x = none → HoonMap.get s6.g.cond x = none :=
    fun x h1 h2 => by
      cases e : HoonMap.get s6.g.cond x with
      | none => rfl
      | some v =>
        rcases PC.cond x v e with h | h
        · rw [hc5, h2] at h; cases h
        · omega
  exact
    { goal := ⟨PC.th_args, PC.th_blk, thS, fun q hq => (PC.ent q hq).2, fun x hx => (PC.regs x hx).2, PC.nodup,
        PC.ncond, PC.once, PC.own.g, PC.celG⟩
      cel2 := fun q hq => PC.celKeep _ (EntAt.lt hok5 (hL5 q hq)) (by
        have K5 : CelKeep s2 s5 := by rw [hs5]; exact sixMid_celKeep s2 _ _ rb
        rcases sideNeed_blocks hq with h | h | h | h
        · rw [h, hs5]; exact sixMid_cel0 s2 _ _ rb
        · rw [h, hs5]; exact sixMid_cel1 s2 _ _ rb
        · exact K5 _ (eb0 _ _ q h).2 (B.c0.entC q h)
        · exact K5 _ (eb1 _ _ q h).2 (B.c1.entC q h))
      par2 := fun q hq => PC.parKeep _ (EntAt.lt hok5 (hL5 q hq)) (by
        have K5 : ParKeep s2 s5 := by rw [hs5]; exact sixMid_parKeep s2 _ _ rb
        rcases sideNeed_blocks hq with h | h | h | h
        · rw [h, hs5]; exact sixMid_par0 s2 _ _ rb
        · rw [h, hs5]; exact sixMid_par1 s2 _ _ rb
        · exact K5 _ (eb0 _ _ q h).2 (B.c0.entP q h)
        · exact K5 _ (eb1 _ _ q h).2 (B.c1.entP q h))
      own2 := fun q hq => PC.own.old.1 _ (EntAt.lt hok5 (hL5 q hq)) (by
        rcases sideNeed_blocks hq with h | h | h | h
        · rw [h]; exact (Own.of_ge B.ok (Nat.le_refl _)).same so5
        · rw [h]; exact (Own.of_ge B.ok (Nat.le_succ _)).same so5
        · exact (B.w0 q h).same so5
        · exact (B.w1 q h).same so5)
      once2 := fun x hx => by
        rw [sideNeed_regs] at hx
        have D : Defs s2 s6 NoT := (show Defs s2 s5 NoT from by rw [hs5]; exact sixMid_defs s2 _ _ rb _).trans
          PC.defs (by omega) (fun _ _ h => h)
        rcases List.mem_append.1 hx with h | h
        · exact D x (B.r0 x h).2 (fun h => h) (B.o0 x h)
        · exact D x (B.r1 x h).2 (fun h => h) (B.o1 x h)
      ent := fun q hq => PC.entAt hok5 (hL5 q hq)
      apart := fun e he m hm hem => by
        have a := ebC (A 0) whole ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
        have b := ebP (A 0) whole ⟨m.o, m.sure, A 0, whole⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)
        have a' : s2.g.bo + 2 ≤ e.o := a.1
        have b' : m.o < s2.g.bo + 2 := b
        omega
      regs := fun x hx => by have := rP x hx; omega
      nodup := by
        rw [sideNeed_regs]
        refine List.nodup_append.2 ⟨PC.nodup, List.nodup_append.2 ⟨B.nd0, B.nd1,
          fun a ha b hb e => B.apart a ha (by rw [e]; exact hb)⟩, fun a ha b hb e => ?_⟩
        have h1 := (PC.regs a ha).1
        have h2 : b < s2.g.re := by
          rcases List.mem_append.1 hb with h | h
          · exact (B.r0 b h).2
          · exact (B.r1 b h).2
        omega
      ncond := fun x hx => by
        rw [sideNeed_regs] at hx
        rcases List.mem_append.1 hx with h | h
        · exact old6 x (B.r0 x h).2 (B.nc0 x h)
        · exact old6 x (B.r1 x h).2 (B.nc1 x h)
      merge := MergeOK.of_apart (fun q hq e he => by
        have a := ebC _ _ q hq
        have b := ebP _ _ e he
        omega) (pairOK_of_noPNN _ _ trivial) PC.lax B.tidy.2 }

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after its two branches**: the blocks `yes` and `nuh` (`sixMid`), the test `p` toward
`[%pick yes nuh]`, and `+copy` of the need of the fork, when no soft call is open at the end.  From (RUN) for
`p`: what is handed back (`Tail`), and (RUN) for the `%6` toward any goal, given what each branch does from its
`next` in the state `s2` with its requests in any form (the entries of the other branch held by another frame):
the reference of the branch, then the goal in the state `s0`. -/
theorem six_tail (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p q r : Nomm) (hp : RunLawGA ans gul (Ents E) pre rp env code sup p) (goal : CGoalL LS) (region rb : List Nat)
    {s0 s2 : GenSf TM}
    (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1)
    (g0 : Ents E s2 nex0.laz) (g1 : Ents E s2 nex1.laz) {s5 : GenSf TM}
    {nexCond : NextL LS} {s6 : GenSf TM} (hs5 : s5 = sixMid s2 nex0.th nex1.th rb) (hp5 : pre s5)
    (hc : rp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM)
    (hlast : liftS (copyL nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz)) s6 = some (nex, s7))
    (hrb : region <:+ rb) :
    pre s7 ∧ Tail s2 s7 nex0 nex1 region nex ∧ Ents E s7 nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s0 (rs.map (·.1)) → NeedsOK s0 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup (Nomm.n6 p q r) subj →
      (∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true →
      (∀ n fb, fuel = n + 1 → (nommA libT gul ans n w.trace subj q).isSome = true →
        ∃ f', RunSpec.blur (RunNexS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s2 nex0 subj fb
          (riders nex0.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj q with
          | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
          | x => x)) →
      (∀ n fb, fuel = n + 1 → (nommA libT gul ans n w.trace subj r).isSome = true →
        ∃ f', RunSpec.blur (RunNexS (gul := gul) { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
          (riders nex1.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj r with
          | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
          | x => x)) →
      ∃ f', (eqRUNSA ans gul w code fuel s0 s7 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds) := by
  obtain ⟨bk0, hbk0, hpar0⟩ := B.b0
  obtain ⟨bk1, hbk1, hpar1⟩ := B.b1
  have ha0 := B.a0
  have ha1 := B.a1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  have hle02 := B.bo_le
  have hre02 := B.re_le
  -- the state between the branches and the test
  have hb5 : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
  have hr5 : s5.g.re = s2.g.re := by rw [hs5]; rfl
  have hc5 : s5.g.cond = s2.g.cond := by rw [hs5]; rfl
  have so5 : s5.soft = s2.soft := by rw [hs5]; rfl
  have sp5 : s5.sofp = s2.sofp := by rw [hs5]; rfl
  have U5 : ∀ o, HoonMap.get (unpM s5.g) o =
      if o = s2.g.bo + 1 then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if o = s2.g.bo then some (renBlob (unproxy s2.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM s2.g) o := by rw [hs5]; exact sixMid_get s2 _ _ rb
  have hok5 : StOK s5 := by rw [hs5]; exact sixMid_ok B.ok _ _ rb ht0 ht1 ha0 ha1 B.ns0 B.ns1
  have hG5 : GoalOK s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) := by
    rw [hs5]; exact sixMid_goal B.ok _ _ rb
  obtain ⟨hp6, PC, EC, gC⟩ := hp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 s6 nexCond hc trivial
    hp5 hok5 hG5 (StatPre.of_flat rfl)
  have hlast' := hlast
  obtain ⟨bkC, hbkC, hparC⟩ := PC.th_blk
  have htC : s2.g.bo ≤ nexCond.th.there := by
    rcases PC.th_new with h | h | h
    · omega
    · rw [h]; show s2.g.bo ≤ s2.g.bo; omega
    · rw [h]; show s2.g.bo ≤ s2.g.bo + 1; omega
  have htC' : nexCond.th.there < s6.g.bo := unpM_lt PC.ok (by rw [hbkC]; rfl)
  have hle56 : s2.g.bo + 2 ≤ s6.g.bo := by have := PC.bo_le; omega
  have hre56 : s2.g.re ≤ s6.g.re := by have := PC.re_le; omega
  -- where the entries are
  have eb0 := B.eb0
  have eb1 := B.eb1
  have ebC : ∀ v f q, q ∈ entries v nexCond.laz f → s2.g.bo + 2 ≤ q.o ∧ q.o < s6.g.bo := fun v f q hq => by
    have := PC.ent_o v f q hq; omega
  have rP : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      s0.g.re ≤ x ∧ x < s2.g.re := fun x hx => by
    rw [sideNeed_regs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact B.r0 x h
    · exact B.r1 x h
  have rPm : ∀ x, x ∈ lazyRegs (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) →
      x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz := fun x hx => by
    rw [sideNeed_regs] at hx
    exact List.mem_append.1 hx
  -- the need of the fork in the state before the test, and after it
  have entL : ∀ v f q, q ∈ entries v (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) f →
      q.o = s2.g.bo ∨ q.o = s2.g.bo + 1 ∨ q ∈ entries v nex0.laz f ∨ q ∈ entries v nex1.laz f :=
    fun v f q hq => sideNeed_blocks hq
  have hL5 : ∀ y ∈ entries (A 0) (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) whole, y.o < s5.g.bo := by
    intro y hy
    rcases entL _ _ y hy with h | h | h | h
    · omega
    · omega
    · have := eb0 _ _ y h; omega
    · have := eb1 _ _ y h; omega
  have T5 : ∀ o, HoonMap.get s5.g.tags o = if o = s2.g.bo + 1 then some rb else if o = s2.g.bo then some rb
      else HoonMap.get s2.g.tags o := by rw [hs5]; exact sixMid_tags s2 _ _ rb
  have tag26 : ∀ o, o < s2.g.bo → HoonMap.get s6.g.tags o = HoonMap.get s2.g.tags o :=
    fun o ho => by rw [PC.tags o (by omega), T5, if_neg (by omega), if_neg (by omega)]
  have tagY : HoonMap.get s6.g.tags s2.g.bo = some rb := by
    rw [PC.tags _ (by omega), T5, if_neg (by omega), if_pos rfl]
  have tagN : HoonMap.get s6.g.tags (s2.g.bo + 1) = some rb := by rw [PC.tags _ (by omega), T5, if_pos rfl]
  -- the last step
  have CP : CopyPre s6 nexCond (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) :=
    tail_copyPre B hs5 hok5 PC
  have L := copy_law (gul := gul) hlast' PC.ok CP
  have TY := copyPost_tidy hlast' ⟨PC.keys, PC.norm⟩ B.tidy.1 PC.lax B.tidy.2
  have TYB := copyPost_normB hlast' PC.norm B.tidy.1.2 PC.normB B.normB
  have hle67 : s6.g.bo ≤ s7.g.bo := L.bo_le
  have hre67 : s6.g.re ≤ s7.g.re := L.re_le
  have hth7 : s6.g.bo ≤ nex.th.there := L.th_new
  refine ⟨hpre.same L.soft hp6,
    ⟨L.ok, by omega, by omega, ?_, ?_, L.th_args, by omega, L.th_blk, ?_, ?_, L.nodup, L.ncond, ?_, ?_, ?_, ?_,
    TY.2, TY.1.2, TYB, TY.1.1, ?_, ?_, ?_, ?_, ?_,
    ((show Jmps s2 s5 _ from by rw [hs5]; exact sixMid_jmps s2 _ _ rb).trans PC.jumps (by omega)
      (fun t ht h => by have := pickT_new h; omega)).trans L.jumps (by omega)
      (fun t ht h => by have h' : t = nexCond.th.there := h; omega),
    L.th_nojmp (NoJmp.of_ge PC.ok hth7),
    (((show Defs s2 s5 NoT from by rw [hs5]; exact sixMid_defs s2 _ _ rb _).trans PC.defs (by omega)
      (fun _ _ h => h)).wide (fun _ _ h => h.elim)).trans L.defs (by omega) (fun x hx h => by
        rcases h with h | h
        · have := (PC.regs x h).1; omega
        · rw [sideNeed_regs] at h; exact List.mem_append.1 h),
    L.once,
    ⟨((Owns.sameF so5 (BFr.of_lt B.ok (fun o ho => by rw [U5, if_neg (by omega), if_neg (by omega)])) sp5).trans PC.own.old (by omega)).trans (Owns.sameF L.soft (L.bfr PC.ok CP) L.sofp) (by omega),
      fun _ => (Own.of_ge PC.ok L.th_new).same L.soft, L.ownG PC.ok CP⟩,
    (((show EJ s2.g.bo s2 s5 (fun t => t = nex0.th.there ∨ t = nex1.th.there) from by
        rw [hs5]; exact sixMid_ej B.ok _ _ rb ht0 ht1 ha0 B.ns0).trans (PC.edges hok5.elt) (by omega)
      (fun t h => Or.inr ⟨by have := pickT_new h; omega, by
        have hj : NoJmp s5 t := by
          rw [hs5]; exact sixMid_noJmp B.ok _ _ rb ht0 ht1 (by have := pickT_new h; omega)
        exact hj.noEdge⟩)).trans L.edges (by omega)
      (fun t h => Or.inr ⟨by have h' : t = nexCond.th.there := h; omega, by
        have h' : t = nexCond.th.there := h
        rw [h']
        exact (PC.th_nojmp (by rw [hs5]; exact sixMid_noJmp B.ok _ _ rb ht0 ht1 htC)).noEdge⟩)),
    fun n hn h0 h1 => by
      have b5 : BornP n s5 s2.g.bo ∧ BornP n s5 (s2.g.bo + 1) := by
        rw [hs5]; exact sixMid_born B.ok _ _ rb ht0 ht1 ha0 B.ns0 h0 h1
      have b6 : BornP n s6 nexCond.th.there :=
        BornP.seqP (T1 := PickT (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1)))) hok5.epiLt (by omega) b5.1
          (fun g hg _ => by
            rcases pickT_new hg with e | e
            · rw [e]; exact b5.1
            · rw [e]; exact b5.2)
          (PC.born hok5.softTop) PC.recFr (PC.edges hok5.elt) PC.th_new
          (fun a => PC.th_nojmp (NoJmp.of_ge hok5 a))
      exact BornP.gate PC.ok.epiLt (by omega) b6 (fun x hx => by rw [L.soft]; exact PC.ok.soft_none hx)
        (RecFr.of_lt (fun o _ => by rw [L.soft])) L.edges (Or.inl hth7)
        (fun _ => L.th_nojmp (NoJmp.of_ge PC.ok hth7)), ?fam, ?names, ?chain, fun h => L.shape (PC.shape (by rw [hs5]; exact sixMid_shape h B.ok.toLab rb ha0 ha1 ht0 ht1 (par_nil_of_unp B.b0) (par_nil_of_unp B.b1) B.c0.thC B.c1.thC)),
      ((show CelKeep s2 s5 from by rw [hs5]; exact sixMid_celKeep s2 _ _ rb).trans PC.celKeep (by omega)).trans
        L.celKeep (by omega),
      ((show ParKeep s2 s5 from by rw [hs5]; exact sixMid_parKeep s2 _ _ rb).trans PC.parKeep (by omega)).trans
        L.parKeep (by omega), L.celG, ?vw⟩, ?_, ?_⟩
  case vw =>
    -- The three view clauses of the rest of the case (track VL, 2026-12-23): the two hop blocks and the test
    -- (`Total.VwFork.tail`), and `+copy` by its view law (`Total.VwG.copy` of `RunVwCopy.lean`, track VC).  The
    -- scaffold `hT` goes only to the test's own field.
    intro hT
    have hJ : Total.VwG s6 s7 (nexCond.laz.ents ++ (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz).ents)
        nexCond.th.there
        (flattenNeed nexCond.laz.sure.ned ++
          flattenNeed (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz).sure.ned)
        nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) :=
      Total.VwG.copy PC.ok CP hlast'
    exact Total.VwFork.tail (s := s2) (s5 := s5) B.ok ha0 ha1 ht0 ht1
      (sideNeed_forkEnts s2.g.bo nex0.laz nex1.laz)
      (fun e he => by
        rcases List.mem_append.1 he with h | h
        · exact (eb0 (A 0) whole _ (List.mem_map.2 ⟨e, h, rfl⟩)).2
        · exact (eb1 (A 0) whole _ (List.mem_map.2 ⟨e, h, rfl⟩)).2)
      (fun e he r hr => by
        rcases List.mem_append.1 he with h | h
        · exact (B.r0 r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inr ⟨e, h, hr⟩)))).2
        · exact (B.r1 r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inr ⟨e, h, hr⟩)))).2)
      (fun r hr => (B.r0 r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inl hr)))).2)
      (fun r hr => (B.r1 r (Total.mem_sideRegs_lazy.1 (Total.mem_sideRegs.2 (Or.inl hr)))).2)
      (fun ents => by rw [hs5]; exact sixMid_view s2 _ _ rb ents)
      so5 sp5 hc5 hb5 hr5 (PC.vw hT hok5 hG5) hJ
      (fun r hr => List.mem_append_left _ hr)
      (fun r hr => by
        rcases List.mem_append.1 hr with h | h
        · exact h
        · simp [sideNeed, Sure.bunt, flattenNeed] at h)
      PC.bo_le PC.re_le PC.sofp_old
      (fun e he => by
        rw [hb5]
        exact (ebC (A 0) whole _ (List.mem_map.2 ⟨e, he, rfl⟩)).1)
      (fun r hr => (PC.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun F => Total.EntFar.of_noJmp PC.ok.sofp
        (PC.th_nojmp (by rw [hs5]; exact sixMid_noJmp B.ok _ _ rb ht0 ht1 htC)).blk
        (by
          -- the target of the test is no block of a bond: a new block by `th_soft`; one of the two hop blocks
          -- of `sixMid` (an old head of the test) by the frame of the soft calls and `StOK` in front of them
          rcases Nat.lt_or_ge nexCond.th.there s5.g.bo with h | h
          · rw [PC.soft_old _ h, so5]; exact B.ok.soft_none htC
          · exact PC.th_soft h) _)
  case chain =>
    -- (CHAIN): two hop blocks toward the `then`s of the branches, the test toward them, `+copy`
    intro n hn h2 o0 o1
    have so5' : s5.soft = s2.soft := by rw [hs5]; rfl
    have b5' : s5.g.bo = s2.g.bo + 2 := by rw [hs5]; rfl
    have c5 : ChainN n s5 := h2.then (show EJ s2.g.bo s2 s5 (fun t => t = nex0.th.there ∨ t = nex1.th.there) from by
        rw [hs5]; exact sixMid_ej B.ok _ _ rb ht0 ht1 ha0 B.ns0) B.ok hok5 hn so5' (fun t ht h1 h2 => by
      rcases ht with e | e
      · rw [e] at h1 h2 ⊢; exact o0 h1 h2
      · rw [e] at h1 h2 ⊢; exact o1 h1 h2)
    have ownP : ∀ t, PickT (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1)) : CGoalL LS) t → Own s5 t :=
      fun t ht => (Own.of_ge B.ok (by rcases pickT_new ht with e | e <;> omega)).same so5'
    have c6 : ChainN n s6 := PC.chainAfter hok5 (by omega) c5 (fun t ht _ _ => (ownP t ht).lp)
    exact c6.then L.edges PC.ok L.ok (by omega) L.soft (fun t ht _ _ => by
      have e : t = nexCond.th.there := ht
      rw [e]
      rcases PC.th_new with a | a
      · exact (PC.own.th a).lp
      · exact (PC.own.old.1 _ (by rcases pickT_new a with e | e <;> omega) (ownP _ a)).lp)
  case names =>
    -- the pass of (NAMES): two hop blocks that name no register, the test, `+copy`
    have n5 : Names s2 s5 (fun x => x ∈ lazyRegs nex0.laz ∨ x ∈ lazyRegs nex1.laz)
        (fun o => ∃ q, (q ∈ entries (A 0) nex0.laz whole ∨ q ∈ entries (A 0) nex1.laz whole) ∧ q.o = o) :=
      Names.newBare B.ok so5 hc5
        (fun x hx => by rw [U5, if_neg (by omega), if_neg (by omega)])
        (fun x b hx hb y hy => by
          rw [U5] at hb
          split at hb
          · cases hb
            simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, ha1] at hy
          · split at hb
            · cases hb
              simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, ha0] at hy
            · rw [B.ok.unpM_none hx] at hb; cases hb) _ _
    have hre25 : s2.g.re ≤ s5.g.re := by rw [hs5]; exact Nat.le_refl _
    exact ((n5.trans (PC.names) hre25 (by omega) (fun _ _ h => h.elim) (fun _ _ h => h.elim)).trans
      (copy_names hlast' PC.ok CP _) hre56 (by have := PC.bo_le; omega) (fun x hx h => by
        rcases h with h | h
        · have := (PC.regs x h).1; omega
        · rw [sideNeed_regs] at h; exact List.mem_append.1 h) (fun _ _ h => h))
  case fam =>
    -- the pass of (HOME): two hop blocks that name no register, the test, the need of the fork, `+copy`
    rintro hH ⟨hF0, hQ0⟩ ⟨hF1, hQ1⟩
    obtain ⟨hH5, f5, _⟩ := hH.newBare B.ok so5 hc5
      (fun x hx => by rw [U5, if_neg (by omega), if_neg (by omega)])
      (fun x b hx hb y hy => by
        rw [U5] at hb
        split at hb
        · cases hb
          simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, ha1] at hy
        · split at hb
          · cases hb
            simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, ha0] at hy
          · rw [B.ok.unpM_none hx] at hb; cases hb)
      (fun x b hx hb => by
        rw [U5] at hb
        split at hb
        · cases hb; rfl
        · split at hb
          · cases hb; rfl
          · rw [B.ok.unpM_none hx] at hb; cases hb)
    obtain ⟨g6, f6⟩ := PC.fam hH5
    have f26 : FamFr s2 s6 := f5.trans f6 (by omega)
    have sp26 : ∀ l, l < s2.g.bo → HoonMap.get s6.sofp l = HoonMap.get s2.sofp l := fun l hl => by
      rw [PC.sofp_old l (by omega), sp5]
    have hside : GFree s6 (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) ∧
        PendFam s6 (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz) := by
      refine ⟨fun x hx => ?_, fun e he p hp x hx => ?_⟩
      · rcases hx with hx | ⟨e, he, hp, hx⟩
        · cases hx
        · rcases mem_sideNeed_ents he with ⟨_, b⟩ | ⟨e0, he0, a, b⟩ | ⟨_, b⟩ | ⟨e0, he0, a, b⟩
          · rw [b] at hx
            exact f26.noFam (hF0 x (Or.inl hx)) (B.r0 x (mem_lazyRegs.2 (Or.inl hx))).2
          · rw [b] at hx
            have hq : (⟨e0.o, e0.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex0.laz whole :=
              List.mem_map.2 ⟨e0, he0, rfl⟩
            rw [a, sp26 _ (eb0 _ _ _ hq).2] at hp
            exact f26.noFam (hF0 x (Or.inr ⟨e0, he0, hp, hx⟩)) (B.r0 x (mem_lazyRegs.2 (Or.inr ⟨_, hq, hx⟩))).2
          · rw [b] at hx
            exact f26.noFam (hF1 x (Or.inl hx)) (B.r1 x (mem_lazyRegs.2 (Or.inl hx))).2
          · rw [b] at hx
            have hq : (⟨e0.o, e0.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex1.laz whole :=
              List.mem_map.2 ⟨e0, he0, rfl⟩
            rw [a, sp26 _ (eb1 _ _ _ hq).2] at hp
            exact f26.noFam (hF1 x (Or.inr ⟨e0, he0, hp, hx⟩)) (B.r1 x (mem_lazyRegs.2 (Or.inr ⟨_, hq, hx⟩))).2
      · have hnew : ∀ l, s2.g.bo ≤ l → l < s5.g.bo → HoonMap.get s6.sofp l = none := fun l h1 h2 => by
          rw [PC.sofp_old l h2, sp5]; exact B.ok.sofp_none h1
        rcases mem_sideNeed_ents he with ⟨a, _⟩ | ⟨e0, he0, a, b⟩ | ⟨a, _⟩ | ⟨e0, he0, a, b⟩
        · rw [a, hnew _ (Nat.le_refl _) (by omega)] at hp; cases hp
        · rw [b] at hx
          have hq : (⟨e0.o, e0.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex0.laz whole :=
            List.mem_map.2 ⟨e0, he0, rfl⟩
          rw [a, sp26 _ (eb0 _ _ _ hq).2] at hp
          obtain ⟨c, hc, hf⟩ := hQ0 e0 he0 p hp x hx
          exact f26.grow p.o c x hc hf
        · rw [a, hnew _ (Nat.le_succ _) (by omega)] at hp; cases hp
        · rw [b] at hx
          have hq : (⟨e0.o, e0.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex1.laz whole :=
            List.mem_map.2 ⟨e0, he0, rfl⟩
          rw [a, sp26 _ (eb1 _ _ _ hq).2] at hp
          obtain ⟨c, hc, hf⟩ := hQ1 e0 he0 p hp x hx
          exact f26.grow p.o c x hc hf
    obtain ⟨g7, f7⟩ := copy_fam hlast' PC.ok CP g6 hside
    exact ⟨g7, f26.trans f7 hre56⟩
  · -- frame
    intro o ho hn0 hn1
    rw [L.frame o (by omega) (fun q hq => by
        rcases entL _ _ q hq with h | h | h | h
        · omega
        · omega
        · exact hn0 q h
        · exact hn1 q h), PC.frame o (by omega), U5, if_neg (by omega), if_neg (by omega)]
  · -- every old block stays
    intro o b hb
    have ho := unpM_lt B.ok (by rw [hb]; rfl)
    exact L.keep o b (by rw [PC.frame o (by omega), U5, if_neg (by omega), if_neg (by omega)]; exact hb)
  · -- the entries of the need handed back
    intro x hx
    obtain ⟨hex, e, he, heo⟩ := L.ent x hx
    refine ⟨hex, ?_⟩
    rcases he with he | he
    · have := ebC _ _ e he
      exact Or.inl (by omega)
    · rcases entL _ _ e he with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e, Or.inl h, heo⟩
      · exact Or.inr ⟨e, Or.inr h, heo⟩
  · -- its registers
    intro x hx
    obtain ⟨hlt, h⟩ := L.regs x hx
    refine ⟨hlt, ?_⟩
    rcases h with h | h | h
    · exact Or.inl (by omega)
    · have := (PC.regs x h).1
      exact Or.inl (by omega)
    · exact Or.inr (rPm x h)
  · -- the proxies
    intro k e h
    rcases L.cond k e h with h | ⟨hk, q, hq, htag⟩
    · rcases PC.cond k e h with h | h
      · rw [hc5] at h; exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inl h.2⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rcases entL _ _ q hq with ho | ho | h0 | h1
      · rw [ho, tagY] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · rw [ho, tagN] at htag
        exact Or.inl (by rw [← Option.some.inj htag]; exact hrb)
      · rw [tag26 q.o (eb0 _ _ q h0).2] at htag
        exact Or.inr ⟨q, Or.inl h0, htag⟩
      · rw [tag26 q.o (eb1 _ _ q h1).2] at htag
        exact Or.inr ⟨q, Or.inr h1, htag⟩
  · -- the tags of old blocks
    intro o ho
    rw [L.tags]; exact tag26 o ho
  · -- the tags at the entries and at the blocks of the bonds of their calls
    intro x hx t ht
    obtain ⟨_, e, he, heo⟩ := L.ent x hx
    rw [← heo, L.tags, L.sofp] at ht
    rcases he with he | he
    · exact Or.inl (PC.ent_tag e he t ht)
    · rcases entL _ _ e he with ho | ho | h0 | h1
      · rw [ho] at ht
        rcases ht with ht | ⟨p, hp, _⟩
        · rw [tagY] at ht; exact Or.inl (by rw [← Option.some.inj ht]; exact hrb)
        · rw [PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_refl _)] at hp; cases hp
      · rw [ho] at ht
        rcases ht with ht | ⟨p, hp, _⟩
        · rw [tagN] at ht; exact Or.inl (by rw [← Option.some.inj ht]; exact hrb)
        · rw [PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_succ _)] at hp; cases hp
      · refine Or.inr ⟨e, Or.inl h0, ?_⟩
        have hlt := (eb0 _ _ e h0).2
        rcases ht with ht | ⟨p, hp, ht⟩
        · exact Or.inl (by rw [← tag26 _ hlt]; exact ht)
        · rw [PC.sofp_old _ (by omega), sp5] at hp
          exact Or.inr ⟨p, hp, by rw [← tag26 _ (B.ok.lab_lt hp)]; exact ht⟩
      · refine Or.inr ⟨e, Or.inr h1, ?_⟩
        have hlt := (eb1 _ _ e h1).2
        rcases ht with ht | ⟨p, hp, ht⟩
        · exact Or.inl (by rw [← tag26 _ hlt]; exact ht)
        · rw [PC.sofp_old _ (by omega), sp5] at hp
          exact Or.inr ⟨p, hp, by rw [← tag26 _ (B.ok.lab_lt hp)]; exact ht⟩
  · -- the blocks of the bonds and the heads of the calls of the entries
    intro o ho hb
    obtain ⟨x, hx, p, hp, hb⟩ := hb
    have hs : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hp]; rfl
    rw [L.sofp] at hp
    rw [L.soft] at hb
    rcases copy_softs hlast' PC.ok CP x hx hs with he | he
    · exact absurd ⟨x, he, p, hp, hb⟩ (PC.blk o (by omega))
    · rcases entL _ _ x he with h | h | h0 | h1
      · rw [h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_refl _)] at hp; cases hp
      · rw [h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_succ _)] at hp; cases hp
      · have hlt := (eb0 _ _ x h0).2
        rw [PC.sofp_old _ (by omega), sp5] at hp
        have hpl := B.ok.lab_lt hp
        rw [PC.soft_old _ (by omega), so5] at hb
        exact Or.inl ⟨x, h0, p, hp, hb⟩
      · have hlt := (eb1 _ _ x h1).2
        rw [PC.sofp_old _ (by omega), sp5] at hp
        have hpl := B.ok.lab_lt hp
        rw [PC.soft_old _ (by omega), so5] at hb
        exact Or.inr ⟨x, h1, p, hp, hb⟩
  · -- an old soft call
    intro o ho
    rw [L.soft, PC.soft_old o (by omega), so5]
  · -- an old soft label
    intro l hl
    rw [L.sofp, PC.sofp_old l (by omega), sp5]
  · -- an old proxy
    intro k hk
    rw [L.cond_eq, PC.cond_old k (by omega), hc5]
  · -- `then.nex` is no block of a bond
    rw [L.soft]; exact PC.ok.soft_none hth7
  · -- the calls that the soft labels of the need handed back name
    intro x hx p hp
    obtain ⟨_, e, he, heo⟩ := L.ent x hx
    rw [L.sofp, ← heo] at hp
    rcases he with he | he
    · have := PC.lab_new e he p hp
      exact Or.inl (by omega)
    · rcases entL _ _ e he with h | h | h | h
      · rw [h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_refl _)] at hp; cases hp
      · rw [h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_succ _)] at hp; cases hp
      · exact Or.inr ⟨e, Or.inl h, heo⟩
      · exact Or.inr ⟨e, Or.inr h, heo⟩
  · -- the class of the need handed back
    intro x hx
    cases hs : HoonMap.get s7.sofp x.o with
    | none => exact hE.blk _ _ hs
    | some p0 =>
      have hs6 : (HoonMap.get s6.sofp x.o).isSome = true := by rw [← L.sofp, hs]; rfl
      rcases copy_softs hlast' PC.ok CP x hx hs6 with he | he
      · exact hE.mono s6 s7 x (gC x he) (by rw [L.sofp]) (fun p _ => by rw [L.soft])
      · rcases entL _ _ x he with h | h | h0 | h1
        · rw [L.sofp, h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_refl _)] at hs; cases hs
        · rw [L.sofp, h, PC.sofp_old _ (by omega), sp5, B.ok.sofp_none (Nat.le_succ _)] at hs; cases hs
        · have hlt := (eb0 _ _ x h0).2
          exact hE.mono s2 s7 x (g0 x h0) (by rw [L.sofp, PC.sofp_old _ (by omega), sp5])
            (fun p hp => by rw [L.soft, PC.soft_old _ (by have := B.ok.lab_lt hp; omega), so5])
        · have hlt := (eb1 _ _ x h1).2
          exact hE.mono s2 s7 x (g1 x h1) (by rw [L.sofp, PC.sofp_old _ (by omega), sp5])
            (fun p hp => by rw [L.soft, PC.soft_old _ (by have := B.ok.lab_lt hp; omega), so5])
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hO hF hR hS HQ HR
    have bR := hN.ridersE_lt hok0
    have rR := hN.sure_lt
    have bF : ∀ x ∈ w.frames, x.o < s0.g.bo := fun x hx => (hW.frames x hx).1
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    -- the last step: the need of the test, the need of the fork riding, both in one form
    have hW6 : WOld w s6 (nexCond.laz :: sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        have := (PC.regs x hm).1; omega
      · rw [hl]; intro hm
        have := rP x hm; omega
      · exact hxl l hl
    have hN6 : NeedsOK s6 (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => by have := rlt l hl x hx; omega, fun y hy => by have := (hN l hl).2 y hy; omega⟩
    have hRA6 : RidersApart ((nexCond.laz, A 0, whole) ::
        (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, A 0, whole) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have h1 := (PC.regs x hx).1
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            have := rP x hx'; omega
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have := rP x hx
          have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRA⟩⟩
    obtain ⟨fc, stepA⟩ := L.run w subj f rs hW6 hN6 hRA6
    -- the blocks `yes` and `nuh`
    obtain ⟨yesEq, nuhEq⟩ := mid_runs (gul := gul) hok0 B hs5 w subj fc rs hN bF hRA
    -- the premises of the call on the test
    have hFp : FitsS (gul := gul) code sup p subj := hF.six.1
    have hRp : ∀ x ∈ (sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs,
        ridesOn env.cod p x.1 x.2.1 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]
        show (hasParts Sure.bunt subj || _) = true
        simp [hasParts, fillReq_bunt]
      · exact ridesOn_sub env.cod _ p x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).1) (hR x hx)
    have hW5 : WOld w s5 (((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs).map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]
        intro hmem
        have := rP x hmem; omega
      · exact hxl l hl
    have hN5 : NeedsOK s5 (((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs).map (·.1)) := by
      intro l hl
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]
        exact ⟨fun x hx => by have := rP x hx; omega, hL5⟩
      · obtain ⟨hr', he⟩ := hN l hl
        exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
    have hA5 : RidersApart ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) :=
      List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
        have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
        have := rP x hx; omega, hRA⟩
    -- the equations, composed
    cases fuel with
    | zero => simp [nommF, nommA] at hS
    | succ n =>
    have hn6 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n6 p q r) =
        tbind (nommA libT gul ans n w.trace subj p) fun t =>
          match t with
          | Noun.atom 0 => nommA libT gul ans n w.trace subj q
          | Noun.atom 1 => nommA libT gul ans n w.trace subj r
          | _ => some (Tone.two w.trace) := rfl
    rw [hn6] at hS
    have hSp := tbind_isSome _ _ hS
    obtain ⟨fp, hpE⟩ : ∃ fp, RunSpec.blur (RunNexS (gul := gul) w s6 nexCond subj fc
          (riders nexCond.th.there ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
              ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)
          | x => x) :=
      EC w subj ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) n fc hW5 hN5 hA5
        (fun h => by cases h) hO.pred hFp hRp hSp
    have lhsE : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
              ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)
          | x => x) := by
      rw [← hpE]
      congr 1
    cases hpv : nommA libT gul ans n w.trace subj p with
    | none => rw [hpv] at hSp; cases hSp
    | some tp =>
      rw [hpv] at hS lhsE
      cases tp with
      | zero v =>
        simp only [tbind] at hS
        by_cases hv0 : v = A 0
        · subst hv0
          have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := hS
          obtain ⟨f', hq⟩ := HQ n fc rfl hSq
          refine ⟨f', ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n6 p q r) with
              | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
              | x => x)
          rw [lhsE, hn6, hpv]
          show RunSpec.blur (RunS (gul := gul) w s5 (jmp0 s2.g.bo)
              (riders s2.g.bo ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
            RunSpec.blur (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
              | x => x)
          rw [yesEq]
          exact hq
        · by_cases hv1 : v = A 1
          · subst hv1
            have hSr : (nommA libT gul ans n w.trace subj r).isSome = true := hS
            obtain ⟨f', hr⟩ := HR n fc rfl hSr
            refine ⟨f', ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n6 p q r) with
                | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
                | x => x)
            rw [lhsE, hn6, hpv]
            show RunSpec.blur (RunS (gul := gul) w s5 (jmp0 (s2.g.bo + 1))
                (riders (s2.g.bo + 1) ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs))) =
              RunSpec.blur (match nommA libT gul ans n w.trace subj r with
                | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
                | x => x)
            rw [nuhEq]
            exact hr
          · have hK : KS (gul := gul) w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
                ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs) =
                some (Tone.two w.trace) := by
              simp only [KS, hv0, hv1, if_false, crash]
            refine ⟨whole, ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n6 p q r) with
                | some (Tone.zero v) => KS (gul := gul) w s0 goal v whole rs
                | x => x)
            rw [lhsE, hn6, hpv]
            show RunSpec.blur (KS (gul := gul) w s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) v fp
                ((sideNeed s2.g.bo (s2.g.bo + 1) nex0.laz nex1.laz, subj, fc) :: rs)) = _
            rw [hK]
            cases v with
            | cell a b => rfl
            | atom a =>
              cases a with
              | zero => exact absurd rfl hv0
              | succ a =>
                cases a with
                | zero => exact absurd rfl hv1
                | succ a => rfl
      | _ =>
        refine ⟨whole, ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n6 p q r) with
            | some (Tone.zero v) => KS (gul := gul) w s0 goal v whole rs
            | x => x)
        rw [lhsE, hn6, hpv]
        rfl

/-! ## The case under a goal without a need -/

/-- A head of a flat goal (in the view clauses) is a target of the goal `%pick`. -/
theorem pickT_of_heads {goal : CGoalL LS} {t : Nat} (h : t ∈ Total.flatHeads goal) : PickT goal t := by
  cases goal with
  | pick z o => simpa [Total.flatHeads, PickT] using h
  | _ => simp [Total.flatHeads] at h

theorem Flat.needs {goal : CGoalL LS} (h : Flat goal) : goalNeeds goal = [] := by
  cases goal with
  | next laz th => cases h
  | done => rfl
  | pick z o => rfl

/-- **The two branches of the case under a goal without a need**, from what the two calls hand back. -/
theorem branches_flat {s0 s1 s2 : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex0 nex1 : NextL LS}
    (hok0 : StOK s0) (hG : GoalOK s0 goal) (P1 : Post s0 s1 goal region nex1)
    (P0 : Post s1 s2 goal region nex0) : Branches s0 s2 nex0 nex1 := by
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s1.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ht0' : s1.g.bo ≤ nex0.th.there ∨ nex0.th.there < s0.g.bo :=
    P0.th_new.imp id (fun h => GoalOK.pickT_lt hok0 hG h)
  have hle01 := P1.bo_le
  have hle12 := P0.bo_le
  have hre01 := P1.re_le
  have hre12 := P0.re_le
  have eb0 : ∀ v f q, q ∈ entries v nex0.laz f → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v f q hq => P0.ent_o v f q hq
  have eb1 : ∀ v f q, q ∈ entries v nex1.laz f → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v f q hq => P1.ent_o v f q hq
  exact
    { ns0 := by
        rcases P0.th_new with h | h
        · exact P0.th_soft h
        · have := GoalOK.pickT_lt hok0 hG h
          rw [P0.soft_old _ (by omega), P1.soft_old _ this]
          exact GoalOK.pickT_soft hG h
      ns1 := by rw [P0.soft_old _ ht1]; exact P1.th_softU hok0 hG
      ok := P0.ok
      bo_le := by omega
      re_le := by omega
      keep := fun o h => by
        have := unpM_lt hok0 h
        rw [P0.frame o (by omega), P1.frame o this]; exact h
      a0 := P0.th_args
      a1 := P1.th_args
      b0 := P0.th_blk
      b1 := ⟨bk1, by rw [P0.frame _ ht1]; exact hbk1, hpar1⟩
      e0 := fun x hx => ⟨by have := (P0.ent x hx).1; omega, (P0.ent x hx).2⟩
      e1 := fun x hx => ⟨(P1.ent x hx).1, P0.entAt P1.ok (P1.ent x hx).2⟩
      sofp_old := fun l hl => by rw [P0.sofp_old l (by omega), P1.sofp_old l hl]
      labs := ⟨s1.g.bo, hle01, fun q hq p hp => by
          rw [P0.sofp_old _ (eb1 _ _ q hq).2] at hp
          exact ⟨P1.lab_new q hq p hp, P1.ok.lab_lt hp⟩,
        fun q hq p hp => P0.lab_new q hq p hp⟩
      x01 := fun x hx => by have := eb1 _ _ x hx; omega
      x10 := fun x hx => by have := eb0 _ _ x hx; omega
      xe := fun x hx e he => by have := eb0 _ _ x hx; have := eb1 _ _ e he; omega
      o0 := P0.once
      o1 := fun x hx => P0.defs x (P1.regs x hx).2 (fun h => h) (P1.once x hx)
      owns := P1.own.old.trans P0.own.old P1.bo_le
      w0 := P0.own.g.ent
      w1 := fun q hq => P0.own.old.1 _ (eb1 (A 0) whole q hq).2 (P1.own.g.ent q hq)
      r0 := fun x hx => by have := P0.regs x hx; omega
      r1 := fun x hx => by have := P1.regs x hx; omega
      nd0 := P0.nodup
      nd1 := P1.nodup
      apart := fun x hx hx' => by have := P0.regs x hx; have := P1.regs x hx'; omega
      nc0 := P0.ncond
      nc1 := fun x hx => by
        cases e : HoonMap.get s2.g.cond x with
        | none => rfl
        | some v =>
          rcases P0.cond x v e with h | h
          · rw [P1.ncond x hx] at h; cases h
          · have := (P1.regs x hx).2; omega
      t0 := ⟨P0.keys, P0.norm⟩
      t1 := ⟨P1.keys, P1.norm⟩
      nb0 := P0.normB
      nb1 := P1.normB
      l0 := P0.lax
      l1 := P1.lax
      c0 := P0.celG
      c1 := P1.celG.keep P0.celKeep P0.parKeep ht1 (fun q hq => (eb1 (A 0) whole q hq).2)
      celK := P1.celKeep.trans P0.celKeep P1.bo_le
      parK := P1.parKeep.trans P0.parKeep P1.bo_le }

set_option maxHeartbeats 800000 in
/-- The case after its steps, with soft calls open or not: `Post` and `RunEqA` of the `%6`.  The three runs `rp`,
`rq`, `rr` of the parts are any runs that have (RUN): the proof reads only `SixSteps`, the last step and the
three hypotheses. -/
theorem six_main (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawGA ans gul (Ents E) pre rp env code sup p)
    (hq : RunLawGA ans gul (Ents E) pre rq env code sup q) (hr : RunLawGA ans gul (Ents E) pre rr env code sup r) (goal : CGoalL LS)
    (region : List Nat)
    (s0 : GenSf TM) (hflat : Flat goal) (hp0 : pre s0) (hok0 : StOK s0) (hG : GoalOK s0 goal) {nex1 : NextL LS}
    {s1 : GenSf TM} {nex0 : NextL LS} {s2 s5 : GenSf TM} {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps rp rq rr goal region s0 nex1 s1 nex0 s2 s5 yes nuh nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM)
    (hlast : liftS (copyL nexCond (sideNeed yes nuh nex0.laz nex1.laz)) s6 = some (nex, s7)) :
    pre s7 ∧ Post s0 s7 goal region nex ∧ RunEqA ans gul env code sup (Nomm.n6 p q r) goal s0 s7 nex ∧ Ents E s7 nex.laz := by
  obtain ⟨h1, h0, hmid, ha0, ha1, hc⟩ := st
  obtain ⟨hp1, P1, E1, g1⟩ := hr goal region s0 s1 nex1 h1 hflat hp0 hok0 hG (StatPre.of_flat hflat.needs)
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hG P1.frame P1.soft_old P1.celKeep
  obtain ⟨hp2, P0, E0, g0⟩ := hq goal region s1 s2 nex0 h0 hflat hp1 P1.ok hG1 (StatPre.of_flat hflat.needs)
  obtain ⟨hy, hn, hs5⟩ := hmid.eval P0.ok.nodrop
  subst hy hn
  have hp5 : pre s5 := hpre.same (by rw [hs5]; rfl) hp2
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s1.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ht0' : s1.g.bo ≤ nex0.th.there ∨ nex0.th.there < s0.g.bo :=
    P0.th_new.imp id (fun h => GoalOK.pickT_lt hok0 hG h)
  have hle01 := P1.bo_le
  have hle12 := P0.bo_le
  have hre01 := P1.re_le
  have hre12 := P0.re_le
  have eb0 : ∀ v f q, q ∈ entries v nex0.laz f → s1.g.bo ≤ q.o ∧ q.o < s2.g.bo := fun v f q hq => P0.ent_o v f q hq
  have eb1 : ∀ v f q, q ∈ entries v nex1.laz f → s0.g.bo ≤ q.o ∧ q.o < s1.g.bo := fun v f q hq => P1.ent_o v f q hq
  have B : Branches s0 s2 nex0 nex1 := branches_flat hok0 hG P1 P0
  have g1' : Ents E s2 nex1.laz := fun x hx =>
    hE.mono s1 s2 x (g1 x hx) (P0.sofp_old _ (eb1 _ _ x hx).2) (fun p hp => P0.soft_old _ (P1.ok.lab_lt hp))
  obtain ⟨hp7, T, g7, ET⟩ := six_tail (gul := gul) env code hpre hE rp p q r hp goal region region hok0 B g0 g1' hs5 hp5 hc
    nex s7 hlast (List.suffix_refl _)
  have bR1 : ∀ {rs : List Rider}, NeedsOK s0 (rs.map (·.1)) → ∀ (t : Nat), t < s0.g.bo →
      ∀ q ∈ riders t rs, q.o < s0.g.bo := fun hN t ht q hq => by
    rcases mem_riders hq with h | h
    · omega
    · exact hN.ridersE_lt hok0 q h
  have hle27 := T.bo_le
  have hre27 := T.re_le
  refine ⟨hp7, ⟨T.ok, by omega, by omega, ?_, ?_, ?_, ?_, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?_, ?_, T.nodup, T.ncond, ?_, ?_, ?_, ?_, T.lax, T.norm, T.normB, T.keys,
    ?_, fun _ => T.th_soft, fun h => absurd h (by have := T.th_new; omega),
    ((P1.jumps.trans P0.jumps P1.bo_le (fun _ _ h => h)).trans T.jumps (by omega) (fun t ht h => by
      rcases h with h | h
      · exact P0.th_new.resolve_left (by omega) |> (h ▸ ·)
      · exact P1.th_new.resolve_left (by omega) |> (h ▸ ·))),
    ((P1.defs.trans P0.defs hre01 (fun _ _ h => h)).trans T.defs (by omega) (fun x hx h => by
      rcases h with h | h
      · have := (P0.regs x h).1; omega
      · have := (P1.regs x h).1; omega)),
    T.once, fun _ => T.th_nojmp, OwnP.transNew B.owns T.own B.bo_le T.th_new,
    fun _ => (((P1.edges hok0.elt).trans (P0.edges P1.ok.elt) P1.bo_le (fun t h => Or.inl ⟨GoalOK.pickT_lt hok0 hG h, h⟩)).trans T.edges
      (by omega) (fun t h => by
        rcases h with h | h
        · rcases P0.th_new with a | a
          · exact Or.inr ⟨by omega, by rw [h]; exact (P0.th_nojmp (NoJmp.of_ge P1.ok a)).noEdge⟩
          · exact Or.inl ⟨by rw [h]; exact GoalOK.pickT_lt hok0 hG a, by rw [h]; exact a⟩
        · rcases P1.th_new with a | a
          · exact Or.inr ⟨by omega, by
              rw [h]
              exact (P0.jumps _ ht1 (fun hp => by have := GoalOK.pickT_lt hok0 hG hp; omega)
                (P1.th_nojmp (NoJmp.of_ge hok0 a))).noEdge⟩
          · exact Or.inl ⟨by rw [h]; exact GoalOK.pickT_lt hok0 hG a, by rw [h]; exact a⟩)),
    fun hs => T.born s0.g.bo (Nat.le_trans P1.bo_le P0.bo_le)
      (BornP.seqP (T1 := PickT goal) P1.ok.epiLt P1.bo_le (P1.born hs)
        (fun g hg hge => absurd (GoalOK.pickT_lt hok0 hG hg) (Nat.not_lt.2 hge)) (P0.born P1.ok.softTop)
        P0.recFr (P0.edges P1.ok.elt) P0.th_new (fun a => P0.th_nojmp (NoJmp.of_ge P1.ok a)))
      (BornP.keep P1.ok.epiLt P1.bo_le (P1.born hs) (P0.born P1.ok.softTop) P0.recFr
        (P0.edges P1.ok.elt).pfr ht1), ?fam, ?names, ?chain, fun h => T.shape (P0.shape (P1.shape h)),
      B.celK.trans T.celKeep B.bo_le, B.parK.trans T.parKeep B.bo_le, T.celG, fun hT _ _ => ?vw⟩, ?_, g7⟩
  case vw =>
    -- the three view clauses (track VL, 2026-12-23): the two branches, then the rest of the case; the entries
    -- of the first call are in flight across the second, and the view at an old block is the same behind a call
    -- toward a flat goal (`Total.VwFork.flat`)
    exact Total.VwFork.flat hok0 P1.ok P0.ok (P1.vw hT hok0 hG) (P0.vw hT P1.ok hG1) (T.vw hT)
      (fun h hh => GoalOK.pickT_lt hok0 hG (pickT_of_heads hh))
      P1.bo_le P1.re_le P0.bo_le P0.re_le P1.frame P1.soft_old P1.sofp_old P1.cond_old
      P0.frame P0.soft_old P0.sofp_old P0.cond_old
      (fun e he => eb1 (A 0) whole _ (List.mem_map.2 ⟨e, he, rfl⟩))
      (fun e he p hp => P1.lab_new _ (List.mem_map.2 ⟨e, he, rfl⟩) p hp)
      (fun e he => (eb0 (A 0) whole _ (List.mem_map.2 ⟨e, he, rfl⟩)).1)
      (fun e he p hp => P0.lab_new _ (List.mem_map.2 ⟨e, he, rfl⟩) p hp)
      P1.regs (fun r hr => (P0.regs r hr).1) ht1
  case chain =>
    intro hs
    refine T.chain s0.g.bo (Nat.le_trans P1.bo_le P0.bo_le)
      (P0.chainAfter P1.ok P1.bo_le (P1.chain hs)
        (fun t ht hn _ => absurd (GoalOK.pickT_lt hok0 hG ht) (Nat.not_lt.2 hn))) (fun hn _ => ?_) (fun hn _ => ?_)
    · rcases P0.th_new with a | a
      · exact (P0.own.th a).lp
      · exact absurd (GoalOK.pickT_lt hok0 hG a) (Nat.not_lt.2 hn)
    · rcases P1.th_new with a | a
      · exact (P0.own.old.1 _ ht1 (P1.own.th a)).lp
      · exact absurd (GoalOK.pickT_lt hok0 hG a) (Nat.not_lt.2 hn)
  case names =>
    -- the pass of (NAMES): the two branches, then the tail, which excuses what the branches made
    exact ((P1.names).trans (P0.names) P1.re_le P1.bo_le (fun _ _ h => h) (fun _ _ h => h)).trans
      (T.names) (Nat.le_trans P1.re_le P0.re_le) (Nat.le_trans P1.bo_le P0.bo_le) (fun x hx h => by
        rcases h with h | h
        · have := (P0.regs x h).1; have := P1.re_le; omega
        · have := (P1.regs x h).1; omega) (fun ep hep h => by
        obtain ⟨q, hq, e⟩ := h
        rcases hq with hq | hq
        · have := eb0 _ _ q hq; have := P1.bo_le; omega
        · have := eb1 _ _ q hq; have := P1.bo_le; omega)
  case fam =>
    -- the pass of (HOME): the two branches, the need of the first in flight across the second, the tail
    intro hH
    obtain ⟨gA, fA⟩ := P1.fam hH
    obtain ⟨gB, fB⟩ := P0.fam gA.1
    have gA2 : FamG s2 nex1.laz := P0.fly fB gB.1 gA.2 (fun x hx => (P1.regs x hx).2)
      (fun e he => (eb1 (A 0) whole _ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
    obtain ⟨g7', f7⟩ := T.fam gB.1 gB.2 gA2.2
    exact ⟨g7', (fA.trans fB hre01).trans f7 (by omega)⟩
  · intro o ho
    rw [T.frame o (by omega) (fun q hq => by have := eb0 _ _ q hq; omega)
      (fun q hq => by have := eb1 _ _ q hq; omega), P0.frame o (by omega), P1.frame o ho]
  · intro o ho
    rw [T.soft_old o (by omega), P0.soft_old o (by omega), P1.soft_old o ho]
  · intro l hl
    rw [T.sofp_old l (by omega), P0.sofp_old l (by omega), P1.sofp_old l hl]
  · intro k hk
    rw [T.cond_old k (by omega), P0.cond_old k (by omega), P1.cond_old k hk]
  · intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨?_, a⟩
    rcases b with b | ⟨e, he | he, heo⟩
    · omega
    · have := eb0 _ _ e he; omega
    · have := eb1 _ _ e he; omega
  · intro x hx
    obtain ⟨a, b⟩ := T.regs x hx
    refine ⟨?_, a⟩
    rcases b with b | b | b
    · omega
    · have := (P0.regs x b).1; omega
    · exact (P1.regs x b).1
  · intro k e h
    rcases T.cond k e h with h | ⟨hk, h | ⟨q, hq | hq, htag⟩⟩
    · rcases P0.cond k e h with h | h
      · rcases P1.cond k e h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr ⟨by omega, h.2⟩
    · exact Or.inr ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, P0.ent_tag q hq _ (Or.inl htag)⟩
    · exact Or.inr ⟨by omega, P1.ent_tag q hq _ (Or.inl (by rw [← P0.tags _ (eb1 _ _ q hq).2]; exact htag))⟩
  · intro o ho
    rw [T.tags o (by omega), P0.tags o (by omega), P1.tags o ho]
  · intro x hx t ht
    rcases T.ent_tag x hx t ht with h | ⟨e, he | he, h⟩
    · exact h
    · exact P0.ent_tag e he t h
    · refine P1.ent_tag e he t ?_
      have hlt := (eb1 _ _ e he).2
      rcases h with h | ⟨p, hp, h⟩
      · exact Or.inl (by rw [← P0.tags _ hlt]; exact h)
      · rw [P0.sofp_old _ hlt] at hp
        exact Or.inr ⟨p, hp, by rw [← P0.tags _ (P1.ok.lab_lt hp)]; exact h⟩
  · -- no old block is the block of the bond or the head of the call of an entry handed back
    intro o ho hb
    rcases T.blk o (by omega) hb with ⟨x, hx, p, hp, h⟩ | ⟨x, hx, p, hp, h⟩
    · exact P0.blk o (by omega) ⟨x, hx, p, hp, h⟩
    · have hlt := (eb1 _ _ x hx).2
      rw [P0.sofp_old _ hlt] at hp
      rw [P0.soft_old _ (P1.ok.lab_lt hp)] at h
      exact P1.blk o ho ⟨x, hx, p, hp, h⟩
  · -- the calls that the soft labels of the need handed back name
    intro x hx p hp
    rcases T.lab_new x hx p hp with h | ⟨e, he | he, heo⟩
    · omega
    · rw [← heo, T.sofp_old _ (eb0 _ _ e he).2] at hp
      have := P0.lab_new e he p hp
      omega
    · rw [← heo, T.sofp_old _ (by have := eb1 _ _ e he; omega), P0.sofp_old _ (eb1 _ _ e he).2] at hp
      exact P1.lab_new e he p hp
  · -- (RUN)
    intro σ w subj rs fuel f hW hN hRA hDR hO hF hR hS
    have bF : ∀ x ∈ w.frames, x.o < s0.g.bo := fun x hx => (hW.frames x hx).1
    refine ET w subj rs fuel f hW hN hRA hO hF hR hS ?_ ?_
    · -- the yes branch
      intro n fb _ hSq
      -- what the goal does is the same in the state before the no branch
      have Kq : ∀ v' f', KS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s1 goal v' f' rs =
          KS (gul := gul) w s0 goal v' f' rs := by
        intro v' f'
        cases goal with
        | next laz th => cases hflat
        | done => rfl
        | pick z o =>
          obtain ⟨_, _, ⟨bz, hbz, _⟩, ⟨bo, hbo, _⟩, _⟩ := hG
          have hz : z.there < s0.g.bo := unpM_lt hok0 (by rw [hbz]; rfl)
          have ho' : o.there < s0.g.bo := unpM_lt hok0 (by rw [hbo]; rfl)
          have fr : ∀ (t : Jmp), t.there < s0.g.bo →
              RunS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s1 t (riders t.there rs) =
                RunS (gul := gul) w s0 t (riders t.there rs) := fun t ht =>
            RunS_frame (gul := gul) hok0 P1.frame w
              { w with frames := entries subj nex1.laz fb ++ w.frames } rfl rfl rfl rfl _ _
              (fun x hx => HSame.of_old hok0 (P1.soft_old x hx) P1.cond_old (fun _ _ => by
                show pend s1 (riders t.there rs ++ (entries subj nex1.laz fb ++ w.frames)) x =
                  pend s0 (riders t.there rs ++ w.frames) x
                rw [pend_skip _ _ _ x (atBond_nil (fun y hy p hp => by
                  obtain ⟨y', hy', ho, _⟩ := entries_o hy
                  have := P1.lab_new y' hy' p (by rw [ho]; exact hp)
                  omega))]
                exact pend_congr (fun y hy => by
                  rcases List.mem_append.1 hy with hy | hy
                  · exact P1.sofp_old _ (bR1 hN _ ht y hy)
                  · exact P1.sofp_old _ (bF y hy)) x))
              (fun x hx m => by
              have z1 : (entries subj nex1.laz fb).filter (·.o == x) = [] :=
                filter_o_nil (fun y hy => by have := eb1 _ _ y hy; omega)
              rw [List.filter_append, List.filter_append, List.filter_append, z1, List.nil_append]) t ht
          simp only [KS, fr z hz, fr o ho', crash]
      have hFq : FitsS (gul := gul) code sup q subj := hF.six.2.1
      have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ q x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
      have hWq : WOld ({ w with frames := entries subj nex1.laz fb ++ w.frames } : World σ) s1
          (rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨y', hy', ho, hs⟩ := entries_o hy
          have a := P1.ent y' hy'
          refine ⟨by rw [← ho]; exact a.2.lt P1.ok, fun x hx => ?_⟩
          have b := P1.regs x (mem_lazyRegs.2 (Or.inr ⟨y', hy', by rw [hs]; exact hx⟩))
          refine ⟨b.2, fun l hl hmem => ?_⟩
          have := (hN l hl).1 x hmem
          omega
        · obtain ⟨hyo, hyr⟩ := hW.frames y hy
          exact ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, (hyr x hx).2⟩⟩
      have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
        ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun y hy => by have := (hN l hl).2 y hy; omega⟩
      obtain ⟨f', hqE⟩ : ∃ f', RunSpec.blur (RunNexS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames }
            s2 nex0 subj fb (riders nex0.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero v) => KS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s1 goal v f' rs
            | x => x) :=
        E0 _ subj rs n fb hWq hN1 hRA hDR (hO.weaken (by omega) (by omega)) hFq hRq hSq
      refine ⟨f', ?_⟩
      rw [hqE]
      cases nommA libT gul ans n w.trace subj q with
      | none => rfl
      | some tq =>
        cases tq with
        | zero v' => show RunSpec.blur (KS (gul := gul) _ s1 goal v' f' rs) = RunSpec.blur (KS (gul := gul) w s0 goal v' f' rs); rw [Kq]
        | _ => rfl
    · -- the no branch: the entries of the yes branch are at blocks made after it
      intro n fb _ hSr
      have hFr : FitsS (gul := gul) code sup r subj := hF.six.2.2
      have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ r x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
      have tr : RunNexS (gul := gul) { w with frames := entries subj nex0.laz fb ++ w.frames } s2 nex1 subj fb
            (riders nex1.th.there rs) = RunNexS (gul := gul) w s1 nex1 subj fb (riders nex1.th.there rs) :=
        RunS_frame (gul := gul) P1.ok P0.frame w
          { w with frames := entries subj nex0.laz fb ++ w.frames } rfl rfl rfl
          rfl _ _
          (fun x hx => HSame.of_old P1.ok (P0.soft_old x hx) P0.cond_old (fun _ _ => by
            show pend s2 ((about subj nex1.th.there nex1.laz fb ++ riders nex1.th.there rs) ++
                (entries subj nex0.laz fb ++ w.frames)) x =
              pend s1 ((about subj nex1.th.there nex1.laz fb ++ riders nex1.th.there rs) ++ w.frames) x
            rw [pend_skip _ _ _ x (atBond_nil (fun y hy p hp => by
              obtain ⟨y', hy', ho, _⟩ := entries_o hy
              have := P0.lab_new y' hy' p (by rw [ho]; exact hp)
              omega))]
            exact pend_congr (fun y hy => by
              refine P0.sofp_old _ ?_
              rcases List.mem_append.1 hy with hy | hy
              · rcases List.mem_append.1 hy with hy | hy
                · rw [about_eq] at hy
                  rcases List.mem_cons.1 hy with rfl | hy
                  · exact ht1
                  · exact (eb1 _ _ y hy).2
                · rcases mem_riders hy with h | h
                  · rw [h]; exact ht1
                  · have := hN.ridersE_lt hok0 y h; omega
              · have := bF y hy; omega) x))
          (fun x hx m => by
          have z1 : (entries subj nex0.laz fb).filter (·.o == x) = [] :=
            filter_o_nil (fun y hy => by have := eb0 _ _ y hy; omega)
          simp only [List.filter_append, z1, List.nil_append]) nex1.th ht1
      rw [tr]
      exact E1 w subj rs n fb hW hN hRA hDR (hO.weaken (by omega) (by omega)) hFr hRr hSr

/-- **(RUN) for `[%6 p q r]` toward every goal without a need, `mono` `|`**, whatever soft calls are open, from
(RUN) for `p`, `q` and `r` toward the goals without a need. -/
theorem six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawA ans gul Ev (Ents E) env snd code sup p) (hq : RunLawA ans gul Ev (Ents E) env snd code sup q)
    (hr : RunLawA ans gul Ev (Ents E) env snd code sup r) : RunLawA ans gul Ev (Ents E) env snd code sup (Nomm.n6 p q r) := by
  intro goal region s0 s7 nex h hflat hp0 hok hG _
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  exact six_main (gul := gul) env code PreOK.envIf hE _ _ _ p q r hp hq hr goal region s0 hflat hp0 hok hG st nex s7
    ((twin_copyLS _ _).toLift hb)

/-- **The same at `mono` `&`** (`runLCHR`), from a state with no soft call open. -/
theorem six_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawHA ans gul (Ents E) env snd code sup p) (hq : RunLawHA ans gul (Ents E) env snd code sup q)
    (hr : RunLawHA ans gul (Ents E) env snd code sup r) : RunLawHA ans gul (Ents E) env snd code sup (Nomm.n6 p q r) := by
  intro goal region s0 s7 nex h hflat hp0 hok hG _
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  exact six_main (gul := gul) env code PreOK.none hE _ _ _ p q r hp hq hr goal region s0 hflat hp0 hok hG st nex s7 hb

end Formalization.SkaModel.RunSpec
