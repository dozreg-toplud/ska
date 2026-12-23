import lemmas.RunS.RunVwRide
import lemmas.RunS.RunVwLeaf
import lemmas.RunS.RunVwHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view at a fork: the kit of `%6` (track VL, 2026-12-23)

The case `%6` (`six_tail`, `six_main` of `RunSix.lean`, `six_next_main` of `RunSixNext.lean`) runs its two
branches one after the other toward the same goal, puts the two hop blocks `yes` and `nuh` (`sixMid`), runs the
test toward `[%pick yes nuh]` with the entries of the need of the fork in flight, and joins by `+copy`.  This file
has its view clauses (sections 1 to 4 are about what is live and about the jumps; the clause on the sources of
the requests, in its text of 2026-12-23 with (SRC-AP) beside it, is in sections 5 and 6):

1. `OnTop G G' n`: `G'` is `G` with no more definitions below `n` and with new blocks from `n` on that pass
   nothing and jump below `n`.  Reach and definitions below `n` are those of `G` (`OnTop.gFrom`, `OnTop.defB`),
   (ARG-ND) is kept (`OnTop.argND`), and (ARG-NS) holds toward every new label (`OnTop.argNS`: nothing reaches
   it).
2. The view at one label for two lists of entries (`viewE_simAt`), the view of the block that `+emit` put with
   entries at the new label (`viewE_emitS_ents`), what is live at a hop block with entries at it (`Live.topHop`).
3. **The frame of a call toward a flat goal**: the view at an old block is the same (`viewE_flatOld`), so what
   is live at an old block behind was live there before (`Live.flatOld`).  The call changes no old block
   (`Post.frame`), no old call, soft label or proxy; an entry of the need handed back is at a new label, and at
   a soft label only of a new call, whose head is the label behind the block of its bond (`CallShape.pos`), so
   no old block gets a fill or a request op.
4. The two hop blocks of the fork with the entries of the need of the fork (`ForkEnts`): `forkMid_onTop`,
   `forkMid_live0`, `forkMid_live1`.
5. The rest of a fork (the two hop blocks, the test, `+copy`), clause by clause: `forkTail_live`,
   `forkTail_arg`, `forkTail_src`.
6. **`VwFork`**, the three clauses of the rest of a fork as one field (of `Tail` of `RunSix.lean`):
   `VwFork.tail` pays it from the clauses of the test and of `+copy` (the form between two sides, `VwG`; the law
   of `+copy` is `VwG.copy` of `RunVwCopy.lean`, track VC), `VwFork.flat` makes the clauses of a fork toward a
   flat goal (`six_main`) from those of its two branches and of the rest.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. A graph with new blocks on top -/

/-- `G'` is `G` with no more definitions at the labels below `n`, and with new blocks from `n` on whose jumps pass
no register and go below `n`. -/
structure OnTop (G G' : BG) (n : Nat) : Prop where
  old : ∀ k b', k < n → G' k = some b' → ∃ b, G k = some b ∧ b.fin = b'.fin ∧ ∀ r ∈ blockDefs b', r ∈ blockDefs b
  lab : ∀ k b j, G k = some b → j ∈ getJmps b.fin → j.there < n
  new : ∀ k b', n ≤ k → G' k = some b' → ∀ j ∈ getJmps b'.fin, (∀ r, some r ∉ j.args) ∧ j.there < n

theorem OnTop.gFrom {G G' : BG} {n : Nat} (h : OnTop G G' n) {x z : Nat} (hg : GFrom G' x z) (hx : x < n) :
    GFrom G x z ∧ z < n := by
  induction hg with
  | refl x => exact ⟨GFrom.refl _, hx⟩
  | step hb hj _ ih =>
    obtain ⟨b, hb0, hf, _⟩ := h.old _ _ hx hb
    have hj0 := hj
    rw [← hf] at hj0
    obtain ⟨g, hz⟩ := ih (h.lab _ b _ hb0 hj0)
    exact ⟨GFrom.step hb0 hj0 g, hz⟩

theorem OnTop.jmp_lt {G G' : BG} {n : Nat} (h : OnTop G G' n) {y : Nat} {b' : Blob} {j : Jmp}
    (hb : G' y = some b') (hj : j ∈ getJmps b'.fin) : j.there < n := by
  rcases Nat.lt_or_ge y n with hy | hy
  · obtain ⟨b, hb0, hf, _⟩ := h.old _ _ hy hb
    exact h.lab _ b _ hb0 (by rw [hf]; exact hj)
  · exact (h.new _ _ hy hb j hj).2

theorem OnTop.defB {G G' : BG} {n : Nat} (h : OnTop G G' n) {x r : Nat} (hd : DefB G' x r) (hx : x < n) :
    DefB G x r := by
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  obtain ⟨g, hzn⟩ := h.gFrom hg hx
  obtain ⟨b, hb, _, hdd⟩ := h.old _ _ hzn hz
  exact ⟨z, b, g, hb, hdd r hr⟩

/-- (ARG-ND) is kept: an old jump passes what it passed toward a block that defines no more below it; a new
jump passes nothing. -/
theorem OnTop.argND {G G' : BG} {n : Nat} (h : OnTop G G' n) (h0 : ArgND G) : ArgND G' := by
  intro y b' j hb' hj r hr hd
  rcases Nat.lt_or_ge y n with hy | hy
  · obtain ⟨b, hb0, hf, _⟩ := h.old _ _ hy hb'
    have hj0 : j ∈ getJmps b.fin := by rw [hf]; exact hj
    exact h0 y b j hb0 hj0 r hr (h.defB hd (h.lab _ b _ hb0 hj0))
  · exact (h.new _ _ hy hb' j hj).1 r hr

/-- (ARG-NS) toward a new label, for any registers: no jump reaches it. -/
theorem OnTop.argNS {G G' : BG} {n : Nat} (h : OnTop G G' n) {t : Nat} (ht : n ≤ t) (X : List Nat) :
    ArgNS G' t X := by
  intro y b' j hb' hj r hr hg
  exact absurd (h.gFrom hg (h.jmp_lt hb' hj)).2 (Nat.not_lt.2 ht)

/-! ## 2. The view at one label -/

theorem softHome_none_of {s : GenSf TM} {l : Nat} (h : HoonMap.get s.sofp l = none) : softHome s l = none := by
  unfold softHome
  rw [h]
  rfl

theorem softHome_someK {s : GenSf TM} {l k : Nat} (h : softHome s l = some k) :
    ∃ p c, HoonMap.get s.sofp l = some p ∧ HoonMap.get s.soft p.o = some c ∧ c.head = k := by
  unfold softHome at h
  cases hp : HoonMap.get s.sofp l with
  | none => rw [hp] at h; simp at h
  | some p =>
    rw [hp] at h
    cases hc : HoonMap.get s.soft p.o with
    | none => simp [hc] at h
    | some c => exact ⟨p, c, rfl, hc, by simpa [hc] using h⟩

/-- The view at the label `k` for a list of entries, against the view of the same state for a list with at least
its fills at `k`: the same end, no more definitions (`viewE_sim` of `RunVwRide.lean` at one label). -/
theorem viewE_simAt {ents ents' : List (LazyEnt LS)} {s : GenSf TM} {k : Nat}
    (ho : ∀ x, x ∈ entOwnL ents' s k → x ∈ entOwnL ents s k)
    (hs : ∀ x, x ∈ entSoftL ents' s k → x ∈ entSoftL ents s k) {b' : Blob} (hb' : viewE ents' s k = some b') :
    ∃ b, viewE ents s k = some b ∧ b.fin = b'.fin ∧ ∀ r ∈ blockDefs b', r ∈ blockDefs b := by
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb'; cases hb'
  · rw [viewE_ne ents' s hk] at hb'
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb'; cases hb'
    | some b =>
      rw [hraw] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      subst hb'
      refine ⟨⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL ents s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL ents s k), renFin (unproxy s.g.cond) b.fin⟩,
        by rw [viewE_ne ents s hk, hraw]; rfl, rfl, fun r hr => ?_⟩
      simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hr ⊢
      rcases hr with h | (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl (ho r h)))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (hs r h))

/-- The view of the block that `+emit` put, with the entries of the list at the new label: their fills, the
block with proxies read as their bases, the fills of the entries at soft labels. -/
theorem viewE_emitS_ents (ents : List (LazyEnt LS)) (s : GenSf TM) (b : Blob) (h0 : s.g.bo ≠ 0)
    (hreq : reqOps s.soft s.g.bo = []) :
    viewE ents (emitS s b) s.g.bo = some ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwnL ents (emitS s b) s.g.bo) ++ b.body.map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoftL ents (emitS s b) s.g.bo), renFin (unproxy s.g.cond) b.fin⟩ := by
  rw [viewE_ne ents (emitS s b) h0]
  show (HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) s.g.bo).map _ = _
  rw [HoonMap.get_put, if_pos rfl]
  show some (⟨b.par.map (unproxy s.g.cond),
    fillOps (entOwnL ents (emitS s b) s.g.bo) ++ (b.body ++ reqOps s.soft s.g.bo).map (renPole (unproxy s.g.cond)) ++
      fillOps (entSoftL ents (emitS s b) s.g.bo), renFin (unproxy s.g.cond) b.fin⟩ : Blob) = _
  rw [hreq, List.append_nil]

/-- The block `[~ ~ %hop j]`. -/
abbrev hopB (j : Jmp) : Blob := ⟨[], [], Termin.hop j⟩

/-- **What is live at a hop block with entries at it**: it is filled by none of the entries at the block, and is
live at the target. -/
theorem Live.topHop {ents : List (LazyEnt LS)} {s : GenSf TM} {j : Jmp} {g : List Nat} (h0 : s.g.bo ≠ 0)
    (hreq : reqOps s.soft s.g.bo = []) (ha : j.args = [])
    (hown : ∀ r ∈ g, r ∈ entOwnL ents (emitS s (hopB j)) s.g.bo) {r : Nat}
    (h : Live (viewE ents (emitS s (hopB j))) s.g.bo r) :
    r ∉ g ∧ Live (viewE ents (emitS s (hopB j))) j.there r := by
  rcases Live.inv h (viewE_emitS_ents ents s (hopB j) h0 hreq) with ⟨i, hr, _, _⟩ | ⟨j', hj', hl, hd⟩
  · exfalso
    rcases readAt_iff.1 hr with ⟨op, hop, hro⟩ | ⟨_, hrf⟩
    · have hm : op ∈ fillOps (entOwnL ents (emitS s (hopB j)) s.g.bo) ++
          (hopB j).body.map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL ents (emitS s (hopB j)) s.g.bo) := List.mem_of_getElem? hop
      rcases List.mem_append.1 hm with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · rw [fillOps_reads h1] at hro; cases hro
        · have h1' : op ∈ ([] : List Pole) := h1
          cases h1'
      · rw [fillOps_reads h1] at hro; cases hro
    · have hrf' : r ∈ finRegs (renFin (unproxy s.g.cond) (Termin.hop j)) := hrf
      rw [finRegs_renFin] at hrf'
      simp [finRegs, Opt.jmpRegs, ha] at hrf'
  · have hj2 : j' ∈ getJmps (renFin (unproxy s.g.cond) (Termin.hop j)) := hj'
    have ht := renFin_tgt hj2
    have ej : j'.there = j.there := by simpa [finTargets] using ht
    rw [ej] at hl
    refine ⟨fun hm => hd ?_, hl⟩
    simp only [blockDefs, List.filterMap_append, fillOps_dst, List.mem_append]
    exact Or.inr (Or.inl (Or.inl (hown r hm)))

/-! ## 3. The frame of a call toward a flat goal -/

/-- **The view at an old block is the same behind a call toward a flat goal.**  `E`: the entries of the need
handed back; `F`: the entries in flight. -/
theorem viewE_flatOld {sa sb : GenSf TM} {E F : List (LazyEnt LS)} (hoka : StOK sa) (hokb : StOK sb)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hso : ∀ o, o < sa.g.bo → HoonMap.get sb.soft o = HoonMap.get sa.soft o)
    (hsp : ∀ l, l < sa.g.bo → HoonMap.get sb.sofp l = HoonMap.get sa.sofp l)
    (hco : ∀ k, k < sa.g.re → HoonMap.get sb.g.cond k = HoonMap.get sa.g.cond k)
    (hE : ∀ e ∈ E, sa.g.bo ≤ e.o)
    (hEl : ∀ e ∈ E, ∀ p, HoonMap.get sb.sofp e.o = some p → sa.g.bo ≤ p.o)
    (hF : FlightOK sa F) {k : Nat} (hk : k < sa.g.bo) :
    viewE (E ++ F) sb k = viewE F sa k := by
  by_cases hk0 : k = 0
  · rw [hk0, viewE_zero, viewE_zero]
  -- the soft home of an old label is the same
  have hhome : ∀ l, l < sa.g.bo → softHome sb l = softHome sa l := fun l hl => by
    unfold softHome
    rw [hsp l hl]
    cases hp : HoonMap.get sa.sofp l with
    | none => rfl
    | some p =>
      have hpo : p.o < sa.g.bo := by
        have := hoka.sofp l p hp
        cases he : HoonMap.get sa.soft p.o with
        | none => rw [he] at this; cases this
        | some e => exact hoka.key_lt he
      show (HoonMap.get sb.soft p.o).map (fun c => c.head) = (HoonMap.get sa.soft p.o).map (fun c => c.head)
      rw [hso p.o hpo]
  -- the head of a call is the label behind the block of its bond
  have hheada : ∀ o c, HoonMap.get sa.soft o = some c → c.head = o + 1 :=
    fun o c hc => (hoka.dom.shape o c hc).pos.2.2
  have hheadb : ∀ o c, HoonMap.get sb.soft o = some c → c.head = o + 1 :=
    fun o c hc => (hokb.dom.shape o c hc).pos.2.2
  have hinja : HeadInjK sa.soft := fun x e x' e' h h' he => by
    have := hheada x e h
    have := hheada x' e' h'
    omega
  have hinjb : HeadInjK sb.soft := fun x e x' e' h h' he => by
    have := hheadb x e h
    have := hheadb x' e' h'
    omega
  have e1 : entOwnL (E ++ F) sb k = entOwnL F sa k := by
    unfold entOwnL entOwn
    show ((E ++ F).filter _).flatMap _ = (F.filter _).flatMap _
    rw [List.filter_append]
    have hE0 : E.filter (fun e => softHome sb e.o == Option.none && e.o == k) = [] :=
      List.filter_eq_nil_iff.2 (fun e he hc => by
        have hE' := hE e he
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h2 := hc.2
        omega)
    have hFc : F.filter (fun e => softHome sb e.o == Option.none && e.o == k) =
        F.filter (fun e => softHome sa e.o == Option.none && e.o == k) :=
      List.filter_congr (fun e he => by
        show (softHome sb e.o == Option.none && e.o == k) = (softHome sa e.o == Option.none && e.o == k)
        rw [hhome e.o (hF e he)])
    rw [hE0, List.nil_append, hFc]
  have e2 : entSoftL (E ++ F) sb k = entSoftL F sa k := by
    unfold entSoftL entSoft
    show ((E ++ F).filter _).flatMap _ = (F.filter _).flatMap _
    rw [List.filter_append]
    have hE0 : E.filter (fun e => softHome sb e.o == some k) = [] :=
      List.filter_eq_nil_iff.2 (fun e he hc => by
        obtain ⟨p, c, hp, hcc, hk'⟩ := softHome_someK (beq_iff_eq.1 hc)
        have h1 := hEl e he p hp
        have h2 := hheadb p.o c hcc
        omega)
    have hFc : F.filter (fun e => softHome sb e.o == some k) = F.filter (fun e => softHome sa e.o == some k) :=
      List.filter_congr (fun e he => by
        show (softHome sb e.o == some k) = (softHome sa e.o == some k)
        rw [hhome e.o (hF e he)])
    rw [hE0, List.nil_append, hFc]
  have e3 : reqOps sb.soft k = reqOps sa.soft k :=
    reqOps_same hinja hinjb
      (fun x e hx hh => Or.inr (by
        have := hheada x e hx
        rw [hso x (by omega)]; exact hx))
      (fun x e hx hh => Or.inr (by
        have := hheadb x e hx
        rw [← hso x (by omega)]; exact hx))
  -- the registers of the request ops of an old call are old
  have hreq : ∀ p ∈ reqOps sa.soft k, ∀ x ∈ Opt.poleRegs p, x < sa.g.re := by
    intro p hp x hx
    unfold reqOps at hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at hp
    rcases hp with ⟨pr, ⟨hpr, _⟩, q, hq, rfl⟩ | ⟨pr, ⟨hpr, _⟩, q, hq, hp2⟩
    · have hg := (Formalization.Compiler.TreapMap.mem_tap sa.soft pr.1 pr.2).1 hpr
      have h1 := (hoka.soft.req pr.1 pr.2 hg q hq).1
      have e : x = q.1 := by simpa [Opt.poleRegs] using hx
      omega
    · have hg := (Formalization.Compiler.TreapMap.mem_tap sa.soft pr.1 pr.2).1 hpr
      unfold fillOps at hp2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp2
      have h1 := (hoka.soft.req pr.1 pr.2 hg q hq).2 y hy
      have e : x = y := by simpa [Opt.poleRegs] using hx
      omega
  have e4 : (reqOps sa.soft k).map (renPole (unproxy sb.g.cond)) =
      (reqOps sa.soft k).map (renPole (unproxy sa.g.cond)) :=
    List.map_congr_left (fun p hp => renPole_congr _ _ p (fun x hx => unproxy_congr (hco x (hreq p hp x hx))))
  rw [viewE_ne (E ++ F) sb hk0, viewE_ne F sa hk0, e1, e2, e3]
  have hfr' := hfr k hk
  rw [get_unpM, get_unpM] at hfr'
  cases ha : HoonMap.get sa.g.blocks k with
  | none =>
    rw [ha] at hfr'
    cases hb : HoonMap.get sb.g.blocks k with
    | none => rfl
    | some b => rw [hb] at hfr'; simp at hfr'
  | some a =>
    rw [ha] at hfr'
    cases hb : HoonMap.get sb.g.blocks k with
    | none => rw [hb] at hfr'; simp at hfr'
    | some b =>
      rw [hb] at hfr'
      have hbb : renBlob (unproxy sb.g.cond) b = renBlob (unproxy sa.g.cond) a := Option.some.inj hfr'
      have h1 : b.par.map (unproxy sb.g.cond) = a.par.map (unproxy sa.g.cond) := congrArg Blob.par hbb
      have h2 : b.body.map (renPole (unproxy sb.g.cond)) = a.body.map (renPole (unproxy sa.g.cond)) :=
        congrArg Blob.body hbb
      have h3 : renFin (unproxy sb.g.cond) b.fin = renFin (unproxy sa.g.cond) a.fin := congrArg Blob.fin hbb
      simp only [Option.map_some]
      rw [List.map_append, List.map_append, h1, h2, h3, e4]

/-- **What is live at an old block behind a call toward a flat goal was live there before.** -/
theorem Live.flatOld {sa sb : GenSf TM} {E F : List (LazyEnt LS)} (hoka : StOK sa) (hokb : StOK sb)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hso : ∀ o, o < sa.g.bo → HoonMap.get sb.soft o = HoonMap.get sa.soft o)
    (hsp : ∀ l, l < sa.g.bo → HoonMap.get sb.sofp l = HoonMap.get sa.sofp l)
    (hco : ∀ k, k < sa.g.re → HoonMap.get sb.g.cond k = HoonMap.get sa.g.cond k)
    (hE : ∀ e ∈ E, sa.g.bo ≤ e.o)
    (hEl : ∀ e ∈ E, ∀ p, HoonMap.get sb.sofp e.o = Option.some p → sa.g.bo ≤ p.o)
    (hF : FlightOK sa F) {k r : Nat} (hk : k < sa.g.bo) (h : Live (viewE (E ++ F) sb) k r) :
    Live (viewE F sa) k r :=
  (Live.under (G := viewE F sa) (G' := viewE (E ++ F) sb) (T := fun t => sa.g.bo ≤ t)
    (fun k' hk' => viewE_flatOld hoka hokb hfr hso hsp hco hE hEl hF (Nat.lt_of_not_le hk'))
    (fun t ht hg => absurd (viewE_from_lt hoka.lab hg hk) (Nat.not_lt.2 ht))).1 h

/-! ## 4. The two hop blocks of a fork -/

/-- **The entries of the need of a fork** whose two hop blocks are at `n` and `n + 1`, as a list `S`: every
entry of a branch (`E0`, `E1`) is in it at its place with its need; an entry of it is the sure need of the first
branch at `n`, the sure need of the second at `n + 1`, or an entry of a branch; the sure need of a branch that
names a register is in it. -/
structure ForkEnts (n : Nat) (E0 E1 S : List (LazyEnt LS)) (sur0 sur1 : Sure LS) : Prop where
  up : ∀ e ∈ E0 ++ E1, ∃ e' ∈ S, e'.o = e.o ∧ e'.sure = e.sure
  dn : ∀ e' ∈ S, (e'.o = n ∧ e'.sure = sur0) ∨ (e'.o = n + 1 ∧ e'.sure = sur1) ∨
    ∃ e ∈ E0 ++ E1, e.o = e'.o ∧ e.sure = e'.sure
  yes : ∀ r ∈ flattenNeed sur0.ned, ∃ e' ∈ S, e'.o = n ∧ e'.sure = sur0
  nuh : ∀ r ∈ flattenNeed sur1.ned, ∃ e' ∈ S, e'.o = n + 1 ∧ e'.sure = sur1

/-- What is live in the view for the entries of the fork is live in the view for the entries of the branches
(the same state: every fill of a branch's entry is a fill of the fork's). -/
theorem ForkEnts.live {n : Nat} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    (hS : ForkEnts n E0 E1 S sur0 sur1) {s : GenSf TM} {k r : Nat} (h : Live (viewE (S ++ F) s) k r) :
    Live (viewE (E0 ++ E1 ++ F) s) k r :=
  Live.viewE_ents rfl rfl rfl
    (fun k x hx => by
      obtain ⟨e, he, a1, a2, a3⟩ := mem_entOwnL.1 hx
      rcases List.mem_append.1 he with h | h
      · obtain ⟨e', he', a, c⟩ := hS.up e h
        exact mem_entOwnL.2 ⟨e', List.mem_append_left _ he', by rw [a]; exact a1, by rw [a]; exact a2,
          by rw [c]; exact a3⟩
      · exact mem_entOwnL.2 ⟨e, List.mem_append_right _ h, a1, a2, a3⟩)
    (fun k x hx => by
      obtain ⟨e, he, a1, a3⟩ := mem_entSoftL.1 hx
      rcases List.mem_append.1 he with h | h
      · obtain ⟨e', he', a, c⟩ := hS.up e h
        exact Or.inr (mem_entSoftL.2 ⟨e', List.mem_append_left _ he', by rw [a]; exact a1, by rw [c]; exact a3⟩)
      · exact Or.inr (mem_entSoftL.2 ⟨e, List.mem_append_right _ h, a1, a3⟩)) h

/-- The state behind the two hop blocks of a fork (`sixMid` of `RunSix.lean` without its tags). -/
abbrev mid2 (s : GenSf TM) (j0 j1 : Jmp) : GenSf TM := emitS (emitS s (hopB j0)) (hopB j1)

theorem get_emit2 (s : GenSf TM) (b0 b1 : Blob) (k : Nat) :
    HoonMap.get (emitS (emitS s b0) b1).g.blocks k =
      if k = s.g.bo + 1 then some b1 else if k = s.g.bo then some b0 else HoonMap.get s.g.blocks k := by
  show HoonMap.get (HoonMap.put (HoonMap.put s.g.blocks s.g.bo b0) (s.g.bo + 1) b1) k = _
  rw [HoonMap.get_put, HoonMap.get_put]

/-- A label at or above `bo-gen` is no soft label. -/
theorem sofp_none_of_ge {s : GenSf TM} (hok : StOK s) {l : Nat} (hl : s.g.bo ≤ l) :
    HoonMap.get s.sofp l = none := by
  cases hp : HoonMap.get s.sofp l with
  | none => rfl
  | some p => exact absurd (hok.soft.lab l p hp).1 (Nat.not_lt.2 hl)

/-- The labels and the jump targets of the state behind one hop block. -/
theorem lab_emitHop {s : GenSf TM} (hok : StOK s) {j : Jmp} (ht : j.there < s.g.bo) :
    ∀ o b0, HoonMap.get (emitS s (hopB j)).g.blocks o = some b0 →
      o < (emitS s (hopB j)).g.bo ∧ ∀ t ∈ finTargets b0.fin, t < (emitS s (hopB j)).g.bo := by
  intro o b0 hb
  have hb' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo (hopB j)) o = some b0 := hb
  rw [HoonMap.get_put] at hb'
  by_cases ho : o = s.g.bo
  · rw [if_pos ho] at hb'
    have e : hopB j = b0 := Option.some.inj hb'
    subst e
    refine ⟨by rw [ho]; exact Nat.lt_succ_self _, fun t ht' => ?_⟩
    have e' : t = j.there := by simpa [finTargets] using ht'
    rw [e']
    exact Nat.lt_succ_of_lt ht
  · rw [if_neg ho] at hb'
    obtain ⟨a, c⟩ := hok.lab o b0 hb'
    exact ⟨Nat.lt_succ_of_lt a, fun t ht' => Nat.lt_succ_of_lt (c t ht')⟩

/-- **The two hop blocks of a fork, with the entries of the fork in the view behind, are blocks on top of the
view for the entries of the branches.** -/
theorem forkMid_onTop {s : GenSf TM} {j0 j1 : Jmp} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    (hok : StOK s) (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo)
    (ht1 : j1.there < s.g.bo) (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) :
    OnTop (viewE (E0 ++ E1 ++ F) s) (viewE (S ++ F) (mid2 s j0 j1)) s.g.bo := by
  have hspn : ∀ l, s.g.bo ≤ l → softHome s l = none := fun l hl => softHome_none_of (sofp_none_of_ge hok hl)
  refine ⟨fun k b' hk hb' => ?_, fun k b j hb hj => ?_, fun k b' hk hb' j hj => ?_⟩
  · rw [viewE_emitS_old (S ++ F) (emitS s (hopB j0)) (hopB j1) (Nat.ne_of_lt (Nat.lt_succ_of_lt hk)),
      viewE_emitS_old (S ++ F) s (hopB j0) (Nat.ne_of_lt hk)] at hb'
    refine viewE_simAt (fun x hx => ?_) (fun x hx => ?_) hb'
    · obtain ⟨e', he', h1, h2, h3⟩ := mem_entOwnL.1 hx
      rcases List.mem_append.1 he' with h | h
      · rcases hS.dn e' h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨e, he, a, c⟩
        · omega
        · omega
        · exact mem_entOwnL.2 ⟨e, List.mem_append_left _ he, by rw [a]; exact h1, by rw [a]; exact h2,
            by rw [c]; exact h3⟩
      · exact mem_entOwnL.2 ⟨e', List.mem_append_right _ h, h1, h2, h3⟩
    · obtain ⟨e', he', h1, h3⟩ := mem_entSoftL.1 hx
      rcases List.mem_append.1 he' with h | h
      · rcases hS.dn e' h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨e, he, a, c⟩
        · rw [a, hspn _ (Nat.le_refl _)] at h1; cases h1
        · rw [a, hspn _ (Nat.le_succ _)] at h1; cases h1
        · exact mem_entSoftL.2 ⟨e, List.mem_append_left _ he, by rw [a]; exact h1, by rw [c]; exact h3⟩
      · exact mem_entSoftL.2 ⟨e', List.mem_append_right _ h, h1, h3⟩
  · obtain ⟨br, hbr, hjj⟩ := viewE_viewOf _ s hb
    exact (hok.lab _ _ hbr).2 _ (hjj j hj)
  · have hraw : ∀ b0, HoonMap.get (mid2 s j0 j1).g.blocks k = some b0 → b0 = hopB j0 ∨ b0 = hopB j1 := by
      intro b0 h
      have h' : (if k = s.g.bo + 1 then some (hopB j1) else if k = s.g.bo then some (hopB j0)
          else HoonMap.get s.g.blocks k) = some b0 := (get_emit2 s (hopB j0) (hopB j1) k).symm.trans h
      by_cases h1 : k = s.g.bo + 1
      · rw [if_pos h1] at h'; exact Or.inr (Option.some.inj h').symm
      · rw [if_neg h1] at h'
        by_cases h2 : k = s.g.bo
        · rw [if_pos h2] at h'; exact Or.inl (Option.some.inj h').symm
        · rw [if_neg h2] at h'
          exact absurd (hok.lab k b0 h').1 (Nat.not_lt.2 hk)
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨b0, hb0, hm⟩ := viewE_args_raw hb' hj hr
      rw [finRegs_renFin] at hm
      rcases hraw b0 hb0 with e | e
      · rw [e] at hm; simp [finRegs, Opt.jmpRegs, ha0] at hm
      · rw [e] at hm; simp [finRegs, Opt.jmpRegs, ha1] at hm
    · obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb'
      have hm := hjj j hj
      rcases hraw b0 hb0 with e | e
      · rw [e] at hm
        have e' : j.there = j0.there := by simpa [hopB, finTargets] using hm
        omega
      · rw [e] at hm
        have e' : j.there = j1.there := by simpa [hopB, finTargets] using hm
        omega

/-- **What is live at the hop block of the first branch**, the entries of the fork in the view: it is no
register of the sure need of the branch, and was live at the target of the branch. -/
theorem forkMid_live0 {s : GenSf TM} {j0 j1 : Jmp} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    (hok : StOK s) (ha0 : j0.args = []) (ht0 : j0.there < s.g.bo)
    (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) {r : Nat}
    (h : Live (viewE (S ++ F) (mid2 s j0 j1)) s.g.bo r) :
    r ∉ flattenNeed sur0.ned ∧ Live (viewE (E0 ++ E1 ++ F) s) j0.there r := by
  have hn0 : s.g.bo ≠ 0 := by omega
  have h1 : Live (viewE (S ++ F) (emitS s (hopB j0))) s.g.bo r :=
    (Live.emitS_old (s := emitS s (hopB j0)) (b := hopB j1) (lab_emitHop hok ht0) (Nat.lt_succ_self _)).1 h
  obtain ⟨hn, h2⟩ := Live.topHop (ents := S ++ F) (s := s) (j := j0) (g := flattenNeed sur0.ned) hn0
    (reqOps_nil (fun o c hc => Nat.ne_of_lt (hok.head_lt hc))) ha0
    (fun x hx => by
      obtain ⟨e', he', a, c⟩ := hS.yes x hx
      exact mem_entOwnL.2 ⟨e', List.mem_append_left _ he',
        softHome_none_of (s := emitS s (hopB j0)) (sofp_none_of_ge hok (by omega)), a, by rw [c]; exact hx⟩) h1
  have h3 := (Live.emitS_old (s := s) (b := hopB j0) hok.lab ht0).1 h2
  exact ⟨hn, hS.live h3⟩

/-- **What is live at the hop block of the second branch**, the entries of the fork in the view. -/
theorem forkMid_live1 {s : GenSf TM} {j0 j1 : Jmp} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    (hok : StOK s) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo) (ht1 : j1.there < s.g.bo)
    (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) {r : Nat}
    (h : Live (viewE (S ++ F) (mid2 s j0 j1)) (s.g.bo + 1) r) :
    r ∉ flattenNeed sur1.ned ∧ Live (viewE (E0 ++ E1 ++ F) s) j1.there r := by
  obtain ⟨hn, h2⟩ := Live.topHop (ents := S ++ F) (s := emitS s (hopB j0)) (j := j1)
    (g := flattenNeed sur1.ned) (Nat.succ_ne_zero _)
    (reqOps_nil (fun o c hc => Nat.ne_of_lt (Nat.lt_succ_of_lt (hok.head_lt hc)))) ha1
    (fun x hx => by
      obtain ⟨e', he', a, c⟩ := hS.nuh x hx
      exact mem_entOwnL.2 ⟨e', List.mem_append_left _ he',
        softHome_none_of (s := mid2 s j0 j1) (sofp_none_of_ge hok (by omega)), a, by rw [c]; exact hx⟩) h
  have h3 := (Live.emitS_old (s := emitS s (hopB j0)) (b := hopB j1) (lab_emitHop hok ht0)
    (Nat.lt_succ_of_lt ht1)).1 h2
  have h4 := (Live.emitS_old (s := s) (b := hopB j0) hok.lab ht1).1 h3
  exact ⟨hn, hS.live h4⟩

/-! ## 5. The rest of a fork: the two hop blocks, the test, `+copy`

From the state `s` behind the two branches: `s5` is the state behind the two hop blocks (its view is that of
`mid2 s j0 j1`), the test runs from `s5` to `s6` toward `[%pick n (n + 1)]` and hands back `nexCond` (its clauses
are those of a call toward a flat goal, `hT`, with the entries `S` of the need of the fork in flight), `+copy`
joins `nexCond` and the need of the fork into `nex` (`hJ`: the clause of the form between two sides, with the
entries `nexCond.laz.ents ++ S` and the sure registers `ga` on the side before). -/

/-- The entries of the fork and the entries in flight are below `bo-gen` behind the two hop blocks. -/
theorem forkTail_flight {s s5 : GenSf TM} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hbo5 : s5.g.bo = s.g.bo + 2) (hF : FlightOK s F) : FlightOK s5 (S ++ F) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · rcases hS.dn e h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨e0, he0, a, _⟩
    · omega
    · omega
    · have := hE e0 he0
      omega
  · have := hF e h
    omega

/-- The entries in flight are apart from the entries of the test's need and of the fork, in front of `+copy`. -/
theorem forkTail_apart {s s5 s6 : GenSf TM} {E0 E1 S F : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond : NextL LS} (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hsp5 : s5.sofp = s.sofp) (hbo5 : s5.g.bo = s.g.bo + 2)
    (hsp6 : ∀ l, l < s5.g.bo → HoonMap.get s6.sofp l = HoonMap.get s5.sofp l)
    (hCe : ∀ e ∈ nexCond.laz.ents, s5.g.bo ≤ e.o)
    (hF : FlightOK s F) (hA : FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F) :
    FlightApart s6 ⟨Sure.bunt, nexCond.laz.ents ++ S⟩ F := by
  intro q hq hs e he heq
  have hq' : q ∈ nexCond.laz.ents ++ S := hq
  rcases List.mem_append.1 hq' with h | h
  · have := hCe q h
    have := hF e he
    omega
  · rcases hS.dn q h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨e0, he0, a, _⟩
    · have := hF e he
      omega
    · have := hF e he
      omega
    · have hlt : q.o < s.g.bo := by rw [← a]; exact hE e0 he0
      rw [hsp6 q.o (by omega), hsp5] at hs
      exact hA e0 he0 (by rw [a]; exact hs) e he (by rw [a]; exact heq)

/-- An old register of no branch's need is of no need in front of `+copy`. -/
theorem forkTail_side {s s5 : GenSf TM} {E0 E1 S : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond : NextL LS} {ga : List Nat} (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1)
    (hga' : ∀ r, r ∈ ga → r ∈ flattenNeed nexCond.laz.sure.ned)
    (hCr : ∀ r ∈ sideRegs nexCond.laz.ents (flattenNeed nexCond.laz.sure.ned), s5.g.re ≤ r)
    (hre5 : s5.g.re = s.g.re) {r : Nat} (hr : r < s.g.re)
    (hn : r ∉ sideRegs (E0 ++ E1) (flattenNeed sur0.ned ++ flattenNeed sur1.ned)) :
    r ∉ sideRegs (nexCond.laz.ents ++ S) ga := by
  intro hm
  rcases mem_sideRegs.1 hm with h | ⟨e, he, hre⟩
  · have := hCr r (mem_sideRegs.2 (Or.inl (hga' r h)))
    omega
  · rcases List.mem_append.1 he with h | h
    · have := hCr r (mem_sideRegs.2 (Or.inr ⟨e, h, hre⟩))
      omega
    · rcases hS.dn e h with ⟨_, c⟩ | ⟨_, c⟩ | ⟨e0, he0, _, c⟩
      · rw [c] at hre
        exact hn (mem_sideRegs.2 (Or.inl (List.mem_append_left _ hre)))
      · rw [c] at hre
        exact hn (mem_sideRegs.2 (Or.inl (List.mem_append_right _ hre)))
      · rw [← c] at hre
        exact hn (mem_sideRegs.2 (Or.inr ⟨e0, he0, hre⟩))

/-- **(LIVE-REL) of the rest of a fork**: what is live behind at the target handed back is a register of the
sure need handed back, or was live at the target of the first branch and is no register of its sure need, or
was live at the target of the second branch and is no register of its sure need. -/
theorem forkTail_live {s s5 s6 s7 : GenSf TM} {j0 j1 : Jmp} {E0 E1 S : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond nex : NextL LS} {ga : List Nat}
    (hok : StOK s) (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo)
    (ht1 : j1.there < s.g.bo) (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hv5 : ∀ ents, viewE ents s5 = viewE ents (mid2 s j0 j1))
    (hsp5 : s5.sofp = s.sofp) (hbo5 : s5.g.bo = s.g.bo + 2)
    (hT : LiveFieldFlat s5 s6 [s.g.bo, s.g.bo + 1] nexCond)
    (hJ : ∀ F : List (LazyEnt LS), FlightOK s6 F → FlightApart s6 ⟨Sure.bunt, nexCond.laz.ents ++ S⟩ F →
      LiveRel (viewE (nexCond.laz.ents ++ S ++ F) s6) (viewE (nex.laz.ents ++ F) s7) [nexCond.th.there] ga
        [nex.th.there] (flattenNeed nex.laz.sure.ned))
    (hga : ∀ r, r ∈ flattenNeed nexCond.laz.sure.ned → r ∈ ga)
    (hbo56 : s5.g.bo ≤ s6.g.bo)
    (hsp6 : ∀ l, l < s5.g.bo → HoonMap.get s6.sofp l = HoonMap.get s5.sofp l)
    (hCe : ∀ e ∈ nexCond.laz.ents, s5.g.bo ≤ e.o)
    {F : List (LazyEnt LS)} (hF : FlightOK s F) (hA : FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F) {r : Nat}
    (hr : Live (viewE (nex.laz.ents ++ F) s7) nex.th.there r) :
    r ∈ flattenNeed nex.laz.sure.ned ∨ (r ∉ flattenNeed sur0.ned ∧ Live (viewE (E0 ++ E1 ++ F) s) j0.there r) ∨
      (r ∉ flattenNeed sur1.ned ∧ Live (viewE (E0 ++ E1 ++ F) s) j1.there r) := by
  have hF6 : FlightOK s6 F := fun e he => by
    have := hF e he
    omega
  rcases hJ F hF6 (forkTail_apart hS hE hsp5 hbo5 hsp6 hCe hF hA) nex.th.there (List.mem_singleton.2 rfl) r hr
    with h | ⟨hng, h', hh', hl⟩
  · exact Or.inl h
  · rw [List.mem_singleton.1 hh', List.append_assoc] at hl
    rcases hT (S ++ F) (forkTail_flight hS hE hbo5 hF) nexCond.th.there (List.mem_singleton.2 rfl) r hl
      with h2 | ⟨_, h'', hh'', hl2⟩
    · exact absurd (hga r h2) hng
    · rw [hv5] at hl2
      rcases List.mem_cons.1 hh'' with e | e
      · rw [e] at hl2
        exact Or.inr (Or.inl (forkMid_live0 hok ha0 ht0 hS hl2))
      · rw [List.mem_singleton.1 e] at hl2
        exact Or.inr (Or.inr (forkMid_live1 hok ha1 ht0 ht1 hS hl2))

/-- **(ARG-ND), (ARG-NS) of the rest of a fork**: from (ARG-ND) of the view behind the two branches alone (no
jump reaches a hop block, so the test asks nothing of the jumps toward its heads). -/
theorem forkTail_arg {s s5 s6 s7 : GenSf TM} {j0 j1 : Jmp} {E0 E1 S : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond nex : NextL LS} {ga : List Nat}
    (hok : StOK s) (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo)
    (ht1 : j1.there < s.g.bo) (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hEr : ∀ e ∈ E0 ++ E1, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hg0 : ∀ r ∈ flattenNeed sur0.ned, r < s.g.re) (hg1 : ∀ r ∈ flattenNeed sur1.ned, r < s.g.re)
    (hv5 : ∀ ents, viewE ents s5 = viewE ents (mid2 s j0 j1))
    (hsp5 : s5.sofp = s.sofp) (hbo5 : s5.g.bo = s.g.bo + 2) (hre5 : s5.g.re = s.g.re)
    (hT : ArgFieldFlat s5 s6 [s.g.bo, s.g.bo + 1] nexCond)
    (hJ : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK s6 F →
      FlightApart s6 ⟨Sure.bunt, nexCond.laz.ents ++ S⟩ F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s6.g.re) →
      (∀ r ∈ X, r < s6.g.re ∧ r ∉ sideRegs (nexCond.laz.ents ++ S) ga) →
      ArgND (viewE (nexCond.laz.ents ++ S ++ F) s6) →
      ArgNS (viewE (nexCond.laz.ents ++ S ++ F) s6) nexCond.th.there (ga ++ X) →
      ArgND (viewE (nex.laz.ents ++ F) s7) ∧
        ArgNS (viewE (nex.laz.ents ++ F) s7) nex.th.there (flattenNeed nex.laz.sure.ned ++ X))
    (hga' : ∀ r, r ∈ ga → r ∈ flattenNeed nexCond.laz.sure.ned)
    (hbo56 : s5.g.bo ≤ s6.g.bo) (hre56 : s5.g.re ≤ s6.g.re)
    (hsp6 : ∀ l, l < s5.g.bo → HoonMap.get s6.sofp l = HoonMap.get s5.sofp l)
    (hCe : ∀ e ∈ nexCond.laz.ents, s5.g.bo ≤ e.o)
    (hCr : ∀ r ∈ sideRegs nexCond.laz.ents (flattenNeed nexCond.laz.sure.ned), s5.g.re ≤ r)
    {F : List (LazyEnt LS)} {X : List Nat} (hF : FlightOK s F) (hA : FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F)
    (hFr : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hX : ∀ r ∈ X, r < s.g.re ∧ r ∉ sideRegs (E0 ++ E1) (flattenNeed sur0.ned ++ flattenNeed sur1.ned))
    (hND : ArgND (viewE (E0 ++ E1 ++ F) s)) :
    ArgND (viewE (nex.laz.ents ++ F) s7) ∧
      ArgNS (viewE (nex.laz.ents ++ F) s7) nex.th.there (flattenNeed nex.laz.sure.ned ++ X) := by
  have OT := forkMid_onTop (F := F) hok ha0 ha1 ht0 ht1 hS
  have nd5 : ArgND (viewE (S ++ F) s5) := by rw [hv5]; exact OT.argND hND
  have ns5 : ∀ h ∈ [s.g.bo, s.g.bo + 1], ArgNS (viewE (S ++ F) s5) h X := fun h hh => by
    rw [hv5]
    refine OT.argNS ?_ X
    rcases List.mem_cons.1 hh with e | e
    · exact Nat.le_of_eq e.symm
    · rw [List.mem_singleton.1 e]; exact Nat.le_succ _
  have hF6 : FlightOK s6 F := fun e he => by
    have := hF e he
    omega
  have regs5 : ∀ e ∈ S ++ F, ∀ r ∈ flattenNeed e.sure.ned, r < s5.g.re := fun e he r hr => by
    rw [hre5]
    rcases List.mem_append.1 he with h | h
    · rcases hS.dn e h with ⟨_, c⟩ | ⟨_, c⟩ | ⟨e0, he0, _, c⟩
      · rw [c] at hr; exact hg0 r hr
      · rw [c] at hr; exact hg1 r hr
      · rw [← c] at hr; exact hEr e0 he0 r hr
    · exact hFr e h r hr
  obtain ⟨nd6, ns6⟩ := hT (S ++ F) X (forkTail_flight hS hE hbo5 hF) regs5
    (fun r hr => by rw [hre5]; exact (hX r hr).1) nd5 ns5
  rw [← List.append_assoc] at nd6 ns6
  exact hJ F X hF6 (forkTail_apart hS hE hsp5 hbo5 hsp6 hCe hF hA)
    (fun e he r hr => by
      have := hFr e he r hr
      omega)
    (fun r hr => ⟨by
      have := (hX r hr).1
      omega, forkTail_side hS hga' hCr hre5 (hX r hr).1 (hX r hr).2⟩)
    nd6 (ns6.mono (fun r hr => by
      rcases List.mem_append.1 hr with h | h
      · exact List.mem_append_left _ (hga' r h)
      · exact List.mem_append_right _ h))

/-- **(SRC-ND), (SRC-AP) of the rest of a fork.**  The two hop blocks are on top of the view (no old block
reaches them, so the fills of the sure needs of the branches at them define nothing below the block of a bond),
and the entries of the fork at them are at no soft label; the test and `+copy` have the clause themselves. -/
theorem forkTail_src {s s5 s6 s7 : GenSf TM} {j0 j1 : Jmp} {E0 E1 S : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond nex : NextL LS} {ga : List Nat}
    (hok : StOK s) (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo)
    (ht1 : j1.there < s.g.bo) (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hEr : ∀ e ∈ E0 ++ E1, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hg0 : ∀ r ∈ flattenNeed sur0.ned, r < s.g.re) (hg1 : ∀ r ∈ flattenNeed sur1.ned, r < s.g.re)
    (hv5 : ∀ ents, viewE ents s5 = viewE ents (mid2 s j0 j1))
    (hso5 : s5.soft = s.soft) (hsp5 : s5.sofp = s.sofp) (hco5 : s5.g.cond = s.g.cond)
    (hbo5 : s5.g.bo = s.g.bo + 2) (hre5 : s5.g.re = s.g.re)
    (hT : SrcFieldFlat s5 s6 nexCond)
    (hJ : ∀ F : List (LazyEnt LS), FlightOK s6 F → FlightApart s6 ⟨Sure.bunt, nexCond.laz.ents ++ S⟩ F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s6.g.re ∧ r ∉ sideRegs (nexCond.laz.ents ++ S) ga) →
      SrcNDv (viewE (nexCond.laz.ents ++ S ++ F) s6) s6 ∧ SrcAp (nexCond.laz.ents ++ S ++ F) s6 →
      SrcNDv (viewE (nex.laz.ents ++ F) s7) s7 ∧ SrcAp (nex.laz.ents ++ F) s7)
    (hga' : ∀ r, r ∈ ga → r ∈ flattenNeed nexCond.laz.sure.ned)
    (hbo56 : s5.g.bo ≤ s6.g.bo) (hre56 : s5.g.re ≤ s6.g.re)
    (hsp6 : ∀ l, l < s5.g.bo → HoonMap.get s6.sofp l = HoonMap.get s5.sofp l)
    (hCe : ∀ e ∈ nexCond.laz.ents, s5.g.bo ≤ e.o)
    (hCr : ∀ r ∈ sideRegs nexCond.laz.ents (flattenNeed nexCond.laz.sure.ned), s5.g.re ≤ r)
    {F : List (LazyEnt LS)} (hF : FlightOK s F) (hA : FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F)
    (hFr : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned,
      r < s.g.re ∧ r ∉ sideRegs (E0 ++ E1) (flattenNeed sur0.ned ++ flattenNeed sur1.ned))
    (h0 : SrcNDv (viewE (E0 ++ E1 ++ F) s) s ∧ SrcAp (E0 ++ E1 ++ F) s) :
    SrcNDv (viewE (nex.laz.ents ++ F) s7) s7 ∧ SrcAp (nex.laz.ents ++ F) s7 := by
  have OT := forkMid_onTop (F := F) hok ha0 ha1 ht0 ht1 hS
  have nd5 : SrcNDv (viewE (S ++ F) s5) s5 := by
    intro o c hc q hq hd
    rw [hso5] at hc
    rw [hv5, hco5] at hd
    exact h0.1 o c hc q hq (OT.defB hd (hok.key_lt hc))
  have ap5 : SrcAp (S ++ F) s5 := by
    have a := SrcAp.eq hco5 hso5 hsp5 h0.2
    intro o c hc q hq e he hh
    rcases List.mem_append.1 he with h | h
    · rcases hS.dn e h with ⟨a1, _⟩ | ⟨a1, _⟩ | ⟨e0, he0, a1, c1⟩
      · rw [a1, softHome_none_of (by rw [hsp5]; exact sofp_none_of_ge hok (Nat.le_refl _))] at hh
        cases hh
      · rw [a1, softHome_none_of (by rw [hsp5]; exact sofp_none_of_ge hok (Nat.le_succ _))] at hh
        cases hh
      · rw [← c1]
        exact a o c hc q hq e0 (List.mem_append_left _ he0) (by rw [a1]; exact hh)
    · exact a o c hc q hq e (List.mem_append_right _ h) hh
  have hF6 : FlightOK s6 F := fun e he => by
    have := hF e he
    omega
  have regs5 : ∀ e ∈ S ++ F, ∀ r ∈ flattenNeed e.sure.ned, r < s5.g.re := fun e he r hr => by
    rw [hre5]
    rcases List.mem_append.1 he with h | h
    · rcases hS.dn e h with ⟨_, c⟩ | ⟨_, c⟩ | ⟨e0, he0, _, c⟩
      · rw [c] at hr; exact hg0 r hr
      · rw [c] at hr; exact hg1 r hr
      · rw [← c] at hr; exact hEr e0 he0 r hr
    · exact (hFr e h r hr).1
  obtain ⟨nd6, ap6⟩ := hT (S ++ F) (forkTail_flight hS hE hbo5 hF) regs5 ⟨nd5, ap5⟩
  rw [← List.append_assoc] at nd6 ap6
  exact hJ F hF6 (forkTail_apart hS hE hsp5 hbo5 hsp6 hCe hF hA)
    (fun e he r hr => ⟨by
      have := (hFr e he r hr).1
      omega, forkTail_side hS hga' hCr hre5 (hFr e he r hr).1 (hFr e he r hr).2⟩)
    ⟨nd6, ap6⟩

/-! ## 6. The three clauses of the rest of a fork as one field, and a fork toward a flat goal -/

/-- **The three view clauses of the rest of a fork** (the field `vw` of `Tail` of `RunSix.lean`), from the state
`s` behind the two branches to `s7` with `nex`.  The side before is two sides: the entries `E0`, the target `t0`
and the sure registers `g0` of the first branch, `E1`, `t1`, `g1` of the second.  (LIVE-REL): what is live behind
was live at one of the two targets and is no sure register of that branch.  (ARG-ND) asks nothing of the jumps
toward the two targets (the hop blocks pass nothing).  (SRC-ND) with (SRC-AP) in the text of `VwG`. -/
structure VwFork (s s7 : GenSf TM) (E0 : List (LazyEnt LS)) (t0 : Nat) (g0 : List Nat) (E1 : List (LazyEnt LS))
    (t1 : Nat) (g1 : List Nat) (nex : NextL LS) : Prop where
  live : ∀ F : List (LazyEnt LS), FlightOK s F → FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F → ∀ r,
    Live (viewE (nex.laz.ents ++ F) s7) nex.th.there r →
    r ∈ flattenNeed nex.laz.sure.ned ∨ (r ∉ g0 ∧ Live (viewE (E0 ++ E1 ++ F) s) t0 r) ∨
      (r ∉ g1 ∧ Live (viewE (E0 ++ E1 ++ F) s) t1 r)
  arg : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK s F → FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) →
    (∀ r ∈ X, r < s.g.re ∧ r ∉ sideRegs (E0 ++ E1) (g0 ++ g1)) →
    ArgND (viewE (E0 ++ E1 ++ F) s) →
    ArgND (viewE (nex.laz.ents ++ F) s7) ∧
      ArgNS (viewE (nex.laz.ents ++ F) s7) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
  src : ∀ F : List (LazyEnt LS), FlightOK s F → FlightApart s ⟨Sure.bunt, E0 ++ E1⟩ F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ sideRegs (E0 ++ E1) (g0 ++ g1)) →
    SrcNDv (viewE (E0 ++ E1 ++ F) s) s ∧ SrcAp (E0 ++ E1 ++ F) s →
    SrcNDv (viewE (nex.laz.ents ++ F) s7) s7 ∧ SrcAp (nex.laz.ents ++ F) s7

/-- **The rest of a fork pays its three clauses** from the clauses of the test (`hT`, a call toward the flat goal
`[%pick n (n + 1)]`) and the clauses of `+copy` in the form between two sides (`hJ`). -/
theorem VwFork.tail {s s5 s6 s7 : GenSf TM} {j0 j1 : Jmp} {E0 E1 S : List (LazyEnt LS)} {sur0 sur1 : Sure LS}
    {nexCond nex : NextL LS} {ga : List Nat}
    (hok : StOK s) (ha0 : j0.args = []) (ha1 : j1.args = []) (ht0 : j0.there < s.g.bo)
    (ht1 : j1.there < s.g.bo) (hS : ForkEnts s.g.bo E0 E1 S sur0 sur1) (hE : ∀ e ∈ E0 ++ E1, e.o < s.g.bo)
    (hEr : ∀ e ∈ E0 ++ E1, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hg0 : ∀ r ∈ flattenNeed sur0.ned, r < s.g.re) (hg1 : ∀ r ∈ flattenNeed sur1.ned, r < s.g.re)
    (hv5 : ∀ ents, viewE ents s5 = viewE ents (mid2 s j0 j1))
    (hso5 : s5.soft = s.soft) (hsp5 : s5.sofp = s.sofp) (hco5 : s5.g.cond = s.g.cond)
    (hbo5 : s5.g.bo = s.g.bo + 2) (hre5 : s5.g.re = s.g.re)
    (hT : VwF s5 s6 [s.g.bo, s.g.bo + 1] nexCond)
    (hJ : VwG s6 s7 (nexCond.laz.ents ++ S) nexCond.th.there ga nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned))
    (hga : ∀ r, r ∈ flattenNeed nexCond.laz.sure.ned → r ∈ ga)
    (hga' : ∀ r, r ∈ ga → r ∈ flattenNeed nexCond.laz.sure.ned)
    (hbo56 : s5.g.bo ≤ s6.g.bo) (hre56 : s5.g.re ≤ s6.g.re)
    (hsp6 : ∀ l, l < s5.g.bo → HoonMap.get s6.sofp l = HoonMap.get s5.sofp l)
    (hCe : ∀ e ∈ nexCond.laz.ents, s5.g.bo ≤ e.o)
    (hCr : ∀ r ∈ sideRegs nexCond.laz.ents (flattenNeed nexCond.laz.sure.ned), s5.g.re ≤ r) :
    VwFork s s7 E0 j0.there (flattenNeed sur0.ned) E1 j1.there (flattenNeed sur1.ned) nex :=
  ⟨fun F hF hA r hr => forkTail_live hok ha0 ha1 ht0 ht1 hS hE hv5 hsp5 hbo5 hT.live hJ.live hga hbo56 hsp6 hCe
      hF hA hr,
    fun F X hF hA hFr hX hND => forkTail_arg hok ha0 ha1 ht0 ht1 hS hE hEr hg0 hg1 hv5 hsp5 hbo5 hre5 hT.arg
      hJ.arg hga' hbo56 hre56 hsp6 hCe hCr hF hA hFr hX hND,
    fun F hF hA hFr h0 => forkTail_src hok ha0 ha1 ht0 ht1 hS hE hEr hg0 hg1 hv5 hso5 hsp5 hco5 hbo5 hre5
      hT.src hJ.src hga' hbo56 hre56 hsp6 hCe hCr hF hA hFr h0⟩

/-- **A fork toward a flat goal pays its three clauses** from the clauses of its two branches (`V1`: the first
call, from `s0` to `s1` with `nex1`; `V0`: the second, from `s1` to `s2` with `nex0`; both toward the goal with
the heads `H`) and of the rest (`T`).  What is live at an old block behind a branch was live there before
(`Live.flatOld`): the heads of the goal across the first call, the target handed back by the first call across
the second.  The entries of the first call are in flight across the second. -/
theorem VwFork.flat {s0 s1 s2 s7 : GenSf TM} {H : List Nat} {nex0 nex1 nex : NextL LS}
    (hok0 : StOK s0) (hok1 : StOK s1) (hok2 : StOK s2)
    (V1 : VwF s0 s1 H nex1) (V0 : VwF s1 s2 H nex0)
    (T : VwFork s2 s7 nex0.laz.ents nex0.th.there (flattenNeed nex0.laz.sure.ned) nex1.laz.ents nex1.th.there
      (flattenNeed nex1.laz.sure.ned) nex)
    (hH : ∀ h ∈ H, h < s0.g.bo)
    (hbo01 : s0.g.bo ≤ s1.g.bo) (hre01 : s0.g.re ≤ s1.g.re)
    (hbo12 : s1.g.bo ≤ s2.g.bo) (hre12 : s1.g.re ≤ s2.g.re)
    (fr1 : ∀ o, o < s0.g.bo → HoonMap.get (unpM s1.g) o = HoonMap.get (unpM s0.g) o)
    (so1 : ∀ o, o < s0.g.bo → HoonMap.get s1.soft o = HoonMap.get s0.soft o)
    (sp1 : ∀ l, l < s0.g.bo → HoonMap.get s1.sofp l = HoonMap.get s0.sofp l)
    (co1 : ∀ k, k < s0.g.re → HoonMap.get s1.g.cond k = HoonMap.get s0.g.cond k)
    (fr0 : ∀ o, o < s1.g.bo → HoonMap.get (unpM s2.g) o = HoonMap.get (unpM s1.g) o)
    (so0 : ∀ o, o < s1.g.bo → HoonMap.get s2.soft o = HoonMap.get s1.soft o)
    (sp0 : ∀ l, l < s1.g.bo → HoonMap.get s2.sofp l = HoonMap.get s1.sofp l)
    (co0 : ∀ k, k < s1.g.re → HoonMap.get s2.g.cond k = HoonMap.get s1.g.cond k)
    (e1 : ∀ e ∈ nex1.laz.ents, s0.g.bo ≤ e.o ∧ e.o < s1.g.bo)
    (l1 : ∀ e ∈ nex1.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = Option.some p → s0.g.bo ≤ p.o)
    (e0 : ∀ e ∈ nex0.laz.ents, s1.g.bo ≤ e.o)
    (l0 : ∀ e ∈ nex0.laz.ents, ∀ p, HoonMap.get s2.sofp e.o = Option.some p → s1.g.bo ≤ p.o)
    (r1 : ∀ r ∈ lazyRegs nex1.laz, s0.g.re ≤ r ∧ r < s1.g.re)
    (r0 : ∀ r ∈ lazyRegs nex0.laz, s1.g.re ≤ r)
    (t1 : nex1.th.there < s1.g.bo) :
    VwF s0 s7 H nex := by
  have fl1 : ∀ {F : List (LazyEnt LS)}, FlightOK s0 F → FlightOK s1 (nex1.laz.ents ++ F) := fun hF e he => by
    rcases List.mem_append.1 he with h | h
    · exact (e1 e h).2
    · have := hF e h
      omega
  have fl2 : ∀ {F : List (LazyEnt LS)}, FlightOK s0 F → FlightOK s2 F := fun hF e he => by
    have := hF e he
    omega
  have ap2 : ∀ {F : List (LazyEnt LS)}, FlightOK s0 F →
      FlightApart s2 ⟨Sure.bunt, nex0.laz.ents ++ nex1.laz.ents⟩ F := fun hF q hq _ e he heq => by
    have hq' : q ∈ nex0.laz.ents ++ nex1.laz.ents := hq
    have := hF e he
    rcases List.mem_append.1 hq' with h | h
    · have := e0 q h
      omega
    · have := (e1 q h).1
      omega
  have rg1 : ∀ {F : List (LazyEnt LS)}, (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s0.g.re) →
      ∀ e ∈ nex1.laz.ents ++ F, ∀ r ∈ flattenNeed e.sure.ned, r < s1.g.re := fun hFr e he r hr => by
    rcases List.mem_append.1 he with h | h
    · exact (r1 r (mem_sideRegs_lazy.1 (mem_sideRegs.2 (Or.inr ⟨e, h, hr⟩)))).2
    · have := hFr e h r hr
      omega
  have old : ∀ r, r < s0.g.re → r ∉ sideRegs (nex0.laz.ents ++ nex1.laz.ents)
      (flattenNeed nex0.laz.sure.ned ++ flattenNeed nex1.laz.sure.ned) := fun r hr hm => by
    rcases mem_sideRegs_app.1 hm with h | h
    · have := r0 r (mem_sideRegs_lazy.1 h)
      omega
    · have := (r1 r (mem_sideRegs_lazy.1 h)).1
      omega
  refine ⟨fun F hF h' hh' r hr => ?_, fun F X hF hFr hX hND hNS => ?_, fun F hF hFr h0 => ?_⟩
  · rw [List.mem_singleton.1 hh'] at hr
    rcases T.live F (fl2 hF) (ap2 hF) r hr with h | ⟨hn, hl⟩ | ⟨hn, hl⟩
    · exact Or.inl h
    · rw [List.append_assoc] at hl
      rcases V0.live (nex1.laz.ents ++ F) (fl1 hF) nex0.th.there (List.mem_singleton.2 rfl) r hl
        with h | ⟨_, h, hh, hl2⟩
      · exact absurd h hn
      · exact Or.inr ⟨(fun hm => nomatch hm), h, hh,
          Live.flatOld hok0 hok1 fr1 so1 sp1 co1 (fun e he => (e1 e he).1) l1 hF (hH h hh) hl2⟩
    · rw [List.append_assoc] at hl
      have hl1 := Live.flatOld hok1 hok2 fr0 so0 sp0 co0 e0 l0 (fl1 hF) t1 hl
      rcases V1.live F hF nex1.th.there (List.mem_singleton.2 rfl) r hl1 with h | h
      · exact absurd h hn
      · exact Or.inr h
  · have nil : ∀ (G : BG) (t : Nat), ArgNS G t [] := fun G t y b j _ _ r _ _ hm => nomatch hm
    obtain ⟨nd1, _⟩ := V1.arg F [] hF hFr (fun r hr => nomatch hr) hND (fun h _ => nil _ h)
    obtain ⟨nd2, _⟩ := V0.arg (nex1.laz.ents ++ F) [] (fl1 hF) (rg1 hFr) (fun r hr => nomatch hr) nd1
      (fun h _ => nil _ h)
    rw [← List.append_assoc] at nd2
    exact T.arg F X (fl2 hF) (ap2 hF)
      (fun e he r hr => by
        have := hFr e he r hr
        omega)
      (fun r hr => ⟨by
        have := hX r hr
        omega, old r (hX r hr)⟩) nd2
  · have h1 := V1.src F hF hFr h0
    have h2 := V0.src (nex1.laz.ents ++ F) (fl1 hF) (rg1 hFr) h1
    rw [← List.append_assoc] at h2
    exact T.src F (fl2 hF) (ap2 hF)
      (fun e he r hr => ⟨by
        have := hFr e he r hr
        omega, old r (hFr e he r hr)⟩) h2

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.forkTail_src
#print axioms Formalization.SkaModel.Total.VwFork.tail
#print axioms Formalization.SkaModel.Total.VwFork.flat
#print axioms Formalization.SkaModel.Total.forkTail_live
#print axioms Formalization.SkaModel.Total.forkTail_arg

#print axioms Formalization.SkaModel.Total.OnTop.argND
#print axioms Formalization.SkaModel.Total.OnTop.argNS
#print axioms Formalization.SkaModel.Total.Live.flatOld
#print axioms Formalization.SkaModel.Total.forkMid_onTop
#print axioms Formalization.SkaModel.Total.forkMid_live0
#print axioms Formalization.SkaModel.Total.forkMid_live1
