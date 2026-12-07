import lemmas.Ska.DownParVSect
import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.RawInvOutMain
import lemmas.Glue.GuardFinal

/-!
# `DPV` through the finish, and `DownPar` of the straight (track C2)

The n-ary soft finish (`finishLFCS2`) runs `runLCS2`, then `+need-ord-alloc-regs` (quiet),
`+coerce-lazy` (quiet on the `Gen` part), `+soft-done`, the baked immediates (`addOps`, quiet) and
`finPes`: `+to-straight` (`toStraightF`), after `+coerce-soft` at a pessimized need.

* `downParV_needOrdAllocRegs`, `downParV_coerceLazyLS`, `downParV_addOps`: the quiet stages keep `DPV`.
* `RunEndDPV` (open: `DPV` at the end of the run), `SoftDoneDP` (open: what `+soft-done` owes);
  **`downPar_finState`**: `DownPar` (and `RG`) of the state `finPes` is handed.
* `OutN`, **`downPar_outN`**: an output whose blocks are kept blocks of the raw ones (the entry moved
  to `0`), parameters and jump arguments named by a relation `N` that never names an argument and a
  parameter alike unless they are one register, jumps chased, has `DownPar` when the raw blocks do.
* `outN_rename` (renaming path); `RXM`, `NmR`, `rewriteBlob_outN`, `mapBlocks_outN` (map path: the
  numbering only grows, every name is the final map's).
* `UnproxyArgPar`: **the named premise** (the renaming fact of `+to-straight`, track O41's):
  `unproxy` takes no argument of a jump and a parameter of a block, distinct, to one register.
* **`toStraightF_downPar`**: `+to-straight` keeps `DownPar` (both paths) given `RawSt` and
  `UnproxyArgPar`; **`finPes_none_downPar`**.
* `ArgNoKey` (executed), **`unproxyArgPar_of`** (track C3): `UnproxyArgPar` from O41's `KeyDefFree`
  and `ArgNoKey`; **`downPar_finishLFCS2`**: `DownPar` of the straight at `pes = ~` from `RunEndDPV`,
  `SoftDoneDP`, `KeyDefFree` and `ArgNoKey` at the state handed to `finPes`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The quiet stages -/

theorem downParV_needOrdAllocRegs (ord : NeedOrd) {g g' : Comp.Gen Map} {ned : Need} {V : Nat → List Nat}
    (h : (needOrdAllocRegs ord : CM Map Need) g = some (ned, g')) (hd : DownParV g.blocks V) (hl : LabLt g) :
    DownParV g'.blocks V :=
  downParV_qm (kdl_qm_needOrd ord) h hd hl fun _ _ h => h

theorem downParV_addOps (o : Nat) (ops : List Pole) {g g' : Comp.Gen Map} {u : Unit} {V : Nat → List Nat}
    (h : (addOps o ops : CM Map Unit) g = some (u, g')) (hd : DownParV g.blocks V) (hl : LabLt g) :
    DownParV g'.blocks V :=
  downParV_qm (QM.addOps' o ops) h hd hl fun _ _ h => h

variable {S : Type} [HoonSet S]

theorem downParV_coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (l : Lazy S) {s s' : GenSf Map} {u : Unit}
    {V : Nat → List Nat} (h : coerceLazyLS ned less o l s = some (u, s')) (hd : DownParV s.g.blocks V)
    (hl : LabLt s.g) : DownParV s'.g.blocks V :=
  downParV_quiet hd ((qs_coerceLazyLS ned less o l).q s u s' h) hl fun _ _ h => h

/-- **`DPV` at the end of the run** (open: the run-level assembly, report of track C2). -/
def RunEndDPV (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    ∃ V, DownParV g1.g.blocks V

/-- **What `+soft-done` owes for `DownPar`** (open, report of track C2): from the state after the run,
`+need-ord-alloc-regs` and `+coerce-lazy`, `+soft-done` keeps `DownPar`. -/
def SoftDoneDP (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3 g3',
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' → DownPar g3.g.blocks → DownPar g3'.blocks

/-- **`DownPar` of the state handed to `finPes`**, and `RG` of it: `DPV` at the end of the run, the
quiet stages, `+soft-done` (`SoftDoneDP`; `RG` after it from `SoftDoneSt`, a theorem on treaps). -/
theorem downPar_finState {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    (hE : RunEndDPV (S := S) (Map := Map) env snd nm)
    (hD : SoftDoneDP (S := S) (Map := Map) env snd tapS nm ord less)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : DownPar g4.blocks ∧ RG g4 := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩ := hF
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, -, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
  obtain ⟨R3', -⟩ := hS nex g1 nedFinal g2 () g3 g3' h1 h2 h3 h4 R3
  obtain ⟨V, d1⟩ := hE nex g1 h1
  have d3 := downParV_coerceLazyLS _ _ _ _ h3 (downParV_needOrdAllocRegs ord h2 d1 P.rg.lab) R2.lab
  have d3' := hD nex g1 nedFinal g2 () g3 g3' h1 h2 h3 h4 (downPar_of_downParV d3)
  exact ⟨downPar_of_downParV (downParV_addOps _ _ h5 (downParV_nil_iff.mpr d3') R3'.lab),
    (rg_qm (T := fun _ => True) (QM.addOps' _ _) R3' h5).1⟩

/-! ## An output of kept blocks, named -/

/-- The jumps of `fin1` are jumps of `fin`, chased, their arguments named by `N`. -/
def JN (bs : Map Blob) (N : Nat → Nat → Prop) (fin fin1 : Termin) : Prop :=
  ∀ j1 ∈ getJmps fin1, ∃ j ∈ getJmps fin, ∃ br j', chase bs br j = some j' ∧ j1.there = j'.there ∧
    ∀ r1, some r1 ∈ j1.args → ∃ r, some r ∈ j'.args ∧ N r r1

/-- An output block at `k`: the block of `bs` at `k`, its parameters named by `N`, its jumps `JN`. -/
def OutN (bs : Map Blob) (N : Nat → Nat → Prop) (k : Nat) (b1 : Blob) : Prop :=
  ∃ b, HoonMap.get bs k = some b ∧ (∀ p1 ∈ b1.par, ∃ p ∈ b.par, N p p1) ∧ JN bs N b.fin b1.fin

/-- **An output of named kept blocks has `DownPar`** when the raw blocks have it and `N` names no
argument of a jump and parameter of a block alike unless they are one register. -/
theorem downPar_outN {blocks bs new : Map Blob} {o : Nat} {ρ : Nat → Nat} {N : Nat → Nat → Prop}
    (hd : DownRk ρ blocks) (hp : DownPar blocks) (hbso : HoonMap.get bs o = Option.none)
    (hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get blocks k)
    (hbs0 : ∀ b, HoonMap.get bs 0 = some b → HoonMap.get blocks o = some b)
    (hQ : ∀ k b1, HoonMap.get new k = some b1 → OutN bs N k b1)
    (hN : ∀ y b j r z bz p v, HoonMap.get blocks y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      HoonMap.get blocks z = some bz → p ∈ bz.par → N r v → N p v → r = p) :
    DownPar new := by
  have SRC : ∀ k b, HoonMap.get bs k = some b → HoonMap.get blocks (labOf o k) = some b := by
    intro k b hb
    by_cases k0 : k = 0
    · subst k0; simpa [labOf] using hbs0 b hb
    · have kO : k ≠ o := fun e => by rw [e, hbso] at hb; cases hb
      rw [hbsk k k0 kO] at hb; simpa [labOf, k0] using hb
  have EDGE : ∀ k b1 j1, HoonMap.get new k = some b1 → j1 ∈ getJmps b1.fin →
      1 ≤ j1.there ∧ j1.there ≠ o ∧ RFrom blocks (labOf o k) j1.there ∧
      ∀ r1, some r1 ∈ j1.args → ∃ r, N r r1 ∧ ∃ y b j, HoonMap.get blocks y = some b ∧ j ∈ getJmps b.fin ∧
        some r ∈ j.args ∧ j.there = j1.there := by
    intro k b1 j1 hk hj1
    obtain ⟨b, hb, -, hJ⟩ := hQ k b1 hk
    obtain ⟨j, hj, br, j', hc, et, ha⟩ := hJ j1 hj1
    have hs := SRC k b hb
    have dj := (hd _ b hs).2 j (by rw [← getJmps_eq]; exact hj)
    obtain ⟨-, r2, r3, -, -, -, r7, r8, -⟩ :=
      chase_rawR hd hbsk hbso (ρ j.there + 1) j br j' (Nat.lt_succ_self _) dj.1 hc
    refine ⟨by rw [et]; exact r3, by rw [et]; exact r2, by rw [et]; exact RFrom.step hs hj r8, fun r1 hr1 => ?_⟩
    obtain ⟨r, hr, hn⟩ := ha r1 hr1
    refine ⟨r, hn, ?_⟩
    rcases r7 with e | ⟨m, bm, -, hm, hjm⟩
    · subst e; exact ⟨_, b, _, hs, hj, hr, et.symm⟩
    · exact ⟨m, bm, j', hm, hjm, hr, et.symm⟩
  have PATH : ∀ x z, RFrom new x z → 1 ≤ x → x ≠ o → RFrom blocks x z ∧ 1 ≤ z ∧ z ≠ o := by
    intro x z h
    induction h with
    | refl x => exact fun h1 h2 => ⟨RFrom.refl _, h1, h2⟩
    | @step x z b1 j1 hb1 hj1 _ ih =>
      intro h1 _
      obtain ⟨e1, e2, e3, -⟩ := EDGE x b1 j1 hb1 hj1
      obtain ⟨q1, q2, q3⟩ := ih e1 e2
      rw [labOf_pos h1] at e3
      exact ⟨e3.trans q1, q2, q3⟩
  intro y b1 j1 hy hj1 r1 hr1 z bz1 hz hbz1 hpz
  obtain ⟨e1, e2, -, eA⟩ := EDGE y b1 j1 hy hj1
  obtain ⟨r, hn, y', b', j', hb', hj', hr', et'⟩ := eA r1 hr1
  obtain ⟨q1, q2, q3⟩ := PATH _ _ hz e1 e2
  obtain ⟨bz, hbz, hP, -⟩ := hQ z bz1 hbz1
  obtain ⟨p, hp', hnp⟩ := hP r1 hpz
  rw [hbsk z (by omega) q3] at hbz
  have e := hN y' b' j' r z bz p r1 hb' hj' hr' hbz hp' hn hnp
  subst e
  exact hp y' b' j' hb' hj' r hr' z bz (by rw [et']; exact q1) hbz hp'

/-- **The renaming path names by `ren`.** -/
theorem outN_rename {bs new : Map Blob} {ren : Nat → Nat} (h : renameBlocks bs ren = some new) :
    ∀ k b1, HoonMap.get new k = some b1 → OutN bs (fun r v => v = ren r) k b1 := by
  intro k b1 hk
  obtain ⟨b, hb, hkb⟩ := renameBlocks_get h hk
  unfold keepBlock at hkb
  split at hkb
  · cases hkb
  · obtain ⟨fin, hf, e⟩ := Option.map_eq_some_iff.mp hkb
    have e' := Option.some.inj e
    subst e'
    refine ⟨b, hb, fun p1 hp1 => ?_, fun j1 hj1 => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1; exact ⟨p, hp, rfl⟩
    · obtain ⟨j, hj, br, j', hc, rfl⟩ := Glue.chaseFin_jmps hf j1 hj1
      refine ⟨j, hj, br, j', hc, rfl, fun r1 hr1 => ?_⟩
      simp only [renJmp, List.mem_map] at hr1
      obtain ⟨a, ha, ea⟩ := hr1
      cases a with
      | none => cases ea
      | some r => simp only [Option.map_some, Option.some.injEq] at ea; exact ⟨r, ha, ea.symm⟩

/-! ## The map path: the numbering only grows -/

/-- The map of the map path grows. -/
def MapExt (st st' : Nat × Map Nat) : Prop := ∀ a v, HoonMap.get st.2 a = some v → HoonMap.get st'.2 a = some v

theorem mapExt_trans {s0 s1 s2 : Nat × Map Nat} (a : MapExt s0 s1) (b : MapExt s1 s2) : MapExt s0 s2 :=
  fun c w h => b c w (a c w h)

/-- A step of the map path keeps `RenInj` and grows the map. -/
def RXM {α : Type} (m : RM Map α) : Prop := ∀ st x st', RenInj st → m st = some (x, st') → RenInj st' ∧ MapExt st st'

theorem rx_pure {α : Type} (a : α) : RXM (pure a : RM Map α) := fun st x st' h e => by
  rw [pureR_apply] at e; cases e; exact ⟨h, fun _ _ h => h⟩

theorem rx_bind {α β : Type} {m : RM Map α} {f : α → RM Map β} (hm : RXM m) (hf : ∀ a, RXM (f a)) :
    RXM (m >>= f) := fun st x st' h e => by
  rw [bindR_apply] at e
  obtain ⟨⟨a, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨h1, x1⟩ := hm st a s1 h e1
  obtain ⟨h2, x2⟩ := hf a s1 x st' h1 e2
  exact ⟨h2, mapExt_trans x1 x2⟩

theorem rx_liftR {α : Type} (x : Option α) : RXM (liftR x : RM Map α) := fun st y st' h e => by
  unfold liftR at e
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨h, fun _ _ h => h⟩

/-- **A `mapM` of steps that grow the map**, each output related (`Sp`, kept as the map grows) to an
input at the end. -/
theorem rx_mapM {α β : Type} {f : α → RM Map β} {Sp : α → β → (Nat × Map Nat) → Prop}
    (hm : ∀ a y s s', MapExt s s' → Sp a y s → Sp a y s')
    (hf : ∀ a st y st', RenInj st → f a st = some (y, st') → RenInj st' ∧ MapExt st st' ∧ Sp a y st') :
    ∀ (l : List α) (st : Nat × Map Nat) (out : List β) (st' : Nat × Map Nat), RenInj st →
      l.mapM f st = some (out, st') → RenInj st' ∧ MapExt st st' ∧ ∀ y ∈ out, ∃ a ∈ l, Sp a y st'
  | [], st, out, st', h, e => by
    simp only [List.mapM_nil, pureR_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, fun _ _ h => h, fun y hy => absurd hy List.not_mem_nil⟩
  | a :: l, st, out, st', h, e => by
    simp only [List.mapM_cons, bindR_apply, pureR_apply, Option.bind_eq_some_iff] at e
    obtain ⟨⟨v, s1⟩, e1, ⟨vs, s2⟩, e2, e⟩ := e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h1, x1, p1⟩ := hf a st v s1 h e1
    obtain ⟨h2, x2, p2⟩ := rx_mapM hm hf l s1 vs s2 h1 e2
    refine ⟨h2, mapExt_trans x1 x2, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hm a _ s1 s2 x2 p1⟩
    · obtain ⟨c, hc, hp⟩ := p2 y hy; exact ⟨c, List.mem_cons_of_mem _ hc, hp⟩

theorem rx_mapM' {α β : Type} {f : α → RM Map β} (hf : ∀ a, RXM (f a)) (l : List α) : RXM (l.mapM f) :=
  fun st out st' h e =>
    let ⟨h1, h2, _⟩ := rx_mapM (Sp := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun a st y st' h e => let ⟨p, q⟩ := hf a st y st' h e; ⟨p, q, trivial⟩) l st out st' h e
    ⟨h1, h2⟩

/-- The name `+rer` gives a register at `st`: by `ren` at `run`, else the map's. -/
def NmR (cond : Map (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (st : Nat × Map Nat) (a x : Nat) : Prop :=
  if run then x = ren (if proxies then unproxy cond a else a)
  else HoonMap.get st.2 (if proxies then unproxy cond a else a) = some x

theorem nmR_mono {cond : Map (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat} :
    ∀ a x s s', MapExt s s' → NmR cond proxies run ren s a x → NmR cond proxies run ren s' a x := by
  intro a x s s' he h
  cases run <;> simp only [NmR, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact he _ _ h
  · exact h

theorem rer_spec (cond : Map (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) :
    ∀ a st x st', RenInj st → rer cond proxies run ren a st = some (x, st') →
      RenInj st' ∧ MapExt st st' ∧ NmR cond proxies run ren st' a x := by
  intro a st x st' h e
  cases run
  · obtain ⟨h1, h2, h3⟩ := rerF_spec e h
    exact ⟨h1, h2, by simpa [NmR] using h3⟩
  · rw [rerT_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, fun _ _ h => h, by simp [NmR]⟩

/-- Two registers one name: their unproxied registers (when there are proxies) are one. -/
theorem nmR_inj {cond : Map (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat} {st : Nat × Map Nat}
    (hi : Inj ren) (hs : RenInj st) {a b v : Nat} (ha : NmR cond proxies run ren st a v)
    (hb : NmR cond proxies run ren st b v) : unproxy cond a = unproxy cond b ∨ a = b := by
  have e : (if proxies then unproxy cond a else a) = (if proxies then unproxy cond b else b) := by
    cases run <;> simp only [NmR, Bool.false_eq_true, if_false, if_true] at ha hb
    · exact hs.1 _ _ v ha hb
    · exact hi _ _ (ha.symm.trans hb)
  cases proxies <;> simp only [Bool.false_eq_true, if_false, if_true] at e
  · exact Or.inr e
  · exact Or.inl e

section MapPath
variable {rr : Nat → RM Map Nat} {Nm : (Nat × Map Nat) → Nat → Nat → Prop}
  (hm : ∀ a x s s', MapExt s s' → Nm s a x → Nm s' a x)
  (hr : ∀ a st x st', RenInj st → rr a st = some (x, st') → RenInj st' ∧ MapExt st st' ∧ Nm st' a x)
include hm hr

theorem rx_rr (a : Nat) : RXM (rr a) := fun st x st' h e => let ⟨p, q, _⟩ := hr a st x st' h e; ⟨p, q⟩

theorem rx_rewriteOp (p : Pole) : RXM (rewriteOp rr p) := by
  have hx := rx_rr hm hr
  cases p <;> simp only [rewriteOp, rewritePar] <;>
    repeat (first | exact rx_pure _ | exact hx _ | exact rx_mapM' hx _ |
      refine rx_bind (hx _) fun _ => ?_ | refine rx_bind (rx_mapM' hx _) fun _ => ?_)

theorem rewriteArgs_spec (j : Jmp) : ∀ st p, RenInj st → rewriteArgs rr j st = some p →
    RenInj p.2 ∧ MapExt st p.2 ∧ p.1.there = j.there ∧ ∀ r1, some r1 ∈ p.1.args → ∃ r, some r ∈ j.args ∧ Nm p.2 r r1 := by
  intro st p h e
  unfold rewriteArgs at e
  split at e
  · rename_i h0
    rw [pureR_apply] at e; cases e
    exact ⟨h, fun _ _ h => h, rfl, fun r1 hr1 => by rw [h0] at hr1; cases hr1⟩
  · rw [bindR_apply] at e
    obtain ⟨⟨args1, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    rw [pureR_apply] at e2; cases e2
    obtain ⟨h1, x1, a1⟩ := rx_mapM (Sp := fun (a y : Option Nat) s => ∀ r1, y = some r1 → ∃ r, a = some r ∧ Nm s r r1)
      (fun a y s s' he hs r1 ey => let ⟨r, ea, hn⟩ := hs r1 ey; ⟨r, ea, hm r r1 s s' he hn⟩)
      (fun a st y st' h e => by
        cases a with
        | none =>
          dsimp only at e
          rw [pureR_apply] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨h, fun _ _ h => h, fun r1 ey => by cases ey⟩
        | some r =>
          dsimp only at e
          rw [bindR_apply] at e
          obtain ⟨⟨v, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
          rw [pureR_apply] at e2
          simp only [Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          obtain ⟨h1, x1, n1⟩ := hr r st v s1 h e1
          exact ⟨h1, x1, fun r1 ey => by cases ey; exact ⟨r, rfl, n1⟩⟩)
      j.args st args1 s1 h e1
    refine ⟨h1, x1, rfl, fun r1 hr1 => ?_⟩
    obtain ⟨a, ha, hs⟩ := a1 _ hr1
    obtain ⟨r, rfl, hn⟩ := hs r1 rfl
    exact ⟨r, ha, hn⟩

theorem rewriteJ_spec (bs : Map Blob) {br : Bool} {j : Jmp} {st : Nat × Map Nat} {p : Jmp × (Nat × Map Nat)}
    (h : RenInj st) (e : ((liftR (chase bs br j) : RM Map Jmp) >>= fun j => rewriteArgs rr j) st = some p) :
    RenInj p.2 ∧ MapExt st p.2 ∧ ∃ j', chase bs br j = some j' ∧ p.1.there = j'.there ∧
      ∀ r1, some r1 ∈ p.1.args → ∃ r, some r ∈ j'.args ∧ Nm p.2 r r1 := by
  rw [bindR_apply] at e
  unfold liftR at e
  cases ec : chase bs br j with
  | none => rw [ec] at e; cases e
  | some j' =>
    rw [ec] at e
    simp only [Option.map_some, Option.bind_some] at e
    obtain ⟨h1, x1, t1, a1⟩ := rewriteArgs_spec hm hr j' st p h e
    exact ⟨h1, x1, j', rfl, t1, a1⟩

theorem two_spec (bs : Map Blob) {st s0 : Nat × Map Nat} {z o : Jmp} {p2 p3 : Jmp × (Nat × Map Nat)}
    (h0 : RenInj s0) (x0 : MapExt st s0)
    (h2 : ((liftR (chase bs true z) : RM Map Jmp) >>= fun j => rewriteArgs rr j) s0 = some p2)
    (h3 : ((liftR (chase bs true o) : RM Map Jmp) >>= fun j => rewriteArgs rr j) p2.2 = some p3) :
    RenInj p3.2 ∧ MapExt st p3.2 ∧ ∀ j1 ∈ [p2.1, p3.1], ∃ j ∈ [z, o], ∃ br j', chase bs br j = some j' ∧
      j1.there = j'.there ∧ ∀ r1, some r1 ∈ j1.args → ∃ r, some r ∈ j'.args ∧ Nm p3.2 r r1 := by
  obtain ⟨k2, x2, z', hz, tz, az⟩ := rewriteJ_spec hm hr bs h0 h2
  obtain ⟨k3, x3, o', ho, t3, a3⟩ := rewriteJ_spec hm hr bs k2 h3
  refine ⟨k3, mapExt_trans (mapExt_trans x0 x2) x3, fun j1 hj1 => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj1
  rcases hj1 with rfl | rfl
  · refine ⟨z, by simp, true, z', hz, tz, fun r1 hr1 => ?_⟩
    obtain ⟨r, hr', hn⟩ := az r1 hr1
    exact ⟨r, hr', hm r r1 _ _ x3 hn⟩
  · exact ⟨o, by simp, true, o', ho, t3, a3⟩

/-- **`+rewrite-fin` chases and names.** -/
theorem rewriteFin_spec (bs : Map Blob) (t : Termin) (st : Nat × Map Nat) (h : RenInj st) :
    ∀ p, rewriteFin rr bs t st = some p → RenInj p.2 ∧ MapExt st p.2 ∧ JN bs (Nm p.2) t p.1 := by
  have hx := rx_rr hm hr
  have none_j : ∀ (t1 : Termin), getJmps t1 = [] → ∀ s, JN bs (Nm s) t t1 :=
    fun t1 e s j1 hj1 => by rw [e] at hj1; cases hj1
  cases t with
  | clq s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 => bind_all fun p2 h2 => bind_all fun p3 h3 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1, -⟩ := hr s st p1.1 p1.2 h h1
    exact two_spec hm hr bs k1 x1 h2 h3
  | eqq l r z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p0 h0 => bind_all fun p1 h1 => bind_all fun p2 h2 => bind_all fun p3 h3 x hx' => ?_
    cases hx'
    obtain ⟨k0, x0, -⟩ := hr l st p0.1 p0.2 h h0
    obtain ⟨k1, x1, -⟩ := hr r p0.2 p1.1 p1.2 k0 h1
    exact two_spec hm hr bs k1 (mapExt_trans x0 x1) h2 h3
  | brn s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 => bind_all fun p2 h2 => bind_all fun p3 h3 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1, -⟩ := hr s st p1.1 p1.2 h h1
    exact two_spec hm hr bs k1 x1 h2 h3
  | brz s z o =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 => bind_all fun p2 h2 => bind_all fun p3 h3 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1, -⟩ := hr s st p1.1 p1.2 h h1
    exact two_spec hm hr bs k1 x1 h2 h3
  | hop t =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1, t', ht, et, a1⟩ := rewriteJ_spec hm hr bs h h1
    refine ⟨k1, x1, fun j1 hj1 => ?_⟩
    simp only [getJmps, List.mem_singleton] at hj1
    subst hj1
    exact ⟨t, by simp [getJmps], false, t', ht, et, a1⟩
  | bom y =>
    cases y with
    | none =>
      intro p e
      simp only [rewriteFin, pureR_apply, Option.some.injEq] at e
      subst e
      exact ⟨h, fun _ _ h => h, none_j _ rfl _⟩
    | some y =>
      simp only [rewriteFin, bindR_apply, pureR_apply]
      refine bind_all fun p1 h1 x hx' => ?_
      cases hx'
      obtain ⟨k1, x1⟩ := rx_liftR _ st p1.1 p1.2 h h1
      exact ⟨k1, x1, none_j _ rfl _⟩
  | lti _ _ _ _ => intro p e; simp [rewriteFin] at e
  | jmp a v =>
    simp only [rewriteFin, rewritePar, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1⟩ := rx_mapM' hx v st p1.1 p1.2 h h1
    exact ⟨k1, x1, none_j _ rfl _⟩
  | jmf a v n =>
    simp only [rewriteFin, rewritePar, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1⟩ := rx_mapM' hx v st p1.1 p1.2 h h1
    exact ⟨k1, x1, none_j _ rfl _⟩
  | jsp a s =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1⟩ := hx s st p1.1 p1.2 h h1
    exact ⟨k1, x1, none_j _ rfl _⟩
  | jsf a s n =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1⟩ := hx s st p1.1 p1.2 h h1
    exact ⟨k1, x1, none_j _ rfl _⟩
  | don s =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine bind_all fun p1 h1 x hx' => ?_
    cases hx'
    obtain ⟨k1, x1⟩ := hx s st p1.1 p1.2 h h1
    exact ⟨k1, x1, none_j _ rfl _⟩

theorem outN_mono {bs : Map Blob} {s s' : Nat × Map Nat} {k : Nat} {b1 : Blob} (h : OutN bs (Nm s) k b1)
    (he : MapExt s s') : OutN bs (Nm s') k b1 := by
  obtain ⟨b, hb, P, J⟩ := h
  refine ⟨b, hb, fun p1 hp1 => ?_, fun j1 hj1 => ?_⟩
  · obtain ⟨p, hp, hn⟩ := P p1 hp1; exact ⟨p, hp, hm p p1 s s' he hn⟩
  · obtain ⟨j, hj, br, j', hc, et, ha⟩ := J j1 hj1
    exact ⟨j, hj, br, j', hc, et, fun r1 hr1 => let ⟨r, h1, h2⟩ := ha r1 hr1; ⟨r, h1, hm r r1 s s' he h2⟩⟩

/-- **A block of the map path, named.** -/
theorem rewriteBlob_outN (bs : Map Blob) (b : Blob) (st : Nat × Map Nat) (h : RenInj st) (x : Blob × (Nat × Map Nat))
    (e : rewriteBlob rr bs b st = some x) :
    RenInj x.2 ∧ MapExt st x.2 ∧ (∀ p1 ∈ x.1.par, ∃ p ∈ b.par, Nm x.2 p p1) ∧ JN bs (Nm x.2) b.fin x.1.fin := by
  have e' : ((rewritePar rr b.par st).bind fun x => (rewriteBody rr b.body x.2).bind fun y =>
      (rewriteFin rr bs b.fin y.2).bind fun z => some ((⟨x.1, y.1, z.1⟩ : Blob), z.2)) = some x := e
  clear e
  obtain ⟨⟨par1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e'
  obtain ⟨⟨body1, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨fin1, s3⟩, e3, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  obtain ⟨k1, x1, n1⟩ := rx_mapM (Sp := fun a y s => Nm s a y) (fun a y s s' he h => hm a y s s' he h) hr
    b.par st par1 s1 h e1
  obtain ⟨k2, x2⟩ := rx_mapM' (rx_rewriteOp hm hr) b.body s1 body1 s2 k1 e2
  obtain ⟨k3, x3, J3⟩ := rewriteFin_spec hm hr bs b.fin s2 k2 _ e3
  refine ⟨k3, mapExt_trans x1 (mapExt_trans x2 x3), fun p1 hp1 => ?_, J3⟩
  obtain ⟨p, hp, hn⟩ := n1 p1 hp1
  exact ⟨p, hp, hm p p1 _ _ (mapExt_trans x2 x3) hn⟩

/-- **The map path names by the final map.** -/
theorem mapBlocks_outN {bs : Map Blob} {st0 : Nat × Map Nat} {new : Map Blob} (h0 : RenInj st0)
    (h : mapBlocks rr bs st0 = some new) :
    ∃ st, RenInj st ∧ ∀ k b1, HoonMap.get new k = some b1 → OutN bs (Nm st) k b1 := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  refine ⟨st', foldlBind_inv (I := fun p : Map Blob × (Nat × Map Nat) =>
      RenInj p.2 ∧ ∀ k b1, HoonMap.get p.1 k = some b1 → OutN bs (Nm p.2) k b1)
    (fun k p p' hp hs => ?_) (HoonMapKeys.keys bs) (some (HoonMap.empty, st0))
    (fun b hb => by
      cases hb
      exact ⟨h0, fun k b1 hk => by rw [HoonMap.get_empty] at hk; cases hk⟩) (new', st') h2⟩
  obtain ⟨m, st⟩ := p
  dsimp only at hs
  revert hs
  refine bind_all (Q := fun p' : Map Blob × (Nat × Map Nat) =>
    RenInj p'.2 ∧ ∀ k b1, HoonMap.get p'.1 k = some b1 → OutN bs (Nm p'.2) k b1) (fun b hb p' => ?_) p'
  split
  · intro hk; cases hk; exact hp
  · intro hk
    cases e : rewriteBlob rr bs b st with
    | none => rw [e] at hk; cases hk
    | some x =>
      rw [e] at hk; cases hk
      obtain ⟨k1, x1, P1, J1⟩ := rewriteBlob_outN hm hr bs b st hp.1 x e
      refine ⟨k1, fun o b1 hb1 => ?_⟩
      simp only [HoonMap.get_put] at hb1
      split at hb1
      · rename_i ek
        cases hb1; subst ek
        exact ⟨b, hb, P1, J1⟩
      · exact outN_mono hm hr (hp.2 o b1 hb1) x1

end MapPath

/-! ## `+to-straight` keeps `DownPar` -/

/-- **The renaming fact of `+to-straight`** (track O41's; a NAMED premise here): `unproxy` takes no
argument of a jump and a parameter of a block, distinct, to one register. -/
def UnproxyArgPar (cond : Map (Nat × List Nat)) (bl : Map Blob) : Prop :=
  ∀ y b j r z bz p, HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    HoonMap.get bl z = some bz → p ∈ bz.par → unproxy cond r = unproxy cond p → r = p

/-- **`+to-straight` keeps `DownPar`**, on both of its paths, given `RawSt` of the blocks it is handed
(their rank) and the renaming fact `UnproxyArgPar`. -/
theorem toStraightF_downPar {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (h : toStraightF cond blocks ned o = some c) (hR : RawSt blocks) (hp : DownPar blocks)
    (hU : UnproxyArgPar cond blocks) : DownPar c.blocks := by
  obtain ⟨⟨ρ, hd⟩, -, -⟩ := hR
  unfold toStraightF at h
  simp only at h
  cases hst : HoonMap.get blocks o with
  | none => rw [hst] at h; cases h
  | some start =>
  rw [hst, Option.bind_some] at h
  have ho1 : 1 ≤ o := (hd o start hst).1
  generalize hbs : HoonMap.put (HoonMap.del blocks o) 0 start = bs at h
  have hbs0 : ∀ b, HoonMap.get bs 0 = some b → HoonMap.get blocks o = some b := fun b hb => by
    rw [← hbs, HoonMap.get_put, if_pos rfl] at hb; rw [hst, hb]
  have hbso : HoonMap.get bs o = Option.none := by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, show o ≠ 0 by omega]
  have hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get blocks k := fun k h0 hk => by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, h0, hk]
  revert h
  refine bind_all (Q := fun c : Straight Map => DownPar c.blocks) (fun x hx c => ?_) c
  obtain ⟨input, st⟩ := x
  dsimp only
  have hin : RenInj st := by
    unfold rewriteInput at hx
    simp only [if_true] at hx
    exact rk_rewriteInputGo (rk_rer _ _ _ _) _ _ _ _
      ⟨(fun a b v ha => by rw [HoonMap.get_empty] at ha; cases ha),
        (fun a v ha => by rw [HoonMap.get_empty] at ha; cases ha)⟩ hx
  have hUr : ∀ y b j r z bz p, HoonMap.get blocks y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      HoonMap.get blocks z = some bz → p ∈ bz.par → (unproxy cond r = unproxy cond p ∨ r = p) → r = p :=
    fun y b j r z bz p hb hj hr hbz hpz e => e.elim (hU y b j r z bz p hb hj hr hbz hpz) id
  split
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    exact downPar_outN hd hp hbso hbsk hbs0 (outN_rename h2)
      fun y b j r z bz p v hb hj hr hbz hpz e1 e2 => renReg_inj _ _ _ _ (e1.symm.trans e2)
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    obtain ⟨stF, hF, hQ⟩ := mapBlocks_outN nmR_mono (rer_spec _ _ _ _) hin h2
    exact downPar_outN hd hp hbso hbsk hbs0 hQ fun y b j r z bz p v hb hj hr hbz hpz e1 e2 =>
      hUr y b j r z bz p hb hj hr hbz hpz (nmR_inj (renReg_inj _ _) hF e1 e2)

/-- **The end at `~`** (`finPes` at no pessimization) keeps `DownPar`. -/
theorem finPes_none_downPar {ring : Bell → Option Noun} {ned : Need} {o : Nat} {g : Comp.Gen Map} {c : Straight Map}
    (h : finPes ring Option.none ned o g = some c) (hR : RawSt g.blocks) (hp : DownPar g.blocks)
    (hU : UnproxyArgPar g.cond g.blocks) : DownPar c.blocks :=
  toStraightF_downPar h hR hp hU

/-- No argument of a jump is a key of `cond` (a proxy).  EXECUTED at the state handed to `finPes`
(`checks/Ska/DownParSoftCheck.lean`: 0 failures on the 483 registered compiles; the stronger "every
argument is defined in the blocks" FAILS there: an argument may be a register of the entry's need). -/
def ArgNoKey (cond : Map (Nat × List Nat)) (bl : Map Blob) : Prop :=
  ∀ y b j r, HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args → HoonMap.get cond r = Option.none

/-- **`UnproxyArgPar` from O41's `KeyDefFree`** (no defined register is a key of `cond`, written out
here: `TotInvUnproxy.lean` is not merged into this branch yet) and `ArgNoKey`: `unproxy` keeps both
the argument and the parameter. -/
theorem unproxyArgPar_of {cond : Map (Nat × List Nat)} {bl : Map Blob}
    (hK : ∀ y, Defd bl y → HoonMap.get cond y = Option.none) (hA : ArgNoKey cond bl) :
    UnproxyArgPar cond bl := by
  intro y b j r z bz p hb hj hr hbz hp e
  rwa [unproxy_none (hA y b j r hb hj hr), unproxy_none (hK p ⟨(z, Option.none), bz, hbz, hp⟩)] at e

/-- **`DownPar` of the n-ary soft straight at `pes = ~`** from `DPV` at the end of the run
(`RunEndDPV`), what `+soft-done` owes (`SoftDoneDP`), `SoftDoneSt` (a theorem on treaps) and the
renaming facts at the state handed to `finPes`: O41's `KeyDefFree` (written out) and `ArgNoKey`
(executed), which give `UnproxyArgPar` (`unproxyArgPar_of`). -/
theorem downPar_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake Option.none = some c)
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    (hE : RunEndDPV (S := S) (Map := Map) env snd nm)
    (hD : SoftDoneDP (S := S) (Map := Map) env snd tapS nm ord less)
    (hK : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 →
      ∀ y, Defd g4.blocks y → HoonMap.get g4.cond y = Option.none)
    (hA : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → ArgNoKey g4.cond g4.blocks) :
    DownPar c.blocks := by
  obtain ⟨g4, ned, o, hF, hp⟩ := finState_of h
  obtain ⟨dp, R⟩ := downPar_finState hS hE hD hF
  exact finPes_none_downPar hp R.rawSt dp (unproxyArgPar_of (hK g4 hF) (hA g4 hF))

#check @downParV_needOrdAllocRegs
#check @downParV_coerceLazyLS
#check @downParV_addOps
#check @RunEndDPV
#check @SoftDoneDP
#check @downPar_finState
#check @downPar_outN
#check @outN_rename
#check @rx_mapM
#check @rewriteFin_spec
#check @rewriteBlob_outN
#check @mapBlocks_outN
#check @UnproxyArgPar
#check @toStraightF_downPar
#check @finPes_none_downPar
#check @ArgNoKey
#check @unproxyArgPar_of
#check @downPar_finishLFCS2
#print axioms toStraightF_downPar
#print axioms downPar_finishLFCS2

end Raw
end SkaModel
end Formalization
