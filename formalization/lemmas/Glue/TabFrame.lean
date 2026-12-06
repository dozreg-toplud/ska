import lemmas.Glue.SndFrameOf
import lemmas.Glue.AgreeReach

/-!
# The frame of the table model across `+ska-poke` (track V2, 2026-12-06)

`FrameTab (tabOf cf) L h L' b` at an old bell `b` of a good state, from the table facts the state
gives (`TabGrow`: `L'` keeps `L`'s entries, `L` closed, `InfoCalls`, `TrapCalls`, the flags of old
bells kept), with no hypothesis left:

* the DFS reads `kids` at the members only (`dfsF_congr`, `dfsOrder_congr`);
* the pieces of the configuration of an old SCC: `sccL`, `kidsT`, `doneT`, `infoT`, `sofT`;
* the configurations of an old SCC on the two tables agree at the members (`cfgT_frame`), at
  environments that differ in `pure` and `cod` off the old bells only (`EnvGrow`); the sweeps by
  `Comp.runShape_congr` (`ShapeOn` at the old bells), the `%done` compile by `Comp.runLCS2_congr`
  (`EnvOn`, `SndOn`);
* `hrun` of `tabOf_frame_of` (`sccRun_frame`), and so `need`, `sure`, `pes`; `sof` by
  `tabOf_frame_sof`; `ord` (`ordT_frame`); `FrameTab` whole (`frameGood17`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## The DFS reads `kids` at the members only -/

section Dfs
variable {B : Type} [DecidableEq B]

theorem dfsF_congr (kl kl' : B → List B) (U : List B) (hU : ∀ b ∈ U, kl' b = kl b)
    (hcl : ∀ b ∈ U, ∀ k ∈ kl b, k ∈ U) :
    ∀ (n : Nat) (vis out : List B) (stk : List (B × List B)) (roots : List B),
      (∀ p ∈ stk, ∀ k ∈ p.2, k ∈ U) → (∀ r ∈ roots, r ∈ U) →
      dfsF kl' n vis out stk roots = dfsF kl n vis out stk roots
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, [], [], _, _ => rfl
  | n + 1, vis, out, [], r :: rs, hs, hr => by
    have hrU := hr r (List.mem_cons_self ..)
    simp only [dfsF, hU r hrU]
    split
    · exact dfsF_congr kl kl' U hU hcl n vis out [] rs (by simp) fun x hx => hr x (List.mem_cons_of_mem _ hx)
    · refine dfsF_congr kl kl' U hU hcl n (r :: vis) out [(r, kl r)] rs ?_ fun x hx => hr x (List.mem_cons_of_mem _ hx)
      intro p hp k hk
      simp only [List.mem_singleton] at hp
      subst hp
      exact hcl r hrU k hk
  | n + 1, vis, out, (b, []) :: stk, roots, hs, hr => by
    simp only [dfsF]
    exact dfsF_congr kl kl' U hU hcl n vis (b :: out) stk roots (fun p hp => hs p (List.mem_cons_of_mem _ hp)) hr
  | n + 1, vis, out, (b, k :: ks) :: stk, roots, hs, hr => by
    have hk : k ∈ U := hs (b, k :: ks) (List.mem_cons_self ..) k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, x ∈ U := fun x hx => hs (b, k :: ks) (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
    have hst : ∀ p ∈ stk, ∀ x ∈ p.2, x ∈ U := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [dfsF, hU k hk]
    split
    · refine dfsF_congr kl kl' U hU hcl n vis out ((b, ks) :: stk) roots ?_ hr
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hks
      · exact hst p hp
    · refine dfsF_congr kl kl' U hU hcl n (k :: vis) out ((k, kl k) :: (b, ks) :: stk) roots ?_ hr
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hcl k hk
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hks
      · exact hst p hp

/-- **The DFS postorder reads `kids` at the roots only**, when the kids of a root are roots. -/
theorem dfsOrder_congr (kl kl' : B → List B) (roots : List B) (hU : ∀ b ∈ roots, kl' b = kl b)
    (hcl : ∀ b ∈ roots, ∀ k ∈ kl b, k ∈ roots) : dfsOrder kl' roots = dfsOrder kl roots := by
  have hf : dfsFuel kl' roots = dfsFuel kl roots := by
    simp only [dfsFuel, dfsW, List.map_congr_left fun x hx => congrArg List.length (hU x hx)]
  simp only [dfsOrder, hf]
  rw [dfsF_congr kl kl' roots hU hcl _ [] [] [] roots (by simp) fun r hr => hr]

end Dfs

/-! ## The table facts of a poke -/

/-- **What the frame reads of a poke from a good state** (track V2): `L'` keeps the entries of
`L`, `L` is closed with `InfoCalls` and `TrapCalls`, and the flags of the old bells are kept. -/
structure TabGrow (L L' : LongB FinMap) : Prop where
  adds : ∃ nc, AddsTo L.code nc L'.code
  closed : CodeClosed L.code
  info : InfoCalls L.code
  trap : TrapCalls L.code
  cod : ∀ x, FinMap.get L.code x ≠ none →
    Compiler.codeOf (codeNoun flagsOf L'.code) x = Compiler.codeOf (codeNoun flagsOf L.code) x

/-- `+ska-poke` from a `PGood5` state gives `TabGrow` (`anaArmP_adds`, `PGood4`, `code_frame`). -/
theorem tabGrow_of_poke {st : PSt} {s f : Noun} {r : Bell × LongB FinMap × Noun × Noun}
    (hg : PGood5 OptTotal st) (hp : ArP.skaPoke s f st.long st.jets st.hot = some r) : TabGrow st.long r.2.1 := by
  rw [route17.skaPoke] at hp
  exact ⟨anaArmP_adds hp, hg.good4.good3.good2.closed, hg.good4.info, trapCalls_of_sites hg.good4.sites,
    fun x hx => code_frame hp hg hx⟩

namespace TabGrow
variable {L L' : LongB FinMap} (G : TabGrow L L')
include G

theorem old {x : Bell} {e : VarEntry FinMap} (h : FinMap.get L.code x = some e) : FinMap.get L'.code x = some e := by
  obtain ⟨nc, hA⟩ := G.adds
  exact hA.old x e h

theorem real {x : Bell} (hx : FinMap.get L.code x ≠ none) : realOf L'.code x = realOf L.code x := by
  cases h0 : FinMap.get L.code x with
  | none => exact absurd h0 hx
  | some e =>
    have h1 : Treap.get L'.code x = some e := G.old h0
    have h0' : Treap.get L.code x = some e := h0
    simp only [realOf, h0', h1]

theorem calls {m : Bell} (hm : FinMap.get L.code m ≠ none) (x : Bell) : callsP L' m x = callsP L m x := by
  cases h0 : FinMap.get L.code m with
  | none => exact absurd h0 hm
  | some e => simp only [callsP, h0, G.old h0]

theorem reach {c : Bell} (hc : FinMap.get L.code c ≠ none) (x : Bell) :
    Compiler.Reach L'.code c x ↔ Compiler.Reach L.code c x := by
  obtain ⟨nc, hA⟩ := G.adds
  exact ⟨fun hr => (reach_old hA G.closed hr hc).2, reach_mono_old hA⟩

theorem reachKey {c x : Bell} (hc : FinMap.get L.code c ≠ none) (hr : Compiler.Reach L.code c x) :
    FinMap.get L.code x ≠ none := by
  obtain ⟨nc, hA⟩ := G.adds
  exact (reach_old hA G.closed (reach_mono_old hA hr) hc).1

theorem inScc {c : Bell} (hc : FinMap.get L.code c ≠ none) (x : Bell) : InScc L'.code c x ↔ InScc L.code c x := by
  obtain ⟨nc, hA⟩ := G.adds
  exact inScc_old hA G.closed hc x

theorem inl {c : Bell} (hc : FinMap.get L.code c ≠ none) (hot : Bell → Bool) : inlOf L' hot c = inlOf L hot c := by
  obtain ⟨nc, hA⟩ := G.adds
  exact inlOf_adds hA G.closed G.info hot hc

/-- The old table is closed under the direct calls of its nomms. -/
theorem callKey {c c' : Bell} {n : Nomm} (hn : realOf L.code c = some n) (hc : c' ∈ Comp.callBells n) :
    (realOf L.code c').isSome = true := by
  have hn' : (Treap.get L.code c).map (·.nomm) = some n := hn
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hn'
  obtain ⟨e', he'⟩ := (G.closed c e he).2 c' ((mem_callBells_iff _ c').1 hc)
  have he'' : Treap.get L.code c' = some e' := he'
  simp [realOf, he'']

/-- **`+sound-far` is kept at a nomm whose direct calls are old bells.** -/
theorem soundFar {m : Nomm} (hm : ∀ i ∈ Comp.callInfos m, FinMap.get L.code i.1 ≠ none) (nd : NeedOrd) :
    Comp.soundFar (realOf L'.code) 3 m nd = Comp.soundFar (realOf L.code) 3 m nd :=
  soundFar_frame (fun c n hn => by
      have hk : FinMap.get L.code c ≠ none := fun h0 => by
        have h0' : Treap.get L.code c = none := h0
        simp [realOf, h0'] at hn
      rw [G.real hk]; exact hn)
    (fun c n hn c' hc' => G.callKey hn hc') (fun c hc => by
      obtain ⟨k, hk⟩ := callBells_infos m c hc
      have hk' := hm _ hk
      cases h0 : FinMap.get L.code c with
      | none => exact absurd h0 hk'
      | some e =>
        have h0' : Treap.get L.code c = some e := h0
        simp [realOf, h0']) nd

end TabGrow


/-! ## Two environments of the two tables -/

/-- **Two call environments of the two tables** (track V2): the same `need`, `sure`, `ring` and
`sof`; `pure` and `cod` (the flags of the code noun) the same at the old bells. -/
structure EnvGrow (L : LongB FinMap) (e e' : Comp.CallEnv) : Prop where
  need : e'.need = e.need
  sure : e'.sure = e.sure
  ring : e'.ring = e.ring
  sof : e'.sof = e.sof
  pure : ∀ x, FinMap.get L.code x ≠ none → e'.pure x = e.pure x
  cod : ∀ x, FinMap.get L.code x ≠ none → e'.cod x = e.cod x

namespace EnvGrow
variable {L L' : LongB FinMap} {e e' : Comp.CallEnv}

theorem view (h : EnvGrow L e e') (scc : List Noun) (vn vs : Noun → NeedOrd) :
    EnvGrow L (envView e scc vn vs) (envView e' scc vn vs) :=
  ⟨by simp only [envView, h.need], by simp only [envView, h.sure], h.ring, h.sof, h.pure, h.cod⟩

theorem withSof (h : EnvGrow L e e') (t : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) :
    EnvGrow L { e with sof := t } { e' with sof := t } :=
  ⟨h.need, h.sure, h.ring, rfl, h.pure, h.cod⟩

/-- `EnvOn` (the `%done` run) at a nomm whose direct calls and traps are old bells. -/
theorem envOn (h : EnvGrow L e e') {nm : Nomm} (hc : ∀ i ∈ Comp.callInfos nm, FinMap.get L.code i.1 ≠ none)
    (ht : ∀ x ∈ Comp.trapBells nm, FinMap.get L.code x ≠ none) : Comp.EnvOn false e e' nm :=
  ⟨fun i hi => ⟨by rw [h.need], (h.pure _ (hc i hi)).symm, congrFun h.ring.symm _, (h.cod _ (hc i hi)).symm,
      fun _ _ => ⟨by rw [h.sure], fun x p q nd => by rw [h.sof]⟩⟩,
    fun b hb => (h.pure b (ht b (Comp.meanBells_sub_trap nm b hb))).symm,
    fun _ b _ => by rw [h.need]⟩

/-- `ShapeOn` (the sweeps) at the old bells. -/
theorem shapeOn (G : TabGrow L L') (h : EnvGrow L e e') :
    Comp.ShapeOn (shapeEnvOf (xT L) e) (shapeEnvOf (xT L') e') (fun x => FinMap.get L.code x ≠ none) :=
  ⟨fun _ _ => rfl, fun x hx => (h.cod x hx).symm, fun m hm nd => (G.soundFar hm nd).symm⟩

end EnvGrow

/-! ## The configuration of an old SCC on the two tables -/

open Classical in
/-- The loop's fuel is the same on two configurations that answer the same at every fuel. -/
theorem loopFuel_congr {c1 c2 : Cfg Noun NeedOrd} {done : Bool}
    (h : ∀ n, compileSccIn c1 done n St.empty = compileSccIn c2 done n St.empty) : loopFuel c1 done = loopFuel c2 done := by
  have key : ∀ P Q : Nat → Prop, P = Q →
      (if h : ∃ n, P n then Classical.choose h else 0) = (if h : ∃ n, Q n then Classical.choose h else 0) := by
    intro P Q e; subst e; rfl
  exact key _ _ (funext fun n => by rw [h n])

namespace TabGrow
variable {L L' : LongB FinMap} (G : TabGrow L L')
include G

open Classical in
theorem scc {c : Bell} (hc : FinMap.get L.code c ≠ none) : sccSet L'.code c = sccSet L.code c := by
  apply Subtype.ext
  funext x
  show (if InScc L'.code c x then some () else none) = (if InScc L.code c x then some () else none)
  by_cases h : InScc L.code c x
  · rw [if_pos h, if_pos ((G.inScc hc x).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((G.inScc hc x).1 h')]

theorem sccL {c : Bell} (hc : FinMap.get L.code c ≠ none) : Glue.sccL L' c = Glue.sccL L c := by
  simp only [Glue.sccL, G.scc hc]

open Classical in
theorem kidSet {c m : Bell} (hc : FinMap.get L.code c ≠ none) (hm : FinMap.get L.code m ≠ none) :
    Glue.kidSet L' c m = Glue.kidSet L c m := by
  apply Subtype.ext
  funext x
  show (if InScc L'.code c x ∧ callsP L' m x = true then some () else none) =
    (if InScc L.code c x ∧ callsP L m x = true then some () else none)
  rw [G.calls hm x]
  by_cases h : InScc L.code c x ∧ callsP L m x = true
  · rw [if_pos h, if_pos ⟨(G.inScc hc x).2 h.1, h.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨(G.inScc hc x).1 h'.1, h'.2⟩]

theorem member {c : Bell} {k : Noun} (hk : k ∈ Glue.sccL L c) :
    ∃ m : Bell, k = m.toNoun ∧ FinMap.get L.code m ≠ none := by
  obtain ⟨m, rfl⟩ := sccL_bell hk
  obtain ⟨⟨e, he⟩, -⟩ := mem_sccL.1 hk
  exact ⟨m, rfl, by rw [he]; simp⟩

theorem kidsT {c : Bell} (hc : FinMap.get L.code c ≠ none) {k : Noun} (hk : k ∈ Glue.sccL L c) :
    Glue.kidsT L' c k = Glue.kidsT L c k := by
  obtain ⟨m, rfl, hm⟩ := G.member hk
  simp only [Glue.kidsT, bellN_toNoun, G.kidSet hc hm]

theorem doneT {c : Bell} (hc : FinMap.get L.code c ≠ none) : Glue.doneT L' c = Glue.doneT L c := by
  simp only [Glue.doneT, G.sccL hc, G.calls hc c]

theorem infoT (cf : Nat) {c : Bell} {k : Noun} (hk : k ∈ Glue.sccL L c) : Glue.infoT cf L' k = Glue.infoT cf L k := by
  obtain ⟨⟨less, fol⟩, rfl, hm⟩ := G.member hk
  cases less <;> simp only [Glue.infoT, bellN_toNoun, G.inl hm]

/-- **The direct calls and the traps of the nomm a member compile reads are old bells**
(`inl_calls`: each is a `calls` edge of a bell of the table). -/
theorem infoT_keys (cf : Nat) (k : Noun) :
    (∀ i ∈ Comp.callInfos (Glue.infoT cf L k).nm, FinMap.get L.code i.1 ≠ none) ∧
      ∀ x ∈ Comp.trapBells (Glue.infoT cf L k).nm, FinMap.get L.code x ≠ none := by
  have key : ∀ (m x : Bell), ((∃ key, (x, key) ∈ Comp.callInfos ((inlOf L (fun _ => false) m).getD (Nomm.n0 0))) ∨
      x ∈ Comp.trapBells ((inlOf L (fun _ => false) m).getD (Nomm.n0 0))) → FinMap.get L.code x ≠ none := by
    intro m x hx
    cases h : inlOf L (fun _ => false) m with
    | none => rw [h] at hx; simp [Comp.callInfos, Comp.trapBells] at hx
    | some nm =>
      rw [h, Option.getD_some] at hx
      obtain ⟨b', -, e, -, -, e', he'⟩ := inl_calls G.closed G.info G.trap h hx
      rw [he']; simp
  unfold Glue.infoT
  split
  · exact ⟨fun i hi => key _ i.1 (Or.inl ⟨i.2, hi⟩), fun x hx => key _ x (Or.inr hx)⟩
  · simp [Comp.callInfos, Comp.trapBells]

open Classical in
theorem sofT {c : Bell} (hc : FinMap.get L.code c ≠ none) : Glue.sofT L' c = Glue.sofT L c := by
  funext sure
  unfold Glue.sofT
  have hr : reachB L' c = reachB L c := funext fun x => decide_eq_decide.2 (G.reach hc x)
  refine sofMask_congr hr (fun x hx => ?_) (fun x hx => ?_) fun _ _ => rfl
  · rw [nommOf_codeNoun, nommOf_codeNoun]
    exact G.real (G.reachKey hc (of_decide_eq_true hx))
  · exact G.cod x (G.reachKey hc (of_decide_eq_true hx))

/-- **`+sound` of the two tables agrees at the parts of a nomm whose direct calls are old bells.** -/
theorem sndOn {nm : Nomm} (hc : ∀ i ∈ Comp.callInfos nm, FinMap.get L.code i.1 ≠ none) :
    Comp.SndOn (snP L) (snP L') nm := by
  intro m hm nd
  show (Comp.soundFar (Compiler.nommOf (codeNoun flagsOf L.code)) 3 m nd).getD false =
    (Comp.soundFar (Compiler.nommOf (codeNoun flagsOf L'.code)) 3 m nd).getD false
  rw [nommOf_codeNoun, nommOf_codeNoun, G.soundFar (fun i hi => hc i (hm i hi))]

/-- **THE CONFIGURATIONS OF AN OLD SCC AGREE AT THE MEMBERS** on the two tables, at two
environments of `EnvGrow`: the same members, order and kids, the same `msg`, and the same member
compile (the sweeps: `Comp.runShape_congr` at `ShapeOn`; `%done`: `Comp.runLCS2_congr`). -/
theorem cfgT_frame (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) {e e' : Comp.CallEnv}
    (hE : EnvGrow L e e') : CfgAgree (fun _ => True) (cfgT cf L c e) (cfgT cf L' c e') := by
  have hord : ∀ b ∈ dfsOrder (Glue.kidsT L c) (Glue.sccL L c), b ∈ Glue.sccL L c :=
    dfsOrder_sub _ _ fun b _ k hk => mem_kidsT hk
  have hmem : ∀ b, (b ∈ Glue.sccL L c ∨ b ∈ dfsOrder (Glue.kidsT L c) (Glue.sccL L c)) → b ∈ Glue.sccL L c :=
    fun b hb => hb.elim id (hord b)
  refine ⟨(G.sccL hc).symm, ?_, rfl, fun b hb => (G.kidsT hc (hord b hb)).symm, fun b hb => ?_, rfl,
    fun b mode _ hb => ?_⟩
  · show dfsOrder (Glue.kidsT L c) (Glue.sccL L c) = dfsOrder (Glue.kidsT L' c) (Glue.sccL L' c)
    rw [G.sccL hc]
    exact (dfsOrder_congr _ _ _ (fun b hb => G.kidsT hc hb) fun b _ k hk => mem_kidsT hk).symm
  · show (fun a p => Comp.msgOrdKept a p (Glue.infoT cf L b).cape) = (fun a p => Comp.msgOrdKept a p (Glue.infoT cf L' b).cape)
    rw [G.infoT cf (hmem b hb)]
  · funext vn vs
    show compRealS2 ⟨Glue.sccL L c, Glue.infoT cf L, e, lazeReal (xT L)⟩ (snP L) b mode vn vs =
      compRealS2 ⟨Glue.sccL L' c, Glue.infoT cf L', e', lazeReal (xT L')⟩ (snP L') b mode vn vs
    obtain ⟨hci, htr⟩ := G.infoT_keys cf b
    have hEv := hE.view (Glue.sccL L c) vn vs
    simp only [compRealS2, G.sccL hc, G.infoT cf (hmem b hb)]
    have hrs := Comp.runShape_congr (S := CSet) _ _ _ (hEv.shapeOn G) _
      (fun i hi => ⟨hci i hi, congrFun hEv.need.symm _, congrFun hEv.sure.symm _⟩)
      (fun x hx => ⟨htr x hx, congrFun hEv.need.symm _⟩) Option.none fun _ h => by cases h
    have hd := Comp.runLCS2_congr (S := CSet) (Map := TreapMap mugF) (snP L) (snP L') _ (hEv.envOn hci htr)
      (G.sndOn hci) Option.none
    cases mode <;> simp only [memDoneMS2, sweepM, lazeReal, lazeRealG, hrs, hd]

/-- **The test `sof` of the final pass is kept** (`envSof`): the first run gives the same on the
two tables (`cfgT_frame`, `compileSccIn_congr`, `loopFuel_congr`), so the test is at the same sure
needs. -/
theorem envSof_frame (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) {E E' : Comp.CallEnv}
    (hE : EnvGrow L E E') :
    EnvGrow L (envSof (Glue.sccL L c) (Glue.sofT L c) (cfgT cf L c) (Glue.doneT L c) (fuel1 cf L c E) E)
      (envSof (Glue.sccL L' c) (Glue.sofT L' c) (cfgT cf L' c) (Glue.doneT L' c) (fuel1 cf L' c E') E') := by
  have h1 := G.cfgT_frame cf hc (hE.withSof (Glue.sofT L c E.sure))
  have hs1 : ∀ n, compileSccIn (cfgT cf L c { E with sof := Glue.sofT L c E.sure }) (Glue.doneT L c) n St.empty =
      compileSccIn (cfgT cf L' c { E' with sof := Glue.sofT L c E.sure }) (Glue.doneT L c) n St.empty :=
    fun n => compileSccIn_congr h1 _ n _
  have hts : Glue.sofT L c E'.sure = Glue.sofT L c E.sure := by rw [hE.sure]
  have hf : fuel1 cf L' c E' = fuel1 cf L c E := by
    show loopFuel (cfgT cf L' c { E' with sof := Glue.sofT L' c E'.sure }) (Glue.doneT L' c) =
      loopFuel (cfgT cf L c { E with sof := Glue.sofT L c E.sure }) (Glue.doneT L c)
    rw [G.sofT hc, G.doneT hc, hts]
    exact (loopFuel_congr hs1).symm
  have hsure : ∀ s1, sureIn (Glue.sccL L c) E' s1 = sureIn (Glue.sccL L c) E s1 := fun s1 => by
    unfold sureIn; rw [hE.sure]
  simp only [envSof, G.sccL hc, G.sofT hc, G.doneT hc, hf, hts]
  rw [← hs1, hsure]
  exact hE.withSof _

theorem tabCfg_frame (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) {E E' : Comp.CallEnv}
    (hE : EnvGrow L E E') : CfgAgree (fun _ => True) (tabCfg cf L c E) (tabCfg cf L' c E') :=
  G.cfgT_frame cf hc (G.envSof_frame cf hc hE)

/-- **The loop on an old SCC gives the same on the two tables**, at environments of `EnvGrow`. -/
theorem sccRun_frame (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) {E E' : Comp.CallEnv}
    (hE : EnvGrow L E E') : sccRun (tabSrc cf L) c E = sccRun (tabSrc cf L') c E' := by
  have h := compileSccIn_congr (G.tabCfg_frame cf hc hE) (Glue.doneT L c)
  show compileSccIn (tabCfg cf L c E) (Glue.doneT L c) (loopFuel (tabCfg cf L c E) (Glue.doneT L c)) St.empty =
    compileSccIn (tabCfg cf L' c E') (Glue.doneT L' c) (loopFuel (tabCfg cf L' c E') (Glue.doneT L' c)) St.empty
  rw [G.doneT hc, loopFuel_congr fun n => h n St.empty, h]

end TabGrow

/-! ## The frame of the table: `hrun`, `ord`, `FrameTab` -/

namespace TabGrow
variable {L L' : LongB FinMap} (G : TabGrow L L')
include G

open Classical in
/-- An old bell has the same bells below it on the two tables. -/
theorem belowEq (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) (x : Bell) :
    (tabSrc cf L').below c x = (tabSrc cf L).below c x := by
  show decide (Compiler.Reach L'.code c x ∧ ¬ Compiler.Reach L'.code x c) =
    decide (Compiler.Reach L.code c x ∧ ¬ Compiler.Reach L.code x c)
  apply decide_eq_decide.2
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (G.reach hc x).1 h1
    exact ⟨h1', fun h => h2 ((G.reach (G.reachKey hc h1') c).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(G.reach hc x).2 h1, fun h => h2 ((G.reach (G.reachKey hc h1) c).1 h)⟩

/-- **The environments below an old bell are `EnvGrow`** where the runs agree below it: the same
bells below, the same `base` but the flags, which agree at the old bells. -/
theorem envB (cf : Nat) {c : Bell} (hc : FinMap.get L.code c ≠ none) {run run' : Bell → Option (St Noun NeedOrd)}
    (h : ∀ x, (tabSrc cf L).below c x = true → run x = run' x) :
    EnvGrow L (envBelow (tabSrc cf L) c run) (envBelow (tabSrc cf L') c run') := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, rfl, rfl, fun x hx => ?_, fun x hx => G.cod x hx⟩
  · simp only [envBelow, G.belowEq cf hc x]
    by_cases hb : (tabSrc cf L).below c x = true
    · rw [if_pos hb, if_pos hb, h x hb]
    · rw [if_neg hb, if_neg hb]
  · simp only [envBelow, G.belowEq cf hc x]
    by_cases hb : (tabSrc cf L).below c x = true
    · rw [if_pos hb, if_pos hb, h x hb]
    · rw [if_neg hb, if_neg hb]
  · show ((Compiler.codeOf (codeNoun flagsOf L'.code) x).getD false) =
      ((Compiler.codeOf (codeNoun flagsOf L.code) x).getD false)
    rw [G.cod x hx]

/-- **`hrun` of `tabOf_frame_of` is a theorem**: the loop on the SCC of a bell an old bell reaches
is kept, at environments that agree below it. -/
theorem hrun (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) :
    ∀ c, Compiler.Reach L.code b c → ∀ run run' : Bell → Option (St Noun NeedOrd),
      (∀ x, (tabSrc cf L).below c x = true → run x = run' x) →
      sccRun (tabSrc cf L) c (envBelow (tabSrc cf L) c run) =
        sccRun (tabSrc cf L') c (envBelow (tabSrc cf L') c run') :=
  fun c hc run run' h => G.sccRun_frame cf (G.reachKey hb hc) (G.envB cf (G.reachKey hb hc) h)

open Classical in
/-- The table's state is kept at a bell an old bell reaches (`tabAt_congr` at `hrun`). -/
theorem tab (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) {c : Bell} (hc : Compiler.Reach L.code b c) :
    tabAt (tabSrc cf L) (rkT L) c = tabAt (tabSrc cf L') (rkT L') c :=
  tabAt_congr (tabSrc cf L) (tabSrc cf L') (tabSrc_rk cf L) (tabSrc_rk cf L') (fun x => Compiler.Reach L.code b x)
    (fun x y hx hy => hx.trans (of_decide_eq_true (p := Compiler.Reach L.code x y ∧ ¬ Compiler.Reach L.code y x) hy).1)
    (G.hrun cf hb) c hc

/-- The direct calls and the traps of the inlined nomm of a bell are old bells. -/
theorem inl_keys {hot : Bell → Bool} {b : Bell} {nm : Nomm} (hn : inlOf L hot b = some nm) :
    (∀ i ∈ Comp.callInfos nm, FinMap.get L.code i.1 ≠ none) ∧ ∀ x ∈ Comp.trapBells nm, FinMap.get L.code x ≠ none := by
  have key : ∀ x, ((∃ key, (x, key) ∈ Comp.callInfos nm) ∨ x ∈ Comp.trapBells nm) → FinMap.get L.code x ≠ none := by
    intro x hx
    obtain ⟨b', -, e, -, -, e', he'⟩ := inl_calls G.closed G.info G.trap hn hx
    rw [he']; simp
  exact ⟨fun i hi => key i.1 (Or.inl ⟨i.2, hi⟩), fun x hx => key x (Or.inr hx)⟩

open Classical in
/-- **The field `ord` of the frame** (`ordT`): the views of the `%done` compile (the table's state,
`tab`), the environment of the final pass (`envSof_frame` at the table below, `envB`), the inlined
nomm (`inl`), and the `%done` run (`Comp.runLCS2_congr`). -/
theorem views (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) :
    (tabSrc cf L').views (rkT L') b = (tabSrc cf L).views (rkT L) b := by
  simp only [TabSrc.views, G.tab cf hb (Compiler.Reach.refl b)]

open Classical in
theorem envTab (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) : EnvGrow L (tabEnv cf L b) (tabEnv cf L' b) :=
  G.envB cf hb fun x hx => G.tab cf hb (of_decide_eq_true (p := Compiler.Reach L.code b x ∧ ¬ Compiler.Reach L.code x b) hx).1

theorem envSofT (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) :
    EnvGrow L (Glue.envSofT cf L b) (Glue.envSofT cf L' b) :=
  G.envSof_frame cf hb (G.envTab cf hb)

theorem ordT (cf : Nat) {b : Bell} (hb : FinMap.get L.code b ≠ none) : Glue.ordT cf L' b = Glue.ordT cf L b := by
  have hv := G.views cf hb
  have hEs := G.envSofT cf hb
  unfold Glue.ordT envFinT
  rw [hv, G.sccL hb, G.inl hb]
  cases (tabSrc cf L).views (rkT L) b with
  | none => simp only [Option.map_none, Option.bind_none]
  | some v =>
    simp only [Option.map_some, Option.bind_some]
    cases hn : inlOf L (fun _ => false) b with
    | none => cases b.less <;> simp only [Option.bind_none]
    | some nm =>
      obtain ⟨hci, htr⟩ := G.inl_keys hn
      have hd := Comp.runLCS2_congr (S := CSet) (Map := TreapMap mugF) (snP L) (snP L') nm
        ((hEs.view (Glue.sccL L b) v.1 v.2).envOn hci htr) (G.sndOn hci) Option.none
      cases b.less <;> simp only [Option.bind_some, hd]

/-- **`FrameTab` of the table model at an old bell**: `need`, `sure`, `pes` by `tabOf_frame_of` at
`hrun`; `sof` by `tabOf_frame_sof`; `ord` by `ordT`. -/
theorem frameTab (cf : Nat) (h : Noun) {b : Bell} {nb : Nomm} (hb : realOf L.code b = some nb) :
    FrameTab (tabOf cf) L h L' b := by
  have hk : FinMap.get L.code b ≠ none := fun h0 => by
    have h0' : Treap.get L.code b = none := h0
    simp [realOf, h0'] at hb
  have hF := tabOf_frame_of cf b (G.hrun cf hk) h
  refine ⟨fun c hc => (hF c hc).1, fun c hc => (hF c hc).2.1, ?_, G.ordT cf hk, (hF b (Compiler.Reach.refl b)).2.2⟩
  exact tabOf_frame_sof cf h b (G.reach hk)
    (fun c hc => by rw [nommOf_codeNoun, nommOf_codeNoun]; exact G.real (G.reachKey hk hc))
    (fun c hc => G.cod c (G.reachKey hk hc)) fun c hc => (hF c hc).2.1

end TabGrow

/-- **THE FRAME OF THE TABLE MODEL IS A THEOREM** (track V2): `FrameGood ArP (tabOf cf)`, the frame
of `+ska-poke` at every old bell of a `PGood9` state of `I14` (`tabGrow_of_poke`, `TabGrow.frameTab`).
It replaces the field `frame` of `LinkedLeft` (`finTabOK_of_left`, `framePoke_of_good`). -/
theorem frameGood17 (cf : Nat) : FrameGood ArP (tabOf cf) :=
  fun st s f r b nb hg _ e1 hb => (tabGrow_of_poke hg.good8.good7.good6.good5 e1).frameTab cf st.hot hb

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.dfsF_congr
open Formalization SkaModel Glue in
#check @Glue.dfsOrder_congr
open Formalization SkaModel Glue in
#check @Glue.tabGrow_of_poke
open Formalization SkaModel Glue in
#check @Glue.TabGrow.soundFar
open Formalization SkaModel Glue in
#check @Glue.EnvGrow
open Formalization SkaModel Glue in
#check @Glue.TabGrow.cfgT_frame
open Formalization SkaModel Glue in
#check @Glue.TabGrow.envSof_frame
open Formalization SkaModel Glue in
#check @Glue.TabGrow.sccRun_frame
open Formalization SkaModel Glue in
#check @Glue.TabGrow.hrun
open Formalization SkaModel Glue in
#check @Glue.TabGrow.ordT
open Formalization SkaModel Glue in
#check @Glue.TabGrow.frameTab
open Formalization SkaModel Glue in
#check @Glue.frameGood17
open Formalization SkaModel Glue in
#print axioms Glue.frameGood17
