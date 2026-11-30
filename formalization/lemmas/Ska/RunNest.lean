import lemmas.Ska.PassClosureA

/-!
# The nesting of `+analyze`: `RunHalts` from one run (track F, Gaps 16)

`passLoop_returns_wc` asks that every run of a stack member return
(`RunHalts env memoF Q`).  A run analyses its formula; a direct call to a new
function runs `+analyze`, which pushes it, runs it, and may start the pass
loop of its component, whose runs push further.  The induction is on the
stack (`goodUp_acc`): every nested push grows a good stack with `OkId`
members on top of the stack of its caller, and that growth is well-founded
from `KruskalBT`.

* **`QN env G S`**: the states of the nesting over the base stack `S`: a good
  stack grown on top of `S`, and the invariants the runs keep (`ClInv G`,
  `TInv`, `WInv`).  Runs keep it (`qn_keeps`, from `allS`, `allCl`, `allPT`,
  `run_winv`, `allP2`).
* **`RunLocal`** (named, not proved): a run from a state of `QN S` returns
  when every `+analyze` that its `resolve` starts (`PushOK S`: a miss of the
  graph and of `+recursive-call` at a state of `QN S`, of a good identity)
  returns.  It is `+run`, `fol-loop` and `resolve` with the nested
  `+analyze` as an oracle: their termination (the weight of `fol-loop`,
  `FolWeight.lean`; the `%he` turns, `HeBound.lean`) and their crashes
  (`+hit-test`, `+recursive-call`, `+msg-sock`, a `%void` `less-code`,
  `%mean`, `registerFast`).
* **`MemoHitOK`** (named): `+git:mi` on the persistent memo does not crash at
  a tidy subject that is not `%void` (the first test of `+analyze`).
* **`AnaEntry`** (named): the state at which `+analyze` starts the pass loop
  of a new component (after its push, its run and `+cull`) has `ChainInv`.
* **`analyze_halts_of`**: from the runs at the stacks above `S`, every
  `+analyze` of `PushOK S` returns: a memo hit, or the push, the run, and
  `+pop` or `+cull` and the pass loop (`passLoop_returns_wc` for the nested
  component).
* **`runHalts_nest`**: the mutual induction, once: `RunHalts` at `QN S` for
  every `S`.  **`passLoop_returns_top`**: the pass loop of one component
  returns with no `RunHalts` hypothesis.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## 1. The states of the nesting -/

/-- The states of the nesting over the base stack `S`. -/
def QN (env : Env R) (G : Noun → Prop) (S : List Ident) (st : SkaState M R) : Prop :=
  SG env st ∧ ClInv G st ∧ TInv st ∧ WInv st ∧ ∃ N, st.stk = N ++ S

theorem qn_stats {env : Env R} {G : Noun → Prop} {S : List Ident} (st : SkaState M R) (s : Stats)
    (h : QN env G S st) : QN env G S { st with stats := s } :=
  ⟨h.1, h.2.1.congr rfl rfl rfl rfl, h.2.2.1.congr rfl rfl, h.2.2.2.1.congr rfl rfl rfl, h.2.2.2.2⟩

/-- **Runs keep `QN`.** -/
theorem qn_keeps (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G)
    (hmG : MemoG G memoF) (S : List Ident) :
    ∀ n m o (st : SkaState M R) (F : Entry → Prop) r, CInv memoF st F → QN env G S st →
      Treap.get st.order m = some o → run env memoF n m o st = some r → QN env G S r.2 := by
  intro n m o st F ⟨r1, st2⟩ hc ⟨hsg, hcl, ht, hw, N, hN⟩ ho hr
  have hm : m ∈ st.stk := (hc.s.ord_stk m).mp ⟨o, ho⟩
  obtain ⟨_, _, k2, _⟩ := (allP2 env memoF hmF hmN n n (Nat.le_refl n)).2.2.1 m o st r1 st2 F hc hm ho hr
  obtain ⟨l, el⟩ := k2.1
  exact ⟨(allS env memoF n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s.sg hsg hr,
    (allCl env memoF hG hS hmG n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hcl (hcl.ord_key m o ho) hr,
    (allPT env memoF hmF hmT n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s ht hm hr,
    run_winv env memoF hmF hmT hmI n m o st r1 st2 hc.s ht hw hm hr,
    l ++ N, by rw [el, hN, List.append_assoc]⟩

/-! ## 2. The named facts -/

/-- A state at which `resolve` starts `+analyze` of `id`, over the base `S`. -/
def PushOK (env : Env R) (memoF : Memo M) (G : Noun → Prop) (S : List Ident) (id : Ident)
    (st : SkaState M R) : Prop :=
  (∃ F, CInv memoF st F) ∧ QN env G S st ∧ Treap.get st.g id = none ∧
    recursiveCall env.he env.threshold id st.stk (gCore st.g) = some none ∧
    KeyG G id ∧ WellFormed id.1 ∧ NormSock id.1 ∧ Tidy id.1

/-- **One run returns when its nested `+analyze` calls do** (named, not
proved): `+run`, `fol-loop` and `resolve`, with the `+analyze` of `PushOK S`
as an oracle. -/
def RunLocal (env : Env R) (memoF : Memo M) (G : Noun → Prop) : Prop :=
  ∀ S : List Ident,
    (∀ id (st : SkaState M R), PushOK env memoF G S id st → ∃ n r, analyze env memoF n id st = some r) →
    ∀ m o (st : SkaState M R) (F : Entry → Prop), CInv memoF st F → QN env G S st → m ∈ st.stk →
      Treap.get st.order m = some o → ∃ n r, run env memoF n m o st = some r

/-- **`+git:mi` on the persistent memo does not crash** at a tidy subject
that is not `%void` (named, not proved). -/
def MemoHitOK (memoF : Memo M) : Prop :=
  ∀ id : Ident, Tidy id.1 → id.1 ≠ Sock.void → gitMi memoF id.2 id.1 ≠ none

/-- **The entry of a nested pass loop** (named, not proved): after the push
of `id`, its run with low link its own DFS number, and `+cull`, the state has
`ChainInv` with the old stack below `id`. -/
def AnaEntry (env : Env R) (memoF : Memo M) : Prop :=
  ∀ n k id (st : SkaState M R) (F : Entry → Prop) r st2 st3, CInv memoF st F → TInv st → WInv st →
    WellFormed id.1 → NormSock id.1 → id.1 ≠ Sock.void → Tidy id.1 → Treap.get st.g id = none →
    run env memoF n id st.next (pushSt st id) = some (r, st2) → r.1 = st.next →
    cull k id st2 = some st3 → ChainInv memoF id st.next st.stk st3

/-! ## 3. `+analyze` from the runs above -/

/-- **`+analyze` returns from the runs above its stack**: every `+analyze`
of `PushOK S` returns when the runs at every stack that grows `S` well
(`GoodUp`) do. -/
theorem analyze_halts_of (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) (hmh : MemoHitOK memoF)
    (hent : AnaEntry env memoF) {S : List Ident}
    (ih : ∀ S', GoodUp env.threshold (nounsUpTo As B) (leafList As B) S' S →
      RunHalts env memoF (QN env (NGood As B) S')) :
    ∀ id (st : SkaState M R), PushOK env memoF (NGood As B) S id st →
      ∃ n r, analyze env memoF n id st = some r := by
  intro id st ⟨⟨F, hc⟩, ⟨hsg, hcl, ht, hw, N, hN⟩, hg, hrc, hk, hwf, hnm, htd⟩
  have hnv : id.1 ≠ Sock.void := hk.2.2
  cases hm : gitMi memoF id.2 id.1 with
  | none => exact absurd hm (hmh id htd hnv)
  | some hit =>
  cases hit with
  | some hit =>
    exact ⟨1, _, by rw [analyze_succ]; unfold analyzeStep; rw [hm]⟩
  | none =>
  have hgood : StkGood env.he env.threshold (id :: st.stk) :=
    stkGood_push (gen := genInit 0 st) hc.s.sg hg hrc hsg
  have hS' : GoodUp env.threshold (nounsUpTo As B) (leafList As B) (id :: st.stk) S := by
    refine ⟨by rw [← hhe]; exact hgood, fun i hi => ?_, id :: N, List.cons_ne_nil _ _, by rw [hN]; rfl⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact okId_of_good hk.1 hnv htd hk.2.1
    · have k := hcl.stk_key i hi
      exact okId_of_good k.1 k.2.2 (TInv.stk hc.s ht hi) k.2.1
  have hR := ih _ hS'
  obtain ⟨c1, _⟩ := push_cinv hc hwf hnm hnv hg
  have hid1 : id ∈ (pushSt st id).stk := List.mem_cons_self
  have hidx1 : Treap.get (pushSt st id).order id = some st.next := by simp [pushSt, Treap.get_put]
  have hQ1 : QN env (NGood As B) (id :: st.stk) (pushSt st id) :=
    ⟨hgood, push_C hcl hk st.next, push_tp ht htd st.next, push_w hw htd hnv st.next, [], rfl⟩
  obtain ⟨n1, ⟨r1, st2⟩, hr⟩ := hR.halts id st.next (pushSt st id) F c1 hQ1 hid1 hidx1
  have hQ2 : QN env (NGood As B) (id :: st.stk) st2 := hR.keeps n1 id st.next _ F _ c1 hQ1 hidx1 hr
  obtain ⟨⟨F2, _, c2, _⟩, _, k2, _⟩ :=
    (allP2 env memoF hmF hmN n1 n1 (Nat.le_refl n1)).2.2.1 id st.next (pushSt st id) r1 st2 F c1 hid1 hidx1 hr
  obtain ⟨l, el⟩ := k2.1
  have hid2 : id ∈ st2.stk := by rw [el]; exact List.mem_append_right _ hid1
  obtain ⟨ab, hab⟩ := above_of_mem hid2
  obtain ⟨st3, hcu⟩ := cull_ends (n := cullFuel ab st2 + 1) hab (Nat.lt_succ_self _)
  have hr' : run env memoF n1 id st.next
      { st with next := st.next + 1, order := Treap.put st.order id st.next, stk := id :: st.stk,
                g := Treap.put st.g id FDatum.bunt } = some (r1, st2) := hr
  by_cases hr1 : r1.1 = st.next
  · have hci : ChainInv memoF id st.next st.stk st3 :=
      hent n1 _ id st F r1 st2 st3 hc ht hw hwf hnm hnv htd hg hr hr1 hcu
    have hQ3 : QN env (NGood As B) (id :: st.stk) st3 := by
      obtain ⟨_, hsg3⟩ := cull_s c2.s.sg hQ2.1 hcu
      obtain ⟨_, ab0, _, e3, _⟩ := hci.2.2.2
      exact ⟨hsg3, cull_C hQ2.2.1 hcu, cull_tp hQ2.2.2.1 hcu, cull_winv hQ2.2.2.2.1 hcu, ab0, e3⟩
    obtain ⟨n2, rp, hp⟩ := passLoop_returns_wc hK env hmF hmT hmN hmI hR hhe hmG id st.next st.stk (1, st3)
      hci hQ3 hQ3.1 hQ3.2.1
    obtain ⟨st4, hpop⟩ := popGo_some (id := id) st2.stk st2 hid2
    let K := max n1 (max (cullFuel ab st2 + 1) n2)
    have hrK : run env memoF K id st.next
        { st with next := st.next + 1, order := Treap.put st.order id st.next, stk := id :: st.stk,
                  g := Treap.put st.g id FDatum.bunt } = some (r1, st2) :=
      run_fuel_le env memoF (Nat.le_max_left _ _) id st.next _ _ hr'
    have hcuK : cull K id st2 = some st3 :=
      fuel_chain (f := fun k => cull k id st2) (fun k => cull_fuel k id st2)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ hcu
    have hpK : passLoop env memoF K id st.next 1 st3 = some rp :=
      passLoop_fuel_le env memoF (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) id st.next 1 st3 _ hp
    have hcp : cullPass K (passLoop env memoF K) id st.next st2 = some rp := by
      unfold cullPass; rw [hcuK]; exact hpK
    refine ⟨K + 1, ?_⟩
    rw [analyze_succ]
    unfold analyzeStep
    simp only [hm, hrK, Option.bind_some, hr1, ne_eq, not_true_eq_false, if_false]
    cases hb : r1.2.1
    · simp only [Bool.false_eq_true, if_false, hab, Option.bind_some]
      by_cases hl : ab.length = 1
      · simp only [hl, not_true_eq_false, if_false]
        unfold pop; rw [hpop]; exact ⟨_, rfl⟩
      · simp only [hl, not_false_eq_true, if_true, hcp]; exact ⟨_, rfl⟩
    · simp only [if_true, hcp]; exact ⟨_, rfl⟩
  · refine ⟨n1 + 1, (r1.1, st2), ?_⟩
    rw [analyze_succ]
    unfold analyzeStep
    simp only [hm, hr', Option.bind_some, ne_eq, hr1, not_false_eq_true, if_true]

/-! ## 4. The mutual induction -/

/-- **Every run returns, at every base stack**: the induction on the growth
of a good stack (`goodUp_acc`), with `analyze_halts_of` for the nested
`+analyze` and `RunLocal` for the run itself. -/
theorem runHalts_nest (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF)
    (hloc : RunLocal env memoF (NGood As B)) (hmh : MemoHitOK memoF) (hent : AnaEntry env memoF)
    (S : List Ident) : RunHalts env memoF (QN env (NGood As B) S) := by
  have hacc := goodUp_acc hK env.threshold (nounsUpTo As B) (leafList As B) S
  induction hacc with
  | intro S _ ih =>
    exact ⟨qn_stats, qn_keeps env hmF hmT hmN hmI (subC_nGood As B) (safC_nGood As B) hmG S,
      hloc S (analyze_halts_of hK env hmF hmT hmN hmI hhe hmG hmh hent ih)⟩

/-- **The pass loop of one component returns** from `KruskalBT`, the named
facts `RunLocal`, `MemoHitOK` and `AnaEntry`, the memo invariants, and at
its entry `ChainInv`, a good stack and `ClInv`: `passLoop_returns_wc` with
`RunHalts` from `runHalts_nest` at the empty base. -/
theorem passLoop_returns_top (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF)
    (hloc : RunLocal env memoF (NGood As B)) (hmh : MemoHitOK memoF) (hent : AnaEntry env memoF)
    (id : Ident) (index : Nat) (rest : List Ident) (x : Nat × SkaState M R)
    (hc : ChainInv memoF id index rest x.2) (hsg : SG env x.2) (hx : ClInv (NGood As B) x.2) :
    ∃ n r, passLoop env memoF n id index x.1 x.2 = some r :=
  passLoop_returns_wc hK env hmF hmT hmN hmI
    (runHalts_nest hK env hmF hmT hmN hmI hhe hmG hloc hmh hent []) hhe hmG id index rest x hc
    ⟨hsg, hx, hc.2.1, hc.2.2.1, x.2.stk, (List.append_nil _).symm⟩ hsg hx

end Ana
end SkaModel
end Formalization
