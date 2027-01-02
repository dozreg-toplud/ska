import proofs.Sound.Analysis.PassClosureArm
import proofs.Sound.Analysis.TidyRet
import proofs.Sound.Analysis.ConvAna

/-!
# The nesting of `+analyze`: `RunHalts` from one run

A run analyses its formula; a direct call to a new function runs `+analyze`, which pushes it, runs it, and may start the
pass loop of its component, whose runs push further.  The induction is on the budget `bud` of `+ev` first, and then on
the stack (`goodUp_acc`).

Why two inductions.  While the budget stands still no call is folded, so every formula and every known part of a subject
is a part of finitely many nouns (`ClInv G`), and a good stack of such identities cannot grow without end, by Kruskal's
theorem.  A fold makes a noun that need not be a part of anything seen before, and it costs one of `bud`, which is
finite.  So where a state has less budget than the induction stands at, the finitely many nouns are chosen anew from that
state (`exists_clInv`), and the induction on the budget answers.

* **`QN env th G b S`**: the states of the nesting over the base stack `S` with at most `b` of budget: a good stack grown
  on top of `S`, `TInv`, `WInv`, `KS`, and `ClInv G` where the budget is `b`.  Runs keep it (`qn_keeps`).
* **`RunLocal`**: a run from a state of `QN S` returns when every `+analyze` that its `resolve` starts (`PushOK S`)
  returns.  From **`FolLocal`** (`+run` and `fol-loop` with `resolve` as an oracle, `FolHalts.lean`) and **`ResLocal`**
  (`resolve` with `+analyze` as an oracle), proved here (`resLocal_of`): a `%he` turn cuts `heMeasure`, `%rec` finds its
  frame in `order`, and `+git:mi` and `+recursive-call` do not crash on tidy socks.
* **`passLoop_returns_wc`**: the pass loop returns from `RunHalts`.  Along a chain of passes the budget is constant from
  some pass on, and the nouns are chosen at that pass.
* **`analyze_halts_of`**: from the runs at the stacks above `S` and the runs with less budget, every `+analyze` of
  `PushOK S` returns.
* **`runHalts_nest`**: the two inductions.

Everything here rests on `StackGuard env th`, which the library has at `th = heStack` (`stackGuard`, `PassStack.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## 0. One bound for the nouns of a state -/

/-- The atoms of a noun. -/
def nounAtoms : Noun → List Nat
  | Noun.atom k => [k]
  | Noun.cell h t => nounAtoms h ++ nounAtoms t

theorem atomsIn_sub {As Bs : List Nat} (h : ∀ a ∈ As, a ∈ Bs) : ∀ n, AtomsIn As n → AtomsIn Bs n
  | Noun.atom _, ha => h _ ha
  | Noun.cell x y, ha => ⟨atomsIn_sub h x ha.1, atomsIn_sub h y ha.2⟩

theorem atomsIn_self : ∀ n, AtomsIn (nounAtoms n) n
  | Noun.atom k => List.mem_singleton_self k
  | Noun.cell x y => ⟨atomsIn_sub (fun _ ha => List.mem_append_left _ ha) x (atomsIn_self x),
      atomsIn_sub (fun _ ha => List.mem_append_right _ ha) y (atomsIn_self y)⟩

theorem nsize_le_sum : ∀ (l : List Noun) (n : Noun), n ∈ l → nsize n ≤ (l.map nsize).sum
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := nsize_le_sum l n h
      simp only [List.map_cons, List.sum_cons]; omega

/-- **Finitely many nouns are good for one bound.** -/
theorem exists_nGood (l : List Noun) : ∃ As B, ∀ n ∈ l, NGood As B n :=
  ⟨l.flatMap nounAtoms, (l.map nsize).sum, fun n hn =>
    ⟨nsize_le_sum l n hn, atomsIn_sub (fun _ ha => List.mem_flatMap.mpr ⟨n, hn, ha⟩) n (atomsIn_self n)⟩⟩

theorem regG_of {G : Noun → Prop} (hG : SubC G) : ∀ (c : Cape) (d : Noun), G d → RegG G c d
  | Cape.yes, _, h => h
  | Cape.no, _, _ => trivial
  | Cape.cell _ _, Noun.atom _, _ => trivial
  | Cape.cell a b, Noun.cell x y, h => ⟨regG_of hG a x (hG x y h).1, regG_of hG b y (hG x y h).2⟩

/-- The data of a sock (`0` for `%void`). -/
def sockData : Sock → Noun
  | Sock.void => A 0
  | Sock.mk _ d => d

theorem sockG_of {G : Noun → Prop} (hG : SubC G) {s : Sock} (h : G (sockData s)) : SockG G s := by
  cases s with
  | void => trivial
  | mk c d => exact regG_of hG c d h

/-- The data of the products of a memo. -/
def memoProds (m : Memo M) : List Noun :=
  (Treap.tap m).flatMap fun p => (Treap.tap p.2).map fun e => sockData e.2.2.prod

theorem memoG_of {As : List Nat} {B : Nat} {m : Memo M} (h : ∀ n ∈ memoProds m, NGood As B n) : MemoG (NGood As B) m :=
  fun f' ms s' e h1 h2 => sockG_of (subC_nGood As B) (h _ (List.mem_flatMap.mpr ⟨(f', ms),
    (Treap.mem_tap _ _ _).mpr h1, List.mem_map.mpr ⟨(s', e), (Treap.mem_tap _ _ _).mpr h2, rfl⟩⟩))

/-- The nouns of a graph: the subjects, the formulas and the products. -/
def graphNouns (g : Callgraph M) : List Noun :=
  (Treap.tap g).flatMap fun p => [sockData p.1.1, p.1.2, sockData p.2.prod]

/-- **The nouns of a state, of the persistent memo and of an identity have one bound.** -/
theorem exists_clInv {memoF : Memo M} {st : SkaState M R} {F : Entry → Prop} (hc : CInv memoF st F) (id : Ident) :
    ∃ As B, ClInv (NGood As B) st ∧ MemoG (NGood As B) memoF ∧ (id.1 ≠ Sock.void → KeyG (NGood As B) id) := by
  obtain ⟨As, B, h⟩ := exists_nGood (sockData id.1 :: id.2 :: (graphNouns st.g ++ memoProds st.done ++ memoProds memoF))
  have hg : ∀ i d, Treap.get st.g i = some d →
      NGood As B (sockData i.1) ∧ NGood As B i.2 ∧ NGood As B (sockData d.prod) := by
    intro i d hi
    have hm : ∀ x ∈ [sockData i.1, i.2, sockData d.prod], x ∈ graphNouns st.g := fun x hx =>
      List.mem_flatMap.mpr ⟨(i, d), (Treap.mem_tap _ _ _).mpr hi, hx⟩
    have hm' : ∀ x ∈ [sockData i.1, i.2, sockData d.prod], NGood As B x := fun x hx =>
      h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (hm x hx)))))
    exact ⟨hm' _ (by simp), hm' _ (by simp), hm' _ (by simp)⟩
  have hk : ∀ i d, Treap.get st.g i = some d → KeyG (NGood As B) i := fun i d hi =>
    ⟨(hg i d hi).2.1, sockG_of (subC_nGood As B) (hg i d hi).1, hc.nv i d hi⟩
  refine ⟨As, B, ⟨fun i d hi => ?_, memoG_of fun n hn => h n (by simp [hn]), fun i o hi => ?_, fun i hi => ?_, hk⟩,
    memoG_of fun n hn => h n (by simp [hn]), fun hv => ⟨h _ (by simp), sockG_of (subC_nGood As B) (h _ (by simp)), hv⟩⟩
  · simp only [gCore, Option.map_eq_some_iff] at hi
    obtain ⟨d', hd, rfl⟩ := hi
    exact sockG_of (subC_nGood As B) (hg i d' hd).2.2
  · obtain ⟨d, hd⟩ := hc.s.ord_g i o hi
    exact hk i d hd
  · obtain ⟨d, hd⟩ := hc.s.mem_g hi
    exact hk i d hd

/-! ## 1. The states of the nesting -/

/-- The states of the nesting over the base stack `S`, with at most `b` of budget. -/
def QN (env : Env R) (th : Nat) (G : Noun → Prop) (b : Nat) (S : List Ident) (st : SkaState M R) : Prop :=
  SG env th st ∧ (st.bud = b → ClInv G st) ∧ TInv st ∧ WInv st ∧ KS env st ∧ st.bud ≤ b ∧ ∃ N, st.stk = N ++ S

theorem qn_stats {env : Env R} {th : Nat} {G : Noun → Prop} {b : Nat} {S : List Ident} (st : SkaState M R) (s : Stats)
    (h : QN env th G b S st) : QN env th G b S { st with stats := s } :=
  ⟨h.1, fun e => (h.2.1 e).congr rfl rfl rfl rfl, h.2.2.1.congr rfl rfl, h.2.2.2.1.congr rfl rfl rfl, h.2.2.2.2⟩

/-- **Runs keep `QN`.** -/
theorem qn_keeps (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G)
    (hmG : MemoG G memoF) (b : Nat) (S : List Ident) :
    ∀ n m o (st : SkaState M R) (F : Entry → Prop) r, CInv memoF st F → QN env th G b S st →
      Treap.get st.order m = some o → run env memoF n m o st = some r → QN env th G b S r.2 := by
  intro n m o st F ⟨r1, st2⟩ hc ⟨hsg, hcl, ht, hw, hks, hb, ⟨N, hN⟩⟩ ho hr
  have hm : m ∈ st.stk := (hc.s.ord_stk m).mp ⟨o, ho⟩
  obtain ⟨_, _, k2, _⟩ := (allP2 env memoF hmF hmN n n (Nat.le_refl n)).2.2.1 m o st r1 st2 F hc hm ho hr
  obtain ⟨l, el⟩ := k2.1
  have hb2 : st2.bud ≤ st.bud := run_bud env memoF n hr
  exact ⟨(allS env hSG memoF n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s.sg hsg hr,
    fun e => by
      have e1 : st.bud = b := by dsimp only at e; omega
      exact (allCl env memoF hG hS hmG n n (Nat.le_refl n)).2.2.1 m o st r1 st2 (hcl e1) ((hcl e1).ord_key m o ho) hr
        (e.trans e1.symm),
    (allPT env memoF hmF hmT n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s ht hm hr,
    run_winv env memoF hmF hmT hmI n m o st r1 st2 hc.s ht hw hm hr,
    (allKS env memoF n).2.2.2.1 m o st trivial hks _ hr, Nat.le_trans hb2 hb,
    ⟨l ++ N, by rw [el, hN, List.append_assoc]⟩⟩

/-! ## 2. The named facts -/

/-- A state at which `resolve` starts `+analyze` of `id`, over the base `S`. -/
def PushOK (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) (S : List Ident) (id : Ident)
    (st : SkaState M R) : Prop :=
  (∃ F, CInv memoF st F) ∧ QN env th G b S st ∧ Treap.get st.g id = none ∧
    StkGood (heTest env.mug env.he) th (id :: st.stk) ∧
    (st.bud = b → KeyG G id) ∧ id.1 ≠ Sock.void ∧ WellFormed id.1 ∧ NormSock id.1 ∧ Tidy id.1

/-- **One run returns when its nested `+analyze` calls do**: `+run`, `fol-loop` and `resolve`, with the `+analyze` of
`PushOK S` as an oracle (`runLocal_of`: from `FolLocal` and `ResLocal`). -/
def RunLocal (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) : Prop :=
  ∀ S : List Ident,
    (∀ id (st : SkaState M R), PushOK env th memoF G b S id st → ∃ n r, analyze env memoF n id st = some r) →
    ∀ m o (st : SkaState M R) (F : Entry → Prop), CInv memoF st F → QN env th G b S st → m ∈ st.stk →
      Treap.get st.order m = some o → ∃ n r, run env memoF n m o st = some r

/-- **`+git:mi` on the memo `m` does not crash** at a tidy subject that is not `%void`: `+hit-test` of its entries
(`hitOK_of`, from `MemoTP`). -/
def HitOK (m : Memo M) : Prop :=
  ∀ f s, Tidy s → s ≠ Sock.void → gitMi m f s ≠ none

/-- The states of `fol-loop` over the base `S`. -/
def GQ (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) (S : List Ident) (gen : GenS M R) : Prop :=
  (∃ F, CInv memoF gen.st F) ∧ QN env th G b S gen.st

/-- An identity at which the `resolve` loop stands in the state `st`: the sock of a call site through `+fold-dark`
(`resolveR`), or a `%he` generalization of it.  Its sock is well formed, normal and tidy. -/
def ResPre (G : Noun → Prop) (b : Nat) (st : SkaState M R) (i : Ident) : Prop :=
  (st.bud = b → KeyG G i) ∧ i.1 ≠ Sock.void ∧ WellFormed i.1 ∧ NormSock i.1 ∧ Tidy i.1

/-- The `resolve` oracle of `FolLocal`: the loop begun with any identity `orig` returns at a `ResPre` identity `idT` of
the same formula.  Nothing else is asked of `orig`: the loop reads its formula for the memo lookup and its sock only to
patch the product of a `%rec` answer, and neither can crash. -/
def ResOracle (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) (S : List Ident) : Prop :=
  ∀ cx kok orig idT (gen : GenS M R), idT.2 = orig.2 → GQ env th memoF G b S gen → ResPre G b gen.st idT →
    ∃ n r, resolve env memoF n cx kok orig idT gen = some r

/-- **`resolve` returns when its nested `+analyze` does**: the `%he` turns, the graph, the memo of the poke, `%rec`, and
a new function. -/
def ResLocal (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) : Prop :=
  ∀ S : List Ident,
    (∀ id (st : SkaState M R), PushOK env th memoF G b S id st → ∃ n r, analyze env memoF n id st = some r) →
    ResOracle env th memoF G b S

/-- **A run returns when its `resolve` calls do**: `+run` and `fol-loop` with `resolve` as an oracle.  Proved in
`FolHalts.lean` (`folLocal_holds`) from `FastOK env` and `EvRet env`.  (The guard `?.  &((gth axis 1) =(3 (cap axis)))`
of `+register-fast` is needed for this: a `%fast` clue with parent `[0 0]` or `[0 1]` would crash without it.) -/
def FolLocal (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) : Prop :=
  ∀ S : List Ident, ResOracle env th memoF G b S →
    ∀ m o (st : SkaState M R) (F : Entry → Prop), CInv memoF st F → QN env th G b S st → m ∈ st.stk →
      Treap.get st.order m = some o → ∃ n r, run env memoF n m o st = some r

/-- **The entry of a nested pass loop** (`anaEntry_holds`): after the push
of `id`, its run with low link its own DFS number, and `+cull`, the state has
`ChainInv` with the old stack below `id`. -/
def AnaEntry (env : Env R) (memoF : Memo M) : Prop :=
  ∀ n k id (st : SkaState M R) (F : Entry → Prop) r st2 st3, CInv memoF st F → TInv st → WInv st →
    WellFormed id.1 → NormSock id.1 → id.1 ≠ Sock.void → Tidy id.1 → Treap.get st.g id = none →
    run env memoF n id st.next (pushSt st id) = some (r, st2) → r.1 = st.next →
    cull k id st2 = some st3 → ChainInv memoF id st.next st.stk st3

theorem runLocal_of {env : Env R} {th : Nat} {memoF : Memo M} {G : Noun → Prop} {b : Nat}
    (hf : FolLocal env th memoF G b) (hr : ResLocal env th memoF G b) : RunLocal env th memoF G b :=
  fun S hana => hf S (hr S hana)

/-- **`AnaEntry` holds**: the facts that `analyzeStep_ok2` and
`cullPass_ok2` derive on the way to the pass loop (push, the run clause of
`allP2`, `cull_ok2`), with `TInv` and `WInv` from `allPT`, `run_winv`,
`cull_tp`, `cull_winv`. -/
theorem anaEntry_holds (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) : AnaEntry env memoF := by
  intro n k id st F r1 st2 st3 hc ht hw hwf hnm hnv htd hg hr hr1 hcu
  have hn : id ∉ st.stk := hc.s.not_mem hg
  obtain ⟨c1, _, k1, fr1, hm1⟩ := push_cinv hc hwf hnm hnv hg
  have hid1 : id ∈ (pushSt st id).stk := List.mem_cons_self
  have hidx1 : Treap.get (pushSt st id).order id = some st.next := by simp [pushSt, Treap.get_put]
  obtain ⟨⟨F2, _, c2, hmo2⟩, _, k2, fr2, hran2, _, _, _, _, hlb2, hpush2, _⟩ :=
    (allP2 env memoF hmF hmN n n (Nat.le_refl n)).2.2.1 id st.next (pushSt st id) r1 st2 F c1 hid1 hidx1 hr
  obtain ⟨l, hst2⟩ := k2.1
  have hidx2 : Treap.get st2.order id = some st.next := by rw [k2.2.1 id hid1]; exact hidx1
  have hrest2 : ∀ m ∈ st.stk, MemOK st2 F2 m st.next := fun m hm => by
    obtain ⟨o, ho⟩ := (hc.s.ord_stk m).mpr hm
    exact hmo2 m st.next (List.mem_cons_of_mem _ hm) (fun e => hn (e ▸ hm)) (hm1 m _ hm (hc.mem m o ho))
  have hcl2 : ∀ x o, Treap.get st2.order x = some o → x ∉ st.stk → 1 ≤ ranOf st2 x ∧ LowB st2 x st.next := by
    intro x o hxo hx
    rw [← hr1]
    by_cases hxi : x = id
    · subst hxi
      exact ⟨by rw [hran2]; omega, hlb2⟩
    · exact hpush2 x o hxo (by simp [pushSt, hxi, hx])
  have keep2 : Keep st.stk (· ∈ st.stk) st st2 :=
    k1.trans (k2.weaken ⟨[id], rfl⟩ (fun j hj => ⟨List.mem_cons_of_mem _ hj, fun e => hn (e ▸ hj)⟩))
  have frame2 : Frame (· ∈ st.stk) st st2 :=
    fr1.trans2 (fr2.weaken (fun j hj => ⟨List.mem_cons_of_mem _ hj, fun e => hn (e ▸ hj)⟩)) (fun j hj => hj)
  have hrb2 : MemoNoCallees memoF → RestBelow st2 st.stk st.next := fun hm =>
    restBelow_keep (st := st) hc.s (hc.clo hm).1 (fun _ _ c _ o ho => hc.ord.1 c o ho) (fun _ h => h)
      (fun m hm' => keep2.2.2 m hm') (fun c hc' => keep2.2.1 c hc') frame2 (fun _ h hn => absurd h hn)
  obtain ⟨c3, _, k3, fr3, hsurv3, -⟩ := cull_ok2 c2 hst2 hidx2 hrest2 hrb2 hcu
  have hrest3 : ∀ m ∈ st.stk, MemOK st3 F2 m st.next := fun m hm =>
    memOK_keepRest c2.ord c2.s hst2 hidx2 k3 fr3.ticks (fun _ h => h) hm (hrest2 m hm)
  obtain ⟨l3, el3⟩ := k3.1
  have hidx3 : Treap.get st3.order id = some st.next := by rw [k3.2.1 id List.mem_cons_self]; exact hidx2
  have hcl3 : ∀ x o, Treap.get st3.order x = some o → x ∉ st.stk → 1 ≤ ranOf st3 x ∧ LowB st3 x st.next := by
    intro x o hxo hx
    obtain ⟨a, b, d⟩ := hsurv3 x (by rw [hxo]; simp)
    obtain ⟨h1, h2⟩ := hcl2 x o (by rw [← d]; exact hxo) hx
    refine ⟨by simp only [ranOf, Treap.gut, b]; exact h1, fun c hce oc hco => ?_⟩
    have hce' : InCallees (calleesOf st2 x) c := by simpa only [calleesOf, gitG, Treap.gut, a] using hce
    obtain ⟨_, _, dc⟩ := hsurv3 c (by rw [hco]; simp)
    exact h2 c hce' oc (by rw [← dc]; exact hco)
  have hrb3 : MemoNoCallees memoF → RestBelow st3 st.stk st.next := fun hm =>
    restBelow_keep c2.s (c2.clo hm).1 (hrb2 hm)
      (fun m hm' => by rw [hst2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm'))
      (fun m hm' => k3.2.2 m (List.mem_cons_of_mem _ hm')) (fun c hc' => k3.2.1 c (List.mem_cons_of_mem _ hc'))
      fr3 (up_of_split c2.ord hst2 hidx2)
  have ht1 := push_tp ht htd st.next
  have ht2 : TInv st2 :=
    (allPT env memoF hmF hmT n n (Nat.le_refl n)).2.2.1 id st.next (pushSt st id) r1 st2 c1.s ht1 hid1 hr
  have hw2 : WInv st2 :=
    run_winv env memoF hmF hmT hmI n id st.next (pushSt st id) r1 st2 c1.s ht1 (push_w hw htd hnv st.next) hid1 hr
  exact ⟨c3.s, cull_tp ht2 hcu, cull_winv hw2 hcu, F2, l3, c3, el3, hidx3, hrest3, hrb3, hcl3⟩

/-! ## The crashes of `+hit-test`, `+msg-sock` and `+recursive-call` on tidy socks -/

/-- **`+hit-test` does not crash** when the entry's code requirement, its
subject sock and the tested sock are tidy. -/
theorem testUnder_tidy (m : Cape) {e : Entry} {s : Sock} (hl : Tidy e.d.less) (hs : Tidy s) (hm : Tidy e.more) :
    ∃ x, testUnder m e s = some x := by
  unfold testUnder
  obtain ⟨h1, e1⟩ := huge_tidy hl hs
  rw [e1, Option.bind_some]
  cases h1
  · exact ⟨_, rfl⟩
  · exact huge_tidy (tidy_app _ hs) (tidy_app _ hm)

/-- **`+msg-sock` does not crash on tidy socks.** -/
theorem msgSock_tidy' : ∀ (k : Nat) (a b : Sock), nsize a.data < k → Tidy a → Tidy b →
    ∃ m, msgSock a b = some m := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk ha hb
  cases a with
  | void => unfold msgSock; split <;> exact ⟨_, rfl⟩
  | mk ca da =>
  cases b with
  | void => unfold msgSock; split <;> exact ⟨_, rfl⟩
  | mk cb db =>
  cases ca with
  | cell ah aT =>
    cases cb with
    | cell bh bT =>
      cases da with
      | atom _ => exact absurd ha id
      | cell ad1 ad2 =>
      cases db with
      | atom _ => exact absurd hb id
      | cell bd1 bd2 =>
        simp only [Sock.data, nsize] at hk
        obtain ⟨h, hh⟩ := ih (Sock.mk ah ad1) (Sock.mk bh bd1) (by simp only [Sock.data]; omega) ha.2.1 hb.2.1
        obtain ⟨t, ht⟩ := ih (Sock.mk aT ad2) (Sock.mk bT bd2) (by simp only [Sock.data]; omega) ha.2.2 hb.2.2
        unfold msgSock
        split
        · exact ⟨_, rfl⟩
        · simp only [hh, ht, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
    | no => unfold msgSock; split <;> exact ⟨_, rfl⟩
    | yes => unfold msgSock; split <;> exact ⟨_, rfl⟩
  | no => cases cb <;> cases da <;> cases db <;> (unfold msgSock; split <;> exact ⟨_, rfl⟩)
  | yes => cases cb <;> cases da <;> cases db <;> (unfold msgSock; split <;> exact ⟨_, rfl⟩)

theorem msgSock_tidy {a b : Sock} (ha : Tidy a) (hb : Tidy b) : ∃ m, msgSock a b = some m :=
  msgSock_tidy' _ a b (Nat.lt_succ_self _) ha hb

/-- **The first loop of `+recursive-call` does not crash** at a tidy identity, over functions with tidy subject socks and
code requirements. -/
theorem recKin_tidy {mug : Noun → Nat} {g : Sock × Noun → Option Datum} {cap : Cape} {kid : Sock × Noun} {kmug : Nat}
    (hk : Tidy kid.1) : ∀ (kin : List (Sock × Noun)), (∀ i ∈ kin, Tidy i.1 ∧ Tidy (SkaModel.gitG g i).less) →
      ∃ r, recKin mug g cap kid kmug kin = some r
  | [], _ => ⟨_, rfl⟩
  | i :: kin, h => by
    have ih : ∃ r, recKin mug g cap kid kmug kin = some r :=
      recKin_tidy hk kin (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨hi1, hi2⟩ := h i List.mem_cons_self
    unfold recKin
    split
    · exact ih
    · obtain ⟨x, hx⟩ := testUnder_tidy _ (e := ⟨i.1, i.2, SkaModel.gitG g i⟩) hi2 hk hi1
      unfold hitTest
      rw [hx]
      cases x with
      | true => exact ⟨_, rfl⟩
      | false => exact ih

/-- The finder that the walk answers with is tidy, where the finders are. -/
theorem heUp_tidy {test : Sock → Sock → Bool} {kith : Ident → Option (Option Ident × Nat)} {kid : Ident}
    (hu : ∀ u k v, kith u = some k → k.1 = some v → Tidy v.1) :
    ∀ {left : Nat} {u : Option Ident} {j : Ident}, (∀ v, u = some v → Tidy v.1) → heUp test kith kid left u = some j →
      Tidy j.1
  | _, none, _, _, h => by simp [heUp] at h
  | 0, some _, _, _, h => by simp [heUp] at h
  | left + 1, some u, j, hv, h => by
    unfold heUp at h
    split at h
    · cases h; exact hv u rfl
    · split at h
      · cases h
      · rename_i k e
        exact heUp_tidy hu (fun v hv => hu u k v e hv) h

/-- **`+recursive-call` does not crash** at a tidy identity, in a state with `SInv` and `TInv`. -/
theorem recursiveCall_tidy (env : Env R) {st : SkaState M R} (hs : SInv st) (ht : TInv st) {idT : Ident}
    (htd : Tidy idT.1) (f : Noun) (cap : Cape) (id : Ident) :
    ∃ r, recursiveCall env.mug env.he env.threshold idT (Treap.gut st.fam f []) (gCore st.g) cap
      (Treap.get (Treap.gut st.kith id Kith.bunt).near f) (kCore st.kith) = some r := by
  obtain ⟨r, hr⟩ := recKin_tidy (mug := env.mug) (g := gCore st.g) (cap := cap) (kmug := maskMug env.mug cap idT.1) htd
    (Treap.gut st.fam f []) (fun i hi => by
      obtain ⟨d, hd⟩ := hs.mem_g (hs.fam_stk f i hi).1
      have hg : gCore st.g i = some d.core := by simp [gCore, hd]
      refine ⟨(ht.mem hd).1, ?_⟩
      simp only [SkaModel.gitG, hg, Option.getD_some]
      exact (ht.mem hd).2.1)
  unfold recursiveCall
  rw [hr, Option.bind_some]
  cases r with
  | some i => exact ⟨_, rfl⟩
  | none =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i u hu
      have htu : Tidy u.1 := by
        unfold hePartner at hu
        split at hu
        · rename_i w hw
          cases hu
          unfold walkKith at hw
          split at hw
          · cases hw
          · split at hw
            · exact heUp_tidy (fun u k v hk hv => by
                simp only [kCore, Option.map_eq_some_iff] at hk
                obtain ⟨k', hk', rfl⟩ := hk
                exact (ht.kith_tp u k' hk').1 v hv) (fun v hv => ht.kith_tp.near id hv) hw
            · cases hw
        · split at hu
          · obtain ⟨d, hd⟩ := hs.mem_g (hs.fam_stk f u (List.mem_of_find?_eq_some hu)).1
            exact (ht.mem hd).1
          · cases hu
      obtain ⟨m, hm⟩ := msgSock_tidy htd htu
      rw [hm]; exact ⟨_, rfl⟩

theorem gitLoop_tidy {s : Sock} (hs : Tidy s) : ∀ (l : List (Sock × (Ident × FDatum M))),
    (∀ x ∈ l, Tidy x.2.1.1 ∧ Tidy x.2.2.less) → ∃ r, gitLoop s l = some r
  | [], _ => ⟨_, rfl⟩
  | (k, (i, d)) :: l, h => by
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    obtain ⟨x, hx⟩ := testUnder_tidy _ (e := ⟨i.1, i.2, d.core⟩) h2 hs h1
    unfold gitLoop memoTest
    rw [hx]
    cases x with
    | true => exact ⟨_, rfl⟩
    | false => exact gitLoop_tidy hs l (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **`HitOK` from `MemoTP`**: the entries' code requirements and subject
socks are tidy. -/
theorem hitOK_of {m : Memo M} (hT : MemoTP m) : HitOK m := by
  intro f s hs _ h
  have hall : ∀ x ∈ Treap.tap (gutMi m f), Tidy x.2.1.1 ∧ Tidy x.2.2.less := by
    intro x hx
    obtain ⟨k, i, d⟩ := x
    have hk : Treap.get (gutMi m f) k = some (i, d) := (Treap.mem_tap _ _ _).mp hx
    have hg' : Treap.get m f = some (gutMi m f) ∨ gutMi m f = Treap.empty := by
      unfold gutMi Treap.gut; cases e : Treap.get m f <;> simp
    rcases hg' with hg' | hg'
    · obtain ⟨a, _, _, b⟩ := hT f _ k _ hg' hk; exact ⟨b, a⟩
    · rw [hg', Treap.get_empty] at hk; cases hk
  obtain ⟨r, hr⟩ := gitLoop_tidy hs _ hall
  unfold gitMi at h; rw [hr] at h; cases h

/-- **`resolve` returns**: `+git:mi` on the memo of the poke and `+recursive-call` do not crash, and by induction on
`heMeasure` of the identity (a `%he` turn cuts it, `recursiveCall_he_lt`; the generalized identity is a `ResPre` again,
from the first sock of `+msg-sock` alone), `%rec` finds its frame in `order`, and a new function is a `PushOK` state for
the oracle. -/
theorem resLocal_of (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M}
    (hhe : env.he = Compiler.heSock) {G : Noun → Prop} {b : Nat} : ResLocal env th memoF G b := by
  intro S hana cx kok orig idT0 gen hf0 ⟨⟨F, hc⟩, hq⟩ hpre
  have hhit := hitOK_of hq.2.2.1.done_tp
  suffices H : ∀ k (idT : Ident), heMeasure idT.1 < k → idT.2 = orig.2 → ResPre G b gen.st idT →
      ∃ n r, resolve env memoF n cx kok orig idT gen = some r from
    H _ idT0 (Nat.lt_succ_self _) hf0 hpre
  intro k
  induction k with
  | zero => intro idT h; omega
  | succ k ih =>
  intro idT hk hf ⟨hkg, hnv, hwf, hnm, htd⟩
  cases hg : Treap.get gen.st.g idT with
  | some d =>
    cases ho : Treap.get gen.st.order idT with
    | none => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, ho]; rfl⟩
    | some o => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, ho]; rfl⟩
  | none =>
  cases hm : gitMi gen.st.done orig.2 idT.1 with
  | none => exact absurd hm (hhit orig.2 idT.1 htd hnv)
  | some mm =>
  cases mm with
  | some mm => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm]; rfl⟩
  | none =>
  obtain ⟨c, hr⟩ := recursiveCall_tidy env hc.s hq.2.2.1 htd orig.2 (Treap.gut gen.st.caps orig.2 Cape.no) cx.id
  cases c with
  | none =>
    have hgood : StkGood (heTest env.mug env.he) th (idT :: gen.st.stk) :=
      stkGood_push hSG hc.s.sg hq.1.2 hg (by rw [hf]; exact hr) hq.1.1
    obtain ⟨n, ⟨low, st'⟩, ha⟩ := hana idT (findNew gen.st cx.id orig.2 idT kok)
      ⟨⟨F, hc.congr rfl rfl rfl rfl rfl rfl rfl⟩,
        ⟨hq.1, fun e => (hq.2.1 e).congr rfl rfl rfl rfl, hq.2.2.1.find cx.id orig.2 htd kok,
          hq.2.2.2.1.congr rfl rfl rfl, ⟨hq.2.2.2.2.1.1.find cx.id hf kok, hq.2.2.2.2.1.2⟩, hq.2.2.2.2.2⟩,
        hg, hgood, hkg, hnv, hwf, hnm, htd⟩
    exact ⟨n + 1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr, ha, Option.map_some]; rfl⟩
  | some p =>
  obtain ⟨t, i⟩ := p
  cases t with
  | true =>
    rcases recursiveCall_cases hr with ⟨_, hi, _⟩ | ⟨hb, _⟩
    · obtain ⟨o, ho⟩ := (hc.s.ord_stk i).mpr (hc.s.fam_stk _ i hi).1
      exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr, ho, Option.map_some]; rfl⟩
    · cases hb
  | false =>
    have hr' := hr
    rw [hhe] at hr'
    obtain ⟨hlt, hie⟩ := recursiveCall_he_lt hr' hq.2.2.2.2.1.1.upFol
      (fun v hv => (hq.2.2.2.2.1.1.near cx.id hv).trans hf.symm)
      (fun i hi => by
        obtain ⟨his, hif⟩ := hc.s.fam_stk _ i hi
        obtain ⟨d, hd⟩ := hc.s.mem_g his
        exact ⟨fun e => (by rw [e, hg] at hd; cases hd), hif.trans hf.symm⟩)
    obtain ⟨j, hji⟩ : ∃ j : Ident, msgSock idT.1 j.1 = some i.1 := by
      rcases recursiveCall_cases hr with ⟨hb, _⟩ | ⟨_, j, _, _, h, _⟩
      · cases hb
      · exact ⟨j, h⟩
    have hpi : ResPre G b gen.st i :=
      ⟨fun e => ⟨by rw [hie]; exact (hkg e).1, sockG_msgSock_left hnv (hkg e).2.1 hji, msgSock_ne_void hnv hji⟩,
        msgSock_ne_void hnv hji, wf_msgSock_left hnv hwf hji, normSock_msgSock_left hnv hnm hji,
        tidy_msgSock_left hnv htd hji⟩
    obtain ⟨n, r, hres⟩ := ih i (by omega) (hie.trans hf) hpi
    exact ⟨n + 1, r, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr]; exact hres⟩

/-! ## 3. The pass loop -/

/-- A sequence of numbers that does not grow is constant from some place on. -/
theorem nat_stable {f : Nat → Nat} (h : ∀ k, f (k + 1) ≤ f k) : ∃ K, ∀ k, f (K + k) = f K := by
  suffices H : ∀ b K, f K ≤ b → ∃ K', ∀ k, f (K' + k) = f K' from H (f 0) 0 (Nat.le_refl _)
  have mono : ∀ K k, f (K + k) ≤ f K := by
    intro K k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (h (K + k)) ih
  intro b
  induction b with
  | zero => intro K hb; exact ⟨K, fun k => by have := mono K k; omega⟩
  | succ b ih =>
    intro K hb
    by_cases hc : ∀ k, f (K + k) = f K
    · exact ⟨K, hc⟩
    · obtain ⟨k, hk⟩ := Classical.not_forall.mp hc
      exact ih (K + k) (by have := mono K k; omega)

/-- **The pass loop of one component returns** from `KruskalBT`, `RunHalts` and a good stack at its entry.  Along a chain
of passes the budget is constant from some pass `K` on.  The nouns of the state at `K` are finitely many, and the passes
after it keep `ClInv` for them, so the stacks after `K` have `OkId` members and are bounded; the stacks before `K` are
parts of the one at `K`. -/
theorem passLoop_returns_wc (hK : KruskalBT) (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M}
    (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {Q : SkaState M R → Prop}
    (hrun : RunHalts env memoF Q) (hhe : env.he = Compiler.heSock) (id : Ident) (index : Nat) (rest : List Ident)
    (x : Nat × SkaState M R) (hc : ChainInv memoF id index rest x.2) (hQ : Q x.2) (hsg : SG env th x.2) :
    ∃ n r, passLoop env memoF n id index x.1 x.2 = some r := by
  refine passLoop_returns_runs env hmF hmT hmN hmI hrun id index rest x hc hQ (fun f hf => ?_)
  have hci : ∀ k, ChainInv memoF id index rest (f k).2 := fun k => passReachQ_inv env hmF hmT hmN hmI (hf k).1 hc
  have hsgk : ∀ k, SG env th (f k).2 := by
    intro k
    have key : ∀ y, PassReachQ env memoF id index x y → SG env th y.2 := by
      intro y hy
      induction hy with
      | refl => exact hsg
      | step hr hp ih => exact passGoOn_s env hSG memoF (passReachQ_inv env hmF hmT hmN hmI hr hc).1.sg ih hp
    exact key _ (hf k).1
  have hgrow : ∀ k, ∃ N, (f (k + 1)).2.stk = N ++ (f k).2.stk := by
    intro k
    obtain ⟨m, _, hp⟩ := (hf k).2
    obtain ⟨N, e, _⟩ := (passGoOn_gg env memoF (hci k).1.sg hp).2.2
    exact ⟨N, e⟩
  obtain ⟨K, hKb⟩ := nat_stable (f := fun k => (f k).2.bud) fun k => by
    obtain ⟨m, _, hp⟩ := (hf k).2
    exact passGoOn_bud env memoF hp
  obtain ⟨F, _, hcK, _⟩ := (hci K).2.2.2
  obtain ⟨As, B, hclK, hmG, _⟩ := exists_clInv hcK id
  have hcl : ∀ k, ClInv (NGood As B) (f (K + k)).2 := by
    intro k
    induction k with
    | zero => exact hclK
    | succ k ih =>
      obtain ⟨m, _, hp⟩ := (hf (K + k)).2
      exact passGoOn_C env memoF (subC_nGood As B) (safC_nGood As B) hmG ih hp ((hKb (k + 1)).trans (hKb k).symm)
  obtain ⟨I, hI⟩ := stack_fin hK env.mug th (nounsUpTo As B) (leafList As B) (S := fun k => (f (K + k)).2.stk)
    (fun k => by have := (hsgk (K + k)).1; rw [hhe] at this; exact this)
    (fun k i hi => by
      obtain ⟨k1, k2, k3⟩ := (hcl k).stk_key i hi
      exact okId_of_good k1 k3 (TInv.stk (hci (K + k)).1 (hci (K + k)).2.1 hi) k2)
    (fun k => hgrow (K + k))
  refine ⟨I.length, fun k => ?_⟩
  obtain ⟨A, hA⟩ := suffix_chain (S := fun k => (f k).2.stk) hgrow (Nat.le_add_left k K)
  refine (hci k).1.nodup.length_le_of_subset fun i hi => hI k i ?_
  show i ∈ (f (K + k)).2.stk
  have hA' : (f (K + k)).2.stk = A ++ (f k).2.stk := hA
  rw [hA']; exact List.mem_append_right _ hi

/-! ## 4. `+analyze` from the runs above -/

/-- **`+analyze` returns from the runs above its stack**, at the budget `b`: every `+analyze` of `PushOK S` returns when
the runs at every stack that grows `S` well (`GoodUp`) do. -/
theorem analyze_halts_eq (hK : KruskalBT) (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M}
    (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF)
    (hhe : env.he = Compiler.heSock) {As : List Nat} {B b : Nat} {S : List Ident}
    (ih : ∀ S', GoodUp env.mug th (nounsUpTo As B) (leafList As B) S' S →
      RunHalts env memoF (QN env th (NGood As B) b S')) :
    ∀ id (st : SkaState M R), st.bud = b → PushOK env th memoF (NGood As B) b S id st →
      ∃ n r, analyze env memoF n id st = some r := by
  intro id st hb ⟨⟨F, hc⟩, ⟨hsg, hcl, ht, hw, hks, hbl, ⟨N, hN⟩⟩, hg, hgood, hk, hnv, hwf, hnm, htd⟩
  have hk := hk hb
  have hcl := hcl hb
  cases hm : gitMi memoF id.2 id.1 with
  | none => exact absurd hm (hitOK_of hmT id.2 id.1 htd hnv)
  | some hit =>
  cases hit with
  | some hit =>
    exact ⟨1, _, by rw [analyze_succ]; unfold analyzeStep; rw [hm]⟩
  | none =>
  have hS' : GoodUp env.mug th (nounsUpTo As B) (leafList As B) (id :: st.stk) S := by
    refine ⟨by rw [← hhe]; exact hgood, fun i hi => ?_, id :: N, List.cons_ne_nil _ _, by rw [hN]; rfl⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact okId_of_good hk.1 hnv htd hk.2.1
    · have k := hcl.stk_key i hi
      exact okId_of_good k.1 k.2.2 (TInv.stk hc.s ht hi) k.2.1
  have hR := ih _ hS'
  obtain ⟨c1, _⟩ := push_cinv hc hwf hnm hnv hg
  have hid1 : id ∈ (pushSt st id).stk := List.mem_cons_self
  have hidx1 : Treap.get (pushSt st id).order id = some st.next := by simp [pushSt, Treap.get_put]
  have hQ1 : QN env th (NGood As B) b (id :: st.stk) (pushSt st id) :=
    ⟨⟨hgood, FamOK.push hsg.2 id⟩, fun _ => push_C hcl hk st.next, push_tp ht htd st.next, push_w hw htd hnv st.next,
      hks, hbl, ⟨[], rfl⟩⟩
  obtain ⟨n1, ⟨r1, st2⟩, hr⟩ := hR.halts id st.next (pushSt st id) F c1 hQ1 hid1 hidx1
  have hQ2 : QN env th (NGood As B) b (id :: st.stk) st2 := hR.keeps n1 id st.next _ F _ c1 hQ1 hidx1 hr
  obtain ⟨⟨F2, _, c2, _⟩, _, k2, _⟩ :=
    (allP2 env memoF hmF hmN n1 n1 (Nat.le_refl n1)).2.2.1 id st.next (pushSt st id) r1 st2 F c1 hid1 hidx1 hr
  obtain ⟨l, el⟩ := k2.1
  have hid2 : id ∈ st2.stk := by rw [el]; exact List.mem_append_right _ hid1
  obtain ⟨ab, hab⟩ := above_of_mem hid2
  obtain ⟨st3, hcu⟩ := cull_ends (n := cullFuel ab st2 + 1) hab (Nat.lt_succ_self _)
  have hr' : run env memoF n1 id st.next
      { st with next := st.next + 1, order := Treap.put st.order id st.next, stk := id :: st.stk, fam := famPush st.fam id,
                g := Treap.put st.g id FDatum.bunt } = some (r1, st2) := hr
  by_cases hr1 : r1.1 = st.next
  · have hci : ChainInv memoF id st.next st.stk st3 :=
      anaEntry_holds env hmF hmT hmN hmI n1 _ id st F r1 st2 st3 hc ht hw hwf hnm hnv htd hg hr hr1 hcu
    have hQ3 : QN env th (NGood As B) b (id :: st.stk) st3 := by
      obtain ⟨_, hsg3⟩ := cull_s c2.s.sg hQ2.1 hcu
      obtain ⟨_, ab0, _, e3, _⟩ := hci.2.2.2
      exact ⟨hsg3, fun e => cull_C (hQ2.2.1 ((cull_rest hcu).1.symm.trans e)) hcu, cull_tp hQ2.2.2.1 hcu,
        cull_winv hQ2.2.2.2.1 hcu, (armsKeep_ks env).cull _ _ _ _ hQ2.2.2.2.2.1 hcu,
        by rw [(cull_rest hcu).1]; exact hQ2.2.2.2.2.2.1, ⟨ab0, e3⟩⟩
    obtain ⟨n2, rp, hp⟩ := passLoop_returns_wc hK env hSG hmF hmT hmN hmI hR hhe id st.next st.stk (1, st3)
      hci hQ3 hQ3.1
    obtain ⟨st4, hpop⟩ := popGo_some (id := id) st2.stk st2 hid2
    let K := max n1 (max (cullFuel ab st2 + 1) n2)
    have hrK : run env memoF K id st.next
        { st with next := st.next + 1, order := Treap.put st.order id st.next, stk := id :: st.stk, fam := famPush st.fam id,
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
    simp only [hm, hrK, Option.bind_some, hr1, ne_eq, not_true_eq_false, ite_false]
    cases hb : r1.2.1
    · simp only [Bool.false_eq_true, ite_false, hab, Option.bind_some]
      by_cases hl : ab.length = 1
      · simp only [hl, not_true_eq_false, ite_false]
        unfold pop; rw [hpop]; exact ⟨_, rfl⟩
      · simp only [hl, not_false_eq_true, ite_true, hcp]; exact ⟨_, rfl⟩
    · simp only [ite_true, hcp]; exact ⟨_, rfl⟩
  · refine ⟨n1 + 1, (r1.1, st2), ?_⟩
    rw [analyze_succ]
    unfold analyzeStep
    simp only [hm, hr', Option.bind_some, ne_eq, hr1, not_false_eq_true, ite_true]

/-- **`+analyze` returns** from the runs above its stack at the budget `b` and every run with less budget. -/
theorem analyze_halts_of (hK : KruskalBT) (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M}
    (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF)
    (hhe : env.he = Compiler.heSock) {As : List Nat} {B b : Nat} {S : List Ident}
    (hlow : ∀ b' < b, ∀ As B, MemoG (NGood As B) memoF → ∀ S, RunHalts env memoF (QN env th (NGood As B) b' S))
    (ih : ∀ S', GoodUp env.mug th (nounsUpTo As B) (leafList As B) S' S →
      RunHalts env memoF (QN env th (NGood As B) b S')) :
    ∀ id (st : SkaState M R), PushOK env th memoF (NGood As B) b S id st →
      ∃ n r, analyze env memoF n id st = some r := by
  intro id st h
  by_cases hb : st.bud = b
  · exact analyze_halts_eq hK env hSG hmF hmT hmN hmI hhe ih id st hb h
  · obtain ⟨⟨F, hc⟩, ⟨hsg, _, ht, hw, hks, hbl, _⟩, hg, hgood, _, hnv, hrest⟩ := h
    obtain ⟨As', B', hcl, hmG, hk⟩ := exists_clInv hc id
    exact analyze_halts_eq hK env hSG hmF hmT hmN hmI hhe (As := As') (B := B') (b := st.bud) (S := st.stk)
      (fun S' _ => hlow st.bud (by omega) As' B' hmG S') id st rfl
      ⟨⟨F, hc⟩, ⟨hsg, fun _ => hcl, ht, hw, hks, Nat.le_refl _, [], rfl⟩, hg, hgood, fun _ => hk hnv, hnv, hrest⟩

/-! ## 5. The two inductions -/

/-- **Every run returns, at every budget and every base stack**: the induction on the budget, and inside it on the growth
of a good stack (`goodUp_acc`), with `analyze_halts_of` for the nested `+analyze` and `RunLocal` for the run itself. -/
theorem runHalts_nest (hK : KruskalBT) (env : Env R) {th : Nat} (hSG : StackGuard env th) {memoF : Memo M}
    (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF)
    (hhe : env.he = Compiler.heSock)
    (hloc : ∀ As B b, MemoG (NGood As B) memoF → RunLocal env th memoF (NGood As B) b) :
    ∀ b As B, MemoG (NGood As B) memoF → ∀ S, RunHalts env memoF (QN env th (NGood As B) b S) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b hlow =>
    intro As B hmG S
    have hacc := goodUp_acc hK env.mug th (nounsUpTo As B) (leafList As B) S
    induction hacc with
    | intro S _ ih =>
      exact ⟨qn_stats, qn_keeps env hSG hmF hmT hmN hmI (subC_nGood As B) (safC_nGood As B) hmG b S,
        hloc As B b hmG S (analyze_halts_of hK env hSG hmF hmT hmN hmI hhe hlow ih)⟩

end Ana
end SkaModel
end Formalization
