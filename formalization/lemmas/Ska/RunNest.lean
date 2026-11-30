import lemmas.Ska.PassClosureA
import lemmas.Ska.RegsKeep

/-!
# The nesting of `+analyze`: `RunHalts` from one run (track F, Gaps 16)

`passLoop_returns_wc` asks that every run of a stack member return
(`RunHalts env memoF Q`).  A run analyses its formula; a direct call to a new
function runs `+analyze`, which pushes it, runs it, and may start the pass
loop of its component, whose runs push further.  The induction is on the
stack (`goodUp_acc`): every nested push grows a good stack with `OkId`
members on top of the stack of its caller, and that growth is well-founded
from `KruskalBT`.

* **`QN env G RG S`**: the states of the nesting over the base stack `S`: a good
  stack grown on top of `S`, and the invariants the runs keep (`ClInv G`,
  `TInv`, `WInv`).  Runs keep it (`qn_keeps`, from `allS`, `allCl`, `allPT`,
  `run_winv`, `allP2`).
* **`RunLocal`**: a run from a state of `QN S` returns when every
  `+analyze` that its `resolve` starts (`PushOK S`: a miss of the graph and
  of `+recursive-call` at a state of `QN S`, of a good identity) returns.
  Proved (`runLocal_of`) from **`FolLocal`** (named, not proved: `+run` and
  `fol-loop` with `resolve` as an oracle: the weight of `fol-loop`,
  `FolWeight.lean`, and its crashes: a `%void` `less-code`, `%mean`,
  `registerFast`) and **`ResLocal`** (`resolve` with `+analyze` as an
  oracle), which is proved (`resLocal_of`: the `%he` turns cut `heMeasure`,
  `%rec` finds its frame in `order`, and `+git:mi` and `+recursive-call` do
  not crash on tidy socks: `hugeMk_tidy`, `msgSock_tidy`, `hitOK_of` from
  `MemoTP`, which now also records the subject sock of each entry,
  `recOK_of` from `SInv` and `TInv`).
* **`AnaEntry`**, proved (`anaEntry_holds`): the state at which `+analyze`
  starts the pass loop of a new component (after its push, its run and
  `+cull`) has `ChainInv`.
* **`analyze_halts_of`**: from the runs at the stacks above `S`, every
  `+analyze` of `PushOK S` returns: a memo hit, or the push, the run, and
  `+pop` or `+cull` and the pass loop (`passLoop_returns_wc` for the nested
  component).
* **`runHalts_nest`**: the mutual induction, once: `RunHalts` at `QN S` for
  every `S`.  **`passLoop_returns_top`**: the pass loop of one component
  returns with no `RunHalts` hypothesis.  **`skaCallgraph_returns`**:
  `+ska-callgraph` returns on a good root (the `CgHalts` of one root, with the
  memo invariants and the named fact `FolLocal`).
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## 1. The states of the nesting -/

/-- The states of the nesting over the base stack `S`, with registrations in
`RG`. -/
def QN (env : Env R) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) (st : SkaState M R) : Prop :=
  SG env st ∧ ClInv G st ∧ TInv st ∧ WInv st ∧ (∃ N, st.stk = N ++ S) ∧ RG st.regs

theorem qn_stats {env : Env R} {G : Noun → Prop} {RG : R → Prop} {S : List Ident} (st : SkaState M R) (s : Stats)
    (h : QN env G RG S st) : QN env G RG S { st with stats := s } :=
  ⟨h.1, h.2.1.congr rfl rfl rfl rfl, h.2.2.1.congr rfl rfl, h.2.2.2.1.congr rfl rfl rfl, h.2.2.2.2⟩

/-- **Runs keep `QN`.** -/
theorem qn_keeps (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G)
    (hmG : MemoG G memoF) {RG : R → Prop} (hF : FastKeep env RG) (S : List Ident) :
    ∀ n m o (st : SkaState M R) (F : Entry → Prop) r, CInv memoF st F → QN env G RG S st →
      Treap.get st.order m = some o → run env memoF n m o st = some r → QN env G RG S r.2 := by
  intro n m o st F ⟨r1, st2⟩ hc ⟨hsg, hcl, ht, hw, ⟨N, hN⟩, hrg⟩ ho hr
  have hm : m ∈ st.stk := (hc.s.ord_stk m).mp ⟨o, ho⟩
  obtain ⟨_, _, k2, _⟩ := (allP2 env memoF hmF hmN n n (Nat.le_refl n)).2.2.1 m o st r1 st2 F hc hm ho hr
  obtain ⟨l, el⟩ := k2.1
  exact ⟨(allS env memoF n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s.sg hsg hr,
    (allCl env memoF hG hS hmG n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hcl (hcl.ord_key m o ho) hr,
    (allPT env memoF hmF hmT n n (Nat.le_refl n)).2.2.1 m o st r1 st2 hc.s ht hm hr,
    run_winv env memoF hmF hmT hmI n m o st r1 st2 hc.s ht hw hm hr,
    ⟨l ++ N, by rw [el, hN, List.append_assoc]⟩, (allRG env memoF hF n).2.2.2.1 m o st hrg _ hr⟩

/-! ## 2. The named facts -/

/-- A state at which `resolve` starts `+analyze` of `id`, over the base `S`. -/
def PushOK (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) (id : Ident)
    (st : SkaState M R) : Prop :=
  (∃ F, CInv memoF st F) ∧ QN env G RG S st ∧ Treap.get st.g id = none ∧
    recursiveCall env.he env.threshold id st.stk (gCore st.g) = some none ∧
    KeyG G id ∧ WellFormed id.1 ∧ NormSock id.1 ∧ Tidy id.1

/-- **One run returns when its nested `+analyze` calls do**: `+run`,
`fol-loop` and `resolve`, with the `+analyze` of `PushOK S` as an oracle
(`runLocal_of`: from `FolLocal` and `ResLocal`). -/
def RunLocal (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) : Prop :=
  ∀ S : List Ident,
    (∀ id (st : SkaState M R), PushOK env memoF G RG S id st → ∃ n r, analyze env memoF n id st = some r) →
    ∀ m o (st : SkaState M R) (F : Entry → Prop), CInv memoF st F → QN env G RG S st → m ∈ st.stk →
      Treap.get st.order m = some o → ∃ n r, run env memoF n m o st = some r

/-- **`+git:mi` on the memo `m` does not crash** at a tidy subject that is
not `%void`: `+hit-test` of its entries (`hitOK_of`, from `MemoTP`). -/
def HitOK (m : Memo M) : Prop :=
  ∀ f s, Tidy s → s ≠ Sock.void → gitMi m f s ≠ none

/-- **`+recursive-call` does not crash** at a tidy identity off the graph:
`+hit-test` of the frames and `+msg-sock` (`recOK_of`, from `SInv`, `TInv`). -/
def RecOK (env : Env R) (st : SkaState M R) : Prop :=
  ∀ idT : Ident, Tidy idT.1 → idT.1 ≠ Sock.void → Treap.get st.g idT = none →
    recursiveCall env.he env.threshold idT st.stk (gCore st.g) ≠ none

/-- The states of `fol-loop` over the base `S`. -/
def GQ (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) (gen : GenS M R) : Prop :=
  (∃ F, CInv memoF gen.st F) ∧ QN env G RG S gen.st

/-- An identity that `fol-loop` hands to `resolve`. -/
def ResPre (G : Noun → Prop) (i : Ident) : Prop := KeyG G i ∧ WellFormed i.1 ∧ NormSock i.1 ∧ Tidy i.1

/-- **`resolve` returns when its nested `+analyze` does**: the `%he` turns,
the graph, the memo of the poke, `%rec`, and a new function. -/
def ResLocal (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) : Prop :=
  ∀ S : List Ident,
    (∀ id (st : SkaState M R), PushOK env memoF G RG S id st → ∃ n r, analyze env memoF n id st = some r) →
    ∀ orig (gen : GenS M R), GQ env memoF G RG S gen → ResPre G orig → ∃ n r, resolve env memoF n orig orig gen = some r

/-- **A run returns when its `resolve` calls do** (named, not proved): `+run`
and `fol-loop` with `resolve` as an oracle: the termination of `fol-loop`
(its weight and one level of inlining, `FolWeight.lean`) and its crashes (a
`%void` `less-code` of a callee, `%mean`, `registerFast`).  **False as
stated** for a run that meets a `%fast` hint whose clue is known and whose
parent formula is `[0 0]` or `[0 1]`: `+fast-parent` gives that axis and
`+register-fast` takes `(cap axis)`, which crashes on `0` and `1`
(`tools/hoon/fastcap.hoon`, the real compiler crashes; the model's
`registerFast` is the pill's run, so it is `none` there too).  A true form
needs the code analysed to have no such hint. -/
def FolLocal (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) : Prop :=
  ∀ S : List Ident,
    (∀ orig (gen : GenS M R), GQ env memoF G RG S gen → ResPre G orig →
      ∃ n r, resolve env memoF n orig orig gen = some r) →
    ∀ m o (st : SkaState M R) (F : Entry → Prop), CInv memoF st F → QN env G RG S st → m ∈ st.stk →
      Treap.get st.order m = some o → ∃ n r, run env memoF n m o st = some r

/-- **The entry of a nested pass loop** (`anaEntry_holds`): after the push
of `id`, its run with low link its own DFS number, and `+cull`, the state has
`ChainInv` with the old stack below `id`. -/
def AnaEntry (env : Env R) (memoF : Memo M) : Prop :=
  ∀ n k id (st : SkaState M R) (F : Entry → Prop) r st2 st3, CInv memoF st F → TInv st → WInv st →
    WellFormed id.1 → NormSock id.1 → id.1 ≠ Sock.void → Tidy id.1 → Treap.get st.g id = none →
    run env memoF n id st.next (pushSt st id) = some (r, st2) → r.1 = st.next →
    cull k id st2 = some st3 → ChainInv memoF id st.next st.stk st3

theorem runLocal_of {env : Env R} {memoF : Memo M} {G : Noun → Prop} {RG : R → Prop} (hf : FolLocal env memoF G RG)
    (hr : ResLocal env memoF G RG) : RunLocal env memoF G RG :=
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

theorem tidyC_cell {c : Cape} {x y : Noun} (h : TidyC c (Noun.cell x y)) :
    TidyC (Ca.hed c) x ∧ TidyC (Ca.tel c) y ∧ c ≠ Cape.no := by
  cases c with
  | no => exact absurd h (fun e => by cases e)
  | yes => exact ⟨trivial, trivial, by simp⟩
  | cell l r => exact ⟨h.2.1, h.2.2, by simp⟩

/-- **`+huge:so` does not crash on tidy socks.** -/
theorem hugeMk_tidy : ∀ (d1 : Noun) (c1 c2 : Cape) (d2 : Noun), TidyC c1 d1 → TidyC c2 d2 →
    ∃ b, So.hugeMk c1 d1 c2 d2 = some b := by
  intro d1
  induction d1 with
  | atom a =>
    intro c1 c2 d2 h1 _
    unfold So.hugeMk
    by_cases e : c1 = c2 ∧ Noun.atom a = d2
    · rw [if_pos e]; exact ⟨_, rfl⟩
    · rw [if_neg e]
      cases c1 with
      | cell _ _ => exact absurd h1 id
      | no => exact ⟨_, rfl⟩
      | yes => exact ⟨_, rfl⟩
  | cell x y ihx ihy =>
    intro c1 c2 d2 h1 h2
    obtain ⟨hx, hy, hn1⟩ := tidyC_cell h1
    unfold So.hugeMk
    by_cases e : c1 = c2 ∧ Noun.cell x y = d2
    · rw [if_pos e]; exact ⟨_, rfl⟩
    · rw [if_neg e]
      cases d2 with
      | atom b =>
        cases c2 with
        | cell _ _ => exact absurd h2 id
        | no => exact ⟨false, by simp only [hn1, if_false]⟩
        | yes => exact ⟨false, by simp only [hn1, if_false]⟩
      | cell u v =>
        obtain ⟨hu, hv, _⟩ := tidyC_cell h2
        obtain ⟨l, hl⟩ := ihx _ _ _ hx hu
        dsimp only
        rw [hl, Option.bind_some]
        cases l
        · exact ⟨_, rfl⟩
        · exact ihy _ _ _ hy hv

theorem huge_tidy {a b : Sock} (ha : Tidy a) (hb : Tidy b) : ∃ x, So.huge a b = some x := by
  cases a with
  | void => cases b <;> exact ⟨_, rfl⟩
  | mk c1 d1 =>
    cases b with
    | void => exact ⟨_, rfl⟩
    | mk c2 d2 => exact hugeMk_tidy d1 c1 c2 d2 ha hb

/-- **`+hit-test` does not crash** when the entry's code requirement, its
subject sock and the tested sock are tidy. -/
theorem hitTest_tidy {e : Entry} {s : Sock} (hl : Tidy e.d.less) (hs : Tidy s) (hm : Tidy e.more) :
    ∃ x, hitTest e s = some x := by
  unfold hitTest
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

/-- **The loop of `+recursive-call` does not crash** at a tidy identity, over
frames with tidy subject socks and code requirements. -/
theorem recLoop_tidy {he : Sock → Sock → Bool} {heOn : Bool} {g : Sock × Noun → Option Datum}
    {kid : Sock × Noun} (hk : Tidy kid.1) :
    ∀ (stk : List (Sock × Noun)), (∀ i ∈ stk, Tidy i.1 ∧ Tidy (SkaModel.gitG g i).less) →
      ∃ r, recLoop he heOn g kid stk = some r
  | [], _ => ⟨_, rfl⟩
  | i :: stk, h => by
    have ih : ∃ r, recLoop he heOn g kid stk = some r :=
      recLoop_tidy hk stk (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨hi1, hi2⟩ := h i List.mem_cons_self
    unfold recLoop
    split
    · exact ih
    · obtain ⟨x, hx⟩ := hitTest_tidy (e := ⟨i.1, i.2, SkaModel.gitG g i⟩) hi2 hk hi1
      rw [hx]
      cases x with
      | true => exact ⟨_, rfl⟩
      | false =>
        dsimp only
        split
        · obtain ⟨m, hm⟩ := msgSock_tidy hk hi1
          rw [hm]; exact ⟨_, rfl⟩
        · exact ih

/-- **`RecOK` holds** at every state with `SInv` and `TInv`: the frames are
in the graph, whose identities and code requirements are tidy. -/
theorem recOK_of (env : Env R) {st : SkaState M R} (hs : SInv st) (ht : TInv st) : RecOK env st := by
  intro idT htd _ _ h
  obtain ⟨r, hr⟩ := recLoop_tidy (he := env.he)
    (heOn := decide (env.threshold ≤ (st.stk.filter (fun i => i.2 = idT.2)).length))
    (g := gCore st.g) htd st.stk (fun i hi => by
      obtain ⟨d, hd⟩ := hs.mem_g hi
      have hg : gCore st.g i = some d.core := by simp [gCore, hd]
      refine ⟨(ht.mem hd).1, ?_⟩
      simp only [SkaModel.gitG, hg, Option.getD_some]
      exact (ht.mem hd).2.1)
  unfold recursiveCall at h
  rw [hr] at h; cases h

theorem gitLoop_tidy {s : Sock} (hs : Tidy s) : ∀ (l : List (Sock × (Ident × FDatum M))),
    (∀ x ∈ l, Tidy x.2.1.1 ∧ Tidy x.2.2.less) → ∃ r, gitLoop s l = some r
  | [], _ => ⟨_, rfl⟩
  | (k, (i, d)) :: l, h => by
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    obtain ⟨x, hx⟩ := hitTest_tidy (e := ⟨i.1, i.2, d.core⟩) h2 hs h1
    unfold gitLoop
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

/-- **`resolve` returns**: `+git:mi` on the memo of the poke and
`+recursive-call` do not crash (`hitOK_of`, `recOK_of`), and by
induction on `heMeasure` of the identity (a `%he` turn cuts it,
`recursiveCall_he_lt`; the generalized identity is a `ResPre` again by
`+msg-sock` with a stack member), `%rec` finds its frame in `order`, and a new
function is a `PushOK` state for the oracle. -/
theorem resLocal_of (env : Env R) {memoF : Memo M} (hhe : env.he = Compiler.heSock) {G : Noun → Prop}
    {RG : R → Prop} : ResLocal env memoF G RG := by
  intro S hana orig gen ⟨⟨F, hc⟩, hq⟩ hpre
  have hhit := hitOK_of hq.2.2.1.done_tp
  have hrec := recOK_of env hc.s hq.2.2.1
  suffices H : ∀ k (idT : Ident), heMeasure idT.1 < k → ResPre G idT →
      ∃ n r, resolve env memoF n orig idT gen = some r from
    H _ orig (Nat.lt_succ_self _) hpre
  intro k
  induction k with
  | zero => intro idT h; omega
  | succ k ih =>
  intro idT hk ⟨hkg, hwf, hnm, htd⟩
  cases hg : Treap.get gen.st.g idT with
  | some d =>
    cases ho : Treap.get gen.st.order idT with
    | none => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, ho]; rfl⟩
    | some o => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, ho]; rfl⟩
  | none =>
  cases hm : gitMi gen.st.done orig.2 idT.1 with
  | none => exact absurd hm (hhit orig.2 idT.1 htd hkg.2.2)
  | some mm =>
  cases mm with
  | some mm => exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm]; rfl⟩
  | none =>
  cases hr : recursiveCall env.he env.threshold idT gen.st.stk (gCore gen.st.g) with
  | none => exact absurd hr (hrec idT htd hkg.2.2 hg)
  | some c =>
  cases c with
  | none =>
    obtain ⟨n, ⟨low, st'⟩, ha⟩ := hana idT gen.st ⟨⟨F, hc⟩, hq, hg, hr, hkg, hwf, hnm, htd⟩
    exact ⟨n + 1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr, ha, Option.map_some]; rfl⟩
  | some p =>
  obtain ⟨b, i⟩ := p
  cases b with
  | true =>
    rcases recursiveCall_cases hr with ⟨_, hi⟩ | ⟨hb, _⟩
    · obtain ⟨o, ho⟩ := (hc.s.ord_stk i).mpr hi
      exact ⟨1, _, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr, ho, Option.map_some]; rfl⟩
    · cases hb
  | false =>
    have hr' := hr
    rw [hhe] at hr'
    have hlt := (recursiveCall_he_lt hr' (hc.s.not_mem hg)).1
    obtain ⟨j, hj, hji, hie⟩ : ∃ j ∈ gen.st.stk, msgSock idT.1 j.1 = some i.1 ∧ i.2 = idT.2 := by
      rcases recursiveCall_cases hr with ⟨hb, _⟩ | ⟨_, h⟩
      · cases hb
      · exact h
    obtain ⟨d, hd⟩ := hc.s.mem_g hj
    have hpi : ResPre G i :=
      ⟨⟨by rw [hie]; exact hkg.1, sockG_msgSock hkg.2.1 (hq.2.1.stk_key j hj).2.1 hji,
          msgSock_ne_void hkg.2.2 hji⟩,
        wf_msgSock hwf (hc.s.g_wf j d.core (by simp [gCore, hd])).1 hji,
        normSock_msgSock hnm (hc.norm j d hd).1 hji,
        tidy_msgSock htd (TInv.stk hc.s hq.2.2.1 hj) hji⟩
    obtain ⟨n, r, hres⟩ := ih i (by omega) hpi
    exact ⟨n + 1, r, by rw [resolve_succ]; unfold resolveStep; simp only [hg, hm, hr]; exact hres⟩

/-! ## 3. `+analyze` from the runs above -/

/-- **`+analyze` returns from the runs above its stack**: every `+analyze`
of `PushOK S` returns when the runs at every stack that grows `S` well
(`GoodUp`) do. -/
theorem analyze_halts_of (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) {RG : R → Prop} {S : List Ident}
    (ih : ∀ S', GoodUp env.threshold (nounsUpTo As B) (leafList As B) S' S →
      RunHalts env memoF (QN env (NGood As B) RG S')) :
    ∀ id (st : SkaState M R), PushOK env memoF (NGood As B) RG S id st →
      ∃ n r, analyze env memoF n id st = some r := by
  intro id st ⟨⟨F, hc⟩, ⟨hsg, hcl, ht, hw, ⟨N, hN⟩, hrg⟩, hg, hrc, hk, hwf, hnm, htd⟩
  have hnv : id.1 ≠ Sock.void := hk.2.2
  cases hm : gitMi memoF id.2 id.1 with
  | none => exact absurd hm (hitOK_of hmT id.2 id.1 htd hnv)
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
  have hQ1 : QN env (NGood As B) RG (id :: st.stk) (pushSt st id) :=
    ⟨hgood, push_C hcl hk st.next, push_tp ht htd st.next, push_w hw htd hnv st.next, ⟨[], rfl⟩, hrg⟩
  obtain ⟨n1, ⟨r1, st2⟩, hr⟩ := hR.halts id st.next (pushSt st id) F c1 hQ1 hid1 hidx1
  have hQ2 : QN env (NGood As B) RG (id :: st.stk) st2 := hR.keeps n1 id st.next _ F _ c1 hQ1 hidx1 hr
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
      anaEntry_holds env hmF hmT hmN hmI n1 _ id st F r1 st2 st3 hc ht hw hwf hnm hnv htd hg hr hr1 hcu
    have hQ3 : QN env (NGood As B) RG (id :: st.stk) st3 := by
      obtain ⟨_, hsg3⟩ := cull_s c2.s.sg hQ2.1 hcu
      obtain ⟨_, ab0, _, e3, _⟩ := hci.2.2.2
      exact ⟨hsg3, cull_C hQ2.2.1 hcu, cull_tp hQ2.2.2.1 hcu, cull_winv hQ2.2.2.2.1 hcu, ⟨ab0, e3⟩,
        by rw [cull_regs hcu]; exact hQ2.2.2.2.2.2⟩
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
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) {RG : R → Prop} (hF : FastKeep env RG)
    (hloc : RunLocal env memoF (NGood As B) RG)
    (S : List Ident) : RunHalts env memoF (QN env (NGood As B) RG S) := by
  have hacc := goodUp_acc hK env.threshold (nounsUpTo As B) (leafList As B) S
  induction hacc with
  | intro S _ ih =>
    exact ⟨qn_stats, qn_keeps env hmF hmT hmN hmI (subC_nGood As B) (safC_nGood As B) hmG hF S,
      hloc S (analyze_halts_of hK env hmF hmT hmN hmI hhe hmG ih)⟩

/-- **The pass loop of one component returns** from `KruskalBT`, the named
fact `FolLocal`, the memo invariants, and at
its entry `ChainInv`, a good stack and `ClInv`: `passLoop_returns_wc` with
`RunHalts` from `runHalts_nest` at the empty base. -/
theorem passLoop_returns_top (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) {RG : R → Prop} (hF : FastKeep env RG)
    (hfol : FolLocal env memoF (NGood As B) RG) (id : Ident) (index : Nat) (rest : List Ident) (x : Nat × SkaState M R)
    (hc : ChainInv memoF id index rest x.2) (hsg : SG env x.2) (hx : ClInv (NGood As B) x.2) (hrg : RG x.2.regs) :
    ∃ n r, passLoop env memoF n id index x.1 x.2 = some r :=
  passLoop_returns_wc hK env hmF hmT hmN hmI
    (runHalts_nest hK env hmF hmT hmN hmI hhe hmG hF (runLocal_of hfol (resLocal_of env hhe)) [])
    hhe hmG id index rest x hc
    ⟨hsg, hx, hc.2.1, hc.2.2.1, ⟨x.2.stk, (List.append_nil _).symm⟩, hrg⟩ hsg hx

theorem clInv_init {G : Noun → Prop} (reg : R) : ClInv G (SkaState.init reg : SkaState M R) := by
  refine ⟨fun i d h => ?_, fun f ms s e h => ?_, fun i o h => ?_, fun i h => ?_, fun i d h => ?_⟩ <;>
  simp [SkaState.init, gCore, Treap.get_empty] at h

/-- **`+ska-callgraph` returns on a good root** from `KruskalBT`, the memo
invariants and the named fact `FolLocal`: `analyze_halts_of` at the empty
stack, with the runs above it from `runHalts_nest`. -/
theorem skaCallgraph_returns (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) {RG : R → Prop} (hF : FastKeep env RG)
    (hfol : FolLocal env memoF (NGood As B) RG) (root : Ident) (reg : R) (hreg : RG reg)
    (hk : KeyG (NGood As B) root) (hwf : WellFormed root.1) (hnm : NormSock root.1) (htd : Tidy root.1) :
    ∃ n r, skaCallgraph env n root memoF reg = some r := by
  obtain ⟨n, r, h⟩ := analyze_halts_of hK env hmF hmT hmN hmI hhe hmG (S := []) (RG := RG)
    (fun S' _ => runHalts_nest hK env hmF hmT hmN hmI hhe hmG hF
      (runLocal_of hfol (resLocal_of env hhe)) S')
    root (SkaState.init reg)
    ⟨⟨_, CInv.init memoF reg⟩,
      ⟨by simp [SG, SkaState.init, StkGood], clInv_init reg, TInv.init reg, WInv.init reg,
        ⟨[], by simp [SkaState.init]⟩, hreg⟩,
      by simp [SkaState.init, Treap.get_empty], by simp [recursiveCall, recLoop, SkaState.init],
      hk, hwf, hnm, htd⟩
  exact ⟨n, _, by unfold skaCallgraph; rw [h]; rfl⟩

end Ana
end SkaModel
end Formalization
