import proofs.Sound.Analysis.RunNest
import proofs.Sound.Analysis.FolWeight
import proofs.Sound.Analysis.KnowMeets

/-!
# `FolLocal`: `+run` and `fol-loop` return, with `resolve` as an oracle

`folLocal_holds`: a run from a state of the nesting (`QN`) returns when every
`resolve` that its `fol-loop` starts at a state of `GQ` on a `ResPre`
identity returns.  What is asked of the rest of the compiler is
that `+register-fast` returns on loosely tidy socks at every value of the registrations (`FastOK`), and that `+eval:ev`
returns at the calls of the analysis, with registrations that are loosely tidy (`EvRet`).

* **`Ev f`**: the fuelled `f` is defined from some fuel on, with one value.
  Every bind of `fol-loop` composes (`ev_bind`); fuel monotonicity
  (`folLoop_fuel_le`, `resolveR_fuel_le`) turns a return at one fuel into `Ev`.
* **The budget.**  Good regions are asked only where the budget of `+ev` is still `b`: a fold makes a noun of its own.
  Every statement here is an implication from `gs.st.bud = b`, and since the budget does not grow, the premise at a later
  state gives the premise at every state before it.
* **`FolSafe`** (`folLoop_safe`): a returning `fol-loop` keeps `GQ` and gives
  a product with `AnnoOK` (well formed, loosely tidy, good regions): the bridge
  of `PassTidyWrites.lean` over `GQB` (`CInv`, `SG`, `TInv`, `WInv`, the stack;
  its `resolve` from `allP2`, `allS`, `allPT`, `allPW`), the bridge of
  `PassClosureFolLoop.lean` for `ClInv`.  A
  product is loosely tidy and need not be normal: the product of a cons of two
  unknown nouns is `[[| |] 0 0]`.  The lookup of a call (`resolveR`) folds the
  sock of the site with `+fold-dark` before the `resolve` loop, so the loop
  stands at a normal and tidy identity (`foldDark_norm`, `foldDark_tidy`).
* The crashes of `fol-loop` do not happen: `+pull:so` and `+darn:so` only crash
  at axis `0`, which `fol-loop` never asks; the answer of `resolve` has a code
  requirement that is not `%void` (`resolve_less`: `CInv.dat`, and a memo hit at
  a subject that is not `%void`); the `%mean` arm on a known battery is a call
  that always ends in a `%2` with an answer (`twoSlot_n2`), because
  `bare-call` is only ever set on `[0 1]`, `[1 x]` and `[2 [0 1] [1 x]]`
  (`CallOK`); `+register-fast` returns (`FastOK`).
* **Termination**: by `folW`, with one level of inlining: `folStep_ev` is one
  level from its calls; `folTot_noInl` the calls that never inline
  (`NoInl`), by induction on `folW`; `folTot_all` every call, by induction on
  `folW` with the inlined calls from `folTot_noInl`.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type} {cx : RunCtx} {th b : Nat}

/-! ## 1. Defined from some fuel on -/

/-- The fuelled `f` is defined from some fuel on, with one value. -/
def Ev {α : Type} (f : Nat → Option α) : Prop := ∃ a N, ∀ n, N ≤ n → f n = some a

theorem ev_some {α : Type} (a : α) : Ev (fun _ => some a) := ⟨a, 0, fun _ _ => rfl⟩

theorem ev_bind {α β : Type} {f : Nat → Option α} {g : Nat → α → Option β} {a : α} {N : Nat}
    (hf : ∀ n, N ≤ n → f n = some a) (hg : Ev (fun n => g n a)) : Ev (fun n => (f n).bind (g n)) := by
  obtain ⟨b, K, hK⟩ := hg
  refine ⟨b, max N K, fun n hn => ?_⟩
  show (f n).bind (g n) = some b
  rw [hf n (by omega), Option.bind_some]; exact hK n (by omega)

theorem ev_shift {α : Type} {f : Nat → Option α} (h : Ev (fun n => f (n + 1))) : Ev f := by
  obtain ⟨a, N, hN⟩ := h
  refine ⟨a, N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact hN k (by omega)

/-! ## 2. What the calls carry -/

/-- The annotations the termination proof carries: well formed, loosely tidy
with a normal map (`QAT`), with good regions where the budget is `b`. -/
def AnnoOK (G : Noun → Prop) (b : Nat) (gs : GenS M R) (a : Anno) : Prop := QAT a ∧ (gs.st.bud = b → AnnoG G a)

/-- An annotation stays good at a later state, whose budget is not higher. -/
theorem AnnoOK.up {G : Noun → Prop} {g g' : GenS M R} {a : Anno} (h : AnnoOK G b g a) (s : g'.st.bud = b → g.st.bud = b) :
    AnnoOK G b g' a := ⟨h.1, fun e => h.2 (s e)⟩

/-- `bare-call` is set only on `[0 1]`, `[1 x]` and `[2 [0 1] [1 x]]`. -/
def CallOK (fol : Noun) (bc : Bool) : Prop :=
  bc = true → fol = slot 1 ∨ (∃ x, fol = quote x) ∨ ∃ x, fol = n3 (A 2) (slot 1) (quote x)

theorem callOK_false (fol : Noun) : CallOK fol false := fun h => by cases h

/-- **`+eval:ev` returns** at the calls that the analysis makes, and what it hands to `+register-fast` is loosely
tidy. -/
def EvRet (env : Env R) : Prop :=
  ∀ c : EvCall R, c.sta = false → c.fuel = env.eva → c.fuel ≠ 0 → TidyLoose c.suk →
    ∃ e, env.ev c = some e ∧ ∀ rid fas, e.red = some (rid, fas) → ∀ x ∈ fas, TidyLoose x.1 ∧ TidyLoose x.2

/-- A returning `fol-loop` keeps `GQ` and gives a product with `AnnoOK`. -/
def FolSafe (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) (S : List Ident) (cx : RunCtx) : Prop :=
  ∀ n fol sub seat mk bc df (gs : GenS M R) out gs', GQ env th memoF G b S gs → AnnoOK G b gs sub →
    (gs.st.bud = b → FormG G fol) → folLoop env memoF n cx fol sub seat mk bc df gs = some (out, gs') →
    GQ env th memoF G b S gs' ∧ AnnoOK G b gs' out.prod ∧ (gs'.st.bud = b → gs.st.bud = b)

/-! ## 3. `FolSafe` from the bridges -/

/-- The part of `GQ` the bridge of `PassTidyWrites.lean` carries. -/
def GQB (env : Env R) (th : Nat) (memoF : Memo M) (S : List Ident) (gs : GenS M R) : Prop :=
  (∃ F, CInv memoF gs.st F) ∧ SG env th gs.st ∧ TInv gs.st ∧ WInv gs.st ∧ ∃ N, gs.st.stk = N ++ S

theorem gqb_stable (env : Env R) (th : Nat) (memoF : Memo M) (S : List Ident) :
    LocalStable (GQB (M := M) env th memoF S) := by
  intro gs gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ _ _ e3 e4 e5 e6 e7 _ e9 e10 e11 e12
  exact ⟨⟨F, hc.congr e3 e4 e5 e6 e7 e9 e10 e11⟩, hsg.congr e6 e11, ht.congr e3 e4 e12, hw.congr e3 e4 e6, N,
    by rw [e6]; exact hN⟩

/-- The lookup of a call keeps `GQB` and answers in `PWN`, at a site sock that
is well formed, loosely tidy and not `%void`: each bridge is asked at the
lookup (`resP2_resolveR`, `resPTop_resolveR`, `resPWTop_resolveR`), which
folds the site sock. -/
theorem resOKW (env : Env R) (hSG : StackGuard env th) (memoF : Memo M) (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF)
    (hmI : MemoNI memoF) (S : List Ident) (k : Nat) (cx : RunCtx) (kok : Cape) :
    ResOKQ QSW PWN (GQB env th memoF S) (resolveR env memoF k cx kok) := by
  intro idT gs r gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ ⟨⟨⟨hwf, htd⟩, _⟩, hv⟩ e
  obtain ⟨⟨F', _, c'⟩, _, keep, _, hgen, _, _, _, _, _, hans⟩ :=
    resP2_resolveR (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 cx kok idT gs r gs' F hc hwf hv e
  have hsg' : SG env th gs'.st :=
    resS_resolveR (allS env hSG memoF k k (Nat.le_refl k)).1 cx kok idT gs r gs' hc.s.sg hsg e
  obtain ⟨ht', htp⟩ :=
    resPTop_resolveR (allPT env memoF hmF hmT k k (Nat.le_refl k)).1 cx kok idT gs r gs' hc.s ht hwf htd hv e
  obtain ⟨hw', hni⟩ :=
    resPWTop_resolveR (allPW env memoF hmF hmT hmI k k (Nat.le_refl k)).1 cx kok idT gs r gs' hc.s ht hw hwf htd hv e
  obtain ⟨l, el⟩ := keep.1
  exact ⟨⟨⟨fun _ => AnsW.wf (fun e he => ⟨he.2.1, he.2.2.1⟩) hans hwf, fun _ => htp⟩, hni⟩,
    ⟨⟨F', c'⟩, hsg', ht', hw', l ++ N, by rw [el, hN, List.append_assoc]⟩, hgen⟩

/-- The lookup of a call keeps the closure invariant where the budget stands still. -/
theorem resGG_of (env : Env R) {memoF : Memo M} {G : Noun → Prop} (hG : SubC G) (hS : SafC G) (hmG : MemoG G memoF)
    (k : Nat) (cx : RunCtx) (kok : Cape) :
    ResGG G (fun gs : GenS M R => ClInv G gs.st) (resolveR env memoF k cx kok) := by
  intro idT gs r gs' hi hf' hs' hv e' hb
  simp only [resolveR, Option.bind_eq_some_iff] at e'
  obtain ⟨s, hs, e'⟩ := e'
  exact (allCl env memoF hG hS hmG k k (Nat.le_refl k)).1 cx kok idT (s, idT.2) gs r gs' hs' hi
    ⟨hf', sockG_foldDark hs' hs, foldDark_ne_void hv hs⟩ e' hb

/-- **`FolSafe` holds**, from the memo invariants. -/
theorem folLoop_safe (env : Env R) (hSG : StackGuard env th) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G) (hmG : MemoG G memoF)
    (S : List Ident) : FolSafe env th memoF G b S cx := by
  intro n fol sub seat mk bc df gs out gs' ⟨hc, hsg, hcl, ht, hw, hks, hbl, hstk⟩ ⟨hq, hg⟩ hf e
  obtain ⟨⟨hc', hsg', ht', hw', hstk'⟩, hR⟩ := folLoop_goOKQ env memoF qASW qpresW (gqb_stable env th memoF S) n
    (fun k _ => resOKW env hSG memoF hmF hmT hmN hmI S k) cx _ _ _ _ _ _ _ _ _ ⟨hc, hsg, ht, hw, hstk⟩ hq e
  have hq' := qpresW n hq (hR 0)
  have hb' : gs'.st.bud ≤ gs.st.bud := folLoop_bud env memoF n cx _ _ _ _ _ _ _ _ _ e
  have hs : gs'.st.bud = b → gs.st.bud = b := fun h => by omega
  have hG' := fun h : gs'.st.bud = b => folLoop_G env memoF hG hS clInv_stable n
    (fun k _ kok => resGG_of env hG hS hmG k cx kok) _ _ _ _ _ _ _ _ _ (hcl (hs h)) (hf (hs h)) (hg (hs h)) e
    (h.trans (hs h).symm)
  exact ⟨⟨hc', hsg', fun h => (hG' h).1, ht', hw', (allKS env memoF n).1 cx _ _ _ _ _ _ _ hks _ e,
    Nat.le_trans hb' hbl, hstk'⟩, ⟨hq', fun h => (hG' h).2⟩, hs⟩

/-! ## 4. The answers of `resolve` have a code requirement -/

theorem gitMi_less {m : Memo M} {f : Noun} {s : Sock} {i : Ident} {d : FDatum M}
    (h : gitMi m f s = some (some (i, d))) (hs : s ≠ Sock.void) : d.less ≠ Sock.void := by
  obtain ⟨_, d0, _, ht, rfl⟩ := gitLoop_hit h
  intro hv
  have hv' : d0.less = Sock.void := hv
  cases s with
  | void => exact hs rfl
  | mk c x => simp [Hits, FDatum.core, hv', So.huge] at ht

/-- An entry of the graph has a code requirement (`CInv.dat`). -/
theorem cinv_less {memoF : Memo M} {st : SkaState M R} {F : Entry → Prop} (hc : CInv memoF st F) {i : Ident}
    {d : FDatum M} (h : Treap.get st.g i = some d) : d.less ≠ Sock.void := by
  rcases hc.dat i d h with ⟨⟨i', d', hm, hd⟩, _⟩ | ⟨_, ⟨y, hy⟩, _⟩
  · have e : d.less = d'.less := congrArg Datum.less hd
    rw [e]; exact gitMi_less hm (hc.nv i d h)
  · intro hv; rw [hv] at hy; exact hy

theorem AnsW.less {G : Entry → Prop} (hG : ∀ e, G e → e.d.less ≠ Sock.void) {s : Sock} {f : Noun} {a : TabEntry}
    (h : AnsW G s f a) : a.less ≠ Sock.void := by
  induction h with
  | exact he => exact hG _ he
  | hit he _ => exact hG _ he
  | hitGen he _ _ => exact hG _ he
  | gen _ _ _ _ ih => exact ih

/-- **The answer of `resolve` has a code requirement.** -/
theorem resolve_less (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmN : MemoNorm memoF) {k : Nat}
    {idT : Ident} {gs gs' : GenS M R} {r : Ident × FDatum M} {F : Entry → Prop} (hc : CInv memoF gs.st F)
    (hwf : WellFormed idT.1) (hv : idT.1 ≠ Sock.void) {kok : Cape}
    (e : resolveR env memoF k cx kok idT gs = some (r, gs')) : r.2.less ≠ Sock.void := by
  obtain ⟨⟨F', _, c'⟩, _, _, _, _, _, _, _, _, _, hans⟩ :=
    resP2_resolveR (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 cx kok idT gs r gs' F hc hwf hv e
  refine AnsW.less (fun e he => ?_) hans
  obtain ⟨⟨d, hd, ht⟩, _⟩ := he
  have e1 : d.less = e.d.less := congrArg TabEntry.less ht
  rw [← e1]; exact cinv_less c' hd

/-! ## 5. The `%mean` arm: a call that ends in a `%2` with an answer -/

theorem folLoop_slot {env : Env R} {memoF : Memo M} {n p : Nat} {sub : Anno} {seat mk : Option Noun}
    {bc df : Bool} {gs : GenS M R} {r : FolOut × GenS M R} (hp : p ≠ 0)
    (h : folLoop env memoF n cx (slot p) sub seat mk bc df gs = some r) :
    r.2 = gs ∧ (p = 1 → r.1.prod = sub) ∧ (p ≠ 1 → So.pull sub.sock p = some r.1.prod.sock) := by
  cases n with
  | zero => rw [folLoop_zero] at h; cases h
  | succ n =>
    rw [folLoop_succ] at h
    have hs : shape (slot p) = Shape.op0 p := rfl
    simp only [folStep, hs, ite_eq_right hp] at h
    by_cases h1 : p = 1
    · subst h1
      simp only [ite_true, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ => rfl, fun h => absurd rfl h⟩
    · simp only [ite_eq_right h1, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨s', hs', rfl⟩ := h
      exact ⟨rfl, fun e => absurd e h1, fun _ => hs'⟩

/-- A deferred call is not tried by `+ev`. -/
theorem foldStep_defer {env : Env R} {res : Cape → ResGo M R} {go : FolGoS M R} {seat mk : Option Noun} {bc : Bool}
    {s f : FolOut} {gen : GenS M R} :
    foldStep env cx res go seat mk bc true s f gen = callStep cx res go seat mk bc true s f gen := by
  have e : evStep env cx bc true s f gen = some (none, gen) := by
    unfold evStep
    split
    · rename_i h; cases h
    · rfl
  unfold foldStep
  rw [e]; rfl

/-- **The call of the `%mean` arm ends in a `%2` with an answer**: on a
subject not `%void` whose head is known as a cell, `[2 [0 1] [0 2]]` with
`defer` set calls `resolve`, and a return has the nomm of a direct call. -/
theorem twoSlot_n2 {env : Env R} {memoF : Memo M} {n : Nat} {sub : Anno} {seat mk : Option Noun}
    {gs : GenS M R} {cg : FolOut × GenS M R}
    (h : folLoop env memoF n cx (n3 (A 2) (slot 1) (slot 2)) sub seat mk false true gs = some cg)
    (hv : sub.sock ≠ Sock.void) {x y : Noun} (hb : So.pull sub.sock 2 = some (Sock.mk Cape.yes (C x y))) :
    ∃ p q b k, cg.1.nomm = Nomm.n2 p q (some (b, k)) := by
  cases n with
  | zero => rw [folLoop_zero] at h; cases h
  | succ n =>
    rw [folLoop_succ] at h
    have hs : shape (n3 (A 2) (slot 1) (slot 2)) = Shape.op2 (A 0) (A 1) (slot 2) := rfl
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, f1, h2, h3⟩ := h
    obtain ⟨e1, e1', -⟩ := folLoop_slot (p := 1) (by decide) h1
    obtain ⟨-, -, e2⟩ := folLoop_slot (p := 2) (by decide) h2
    have hs1 : s1.1.prod = sub := e1' rfl
    have hf1 : f1.1.prod.sock = Sock.mk Cape.yes (C x y) := by
      have := e2 (by decide); rw [hb] at this; exact (Option.some.inj this).symm
    rw [foldStep_defer] at h3
    unfold callStep at h3
    rw [ite_eq_right (by rw [hs1, hf1]; simp [hv])] at h3
    rw [hf1] at h3
    simp only [Bool.true_eq_false, and_false, false_and, ↓reduceIte, Option.bind_eq_some_iff] at h3
    obtain ⟨r, _, h3⟩ := h3
    split at h3
    · cases h3
    · simp only [Option.some.injEq] at h3
      subst h3
      exact ⟨_, _, _, _, rfl⟩

/-! ## 6. One level returns from its calls -/

section Tot

/-- `fol-loop` returns on the call `(fol, mk, bc, df)` from every state of `GQ` and every subject with `AnnoOK`. -/
def FolTot (env : Env R) (th : Nat) (memoF : Memo M) (G : Noun → Prop) (b : Nat) (S : List Ident) (cx : RunCtx)
    (fol : Noun) (mk : Option Noun) (bc df : Bool) : Prop :=
  ∀ sub seat (gs : GenS M R), GQ env th memoF G b S gs → AnnoOK G b gs sub → (gs.st.bud = b → FormG G fol) →
    CallOK fol bc → Ev (fun n => folLoop env memoF n cx fol sub seat mk bc df gs)

variable {env : Env R} {memoF : Memo M} {G : Noun → Prop} {S : List Ident}

theorem tot_safe (hsafe : FolSafe env th memoF G b S cx) {fol : Noun} {mk : Option Noun} {bc df : Bool}
    (ht : FolTot env th memoF G b S cx fol mk bc df) {sub : Anno} {seat : Option Noun} {gs : GenS M R}
    (hj : GQ env th memoF G b S gs) (ha : AnnoOK G b gs sub) (hf : gs.st.bud = b → FormG G fol) (hc : CallOK fol bc) :
    ∃ o g N, (∀ n, N ≤ n → folLoop env memoF n cx fol sub seat mk bc df gs = some (o, g)) ∧
      GQ env th memoF G b S g ∧ AnnoOK G b g o.prod ∧ (g.st.bud = b → gs.st.bud = b) := by
  obtain ⟨⟨o, g⟩, N, hN⟩ := ht sub seat gs hj ha hf hc
  exact ⟨o, g, N, hN, hsafe N _ _ _ _ _ _ _ _ _ hj ha hf (hN N (Nat.le_refl N))⟩

/-- **The lookup of a call returns** at a site whose sock is well formed and
loosely tidy: `+fold-dark` returns on it (`foldDark_some_loose`), the folded
identity is a `ResPre`, and the oracle answers the loop begun there. -/
theorem res_ev (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF) (kok : Cape) {idT : Ident}
    {gen : GenS M R} (hj : GQ env th memoF G b S gen) (hk : gen.st.bud = b → KeyG G idT) (hv : idT.1 ≠ Sock.void)
    (hwf : WellFormed idT.1) (htd : TidyLoose idT.1) :
    ∃ r N, (∀ n, N ≤ n → resolveR env memoF n cx kok idT gen = some r) ∧ r.1.2.less ≠ Sock.void := by
  obtain ⟨s, hs, ts⟩ := foldDark_some_loose htd
  have hpre : ResPre G b gen.st (s, idT.2) :=
    ⟨fun e => ⟨(hk e).1, sockG_foldDark (hk e).2.1 hs, foldDark_ne_void hv hs⟩, foldDark_ne_void hv hs,
      wf_foldDark hwf hs, foldDark_norm hs, ts⟩
  obtain ⟨n0, r0, h0⟩ := hor cx kok idT (s, idT.2) gen rfl hj hpre
  have h0' : resolveR env memoF n0 cx kok idT gen = some r0 := by
    simp only [resolveR, hs, Option.bind_some]; exact h0
  obtain ⟨⟨F, hc⟩, _⟩ := hj
  exact ⟨r0, n0, fun n hn => resolveR_fuel_le env memoF hn cx kok idT gen r0 h0',
    resolve_less env hmF hmN (r := r0.1) (gs' := r0.2) hc hwf hv h0'⟩

/-- **The `%2` case without a try returns**: no call, an inlined call (`hinl`), or a call
answered by the oracle with a code requirement. -/
theorem callStep_ev (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env th memoF G b S cx)
    {seat mk : Option Noun} {bc df : Bool} {s f : FolOut} {gen : GenS M R}
    (hj : GQ env th memoF G b S gen) (hs : AnnoOK G b gen s.prod) (hf : AnnoOK G b gen f.prod)
    (hinl : ∀ fa fb, mk = none → df = false → bc = false → inlineable (C fa fb) = true →
      FolTot env th memoF G b S cx (C fa fb) mk bc df) :
    Ev (fun n => callStep cx (resolveR env memoF n cx) (folLoop env memoF n cx) seat mk bc df s f gen) := by
  unfold callStep
  by_cases hv : s.prod.sock = Sock.void ∨ f.prod.sock = Sock.void
  · simp only [ite_eq_left hv]; exact ev_some _
  simp only [ite_eq_right hv]
  have hG0 : gen.st.bud = b → SockG G f.prod.sock := hf.2
  cases hfs : f.prod.sock with
  | void => exact absurd (Or.inr hfs) hv
  | mk c d =>
  rw [hfs] at hG0
  cases bc with
  | true => cases c <;> (try cases d) <;> exact ev_some _
  | false =>
  cases c with
  | no => exact ev_some _
  | cell _ _ => exact ev_some _
  | yes =>
  cases d with
  | atom _ => exact ev_some _
  | cell fa fb =>
  have hG' : gen.st.bud = b → G (C fa fb) := hG0
  by_cases hc : mk = none ∧ df = false ∧ inlineable (C fa fb) = true ∧ safeFolFol f.nomm = true
  · simp only [ite_eq_left hc]
    obtain ⟨o, g, N, hN, -⟩ := tot_safe hsafe (hinl fa fb hc.1 hc.2.1 rfl hc.2.2.1) (sub := s.prod) (seat := seat)
      (gs := { gen with want := Ca.uni gen.want (distribute Cape.yes f.prod.src) }) hj hs
      (fun h => formG_of hG hS _ (hG' h)) (callOK_false _)
    exact ev_bind hN (ev_some _)
  · simp only [ite_eq_right hc]
    obtain ⟨r, N, hN, hl⟩ := res_ev hor hmF hmN (cx := cx) (konOf cx.kon s.prod.src) (idT := (s.prod.sock, C fa fb)) hj
      (fun h => ⟨hG' h, hs.2 h, fun e => hv (Or.inl e)⟩) (fun e => hv (Or.inl e)) hs.1.1 hs.1.2.1
    refine ev_bind hN ?_
    try dsimp only
    cases hlc : r.1.2.less with
    | void => exact absurd hlc hl
    | mk lc _ => exact ev_some _

/-- The registrations of a run of `+ev` are made. -/
theorem regFas_ret (hfast : FastOK env) : ∀ (fas : List (Sock × Sock)) (acc : M Noun Unit × R),
    (∀ x ∈ fas, TidyLoose x.1 ∧ TidyLoose x.2) → ∃ r, regFas env fas acc = some r
  | [], _, _ => ⟨_, rfl⟩
  | (p, q) :: fas, (faz, regs), h => by
    obtain ⟨hp, hq⟩ := h (p, q) List.mem_cons_self
    have ih := fun acc => regFas_ret hfast fas acc fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (hfast p q regs hp hq)
    unfold regFas
    split
    · split
      · exact ih _
      · rw [hr]; exact ih _
    · rw [hr]; exact ih _

/-- **The try of a call returns**, and keeps the states of the nesting. -/
theorem evStep_ret (hfast : FastOK env) (hev : EvRet env) {bc df : Bool} {s f : FolOut} {gen : GenS M R}
    (hj : GQ env th memoF G b S gen) (hs : QAT s.prod) :
    ∃ r g, evStep env cx bc df s f gen = some (r, g) ∧ GQ env th memoF G b S g ∧ (g.st.bud = b → gen.st.bud = b) := by
  obtain ⟨⟨r, g⟩, h⟩ : ∃ r, evStep env cx bc df s f gen = some r := by
    unfold evStep
    split
    · split
      · rename_i hc
        obtain ⟨e, he, hfas⟩ := hev ⟨s.prod.sock, gen.st.regs, gen.st.sta, s.prod.src, konOf cx.kon s.prod.src, _,
          gen.st.eva, batteryOf s.prod.src f.prod.src⟩ hj.2.2.2.2.2.1.2.1 hj.2.2.2.2.2.1.2.2 hc.2.1 hs.2.1
        rw [he, Option.bind_some]
        unfold pinRun
        split
        · exact ⟨_, rfl⟩
        · rename_i rid fas hr
          obtain ⟨w, hw⟩ := regFas_ret hfast fas.reverse ((countTry e gen).st.faz, (countTry e gen).st.regs)
            fun x hx => hfas rid fas hr x (List.mem_reverse.mp hx)
          rw [hw]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine ⟨r, g, h, ?_, fun e => ?_⟩
  · have hks := evStep_keep (armsKeep_ks env) bc df s f hj.2.2.2.2.2.1 _ h
    have hb' : g.st.bud ≤ gen.st.bud := by
      rcases evStep_bud h with ⟨_, e⟩ | e
      · rw [e]; exact Nat.le_refl _
      · omega
    obtain ⟨hc, hsg, hcl, ht, hw, _, hbl, hstk⟩ := hj
    have hn : g = gen ∨ Near gen g := by
      rcases evStep_spec h with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩
      · exact Or.inl e
      · exact Or.inr hn
    rcases hn with rfl | hn
    · exact ⟨hc, hsg, hcl, ht, hw, hks, hbl, hstk⟩
    · obtain ⟨hc', hsg', ht', hw', hstk'⟩ := (gqb_stable env th memoF S).near ⟨hc, hsg, ht, hw, hstk⟩ hn
      exact ⟨hc', hsg', fun e => clInv_stable.near (hcl (by omega)) hn, ht', hw', hks, Nat.le_trans hb' hbl, hstk'⟩
  · have hb' : g.st.bud ≤ gen.st.bud := by
      rcases evStep_bud h with ⟨_, e⟩ | e
      · rw [e]; exact Nat.le_refl _
      · omega
    have := hj.2.2.2.2.2.2.1
    omega

/-- **The `%2` case returns**: the try, and the case without it where the try does not fold the call. -/
theorem foldStep_ev (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env th memoF G b S cx) (hfast : FastOK env) (hev : EvRet env)
    {seat mk : Option Noun} {bc df : Bool} {s f : FolOut} {gen : GenS M R}
    (hj : GQ env th memoF G b S gen) (hs : AnnoOK G b gen s.prod) (hf : AnnoOK G b gen f.prod)
    (hinl : ∀ fa fb, mk = none → df = false → bc = false → inlineable (C fa fb) = true →
      FolTot env th memoF G b S cx (C fa fb) mk bc df) :
    Ev (fun n => foldStep env cx (resolveR env memoF n cx) (folLoop env memoF n cx) seat mk bc df s f gen) := by
  obtain ⟨r, g, hr, hj', hb⟩ := evStep_ret (cx := cx) (bc := bc) (df := df) (f := f) hfast hev hj hs.1
  unfold foldStep
  simp only [hr, Option.bind_some]
  have call : ∀ g1 : GenS M R, GQ env th memoF G b S g1 → (g1.st.bud = b → gen.st.bud = b) →
      Ev (fun n => callStep cx (resolveR env memoF n cx) (folLoop env memoF n cx) seat mk bc df s f g1) :=
    fun g1 h1 h2 => callStep_ev hor hmF hmN hG hS hsafe h1 (hs.up h2) (hf.up h2) hinl
  split
  · exact ev_some _
  · obtain ⟨a, N, hN⟩ := call (countPart g) ⟨⟨hj'.1.choose, hj'.1.choose_spec.congr rfl rfl rfl rfl rfl rfl rfl⟩,
      qn_stats _ _ hj'.2⟩ hb
    exact ⟨_, N, fun n hn => by have := hN n hn; dsimp only at this ⊢; rw [this]; rfl⟩
  · exact call g hj' hb

/-- **The `%mean` arm returns**: no call, or the call `[2 [0 1] [0 2]]` on the
hint's product, which ends in a `%2` with an answer (`twoSlot_n2`). -/
theorem meanArm_tot (hsafe : FolSafe env th memoF G b S cx) {tag : Nat} {h : FolOut} {seat mk : Option Noun}
    {gs : GenS M R}
    (hcall : ∀ (sub' : Anno) (gs' : GenS M R), GQ env th memoF G b S gs' → AnnoOK G b gs' sub' →
      Ev (fun n => folLoop env memoF n cx (n3 (A 2) (slot 1) (slot 2)) sub' seat mk false true gs'))
    (hj : GQ env th memoF G b S gs) (hh : AnnoOK G b gs h.prod) :
    ∃ arm ga N, (∀ n, N ≤ n → meanArm (folLoop env memoF n cx) tag h seat mk false gs = some (arm, ga)) ∧
      GQ env th memoF G b S ga ∧ (ga.st.bud = b → gs.st.bud = b) := by
  by_cases hc : tag = Tag.mean ∧ h.saf = false ∧ h.prod.sock ≠ Sock.void
  · have hnc : ¬ ¬ (tag = Tag.mean ∧ h.saf = false ∧ h.prod.sock ≠ Sock.void) := fun h => h hc
    obtain ⟨bat, hpull⟩ : ∃ bat, So.pull h.prod.sock 2 = some bat := by
      unfold So.pull; cases h.prod.sock <;> exact ⟨_, rfl⟩
    by_cases hb : ∃ x y, bat = Sock.mk Cape.yes (C x y)
    · obtain ⟨x, y, rfl⟩ := hb
      obtain ⟨⟨o, g⟩, N, hN⟩ := hcall h.prod gs hj hh
      have e1 : folLoop env memoF N cx (n3 (A 2) (slot 1) (slot 2)) h.prod seat mk false true gs = some (o, g) :=
        hN N (Nat.le_refl N)
      have hs' := hsafe N _ _ _ _ _ _ _ _ _ hj hh (fun _ => formG_two_slot 2) e1
      obtain ⟨p, q, b, k, hn2⟩ := twoSlot_n2 e1 hc.2.2 hpull
      obtain ⟨arm, harm⟩ : ∃ arm, meanArm (folLoop env memoF N cx) tag h seat mk false gs = some (arm, g) := by
        unfold meanArm
        rw [ite_eq_right hnc, hpull, Option.bind_some]
        have hn2' : o.nomm = Nomm.n2 p q (some (b, k)) := hn2
        simp only [e1, Option.bind_some, hn2']
        exact ⟨_, rfl⟩
      exact ⟨arm, g, N, fun n hn => meanArm_le (fun fol sub seat mk bc df gen =>
        folLoop_fuel_le env memoF hn cx fol sub seat mk bc df gen) tag h seat mk false gs _ harm, hs'.1, hs'.2.2⟩
    · refine ⟨none, gs, 0, fun n _ => ?_, hj, id⟩
      unfold meanArm
      rw [ite_eq_right hnc, hpull, Option.bind_some]
      split
      · exact absurd ⟨_, _, rfl⟩ hb
      · rfl
  · exact ⟨none, gs, 0, fun n _ => by unfold meanArm; rw [ite_eq_left hc], hj, id⟩

end Tot

/-! ## 7. One level of `fol-loop` returns -/

section Step

variable {env : Env R} {memoF : Memo M} {G : Noun → Prop} {S : List Ident}

theorem noInl_inl {fol : Noun} {mk : Option Noun} {bc df : Bool} (h : NoInl fol mk bc df)
    (hn : ∀ x, fol ≠ n3 (A 2) (slot 1) x) : inlineable fol = true :=
  h.elim id fun ⟨x, e, _⟩ => absurd e (hn x)

theorem callOK_bc {fol : Noun} {bc : Bool} (h : CallOK fol bc) (h1 : fol ≠ slot 1) (h2 : ∀ x, fol ≠ quote x)
    (h3 : ∀ x, fol ≠ n3 (A 2) (slot 1) (quote x)) : bc = false := by
  cases bc with
  | false => rfl
  | true =>
    rcases h rfl with e | ⟨x, e⟩ | ⟨x, e⟩
    · exact absurd e h1
    · exact absurd e (h2 x)
    · exact absurd e (h3 x)

theorem inl_bin {k : Nat} {a b q : Noun} (hk : k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 12)
    (h : inlineable (C (A k) (C (C a b) q)) = true) : inlineable (C a b) = true ∧ inlineable q = true := by
  cases q with
  | atom _ => rcases hk with rfl | rfl | rfl | rfl <;> simp [inlineable] at h
  | cell c d => rcases hk with rfl | rfl | rfl | rfl <;> simpa [inlineable] using h

theorem inl_six {a b q r : Noun} (h : inlineable (C (A 6) (C (C a b) (C q r))) = true) :
    inlineable (C a b) = true ∧ inlineable q = true ∧ inlineable r = true := by
  cases q <;> cases r <;> simp_all [inlineable]

theorem inl_ten {ax : Nat} {don r1 r2 : Noun} (h : inlineable (C (A 10) (C (C (A ax) don) (C r1 r2))) = true) :
    inlineable don = true ∧ inlineable (C r1 r2) = true := by
  cases don <;> simp_all [inlineable]

theorem inl_hint {tag : Nat} {h1 h2 f : Noun} (h : inlineable (C (A 11) (C (C (A tag) (C h1 h2)) f)) = true) :
    inlineable (C h1 h2) = true ∧ inlineable f = true := by
  cases f <;> simp_all [inlineable]

theorem inl_flag {x : Noun} {mk : Option Noun} {bc df : Bool} (hx : inlineable x = true)
    (hf : bc = true ∨ mk ≠ none ∨ df = true) : NoInl (n3 (A 2) (slot 1) x) mk bc df :=
  Or.inr ⟨x, rfl, hx, hf⟩

/-- **One level of `fol-loop` returns**, from its calls: the calls of smaller
weight that never inline when the level does not (`hgo1`), and the inlined
calls (`hgo2`, only on a level that may inline). -/
theorem folStep_ev (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env th memoF G b S cx) (hfast : FastOK env) (hev : EvRet env)
    {fol : Noun} {mk : Option Noun} {bc df : Bool}
    (hgo1 : ∀ fol' mk' bc' df', folW fol' < folW fol → (NoInl fol mk bc df → NoInl fol' mk' bc' df') →
      FolTot env th memoF G b S cx fol' mk' bc' df')
    (hgo2 : ¬ NoInl fol mk bc df → ∀ fa fb, inlineable (C fa fb) = true → FolTot env th memoF G b S cx (C fa fb) mk bc df)
    {sub : Anno} {seat : Option Noun} {gs : GenS M R}
    (hj : GQ env th memoF G b S gs) (ha : AnnoOK G b gs sub) (hf : gs.st.bud = b → FormG G fol) (hc : CallOK fol bc) :
    Ev (fun n => folStep env cx (resolveR env memoF n cx) (folLoop env memoF n cx) fol sub seat mk bc df gs) := by
  cases hsh : shape fol with
  | cons a b q =>
    obtain rfl := shape_cons hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (C a b) q) mk false df → inlineable (C a b) = true ∧ inlineable q = true :=
      fun hN => inl_cons (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2) (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | op0 p =>
    simp only [folStep, hsh]
    by_cases h0 : p = 0
    · simp only [ite_eq_left h0, Option.map_some]; exact ev_some _
    by_cases h1 : p = 1
    · simp only [ite_eq_right h0, ite_eq_left h1, Option.map_some]; exact ev_some _
    obtain ⟨s', hs'⟩ : ∃ s', So.pull sub.sock p = some s' := by
      unfold So.pull; rw [ite_eq_right h0]; cases sub.sock <;> exact ⟨_, rfl⟩
    simp only [ite_eq_right h0, ite_eq_right h1, hs', Option.map_some]; exact ev_some _
  | op1 p => simp only [folStep, hsh]; exact ev_some _
  | op2 a b q =>
    obtain rfl := shape_op2 hsh
    simp only [folStep, hsh]
    have hk : ∀ hb : bc = true, C a b = slot 1 ∧ ∃ x, q = quote x := fun hb => by
      rcases hc hb with e | ⟨x, e⟩ | ⟨x, e⟩
      · simp at e
      · simp at e
      · injection e with _ e; injection e with e1 e2; exact ⟨e1, x, e2⟩
    have hni : NoInl (C (A 2) (C (C a b) q)) mk bc df → inlineable (C a b) = true ∧ inlineable q = true := by
      rintro (hi | ⟨x, e, hx, _⟩)
      · simp [inlineable] at hi
      · injection e with _ e; injection e with e1 e2; rw [e1, e2]; exact ⟨by simp [inlineable], hx⟩
    obtain ⟨o1, g1, N1, hN1, j1, a1, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk bc df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hni hN).1)) hj ha (fun h => (hf h).2.2.2.1) (fun hb => Or.inl (hk hb).1) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, j2, a2, s2⟩ := tot_safe hsafe (hgo1 q mk bc df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hni hN).2)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2.2.2) (fun hb => Or.inr (Or.inl (hk hb).2)) (seat := seat)
    refine ev_bind hN2 ?_
    exact foldStep_ev hor hmF hmN hG hS hsafe hfast hev j2 (a1.up s2) a2 fun fa fb hm hd hb hi => hgo2 (by
      rintro (hi' | ⟨x, _, _, hfl⟩)
      · simp [inlineable] at hi'
      · rcases hfl with h | h | h
        · rw [hb] at h; cases h
        · exact h hm
        · rw [hd] at h; cases h) fa fb hi
  | op3 a b =>
    obtain rfl := shape_op3 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    obtain ⟨o1, g1, N1, hN1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha (fun h => (hf h).2.2) (callOK_false _)
      (seat := seat)
    exact ev_bind hN1 (ev_some _)
  | op4 a b =>
    obtain rfl := shape_op4 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    obtain ⟨o1, g1, N1, hN1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha (fun h => (hf h).2.2) (callOK_false _)
      (seat := seat)
    exact ev_bind hN1 (ev_some _)
  | op5 a b q =>
    obtain rfl := shape_op5 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 5) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inl rfl) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.2.2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2.2.2) (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | op6 a b q r =>
    obtain rfl := shape_op6 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 6) (C (C a b) (C q r))) mk false df → inlineable (C a b) = true ∧ inlineable q = true ∧ inlineable r = true := fun hN => inl_six (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.2.2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, j2, -, s2⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2.1)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2.2.2.2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN2 ?_
    obtain ⟨o3, g3, N3, hN3, -⟩ := tot_safe hsafe (hgo1 r mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2.2)) j2 (ha.up fun h => s1 (s2 h)) (fun h => (hf (s1 (s2 h))).2.2.2.2.2.2) (callOK_false _) (seat := seat)
    exact ev_bind hN3 (ev_some _)
  | op7 a b q =>
    obtain rfl := shape_op7 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 7) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inr (Or.inl rfl)) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, a1, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.2.2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 a1 (fun h => (hf (s1 h)).2.2.2.2) (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | op8 a b q =>
    obtain rfl := shape_op8 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    exact hgo1 _ mk false df (by simp only [folW, C, A, slot, n3]; omega)
      (fun hN => Or.inl (by
        obtain ⟨h1, h2⟩ := inl_bin (Or.inr (Or.inr (Or.inl rfl))) (noInl_inl hN (by simp))
        cases q with
        | atom _ => simp [inlineable] at h2
        | cell c d => simp [inlineable, h1, h2]))
      sub seat gs hj ha (fun h => formG_op8 (hf h)) (callOK_false _)
  | op9 p a b =>
    obtain rfl := shape_op9 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    exact hgo1 _ mk false df (by simp only [folW, C, A, slot, n3]; omega)
      (fun hN => absurd (noInl_inl hN (by simp)) (by simp [inlineable]))
      sub seat gs hj ha (fun h => formG_op9 (hf h)) (callOK_false _)
  | op10 ax don r1 r2 =>
    obtain rfl := shape_op10 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    by_cases h0 : ax = 0
    · simp only [ite_eq_left h0]; exact ev_some _
    simp only [ite_eq_right h0]
    have hi : NoInl (C (A 10) (C (C (A ax) don) (C r1 r2))) mk false df → inlineable don = true ∧ inlineable (C r1 r2) = true := fun hN => inl_ten (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -, s1⟩ := tot_safe hsafe (hgo1 don mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.2.2.1.2.2) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 (C r1 r2) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2.2.2) (callOK_false _) (seat := seat)
    refine ev_bind hN2 ?_
    obtain ⟨s', hs'⟩ := Bake.darn_some o2.prod.sock o1.prod.sock h0
    try dsimp only
    simp only [hs', Option.map_some]
    exact ev_some _
  | op11s p a b =>
    obtain rfl := shape_op11s hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    by_cases hp : p = Tag.bare
    · simp only [ite_eq_left hp]
      exact hgo1 _ mk true df (by simp only [folW, C, A, slot, n3, quote]; have := folW_pos (C a b); omega)
        (fun _ => inl_flag (by simp [inlineable, quote]) (Or.inl rfl))
        sub seat gs hj ha (fun h => formG_bare (hf h) hp) (fun _ => Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ite_eq_right hp]
      obtain ⟨o1, g1, N1, hN1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
        (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha (fun h => (hf h).2.2.2.2)
        (callOK_false _) (seat := seat)
      exact ev_bind hN1 (ev_some _)
  | op11d tag h1 h2 f =>
    obtain rfl := shape_op11d hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 11) (C (C (A tag) (C h1 h2)) f)) mk false df → inlineable (C h1 h2) = true ∧ inlineable f = true := fun hN => inl_hint (noInl_inl hN (by simp))
    have hj0 : GQ env th memoF G b S (spotHint env tag h1 h2 seat gs).2 := by
      unfold GQ; rw [spotHint_st]; exact hj
    have s0 : (spotHint env tag h1 h2 seat gs).2.st.bud = b → gs.st.bud = b := by rw [spotHint_st]; exact id
    obtain ⟨oh, gh, Nh, hNh, jh, ah, sh⟩ := tot_safe hsafe (hgo1 (C h1 h2) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj0 (ha.up s0) (fun h => (hf (s0 h)).2.2.2.1.2.2) (callOK_false _)
      (seat := (spotHint env tag h1 h2 seat gs).1)
    refine ev_bind hNh ?_
    try dsimp only
    by_cases hm : tag = Tag.memo ∧ oh.saf = true ∧ oh.prod.sock ≠ Sock.void
    · simp only [ite_eq_left hm]
      exact hgo1 _ (some oh.prod.sock.data) false df (by simp only [folW, C, A, slot, n3, quote]; have := folW_pos (C h1 h2); omega)
        (fun _ => inl_flag (by simp [inlineable, quote]) (Or.inr (Or.inl (by simp))))
        sub _ gh jh (ha.up fun h => s0 (sh h)) (fun h => formG_memo (hf (s0 (sh h))) hm.1) (callOK_false _)
    · simp only [ite_eq_right hm]
      obtain ⟨arm, ga, Na, hNa, ja, sa⟩ := meanArm_tot (tag := tag) (seat := (spotHint env tag h1 h2 seat gs).1) hsafe
        (fun sub' gs' j' a' => hgo1 _ mk false true (by simp only [folW, C, A, slot, n3]; have := folW_pos (C h1 h2); omega)
          (fun _ => inl_flag (by simp [inlineable]) (Or.inr (Or.inr rfl))) sub' _ gs' j' a' (fun _ => formG_two_slot 2)
          (callOK_false _)) jh ah
      refine ev_bind hNa ?_
      try dsimp only
      obtain ⟨of, gf, Nf, hNf, jf, af, -⟩ := tot_safe hsafe (hgo1 f mk false df (by simp only [folW, C]; omega)
        (fun hN => Or.inl (hi hN).2)) ja (ha.up fun h => s0 (sh (sa h))) (fun h => (hf (s0 (sh (sa h)))).2.2.2.2) (callOK_false _) (seat := (spotHint env tag h1 h2 seat gs).1)
      refine ev_bind hNf ?_
      try dsimp only
      obtain ⟨g', hg'⟩ : ∃ g', fastHint env tag oh of gf = some g' := by
        unfold fastHint
        split
        · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp
            (hfast oh.prod.sock of.prod.sock gf.st.regs ah.1.2.1 af.1.2.1)
          rw [hp]; exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      simp only [hg', Option.bind_some]
      exact ev_some _
  | op11c x y h1 h2 f =>
    obtain rfl := shape_op11c hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    exact hgo1 _ mk false df (by simp only [folW, C, A]; omega)
      (fun hN => absurd (noInl_inl hN (by simp)) (by simp [inlineable]))
      sub seat gs hj ha (fun h => formG_op11c (hf h)) (callOK_false _)
  | op12 a b q =>
    obtain rfl := shape_op12 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 12) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inr (Or.inr (Or.inr rfl))) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -, s1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha (fun h => (hf h).2.2.2.1) (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 (ha.up s1) (fun h => (hf (s1 h)).2.2.2.2) (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | other => simp only [folStep, hsh]; exact ev_some _

end Step

/-! ## 8. Every call returns, and `FolLocal` -/

section All

variable {env : Env R} {memoF : Memo M} {G : Noun → Prop} {S : List Ident}

/-- **The calls that never inline return**, by induction on `folW`. -/
theorem folTot_noInl (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env th memoF G b S cx) (hfast : FastOK env) (hev : EvRet env) :
    ∀ w fol mk bc df, folW fol ≤ w → NoInl fol mk bc df → FolTot env th memoF G b S cx fol mk bc df := by
  intro w
  induction w with
  | zero => intro fol _ _ _ hw; have := folW_pos fol; omega
  | succ w ih =>
    intro fol mk bc df hw hN sub seat gs hj ha hf hc
    refine ev_shift ?_
    simp only [folLoop_succ]
    exact folStep_ev hor hmF hmN hG hS hsafe hfast hev
      (fun fol' mk' bc' df' hlt himp => ih fol' mk' bc' df' (by omega) (himp hN))
      (fun h => absurd hN h) hj ha hf hc

/-- **Every call returns**, by induction on `folW`, with the inlined calls
from `folTot_noInl`: inlining goes one level deep. -/
theorem folTot_all (hor : ResOracle env th memoF G b S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env th memoF G b S cx) (hfast : FastOK env) (hev : EvRet env) :
    ∀ w fol mk bc df, folW fol ≤ w → FolTot env th memoF G b S cx fol mk bc df := by
  intro w
  induction w with
  | zero => intro fol _ _ _ hw; have := folW_pos fol; omega
  | succ w ih =>
    intro fol mk bc df hw sub seat gs hj ha hf hc
    refine ev_shift ?_
    simp only [folLoop_succ]
    exact folStep_ev hor hmF hmN hG hS hsafe hfast hev
      (fun fol' mk' bc' df' hlt _ => ih fol' mk' bc' df' (by omega))
      (fun _ fa fb hi => folTot_noInl hor hmF hmN hG hS hsafe hfast hev _ (C fa fb) mk bc df (Nat.le_refl _) (Or.inl hi))
      hj ha hf hc

end All

/-- **`FolLocal` holds**: `+run` and `fol-loop` return with `resolve` as an
oracle, from the memo invariants, `FastOK` and `EvRet`.  The end of
`+run` returns too: its two calls of `+fold-dark` are on well-formed socks
(`runDatum_some`). -/
theorem folLocal_holds (env : Env R) (hSG : StackGuard env th) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G)
    (hmG : MemoG G memoF) (hfast : FastOK env) (hev : EvRet env) : FolLocal env th memoF G b := by
  intro S hor m o st F hc hq hm _
  let st0 : SkaState M R := { st with stats := { st.stats with runs := st.stats.runs + 1 } }
  have hj : GQ env th memoF G b S (genInit o st0) :=
    ⟨⟨F, hc.congr rfl rfl rfl rfl rfl rfl rfl⟩, qn_stats st _ hq⟩
  obtain ⟨d0, hd0⟩ := hc.s.mem_g hm
  have hk := fun h => (hq.2.1 h).stk_key m hm
  have ha : AnnoOK G b (genInit o st0) ⟨m.1, A 1⟩ :=
    ⟨⟨hc.s.wf_stk hm, tidy_loose (hq.2.2.1.mem hd0).1, trivial⟩, fun h => (hk h).2.1⟩
  have hf : (genInit o st0).st.bud = b → FormG G m.2 := fun h => formG_of hG hS _ (hk h).1
  suffices H : ∀ cx : RunCtx, ∃ N o' g' r, folLoop env memoF N cx m.2 ⟨m.1, A 1⟩ none none false false (genInit o st0) =
      some (o', g') ∧ runEnd m (gitG st0.g m) o' g' = some r by
    obtain ⟨N, o', g', r, e, hr⟩ := H _
    exact ⟨N + 1, r, by rw [run_succ]; unfold runStep; dsimp only; rw [e]; exact hr⟩
  intro cx
  have hsafe := folLoop_safe (b := b) (cx := cx) env hSG hmF hmT hmN hmI hG hS hmG S
  have ht := folTot_all hor hmF hmN hG hS hsafe hfast hev (folW m.2) m.2 none false false (Nat.le_refl _)
  obtain ⟨⟨o', g'⟩, N, hN⟩ := ht ⟨m.1, A 1⟩ none _ hj ha hf (callOK_false _)
  have e := hN N (Nat.le_refl N)
  dsimp only at e
  obtain ⟨-, ho', -⟩ := hsafe N _ _ _ _ _ _ _ _ _ hj ha hf e
  obtain ⟨rd, hrd⟩ := runDatum_some (Treap.has g'.st.moved m) m.1 g'.gen (old := (gitG st.g m).core)
    ho'.1.1 (hc.s.wf_gitG m)
  have hrun : ∃ r, runEnd m (gitG st0.g m) o' g' = some r := by
    unfold runEnd
    rw [show (gitG st0.g m).core = (gitG st.g m).core from rfl, hrd]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hrun
  exact ⟨N, o', g', r, e, hr⟩

/-! ## 9. The top theorem -/

/-- **`+ska-callgraph` returns** on a root with a well formed, normal and tidy subject sock, from `KruskalBT`, the guard
of the stack, `FastOK`, `EvRet` and the memo invariants: `analyze_halts_of` at the empty stack, with the runs above it
from `runHalts_nest`. -/
theorem skaCallgraph_returns (hK : KruskalBT) (env : Env R) (hSG : StackGuard env th) {memoF : Memo M}
    (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF)
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env) (hev : EvRet env)
    (root : Ident) (reg : R) (hnv : root.1 ≠ Sock.void) (hwf : WellFormed root.1) (hnm : NormSock root.1)
    (htd : Tidy root.1) : ∃ n r, skaCallgraph env n root memoF reg = some r := by
  have hc := CInv.init memoF env root reg
  obtain ⟨As, B, hcl, hmG, hk⟩ := exists_clInv hc root
  have hruns := runHalts_nest hK env hSG hmF hmT hmN hmI hhe fun As B b hmG =>
    runLocal_of (folLocal_holds (b := b) env hSG hmF hmT hmN hmI (subC_nGood As B) (safC_nGood As B) hmG hfast hev)
      (resLocal_of env hSG hhe)
  have hks : KS env (SkaState.init env root reg : SkaState M R) := by
    refine ⟨fun i k hi => ?_, rfl, rfl⟩
    simp only [SkaState.init, Treap.get_put, Treap.get_empty] at hi
    split at hi
    · cases hi
      refine ⟨fun v hv => (by cases hv), fun f v hv => ?_⟩
      simp only [Treap.get_put, Treap.get_empty] at hv
      split at hv
      · rename_i e; cases hv; exact e.symm
      · cases hv
    · cases hi
  obtain ⟨n, r, h⟩ := analyze_halts_of hK env hSG hmF hmT hmN hmI hhe (As := As) (B := B) (b := evTries) (S := [])
    (fun b' _ => hruns b') (fun S' _ => hruns evTries As B hmG S') root (SkaState.init env root reg)
    ⟨⟨_, hc⟩,
      ⟨⟨trivial, fun f => by simp [SkaState.init, Treap.gut, Treap.get_empty]⟩, fun _ => hcl, TInv.init env root htd reg,
        WInv.init env root reg, hks, Nat.le_refl _, [], by simp [SkaState.init]⟩,
      by simp [SkaState.init, Treap.get_empty], ⟨List.not_mem_nil, fun _ _ hx => absurd hx List.not_mem_nil, trivial⟩, fun _ => hk hnv, hnv, hwf, hnm,
      htd⟩
  exact ⟨n, _, by unfold skaCallgraph; rw [h]; rfl⟩

end Ana
end SkaModel
end Formalization
