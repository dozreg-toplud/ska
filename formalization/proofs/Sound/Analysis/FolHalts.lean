import proofs.Sound.Analysis.RunNest
import proofs.Sound.Analysis.FolWeight
import proofs.Sound.Analysis.KnowMeets

/-!
# `FolLocal`: `+run` and `fol-loop` return, with `resolve` as an oracle (track F, Gaps 16)

`folLocal_holds`: a run from a state of the nesting (`QN`) returns when every
`resolve` that its `fol-loop` starts at a state of `GQ` on a `ResPre`
identity returns.  What is asked of the rest of the compiler is
`+register-fast` alone (`FastOK`): it returns on loosely tidy socks at
registrations in a predicate `RG` that every successful run keeps (the
registrations of a poke are its own data, so a crash on bad registrations is
not excluded by anything else).

* **`Ev f`**: the fuelled `f` is defined from some fuel on, with one value.
  Every bind of `fol-loop` composes (`ev_bind`); fuel monotonicity
  (`folLoop_fuel_le`, `resolveR_fuel_le`) turns a return at one fuel into `Ev`.
* **`FolSafe`** (`folLoop_safe`): a returning `fol-loop` keeps `GQ` and gives
  a product with `AnnoOK` (well formed, loosely tidy, good regions): the bridge
  of `PassMeasureA.lean` over `GQB` (`CInv`, `SG`, `TInv`, `WInv`, the stack;
  its `resolve` from `allP2`, `allS`, `allPT`, `allPW`), the bridge of
  `PassClosureF.lean` for `ClInv`, and `allRG` for the registrations.  A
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

variable {M : Type → Type → Type} [Treap M] {R : Type}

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
with a normal map (`QAT`), with good regions. -/
def AnnoOK (G : Noun → Prop) (a : Anno) : Prop := QAT a ∧ AnnoG G a

/-- `bare-call` is set only on `[0 1]`, `[1 x]` and `[2 [0 1] [1 x]]`. -/
def CallOK (fol : Noun) (bc : Bool) : Prop :=
  bc = true → fol = slot 1 ∨ (∃ x, fol = quote x) ∨ ∃ x, fol = n3 (A 2) (slot 1) (quote x)

theorem callOK_false (fol : Noun) : CallOK fol false := fun h => by cases h

/-- **`+register-fast` returns** on a loosely tidy hint product and a loosely
tidy formula product at registrations in `RG`, and every successful run keeps
`RG`.  Both socks are products of `fol-loop`, so they may hold cells `[| |]`. -/
def FastOK (env : Env R) (RG : R → Prop) : Prop :=
  FastKeep env RG ∧ ∀ h f r, RG r → TidyLoose h → TidyLoose f → env.registerFast h f r ≠ none

/-- The `resolve` oracle of `FolLocal`: the loop begun with any identity
`orig` returns at a `ResPre` identity `idT`. -/
def ResOracle (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) : Prop :=
  ∀ orig idT (gen : GenS M R), GQ env memoF G RG S gen → ResPre G idT →
    ∃ n r, resolve env memoF n orig idT gen = some r

/-- A returning `fol-loop` keeps `GQ` and gives a product with `AnnoOK`. -/
def FolSafe (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) : Prop :=
  ∀ n fol sub seat mk bc df (gs : GenS M R) out gs', GQ env memoF G RG S gs → AnnoOK G sub → FormG G fol →
    folLoop env memoF n fol sub seat mk bc df gs = some (out, gs') → GQ env memoF G RG S gs' ∧ AnnoOK G out.prod

/-! ## 3. `FolSafe` from the bridges -/

/-- The part of `GQ` the bridge of `PassMeasureA.lean` carries. -/
def GQB (env : Env R) (memoF : Memo M) (S : List Ident) (gs : GenS M R) : Prop :=
  (∃ F, CInv memoF gs.st F) ∧ SG env gs.st ∧ TInv gs.st ∧ WInv gs.st ∧ ∃ N, gs.st.stk = N ++ S

theorem gqb_stable (env : Env R) (memoF : Memo M) (S : List Ident) : LocalStable (GQB (M := M) env memoF S) := by
  intro gs gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ _ _ e3 e4 e5 e6 e7 _ e9 e10
  refine ⟨⟨F, hc.congr e3 e4 e5 e6 e7 e9 e10⟩, ?_, ht.congr e3 e4, hw.congr e3 e4 e6, N, by rw [e6]; exact hN⟩
  show StkGood _ _ gs'.st.stk
  rw [e6]; exact hsg

/-- The lookup of a call keeps `GQB` and answers in `PWN`, at a site sock that
is well formed, loosely tidy and not `%void`: each bridge is asked at the
lookup (`resP2_resolveR`, `resPTop_resolveR`, `resPWTop_resolveR`), which
folds the site sock. -/
theorem resOKW (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF)
    (hmI : MemoNI memoF) (S : List Ident) (k : Nat) :
    ResOKQ QSW PWN (GQB env memoF S) (resolveR env memoF k) := by
  intro idT gs r gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ ⟨⟨hwf, htd⟩, hv⟩ e
  obtain ⟨⟨F', _, c'⟩, _, keep, _, hgen, _, _, _, _, _, hans⟩ :=
    resP2_resolveR (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 idT gs r gs' F hc hwf hv e
  have hsg' : SG env gs'.st := by
    have e' := e
    simp only [resolveR, Option.bind_eq_some_iff] at e'
    obtain ⟨s, _, e'⟩ := e'
    exact (allS env memoF k k (Nat.le_refl k)).1 idT (s, idT.2) gs r gs' hc.s.sg hsg e'
  obtain ⟨ht', htp⟩ :=
    resPTop_resolveR (allPT env memoF hmF hmT k k (Nat.le_refl k)).1 idT gs r gs' hc.s ht hwf htd e
  obtain ⟨hw', hni⟩ :=
    resPWTop_resolveR (allPW env memoF hmF hmT hmI k k (Nat.le_refl k)).1 idT gs r gs' hc.s ht hw hwf htd hv e
  obtain ⟨l, el⟩ := keep.1
  exact ⟨⟨⟨fun _ => AnsW.wf (fun e he => ⟨he.2.1, he.2.2.1⟩) hans hwf, fun _ => htp⟩, hni⟩,
    ⟨⟨F', c'⟩, hsg', ht', hw', l ++ N, by rw [el, hN, List.append_assoc]⟩, hgen⟩

/-- **`FolSafe` holds**, from the memo invariants and `FastKeep`. -/
theorem folLoop_safe (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF)
    (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G) (hmG : MemoG G memoF) {RG : R → Prop}
    (hF : FastKeep env RG) (S : List Ident) : FolSafe env memoF G RG S := by
  intro n fol sub seat mk bc df gs out gs' ⟨hc, hsg, hcl, ht, hw, hstk, hrg⟩ ⟨hq, hg⟩ hf e
  obtain ⟨⟨hc', hsg', ht', hw', hstk'⟩, hR⟩ := folLoop_goOKQ env memoF qASW qpresW (gqb_stable env memoF S) n
    (fun k _ => resOKW env memoF hmF hmT hmN hmI S k) _ _ _ _ _ _ _ _ _ ⟨hc, hsg, ht, hw, hstk⟩ hq e
  have hq' := qpresW n hq (hR 0)
  obtain ⟨hcl', hg'⟩ := folLoop_G env memoF hG hS clInv_stable n
    (fun k _ idT gs r gs' hi hf' hs' hv e' => by
      simp only [resolveR, Option.bind_eq_some_iff] at e'
      obtain ⟨s, hs, e'⟩ := e'
      exact (allCl env memoF hG hS hmG k k (Nat.le_refl k)).1 idT (s, idT.2) gs r gs' hs' hi
        ⟨hf', sockG_foldDark hs' hs, foldDark_ne_void hv hs⟩ e')
    _ _ _ _ _ _ _ _ _ hcl hf hg e
  exact ⟨⟨hc', hsg', hcl', ht', hw', hstk', (allRG env memoF hF n).1 fol sub seat mk bc df gs hrg _ e⟩,
    hq', hg'⟩

/-! ## 4. The answers of `resolve` have a code requirement -/

theorem gitMi_less {m : Memo M} {f : Noun} {s : Sock} {i : Ident} {d : FDatum M}
    (h : gitMi m f s = some (some (i, d))) (hs : s ≠ Sock.void) : d.less ≠ Sock.void := by
  obtain ⟨_, d0, _, ht, rfl⟩ := gitLoop_hit h
  intro hv
  have hv' : d0.less = Sock.void := hv
  cases s with
  | void => exact hs rfl
  | mk c x => simp [hitTest, FDatum.core, hv', So.huge] at ht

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
    (hwf : WellFormed idT.1) (hv : idT.1 ≠ Sock.void)
    (e : resolveR env memoF k idT gs = some (r, gs')) : r.2.less ≠ Sock.void := by
  obtain ⟨⟨F', _, c'⟩, _, _, _, _, _, _, _, _, _, hans⟩ :=
    resP2_resolveR (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 idT gs r gs' F hc hwf hv e
  refine AnsW.less (fun e he => ?_) hans
  obtain ⟨⟨d, hd, ht⟩, _⟩ := he
  have e1 : d.less = e.d.less := congrArg TabEntry.less ht
  rw [← e1]; exact cinv_less c' hd

/-! ## 5. The `%mean` arm: a call that ends in a `%2` with an answer -/

theorem folLoop_slot {env : Env R} {memoF : Memo M} {n p : Nat} {sub : Anno} {seat mk : Option Noun}
    {bc df : Bool} {gs : GenS M R} {r : FolOut × GenS M R} (hp : p ≠ 0)
    (h : folLoop env memoF n (slot p) sub seat mk bc df gs = some r) :
    r.2 = gs ∧ (p = 1 → r.1.prod = sub) ∧ (p ≠ 1 → So.pull sub.sock p = some r.1.prod.sock) := by
  cases n with
  | zero => rw [folLoop_zero] at h; cases h
  | succ n =>
    rw [folLoop_succ] at h
    have hs : shape (slot p) = Shape.op0 p := rfl
    simp only [folStep, hs, if_neg hp] at h
    by_cases h1 : p = 1
    · subst h1
      simp only [if_true, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ => rfl, fun h => absurd rfl h⟩
    · simp only [if_neg h1, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨s', hs', rfl⟩ := h
      exact ⟨rfl, fun e => absurd e h1, fun _ => hs'⟩

/-- **The call of the `%mean` arm ends in a `%2` with an answer**: on a
subject not `%void` whose head is known as a cell, `[2 [0 1] [0 2]]` with
`defer` set calls `resolve`, and a return has the nomm of a direct call. -/
theorem twoSlot_n2 {env : Env R} {memoF : Memo M} {n : Nat} {sub : Anno} {seat mk : Option Noun}
    {gs : GenS M R} {cg : FolOut × GenS M R}
    (h : folLoop env memoF n (n3 (A 2) (slot 1) (slot 2)) sub seat mk false true gs = some cg)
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
    unfold callStep at h3
    rw [if_neg (by rw [hs1, hf1]; simp [hv])] at h3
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

variable (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident)

/-- `fol-loop` returns on the call `(fol, mk, bc, df)` from every state of
`GQ` and every subject with `AnnoOK`. -/
def FolTot (fol : Noun) (mk : Option Noun) (bc df : Bool) : Prop :=
  ∀ sub seat (gs : GenS M R), GQ env memoF G RG S gs → AnnoOK G sub → FormG G fol → CallOK fol bc →
    Ev (fun n => folLoop env memoF n fol sub seat mk bc df gs)

variable {env memoF G RG S}

theorem tot_safe (hsafe : FolSafe env memoF G RG S) {fol : Noun} {mk : Option Noun} {bc df : Bool}
    (ht : FolTot env memoF G RG S fol mk bc df) {sub : Anno} {seat : Option Noun} {gs : GenS M R}
    (hj : GQ env memoF G RG S gs) (ha : AnnoOK G sub) (hf : FormG G fol) (hc : CallOK fol bc) :
    ∃ o g N, (∀ n, N ≤ n → folLoop env memoF n fol sub seat mk bc df gs = some (o, g)) ∧
      GQ env memoF G RG S g ∧ AnnoOK G o.prod := by
  obtain ⟨⟨o, g⟩, N, hN⟩ := ht sub seat gs hj ha hf hc
  exact ⟨o, g, N, hN, hsafe N _ _ _ _ _ _ _ _ _ hj ha hf (hN N (Nat.le_refl N))⟩

/-- **The lookup of a call returns** at a site whose sock is well formed and
loosely tidy: `+fold-dark` returns on it (`foldDark_some_loose`), the folded
identity is a `ResPre`, and the oracle answers the loop begun there. -/
theorem res_ev (hor : ResOracle env memoF G RG S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF) {idT : Ident}
    {gen : GenS M R} (hj : GQ env memoF G RG S gen) (hk : KeyG G idT) (hwf : WellFormed idT.1)
    (htd : TidyLoose idT.1) :
    ∃ r N, (∀ n, N ≤ n → resolveR env memoF n idT gen = some r) ∧ r.1.2.less ≠ Sock.void := by
  obtain ⟨s, hs, ts⟩ := foldDark_some_loose htd
  have hpre : ResPre G (s, idT.2) :=
    ⟨⟨hk.1, sockG_foldDark hk.2.1 hs, foldDark_ne_void hk.2.2 hs⟩, wf_foldDark hwf hs, foldDark_norm hs, ts⟩
  obtain ⟨n0, r0, h0⟩ := hor idT (s, idT.2) gen hj hpre
  have h0' : resolveR env memoF n0 idT gen = some r0 := by
    simp only [resolveR, hs, Option.bind_some]; exact h0
  obtain ⟨⟨F, hc⟩, _⟩ := hj
  exact ⟨r0, n0, fun n hn => resolveR_fuel_le env memoF hn idT gen r0 h0',
    resolve_less env hmF hmN (r := r0.1) (gs' := r0.2) hc hwf hk.2.2 h0'⟩

/-- **The `%2` case returns**: no call, an inlined call (`hinl`), or a call
answered by the oracle with a code requirement. -/
theorem callStep_ev (hor : ResOracle env memoF G RG S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env memoF G RG S)
    {seat mk : Option Noun} {bc df : Bool} {s f : FolOut} {gen : GenS M R}
    (hj : GQ env memoF G RG S gen) (hs : AnnoOK G s.prod) (hf : AnnoOK G f.prod)
    (hinl : ∀ fa fb, mk = none → df = false → bc = false → inlineable (C fa fb) = true →
      FolTot env memoF G RG S (C fa fb) mk bc df) :
    Ev (fun n => callStep (resolveR env memoF n) (folLoop env memoF n) seat mk bc df s f gen) := by
  unfold callStep
  by_cases hv : s.prod.sock = Sock.void ∨ f.prod.sock = Sock.void
  · simp only [if_pos hv]; exact ev_some _
  simp only [if_neg hv]
  have hG0 : SockG G f.prod.sock := hf.2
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
  have hG' : G (C fa fb) := hG0
  by_cases hc : mk = none ∧ df = false ∧ inlineable (C fa fb) = true ∧ safeFolFol f.nomm = true
  · simp only [if_pos hc]
    obtain ⟨o, g, N, hN, -⟩ := tot_safe hsafe (hinl fa fb hc.1 hc.2.1 rfl hc.2.2.1) (sub := s.prod) (seat := seat)
      (gs := { gen with want := Ca.uni gen.want (distribute Cape.yes f.prod.src) }) hj hs
      (formG_of hG hS _ hG') (callOK_false _)
    exact ev_bind hN (ev_some _)
  · simp only [if_neg hc]
    obtain ⟨r, N, hN, hl⟩ := res_ev hor hmF hmN (idT := (s.prod.sock, C fa fb)) hj
      ⟨hG', hs.2, fun e => hv (Or.inl e)⟩ hs.1.1 hs.1.2.1
    refine ev_bind hN ?_
    try dsimp only
    cases hlc : r.1.2.less with
    | void => exact absurd hlc hl
    | mk lc _ => exact ev_some _

/-- **The `%mean` arm returns**: no call, or the call `[2 [0 1] [0 2]]` on the
hint's product, which ends in a `%2` with an answer (`twoSlot_n2`). -/
theorem meanArm_tot (hsafe : FolSafe env memoF G RG S) {tag : Nat} {h : FolOut} {seat mk : Option Noun}
    {gs : GenS M R}
    (hcall : ∀ (sub' : Anno) (gs' : GenS M R), GQ env memoF G RG S gs' → AnnoOK G sub' →
      Ev (fun n => folLoop env memoF n (n3 (A 2) (slot 1) (slot 2)) sub' seat mk false true gs'))
    (hj : GQ env memoF G RG S gs) (hh : AnnoOK G h.prod) :
    ∃ arm ga N, (∀ n, N ≤ n → meanArm (folLoop env memoF n) tag h seat mk false gs = some (arm, ga)) ∧
      GQ env memoF G RG S ga := by
  by_cases hc : tag = Tag.mean ∧ h.saf = false ∧ h.prod.sock ≠ Sock.void
  · have hnc : ¬ ¬ (tag = Tag.mean ∧ h.saf = false ∧ h.prod.sock ≠ Sock.void) := fun h => h hc
    obtain ⟨bat, hpull⟩ : ∃ bat, So.pull h.prod.sock 2 = some bat := by
      unfold So.pull; cases h.prod.sock <;> exact ⟨_, rfl⟩
    by_cases hb : ∃ x y, bat = Sock.mk Cape.yes (C x y)
    · obtain ⟨x, y, rfl⟩ := hb
      obtain ⟨⟨o, g⟩, N, hN⟩ := hcall h.prod gs hj hh
      have e1 : folLoop env memoF N (n3 (A 2) (slot 1) (slot 2)) h.prod seat mk false true gs = some (o, g) :=
        hN N (Nat.le_refl N)
      have hs' := hsafe N _ _ _ _ _ _ _ _ _ hj hh (formG_two_slot 2) e1
      obtain ⟨p, q, b, k, hn2⟩ := twoSlot_n2 e1 hc.2.2 hpull
      obtain ⟨arm, harm⟩ : ∃ arm, meanArm (folLoop env memoF N) tag h seat mk false gs = some (arm, g) := by
        unfold meanArm
        rw [if_neg hnc, hpull, Option.bind_some]
        have hn2' : o.nomm = Nomm.n2 p q (some (b, k)) := hn2
        simp only [e1, Option.bind_some, hn2']
        exact ⟨_, rfl⟩
      exact ⟨arm, g, N, fun n hn => meanArm_le (fun fol sub seat mk bc df gen =>
        folLoop_fuel_le env memoF hn fol sub seat mk bc df gen) tag h seat mk false gs _ harm, hs'.1⟩
    · refine ⟨none, gs, 0, fun n _ => ?_, hj⟩
      unfold meanArm
      rw [if_neg hnc, hpull, Option.bind_some]
      split
      · exact absurd ⟨_, _, rfl⟩ hb
      · rfl
  · exact ⟨none, gs, 0, fun n _ => by unfold meanArm; rw [if_pos hc], hj⟩

end Tot

/-! ## 7. One level of `fol-loop` returns -/

section Step

variable {env : Env R} {memoF : Memo M} {G : Noun → Prop} {RG : R → Prop} {S : List Ident}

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
theorem folStep_ev (hor : ResOracle env memoF G RG S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env memoF G RG S) (hfast : FastOK env RG)
    {fol : Noun} {mk : Option Noun} {bc df : Bool}
    (hgo1 : ∀ fol' mk' bc' df', folW fol' < folW fol → (NoInl fol mk bc df → NoInl fol' mk' bc' df') →
      FolTot env memoF G RG S fol' mk' bc' df')
    (hgo2 : ¬ NoInl fol mk bc df → ∀ fa fb, inlineable (C fa fb) = true → FolTot env memoF G RG S (C fa fb) mk bc df)
    {sub : Anno} {seat : Option Noun} {gs : GenS M R}
    (hj : GQ env memoF G RG S gs) (ha : AnnoOK G sub) (hf : FormG G fol) (hc : CallOK fol bc) :
    Ev (fun n => folStep env (resolveR env memoF n) (folLoop env memoF n) fol sub seat mk bc df gs) := by
  cases hsh : shape fol with
  | cons a b q =>
    obtain rfl := shape_cons hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (C a b) q) mk false df → inlineable (C a b) = true ∧ inlineable q = true :=
      fun hN => inl_cons (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 ha hf.2.2 (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | op0 p =>
    simp only [folStep, hsh]
    by_cases h0 : p = 0
    · simp only [if_pos h0, Option.map_some]; exact ev_some _
    by_cases h1 : p = 1
    · simp only [if_neg h0, if_pos h1, Option.map_some]; exact ev_some _
    obtain ⟨s', hs'⟩ : ∃ s', So.pull sub.sock p = some s' := by
      unfold So.pull; rw [if_neg h0]; cases sub.sock <;> exact ⟨_, rfl⟩
    simp only [if_neg h0, if_neg h1, hs', Option.map_some]; exact ev_some _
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
    obtain ⟨o1, g1, N1, hN1, j1, a1⟩ := tot_safe hsafe (hgo1 (C a b) mk bc df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hni hN).1)) hj ha hf.2.2.2.1 (fun hb => Or.inl (hk hb).1) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, j2, a2⟩ := tot_safe hsafe (hgo1 q mk bc df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hni hN).2)) j1 ha hf.2.2.2.2 (fun hb => Or.inr (Or.inl (hk hb).2)) (seat := seat)
    refine ev_bind hN2 ?_
    exact callStep_ev hor hmF hmN hG hS hsafe j2 a1 a2 fun fa fb hm hd hb hi => hgo2 (by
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
      (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha hf.2.2 (callOK_false _)
      (seat := seat)
    exact ev_bind hN1 (ev_some _)
  | op4 a b =>
    obtain rfl := shape_op4 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    obtain ⟨o1, g1, N1, hN1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha hf.2.2 (callOK_false _)
      (seat := seat)
    exact ev_bind hN1 (ev_some _)
  | op5 a b q =>
    obtain rfl := shape_op5 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 5) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inl rfl) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.2.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 ha hf.2.2.2.2 (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | op6 a b q r =>
    obtain rfl := shape_op6 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 6) (C (C a b) (C q r))) mk false df → inlineable (C a b) = true ∧ inlineable q = true ∧ inlineable r = true := fun hN => inl_six (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.2.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, j2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2.1)) j1 ha hf.2.2.2.2.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN2 ?_
    obtain ⟨o3, g3, N3, hN3, -⟩ := tot_safe hsafe (hgo1 r mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2.2)) j2 ha hf.2.2.2.2.2.2 (callOK_false _) (seat := seat)
    exact ev_bind hN3 (ev_some _)
  | op7 a b q =>
    obtain rfl := shape_op7 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 7) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inr (Or.inl rfl)) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, a1⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.2.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 a1 hf.2.2.2.2 (callOK_false _) (seat := seat)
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
      sub seat gs hj ha (formG_op8 hf) (callOK_false _)
  | op9 p a b =>
    obtain rfl := shape_op9 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    exact hgo1 _ mk false df (by simp only [folW, C, A, slot, n3]; omega)
      (fun hN => absurd (noInl_inl hN (by simp)) (by simp [inlineable]))
      sub seat gs hj ha (formG_op9 hf) (callOK_false _)
  | op10 ax don r1 r2 =>
    obtain rfl := shape_op10 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    by_cases h0 : ax = 0
    · simp only [if_pos h0]; exact ev_some _
    simp only [if_neg h0]
    have hi : NoInl (C (A 10) (C (C (A ax) don) (C r1 r2))) mk false df → inlineable don = true ∧ inlineable (C r1 r2) = true := fun hN => inl_ten (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -⟩ := tot_safe hsafe (hgo1 don mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.2.2.1.2.2 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 (C r1 r2) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 ha hf.2.2.2.2 (callOK_false _) (seat := seat)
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
    · simp only [if_pos hp]
      exact hgo1 _ mk true df (by simp only [folW, C, A, slot, n3, quote]; have := folW_pos (C a b); omega)
        (fun _ => inl_flag (by simp [inlineable, quote]) (Or.inl rfl))
        sub seat gs hj ha (formG_bare hf hp) (fun _ => Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [if_neg hp]
      obtain ⟨o1, g1, N1, hN1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
        (fun hN => Or.inl (by simpa [inlineable] using noInl_inl hN (by simp)))) hj ha hf.2.2.2.2
        (callOK_false _) (seat := seat)
      exact ev_bind hN1 (ev_some _)
  | op11d tag h1 h2 f =>
    obtain rfl := shape_op11d hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 11) (C (C (A tag) (C h1 h2)) f)) mk false df → inlineable (C h1 h2) = true ∧ inlineable f = true := fun hN => inl_hint (noInl_inl hN (by simp))
    have hj0 : GQ env memoF G RG S (spotHint env tag h1 h2 seat gs).2 := by
      unfold GQ; rw [spotHint_st]; exact hj
    obtain ⟨oh, gh, Nh, hNh, jh, ah⟩ := tot_safe hsafe (hgo1 (C h1 h2) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj0 ha hf.2.2.2.1.2.2 (callOK_false _)
      (seat := (spotHint env tag h1 h2 seat gs).1)
    refine ev_bind hNh ?_
    try dsimp only
    by_cases hm : tag = Tag.memo ∧ oh.saf = true ∧ oh.prod.sock ≠ Sock.void
    · simp only [if_pos hm]
      exact hgo1 _ (some oh.prod.sock.data) false df (by simp only [folW, C, A, slot, n3, quote]; have := folW_pos (C h1 h2); omega)
        (fun _ => inl_flag (by simp [inlineable, quote]) (Or.inr (Or.inl (by simp))))
        sub _ gh jh ha (formG_memo hf hm.1) (callOK_false _)
    · simp only [if_neg hm]
      obtain ⟨arm, ga, Na, hNa, ja⟩ := meanArm_tot (tag := tag) (seat := (spotHint env tag h1 h2 seat gs).1) hsafe
        (fun sub' gs' j' a' => hgo1 _ mk false true (by simp only [folW, C, A, slot, n3]; have := folW_pos (C h1 h2); omega)
          (fun _ => inl_flag (by simp [inlineable]) (Or.inr (Or.inr rfl))) sub' _ gs' j' a' (formG_two_slot 2)
          (callOK_false _)) jh ah
      refine ev_bind hNa ?_
      try dsimp only
      obtain ⟨of, gf, Nf, hNf, jf, af⟩ := tot_safe hsafe (hgo1 f mk false df (by simp only [folW, C]; omega)
        (fun hN => Or.inl (hi hN).2)) ja ha hf.2.2.2.2 (callOK_false _) (seat := (spotHint env tag h1 h2 seat gs).1)
      refine ev_bind hNf ?_
      try dsimp only
      obtain ⟨g', hg'⟩ : ∃ g', fastHint env tag oh of gf = some g' := by
        unfold fastHint
        split
        · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp
            (hfast.2 oh.prod.sock of.prod.sock gf.st.regs jf.2.2.2.2.2.2 ah.1.2.1 af.1.2.1)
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
      sub seat gs hj ha (formG_op11c hf) (callOK_false _)
  | op12 a b q =>
    obtain rfl := shape_op12 hsh
    simp only [folStep, hsh]
    have hb := callOK_bc hc (by simp) (by simp) (by simp)
    subst hb
    have hi : NoInl (C (A 12) (C (C a b) q)) mk false df → inlineable (C a b) = true ∧ inlineable q = true := fun hN => inl_bin (Or.inr (Or.inr (Or.inr rfl))) (noInl_inl hN (by simp))
    obtain ⟨o1, g1, N1, hN1, j1, -⟩ := tot_safe hsafe (hgo1 (C a b) mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).1)) hj ha hf.2.2.2.1 (callOK_false _) (seat := seat)
    refine ev_bind hN1 ?_
    obtain ⟨o2, g2, N2, hN2, -⟩ := tot_safe hsafe (hgo1 q mk false df (by simp only [folW, C]; omega)
      (fun hN => Or.inl (hi hN).2)) j1 ha hf.2.2.2.2 (callOK_false _) (seat := seat)
    exact ev_bind hN2 (ev_some _)
  | other => simp only [folStep, hsh]; exact ev_some _

end Step

/-! ## 8. Every call returns, and `FolLocal` -/

section All

variable {env : Env R} {memoF : Memo M} {G : Noun → Prop} {RG : R → Prop} {S : List Ident}

/-- **The calls that never inline return**, by induction on `folW`. -/
theorem folTot_noInl (hor : ResOracle env memoF G RG S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env memoF G RG S) (hfast : FastOK env RG) :
    ∀ w fol mk bc df, folW fol ≤ w → NoInl fol mk bc df → FolTot env memoF G RG S fol mk bc df := by
  intro w
  induction w with
  | zero => intro fol _ _ _ hw; have := folW_pos fol; omega
  | succ w ih =>
    intro fol mk bc df hw hN sub seat gs hj ha hf hc
    refine ev_shift ?_
    simp only [folLoop_succ]
    exact folStep_ev hor hmF hmN hG hS hsafe hfast
      (fun fol' mk' bc' df' hlt himp => ih fol' mk' bc' df' (by omega) (himp hN))
      (fun h => absurd hN h) hj ha hf hc

/-- **Every call returns**, by induction on `folW`, with the inlined calls
from `folTot_noInl`: inlining goes one level deep. -/
theorem folTot_all (hor : ResOracle env memoF G RG S) (hmF : MemoWF memoF) (hmN : MemoNorm memoF)
    (hG : SubC G) (hS : SafC G) (hsafe : FolSafe env memoF G RG S) (hfast : FastOK env RG) :
    ∀ w fol mk bc df, folW fol ≤ w → FolTot env memoF G RG S fol mk bc df := by
  intro w
  induction w with
  | zero => intro fol _ _ _ hw; have := folW_pos fol; omega
  | succ w ih =>
    intro fol mk bc df hw sub seat gs hj ha hf hc
    refine ev_shift ?_
    simp only [folLoop_succ]
    exact folStep_ev hor hmF hmN hG hS hsafe hfast
      (fun fol' mk' bc' df' hlt _ => ih fol' mk' bc' df' (by omega))
      (fun _ fa fb hi => folTot_noInl hor hmF hmN hG hS hsafe hfast _ (C fa fb) mk bc df (Nat.le_refl _) (Or.inl hi))
      hj ha hf hc

end All

/-- **`FolLocal` holds**: `+run` and `fol-loop` return with `resolve` as an
oracle, from the memo invariants and `FastOK` (`+register-fast` returns on
loosely tidy socks at registrations in `RG`, and keeps `RG`).  The end of
`+run` returns too: its two calls of `+fold-dark` are on well-formed socks
(`runDatum_some`). -/
theorem folLocal_holds (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF)
    (hmN : MemoNorm memoF) (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G)
    (hmG : MemoG G memoF) {RG : R → Prop} (hfast : FastOK env RG) : FolLocal env memoF G RG := by
  intro S hor m o st F hc hq hm _
  have hsafe := folLoop_safe env hmF hmT hmN hmI hG hS hmG hfast.1 S
  have hj : GQ env memoF G RG S (genInit o { st with stats := { st.stats with runs := st.stats.runs + 1 } }) :=
    ⟨⟨F, hc.congr rfl rfl rfl rfl rfl rfl rfl⟩, qn_stats st _ hq⟩
  obtain ⟨d0, hd0⟩ := hc.s.mem_g hm
  have hk := hq.2.1.stk_key m hm
  have ha : AnnoOK G ⟨m.1, A 1⟩ :=
    ⟨⟨hc.s.wf_stk hm, tidy_loose (hq.2.2.1.mem hd0).1, trivial⟩, hk.2.1⟩
  have ht := folTot_all hor hmF hmN hG hS hsafe hfast (folW m.2) m.2 none false false (Nat.le_refl _)
  obtain ⟨⟨o', g'⟩, N, hN⟩ := ht ⟨m.1, A 1⟩ none _ hj ha (formG_of hG hS _ hk.1) (callOK_false _)
  have e := hN N (Nat.le_refl N)
  dsimp only at e
  obtain ⟨-, ho'⟩ := hsafe N _ _ _ _ _ _ _ _ _ hj ha (formG_of hG hS _ hk.1) e
  obtain ⟨rd, hrd⟩ := runDatum_some (Treap.has g'.st.moved m) m.1 g'.gen (old := (gitG st.g m).core)
    ho'.1.1 (hc.s.wf_gitG m)
  have hrun : ∃ r, runEnd m (gitG st.g m) o' g' = some r := by
    unfold runEnd
    rw [hrd]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hrun
  exact ⟨N + 1, r, by rw [run_succ]; unfold runStep; dsimp only; rw [e]; exact hr⟩

/-! ## 9. The top theorems -/

/-- **`+ska-callgraph` returns on a good root** from `KruskalBT`, `FastOK`,
the memo invariants and initial registrations in `RG`: `analyze_halts_of` at
the empty stack, with the runs above it from `runHalts_nest`. -/
theorem skaCallgraph_returns (hK : KruskalBT) (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF)
    (hmT : MemoTP memoF) (hmN : MemoNorm memoF) (hmI : MemoNI memoF) (hhe : env.he = Compiler.heSock)
    {As : List Nat} {B : Nat} (hmG : MemoG (NGood As B) memoF) {RG : R → Prop} (hfast : FastOK env RG)
    (root : Ident) (reg : R) (hreg : RG reg)
    (hk : KeyG (NGood As B) root) (hwf : WellFormed root.1) (hnm : NormSock root.1) (htd : Tidy root.1) :
    ∃ n r, skaCallgraph env n root memoF reg = some r := by
  obtain ⟨n, r, h⟩ := analyze_halts_of hK env hmF hmT hmN hmI hhe hmG (S := []) (RG := RG)
    (fun S' _ => runHalts_nest hK env hmF hmT hmN hmI hhe hmG hfast.1
      (runLocal_of (folLocal_holds env hmF hmT hmN hmI (subC_nGood As B) (safC_nGood As B) hmG hfast)
        (resLocal_of env hhe)) S')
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
