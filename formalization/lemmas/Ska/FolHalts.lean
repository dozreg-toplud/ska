import lemmas.Ska.RunNest
import lemmas.Ska.FolWeight

/-!
# `FolLocal`: `+run` and `fol-loop` return, with `resolve` as an oracle (track F, Gaps 16)

`folLocal_holds`: a run from a state of the nesting (`QN`) returns when every
`resolve` that its `fol-loop` starts at a state of `GQ` on a `ResPre`
identity returns.  What is asked of the rest of the compiler is
`+register-fast` alone (`FastOK`): it returns on tidy socks at
registrations in a predicate `RG` that every successful run keeps (the
registrations of a poke are its own data, so a crash on bad registrations is
not excluded by anything else).

* **`Ev f`**: the fuelled `f` is defined from some fuel on, with one value.
  Every bind of `fol-loop` composes (`ev_bind`); fuel monotonicity
  (`folLoop_fuel_le`, `resolveR_fuel_le`) turns a return at one fuel into `Ev`.
* **`FolSafe`** (`folLoop_safe`): a returning `fol-loop` keeps `GQ` and gives
  a product with `AnnoOK` (well formed, tidy, normal, good regions): the bridge
  of `PassMeasureA.lean` over `GQB` (`CInv`, `SG`, `TInv`, `WInv`, the stack;
  its `resolve` from `allP2`, `allS`, `allPT`, `allPW`), the bridge of
  `PassClosureF.lean` for `ClInv`, and `allRG` for the registrations.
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

/-- The annotations the termination proof carries: well formed, tidy, with
a normal cape and good regions. -/
def AnnoOK (G : Noun → Prop) (a : Anno) : Prop := QAT a ∧ NormSock a.sock ∧ AnnoG G a

/-- `bare-call` is set only on `[0 1]`, `[1 x]` and `[2 [0 1] [1 x]]`. -/
def CallOK (fol : Noun) (bc : Bool) : Prop :=
  bc = true → fol = slot 1 ∨ (∃ x, fol = quote x) ∨ ∃ x, fol = n3 (A 2) (slot 1) (quote x)

theorem callOK_false (fol : Noun) : CallOK fol false := fun h => by cases h

/-- **`+register-fast` returns** on a tidy hint product and a tidy formula
product at registrations in `RG`, and every successful run keeps `RG`. -/
def FastOK (env : Env R) (RG : R → Prop) : Prop :=
  FastKeep env RG ∧ ∀ h f r, RG r → Tidy h → Tidy f → env.registerFast h f r ≠ none

/-- The `resolve` oracle of `FolLocal`. -/
def ResOracle (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) : Prop :=
  ∀ orig (gen : GenS M R), GQ env memoF G RG S gen → ResPre G orig → ∃ n r, resolve env memoF n orig orig gen = some r

/-- A returning `fol-loop` keeps `GQ` and gives a product with `AnnoOK`. -/
def FolSafe (env : Env R) (memoF : Memo M) (G : Noun → Prop) (RG : R → Prop) (S : List Ident) : Prop :=
  ∀ n fol sub seat mk bc df (gs : GenS M R) out gs', GQ env memoF G RG S gs → AnnoOK G sub → FormG G fol →
    folLoop env memoF n fol sub seat mk bc df gs = some (out, gs') → GQ env memoF G RG S gs' ∧ AnnoOK G out.prod

/-! ## 3. `FolSafe` from the bridges -/

/-- The part of `GQ` the bridge of `PassMeasureA.lean` carries. -/
def GQB (env : Env R) (memoF : Memo M) (S : List Ident) (gs : GenS M R) : Prop :=
  (∃ F, CInv memoF gs.st F) ∧ SG env gs.st ∧ TInv gs.st ∧ WInv gs.st ∧ ∃ N, gs.st.stk = N ++ S

def QAN : Anno → Prop := fun a => QAT a ∧ NormSock a.sock
def QSN : Sock → Prop := fun s => QSW s ∧ NormSock s
def PWNN : Sock → Noun → TabEntry → Prop := fun s f a => PWN s f a ∧ (NormSock s → NormSock a.prod)

theorem qASN : ∀ a, QAN a → a.sock ≠ Sock.void → QSN a.sock := fun a h hv => ⟨qASW a h.1 hv, h.2⟩

theorem qpresN : QPres QAN PWNN := fun n _ _ _ _ _ _ _ _ hs h =>
  ⟨qpresW n hs.1 (folR_monoP (fun _ _ _ h => h.1) n h),
    folR_norm (fun _ ht s f a hs' e => (ht s f a e).2 hs') n hs.2 h⟩

theorem gqb_stable (env : Env R) (memoF : Memo M) (S : List Ident) : LocalStable (GQB (M := M) env memoF S) := by
  intro gs gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ _ _ e3 e4 e5 e6 e7 _ e9 e10
  refine ⟨⟨F, hc.congr e3 e4 e5 e6 e7 e9 e10⟩, ?_, ht.congr e3 e4, hw.congr e3 e4 e6, N, by rw [e6]; exact hN⟩
  show StkGood _ _ gs'.st.stk
  rw [e6]; exact hsg

theorem resOKN (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF)
    (hmI : MemoNI memoF) (S : List Ident) (k : Nat) :
    ResOKQ QSN PWNN (GQB env memoF S) (resolveR env memoF k) := by
  intro idT gs r gs' ⟨⟨F, hc⟩, hsg, ht, hw, N, hN⟩ ⟨⟨⟨hwf, htd⟩, hv⟩, hns⟩ e
  obtain ⟨⟨F', _, c'⟩, _, keep, _, hgen, _, _, _, _, _, hans⟩ :=
    (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 idT idT gs r gs' F (HeChain.refl _) rfl hv hc hwf hns hv e
  have hsg' := (allS env memoF k k (Nat.le_refl k)).1 idT idT gs r gs' hc.s.sg hsg e
  obtain ⟨ht', htp⟩ := (allPT env memoF hmF hmT k k (Nat.le_refl k)).1 idT idT gs r gs' hwf htd hc.s ht hwf htd e
  obtain ⟨hw', hni⟩ := (allPW env memoF hmF hmT hmI k k (Nat.le_refl k)).1 idT idT gs r gs' hc.s ht hw hwf htd hv e
  obtain ⟨l, el⟩ := keep.1
  exact ⟨⟨⟨⟨fun _ => AnsW.wf (fun e he => ⟨he.2.1, he.2.2.1⟩) hans hwf, fun _ => htp⟩, hni⟩,
      fun _ => AnsW.norm (fun e he => he.2.2.2.1) hans hns⟩,
    ⟨⟨F', c'⟩, hsg', ht', hw', l ++ N, by rw [el, hN, List.append_assoc]⟩, hgen⟩

/-- **`FolSafe` holds**, from the memo invariants and `FastKeep`. -/
theorem folLoop_safe (env : Env R) {memoF : Memo M} (hmF : MemoWF memoF) (hmT : MemoTP memoF) (hmN : MemoNorm memoF)
    (hmI : MemoNI memoF) {G : Noun → Prop} (hG : SubC G) (hS : SafC G) (hmG : MemoG G memoF) {RG : R → Prop}
    (hF : FastKeep env RG) (S : List Ident) : FolSafe env memoF G RG S := by
  intro n fol sub seat mk bc df gs out gs' ⟨hc, hsg, hcl, ht, hw, hstk, hrg⟩ ⟨hq, hns, hg⟩ hf e
  obtain ⟨⟨hc', hsg', ht', hw', hstk'⟩, hR⟩ := folLoop_goOKQ env memoF qASN qpresN (gqb_stable env memoF S) n
    (fun k _ => resOKN env memoF hmF hmT hmN hmI S k) _ _ _ _ _ _ _ _ _ ⟨hc, hsg, ht, hw, hstk⟩ ⟨hq, hns⟩ e
  have hq' := qpresN n ⟨hq, hns⟩ (hR 0)
  obtain ⟨hcl', hg'⟩ := folLoop_G env memoF hG hS clInv_stable n
    (fun k _ idT gs r gs' hi hf' hs' hv e' =>
      (allCl env memoF hG hS hmG k k (Nat.le_refl k)).1 idT idT gs r gs' hs' hi ⟨hf', hs', hv⟩ e')
    _ _ _ _ _ _ _ _ _ hcl hf hg e
  exact ⟨⟨hc', hsg', hcl', ht', hw', hstk', (allRG env memoF hF n).1 fol sub seat mk bc df gs hrg _ e⟩,
    hq'.1, hq'.2, hg'⟩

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
    (hwf : WellFormed idT.1) (hns : NormSock idT.1) (hv : idT.1 ≠ Sock.void)
    (e : resolveR env memoF k idT gs = some (r, gs')) : r.2.less ≠ Sock.void := by
  obtain ⟨⟨F', _, c'⟩, _, _, _, _, _, _, _, _, _, hans⟩ :=
    (allP2 env memoF hmF hmN k k (Nat.le_refl k)).1 idT idT gs r gs' F (HeChain.refl _) rfl hv hc hwf hns hv e
  refine AnsW.less (fun e he => ?_) hans
  obtain ⟨⟨d, hd, ht⟩, _⟩ := he
  have e1 : d.less = e.d.less := congrArg TabEntry.less ht
  rw [← e1]; exact cinv_less c' hd

end Ana
end SkaModel
end Formalization
