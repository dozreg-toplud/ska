import proofs.Link.Interpreter.DireLaws
import proofs.Sound.Interpreter.ArityOf

/-!
# The count of a `%meaf` frame, from the statement about the code of the pokes

`FramePass` (`ChecksParts.lean`) is about a run: the interpreter that counts the arguments of the call of
`+eval-rend` returns what the interpreter without that count returns.  This file proves it from `ArityCode`
(`ArityOf.lean`), the statement with no run in it that gives `ArityPass`.

A `%meaf` frame is pushed by a `%hmp` op with the nouns of its registers, and `ArityCode.site` says of a `%hmp`
what it says of a call: `Cnt` of the bell at the number of registers.  What is proved here is that every `%meaf`
frame of a trace that `+eval-mook` renders was pushed that way:

* `TraceCnt Q tr`: every `%meaf` frame of the trace whose head reads as a bell `a` and whose tail reads as a list
  `vs` has `Q a vs.length`.  It is `TraceDire` of `proofs/Link/Interpreter/DireLaws.lean` with the count.
* `CntLaws poke K P`: the pokes keep `K` and `P st a n`, and every block of the code that a poke answers with has
  `PoleCnt (P st')` of its ops and `FinCnt (P st')` of its terminator.  `ArityCode.laws` gives them.
* `interp_cnt`: under the laws the plain interpreter leaves, from a state with `K`, a state with `K` that keeps
  `P`, and a crash trace with `TraceCnt` there.  The proof is the text of `DireLaws.lean` (`localPole_tr`,
  `execPole_tr`, `execBlob_tr`, `interp_dire`) at the new predicate; the one case that differs is the push of
  `%hmp`.  The interpreters with assertions answer what the plain one answers (`interpH_le`, `interpM_le`), so the
  statement is about them too.
* **`framePass_of_code`**: `ArityCode` gives `FramePass`.  `+eval-top` of the two interpreters is the same
  function; the trace it leaves has `TraceCnt`; at each `%meaf` frame the call without the count is the call with
  it, because `Cnt` of the frame's bell at the length of the frame's list gives the count of the code
  (`ArityCode.ask`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock

/-- **Every `%meaf` frame of the trace holds as many nouns as `Q` says of its bell** (the bell as `+validate-bell`
reads it, the nouns as `+eval-rend` reads them). -/
def TraceCnt (Q : Bell → Nat → Prop) (tr : Trace) : Prop :=
  ∀ fr ∈ tr, fr.1 = Tag.meaf → ∀ hd tl a vs, fr.2 = Noun.cell hd tl → Bell.ofNoun? hd = some a →
    nounList? tl = some vs → Q a vs.length

theorem TraceCnt.nil {Q : Bell → Nat → Prop} : TraceCnt Q [] := fun _ h => by cases h

theorem TraceCnt.mono {Q Q' : Bell → Nat → Prop} (h : ∀ a n, Q a n → Q' a n) {tr : Trace} (ht : TraceCnt Q tr) :
    TraceCnt Q' tr :=
  fun fr hfr hm hd tl a vs e ea ev => h a _ (ht fr hfr hm hd tl a vs e ea ev)

theorem TraceCnt.append {Q : Bell → Nat → Prop} {t u : Trace} (ht : TraceCnt Q t) (hu : TraceCnt Q u) :
    TraceCnt Q (t ++ u) :=
  fun fr hfr => by
    rcases List.mem_append.mp hfr with h | h
    · exact ht fr h
    · exact hu fr h

theorem TraceCnt.cons_other {Q : Bell → Nat → Prop} {fr : Frame} {t : Trace} (h : fr.1 ≠ Tag.meaf)
    (ht : TraceCnt Q t) : TraceCnt Q (fr :: t) := fun fr' hfr hm => by
  rcases List.mem_cons.mp hfr with rfl | h'
  · exact absurd hm h
  · exact ht fr' h' hm

theorem TraceCnt.cons_meaf {Q : Bell → Nat → Prop} {a : Bell} {vs : List Noun} {t : Trace} (h : Q a vs.length)
    (ht : TraceCnt Q t) : TraceCnt Q ((Tag.meaf, C a.toNoun (listNoun id vs)) :: t) :=
  fun fr' hfr hm hd tl a' vs' e ea ev => by
    rcases List.mem_cons.mp hfr with rfl | h'
    · simp only [C, Noun.cell.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [bell_ofNoun_self ea]
      rw [nounList?_listNoun] at ev
      cases ev
      exact h
    · exact ht fr' h' hm hd tl a' vs' e ea ev

theorem TraceCnt.pop {Q : Bell → Nat → Prop} {t t' : Trace} (h : popTrace t = some t') (ht : TraceCnt Q t) :
    TraceCnt Q t' := by
  cases t with
  | nil => simp [popTrace] at h
  | cons fr rest =>
    simp only [popTrace, Option.some.injEq] at h
    subst h
    exact fun fr' hfr => ht fr' (List.mem_cons_of_mem _ hfr)

/-- `+skip` keeps frames of the trace and adds a `%lose` frame. -/
theorem TraceCnt.skip {Q : Bell → Nat → Prop} (lib : Lib) {tr : Trace} (ht : TraceCnt Q tr) :
    TraceCnt Q (skip lib (fun m => (Tag.lose, m)) tr).reverse := by
  intro fr hfr
  rw [List.mem_reverse] at hfr
  unfold SkaModel.skip at hfr
  split at hfr
  · rcases List.mem_append.mp hfr with h | h
    · exact ht fr (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with rfl | h
      · intro hm
        exact absurd hm (by show Tag.lose ≠ Tag.meaf; decide)
      · exact ht fr (List.mem_of_mem_drop h)
  · exact ht fr hfr

/-- The crash trace of `+mink` from the empty trace has no `%meaf` frame. -/
theorem traceCnt_of_good {Q : Bell → Nat → Prop} {tr : Trace} (h : GoodTone [] (Tone.two tr)) : TraceCnt Q tr :=
  fun fr hfr hm => by
    rcases h tr rfl fr hfr with hs | hn
    · exact absurd hm (stopTag_ne_meaf hs)
    · cases hn

theorem PoleCnt.mono {Q Q' : Bell → Nat → Prop} (h : ∀ a n, Q a n → Q' a n) {p : Pole} (hp : PoleCnt Q p) :
    PoleCnt Q' p := by
  cases p <;> first | exact h _ _ hp | exact True.intro

theorem FinCnt.mono {Q Q' : Bell → Nat → Prop} (h : ∀ a n, Q a n → Q' a n) {t : Termin} (ht : FinCnt Q t) :
    FinCnt Q' t := by
  cases t <;> first | exact h _ _ ht | exact True.intro

/-- Every op and the terminator of the block have the counts. -/
def BlobAt (Q : Bell → Nat → Prop) (b : Blob) : Prop := (∀ p ∈ b.body, PoleCnt Q p) ∧ FinCnt Q b.fin

theorem BlobAt.mono {Q Q' : Bell → Nat → Prop} (h : ∀ a n, Q a n → Q' a n) {b : Blob} (hb : BlobAt Q b) :
    BlobAt Q' b :=
  ⟨fun p hp => (hb.1 p hp).mono h, hb.2.mono h⟩

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- Every block of the straight has the counts. -/
def SitesAt (Q : Bell → Nat → Prop) (s : Straight Map) : Prop :=
  ∀ k b, HoonMap.get s.blocks k = some b → BlobAt Q b

theorem SitesAt.mono {Q Q' : Bell → Nat → Prop} (h : ∀ a n, Q a n → Q' a n) {s : Straight Map}
    (hs : SitesAt Q s) : SitesAt Q' s :=
  fun k b hb => (hs k b hb).mono h

/-- **The laws of the count of a frame** about a poke, an invariant `K` of the compiler's state and the counts
`P st` of a state. -/
structure CntLaws (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (P : σ → Bell → Nat → Prop) :
    Prop where
  /-- The two pokes of the interpreter keep `K`. -/
  keep : PokeKeeps poke K
  /-- The straight that a `%dire` or a `%full` poke returns has the counts at the state the poke leaves. -/
  good : ∀ st ov b c new st', K st → DireOrFull ov → poke st ov = some (Prod.ir b c new, st') →
    SitesAt (P st') c
  /-- A count stays across a `%dire` or a `%full` poke. -/
  kept : ∀ st ov p st' a n, K st → DireOrFull ov → poke st ov = some (p, st') → P st a n → P st' a n

/-- **`ArityCode` gives the laws.** -/
theorem ArityCode.laws {poke : σ → Ovum → Option (Prod Map × σ)} {K : σ → Prop}
    {Fit : σ → Straight Map → Prop} {Cnt : σ → Bell → Nat → Prop} (hP : PokeKeeps poke K)
    (hC : ArityCode poke K Fit Cnt) : CntLaws poke K Cnt where
  keep := hP
  good := fun st ov b c new st' hK hov hp k bl hk => by
    have hf : K st' ∧ Fit st' c := by
      rcases hov with ⟨a, m, rfl⟩ | ⟨s, f, rfl⟩
      · refine ⟨hP.dire _ _ _ _ _ hK hp, ?_⟩
        cases m with
        | true => exact (hC.mono _ _ _ _ _ _ hK hp).2
        | false => exact hC.nary _ _ _ _ _ _ hK hp
      · exact ⟨hP.full _ _ _ _ _ hK hp, hC.full _ _ _ _ _ _ _ hK hp⟩
    exact hC.site st' c k bl hf.1 hf.2 hk
  kept := fun st ov p st' a n hK hov hp h => by
    rcases hov with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
    · exact ((hC.cnt a n).dire _ _ _ _ _ ⟨hK, h⟩ hp).2
    · exact ((hC.cnt a n).full _ _ _ _ _ ⟨hK, h⟩ hp).2

/-- Every answer of the oracle, from a state with `K` (a call: at a trace with the counts), leaves a state with
`K` at which every count still holds, and a crash trace with the counts. -/
structure OracleCnt (K : σ → Prop) (P : σ → Bell → Nat → Prop) (O : Oracle σ) : Prop where
  call : ∀ st b m vals t gul ton st', K st → TraceCnt (P st) t → O.call st b m vals t gul = some (ton, st') →
    K st' ∧ (∀ a n, P st a n → P st' a n) ∧ ∀ tr, ton = Tone.two tr → TraceCnt (P st') tr
  nok : ∀ st u f gul ton st', K st → O.nok st u f gul = some (ton, st') →
    K st' ∧ (∀ a n, P st a n → P st' a n) ∧ ∀ tr, ton = Tone.two tr → TraceCnt (P st') tr

theorem trc_ret {Q : Bell → Nat → Prop} {ton : Tone} {rg : Map (Option Noun)} {t' : Trace}
    {r : Tone × Map (Option Noun) × Trace} (h : some (ton, rg, t') = some r) (h1 : TraceCnt Q t')
    (h2 : ∀ tr, ton = Tone.two tr → TraceCnt Q tr) : TraceCnt Q r.2.2 ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt Q tr := by
  cases h
  exact ⟨h1, h2⟩

set_option hygiene false in
/-- The end of a case of `localPole_cnt`: the trace is the one before. -/
macro "lpc_fin" : tactic => `(tactic| first
  | exact trc_ret h ht (fun _ e => by first | (cases e; exact ht) | cases e)
  | (simp at h; done))

/-- **An op that stays in the function keeps the trace good**: a `%hmp` op pushes a `%meaf` frame of its bell with
as many nouns as it has registers, every other push has another tag. -/
theorem localPole_cnt {Q : Bell → Nat → Prop} {lib : Lib} {scry : Noun} {pole : Pole} {regs : Map (Option Noun)}
    {trace : Trace} {r : Tone × Map (Option Noun) × Trace}
    (h : localPole lib scry pole regs trace = some r) (hp : PoleCnt Q pole)
    (ht : TraceCnt Q trace) : TraceCnt Q r.2.2 ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt Q tr := by
  cases pole
  case imm n d => simp only [localPole] at h; lpc_fin
  case mov s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; lpc_fin
  case inc s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lpc_fin
  case con hh t d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; lpc_fin
  case hed s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lpc_fin
  case tal s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lpc_fin
  case cel p =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lpc_fin
  case lob p =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    split at h <;> lpc_fin
  case equ l rr =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; lpc_fin
  case hsp n f => simp only [localPole] at h; lpc_fin
  case hse n f => simp only [localPole] at h; lpc_fin
  case hdp n p f => simp only [localPole] at h; lpc_fin
  case hde n p f => simp only [localPole] at h; lpc_fin
  case htp n p f =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact trc_ret h (TraceCnt.cons_other n.toNat_ne_meaf ht) (fun _ e => by cases e)
  case hmp a v f =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, h⟩ := h
    exact trc_ret h (TraceCnt.cons_meaf (mapM_some_length hvs ▸ hp) ht) (fun _ e => by cases e)
  case hcp n f =>
    simp only [localPole] at h
    exact trc_ret h (TraceCnt.cons_other (fr := (Tag.meac, n)) (by show Tag.meac ≠ Tag.meaf; decide) ht) (fun _ e => by cases e)
  case hte =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨t, hpop, h⟩ := h
    exact trc_ret h (ht.pop hpop) (fun _ e => by cases e)
  case spy e p d =>
    simp only [localPole] at h
    split at h
    · lpc_fin
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ref, _, pax, _, res, _, dr, _, h⟩ := h
      cases dr with
      | block => exact trc_ret h ht (fun _ e => by cases e)
      | hunk =>
        have h2 : TraceCnt Q ((Tag.hunk, C ref pax) :: trace) :=
          TraceCnt.cons_other (fr := (Tag.hunk, C ref pax)) (by show Tag.hunk ≠ Tag.meaf; decide) ht
        exact trc_ret h h2 (fun _ e => by cases e; exact h2)
      | val v => exact trc_ret h ht (fun _ e => by cases e)
  all_goals simp [localPole] at h

/-- **One op**, under an oracle with `OracleCnt`: the state it leaves has `K`, keeps the counts, and the trace it
leaves and its crash trace are good there. -/
theorem execPole_cnt {K : σ → Prop} {P : σ → Bell → Nat → Prop} {O : Oracle σ} (hO : OracleCnt K P O) {lib : Lib}
    {scry : Noun} {st : σ} {pole : Pole} {regs : Map (Option Noun)} {trace : Trace}
    {r : Tone × Map (Option Noun) × Trace × σ} (h : execPole lib O scry st pole regs trace = some r)
    (hK : K st) (hp : PoleCnt (P st) pole) (ht : TraceCnt (P st) trace) :
    K r.2.2.2 ∧ (∀ a n, P st a n → P r.2.2.2 a n) ∧ TraceCnt (P r.2.2.2) r.2.2.1 ∧
      ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2.2.2) tr := by
  have call : ∀ {a : Bell} {m : Bool} {vs : List Noun} {d : Nat},
      ((O.call st a m vs trace scry).bind fun x => afterCall x.2 regs trace d x.1) = some r →
      K r.2.2.2 ∧ (∀ a n, P st a n → P r.2.2.2 a n) ∧ TraceCnt (P r.2.2.2) r.2.2.1 ∧
        ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2.2.2) tr := by
    intro a m vs d h
    obtain ⟨⟨ton, st'⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k1, k2, k3⟩ := hO.call _ _ _ _ _ _ _ _ hK ht hc
    cases ton <;> simp only [afterCall, Option.some.injEq] at h <;> subst h
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e; exact k3 _ rfl⟩
  cases pole
  case nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨vu, _, vf, _, ⟨ton, st'⟩, hn, h⟩ := h
    obtain ⟨k1, k2, k3⟩ := hO.nok _ _ _ _ _ _ hK hn
    cases ton <;> simp only [Option.some.injEq] at h <;> subst h
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e; exact (k3 _ rfl).append (ht.mono k2)⟩
  case cal a v d =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case caf a v d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case cam a v d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csl a s d =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csf a s d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csm a s d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  all_goals
    simp only [execPole, Option.map_eq_some_iff] at h
    obtain ⟨r', hl, rfl⟩ := h
    obtain ⟨l1, l2⟩ := localPole_cnt hl hp ht
    exact ⟨hK, fun _ _ h => h, l1, l2⟩

/-- **A run of a block** of a straight with the counts, under an oracle with `OracleCnt`. -/
theorem execBlob_cnt {K : σ → Prop} {P : σ → Bell → Nat → Prop} {O : Oracle σ} (hO : OracleCnt K P O) {lib : Lib}
    {s : Straight Map} {scry : Noun} :
    ∀ st regs trace b params r, execBlob lib O s scry st regs trace b params = some r →
      K st → SitesAt (P st) s → BlobAt (P st) b → TraceCnt (P st) trace →
      K r.2 ∧ (∀ a n, P st a n → P r.2 a n) ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2) tr := by
  intro st regs trace b params r h
  refine execBlob.partial_correctness lib O s scry
    (fun st _ trace b _ r => K st → SitesAt (P st) s → BlobAt (P st) b → TraceCnt (P st) trace →
      K r.2 ∧ (∀ a n, P st a n → P r.2 a n) ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2) tr) ?_
    st regs trace b params r h
  intro rec ih st regs trace b params r h hK hs hb ht
  simp only [Option.bind_eq_bind] at h
  have hop : ∀ (j : Jmp), ((HoonMap.get s.blocks j.there).bind fun b' =>
      rec st regs trace b' j.args) = some r →
      K r.2 ∧ (∀ a n, P st a n → P r.2 a n) ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2) tr := by
    intro j h
    obtain ⟨b', hg, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ _ _ h hK hs (hs _ _ hg) ht
  have stay : ∀ {ton : Tone}, some (ton, st) = some r → (∀ tr, ton = Tone.two tr → tr = trace) →
      K r.2 ∧ (∀ a n, P st a n → P r.2 a n) ∧ ∀ tr, r.1 = Tone.two tr → TraceCnt (P r.2) tr := by
    intro ton h h2
    cases h
    exact ⟨hK, fun _ _ h => h, fun tr e => by rw [h2 tr e]; exact ht⟩
  split at h
  · obtain ⟨regs', _, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ _ _ h hK hs ⟨hb.1, hb.2⟩ ht
  · split at h
    · rename_i p rest hbody
      obtain ⟨⟨ton, regs', trace', st'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      have hmem : p ∈ b.body := by rw [hbody]; exact List.mem_cons_self
      obtain ⟨k1, k2, k3, k4⟩ := execPole_cnt hO hp hK (hb.1 p hmem) ht
      split at h
      · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        -- the ops left behind the call and its `%rtl` ops are ops of the body
        have hb' : BlobAt (P st') { b with body := y.2 } :=
          BlobAt.mono k2 ⟨fun q hq => hb.1 q (by
            rw [hbody]; exact List.mem_cons_of_mem _ ((takeParts_suffix hy).subset hq)), hb.2⟩
        obtain ⟨j1, j2, j3⟩ := ih _ _ _ _ _ _ h k1 (hs.mono k2) hb' k3
        exact ⟨j1, fun a n ha => j2 a n (k2 a n ha), j3⟩
      · cases h
        exact ⟨k1, k2, k4⟩
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · exact hop _ h
        · split at h
          · exact hop _ h
          · exact stay h (fun _ e => by cases e; rfl)
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact stay h (fun _ e => by cases e)
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact stay h (fun _ e => by cases e)
      · exact stay h (fun _ e => by cases e; rfl)

/-- **The interpreter's own oracle has `OracleCnt`** under the laws. -/
theorem interp_cnt (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets}
    {K : σ → Prop} {P : σ → Bell → Nat → Prop} (hG : CntLaws poke K P) :
    ∀ k, OracleCnt K P (interp lib poke rets k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [interp] at h,
                   fun _ _ _ _ _ _ _ h => by simp [interp] at h⟩
  | succ k ih =>
    constructor
    · intro st b m vals t gul ton st' hK ht h
      simp only [interp, callBody, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, st1⟩, hp, h⟩ := h
      rcases p with _ | ⟨b', c, new⟩ | _
      · simp at h
      · have hov : DireOrFull (Ovum.dire b m) := Or.inl ⟨b, m, rfl⟩
        have k1 := hG.keep.dire _ _ _ _ _ hK hp
        have k2 : ∀ a n, P st a n → P st1 a n := fun a n ha => hG.kept _ _ _ _ a n hK hov hp ha
        have hs := hG.good _ _ _ _ _ _ hK hov hp
        simp only [execEntry, Option.bind_eq_some_iff] at h
        obtain ⟨b0, hb0, h⟩ := h
        obtain ⟨j1, j2, j3⟩ := execBlob_cnt ih _ _ _ _ _ _ h k1 hs (hs _ _ hb0) (ht.mono k2)
        exact ⟨j1, fun a n ha => j2 a n (k2 a n ha), j3⟩
      · simp at h
    · intro st u f gul ton st' hK h
      cases f with
      | atom n =>
        simp only [interp, topBody, Option.some.injEq] at h
        cases h
        exact ⟨hK, fun _ _ h => h, fun _ e => by cases e; exact TraceCnt.nil⟩
      | cell fa fb =>
        simp only [interp, topBody] at h
        split at h
        · obtain ⟨t, hm, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact ⟨hK, fun _ _ h => h, fun tr e => by
            subst e
            exact traceCnt_of_good (minkF_good _ _ _ _ _ _ _ hm)⟩
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, st1⟩, hp, h⟩ := h
        rcases p with _ | ⟨b', c, new⟩ | _
        · simp at h
        · have hov : DireOrFull (Ovum.full u (Noun.cell fa fb)) := Or.inr ⟨u, _, rfl⟩
          have k1 := hG.keep.full _ _ _ _ _ hK hp
          have k2 : ∀ a n, P st a n → P st1 a n := fun a n ha => hG.kept _ _ _ _ a n hK hov hp ha
          have hs := hG.good _ _ _ _ _ _ hK hov hp
          dsimp only at h
          split at h
          · obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · obtain ⟨j1, j2, j3⟩ := execBlob_cnt ih _ _ _ _ _ _ h k1 hs (hs _ _ hb0) TraceCnt.nil
              exact ⟨j1, fun a n ha => j2 a n (k2 a n ha), j3⟩
            · cases h
          · cases h
        · simp at h

/-! ## The frames that `+eval-mook` renders -/

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {K : σ → Prop}
  {Fit : σ → Straight Map → Prop} {Cnt : σ → Bell → Nat → Prop}

/-- **One frame of `+eval-mook`**, of a trace with the counts, from a state with `K`: the call with the count
returns what the call without it returns, and the state behind has `K` and keeps the counts. -/
theorem evalRend_frame (lib : Lib) (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) {k j : Nat} {st : σ}
    {fr : Frame} {r : Noun × σ} (hK : K st)
    (hfr : fr.1 = Tag.meaf → ∀ hd tl a vs, fr.2 = Noun.cell hd tl → Bell.ofNoun? hd = some a →
      nounList? tl = some vs → Cnt st a vs.length)
    (h : evalRend lib (interpM lib poke rets (fun _ => true) k RetMode.answer) j st fr = some r) :
    evalRend lib (interpH lib poke rets (fun _ => true) k RetMode.answer) j st fr = some r ∧
      K r.2 ∧ ∀ a n, Cnt st a n → Cnt r.2 a n := by
  have hL := hC.laws hP
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    cases h
    exact ⟨rfl, hK, fun _ _ h => h⟩
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        have hcnt : Cnt st a vs.length := hfr h2 hh tl a vs hd ha hvs
        have hk := (interp_cnt lib hL k).call _ _ _ _ _ _ _ _ hK TraceCnt.nil
          ((interpM_le lib poke rets (fun _ => true) k RetMode.answer).call _ _ _ _ _ _ _ hc)
        have hcH : (interpH lib poke rets (fun _ => true) k RetMode.answer).call st a false vs [] (A 0) =
            some (ton, st') := by
          cases k with
          | zero => simp [interpM] at hc
          | succ k =>
            exact callBodyH_of_F (fun b c m st1 e => hC.ask st a _ b c m st1 hK hcnt e) hc
        refine ⟨⟨vs, hvs, a, ha, (ton, st'), hcH, h⟩, ?_⟩
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨hk.1, hk.2.1⟩
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by rw [ht]; rfl, hK, fun _ _ h => h⟩

/-- The loop of `+eval-mook` over frames with the counts. -/
theorem evalMookLoop_frame (lib : Lib) (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) {k j : Nat} :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ), K st → TraceCnt (Cnt st) frs →
      evalMookLoop lib (interpM lib poke rets (fun _ => true) k RetMode.answer) j st frs out = some r →
      evalMookLoop lib (interpH lib poke rets (fun _ => true) k RetMode.answer) j st frs out = some r
  | [], _, _, _, _, _, h => h
  | fr :: rest, st, out, r, hK, ht, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := evalRend_frame lib hP hC hK (ht fr List.mem_cons_self) hr
    exact ⟨(tank, st'), h1, evalMookLoop_frame lib hP hC rest st' _ r h2
      (TraceCnt.mono h3 fun fr' hfr' => ht fr' (List.mem_cons_of_mem _ hfr')) h⟩

/-- **The count of a frame, from the statement about the code.** -/
theorem framePass_of_code (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hC : ArityCode poke K Fit Cnt) : FramePass lib poke rets R := by
  unfold FramePass
  have hL := hC.laws hP
  have hnok : ∀ (k : Nat) (st : σ) (u f gul : Noun) (x : Tone × σ),
      (interpM lib poke rets (fun _ => true) k RetMode.own).nok st u f gul = some x →
      (interpH lib poke rets (fun _ => true) k RetMode.own).nok st u f gul = some x := by
    intro k st u f gul x h
    cases k with
    | zero => exact h
    | succ k => exact h
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, hnok k _ _ _ _ _ hk⟩,
    fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  refine ⟨k, ton, st', hnok k _ _ _ _ _ h1, ?_⟩
  obtain ⟨hK', -, htr⟩ := (interp_cnt lib hL k).nok _ _ _ _ _ _ (hR st hr)
    ((interpM_le lib poke rets (fun _ => true) k RetMode.own).nok _ _ _ _ _ h1)
  cases ton with
  | zero p => exact h2
  | one p => exact h2
  | two tr =>
    simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
    obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
    exact ⟨(out, st2), evalMookLoop_frame lib hP hC _ _ _ _ hK' ((htr tr rfl).skip lib) h3, h4⟩

end

end SkaModel
end Formalization
