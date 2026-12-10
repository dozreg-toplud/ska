import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.SccLoopSoftFin
import lemmas.Ska.CompDirectM
import lemmas.Ska.SofModel
import lemmas.Ska.Opt
import lemmas.Ska.CoerceSoft

/-! # `+soft-emit` with tries, `finishLFCS2` (README Gaps 21.20)

`softEmitT` (`SccLoopSoftFin.lean`) gives `none` where `+soft-emit` (line 5323) would make a
try.  `softEmit` here is the whole arm (`%tail` and `%call`, with the ring `rin`; since track I9
the kind `%mean`, `softEmitMean`), line by line:
* `+soft-cut` (line 5610) with `+soft-axis` / `+soft-pair` (lines 5558, 5584) and `+sure-at`
  (line 7682): a cell or `%both` that is not under one place of the callee's subject, or that
  the callee reads first thing, is fetched with `%cel` / `%hed` / `%tal` (registers by `re`);
* the moves of `tops` (`softMoves`) and the tries (`softTriesP`: `%both` cut to its pair);
* `+soft-cons` (`softConsM` of `Ska/CoerceSoft.lean`): the callee's subject in `rub`, from `tops`
  (`+malt`: the last entry wins), the registers of the need, and the sock's data where the need is
  `%none`;
* the subject-version call `pes` (`%jsp` for `%tail`; for `%call` the merge block, `%cal` into
  `plain`, `%csl`), `fail` (`+emit`, a plain `+oo` label);
* `+soft-free` (line 5490; fuel `softFuel`, `2 K + 2` for the `K` blocks of `gen`, which the walk
  never runs out of, `softFreeF_fuel`): on `&` the tries by
  `+mono-try-call` in front of the bond's last hop, on `|` the flag path (`softFlag`, the arm
  `flag` of line 5361 with `+soft-try` line 5517). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The product of `+soft-axis`: `%any`, `%no` or `[%at q]`. -/
inductive SoftAx where
  | any | no | at (q : Nat)
  deriving DecidableEq, Repr

/-- **`+soft-pair`** (line 5584). -/
def softPair : SoftAx → SoftAx → SoftAx
  | SoftAx.no, _ => SoftAx.no
  | _, SoftAx.no => SoftAx.no
  | h, t =>
    let qh : Option Nat := match h with
      | SoftAx.at q => if q > 1 ∧ q % 2 = 0 then some (q / 2) else some 0
      | _ => none
    let qt : Option Nat := match t with
      | SoftAx.at q => if q > 1 ∧ q % 2 = 1 then some (q / 2) else some 0
      | _ => none
    match qh, qt with
    | none, none => SoftAx.any
    | none, some u => if u = 0 then SoftAx.no else SoftAx.at u
    | some u, none => if u = 0 then SoftAx.no else SoftAx.at u
    | some u, some v => if u = 0 then SoftAx.no else if u ≠ v then SoftAx.no else SoftAx.at u

/-- **`+soft-axis`** (line 5558), `axs` as `softAxes` gives it. -/
def softAxis (axs : List (Nat × Nat)) : Need → SoftAx
  | Need.none => SoftAx.any
  | Need.this r => match axs.lookup r with
    | none => SoftAx.no
    | some a => SoftAx.at a
  | Need.pair h t => softPair (softAxis axs h) (softAxis axs t)
  | Need.both r h t =>
    let b := softPair (softAxis axs h) (softAxis axs t)
    match axs.lookup r with
    | none => if b = SoftAx.any then SoftAx.no else b
    | some a => match b with
      | SoftAx.any => SoftAx.at a
      | SoftAx.no => SoftAx.no
      | SoftAx.at q => if q ≠ a then SoftAx.no else b

/-- **`+sure-at`** (line 7682); `none` is a crash (`+cell-sure` on `%void`, `+cap` of `0`). -/
def sureAt (axe : Nat) (sur : NeedOrd) (k : Sock) : Option Bool :=
  if h1 : axe = 1 then cellSure sur k else
  if h0 : axe = 0 then none else
  if cap axe = 2 then sureAt (mas axe) (ordHed sur) (So.hed k)
  else sureAt (mas axe) (ordTel sur) (So.tel k)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- The fetch of a head or tail in `+soft-cut`: nothing when that side has nothing. -/
def softSide (p : Pole) (ops : List Pole) (tops : List (Nat × Nat × Need)) : List Pole :=
  if ops = [] ∧ tops = [] then [] else p :: ops

/-- **`+soft-cut`** (line 5610): `[ops tops]` for the requirement `[src ned]`. -/
def softCutM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    Nat → Need → CM Map (List Pole × List (Nat × Nat × Need))
  | _, Need.none => pure ([], [])
  | src, Need.this r => match axs.lookup r with
    | some q => pure ([], [(q, src, Need.this r)])
    | none => if src = r then crashM else pure ([Pole.mov src r], [])
  | src, Need.pair h t =>
    let go : CM Map (List Pole × List (Nat × Nat × Need)) := do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM axs sur k rh h
      let (ot, tt) ← softCutM axs sur k rt t
      pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)
    match softAxis axs (Need.pair h t) with
    | SoftAx.any => pure ([], [])
    | SoftAx.at q => match sureAt q sur k with
      | none => crashM
      | some false => pure ([], [(q, src, Need.pair h t)])
      | some true => go
    | SoftAx.no => go
  | src, Need.both r h t =>
    let go : CM Map (List Pole × List (Nat × Nat × Need)) :=
      if src = r then crashM else do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM axs sur k rh h
      let (ot, tt) ← softCutM axs sur k rt t
      pure (Pole.mov src r :: Pole.cel src ::
        (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)
    match softAxis axs (Need.both r h t) with
    | SoftAx.any => pure ([], [])
    | SoftAx.at q => match sureAt q sur k with
      | none => crashM
      | some false => pure ([], [(q, src, Need.both r h t)])
      | some true => go
    | SoftAx.no => go

/-- The loop of `+soft-emit` over `req.s` (line 5328). -/
def softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    List (Nat × Need) → List Pole × List (Nat × Nat × Need) → CM Map (List Pole × List (Nat × Nat × Need))
  | [], acc => pure acc
  | (src, ned) :: rest, acc => do
    let (o, t) ← softCutM axs sur k src ned
    softCutsM axs sur k rest (o ++ acc.1, t ++ acc.2)

/-- `tries` (line 5350): the `tops` entries that are cells, a `%both` as its pair. -/
def softTriesP (tops : List (Nat × Nat × Need)) : List (Nat × Nat × Need) :=
  tops.filterMap fun (q, r, ned) => match ned with
    | Need.none => none
    | Need.this _ => none
    | Need.both _ h t => some (q, r, Need.pair h t)
    | n => some (q, r, n)

/-- **`+soft-try`** (line 5517). -/
def softTry (src : Nat) (ned : Need) (pre f nxt : Nat) : CM Map Nat := do
  let out := flattenNeed ned
  let merge ← emit ⟨out ++ [f], [], Termin.hop (jmp0 nxt)⟩
  let tem ← needOrdAllocRegs (needToOrd ned)
  let good ← emit ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], merge⟩⟩
  let zero ← re
  let one ← re
  let bad ← emit ⟨[], [Pole.imm (A 0) zero, Pole.imm (A 1) one],
    Termin.hop ⟨out.map (fun _ => some zero) ++ [some one], merge⟩⟩
  monoTryCall tem good src bad

/-- `n` registers, front to back. -/
def reN : Nat → CM Map (List Nat)
  | 0 => pure []
  | n + 1 => do
    let r ← re
    let rest ← reN n
    pure (r :: rest)

/-- The loop of `flag` over the flopped tries and flags: `[first f]`. -/
def softFlagLoop (f0 : Nat) : List (Nat × Nat × Need) → List Nat → Nat → CM Map (Nat × Nat)
  | [], _, nxt => pure (nxt, f0)
  | (_, r, ned) :: tops, fl :: fla, nxt => do
    let pre := match fla with
      | [] => f0
      | p :: _ => p
    let n ← softTry r ned pre fl nxt
    let (fir, _) ← softFlagLoop f0 tops fla n
    pure (fir, fl)
  | _ :: _, [], _ => crashM

/-- **`flag`** (line 5361): the tries before the bond, the flag tested at its last block. -/
def softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : CM Map Nat := do
  let f0 ← re
  let fla ← reN tries.length
  let (first, f) ← softFlagLoop f0 tries.reverse fla.reverse ht.there
  emir s.head ⟨[], ops ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩
  emir s.last ⟨[], [], Termin.brz f lt (jmp0 fail)⟩
  pure f

/-- The successors `+soft-free` follows. -/
def finNext : Termin → List Nat
  | Termin.hop t => [t.there]
  | Termin.clq _ z o => [z.there, o.there]
  | Termin.eqq _ _ z o => [z.there, o.there]
  | Termin.brn _ z o => [z.there, o.there]
  | Termin.brz _ z o => [z.there, o.there]
  | _ => []

/-- **`+soft-free`** (line 5490) with fuel; `none` is a crash (`+got:by`) or the fuel out. -/
def softFreeF (blocks : Map Blob) (las : Nat) (dfn : List Nat) : Nat → List Nat → List Nat → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => some true
  | n + 1, i :: todo, seen =>
    if i = las ∨ i ∈ seen then softFreeF blocks las dfn n todo seen else
    match HoonMap.get blocks i with
    | none => none
    | some b =>
      if b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) then some false else
      if finNext b.fin = [] then some false else
      softFreeF blocks las dfn n (finNext b.fin ++ todo) (i :: seen)

/-- **The fuel of `+soft-free`**: `2 K + 2` for the `K` keys of the blocks.  The walk visits a block
at most once and pushes at most two successors per visit, so it pops at most `2 K + 1` entries
(`softFreeF_fuel`). -/
def softFuel [HoonMapKeys Map] (bs : Map Blob) : Nat := 2 * (HoonMapKeys.keys bs).length + 2

/-- The potential of the walk of `+soft-free`: the entries left to pop and twice the blocks not
yet seen. -/
def softPot [HoonMapKeys Map] (bs : Map Blob) (todo seen : List Nat) : Nat :=
  todo.length + 2 * ((HoonMapKeys.keys bs).filter fun k => decide (k ∉ seen)).length

theorem finNext_length (t : Termin) : (finNext t).length ≤ 2 := by
  cases t <;> simp [finNext]

theorem filter_len_mono (p q : Nat → Bool) (h : ∀ k, p k = true → q k = true) :
    ∀ l : List Nat, (l.filter p).length ≤ (l.filter q).length
  | [] => by simp
  | y :: ys => by
    have := filter_len_mono p q h ys
    cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> first | omega | (have := h y hp; simp_all)

/-- Seeing one more key that is not yet seen takes one off the count of the unseen. -/
theorem filter_unseen_lt (l : List Nat) (seen : List Nat) (i : Nat) (hi : i ∈ l) (hs : i ∉ seen) :
    (l.filter fun k => decide (k ∉ i :: seen)).length < (l.filter fun k => decide (k ∉ seen)).length := by
  induction l with
  | nil => simp at hi
  | cons y ys ih =>
    have hle := filter_len_mono (fun k => decide (k ∉ i :: seen)) (fun k => decide (k ∉ seen))
      (fun k hk => by simp at hk ⊢; exact hk.2) ys
    rw [List.filter_cons, List.filter_cons]
    by_cases hy : y = i
    · subst hy
      have h1 : decide (y ∉ y :: seen) = false := by simp
      have h2 : decide (y ∉ seen) = true := by simp [hs]
      rw [h1, h2]
      simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
      omega
    · have hi' : i ∈ ys := by
        rcases List.mem_cons.1 hi with e | e
        · exact absurd e.symm hy
        · exact e
      have := ih hi'
      have h1 : decide (y ∉ i :: seen) = decide (y ∉ seen) := by simp [hy]
      rw [h1]
      cases decide (y ∉ seen) <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- One step of the walk at a new block lowers the potential. -/
theorem softPot_step [HoonMapKeys Map] (bs : Map Blob) (i : Nat) (rest seen : List Nat) (b : Blob)
    (hb : HoonMap.get bs i = some b) (hs : i ∉ seen) :
    softPot bs (finNext b.fin ++ rest) (i :: seen) < softPot bs (i :: rest) seen := by
  have hi : i ∈ HoonMapKeys.keys bs := (HoonMapKeys.mem_keys bs i).2 (by simp [hb])
  have hlt := filter_unseen_lt (HoonMapKeys.keys bs) seen i hi hs
  have hn := finNext_length b.fin
  simp only [softPot, List.length_cons, List.length_append]
  omega

/-- **`+soft-free` does not depend on the fuel above the potential** (`softPot`): there the model's
`none` is a missing block (`+got:by`), never the fuel running out. -/
theorem softFreeF_fuel [HoonMapKeys Map] (bs : Map Blob) (las : Nat) (dfn : List Nat) :
    ∀ (F F' : Nat) (todo seen : List Nat), softPot bs todo seen < F → softPot bs todo seen < F' →
      softFreeF bs las dfn F todo seen = softFreeF bs las dfn F' todo seen := by
  intro F
  induction F with
  | zero => intro F' todo seen h; omega
  | succ n ih =>
    intro F' todo seen h h'
    obtain ⟨m, rfl⟩ : ∃ m, F' = m + 1 := ⟨F' - 1, by omega⟩
    cases todo with
    | nil => simp [softFreeF]
    | cons i rest =>
      simp only [softFreeF]
      by_cases hk : i = las ∨ i ∈ seen
      · simp only [hk, if_true]
        exact ih m rest seen (by simp only [softPot, List.length_cons] at h ⊢; omega)
          (by simp only [softPot, List.length_cons] at h' ⊢; omega)
      · simp only [hk, if_false]
        cases hb : HoonMap.get bs i with
        | none => rfl
        | some b =>
          have hp := softPot_step bs i rest seen b hb (fun e => hk (Or.inr e))
          by_cases h1 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
          · simp only [h1, if_true]
          · by_cases h2 : finNext b.fin = []
            · simp only [h1, h2, if_true, Bool.false_eq_true, if_false]
            · simp only [h1, h2, Bool.false_eq_true, if_false]
              exact ih m _ _ (by omega) (by omega)

/-- The start of the walk is below `softFuel`. -/
theorem softPot_start [HoonMapKeys Map] (bs : Map Blob) (o : Nat) : softPot bs [o] [] < softFuel bs := by
  have := List.length_filter_le (fun k => decide (k ∉ ([] : List Nat))) (HoonMapKeys.keys bs)
  simp only [softPot, softFuel, List.length_cons, List.length_nil] at this ⊢
  omega

/-- A block of the form `[~ ~ %hop ~ *]` (asserted), or `[~ * %hop ~ *]` where `body` (the head of a
soft call, where `+crash-need` puts immediates, line 5388): the block and its jump. -/
def hopOf (o : Nat) (body : Bool) : CM Map (Blob × Jmp) := fun g =>
  (HoonMap.get g.blocks o).bind fun b =>
    if b.par = [] ∧ (body = true ∨ b.body = []) then
      match b.fin with
      | Termin.hop t => if t.args = [] then some ((b, t), g) else none
      | _ => none
    else none

/-- A block that is there (`+got:by`). -/
def blobAt (o : Nat) : CM Map Blob := fun g => (HoonMap.get g.blocks o).map fun b => (b, g)

/-- The jump of a `%hop`. -/
def hopJmp : Termin → Option Jmp
  | Termin.hop t => some t
  | _ => Option.none

/-- **The `%mean` branch of `+soft-emit`** (lines 5411 to 5431): a trap whose arm lacks a part is
pushed whole.  `join` takes the pushed noun in `rum`; `fail` makes the trap `rub` (`kon`, of
`+soft-cons`) and pushes it as the plain interpreter does (`%hdp %mean`); the block `plain` of the
prologue (`%hmp`, asserted `[~ * %hop ~ *]`) goes on to `join` with no noun; the tries always take
the flag path (`flag`, the arm of line 5361 at the entry: `softFlag`), and the epilogue `epil`
(asserted `[~ * %hop *]`) takes its pick by the flag: its own block (`epa`, `%hme`) or the pop of
the trap (`epb`, `%hde %mean`).  `aux`, `out`, `plain` are the entry's. -/
def softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (kon : List Pole) (rub : Nat) : CM Map Unit :=
  match aux with
  | Option.none => crashM
  | some (epil, body) => do
    let rum ← re
    let join ← emit ⟨[rum], [], Termin.hop (jmp0 out)⟩
    let fail ← emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
    let pla ← blobAt plain
    if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then crashM else do
    emir plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
    let f ← flag fail
    let epi ← blobAt epil
    if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then crashM else do
    let epa ← emit epi
    let epb ← emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
    emir epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩

/-- **`+soft-emit`** (line 5324), the ring `rin.s` a parameter of the subject-version call of
`%tail` and `%call`: `jumpOpR` / `callOpR` of it (`%jsp` / `%cal` / `%csl` without a ring, `%jsf` /
`%caf` / `%csf` with one, lines 5435 to 5453); the kind `%mean` (2, track I9) by `softEmitMean`. -/
def softEmit [HoonMapKeys Map] (o : Nat) (s : SoftCall) : CM Map Unit :=
  if s.req = [] then pure () else do
  let (opsC, topsC) ← softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], [])
  let ops := opsC ++ softMoves topsC
  let tries := softTriesP topsC
  let (hed, ht) ← hopOf s.head true
  let ops := hed.body ++ ops
  if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else do
  let (_, lt) ← hopOf s.last false
  let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
  let (kon, rub) ← softConsM tom s.ned 1 s.b.less
  if s.kin = 2 then softEmitMean s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) kon rub else do
  let pes ← (if s.kin = 1 then emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
    else if s.kin = 0 then do
      let proOpt ← re
      let proPes ← re
      let merged ← re
      let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
      emir s.plain ⟨[], [match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) proOpt k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
        Termin.hop ⟨[some proOpt], merge⟩⟩
      emit ⟨[], [match s.key with
          | some k => Pole.csm s.b rub proPes k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] proPes],
        Termin.hop ⟨[some proPes], merge⟩⟩
    else crashM : CM Map Nat)
  let fail ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
  let g ← get
  match softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] with
  | none => crashM
  | some false => do
    let _ ← softFlag s ops tries ht lt fail
    pure ()
  | some true => do
    let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
    emir s.head ⟨[], ops, hed.fin⟩
    emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

/-- **The final pass with soft calls, fixed**: `finishLFCS` with `runLCS2` and `+soft-done` by
`softEmit` (`softDone softEmit`), ending at `pes` (`finPes`: `(finish ~)` at `none`, the default;
`+coerce-soft` at the bell and its pessimized need). -/
def finishLFCS2 [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (tapS : Map SoftCall → List (Nat × SoftCall)) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) (pes : Option (Bell × NeedOrd) := Option.none) :
    Option (Straight Map) :=
  (runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit tapS g3).bind fun g3' =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          finPes env.ring pes bak.1 nex.th.there g4

/-! ## The need of a pessimized finish is the pessimized need -/

/-- **The walk of `+coerce-soft` returns a need of the pessimized shape.** -/
theorem coerceSoftW_need : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen Map)
    (r : Need × List (Nat × Need)) (g' : Gen Map), coerceSoftW np ned req g = some (r, g') → needToOrd r.1 = np
  | NeedOrd.none, ned, req, g, r, g', h => by
    unfold coerceSoftW at h
    split at h
    · cases h; rfl
    · cases h
  | NeedOrd.this, ned, req, g, r, g', h => by
    unfold coerceSoftW at h
    cases ned <;> cases h <;> rfl
  | NeedOrd.pair p q, ned, req, g, r, g', h => by
    have go : ∀ (a b : Need) (g0 : Gen Map), ((do
        let (hed, req1) ← coerceSoftW p a req
        let (tel, req2) ← coerceSoftW q b req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2) :
          CM Map (Need × List (Nat × Need))) g0 = some (r, g')) → needToOrd r.1 = NeedOrd.pair p q := by
      intro a b g0 h0
      rw [bind_apply] at h0
      cases e1 : coerceSoftW p a req g0 with
      | none => rw [e1] at h0; cases h0
      | some x1 =>
        obtain ⟨⟨hed, req1⟩, g1⟩ := x1
        rw [e1] at h0
        simp only [Option.bind_some] at h0
        rw [bind_apply] at h0
        cases e2 : coerceSoftW q b req1 g1 with
        | none => rw [e2] at h0; cases h0
        | some x2 =>
          obtain ⟨⟨tel, req2⟩, g2⟩ := x2
          rw [e2] at h0
          simp only [Option.bind_some] at h0
          split at h0
          · cases h0
          · cases h0
            simp only [needToOrd, coerceSoftW_need p a req g0 _ _ e1, coerceSoftW_need q b req1 g1 _ _ e2]
    unfold coerceSoftW at h
    cases ned with
    | none => exact go _ _ _ h
    | pair a b => exact go _ _ _ h
    | this _ => cases h
    | both _ _ _ => cases h
  | NeedOrd.both p q, ned, req, g, r, g', h => by
    have go : ∀ (x : Nat) (a b : Need) (g0 : Gen Map), ((do
        let (hed, req1) ← coerceSoftW p a req
        let (tel, req2) ← coerceSoftW q b req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both x hed tel, req2) :
          CM Map (Need × List (Nat × Need))) g0 = some (r, g')) → needToOrd r.1 = NeedOrd.both p q := by
      intro x a b g0 h0
      rw [bind_apply] at h0
      cases e1 : coerceSoftW p a req g0 with
      | none => rw [e1] at h0; cases h0
      | some x1 =>
        obtain ⟨⟨hed, req1⟩, g1⟩ := x1
        rw [e1] at h0
        simp only [Option.bind_some] at h0
        rw [bind_apply] at h0
        cases e2 : coerceSoftW q b req1 g1 with
        | none => rw [e2] at h0; cases h0
        | some x2 =>
          obtain ⟨⟨tel, req2⟩, g2⟩ := x2
          rw [e2] at h0
          simp only [Option.bind_some] at h0
          split at h0
          · cases h0
          · cases h0
            simp only [needToOrd, coerceSoftW_need p a req g0 _ _ e1, coerceSoftW_need q b req1 g1 _ _ e2]
    unfold coerceSoftW at h
    cases ned with
    | none => exact go _ _ _ _ h
    | this x => exact go _ _ _ _ h
    | pair a b => exact go _ _ _ _ h
    | both x a b => exact go _ _ _ _ h

/-- **`+coerce-soft` returns a need of the pessimized shape.** -/
theorem coerceSoftM_need (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) (g : Gen Map)
    (r : Need × Nat) (g' : Gen Map) (h : coerceSoftM b rin np ned o g = some (r, g')) : needToOrd r.1 = np := by
  unfold coerceSoftM at h
  rw [bind_apply] at h
  cases e1 : coerceSoftW np ned [] g with
  | none => rw [e1] at h; cases h
  | some x1 =>
    obtain ⟨⟨nd, req⟩, g1⟩ := x1
    have hn := coerceSoftW_need np ned [] g _ _ e1
    rw [e1] at h
    simp only [Option.bind_some] at h
    rw [bind_apply] at h
    simp only [get, getThe, MonadStateOf.get, StateT.get, Option.pure_def, Option.bind_some] at h
    by_cases hc : req = [] ∨ g1.drop = true
    · rw [if_pos hc] at h; cases h; exact hn
    · rw [if_neg hc, bind_apply] at h
      cases e2 : softConsM [] nd 1 b.less g1 with
      | none => rw [e2] at h; cases h
      | some x2 =>
        rw [e2] at h
        simp only [Option.bind_some] at h
        rw [bind_apply] at h
        cases e3 : emit ⟨[], x2.1.1, jumpOpR b rin (some x2.1.2) []⟩ x2.2 with
        | none => rw [e3] at h; cases h
        | some x3 =>
          rw [e3] at h
          simp only [Option.bind_some] at h
          rw [bind_apply] at h
          cases e4 : (req.foldlM (fun nxt (x : Nat × Need) => monoTryCall x.2 nxt x.1 x3.1) o : CM Map Nat) x3.2 with
          | none => rw [e4] at h; cases h
          | some x4 => rw [e4] at h; cases h; exact hn

/-- **The straight of a finish at `pes`**: its need is that of the block at `~`, the pessimized
need at one. -/
theorem finPes_need [HoonMapKeys Map] (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need)
    (o : Nat) (g : Gen Map) (s : Straight Map) (h : finPes ring pes ned o g = some s) :
    s.need = (pes.map Prod.snd).getD (needToOrd ned) := by
  cases pes with
  | none => exact SccLoop.toStraightF_need _ _ _ _ s h
  | some p =>
    obtain ⟨b, np⟩ := p
    change (coerceSoftM b (ring b) np ned o g).bind (fun x => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some s at h
    cases e : coerceSoftM b (ring b) np ned o g with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      exact (SccLoop.toStraightF_need _ _ _ _ s h).trans (coerceSoftM_need b (ring b) np ned o g _ _ e)

/-- **The straight of `finishLFCS2` at a pessimized need has that need.** -/
theorem finishLFCS2_pes_need [HoonMapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {b : Bell} {np : NeedOrd} {s : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake (some (b, np)) = some s) : s.need = np := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    obtain ⟨⟨nedF, g2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨⟨u, g3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨g3', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨u2, g4⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact finPes_need _ _ _ _ _ s h

end Comp
end SkaModel
end Formalization
