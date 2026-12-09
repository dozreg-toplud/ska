import lemmas.Ska.RunTotalSix
import lemmas.Ska.CompEnvCongr

/-!
# The soft run returns: `runLCS2` (tracks W10, W11, README Gaps 34)

T's totality (`Ret`, `RunT`, `Post`, `Ska/RunTotal*.lean`) is over any state with a `Gen` part
(`HasGen`); the case texts of `Ska/RawStCases.lean` are proved ONCE over a lift that returns
(`LiftRet`, `consG_ret` ... `n12G_ret`, `Ska/RunTotalCases.lean`).  Here they are put together for
the soft run:

* `HasGen (GenSf Map)` (`.g`, the invariant `SoftHeads`: the head block of every entry of
  `soft.gen` is there, track L1), **`liftRet_liftS`**: `liftS` is a lift that returns.
* The steps the texts leave as parameters, proved: `kerfRet_S`, `finRet_S` (W10), `colRet_S`,
  `wsRet_S`, `shutRet_S` (W11); `+mede` under `%next` (`medeLS_ret`), `%6` under `%next`
  (`sixT_of` at `liftS`, `sixNextLCS_eqT`), `%2` (`callLS_ret`), `%mean` (`meanS_ret`, given the
  trap's need).
* **`SoftCases env nm`**: what is left, a fact of the environment at the nomm (track W12: per
  nomm; it was a field of the environment at every `%mean`): the need of the trap of every
  `%mean` of the nomm is there and accepted by `+need-ord-alloc-regs` (`OrdAlloc`).  The run reads
  it at a `%mean` with no constant (`+callee-need b.nomm`).
* **`runLCS2_ret`**: every run of `runLCS2 env snd sup nm` on a nomm with `RunPre env snd true`
  (the class of the `&` run: a soft call and a `%mean` with no constant are allowed) and
  `SoftCases env nm`, from a state in `%run` mode with `SoftHeads` and a good goal, returns a `Post`
  (`RunT`);
  `runLCS2_done_some`: the `%done` run from the empty state answers.  The cases
  `%cons`, `%3`, `%4`, `%5`, `%6` under `%done` / `%pick`, `%7`, `%10`, `%11`, `%12` are the shared
  lemmas at `liftRet_liftS`; `%0` and `%1` off `%next` are `runLCHR_ret`'s, lifted.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Block `x` is there and untagged, with no parameters, and ends in a `%hop` whose jump has `P`
(track W20: the shapes `+soft-emit` asks of the blocks of a soft entry, `SoftEmitOK`). -/
def UntHop (g : Gen Map) (x : Nat) (P : Jmp → Prop) : Prop :=
  ¬ HasT g x ∧ ∃ b t, HoonMap.get g.blocks x = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ P t

theorem UntHop.hasB {g : Gen Map} {x : Nat} {P : Jmp → Prop} (h : UntHop g x P) : HasB g x := by
  obtain ⟨-, b, -, e, -⟩ := h
  unfold HasB; rw [e]; rfl

/-- (track W27c) The body frame of a step with the frame `FrOff` that keeps the blocks below the old
label counter (`+soft-bond`'s emits, `meanS`'s prologue). -/
theorem FrB.of_off {E : Nat → Prop} {g g' : Gen Map} (f : FrOff E g g')
    (hb : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) : FrB E g g' :=
  ⟨f.bo, fun x b hx hlt ht e => ⟨(f.frm x b hx hlt ht e).1, b, by rw [hb x hlt]; exact e, rfl⟩⟩

/-- `UntHop` along the frame off `E`, at a label below the counter and off `E` (`FrOff.frm`: the
tag stays off, the parameters and the end are kept). -/
theorem UntHop.up {g g' : Gen Map} {x : Nat} {P : Jmp → Prop} {E : Nat → Prop} (h : UntHop g x P)
    (hx : x < g.bo) (hE : ¬ E x) (f : FrOff E g g') : UntHop g' x P := by
  obtain ⟨ht, b, t, e, p, fi, pt⟩ := h
  obtain ⟨ht', b', ops, e', p', f', -⟩ := f.frm x b hE hx ht e
  exact ⟨ht', b', t, e', p'.trans p, f'.trans fi, pt⟩

/-- The block `+emit` just made, with no parameters and a `%hop`, is `UntHop` (no tag: `Below`). -/
theorem untHop_emit {g g' : Gen Map} (hf : Below g) (ht : g'.tags = g.tags) {body : List Pole} {t : Jmp}
    {P : Jmp → Prop} (e : HoonMap.get g'.blocks g.bo = some ⟨[], body, Termin.hop t⟩) (pt : P t) :
    UntHop g' g.bo P :=
  ⟨fun h => by unfold HasT at h; rw [ht] at h; exact Nat.lt_irrefl _ (hf _ (Or.inr h)), _, t, e, rfl, rfl, pt⟩

/-- **What the soft run keeps of an entry `c` from `+soft-new` on** (track L1: the head block is
there; track W19: `kin ≤ 2`, and at kin 0 (`%call` under a goal) `out` is a block; track W20: its
labels are below the label counter, and at kin 2 (`%mean`) the prologue `plain` and the epilogue
have the shapes `SoftEmitOK` asks, the epilogue apart from the prologue; track W22: at kin 0 and 2
the block `plain` is an untagged `%hop` to `out` passing nothing (`jmp0 out`: C3's `plain` / `out`,
EXECUTED by `checks/Ska/DownParSoftCheck.lean`), and the callee's sock is not void, from
`SoftCases`, whose source is `CodeAna`). -/
structure SoftEntP (g : Gen Map) (c : SoftCall) : Prop where
  kin : c.kin ≤ 2
  out : c.kin = 0 → HasB g c.out
  lt : ∀ x, SoftLab c x → x < g.bo
  plain : c.kin = 0 ∨ c.kin = 2 → UntHop g c.plain (· = jmp0 c.out)
  epil : c.kin = 2 → ∃ a body, c.aux = some (a, body) ∧ a ≠ c.plain ∧ UntHop g a fun _ => True
  less : c.b.less ≠ Sock.void
  /-- (track W28b) at kin 0 the block `plain` is the call block: its body holds the `call-op` into
  `pro` (`+soft-new` after `(emit ~ ~[(call-op ~ pro)] %hop ~ out)`; a frame only puts ops in front,
  `FrOff`).  O47's `SoftCntEnt.plain`, EXECUTED by `checks/Ska/SoftCntCheck.lean`. -/
  call : c.kin = 0 → ∃ b sub, HoonMap.get g.blocks c.plain = some b ∧
    callOpR c.b c.rin Option.none Option.none sub c.pro ∈ b.body
  /-- (track W28g) the registers of the need are below the register counter: `+need-ord-alloc-regs`
  takes them just before `+soft-new` (`MeanRub`'s root case, `meanRubLt_of`). -/
  nb : NB g.re c.ned
  /-- (track DF1) at kin 0 the body of `plain` is the `call-op` ALONE, on the registers of the entry's own need
  (`+soft-new` after `(emit ~ ~[(call-op ~ pro)] %hop ~ out)`); every step keeps it by its body frame (`FrB`):
  `plain` is untagged and off the steps' sets, as `last` is (`SoftEntG.lastNil`).  `SoftK1Facts.k0` of
  `Ska/DefFirstRun.lean` reads it where `+soft-done` starts. -/
  callX : c.kin = 0 → ∀ b, HoonMap.get g.blocks c.plain = some b →
    b.body = [callOpR c.b c.rin Option.none Option.none (flattenNeed c.ned) c.pro]
  /-- (track DF1) at kin 1 (`%tail`) `plain` is the tail jump on the registers of the entry's own need, untagged
  (`+soft-new` after `(emit ~ ~ (jump-op ~))`); kept by the frame (`FrOff.frm`) and the body frame (`FrB`).
  `SoftK1Facts.ned` of `Ska/DefFirstRun.lean` was asked for the lack of it. -/
  jmpX : c.kin = 1 → ¬ HasT g c.plain ∧
    HoonMap.get g.blocks c.plain = some ⟨[], [], jumpOpR c.b c.rin Option.none (flattenNeed c.ned)⟩

/-- **What the soft run keeps of an entry `c` at the key `k` after `+soft-bond`** (track W19: the
key is a block; track W20: the head and `last`, the fresh hops of `+soft-bond`, have the shapes
`SoftEmitOK` asks, and the epilogue is apart from both).  Between `+soft-new` and `+soft-bond`
(one step of `callLS`, `meanS`) the entry has only `SoftEntP` (`SoftPend`): its head is the call
block, which at kin 1 ends in a jump. -/
structure SoftEntG (g : Gen Map) (k : Nat) (c : SoftCall) : Prop extends SoftEntP g c where
  /-- (track DF1) some block leads to `plain` (`last`, made at `+soft-bond`; kept by `FrOff.into`): so
  `plain` is not the run's entry, and the finish keeps its body (`callX`). -/
  intoP : Into g c.plain
  /-- (track DF1) `last` hops to `plain` (`+soft-bond` emits `last` as the hop to the goal's target, the call
  block; the frame keeps a block's end). -/
  lastTo : ∀ b t, HoonMap.get g.blocks c.last = some b → b.fin = Termin.hop t → t.there = c.plain
  key : HasB g k
  head : UntHop g c.head fun t => t.args = []
  last : UntHop g c.last fun t => t.args = []
  aux : ∀ a body, c.aux = some (a, body) → a ≠ c.head ∧ a ≠ c.last
  /-- (track W26) the head and `last` are two labels (C6's `EmitPre.ne`, EXECUTED by
  `checks/Ska/DownParDistCheck.lean`): two hops `+soft-bond` emits. -/
  ne : c.head ≠ c.last
  /-- (track W27) some block leads to `last` (the tagged key's hop, made at `+soft-bond`; kept by
  `UpP.into`): so `last` is not the run's entry, which no block leads to (`EntNI`). -/
  into : Into g c.last
  /-- (track W27c) `last`'s body is empty: `+soft-bond` emits it `⟨~ ~ [%hop ..]⟩`, and every step
  keeps it by its body frame (`FrB`, `OkUp`): `last` is untagged and off the steps' sets. -/
  lastNil : ∀ b, HoonMap.get g.blocks c.last = some b → b.body = []
  /-- (track W28b) `plain` is not the head: `+soft-bond` makes the head a fresh hop. -/
  pne : c.plain ≠ c.head
  /-- (track W28c) the head reaches `last` through blocks made since `last` (C4's `hl`, EXECUTED by
  `checks/Ska/DownParEmitCheck.lean`): `+soft-bond` makes `head -> key -> last`, and every step keeps
  old reach (`FrOff.reach`; `+insert-hop` re-points the key through the blocks of its `+fork`).
  Track W28f: through blocks made after `last` (the key `last + 1`, the head `last + 2`), so the path
  passes no block at `last`. -/
  hl : RSince g (c.last + 1) c.head c.last
  /-- (track W28f) the region of the head has no hole: at `+soft-bond` it is the head and the key, and
  every step keeps it (`FrOff.old`, under `BG`). -/
  hf : HF g (c.last + 1) c.head
  /-- (track W28g) the key is the label after `last`, the head the one after the key: `+soft-bond`
  emits `last`, the key, the head in a row. -/
  kl : k = c.last + 1
  hd : c.head = c.last + 2
  /-- (track W28g) the head's region reaches `last` and labels made after it only (made at
  `+soft-bond`: the region is `{head, key, last}`; kept by `FrOff.old`: an old label it reaches now it
  reached before, a new one is above `last`). -/
  conf : ∀ y, RSince g (c.last + 1) c.head y → y = c.last ∨ c.last < y

/-- `SoftEntG` reads no `req` (`+soft-ask` adds to it). -/
theorem SoftEntG.withReq {g : Gen Map} {k : Nat} {c : SoftCall} (h : SoftEntG g k c) (r : List (Nat × Need)) :
    SoftEntG g k { c with req := r } :=
  ⟨⟨h.kin, h.out, h.lt, h.plain, h.epil, h.less, h.call, h.nb, h.callX, h.jmpX⟩, h.intoP, h.lastTo, h.key, h.head, h.last, h.aux, h.ne, h.into, h.lastNil,
    h.pne, h.hl, h.hf, h.kl, h.hd, h.conf⟩

theorem SoftEntG.hasHead {g : Gen Map} {k : Nat} {c : SoftCall} (h : SoftEntG g k c) : HasB g c.head :=
  h.head.hasB

theorem SoftEntP.up {g g' : Gen Map} {c : SoftCall} {E B : Nat → Prop} (h : SoftEntP g c) (f : FrOff E g g')
    (hE : ∀ x, SoftLab c x → ¬ E x) (fb : FrB B g g') (hBp : ¬ B c.plain) : SoftEntP g' c where
  kin := h.kin
  out e := f.blocks _ (h.out e)
  lt x hx := Nat.lt_of_lt_of_le (h.lt x hx) f.bo
  plain e := (h.plain e).up (h.lt _ (Or.inr (Or.inr (Or.inl rfl)))) (hE _ (Or.inr (Or.inr (Or.inl rfl)))) f
  epil e := by
    obtain ⟨a, body, ha, n1, u⟩ := h.epil e
    have hl : SoftLab c a := Or.inr (Or.inr (Or.inr ⟨body, ha⟩))
    exact ⟨a, body, ha, n1, u.up (h.lt a hl) (hE a hl) f⟩
  less := h.less
  call e := by
    obtain ⟨b, sub, eb, hm⟩ := h.call e
    have hl : SoftLab c c.plain := Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨-, b', ops, eb', -, -, hb'⟩ := f.frm _ b (hE _ hl) (h.lt _ hl) (h.plain (Or.inl e)).1 eb
    exact ⟨b', sub, eb', by rw [hb']; exact List.mem_append_right _ hm⟩
  nb := h.nb.mono f.re
  callX e := body_up fb hBp (h.lt _ (Or.inr (Or.inr (Or.inl rfl)))) (h.plain (Or.inl e)).1 (h.plain (Or.inl e)).hasB
    (h.callX e)
  jmpX e := by
    obtain ⟨ht, eb⟩ := h.jmpX e
    have hl : SoftLab c c.plain := Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨ht', b', ops, eb', hp, hf, -⟩ := f.frm _ _ (hE _ hl) (h.lt _ hl) ht eb
    obtain ⟨-, b2, eb2, hb2⟩ := fb.frm _ _ hBp (h.lt _ hl) ht eb
    have hbb : b'.body = [] := by rw [Option.some.inj (eb'.symm.trans eb2)]; exact hb2
    refine ⟨ht', ?_⟩
    rw [eb']
    obtain ⟨p, bd, fi⟩ := b'
    dsimp only at hp hf hbb
    rw [hp, hf, hbb]

theorem SoftEntG.up {g g' : Gen Map} {k : Nat} {c : SoftCall} {E B : Nat → Prop} (h : SoftEntG g k c)
    (f : FrOff E g g') (hE : ∀ x, SoftLab c x → ¬ E x) (fb : FrB B g g') (hB : ¬ B c.last)
    (hBp : ¬ B c.plain) (hbg : BG g) : SoftEntG g' k c :=
  { h.toSoftEntP.up f hE fb hBp with
    intoP := f.into _ h.intoP
    lastTo := fun b' t eb' hf' => by
      obtain ⟨hT, b, t0, eb, -, hf, -⟩ := h.last
      obtain ⟨-, b1, ops, e1, -, f1, -⟩ :=
        f.frm _ b (hE _ (Or.inr (Or.inl rfl))) (h.lt _ (Or.inr (Or.inl rfl))) hT eb
      rw [← Option.some.inj (e1.symm.trans eb'), f1] at hf'
      exact h.lastTo b t eb hf'
    key := f.blocks _ h.key
    head := h.head.up (h.lt _ (Or.inl rfl)) (hE _ (Or.inl rfl)) f
    last := h.last.up (h.lt _ (Or.inr (Or.inl rfl))) (hE _ (Or.inr (Or.inl rfl))) f
    aux := h.aux
    ne := h.ne
    into := f.into _ h.into
    lastNil := body_up fb hB (h.lt _ (Or.inr (Or.inl rfl))) h.last.1 h.last.hasB h.lastNil
    pne := h.pne
    hl := f.reach _ _ _ h.hl
    hf := ((f.old hbg) _ _ (h.lt _ (Or.inl rfl)) h.hf).1
    kl := h.kl
    hd := h.hd
    conf := fun y p => by
      by_cases ly : y < g.bo
      · exact h.conf y (((f.old hbg) _ _ (h.lt _ (Or.inl rfl)) h.hf).2 y ly p)
      · exact Or.inr (Nat.lt_of_lt_of_le (h.lt _ (Or.inr (Or.inl rfl))) (Nat.not_lt.mp ly)) }

/-- **No label is shared by entries at two keys** (track W20; `SoftDisj` of `+soft-done`): every
soft label is a fresh `+emit`. -/
def SoftDisjM (m : Map SoftCall) : Prop :=
  ∀ k c k' c', HoonMap.get m k = some c → HoonMap.get m k' = some c' → k ≠ k' → ∀ x, SoftLab c x → ¬ SoftLab c' x

/-- `SoftDisjM` after `put` of an entry apart from the entries at the other keys. -/
theorem softDisjM_put {m : Map SoftCall} {o : Nat} {c : SoftCall} (hm : SoftDisjM m)
    (hc : ∀ k c', HoonMap.get m k = some c' → k ≠ o → ∀ x, SoftLab c x → ¬ SoftLab c' x) :
    SoftDisjM (HoonMap.put m o c) := by
  intro k1 c1 k2 c2 e1 e2 hk x h1 h2
  simp only [HoonMap.get_put] at e1 e2
  split at e1
  · cases e1
    split at e2
    · rename_i a b; exact hk (a.trans b.symm)
    · rename_i a b; exact hc k2 c2 e2 b x h1 h2
  · split at e2
    · cases e2; rename_i a b; exact hc k1 c1 e1 a x h2 h1
    · exact hm k1 c1 k2 c2 e1 e2 hk x h1 h2

theorem softDisjM_del {m : Map SoftCall} (hm : SoftDisjM m) (o : Nat) : SoftDisjM (HoonMap.del m o) := by
  intro k1 c1 k2 c2 e1 e2
  rw [HoonMap.get_del] at e1 e2
  split at e1
  · cases e1
  · split at e2
    · cases e2
    · exact hm k1 c1 k2 c2 e1 e2

/-- The source registers of the `req` of every entry are below `R` (track W21). -/
def SoftSrc (R : Nat) (m : Map SoftCall) : Prop := ∀ k c, HoonMap.get m k = some c → ∀ p ∈ c.req, p.1 < R

theorem SoftSrc.mono {R R' : Nat} {m : Map SoftCall} (h : SoftSrc R m) (hR : R ≤ R') : SoftSrc R' m :=
  fun k c e p hp => Nat.lt_of_lt_of_le (h k c e p hp) hR

/-- **The region of an entry reaches no label of another** (track W28f; the per-pair fact of
`SoftEmitAsk` (a)): from the head of an entry at a key off `P`, through blocks made since its `last`,
no head, `last`, `plain` or (track W28g) epilogue of the entry at another key is reached.  Every
label `+soft-new` and `+soft-bond` give an entry is fresh, so no block leads to it
(`noInto_emitted`), and a step keeps a hole-free region (`FrOff.old`); the epilogue of a `%mean`,
emitted before the hint's sub-run, is unreachable from the regions that run leaves (`meanS_ret`). -/
def SoftRegApart (P : Nat → Prop) (g : Gen Map) (m : Map SoftCall) : Prop :=
  ∀ k c k' c', HoonMap.get m k = some c → HoonMap.get m k' = some c' → k ≠ k' → ¬ P k →
    ∀ y, RSince g (c.last + 1) c.head y → ¬ SoftLab c' y

/-- `SoftRegApart` at fewer keys. -/
theorem SoftRegApart.mono {P Q : Nat → Prop} {g : Gen Map} {m : Map SoftCall} (h : SoftRegApart P g m)
    (hPQ : ∀ k, P k → Q k) : SoftRegApart Q g m :=
  fun k c k' c' e e' hk hq => h k c k' c' e e' hk fun hp => hq (hPQ k hp)

/-- **`SoftRegApart` along a frame** (under `BG`, from the hole-free regions, `FrOff.old`): a label the
region reaches now is either reached before or new, and the entries' labels are old. -/
theorem SoftRegApart.up {P E : Nat → Prop} {g g' : Gen Map} {m : Map SoftCall} (h : SoftRegApart P g m)
    (f : FrOff E g g') (hb : BG g) (he : ∀ k c, HoonMap.get m k = some c → ¬ P k → HF g (c.last + 1) c.head)
    (hl : ∀ k c, HoonMap.get m k = some c → ∀ x, SoftLab c x → x < g.bo) : SoftRegApart P g' m := by
  intro k c k' c' e e' hk hP y p hy
  by_cases ly : y < g.bo
  · exact h k c k' c' e e' hk hP y (((f.old hb) _ _ (hl k c e _ (Or.inl rfl)) (he k c e hP)).2 y ly p) hy
  · exact ly (hl k' c' e' y hy)

/-- `SoftRegApart` after `put` of an entry with the labels of the one there (`+soft-ask`). -/
theorem SoftRegApart.put_same {P : Nat → Prop} {g : Gen Map} {m : Map SoftCall} {o : Nat} {c0 c : SoftCall}
    (h : SoftRegApart P g m) (e0 : HoonMap.get m o = some c0) (hh : c.head = c0.head) (hl : c.last = c0.last)
    (hp : c.plain = c0.plain) (ha : c.aux = c0.aux) : SoftRegApart P g (HoonMap.put m o c) := by
  have lab : ∀ y, SoftLab c y → SoftLab c0 y := fun y hy => by
    unfold SoftLab at hy ⊢; rw [hh, hl, hp, ha] at hy; exact hy
  intro k c1 k' c2 e1 e2 hk hP y p hy
  simp only [HoonMap.get_put] at e1 e2
  split at e1
  · cases e1; rename_i ek; subst ek
    split at e2
    · rename_i ek'; exact hk ek'.symm
    · rw [hh, hl] at p; exact h _ c0 k' c2 e0 e2 hk hP y p hy
  · split at e2
    · cases e2; rename_i ek'; subst ek'; exact h k c1 _ c0 e1 e0 hk hP y p (lab y hy)
    · exact h k c1 k' c2 e1 e2 hk hP y p hy

/-- **The soft run's invariant off a set `Δ`** (track W20): `Δ` is below the label counter, at
every entry of `soft.gen` `SoftEntG` holds and no label of the entry is in `Δ`, and no label is
shared by two entries; track W21: the source registers of `req` are below the register counter. -/
structure SoftHeads (Δ : Nat → Prop) (s : GenSf Map) : Prop where
  lt : ALt Δ s.g
  ent : ∀ k c, HoonMap.get s.soft k = some c → SoftEntG s.g k c ∧ ∀ x, SoftLab c x → ¬ Δ x
  disj : SoftDisjM s.soft
  src : SoftSrc s.g.re s.soft
  /-- (track W25) every key is a made label off `Δ`, and the source of every requirement is no
  register of its need (`ReqTop`, `topNe_of_not_mem`). -/
  top : ∀ k c, HoonMap.get s.soft k = some c → (k < s.g.bo ∧ ¬ Δ k) ∧ ∀ p ∈ c.req, ¬ NMem p.2 p.1
  /-- (track W28f) the block graph (for `FrOff.old`). -/
  bg : BG s.g
  /-- (track W28f) no entry's region reaches the call labels of another (`SoftEmitAsk` (a)). -/
  apart : SoftRegApart (fun _ => False) s.g s.soft

theorem SoftHeads.mono {Δ Δ' : Nat → Prop} {s : GenSf Map} (h : SoftHeads Δ s) (hs : ∀ x, Δ' x → Δ x) :
    SoftHeads Δ' s :=
  ⟨fun x hx => h.1 x (hs x hx), fun k c e => ⟨(h.2 k c e).1, fun x hx hd => (h.2 k c e).2 x hx (hs x hd)⟩, h.3, h.4,
    fun k c e => ⟨⟨(h.5 k c e).1.1, fun hd => (h.5 k c e).1.2 (hs k hd)⟩, (h.5 k c e).2⟩, h.bg, h.apart⟩

/-- **The keys of `soft.gen` are made labels** (track W24): each has a block (`SoftEntG.key`), and
under `Below` every block is below the label counter. -/
theorem SoftHeads.key_lt {Δ : Nat → Prop} {s : GenSf Map} (h : SoftHeads Δ s) (hb : Below s.g) {k : Nat}
    {c : SoftCall} (e : HoonMap.get s.soft k = some c) : k < s.g.bo :=
  hb k (Or.inl (h.2 k c e).1.key)

/-- **A label not made yet is no soft block** (track W24: the fresh `%bom` of `+collapse-lazy-atom`'s
branches `^` / `%both`). -/
theorem SoftHeads.isSoft_ge {Δ : Nat → Prop} {s : GenSf Map} (h : SoftHeads Δ s) (hb : Below s.g) {o : Nat}
    (ho : s.g.bo ≤ o) : s.isSoft o = false := by
  unfold GenSf.isSoft
  cases e : HoonMap.get s.soft o with
  | none => rfl
  | some c => exact absurd (h.key_lt hb e) (by omega)

#check @SoftHeads.key_lt
#check @SoftHeads.isSoft_ge

/-- The soft run's state has its `Gen` part in `.g` and the invariant `SoftHeads`. -/
instance instHasGenGenSf : HasGen (GenSf Map) Map := ⟨GenSf.g, SoftHeads, SoftHeads.mono⟩

@[simp] theorem hasGen_genSf (s : GenSf Map) : HasGen.gen s = s.g := rfl

/-- The empty `soft.gen` has no entry. -/
theorem softHeads_ofGen (g : Gen Map) (hb : BG g := by exact bg_gen0) : SoftHeads (fun _ => False) (GenSf.ofGen g) := by
  refine ⟨fun _ h => h.elim, fun k c e => ?_, fun k c _ _ e => ?_, fun k c e => ?_, fun k c e => ?_, hb,
    fun k c _ _ e => ?_⟩
  · simp [GenSf.ofGen, HoonMap.get_empty] at e
  · simp [GenSf.ofGen, HoonMap.get_empty] at e
  · simp [GenSf.ofGen, HoonMap.get_empty] at e
  · simp [GenSf.ofGen, HoonMap.get_empty] at e
  · simp [GenSf.ofGen, HoonMap.get_empty] at e

/-- `SoftHeads` over a step that keeps `soft.gen` and has the frame off a part of `Δ` (track W27c: and
the body frame off a set with no entry's `last`). -/
theorem SoftHeads.up {Δ E B : Nat → Prop} {s s' : GenSf Map} (h : SoftHeads Δ s) (hs : s'.soft = s.soft)
    (f : FrOff E s.g s'.g) (hE : ∀ x, E x → Δ x) (fb : FrB B s.g s'.g)
    (hB : ∀ k c, HoonMap.get s.soft k = some c → ¬ B c.last ∧ ¬ B c.plain) : SoftHeads Δ s' :=
  ⟨fun x hx => Nat.lt_of_lt_of_le (h.1 x hx) f.bo, fun k c e => by
    rw [hs] at e
    exact ⟨(h.2 k c e).1.up f (fun x hx hx' => (h.2 k c e).2 x hx (hE x hx')) fb (hB k c e).1 (hB k c e).2 h.bg, (h.2 k c e).2⟩,
    by rw [hs]; exact h.3, by rw [hs]; exact h.4.mono f.re, fun k c e => by
      rw [hs] at e; exact ⟨⟨Nat.lt_of_lt_of_le (h.5 k c e).1.1 f.bo, (h.5 k c e).1.2⟩, (h.5 k c e).2⟩, f.gr h.bg,
    by rw [hs]; exact h.apart.up f h.bg (fun k c e _ => (h.2 k c e).1.hf) fun k c e => (h.2 k c e).1.lt⟩

/-- `SoftHeads` after `put` of an entry that has its facts. -/
theorem softHeads_put {Δ : Nat → Prop} {g : Gen Map} {m : Map SoftCall} {o : Nat} {c : SoftCall} (hA : ALt Δ g)
    (h : ∀ k c', HoonMap.get m k = some c' → SoftEntG g k c' ∧ ∀ x, SoftLab c' x → ¬ Δ x)
    (hc : SoftEntG g o c ∧ ∀ x, SoftLab c x → ¬ Δ x) (hd : SoftDisjM (HoonMap.put m o c))
    (hs : SoftSrc g.re m) (hsc : ∀ p ∈ c.req, p.1 < g.re)
    (ht : ∀ k c', HoonMap.get m k = some c' → (k < g.bo ∧ ¬ Δ k) ∧ ∀ p ∈ c'.req, ¬ NMem p.2 p.1)
    (htc : (o < g.bo ∧ ¬ Δ o) ∧ ∀ p ∈ c.req, ¬ NMem p.2 p.1) (hbg : BG g)
    (hap : SoftRegApart (fun _ => False) g (HoonMap.put m o c)) :
    SoftHeads Δ (⟨g, HoonMap.put m o c⟩ : GenSf Map) := by
  refine ⟨hA, fun k c' e => ?_, hd, fun k c' e => ?_, fun k c' e => ?_, hbg, hap⟩
  all_goals simp only [HoonMap.get_put] at e; split at e
  · rename_i ek; cases e; rw [ek]; exact hc
  · exact h k c' e
  · cases e; exact hsc
  · exact hs k c' e
  · rename_i ek; cases e; rw [ek]; exact htc
  · exact ht k c' e

/-- **The invariant with an entry not yet moved** (track W20): between `+soft-new` and `+soft-bond`
(one step of `callLS`, `meanS`), the entry at the block `cb` has the facts of `SoftEntP`, every
other entry those of `SoftEntG`; no label of an entry is in `Δ`, none is shared by two entries. -/
structure SoftPend (Δ : Nat → Prop) (s : GenSf Map) (cb : Nat) : Prop where
  lt : ALt Δ s.g
  ent : ∀ k c, HoonMap.get s.soft k = some c →
    (k ≠ cb → SoftEntG s.g k c) ∧ SoftEntP s.g c ∧ ∀ x, SoftLab c x → ¬ Δ x
  disj : SoftDisjM s.soft
  src : SoftSrc s.g.re s.soft
  /-- (track W25) every key is a made label off `Δ`, and the source of every requirement is no
  register of its need (`ReqTop`, `topNe_of_not_mem`). -/
  top : ∀ k c, HoonMap.get s.soft k = some c → (k < s.g.bo ∧ ¬ Δ k) ∧ ∀ p ∈ c.req, ¬ NMem p.2 p.1
  /-- (track W28f) the block graph. -/
  bg : BG s.g
  /-- (track W28f) `SoftRegApart` from every entry but the one at `cb`. -/
  apart : SoftRegApart (· = cb) s.g s.soft
  /-- (track DF1) the entry at `cb`, if not yet moved, has `cb` as its `plain` (`+soft-new` puts it so). -/
  pl : ∀ c, HoonMap.get s.soft cb = some c → c.plain = cb

theorem SoftHeads.pend {Δ : Nat → Prop} {s : GenSf Map} (h : SoftHeads Δ s) (cb : Nat)
    (hn : HoonMap.get s.soft cb = Option.none) : SoftPend Δ s cb :=
  ⟨h.1, fun k c e => ⟨fun _ => (h.2 k c e).1, (h.2 k c e).1.toSoftEntP, (h.2 k c e).2⟩, h.3, h.4, h.5, h.bg,
    h.apart.mono fun _ h => h.elim, fun c e => by rw [hn] at e; cases e⟩

/-- With no entry at `cb`, `SoftPend` is `SoftHeads`. -/
theorem SoftPend.heads {Δ : Nat → Prop} {s : GenSf Map} {cb : Nat} (h : SoftPend Δ s cb)
    (hn : HoonMap.get s.soft cb = Option.none) : SoftHeads Δ s :=
  ⟨h.1, fun k c e => ⟨(h.2 k c e).1 (fun hk => by subst hk; rw [hn] at e; cases e), (h.2 k c e).2.2⟩, h.3, h.4, h.5,
    h.bg, fun k c k' c' e e' hk _ => h.apart k c k' c' e e' hk fun hk' => by subst hk'; rw [hn] at e; cases e⟩

theorem SoftPend.mono {Δ Δ' : Nat → Prop} {s : GenSf Map} {cb : Nat} (h : SoftPend Δ s cb) (hs : ∀ x, Δ' x → Δ x) :
    SoftPend Δ' s cb :=
  ⟨fun x hx => h.1 x (hs x hx), fun k c e => ⟨(h.2 k c e).1, (h.2 k c e).2.1,
    fun x hx hd => (h.2 k c e).2.2 x hx (hs x hd)⟩, h.3, h.4,
    fun k c e => ⟨⟨(h.5 k c e).1.1, fun hd => (h.5 k c e).1.2 (hs k hd)⟩, (h.5 k c e).2⟩, h.bg, h.apart, h.pl⟩

/-- **`liftS` is a lift that returns**: the `CM` step on the `Gen` part, `soft.gen` kept; the
labels it makes are new, so no entry reads them. -/
theorem liftRet_liftS : LiftRet (Map := Map) (σ := GenSf Map) (fun m => liftS m) := by
  intro α m s Q h
  obtain ⟨x, g', e, q⟩ := h
  refine ⟨x, ⟨g', s.soft⟩, by show (m s.g).map _ = _; rw [show m s.g = some (x, g') from e]; rfl, q,
    fun {A E} k hE f hfb => ⟨fun y hy => ?_, fun k' c ec =>
      ⟨((k.2 k' c ec).1).up f (fun y hy hy' => (k.2 k' c ec).2 y hy (hE y hy')) (hfb x e).tagged
        (fun hy => (k.2 k' c ec).2 _ (Or.inr (Or.inl rfl)) (hE _ hy))
        (fun hy => (k.2 k' c ec).2 _ (Or.inr (Or.inr (Or.inl rfl))) (hE _ hy)) k.bg, fun y hy hd => ?_⟩, k.3,
      k.4.mono f.re, fun k' c ec => ⟨⟨Nat.lt_of_lt_of_le (k.5 k' c ec).1.1 f.bo, fun hd => hd.elim (k.5 k' c ec).1.2
        fun hd => by have := (k.5 k' c ec).1.1; exact absurd hd.1 (by show ¬ (s.g.bo ≤ k'); omega)⟩, (k.5 k' c ec).2⟩,
      f.gr k.bg, k.apart.up f k.bg (fun k' c ec _ => (k.2 k' c ec).1.hf) fun k' c ec => (k.2 k' c ec).1.lt⟩⟩
  · rcases hy with hy | hy
    · exact Nat.lt_of_lt_of_le (k.1 y hy) f.bo
    · exact hy.2
  · rcases hd with hd | hd
    · exact (k.2 k' c ec).2 y hy hd
    · have := (k.2 k' c ec).1.lt y hy; exact absurd hd.1 (by show ¬ (s.g.bo ≤ y); omega)

/-! ## The soft steps that return (track W10)

`walkLazyS` is the walk of `CMS` (`Ska/SccLoopSoft.lean`), a definition of its own beside
`walkLazy` of `CM`: `walkLazyS_ret` is `walkLazy_ret` for it.  The gate of `kernS` is
`kernGate_ret` at `liftS` (its last step `+soft-ask` at a soft block, `softAsk_ret`, else
`kernTail_ret`). -/

/-- A step that reads the soft test returns where its branch at the current test does. -/
theorem ret_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} {s : GenSf Map} {Q : α → GenSf Map → Prop}
    (h : Ret (k s.isSoft) s Q) : Ret (withSoft k) s Q := h

/-- **`+soft-ask` returns at a soft block**, keeping the `Gen` part, and the heads where its source
register is below the counter (track W21). -/
theorem softAsk_ret {o src : Nat} {ned : Need} {s : GenSf Map} (hs : s.isSoft o = true) :
    Ret (softAsk o src ned) s fun _ s' => s'.g = s.g ∧
      ∀ Δ, SoftHeads Δ s → src < s.g.re → ¬ NMem ned src → SoftHeads Δ s' := by
  by_cases hd : s.g.drop = true
  · exact ⟨(), s, by simp [softAsk, hd], rfl, fun _ h _ _ => h⟩
  · unfold GenSf.isSoft at hs
    cases e : HoonMap.get s.soft o with
    | none => rw [e] at hs; cases hs
    | some c =>
      exact ⟨(), ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩, by simp [softAsk, hd, e], rfl,
        fun _ hk hsr hnm => softHeads_put hk.1 hk.2 ⟨(hk.2 o c e).1.withReq _, (hk.2 o c e).2⟩
          (softDisjM_put hk.3 fun k c' e' hk' => hk.3 o c k c' e e' (Ne.symm hk')) hk.4
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hsr
            · exact hk.4 o c e p hp) hk.5
          ⟨(hk.5 o c e).1, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hnm
            · exact (hk.5 o c e).2 p hp⟩ hk.bg (hk.apart.put_same e rfl rfl rfl rfl)⟩

section WalkS
variable {f : Nat → Sure S → CMS Map Unit} {I : GenSf Map → Prop} {P : Nat → Sure S → Prop}
  (hf : ∀ o s g, P o s → I g → Ret (f o s) g fun _ g' => I g')
include hf

mutual
/-- **`walkLazyS` returns**, keeping an invariant `I`, when its gate does at every node with `P`. -/
theorem walkLazyS_ret : ∀ (o : Nat) (l : Lazy S) (g : GenSf Map), Nodes P o l → I g →
    Ret (walkLazyS f o l) g fun _ g' => I g'
  | o, mk s fk bd, g, hn, hi => by
    unfold walkLazyS
    refine Ret.bind (hf o s g hn.1 hi) fun _ g1 h1 => ?_
    split
    · exact Ret.pure h1
    · refine Ret.bind (walkForksS_ret fk g1 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inr he)) h1) fun _ g2 h2 => ?_
      exact walkBondsS_ret bd g2 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inl he)) h2

theorem walkForksS_ret : ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))) (g : GenSf Map),
    (∀ e ∈ forkEntries fk, P e.1 e.2.sure) → I g → Ret (walkForksS f fk) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkForksS; exact Ret.pure hi
  | ((oy, y), (on, n)) :: rest, g, hn, hi => by
    unfold walkForksS
    have hy : Nodes P oy y := ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    have hnn : Nodes P on n := ⟨hn (on, n) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    refine Ret.bind (walkLazyS_ret oy y g hy hi) fun _ g1 h1 => ?_
    refine Ret.bind (walkLazyS_ret on n g1 hnn h1) fun _ g2 h2 => ?_
    exact walkForksS_ret rest g2 (fun e he => hn e (by simp [forkEntries, he])) h2

theorem walkBondsS_ret : ∀ (bd : List (Nat × Lazy S)) (g : GenSf Map),
    (∀ e ∈ bondEntries bd, P e.1 e.2.sure) → I g → Ret (walkBondsS f bd) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkBondsS; exact Ret.pure hi
  | (o, l) :: rest, g, hn, hi => by
    unfold walkBondsS
    have hl : Nodes P o l := ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩
    refine Ret.bind (walkLazyS_ret o l g hl hi) fun _ g1 h1 => ?_
    exact walkBondsS_ret rest g1 (fun e he => hn e (by simp [bondEntries, he])) h1
end

end WalkS

/-- **`kernS` returns** (as `kern_ret`): at a soft block the gate asks (`+soft-ask`), elsewhere it
is `+kern`'s.  Track W27c: its block is in `Δ` (the ops go into it). -/
theorem kernS_ret {o : Nat} {laz : Lazy S} {g : GenSf Map} (hd : g.g.drop = false)
    (hn : Nodes (fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.g.re) ∧ HasB g.g oL ∧ (oL ≠ o → HasT g.g oL)) o laz)
    (hok : SoftHeads Δ g) (hΔ : Δ o) :
    Ret (kernS o laz) g fun r g' => r = g.g.re ∧ g'.g.drop = false ∧ g.g.re < g'.g.re ∧ Up g.g g'.g ∧ Bod g.g g'.g ∧
      SoftHeads Δ g' := by
  unfold kernS
  refine Ret.bind (liftRet_liftS (ret_re g.g)) fun r g1 e => ?_
  obtain ⟨⟨rfl, hg1⟩, t1⟩ := e
  have hg1' : g1.g = { g.g with re := g.g.re + 1 } := hg1
  have u0 : Up g.g g1.g := by rw [hg1']; exact (OnlyRe.succ g.g).up
  have k1 : HasGen.ok Δ g1 := OkUp.up t1 hok u0.frOff (by fbany)
  have d1 : g1.g.drop = false := u0.drop.trans hd
  have r1 : g1.g.re = g.g.re + 1 := by rw [hg1']
  have bd0 : Bod g.g g1.g := by rw [hg1']; exact Bod.of_eq rfl
  clear hg1 hg1'
  refine Ret.bind (m := (get : CMS Map (GenSf Map))) (Q := fun x g1' => x = g1 ∧ g1' = g1) ⟨g1, g1, rfl, rfl, rfl⟩
    fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (walkLazyS_ret (I := fun g' => g'.g.drop = false ∧ g.g.re < g'.g.re ∧ Up g1.g g'.g ∧ Bod g1.g g'.g ∧
      HasGen.ok Δ g')
    (P := fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.g.re) ∧ HasB g1.g oL ∧ (oL ≠ o → HasT g1.g oL))
    (fun oL s g' hp hi => kernGate_ret liftRet_liftS
      (K := fun ned src => withSoft fun sf => if sf oL then softAsk oL src ned else do
        let ops ← liftS (kernNeed src ned)
        liftS (addOps oL ops))
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 (fun ned src g2 hs s2 b2 d2 r2 u2 bd2 k2 => ?hK) hi) o laz g1
    (nodes_mono (fun oL s h => ⟨h.1, h.2.1, u0.blocks _ h.2.2.1, fun ho => u0.tags _ (h.2.2.2 ho)⟩) hn)
    ⟨d1, by omega, Up.refl _, Bod.of_eq rfl, k1⟩) fun _ g2 h2 => ?fin
  case hK =>
    refine ret_withSoft ?_
    split
    · rename_i hso
      exact (softAsk_ret hso).mono fun _ g' e => by
        show g'.g.drop = false ∧ _ < g'.g.re ∧ Up _ g'.g ∧ Bod _ g'.g ∧ SoftHeads Δ g'
        rw [e.1]; exact ⟨d2, r2, u2, bd2, e.2 _ k2 s2 hs⟩
    · exact kernTail_ret liftRet_liftS hp.2.2.1 hs s2 b2 d2 r2 u2 bd2 k2
        (if h : oL = o then Or.inl (by rw [h]; exact hΔ) else Or.inr (hp.2.2.2 h))
  case fin => exact Ret.pure ⟨rfl, h2.1, h2.2.1, u0.trans h2.2.2.1, bd0.trans h2.2.2.2.1, h2.2.2.2.2⟩

/-- **`kerfS` at the invariant.** -/
theorem kerfRet_S : KerfRet (σ := GenSf Map) (kerfS (S := S) (Map := Map)) := by
  intro Δ π nex g hd hn hok
  obtain ⟨n1, n2⟩ := lok_nodes hn.laz
  unfold kerfS
  refine Ret.bind (liftRet_liftS (emit_ret _ hd (blkN_hop hn.args hn.th))) fun o g1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, r1, bo1, -⟩, t1⟩ := h1
  -- (track W27c) `+kern` writes into the block `+kerf` made: `ok` off it
  refine Ret.bind (kernS_ret (o := g.g.bo) (laz := nex.laz) (u1.drop.trans hd)
    ⟨⟨n1.1.1, by rw [show g1.g.re = g.g.re from r1]; exact n1.1.2, b1, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, by rw [show g1.g.re = g.g.re from r1]; exact (n1.2 e he).2, u1.blocks _ (n2 e he).1,
        fun _ => u1.tags _ (n2 e he).2⟩⟩ (OkUp.grow t1 hok u1.frOff (by fbany))
    (Or.inr ⟨Nat.le_refl _, by simp only [hasGen_genSf] at *; omega⟩)) fun r g2 h2 => ?_
  obtain ⟨rfl, d2, lt2, u2, -, k2⟩ := h2
  exact Ret.pure ⟨u1.trans u2, d2, u2.blocks _ b1, lt2, k2.mono fun _ => Or.inl⟩

/-- **`lazyShutS` at the invariant** (as `lazyShut_ret`). -/
theorem lazyShutS_ret {π : Nat → Nat} {o : Nat} {laz : Lazy S} {g : GenSf Map} (hd : g.g.drop = false)
    (hb : HasB g.g o) (hn : LOK π g.g laz) (hok : SoftHeads Δ g) (hΔ : Δ o) :
    Ret (lazyShutS o laz) g fun l g' => Up g.g g'.g ∧ g'.g.drop = false ∧ LOK π g'.g l ∧ SoftHeads Δ g' := by
  unfold lazyShutS
  refine ret_withSoft ?_
  split
  · exact Ret.pure ⟨Up.refl _, hd, hn, hok⟩
  · obtain ⟨n1, n2⟩ := lok_nodes hn
    refine Ret.bind (kernS_ret (o := o) hd ⟨⟨n1.1.1, n1.1.2, hb, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, (n1.2 e he).2, (n2 e he).1, fun _ => (n2 e he).2⟩⟩ hok hΔ) fun r g' h => ?_
    obtain ⟨rfl, d, lt, u, -, k⟩ := h
    exact Ret.pure ⟨u, d, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt⟩, k⟩

/-- **The tail of `%6` of the soft run at the invariant.** -/
theorem finRet_S : FinRet (σ := GenSf Map) (Raw.finS (S := S) (Map := Map)) := by
  intro Δ π nexC lz g d7 nC Lz7 hok
  unfold Raw.finS
  refine ret_withSoft ?_
  split
  · exact (liftRet_liftS.ok (copyN_ret d7 nC Lz7) hok (fun _ _ q => q.1.frOff)
      (fb_copyL fun e he => Or.inr ((lok_nodes nC.laz).2 e he).2)).mono
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2, h.1.2.2.2⟩
  · refine Ret.bind (liftRet_liftS (emit_ret _ d7 (blkN_hop nC.args nC.th))) fun o g8 h8 => ?_
    obtain ⟨⟨rfl, u8, b8, r8, bo8, -⟩, t8⟩ := h8
    have d8 := u8.drop.trans d7
    -- (track W27c) `+lazy-shut` writes into the test block: `ok` off it
    refine Ret.bind (lazyShutS_ret d8 b8 (Lz7.up u8) (OkUp.grow t8 hok u8.frOff (by fbany))
      (Or.inr ⟨Nat.le_refl _, by simp only [hasGen_genSf] at *; omega⟩)) fun lz' g9 h9 => ?_
    obtain ⟨u9, d9, l9, k9⟩ := h9
    exact (liftRet_liftS.ok (copyN_ret (a := ⟨nexC.laz, jmp0 g.g.bo⟩) d9 ⟨rfl, u9.blocks _ b8, (nC.laz.up u8).up u9, ntat_eb (eb_lwf nC.laz) (Nat.le_refl _)⟩
      l9) k9 (fun _ _ q => q.1.frOff) (fb_copyL fun e he => Or.inr ((lok_nodes ((nC.laz.up u8).up u9)).2 e he).2)).mono
      fun nex g' h => ⟨(u8.trans u9).trans h.1.1, h.1.2.1, h.1.2.2.1, h.2.mono fun _ => Or.inl,
        h.1.2.2.2.pre (u8.trans u9)⟩

/-! ## `+mede` and `+collapse-lazy-atom` of the soft run (track W11)

`medeLS` and `collapseLazyAtomLS` are the texts `medeLT` / `collapseLT` (`Ska/RunTotal.lean`) at
`liftS`, `walkLazyS` and `crashNeedS`: their lemmas are the shared ones at `liftRet_liftS`,
`walkRet_lazyS`, `crashNeedS_ret`. -/

theorem walkRet_lazyS : WalkRet (S := S) (walkLazyS (Map := Map)) := fun hf => walkLazyS_ret hf

/-- A lifted step returns as the step does, and keeps `soft.gen`. -/
theorem liftS_soft {α : Type} {m : CM Map α} {s : GenSf Map} {Q : α → Gen Map → Prop} (h : Ret m s.g Q) :
    Ret (liftS m) s fun x s' => Q x s'.g ∧ s'.soft = s.soft := by
  obtain ⟨x, g', e, q⟩ := h
  exact ⟨x, ⟨g', s.soft⟩, by show (m s.g).map _ = _; rw [e]; rfl, q, rfl⟩

/-- **`+crash-need` of the soft run returns** where the block is there: at a soft block it asks
(`+soft-ask`), its `%imm` of an atom in the head block of the entry (track L1: there by
`SoftHeads`), elsewhere it is `crashNeed`. -/
theorem crashNeedS_ret : CrashRet (σ := GenSf Map) (crashNeedS (Map := Map)) := by
  intro Δ o atom ned s hb ho hp hn hok
  cases atom with
  | inr p =>
    unfold crashNeedS
    refine ret_withSoft ?_
    split
    · rename_i hso
      -- (track W25) at a soft block the register is off the need: a block in `Δ` is no key
      exact (softAsk_ret hso).mono fun _ s' e => ⟨by show Up s.g s'.g; rw [e.1]; exact Up.refl _,
        e.2 _ hok (hp p rfl).1 ((hp p rfl).2.resolve_right fun hΔ => by
          obtain ⟨c, ec⟩ := Option.isSome_iff_exists.mp (show (HoonMap.get s.soft o).isSome = true from hso)
          exact (hok.5 o c ec).1.2 hΔ)⟩
    · exact (liftRet_liftS.ok (crashNeed_ret (Δ := Δ) o (Sum.inr p) ned s.g hb ho hp hn trivial) hok
        (fun _ _ q => q.1.frOff) (fb_crashNeed _ _ ho)).mono
        fun _ _ h => ⟨h.1.1, h.2⟩
  | inl n =>
    unfold crashNeedS
    refine Ret.bind (liftS_soft (ret_re s.g)) fun r s1 e => ?_
    obtain ⟨⟨rfl, e1⟩, so1⟩ := e
    have u1 : Up s.g s1.g := by rw [e1]; exact (OnlyRe.succ _).up
    have k1 : SoftHeads Δ s1 := SoftHeads.up hok so1 u1.fr (fun _ h => h.elim)
      (FrB.of_eq (E := fun _ => False) (g := s.g) (g' := s1.g) (by rw [e1]) (by rw [e1]) (by rw [e1])) fun _ _ _ => ⟨id, id⟩
    refine ret_withSoft ?_
    split
    · rename_i hso
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.mp (show (HoonMap.get s1.soft o).isSome = true from hso)
      refine Ret.bind (Q := fun h s1' => h = c.head ∧ s1' = s1)
        ⟨c.head, s1, by show (HoonMap.get s1.soft o).map _ = _; rw [ec]; rfl, rfl, rfl⟩ fun h s1' e => ?_
      obtain ⟨rfl, rfl⟩ := e
      refine Ret.bind (liftS_soft ((addOps_ret (k1.2 o c ec).1.hasHead _).spec fun _ _ e =>
        frB_addOps (E := (· = c.head)) e (Or.inl rfl))) fun _ s2 h2 => ?_
      obtain ⟨⟨q2, fb2⟩, so2⟩ := h2
      have hso2 : s2.isSoft o = true := by unfold GenSf.isSoft at hso ⊢; rw [so2]; exact hso
      -- (track W27c) the head is no entry's `last`: its own (`SoftEntG.ne`), nor another's (`SoftDisjM`)
      exact (softAsk_ret hso2).mono fun _ s' e =>
        ⟨by show Up s.g s'.g; rw [e.1]; exact u1.trans q2.1, e.2 _ (SoftHeads.up k1 so2 q2.1.fr (fun _ h => h.elim) fb2
          fun k' c' e' => ⟨fun h => by
            by_cases hk : o = k'
            · subst hk; rw [ec] at e'; cases e'; exact (k1.2 o c ec).1.ne h.symm
            · exact k1.3 o c k' c' ec e' hk c.head (Or.inl rfl) (by rw [← h]; exact Or.inr (Or.inl rfl)), fun h => by
            by_cases hk : o = k'
            · subst hk; rw [ec] at e'; cases e'; exact (k1.2 o c ec).1.pne h
            · exact k1.3 o c k' c' ec e' hk c.head (Or.inl rfl) (by rw [← h]; exact Or.inr (Or.inr (Or.inl rfl)))⟩)
          (Nat.lt_of_lt_of_le (by rw [e1]; exact Nat.lt_succ_self _) q2.1.re)
          (fun hx => Nat.lt_irrefl _ (hn _ rfl _ hx))⟩
    · exact (liftRet_liftS.ok (addOps_ret (u1.blocks _ hb) _) k1 (fun _ _ q => q.1.frOff)
        (FB.addOps' _ (ho.imp id (u1.tags _)))).mono
        fun _ s2 h2 => ⟨u1.trans h2.1.1, h2.2⟩

/-- `medeLoopS` is the text at `CMS`. -/
theorem medeLoopS_eqT (o : Nat) : ∀ (ned : Need) (som : Noun),
    (medeLoopS o som ned : CMS Map Unit) = medeLoopT (fun m => liftS m) crashNeedS o som ned := by
  intro ned
  induction ned with
  | none => intro som; simp only [medeLoopS, medeLoopT]
  | this r => intro som; simp only [medeLoopS, medeLoopT]
  | pair p q ihp ihq => intro som; cases som <;> simp only [medeLoopS, medeLoopT, ihp, ihq]
  | both r h t ihh iht => intro som; cases som <;> simp only [medeLoopS, medeLoopT, ihh, iht]

theorem medeLS_eqT (th : Jmp) (som : Noun) (laz : Lazy S) :
    (medeLS th som laz : CMS Map Nat) = medeLT (fun m => liftS m) walkLazyS crashNeedS th som laz := by
  unfold medeLS medeLT
  simp only [medeLoopS_eqT]
  rfl

theorem collapseLazyAtomLS_eqT : (collapseLazyAtomLS : NextL S → CMS Map (Option (Nat × Nat))) =
    collapseLT (fun m => liftS m) walkLazyS crashNeedS := rfl

/-- **`+collapse-lazy-atom` of the soft run at the invariant** (was the field `col` of
`SoftCases`). -/
theorem colRet_S : ColRet (σ := GenSf Map) (collapseLazyAtomLS (S := S) (Map := Map)) := by
  rw [collapseLazyAtomLS_eqT]
  exact fun π nex g hd hn hok => collapseN_ret liftRet_liftS walkRet_lazyS crashNeedS_ret hd hn hok

/-- **`+mede` of the soft run returns a fresh label** (track W21): the block it emits, then only
ops in front of bodies and soft asks. -/
theorem medeLS_newE {th : Jmp} {som : Noun} {laz : Lazy S} {s s' : GenSf Map} {o : Nat} (hd : s.g.drop = false)
    (hb : BlkN s.g ⟨[], [], Termin.hop th⟩) (e : (medeLS th som laz : CMS Map Nat) s = some (o, s')) :
    NewE s.g o s'.g := by
  unfold medeLS at e
  obtain ⟨o1, s1, e1, e⟩ := sbind_some e
  obtain ⟨e1, -⟩ := liftS_run e1
  obtain ⟨rfl, -, -, -, -, -, b1, n1⟩ := (emit_ret _ hd hb).at e1
  obtain ⟨t, s2, e2, e⟩ := sbind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e2 : some (s1, s1) = some (t, s2)))
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact newE_emitted hb b1 n1
  · obtain ⟨u, s3, e3, e⟩ := sbind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact (newE_emitted hb b1 n1).quiet ((Raw.qs_walkLazyS (fun o s => Raw.QuietOn.bind'
      (Raw.QuietOn.liftS (qm_sureRequireLook s)) fun ned => Raw.qs_medeLoopS o som ned) _ _).q _ _ _ e3)

/-- **`+mede` of the soft run at the invariant** (was the field `mede` of `SoftCases`); its label is
fresh (track W21). -/
theorem medeLS_ret (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (k : Noun) (s : GenSf Map) (hd : s.g.drop = false)
    (hn : NOK π s.g ⟨laz, th⟩) (hok : SoftHeads Δ s) :
    Ret (medeLS th k laz) s fun o s' => (Up s.g s'.g ∧ s'.g.drop = false ∧ HasB s'.g o ∧ SoftHeads Δ s') ∧
      NewE s.g o s'.g := by
  refine Ret.spec ?_ fun o s' e => medeLS_newE hd (blkN_hop hn.args hn.th) e
  rw [medeLS_eqT]
  exact medeN_ret liftRet_liftS walkRet_lazyS crashNeedS_ret (nex := ⟨laz, th⟩) k hd hn hok

/-! ## The case `%2` of the soft run (track W11)

`callLS`: the indirect call is `callNoneT` at `liftS` / `kerfS`; the direct call with no key puts
its entry (`+soft-new`, the `Gen` part kept) and, at a soft block, `+soft-bond` moves it to a new
tagged hop (`softBond_ret`); the memo-keyed call is `keyBlockS`. -/

/-- The labels of the entry `+soft-new` puts: its block, and the epilogue. -/
theorem softLab_new {x o kin pro out : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd}
    {aux : Option (Nat × Noun)} {r : List (Nat × Need)}
    (h : SoftLab (⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, r⟩ : SoftCall) x) :
    x = o ∨ ∃ body, aux = some (x, body) := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- `+soft-new` keeps the `Gen` part, and puts its entry with the facts of `SoftEntP` (`SoftPend`
at its block): `kin ≤ 2`, at kin 0 `out` is a block, its labels (the block and the epilogue) are
below the label counter and off `Δ`, and at kin 2 the block and the epilogue have their shapes. -/
theorem softNew_ret {o kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} (s : GenSf Map) (hok : SoftHeads Δ s) (hk : kin ≤ 2)
    (hout : kin = 0 → HasB s.g out) (ho : o < s.g.bo) (hoΔ : ¬ Δ o)
    (haux : ∀ a body, aux = some (a, body) → a < s.g.bo ∧ ¬ Δ a)
    (hpl : kin = 0 ∨ kin = 2 → UntHop s.g o (· = jmp0 out))
    (hep : kin = 2 → ∃ a body, aux = some (a, body) ∧ a ≠ o ∧ UntHop s.g a fun _ => True) (hless : b.less ≠ Sock.void)
    (hcall : kin = 0 → ∃ bl sub, HoonMap.get s.g.blocks o = some bl ∧ callOpR b rin Option.none Option.none sub pro ∈ bl.body)
    (hcallX : kin = 0 → ∀ bl, HoonMap.get s.g.blocks o = some bl →
      bl.body = [callOpR b rin Option.none Option.none (flattenNeed ned) pro])
    (hjmpX : kin = 1 → ¬ HasT s.g o ∧
      HoonMap.get s.g.blocks o = some ⟨[], [], jumpOpR b rin Option.none (flattenNeed ned)⟩)
    (hnew : ∀ k c x, HoonMap.get s.soft k = some c → SoftLab c x → x ≠ o ∧ ∀ body, aux ≠ some (x, body))
    (hni : NoInto s.g o)
    (hepi : ∀ k c a body, HoonMap.get s.soft k = some c → aux = some (a, body) → ¬ RSince s.g (c.last + 1) c.head a)
    (hnb : NB s.g.re ned) :
    Ret (softNew o kin b rin ned sur pro out aux) s fun _ s' => s'.g = s.g ∧ SoftPend Δ s' o := by
  refine ⟨(), _, rfl, rfl, hok.1, fun k c e => ?_, softDisjM_put hok.3 fun k c' e' _ x hx hx' => ?_,
    fun k c e => ?_, fun k c e => ?_, hok.bg, ?apart,
    fun c e => by rw [HoonMap.get_put, if_pos rfl] at e; cases e; rfl⟩
  case apart =>
    -- (track W28f) no block leads to the new entry's block `o`, and no old head is `o`; (track W28g)
    -- no old region reaches the epilogue (`hepi`)
    intro k c k' c' e e' hk hP y p hy
    simp only [HoonMap.get_put] at e e'
    split at e
    · rename_i ek; exact absurd ek hP
    · split at e'
      · cases e'
        rcases softLab_new hy with rfl | ⟨body, hb⟩
        · exact (hnew k c c.head e (Or.inl rfl)).1 (RSince.of_noInto hni p)
        · exact hepi k c y body e hb p
      · exact hok.apart k c k' c' e e' hk (fun h => h.elim) y p hy
  rotate_left 2
  · simp only [HoonMap.get_put] at e
    split at e
    · cases e; exact fun p hp => by cases hp
    · exact hok.4 k c e
  · simp only [HoonMap.get_put] at e
    split at e
    · rename_i ek; cases e; rw [ek]; exact ⟨⟨ho, hoΔ⟩, fun p hp => by cases hp⟩
    · exact hok.5 k c e
  · simp only [HoonMap.get_put] at e
    split at e
    · rename_i ek
      cases e
      refine ⟨fun h => absurd ek h, ⟨hk, hout, fun x hx => ?_, hpl, hep, hless, hcall, hnb, hcallX, hjmpX⟩, fun x hx => ?_⟩
      · rcases softLab_new hx with rfl | ⟨body, h⟩
        · exact ho
        · exact (haux x body h).1
      · rcases softLab_new hx with rfl | ⟨body, h⟩
        · exact hoΔ
        · exact (haux x body h).2
    · exact ⟨fun _ => (hok.2 k c e).1, (hok.2 k c e).1.toSoftEntP, (hok.2 k c e).2⟩
  · rcases softLab_new hx with rfl | ⟨body, h⟩
    · exact (hnew k c' _ e' hx').1 rfl
    · exact (hnew k c' x e' hx').2 body h

/-- **`+soft-bond` at the invariant**, at a block with a soft entry not yet moved (`SoftPend`):
three hops, the middle one tagged and holding the need in a bond; the entry moves to the middle hop,
its head the first hop and its `last` the third (fresh, untagged, `%hop` with no arguments), so every
entry has `SoftEntG` again (track W20). -/
theorem softBond_ret {π : Nat → Nat} {nex : NextL S} {region : List Nat} {s : GenSf Map} (hd : s.g.drop = false)
    (hf : Below s.g) (hn : NOK π s.g nex) (hs : s.isSoft nex.th.there = true) (hok : SoftPend Δ s nex.th.there) :
    Ret (softBond nex region) s fun nex' s' => Up s.g s'.g ∧ s'.g.drop = false ∧ NOK π s'.g nex' ∧ SoftHeads Δ s' := by
  unfold softBond
  refine Ret.bind (liftS_soft (emit_ret _ hd (blkN_hop hn.args hn.th))) fun l s1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, r1, bo1, t1, e1, ne1⟩, so1⟩ := h1
  have d1 := u1.drop.trans hd
  refine Ret.bind (liftS_soft (emit_ret _ d1 (blkN_hop rfl b1))) fun o s2 h2 => ?_
  obtain ⟨⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩, so2⟩ := h2
  have d2 := u2.drop.trans d1
  refine Ret.bind (liftS_soft (emit_ret _ d2 (blkN_hop rfl b2))) fun h s3 h3 => ?_
  obtain ⟨⟨rfl, u3, b3, r3, bo3, t3, e3, ne3⟩, so3⟩ := h3
  have d3 := u3.drop.trans d2
  refine Ret.bind (liftS_soft ((setTag_ret s1.g.bo region s3.g).spec fun _ _ e =>
    setTag_frOff (E := fun x => x = s1.g.bo) e rfl)) fun _ s4 h4 => ?_
  obtain ⟨⟨⟨u4, r4, bo4, t4, e4, -⟩, F4⟩, so4⟩ := h4
  have hs4 : (HoonMap.get s4.soft nex.th.there).isSome = true := by
    unfold GenSf.isSoft at hs; rw [so4, so3, so2, so1]; exact hs
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.mp hs4
  have u : Up s.g s4.g := u4 s.g ((u1.trans u2).trans u3) (by omega) (by omega)
  have eo : HoonMap.get s4.g.blocks s1.g.bo = some ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [e4, ne3 _ (by omega), e2]
  have lab : Lab s4.g s1.g.bo :=
    ⟨by unfold HasB; rw [eo]; rfl, t4 d3, by omega, ⟨_, eo, rfl, _, rfl⟩⟩
  have eh : HoonMap.get s4.g.blocks s2.g.bo = some ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩ := by rw [e4]; exact e3
  have hl := (lwf_iff _).mp (hn.laz.up u)
  have bh : HasB s4.g s2.g.bo := by unfold HasB; rw [e4]; exact b3
  refine ⟨_, ⟨s4.g, _⟩, by show (HoonMap.get s4.soft nex.th.there).map _ = _; rw [ec]; rfl, ?_⟩
  refine ⟨u, u.drop.trans hd, ⟨rfl, bh, ?_, ntat_none rfl _⟩, ?_⟩
  · show LWf _ _ _ _
    rw [lwf_mk, BWf, BWf]
    exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, lok_ofSure hl.1, trivial⟩
  · -- the entry moved to the middle hop, its head the new hop `h`, its `last` the new hop `l`; the
    -- other entries kept
    have ec' : HoonMap.get s.soft nex.th.there = some c := by rw [so4, so3, so2, so1] at ec; exact ec
    obtain ⟨-, P, A⟩ := hok.2 _ c ec'
    have hA := hok.1
    have P' : SoftEntP s4.g c := P.up u.fr (fun _ _ => id)
      (FrB.of_off u.fr fun x hx => by rw [e4, ne3 _ (by omega), ne2 _ (by omega), ne1 _ (by omega)]) id
    have B2 : Below s2.g := u2.below (u1.below hf)
    have U3 : UntHop s4.g s2.g.bo fun t => t.args = [] :=
      (untHop_emit (P := fun t => t.args = []) B2 t3 e3 rfl).up (by omega) (by omega) F4
    have U1 : UntHop s4.g s.g.bo fun t => t.args = [] :=
      (((untHop_emit hf t1 e1 hn.args).up (by omega) id u2.fr).up (by omega) id u3.fr).up (by omega) (by omega) F4
    refine softHeads_put (fun x hx => Nat.lt_of_lt_of_le (hA x hx) u.bo) (fun k c' e' => ?_)
      ⟨⟨⟨P'.kin, P'.out, fun x hx => ?_, P'.plain, P'.epil, P'.less, P'.call, P'.nb, P'.callX, P'.jmpX⟩,
        ⟨s.g.bo, _, by omega, by rw [e4, ne3 _ (by omega), ne2 _ (by omega)]; exact e1, nex.th,
          by simp [finTs, finJumps], (hok.pl c ec').symm⟩,
        (fun b t eb hf => by
          change HoonMap.get s4.g.blocks s.g.bo = some b at eb
          rw [e4, ne3 _ (by omega), ne2 _ (by omega), e1] at eb; cases eb
          obtain rfl := Termin.hop.inj hf
          exact (hok.pl c ec').symm), lab.1, U3, U1, fun a body ha => ?_,
        fun h => by change s2.g.bo = s.g.bo at h; omega,
        ⟨s1.g.bo, _, by omega, eo, jmp0 s.g.bo, by simp [finTs, finJumps], rfl⟩,
        fun b eb => by
          change HoonMap.get s4.g.blocks s.g.bo = some b at eb
          rw [e4, ne3 _ (by omega), ne2 _ (by omega), e1] at eb; cases eb; rfl,
        fun h => by
          have := P.lt _ (Or.inr (Or.inr (Or.inl rfl))); change c.plain = s2.g.bo at h; omega,
        show RSince s4.g (s.g.bo + 1) s2.g.bo s.g.bo from
          RSince.hop (b := ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩) (by omega) (by omega) (by rw [e4]; exact e3) rfl
            (RSince.hop (x := s1.g.bo) (b := ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩) (by omega) (by omega) eo rfl
              (RSince.refl _)),
        show HF s4.g (s.g.bo + 1) s2.g.bo from fun y p hL => by
          rcases RSince.hop_inv eh rfl p with rfl | p
          · exact ⟨by omega, by unfold HasB; rw [eh]; rfl⟩
          · rcases RSince.hop_inv eo rfl p with rfl | p
            · exact ⟨by omega, lab.1⟩
            · have := RSince.stay (show s.g.bo < s.g.bo + 1 by omega) p; omega,
        show s1.g.bo = s.g.bo + 1 by omega, show s2.g.bo = s.g.bo + 2 by omega,
        show ∀ y, RSince s4.g (s.g.bo + 1) s2.g.bo y → y = s.g.bo ∨ s.g.bo < y from fun y p => by
          rcases RSince.hop_inv eh rfl p with rfl | p
          · exact Or.inr (by omega)
          · rcases RSince.hop_inv eo rfl p with rfl | p
            · exact Or.inr (by omega)
            · exact Or.inl (RSince.stay (show s.g.bo < s.g.bo + 1 by omega) p)⟩,
        fun x hx hx' => ?_⟩ (softDisjM_put (softDisjM_del (by rw [so4, so3, so2, so1]; exact hok.3) _)
          fun k c'' e'' hk x hx hx' => ?_)
        (fun k c' e' p hp => by
          rw [HoonMap.get_del] at e'
          split at e'
          · cases e'
          · exact Nat.lt_of_lt_of_le (hok.4 k c' (by rw [so4, so3, so2, so1] at e'; exact e') p hp) u.re)
        (fun p hp => Nat.lt_of_lt_of_le (hok.4 _ c ec' p hp) u.re)
        (fun k c' e' => by
          rw [HoonMap.get_del] at e'
          split at e'
          · cases e'
          · have t := hok.5 k c' (by rw [so4, so3, so2, so1] at e'; exact e')
            exact ⟨⟨Nat.lt_of_lt_of_le t.1.1 u.bo, t.1.2⟩, t.2⟩)
        ⟨⟨by omega, fun h => by have := hA _ h; omega⟩, (hok.5 _ c ec').2⟩ (u.gr hok.bg) ?apart
    case apart =>
      -- (track W28f) an old region is the same, below `s.g.bo`; the moved entry's region is fresh
      have hbelow : ∀ x, x < s.g.bo → HoonMap.get s4.g.blocks x = HoonMap.get s.g.blocks x := fun x hx => by
        rw [e4, ne3 _ (by omega), ne2 _ (by omega), ne1 _ (by omega)]
      have hnew : ∀ y, RSince s4.g (s.g.bo + 1) s2.g.bo y → s.g.bo ≤ y := fun y p => by
        rcases RSince.hop_inv eh rfl p with rfl | p
        · omega
        · rcases RSince.hop_inv eo rfl p with rfl | p
          · omega
          · have := RSince.stay (show s.g.bo < s.g.bo + 1 by omega) p; omega
      intro k c1 k' c2 e1 e2 hk _ y p hy
      simp only [HoonMap.get_put, HoonMap.get_del] at e1 e2
      split at e1
      · cases e1
        have hy' := hnew y p
        split at e2
        · rename_i a b; exact hk (a.trans b.symm)
        · split at e2
          · cases e2
          · have := (hok.2 k' c2 (by rw [so4, so3, so2, so1] at e2; exact e2)).2.1.lt y hy
            change s.g.bo ≤ y at hy'; omega
      · split at e1
        · cases e1
        · rename_i hk1 hkc
          have E1 : HoonMap.get s.soft k = some c1 := by rw [so4, so3, so2, so1] at e1; exact e1
          have G1 := (hok.2 k c1 E1).1 hkc
          have p0 : RSince s.g (c1.last + 1) c1.head y := RSince.back_below hbelow G1.hf p
          have ly : y < s.g.bo := RSince.lt_bo hok.bg (G1.lt _ (Or.inl rfl)) p0
          split at e2
          · cases e2
            rcases hy with h | h | h | h
            · change y = s2.g.bo at h; omega
            · change y = s.g.bo at h; omega
            · exact hok.apart k c1 _ c E1 ec' hkc hkc y p0 (Or.inr (Or.inr (Or.inl h)))
            · exact hok.apart k c1 _ c E1 ec' hkc hkc y p0 (Or.inr (Or.inr (Or.inr h)))
          · split at e2
            · cases e2
            · rename_i hk2 hkc2
              exact hok.apart k c1 k' c2 E1 (by rw [so4, so3, so2, so1] at e2; exact e2) hk hkc y p0 hy
    · rw [HoonMap.get_del] at e'
      split at e'
      · cases e'
      · rename_i hk
        have e'' := hok.2 k c' (by rw [so4, so3, so2, so1] at e'; exact e')
        exact ⟨(e''.1 hk).up u.fr (fun _ _ => id)
          (FrB.of_off u.fr fun x hx => by rw [e4, ne3 _ (by omega), ne2 _ (by omega), ne1 _ (by omega)]) id id hok.bg,
          e''.2.2⟩
    · rcases hx with h | h | h | ⟨body, h⟩
      · subst h; show s2.g.bo < s4.g.bo; omega
      · subst h; show s.g.bo < s4.g.bo; omega
      · subst h; exact P'.lt _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact P'.lt x (Or.inr (Or.inr (Or.inr ⟨body, h⟩)))
    · have := P.lt a (Or.inr (Or.inr (Or.inr ⟨body, ha⟩)))
      exact ⟨fun h => by change a = s2.g.bo at h; omega, fun h => by change a = s.g.bo at h; omega⟩
    · have hl : x < s.g.bo → False := fun hl => by
        rcases hx with h | h | h | ⟨body, h⟩
        · subst h; change s2.g.bo < s.g.bo at hl; omega
        · subst h; change s.g.bo < s.g.bo at hl; omega
        · subst h; exact A _ (Or.inr (Or.inr (Or.inl rfl))) hx'
        · exact A x (Or.inr (Or.inr (Or.inr ⟨body, h⟩))) hx'
      exact hl (hA x hx')
    · -- the moved entry is apart from the others: its new labels are fresh, the rest were the entry's
      rw [HoonMap.get_del] at e''
      split at e''
      · cases e''
      · rename_i hkc
        have e3 : HoonMap.get s.soft k = some c'' := by rw [so4, so3, so2, so1] at e''; exact e''
        have lt'' := (hok.2 k c'' e3).2.1.lt x hx'
        rcases hx with h | h | h | ⟨body, h⟩
        · subst h; change s2.g.bo < s.g.bo at lt''; omega
        · subst h; change s.g.bo < s.g.bo at lt''; omega
        · exact hok.3 _ c k c'' ec' e3 (Ne.symm hkc) x (Or.inr (Or.inr (Or.inl h))) hx'
        · exact hok.3 _ c k c'' ec' e3 (Ne.symm hkc) x (Or.inr (Or.inr (Or.inr ⟨body, h⟩))) hx'

/-- **The case `%2` of the soft run returns**, from the totality of the runs of its parts, where
every direct callee has its need by the memo key, accepted by `+need-ord-alloc-regs` (`CallPre` at
`mono` `&`); track W22: and the callee's sock is not void (`SoftCases`), for the entry. -/
theorem callLS_ret {env : CallEnv} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} {p q : Nomm}
    (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hnb : ∀ b key, info = some (b, key) → ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb)
    (hv : ∀ b key, info = some (b, key) → b.less ≠ Sock.void) :
    RunT (callLS env rp rq p q info sup) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold callLS
  cases info with
  | none => exact callNoneT liftRet_liftS kerfRet_S hp hq hh hd hf hx hg hok
  | some bk =>
    obtain ⟨b, key⟩ := bk
    obtain ⟨nb, enb, anb⟩ := hnb b key rfl
    have hvb := hv b key rfl
    -- the tail after the argument's `next`
    have tail : ∀ (nexArg : NextL S) (g3 : GenSf Map), Up g.g g3.g → g3.g.drop = false → NOK π g3.g nexArg →
        SoftHeads Δ g3 → Ret (tailM (fun m => liftS m) env.cod rp p region (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S)) nexArg.laz) g3
          (Post Δ π (GoalT goal) g) :=
      fun nexArg g3 u3 d3 n3 k3 =>
        (tailT liftRet_liftS hp hh d3 (u3.below hf) (u3.bgx hx)
          (optRunT hq d3 (u3.below hf) (u3.bgx hx) ⟨n3.args, n3.th, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ k3) n3.laz
          (fun x hx => by rw [show x = _ from hx]; exact n3.nt)).mono fun nex g' h => Post.trans0 (UpW.of_up u3 π) h
    -- the argument's `next`, through `+soft-bond` at a soft block
    have arg : ∀ (callBlock : Nat) (subNed : Need) (g2 : GenSf Map), Up g.g g2.g → g2.g.drop = false →
        HasB g2.g callBlock → NB g2.g.re subNed → SoftPend Δ g2 callBlock →
        Ret (withSoft fun sf => if sf callBlock then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) region
          else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩) g2
          fun nexArg g3 => Up g.g g3.g ∧ g3.g.drop = false ∧ NOK π g3.g nexArg ∧ SoftHeads Δ g3 := by
      intro callBlock subNed g2 u2 d2 b2 n2 k2
      have n0 : NOK π g2.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL S) :=
        ⟨rfl, b2, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), n2⟩, ntat_ofSure _ _⟩
      refine ret_withSoft ?_
      split
      · rename_i hso
        exact (softBond_ret d2 (u2.below hf) n0 hso k2).mono fun nex g' h => ⟨u2.trans h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      · rename_i hso
        have hn : HoonMap.get g2.soft callBlock = Option.none := by
          unfold GenSf.isSoft at hso
          exact Option.not_isSome_iff_eq_none.mp hso
        exact Ret.pure ⟨u2, d2, n0, k2.heads hn⟩
    -- the block of the call from the goal's `next` (`+kerf`), then a last step
    have blk : ∀ (g1 : GenSf Map) (op : Nat → Pole), Up g.g g1.g → g1.g.drop = false → SoftHeads Δ g1 →
        Ret (liftS (simpleNextL goal) >>= fun nex => kerfS nex >>= fun x =>
          liftS (emit ⟨[], [op x.2], Termin.hop (jmp0 x.1)⟩)) g1
          fun o g2 => Up g1.g g2.g ∧ g2.g.drop = false ∧ HasB g2.g o ∧ SoftHeads Δ g2 ∧
            HoonMap.get g2.soft o = Option.none := by
      intro g1 op u1 d1 k1
      refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up u1 π)))) fun nex g2 h2 => ?_
      obtain ⟨⟨u2, d2, n2, -⟩, t2⟩ := h2
      refine Ret.bind (kerfRet_S π nex g2 d2 n2 (OkUp.up t2 k1 u2.frOff (by fbany))) fun x g3 h3 => ?_
      obtain ⟨u3, d3, b3, -, k3⟩ := h3
      exact (liftRet_liftS (emit_ret _ d3 (blkN_hop rfl b3))).mono fun o g4 h => by
        obtain ⟨⟨rfl, u, b', -, bo', -, -, -⟩, t⟩ := h
        have kg : SoftHeads (AddL Δ g3.g.bo g4.g.bo) g4 := t.grow k3 u.fr (by fbany)
        exact ⟨(u2.trans u3).trans u, u.drop.trans d3, b', OkUp.up t k3 u.frOff (by fbany),
          Option.eq_none_iff_forall_ne_some.mpr fun c0 hq =>
            (kg.5 _ c0 hq).1.2 (Or.inr (by simp only [hasGen_genSf] at *; omega))⟩
    dsimp only
    split
    · rename_i th heq
      have hth : th.args = [] ∧ HasB g.g th.there := by
        cases goal with
        | next laz th' =>
          simp only at heq
          split at heq
          · cases heq; exact ⟨hg.args, hg.th⟩
          · cases heq
        | pick z o => cases heq
        | done => cases heq
      exact tailT liftRet_liftS (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf hx
        (optRunT hq hd hf hx ⟨hth.1, hth.2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ hok) (lok_ofSure (sok_bunt _))
        (fun _ _ => ntat_ofSure _ _)
    · cases key with
      | none =>
        have hneed : env.need b = some nb := by simpa only [memoNeed_none] using enb
        simp only [hneed]
        refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
        obtain ⟨⟨o1, n1, -⟩, t1⟩ := h1
        have k1 := OkUp.up t1 hok o1.up.frOff (by fbany)
        have d1 := o1.up.drop.trans hd
        refine Ret.bind (Q := fun cb g2 => Up g1.g g2.g ∧ g2.g.drop = false ∧ HasB g2.g cb ∧ SoftPend Δ g2 cb) ?cb
          fun callBlock g2 h2 => ?cont
        case cb =>
          -- `+soft-new` after the block keeps the `Gen` part, and the heads (its head is the block)
          have sn : ∀ (o : Nat) (g2 : GenSf Map) (sof : Bool) (m : CMS Map Unit), Up g1.g g2.g → g2.g.drop = false →
              HasB g2.g o → SoftHeads Δ g2 → HoonMap.get g2.soft o = Option.none →
              Ret m g2 (fun _ s' => s'.g = g2.g ∧ SoftPend Δ s' o) →
              Ret (if sof then m >>= (fun _ => (pure o : CMS Map Nat)) else pure o) g2
                fun cb g3 => Up g1.g g3.g ∧ g3.g.drop = false ∧ HasB g3.g cb ∧ SoftPend Δ g3 cb := by
            intro o g2 sof m u2 d2 b2 k2 hno hm
            split
            · exact Ret.bind hm fun _ g3 e3 => Ret.pure (by rw [e3.1]; exact ⟨u2, d2, b2, e3.2⟩)
            · exact Ret.pure ⟨u2, d2, b2, k2.pend o hno⟩
          split
          · refine Ret.bind (liftRet_liftS (emit_ret _ d1 (blkN_jumpOpR _ _ _ _))) fun o g2 h => ?_
            obtain ⟨⟨rfl, u, b', -, bo', tg1, e', ne'⟩, t⟩ := h
            have k' : SoftHeads Δ g2 := OkUp.up t k1 u.frOff (by fbany)
            have kg : SoftHeads (AddL Δ g1.g.bo g2.g.bo) g2 := t.grow k1 u.fr (by fbany)
            exact sn _ g2 _ _ u (u.drop.trans d1) b' k' (Option.eq_none_iff_forall_ne_some.mpr fun c0 hq =>
                (kg.5 _ c0 hq).1.2 (Or.inr (by simp only [hasGen_genSf] at *; omega))) (softNew_ret g2 k' (by omega) nofun
              (by simp only [hasGen_genSf] at *; omega)
              (fun h => by have := hok.1 _ h; have := o1.up.bo; simp only [hasGen_genSf] at *; omega)
              (fun _ _ h => nomatch h) (fun h => absurd h (by decide)) nofun hvb nofun nofun
              (fun _ => ⟨fun h => by
                have tg' : g2.g.tags = g1.g.tags := tg1
                unfold HasT at h; rw [tg'] at h; exact Nat.lt_irrefl _ ((o1.up.below hf) _ (Or.inr h)), e'⟩) (fun k c x e hx =>
                ⟨fun hxo => (kg.2 k c e).2 x hx (Or.inr (by subst hxo; simp only [hasGen_genSf] at *; omega)),
                  fun _ h => nomatch h⟩) (noInto_emitted k1.bg (blkN_jumpOpR _ _ _ _) e' ne')
                (fun _ _ _ _ _ h => nomatch h) (n1.mono u.re))
          · refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π)))) fun nex g2 h2 => ?_
            obtain ⟨⟨u2, d2, n2, -⟩, t2⟩ := h2
            refine Ret.bind (kerfRet_S π nex g2 d2 n2 (OkUp.up t2 k1 u2.frOff (by fbany))) fun x g3 h3 => ?_
            obtain ⟨out, pro⟩ := x
            obtain ⟨u3, d3, b3, -, k3⟩ := h3
            refine Ret.bind (liftRet_liftS (emit_ret _ d3 (blkN_hop rfl b3))) fun o g4 h => ?_
            obtain ⟨⟨rfl, u, b', -, bo', tg, eo, ne'⟩, t⟩ := h
            have k' : SoftHeads Δ g4 := OkUp.up t k3 u.frOff (by fbany)
            have kg : SoftHeads (AddL Δ g3.g.bo g4.g.bo) g4 := t.grow k3 u.fr (by fbany)
            -- the call block (`plain` at kin 0): fresh, untagged, a `%hop` to `out` passing nothing
            have hpl : UntHop g4.g g3.g.bo (· = jmp0 out) :=
              untHop_emit (((o1.up.trans u2).trans u3).below hf) tg eo rfl
            exact sn _ g4 _ _ ((u2.trans u3).trans u) (u.drop.trans d3) b' k' (Option.eq_none_iff_forall_ne_some.mpr fun c0 hq =>
                (kg.5 _ c0 hq).1.2 (Or.inr (by simp only [hasGen_genSf] at *; omega)))
              (softNew_ret g4 k' (by omega) (fun _ => u.blocks _ b3) (by simp only [hasGen_genSf] at *; omega)
                (fun h => by
                  have := hok.1 _ h; have := o1.up.bo; have := u2.bo; have := u3.bo
                  simp only [hasGen_genSf] at *; omega)
                (fun _ _ h => nomatch h) (fun _ => hpl) nofun hvb (fun _ => ⟨_, _, eo, List.mem_singleton_self _⟩)
                (fun _ bl h => by have h' := eo.symm.trans h; cases h'; rfl) nofun
                (fun k c x e hx =>
                  ⟨fun hxo => (kg.2 k c e).2 x hx (Or.inr (by subst hxo; simp only [hasGen_genSf] at *; omega)),
                    fun _ h => nomatch h⟩) (noInto_emitted k3.bg (blkN_hop rfl b3) eo ne')
                  (fun _ _ _ _ _ h => nomatch h) (n1.mono ((u2.trans u3).trans u).re))
        obtain ⟨u2, d2, b2, k2⟩ := h2
        exact Ret.bind (arg callBlock subNed g2 (o1.up.trans u2) d2 b2 (n1.mono u2.re) k2)
          fun nexArg g3 h3 => tail nexArg g3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
      | some k =>
        dsimp only
        rw [enb]
        refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
        obtain ⟨⟨o1, n1, -⟩, t1⟩ := h1
        have k1 := OkUp.up t1 hok o1.up.frOff (by fbany)
        have d1 := o1.up.drop.trans hd
        refine Ret.bind (blk g1 _ o1.up d1 k1) fun callBlock g2 h2 => ?_
        obtain ⟨u2, d2, b2, k2, hno2⟩ := h2
        exact Ret.bind (arg callBlock subNed g2 (o1.up.trans u2) d2 b2 (n1.mono u2.re) (k2.pend callBlock hno2))
          fun nexArg g3 h3 => tail nexArg g3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2

/-! ## The case `%6` under `%next` of the soft run (track W11)

`sixNextLCS` is the text `sixNextLT` (`RunTotalCases.lean`) at `liftS`, `withSoft`, the unsound
test `unsoundQR snd q r`, `kerfS`, `lazyShutS`, `Raw.finS`: it returns by `sixT_of`. -/

/-- `sixNextLCS` is the text at `CMS`. -/
theorem sixNextLCS_eqT (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p q r : Nomm) :
    ∀ (n : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
    sixNextLCS cod snd rp rq rr p q r n laz th region =
      sixNextLT (fun m => liftS m) withSoft (unsoundQR snd q r) kerfS lazyShutS Raw.finS cod rp rq rr p q r n laz th
        region := by
  intro n
  induction n with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLCS, sixNextLT, ih]
    rfl

theorem wsRet_S : WsRet (σ := GenSf Map) (S := S) withSoft := fun k s Q h => ret_withSoft (h s.isSoft)

/-- **`lazyShutS` at the invariant.** -/
theorem shutRet_S : ShutRet (σ := GenSf Map) (lazyShutS (S := S) (Map := Map)) :=
  fun π o laz g hd hb hn hok hΔ => lazyShutS_ret hd hb hn hok hΔ

/-! ## The case `%mean` of the soft run (track W11)

`Raw.meanS` returns where the trap's need is there and accepted by `+need-ord-alloc-regs`
(`meanBNed`: none with a constant, else `env.need b`): `+past-if`, the epilogue block, the run of
the hint's formula, `+lazy-bound`, the prologue block, then (unless `snd p` holds of the need) the
entry `+soft-new` puts at the prologue, which `+soft-bond` moves; the trap's run, `+copy`. -/

theorem meanS_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)}
    {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} (hp : RunT rp) (hq : RunT rq)
    (hnb : ∃ nb, Raw.meanBNed env b k = some nb ∧ OrdAlloc nb) (hv : b.less ≠ Sock.void) :
    RunT (fun goal region => Raw.meanS env snd region rp rq p b q body k goal) := by
  intro Δ π goal region g hd hf hx hg hok
  obtain ⟨nb, enb, anb⟩ := hnb
  show Ret (Raw.meanS env snd region rp rq p b q body k goal) g _
  unfold Raw.meanS
  simp only [enb]
  refine Ret.bind (liftRet_liftS (needOrdAllocRegs_ret nb g.g anb)) fun subNed g1 h1 => ?_
  obtain ⟨⟨o1, n1, -⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok o1.up.frOff (by fbany)
  have d1 := o1.up.drop.trans hd
  refine Ret.bind (liftRet_liftS (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π)))) fun nex g2 h2 => ?_
  obtain ⟨⟨u2, d2, n2, -⟩, t2⟩ := h2
  have k2 := OkUp.up t2 k1 u2.frOff (by fbany)
  refine Ret.bind (liftRet_liftS (pastIfL_ret (snd := snd) (nom := q) (region := region) d2 n2)) fun nex' g3 h3 => ?_
  obtain ⟨⟨u3, d3, n3⟩, t3⟩ := h3
  have k3 := OkUp.up t3 k2 u3.frOff (by fbany)
  refine Ret.bind (liftRet_liftS (emit_ret _ d3 (blkN_hop n3.args n3.th))) fun epil g4 h4 => ?_
  obtain ⟨⟨rfl, u4, b4, r4, bo4, tg4, e4, ne4⟩, t4⟩ := h4
  -- the hint's run is off the epilogue: no entry it puts has the epilogue for a label
  have k4 : SoftHeads (AddL Δ g3.g.bo g4.g.bo) g4 := t4.grow k3 u4.fr (by fbany)
  have d4 := u4.drop.trans d3
  have W4 : Up g.g g4.g := ((o1.up.trans u2).trans u3).trans u4
  refine Ret.bind (hq π (CGoalL.next nex'.laz (jmp0 g3.g.bo)) region g4 d4 (W4.below hf) (W4.bgx hx)
    (show NOK π g4.g ⟨_, _⟩ from ⟨rfl, b4, n3.laz.up u4, ntat_eb (eb_lwf n3.laz) (Nat.le_refl _)⟩) k4) fun nexFol1 g5 h5 => ?_
  obtain ⟨π5, w5, d5, n5, k5, -⟩ := h5
  refine Ret.bind (liftRet_liftS (lazyBound_ret (region := region) d5 n5)) fun nexFol2 g6 h6 => ?_
  obtain ⟨⟨u6, d6, n6, -⟩, t6⟩ := h6
  have k6 : SoftHeads (AddL Δ g3.g.bo g4.g.bo) g6 := OkUp.up t6 k5 u6.frOff (by fbany)
  refine Ret.bind (liftS_soft (emit_ret _ d6 (blkN_hop n6.args n6.th))) fun prol g7 h7 => ?_
  obtain ⟨⟨rfl, u7, b7, r7, bo7, tg7, e7, ne7⟩, so7⟩ := h7
  have k7s : SoftHeads (AddL Δ g3.g.bo g4.g.bo) g7 := SoftHeads.up k6 so7 u7.fr (fun _ h => h.elim)
    (FrB.of_off u7.fr fun x hx => ne7 x (by omega)) fun _ _ _ => ⟨id, id⟩
  have k7 : SoftHeads Δ g7 := k7s.mono fun _ => Or.inl
  -- the labels of the entry, the prologue and the epilogue, are new: below the counter, off `Δ`
  have hlab : ∀ x, x = g6.g.bo ∨ x = g3.g.bo → x < g7.g.bo ∧ ¬ Δ x := fun x hx => by
    have := ((o1.up.trans u2).trans u3).bo; have := w5.1.bo; have := u6.bo
    simp only [hasGen_genSf] at *
    rcases hx with rfl | rfl
    · exact ⟨by omega, fun h => by have := hok.1 _ h; omega⟩
    · exact ⟨by omega, fun h => by have := hok.1 _ h; omega⟩
  have d7 := u7.drop.trans d6
  -- (track W28g) no region of an entry at `g7` reaches the epilogue: an old head's region is hole-free
  -- at `g4` (the run starts at `BGX`), where no block leads to the epilogue, and the steps since keep
  -- old reach (`OldF`); a head made since has its region at `last` and above, off the epilogue
  -- (its labels and key are off the epilogue, `k7s`)
  have epi : ∀ k c, HoonMap.get g7.soft k = some c → ¬ RSince g7.g (c.last + 1) c.head g3.g.bo := by
    intro k c e p
    have E := k7s.2 k c e
    have T := (k7s.5 k c e).1.2
    have bo4' : g4.g.bo = g3.g.bo + 1 := bo4
    by_cases hh : c.head < g4.g.bo
    · have X4 : BGX g4.g := W4.bgx hx
      obtain ⟨bh, ebh⟩ := Option.isSome_iff_exists.mp E.1.head.hasB
      have h1 : 1 ≤ c.head := (k7s.bg.blk _ _ ebh).1
      have U : Up g4.g g7.g := (w5.1.trans u6).trans u7
      have p4 := ((U.old gx_ex X4.1) _ _ hh (HF.of_bgx X4 h1 hh)).2 g3.g.bo (by omega) p
      have := RSince.of_noInto (noInto_emitted k3.bg (blkN_hop n3.args n3.th) e4 ne4) p4
      exact E.2 _ (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩)
    · have := E.1.hd; have := E.1.kl
      rcases E.1.conf _ p with h | h
      · exact E.2 _ (Or.inr (Or.inl rfl)) (Or.inr ⟨by omega, by omega⟩)
      · exact T (Or.inr ⟨by omega, by omega⟩)
  have n0 : NOK π5 g7.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 g6.g.bo⟩ : NextL S) :=
    ⟨rfl, b7, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y),
      n1.mono (((((u2.trans u3).trans u4).trans w5.1).trans u6).trans u7).re⟩, ntat_ofSure _ _⟩
  -- the prologue (the entry's block `plain`) and the epilogue: fresh blocks, untagged, `%hop`
  have bb : g3.g.bo < g4.g.bo ∧ g4.g.bo ≤ g5.g.bo ∧ g5.g.bo ≤ g6.g.bo ∧ g6.g.bo < g7.g.bo := by
    have := w5.1.bo; have := u6.bo; simp only [hasGen_genSf] at *; omega
  have B3 : Below g3.g := ((o1.up.trans u2).trans u3).below hf
  have B6 : Below g6.g := ((W4.trans w5.1).trans u6).below hf
  have hpl : UntHop g7.g g6.g.bo (· = jmp0 nexFol2.th.there) := untHop_emit B6 tg7 e7 (jmp0_of_args n6.args).symm
  have hep : UntHop g7.g g3.g.bo fun _ => True :=
    (((untHop_emit B3 tg4 e4 trivial).up (by simp only [hasGen_genSf] at *; omega) id w5.1.fr).up
      (by simp only [hasGen_genSf] at *; omega) id u6.fr).up (by simp only [hasGen_genSf] at *; omega) id u7.fr
  refine Ret.bind (Q := fun nexArg g8 => Up g7.g g8.g ∧ g8.g.drop = false ∧ NOK π5 g8.g nexArg ∧ SoftHeads Δ g8) ?arg
    fun nexArg g8 h8 => ?rest
  case arg =>
    split
    · exact Ret.pure ⟨Up.refl _, d7, n0, k7⟩
    · refine Ret.bind (Q := fun _ s => s.g = g7.g ∧ s.isSoft g6.g.bo = true ∧ SoftPend Δ s g6.g.bo)
        ⟨(), _, rfl, rfl, by simp [GenSf.isSoft, HoonMap.get_put],
          ((softNew_ret g7 k7 (Nat.le_refl _) nofun (hlab _ (Or.inl rfl)).1 (hlab _ (Or.inl rfl)).2
            (fun a bd h => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact hlab _ (Or.inr rfl))
            (fun _ => hpl) (fun _ => ⟨_, _, rfl, by omega, hep⟩) hv nofun nofun nofun
            (fun k c x e hx => ⟨fun hxo => by
                have := (k6.2 k c (by rw [← so7]; exact e)).1.lt x hx
                subst hxo; simp only [hasGen_genSf] at *; omega,
              fun bd h => by
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
                exact (k7s.2 k c e).2 _ hx (Or.inr (by simp only [hasGen_genSf] at *; omega))⟩)
            (noInto_emitted k6.bg (blkN_hop n6.args n6.th) e7 ne7) (fun k c a bd e h => by
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
              exact epi k c e)
            (n1.mono (((((u2.trans u3).trans u4).trans w5.1).trans u6).trans u7).re)).at rfl).2⟩
        fun _ g8 e8 => ?_
      have n0' : NOK π5 g8.g (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 g6.g.bo⟩ : NextL S) := by rw [e8.1]; exact n0
      exact (softBond_ret (by rw [e8.1]; exact d7) (by rw [e8.1]; exact u7.below B6) n0' e8.2.1 e8.2.2).mono
        fun nex g' h => ⟨by rw [← e8.1]; exact h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨u8, d8, n8, k8⟩ := h8
  have W8 : UpW g.g π g8.g π5 := (UpW.of_up W4 π).trans (w5.trans (UpW.of_up ((u6.trans u7).trans u8) π5))
  exact (runCopyT liftRet_liftS (Lp := nexArg.laz) (th := nexArg.th) (Lb := nexFol2.laz) hp d8 (W8.1.below hf) (W8.1.bgx hx) n8
    ((n6.laz.up u7).up u8) k8).mono fun nex g' h => Post.trans0 W8 h

/-- The need of a `%mean` with a constant is none: accepted. -/
theorem meanBNed_konst {env : CallEnv} {b : Bell} {k : Option Noun}
    (hk : Comp.meanKonst env b k = Option.none → ∃ nb, env.need b = some nb ∧ OrdAlloc nb) :
    ∃ nb, Raw.meanBNed env b k = some nb ∧ OrdAlloc nb := by
  unfold Raw.meanBNed
  split
  · exact ⟨_, rfl, ordAlloc_none⟩
  · rename_i h; exact hk h

/-- **What the soft run still asks of the environment at a nomm**: the need of the trap of every
`%mean` of the nomm (`trapBells`) is there and accepted by `+need-ord-alloc-regs`.  The run reads it
at a `%mean` with no constant (`+callee-need b.nomm`, `meanBNed_konst`).  Track W12: per nomm (it
was a structure over the environment, asked at every `%mean` with `RunPre`, which no environment of
the loop gives at a bell no member calls); at the `%done` environment of the loop it is a theorem
(`Glue.doneRun_some`).  Track W22: and the sock of every callee and trap of the nomm is not void
(the entries' `less`, `SoftEntP.less`): at the loop, `CodeAna`'s last conjunct at the code entries of
the callees and traps (`Glue.doneRun_pre`). -/
def SoftCases (env : CallEnv) (nm : Nomm) : Prop :=
  (∀ c ∈ trapBells nm, ∃ nb, env.need c = some nb ∧ OrdAlloc nb) ∧
    ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → c.less ≠ Sock.void

/-- `SoftCases` of a part from `SoftCases` of the whole. -/
local macro "sc_sub " hr:ident : term => `(⟨fun c hc => $hr.1 c (by simp [trapBells, hc]),
  fun c hc => $hr.2 c (by rcases hc with hc | hc <;> simp [callBells, trapBells, hc])⟩)

/-- (track W27c) The runs of `%0`, and of `%1` but under `%next`, write no body (`post_liftS`). -/
theorem fb_runLCHR_leaf {E : Nat → Prop} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) {nm : Nomm}
    {goal : CGoalL S} (region : List Nat)
    (h : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) :
    FB E (runLCHR (Map := Map) env snd true sup nm goal region) := by
  rcases h with ⟨ax, rfl⟩ | ⟨k, rfl, hg⟩
  · simp only [runLCHR, runLCHG, runLCX]
    refine FB.ite' _ (fb_bombL _) (FB.bind' (fb_simpleNextL _) fun nex => FB.ite' _ (FB.pure' _) ?_)
    split
    · exact FB.pure' _
    · exact FB.fail
  · cases goal with
    | next laz th => exact absurd rfl (hg laz th)
    | pick z o => simp only [runLCHR, runLCHG, runLCX]; exact FB.ite' _ (FB.pure' _) (FB.ite' _ (FB.pure' _) (fb_bombL _))
    | done => simp only [runLCHR, runLCHG, runLCX]; fbb

/-- A run of `CM` lifted to the soft run keeps its `Post`, and `SoftHeads` (`soft.gen` kept). -/
theorem post_liftS {m : CM Map (NextL S)} {π : Nat → Nat} {T : Nat → Prop} {g : GenSf Map}
    (h : Ret m g.g (Post Δ π T g.g)) (hok : SoftHeads Δ g) (fb : FB (fun x => Δ x ∨ HasT g.g x) m) :
    Ret (liftS m) g (Post Δ π T g) :=
  (liftRet_liftS.ok h hok (fun _ _ p => by obtain ⟨_, w, -⟩ := p; exact w.1.frOff) fb).mono
    fun _ _ h => by obtain ⟨⟨π', w, d, n, -, e⟩, k⟩ := h; exact ⟨π', w, d, n, k, e⟩

/-- **The soft run returns and keeps the invariant**, at every `env`, `snd`, `sup`, on a nomm with
`RunPre env snd true` and the needs of its traps (`SoftCases env nm`): from a state in `%run` mode
with `SoftHeads` and a good goal, a `Post` (which has `SoftHeads`). -/
theorem runLCS2_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd true sup nm → SoftCases env nm →
      RunT (runLCS2 (S := S) (Map := Map) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_consG]
    exact consG_ret liftRet_liftS (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      (hinted_some q sup hpre.2) π goal region g hd hf hx hg hok
  | n0 ax =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    exact post_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n0 ax) sup trivial π goal region g.g
      hd hf hx hg trivial) hok (fb_runLCHR_leaf env snd sup region (Or.inl ⟨ax, rfl⟩))
  | n1 k =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    cases goal with
    | next laz th =>
      show Ret (medeLS th k laz >>= fun o => pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S)) g (Post Δ π (GoalT (CGoalL.next laz th)) g)
      refine Ret.bind (medeLS_ret π laz th k g hd hg hok) fun o g1 h1 => ?_
      exact Ret.pure (Post.of_up ⟨h1.1.1, h1.1.2.1, ⟨rfl, h1.1.2.2.1, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, h1.1.2.2.2, h1.2.ent⟩)
    | pick z o =>
      exact post_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hx hg trivial) hok (fb_runLCHR_leaf (goal := CGoalL.pick z o) env snd sup region (Or.inr ⟨k, rfl, fun _ _ => nofun⟩))
    | done =>
      exact post_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hx hg trivial) hok (fb_runLCHR_leaf (goal := CGoalL.done) env snd sup region (Or.inr ⟨k, rfl, fun _ _ => nofun⟩))
  | n2 p q info ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    exact callLS_ret (ihp sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (hinted_some p sup hpre.2.1)
      (fun b key e => by obtain ⟨-, nb, enb, anb, -⟩ := hpre.1 b key e; exact ⟨nb, enb, anb⟩)
      (fun b key e => hT.2 b (Or.inl (by subst e; simp [callBells]))) π goal region g hd hf hx hg hok
  | n3 p ihp =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n3G]
    exact n3G_ret liftRet_liftS colRet_S (ihp sup hpre (sc_sub hT)) π goal region g hd hf hx hg hok
  | n4 p ihp =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n4G]
    exact n4G_ret liftRet_liftS colRet_S (ihp sup hpre (sc_sub hT)) π goal region g hd hf hx hg hok
  | n5 p q ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n5G]
    exact n5G_ret liftRet_liftS colRet_S (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      π goal region g hd hf hx hg hok
  | n6 p q r ihp ihq ihr =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp : RunT _ := ihp sup hpre.1 (sc_sub hT)
    have hq : RunT _ := ihq sup hpre.2.1 (sc_sub hT)
    have hr : RunT _ := ihr sup hpre.2.2 (sc_sub hT)
    have hhp := hinted_some p sup hpre.1
    cases goal with
    | next laz th =>
      have h6 := sixT_of liftRet_liftS wsRet_S kerfRet_S shutRet_S finRet_S hp hq hr hhp (uns := unsoundQR snd q r) (T := GoalT (CGoalL.next laz th))
        (leapOK_runPre sup p q r hpre') π laz th region g hd hf hx hg hok
      rw [← sixNextLCS_eqT] at h6
      exact h6
    | pick z o =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hx hg hok
    | done =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS finRet_S hp hq hr hhp π _ region g hd hf hx hg hok
  | n7 p q ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    exact n7T (ihp sup hpre.1 (sc_sub hT)) (ihq (some p) hpre.2 (sc_sub hT)) π goal region g hd hf hx hg hok
  | n10 a v q ihv ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n10G]
    exact n10G_ret liftRet_liftS hpre.1 (ihv sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (hinted_some v sup hpre.2.1)
      (hinted_some q sup hpre.2.2) π goal region g hd hf hx hg hok
  | n11s tag q body ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11sG]
    exact n11sG_ret liftRet_liftS (ihq sup hpre (sc_sub hT)) π goal region g hd hf hx hg hok
  | n11d tag h q body ihh ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11dG]
    exact n11dG_ret liftRet_liftS (ihh sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some h sup hpre.1) π goal region g hd hf hx hg hok
  | n12 p q ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n12G]
    exact n12G_ret liftRet_liftS kerfRet_S (ihp sup hpre.1 (sc_sub hT)) (ihq sup hpre.2 (sc_sub hT)) (hinted_some p sup hpre.1)
      π goal region g hd hf hx hg hok
  | mean p b q body k ihp ihq =>
    intro sup hpre hT Δ π goal region g hd hf hx hg hok
    have hpre' := hpre
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_meanS]
    exact meanS_ret (ihp sup hpre.2.1 (sc_sub hT)) (ihq sup hpre.2.2 (sc_sub hT)) (meanBNed_konst (fun _ => hT.1 b (by simp [trapBells])))
      (hT.2 b (Or.inr (by simp [trapBells]))) π goal region g hd hf hx hg hok

/-- **The `%done` run from the empty state answers** on a nomm with `RunPre env snd true` and the
needs of its traps (`runLCS2_ret` at `GenSf.ofGen gen0`). -/
theorem runLCS2_done_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm) :
    ∃ (nex : NextL S) (g1 : GenSf Map),
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) := by
  obtain ⟨nex, g1, e, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  exact ⟨nex, g1, e⟩

/-- **No block leads to the `%done` run's entry** (track W21): from the empty state the run under
`%done` (whose goal has no target, `GoalT`) returns a new label, and no block of its answer leads
to it (`EntNI` of the run's `Post`, at `BG` of the empty state). -/
theorem runLCS2_done_noInto {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm) {nex : NextL S} {g1 : GenSf Map}
    (e : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    NoInto g1.g nex.th.there := by
  obtain ⟨-, -, -, -, -, he⟩ := (runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)).at e
  exact he.2 bg_gen0 fun k b hk => by
    simp [hasGen_genSf, GenSf.ofGen, gen0, HoonMap.get_empty] at hk

#check @liftRet_liftS
#check @SoftCases
#check @runLCS2_ret
#check @runLCS2_done_noInto
#print axioms runLCS2_done_noInto
#check @runLCS2_done_some
#check @kernS_ret
#check @kerfRet_S
#check @finRet_S
#check @walkLazyS_ret
#check @softAsk_ret
#check @SoftHeads
#check @crashNeedS_ret

end Comp
end SkaModel
end Formalization
