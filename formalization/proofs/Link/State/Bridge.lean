import proofs.Link.State.Inj
import proofs.Link.State.Jug
import proofs.Link.State.OkX
import proofs.Link.State.StateEncoders

/-!
# The state bridge: the pill's `state-0` and the state of the model

`bridge : FrBridge (StX FinMap Unit) OkX`: the concrete frame bridge between the compiler's inner core in the pill
and the state of the model, at the instance `M := Compiler.FinMap` (the `Treap` whose nouns are proved to be the
Hoon's treaps), `H := Unit` (`jets-hot` is `~`: `%jets` is not issued).

**The encoding is the mold's.**  A compiler's inner core is `[bat2 bat6 state-0 lib]`, the state at axis 14.

* `state-0` `[%0 =long-ska jets-hot=jets-comp cache=comp-cache]`: `stNoun`.
* `long-ska` (Hoon 804) `[jets memo code calls vars held seek]`: `longNoun`, with
  `jets = [root core batt arms pend cole=[call back]]`: `jetsNoun`.  `root`, `core`, `batt`, `arms` are the nouns
  of the model's registrations; `pend` is a frame slot (a parameter of the encoder); `call` is the model's
  `cole`; `back` is the frame slot written as the inverse jug of `call` (`Jug.backNoun`).
  `code` is `(map bell [nomm pure total])`: the nomm and the flags of the model's code entries (`codeNoun`);
  `calls` and `seek` are the other two fields of the model's code entries, one map each; `memo`, `vars` and
  `held` are the model's (`held` is `(map bell [hel=cape fre=cape])`, an entry by `heldNoun`).
* `comp-cache` (Hoon 3342) `[nary mono sccs rets inl sure]`: `cacheNoun`.

**`stNoun` is injective on states with `OkX`** (`stNoun_inj`): the state and the `pend` slot are read off the
noun.  **`dec cr`** is the state `st` with `OkX` such that `cr` is `[b2 b6 (stNoun st pend) lib]` for a `pend`
that is a jug (`Total.JugOK`); **`enc cr ov p st'`** keeps `b2`, `b6`, `lib` of `cr` and writes `stNoun st'` with
`pend` by `Jug.pendNext` (from `pend` and `core.jets` of `cr`, `core.jets` of `st'`, the ovum and the product).

**`bridge_hd0`**: the pill's `cor` reads as the empty state.  `cor_parts` is the one fact about the pill's noun:
axis 14 of `cor` is the bunt `state-0`, by `kernel_rfl` on a statement that names no noun of the pill but `cor`
(the two batteries and the library are read off `cor`: `corB2`, `corB6`, `corLib`), so it is re-proved on a new
pill by building this file.

WHAT THE ENCODING DOES NOT CHECK (conditions of the pill link, not of `dec_enc`): the model's types are wider than
the molds in their leaves (a `Straight TM` may hold a `%lti` terminator, a `Bell` an atom formula); the encoders
are injective on them all the same.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Frame

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF Formalization.SkaModel.Total Formalization.SkaModel.TotOpt
open Formalization.SkaModel.QRet Formalization.Hoon
open Formalization.Link.State Formalization.SkaModel.Jug

/-! ## Injectivity -/

theorem flag_inj {a b : Bool} (h : flag a = flag b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [flag] at h)

theorem heldNoun_inj (a b : Cape × Cape) (h : heldNoun a = heldNoun b) : a = b := by
  simp only [heldNoun, Noun.cell.injEq] at h
  exact Prod.ext (Cape.toNoun_inj _ _ h.1) (Cape.toNoun_inj _ _ h.2)

/-- The code table from its three nouns: the nomm and the flags of an entry from `code`, its `calls` and `seek` from
the other two maps. -/
theorem code_inj {c c' : FinMap Bell (VarEntry FinMap)}
    (h1 : codeNoun c = codeNoun c')
    (h2 : FinMap.toNoun (fun e => FinMap.setNoun e.calls) c = FinMap.toNoun (fun e => FinMap.setNoun e.calls) c')
    (h3 : FinMap.toNoun (fun e => e.seek.toNoun) c = FinMap.toNoun (fun e => e.seek.toNoun) c') : c = c' := by
  apply Subtype.ext; funext k
  have p1 := toNoun_pairs h1 k
  have p2 := toNoun_pairs h2 k
  have p3 := toNoun_pairs h3 k
  simp only [mapK, Option.map_map] at p1
  cases e : c.1 k <;> cases e' : c'.1 k <;> simp_all
  rename_i v v'
  obtain ⟨n, cl, sk, fl⟩ := v
  obtain ⟨n', cl', sk', fl'⟩ := v'
  have e1 := nomm_inj p1.1
  have e2 := setNoun_inj p2
  have p4 := p1.2
  simp only [flagsNoun, Noun.cell.injEq] at p4
  have e4 : fl = fl' := Prod.ext (flag_inj p4.1) (flag_inj p4.2)
  subst e1 e2 p3 e4
  rfl

/-- **The noun of the state is injective on states with `OkX`**: the state and the `pend` slot are read off it. -/
theorem stNoun_inj {a b : SX} {pa pb : Noun} (ha : OkX a) (hb : OkX b) (h : stNoun a pa = stNoun b pb) :
    a = b ∧ pa = pb := by
  obtain ⟨⟨am, ac, av⟩, ⟨⟨ar, aco, ab, aa, an⟩, acl, ahd⟩, ah, ⟨amo, ana, asc, ⟨asu, ain, art⟩⟩⟩ := a
  obtain ⟨⟨bm, bc, bv⟩, ⟨⟨br, bco, bb, ba, bn⟩, bcl, bhd⟩, bh, ⟨bmo, bna, bsc, ⟨bsu, bin, brt⟩⟩⟩ := b
  simp only [stNoun, longNoun, jetsNoun, cacheNoun, Noun.cell.injEq] at h
  obtain ⟨-, ⟨⟨hroot, hcore, hbatt, harms, hpend, hcole, -⟩, hm, hc1, hc2, hv, hheld, hc3⟩, -, hna, hmo, hsc, hrt,
    hin, hsu⟩ := h
  have ehd : ahd = bhd := toNoun_inj' heldNoun_inj hheld
  have ert : art = brt := toNoun_inj' (fun _ _ e => Dec.rets_inj e) hrt
  have ecode : ac = bc := code_inj hc1 hc2 hc3
  subst ecode
  have ecole : acl = bcl := toNoun_inj' Ring.toNoun_inj hcole
  have em : am = bm := memo_inj hm
  have ev : av = bv := toNoun_inj' (fun _ _ e => setNoun_inj e) hv
  have ena : ana = bna := toNoun_inj' (fun _ _ e => straight_inj e) hna
  have emo : amo = bmo := toNoun_inj' (fun _ _ e => straight_inj e) hmo
  have esc : asc = bsc := toNoun_inj' (fun _ _ e => setNoun_inj e) hsc
  have ein : ain = bin := toNoun_inj' (fun _ _ e => nomm_inj e) hin
  have esu : asu = bsu := toNoun_inj' (fun _ _ e => Formalization.Link.NeedOrd.toNoun_inj_iff.1 e) hsu
  have en : an = bn := ha.new.trans hb.new.symm
  have eroot : ar = br := toNoun_inj' (fun _ _ e => setNoun_inj e) hroot
  have ecore : aco = bco := toNoun_inj' (fun _ _ e => setNoun_inj e) hcore
  have ebatt : ab = bb := toNoun_inj' (fun _ _ e => setNoun_inj e) hbatt
  have earms : aa = ba := toNoun_inj' (fun _ _ e => setNoun_inj e) harms
  subst ecole em ev ena emo esc ein esu en eroot ecore ebatt earms ehd ert
  exact ⟨rfl, hpend⟩

/-! ## The bridge -/

/-- **`cr` reads as `st`**: `st` has `OkX`, and `cr` is a core around the noun of `st` with a jug in the `pend`
slot. -/
def Shape (cr : Noun) (st : SX) : Prop :=
  OkX st ∧ ∃ b2 b6 lib pend, JugOK pend ∧ cr = coreNoun b2 b6 lib st pend

theorem shape_unique {cr : Noun} {st st' : SX} (h : Shape cr st) (h' : Shape cr st') : st = st' := by
  obtain ⟨ok, b2, b6, lib, pend, -, rfl⟩ := h
  obtain ⟨ok', b2', b6', lib', pend', -, e⟩ := h'
  simp only [coreNoun, Noun.cell.injEq] at e
  exact (stNoun_inj ok ok' e.2.2.1).1

open Classical in
/-- **`dec`**: the state that the core reads as. -/
noncomputable def decX (cr : Noun) : Option SX :=
  if h : ∃ st, Shape cr st then some (Classical.choose h) else none

theorem decX_of_shape {cr : Noun} {st : SX} (h : Shape cr st) : decX cr = some st := by
  unfold decX
  rw [dite_eq_left ⟨st, h⟩]
  exact congrArg some (shape_unique (Classical.choose_spec ⟨st, h⟩) h)

theorem shape_of_decX {cr : Noun} {st : SX} (h : decX cr = some st) : Shape cr st := by
  unfold decX at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

/-- The `pend` slot of a core (axis 14, then `pend.jets.long-ska`). -/
def pendOf : Noun → Noun
  | Noun.cell _ (Noun.cell _ (Noun.cell (Noun.cell _ (Noun.cell (Noun.cell (Noun.cell _ (Noun.cell _
      (Noun.cell _ (Noun.cell _ (Noun.cell pend _))))) _) _)) _)) => pend
  | _ => A 0

/-- The `core.jets` slot of a core. -/
def coreOf : Noun → Noun
  | Noun.cell _ (Noun.cell _ (Noun.cell (Noun.cell _ (Noun.cell (Noun.cell (Noun.cell _ (Noun.cell core _)) _)
      _)) _)) => core
  | _ => A 0

/-- **`enc`**: the core `cr` after a poke on `ov` that returned the product `p` and left the state `st'`: the
batteries and the library of `cr`, the noun of `st'`, `pend` by `Jug.pendNext`. -/
noncomputable def encX (cr : Noun) (ov : Ovum) (p : Prod TM) (st' : SX) : Noun :=
  match cr with
  | Noun.cell b2 (Noun.cell b6 (Noun.cell _ lib)) =>
    coreNoun b2 b6 lib st' (pendNext (pendOf cr) (coreOf cr) st'.jets.reg.core.jugNoun ov p)
  | _ => A 0

theorem encX_coreNoun (b2 b6 lib : Noun) (st : SX) (pend : Noun) (ov : Ovum) (p : Prod TM) (st' : SX) :
    encX (coreNoun b2 b6 lib st pend) ov p st' =
      coreNoun b2 b6 lib st' (pendNext pend st.jets.reg.core.jugNoun st'.jets.reg.core.jugNoun ov p) := rfl

/-- **THE STATE BRIDGE.** -/
noncomputable def bridge : FrBridge SX OkX where
  dec := decX
  enc := encX
  dec_ok := fun cr st h => (shape_of_decX h).1
  dec_enc := fun cr ov p st st' h hk => by
    obtain ⟨-, b2, b6, lib, pend, hj, rfl⟩ := shape_of_decX h
    rw [encX_coreNoun]
    exact decX_of_shape ⟨hk, b2, b6, lib, _, jugOK_pendNext hj _ _ ov p, rfl⟩

/-! ## The pill's core reads as the empty state -/

/-- The parts of `cor` around the state: the two batteries and the library. -/
def corB2 : Noun := match cor with | Noun.cell h _ => h | Noun.atom _ => A 0
def corB6 : Noun := match cor with | Noun.cell _ (Noun.cell h _) => h | _ => A 0
def corLib : Noun := match cor with | Noun.cell _ (Noun.cell _ (Noun.cell _ t)) => t | _ => A 0

/-- The bunt `state-0`: `[%0 [[~ ~ ~ ~ ~ ~ ~] ~ ~ ~ ~ ~ ~] ~ ~ ~ ~ ~ ~ ~]`. -/
def bunt0 : Noun :=
  C (A 0) (C (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))
    (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))
    (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))

/-- **The pill's `cor` around its state**: axis 14 is the bunt `state-0`. -/
theorem cor_parts : cor = C corB2 (C corB6 (C bunt0 corLib)) := by
  kernel_rfl

/-- The noun of an empty typed jug is `~`. -/
theorem jugNoun_empty {κ ν : Type} [TKey κ] [TKey ν] :
    (Compiler.FinMap.empty : FinMap κ (FinMap ν Unit)).jugNoun = A 0 :=
  toNoun_of_none (fun _ => rfl)

/-- The noun of the empty registrations is the bunt `*regs`. -/
theorem regs_empty_toNoun : Regs.empty.toNoun = C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))) := by
  show C (Compiler.FinMap.empty : FinMap Noun (FinMap Pax Unit)).jugNoun
    (C (Compiler.FinMap.empty : FinMap Pax (FinMap Tem Unit)).jugNoun
      (C (Compiler.FinMap.empty : FinMap Noun (FinMap Pax Unit)).jugNoun
        (C (Compiler.FinMap.empty : FinMap Noun (FinMap Pax Unit)).jugNoun (A 0)))) = _
  simp only [jugNoun_empty]

/-- The noun of the empty state with an empty `pend` is the bunt. -/
theorem stNoun_empty : stNoun (emptyN ()) (A 0) = bunt0 := by
  have e : ∀ {κ ν : Type} [TKey κ] (f : ν → Noun), FinMap.toNoun f (Treap.empty : FinMap κ ν) = A 0 :=
    fun f => toNoun_of_none (fun _ => rfl)
  have em : memoNoun (Treap.empty : Memo FinMap) = A 0 := e _
  have ec : codeNoun (Treap.empty : FinMap Bell (VarEntry FinMap)) = A 0 := toNoun_of_none (fun _ => rfl)
  simp only [stNoun, longNoun, jetsNoun, cacheNoun, emptyN, Regs.empty, jugNoun_empty, em, ec, e, backNoun_empty, bunt0]

/-- **`hd0`: the pill's inner core reads as the empty state of the model.** -/
theorem bridge_hd0 : bridge.dec cor = some (emptyN ()) :=
  decX_of_shape ⟨okX_emptyN (), corB2, corB6, corLib, A 0, jugOK_nil, by
    rw [coreNoun, stNoun_empty]
    exact cor_parts⟩

end Frame
end SkaModel
end Formalization
