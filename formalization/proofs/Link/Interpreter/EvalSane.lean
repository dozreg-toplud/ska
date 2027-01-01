import proofs.Link.Interpreter.EvalPole
import proofs.Sound.Interpreter.Checked
import proofs.Model.Ska.OptAliasField
import proofs.generated.Pill.Arm.Eval_writes
import proofs.generated.Pill.Arm.Eval_exits
import proofs.generated.Pill.Arm.Eval_pair
import proofs.generated.Pill.Arm.Eval_topo
import proofs.generated.Pill.Arm.Eval_sane
import proofs.Link.Restated.TopoSet
import proofs.Link.Library.Sets
import proofs.Link.Hoon.RollUni
import proofs.Link.Hoon.Dec
import proofs.Link.Hoon.ListsMore
import proofs.Link.Hoon.Layer2

/-!
# The arms of the assertions of `+eval-blob`

```hoon
++  eval-exits
  |=  fin=termin-out
  ^-  (list jmp)
  ?+  -.fin  ~
    ?(%clq %brn %brz)  ~[z o]:fin
    ?(%eqq %lti)       ~[z o]:fin
    %hop               ~[t.fin]
  ==
++  eval-writes
  |=  op=pole
  ^-  (unit @uvre)
  ?+  -.op  ~
    ?(%imm %mov %inc %hed %tal)    `d.op
    %rtl                           `d.op
    ?(%con %spy %nok %cal %csl)    `d.op
    ?(%caf %cam %csf %csm)         `d.op
  ==
++  eval-pair
  |=  [op=pole hin=(list [k=?(%s %d %t) n=@]) regs=(map @uvre (unit *))]
  ^+  hin
  ?+    -.op  hin
      %hsp  [[%s n.op] hin]
      %hdp  =+((read p.op regs) [[%d n.op] hin])
      %htp  =+((read p.op regs) [[%t 0] hin])
      %hmp  [[%t 0] hin]
      %hcp  [[%t 0] hin]
      %hse  ?>(?=([[%s @] *] hin) ?>(=(n.op n.i.hin) t.hin))
      %hte  ?>(?=([[%t @] *] hin) t.hin)
      %hde
    =+  (read p.op regs)
    ?>(?=([[%d @] *] hin) ?>(=(n.op n.i.hin) t.hin))
  ==
```

Each computes its model, as an equation, crash for `none`: `+eval-exits` is
`getJmps` of the optimizer's model, `+eval-writes` is `aliasDst`, `+eval-pair`
is `evalPair` of `proofs/Sound/Interpreter/Checked.lean`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon Link SkaModel.Comp

/-- The open hints as a noun. -/
def hinN (hin : List Hin) : Noun := listNoun Hin.toNoun hin

/-- The sample that the arm `+eval-writes` builds its gate with. -/
def eval_writes.bunt : Noun := C (A 0x6c7472) (C (A 0) (A 0))

@[nock_exec] theorem eval_writes_arm (c : Noun) :
    nock c eval_writes.arm = some (C eval_writes.battery (C eval_writes.bunt c)) := by
  nock_open eval_writes.arm; simp only [nock_exec]; rfl

/-- `+eval-writes` is `aliasDst`. -/
theorem eval_writes_gate (c : Noun) (p : Pole) :
    nock (C eval_writes.battery (C p.toNoun c)) eval_writes.battery = some (unitNoun A (Opt.aliasDst p)) := by
  cases p <;>
    (nock_open eval_writes.battery
     simp [nock_exec, nock_ite, Pole.toNoun, Opt.aliasDst, unitNoun, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed,
       Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp,
       Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl])

/-- `+eval-exits` is `getJmps`. -/
theorem eval_exits_gate (c : Noun) (fin : Termin) :
    nock (C eval_exits.battery (C fin.toNoun c)) eval_exits.battery
      = some (listNoun Jmp.toNoun (Opt.getJmps fin)) := by
  cases fin <;>
    (nock_open eval_exits.battery
     simp [nock_exec, nock_ite, Termin.toNoun, Opt.getJmps, listNoun, Tag.lti, Tag.clq, Tag.eqq, Tag.brn,
       Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom])

/-- The samples that the arms `+eval-exits` and `+eval-pair` build their gates with. -/
def eval_exits.bunt : Noun := C (A 0x69746c) (C (A 0) (C (A 0) (C (C (A 0) (A 0)) (C (A 0) (A 0)))))

def eval_pair.bunt : Noun := C eval_writes.bunt (C (A 0) (A 0))

@[nock_exec] theorem eval_exits_arm (c : Noun) :
    nock c eval_exits.arm = some (C eval_exits.battery (C eval_exits.bunt c)) := by
  nock_open eval_exits.arm; simp only [nock_exec]; rfl

@[nock_exec] theorem eval_pair_arm (c : Noun) :
    nock c eval_pair.arm = some (C eval_pair.battery (C eval_pair.bunt c)) := by
  nock_open eval_pair.arm; simp only [nock_exec]; rfl

macro "pair_simp" : tactic => `(tactic|
  (nock_open eval_pair.battery
   simp [nock_exec, nock_ite, Pole.toNoun, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal,
     Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp,
     Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl, read_arm,
     evalPair, closeHin, hinN, listNoun, Hin.toNoun, Hin.s, Hin.d, Hin.t, *]))

/-- `+eval-pair` is `evalPair`, in a context that holds `+read` and what it reads. -/
theorem eval_pair_gate (c : Noun) (hc : EvalPoleIn c) (p : Pole) (hin : List Hin)
    (regs : TreapMap mugF (Option Noun)) :
    nock (C eval_pair.battery (C (C p.toNoun (C (hinN hin) (HoonMap.toNoun (unitNoun id) regs))) c))
        eval_pair.battery
      = (evalPair p hin regs).map hinN := by
  obtain ⟨_, hrd, _, hrc⟩ := hc
  have hrm := read_model c hrc
  cases p with
  | hdp n r f => cases e : SkaModel.read r regs <;> pair_simp
  | hse n f =>
    rcases hin with _ | ⟨⟨k, m⟩, t⟩
    · pair_simp
    · by_cases hk : k = 0x73
      · subst hk; by_cases hn : n = m <;> pair_simp
      · have hk' : ¬ (0x73 : Nat) = k := fun h => hk h.symm
        by_cases hn : n = m <;> pair_simp
  | htp n r f => cases e : SkaModel.read r regs <;> pair_simp
  | hte =>
    rcases hin with _ | ⟨⟨k, m⟩, t⟩
    · pair_simp
    · by_cases hk : k = 0x74
      · subst hk; pair_simp
      · have hk' : ¬ (0x74 : Nat) = k := fun h => hk h.symm
        pair_simp
  | hde n r f =>
    cases e : SkaModel.read r regs with
    | none => pair_simp
    | some v =>
      rcases hin with _ | ⟨⟨k, m⟩, t⟩
      · pair_simp
      · by_cases hk : k = 0x64
        · subst hk; by_cases hn : n = m <;> pair_simp
        · have hk' : ¬ (0x64 : Nat) = k := fun h => hk h.symm
          by_cases hn : n = m <;> pair_simp
  | _ => pair_simp

/-! ## `+eval-topo`

```hoon
++  eval-topo
  |=  blocks=(map @uwoo blob-out)
  ^-  (list @uwoo)
  =|  saw=(set @uwoo)
  =|  out=(list @uwoo)
  =/  o=@uwoo  `@`0
  =/  n=@  +(~(wyt by blocks))
  =<  -
  |-  ^-  [(list @uwoo) (set @uwoo)]
  =*  dfs-buc  $
  ?<  =(0 n)
  =.  saw  (~(put in saw) o)
  =<  [[o out] saw]
  ^-  [o=@uwoo out=(list @uwoo) saw=(set @uwoo)]
  :-  o
  %+  roll  (eval-exits fin:(~(got by blocks) o))
  |=  [[* o1=@uwoo] =_out =_saw]
  ?:  (~(has in saw) o1)  [out saw]
  dfs-buc(o o1, out out, saw saw, n (dec n))
```

The walk is `dfsT` of `proofs/Link/Restated/TopoSet.lean` on the sets of atoms (`CSet`), whose fuel is the
count `n`; the arm is `bbTopoT` with one more than the number of blocks for fuel, which is `bbTopo` of the
optimizer's model (`bbTopoT_eq`). -/

theorem slot_tail_of {k : Nat} {s y z : Noun} (h : slot? k s = some y) (h3 : slot? 3 y = some z) :
    slot? (2 * k + 1) s = some z := by
  cases y with
  | atom _ => simp [nock_exec] at h3
  | cell a b =>
    simp only [nock_exec, Option.some.injEq] at h3
    subst h3
    exact slot?_right h

/-- `(~(has in s) x)` in layer 2, on a set of atoms. -/
theorem has_in_cs (s : CSet) (x : Nat) :
    nock (C in.has.battery (C (A x) (C in.battery (C (HoonSet.toNoun s) layer2)))) in.has.battery
      = some (loob (decide (x ∈ HoonSet.toList s))) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (HoonSet.toNoun s) (A x) (cs_isSet s)
  rw [has_in_gate layer2 gorIn_morIn_layer2.1 _ _ t ht]
  congr 2
  apply Bool.eq_iff_iff.2
  rw [hiff, cs_has]
  simp

/-- `(~(put in s) x)` in layer 2, on a set of atoms. -/
theorem put_in_cs (s : CSet) (x : Nat) :
    nock (C in.put.battery (C (A x) (C in.battery (C (HoonSet.toNoun s) layer2)))) in.put.battery
      = some (HoonSet.toNoun (HoonSet.put s x)) :=
  put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.putInF_setNoun s x)

/-- `~(wyt by m)` in layer 2, on a map of the model: the number of its keys. -/
theorem wyt_by_treap {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) :
    nock (C by.battery (C (HoonMap.toNoun f m) layer2)) by.wyt.arm = some (A (HoonMapKeys.keys m).length) := by
  have h := wyt_by layer2 (arith_layer1.1 : Below AddIn layer2) (TreapMap.toNoun f m) (Tree.of_isMap (m.2 f))
  rw [TreapMap.preorder_toNoun, List.length_map] at h
  have e : (HoonMapKeys.keys m).length = (TreapMap.rap m).length := List.length_map _
  rw [e]
  exact nock_of_eval h

/-- The loop of `+roll` on a gate that computes a step `g` of a model, on the nouns of its values. -/
theorem roll_loop_T {α β : Type} (c bp e bc : Noun) (encx : α → Noun) (enc : β → Noun)
    (g : α → β → Option β) : ∀ (l : List α) (acc : β),
    (∀ x ∈ l, ∀ acc, nock (C bp (C (C (encx x) (enc acc)) bc)) bp = (g x acc).map enc) →
    nock (C roll.loop (C roll.battery (C (C (listN (l.map encx)) (C bp (C (C e (enc acc)) bc))) c))) roll.loop
      = (l.foldlM (fun acc x => g x acc) acc).map enc := by
  intro l
  induction l with
  | nil =>
    intro acc _
    nock_open roll.loop
    simp [nock_exec]
  | cons x xs ih =>
    intro acc hf
    have hx := hf x (by simp)
    nock_open roll.loop
    cases e1 : g x acc with
    | none => simp [nock_exec, hx, e1]
    | some acc' =>
      have hxs := ih acc' (fun y hy => hf y (by simp [hy]))
      simp [nock_exec, hx, e1, hxs]

theorem roll_gate_T {α β : Type} (c bp e bc : Noun) (encx : α → Noun) (enc : β → Noun)
    (g : α → β → Option β) (l : List α) (acc : β)
    (hf : ∀ x ∈ l, ∀ acc, nock (C bp (C (C (encx x) (enc acc)) bc)) bp = (g x acc).map enc) :
    nock (C roll.battery (C (C (listN (l.map encx)) (C bp (C (C e (enc acc)) bc))) c)) roll.battery
      = (l.foldlM (fun acc x => g x acc) acc).map enc := by
  nock_open roll.battery
  simp only [nock_exec, roll_loop_T c bp e bc encx enc g l acc hf]

/-- What the arms of the assertions read from the interpreter core: layer 2, and each other. -/
structure SaneIn (c : Noun) : Prop where
  l2 : slot? read.layer2.axis c = some layer2
  exits : slot? eval_exits.axis c = some eval_exits.arm
  writes : slot? eval_writes.axis c = some eval_writes.arm
  topo : slot? eval_topo.axis c = some eval_topo.arm
  ends : slot? eval_ends.axis c = some eval_ends.arm
  flow : slot? eval_flow.axis c = some eval_flow.arm

/-- The state of the walk of `+eval-topo` as a noun. -/
noncomputable def topoAccN (a : List Nat × CSet) : Noun := C (listNoun A a.1) (HoonSet.toNoun a.2)

/-- The subject of the loop of `+eval-topo`. -/
noncomputable abbrev topoS (c gb : Noun) (bl : TreapMap mugF Blob) (n o : Nat) (out : List Nat) (saw : CSet) : Noun :=
  C eval_topo.loop (C (A n) (C (A o) (C (listNoun A out) (C (HoonSet.toNoun saw)
    (C gb (C (HoonMap.toNoun Blob.toNoun bl) c))))))

set_option maxHeartbeats 4000000 in
/-- The loop of `+eval-topo` is the walk `dfsT`. -/
theorem eval_topo_loop (c gb : Noun) (hc : SaneIn c) (bl : TreapMap mugF Blob) :
    ∀ (n o : Nat) (out : List Nat) (saw : CSet),
    nock (topoS c gb bl n o out saw) eval_topo.loop
      = (dfsT bl n o (out, saw)).map topoAccN := by
  have hl2 := hc.l2
  have hl1 := slot_tail_of hc.l2 layer2_layer1
  have hex := hc.exits
  simp only [read.layer2.axis, Nat.reduceMul, Nat.reduceAdd] at hl1 hl2
  simp only [eval_exits.axis] at hex
  have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  intro n
  induction n with
  | zero =>
    intro o out saw
    nock_open eval_topo.loop
    simp [nock_exec, dfsT]
  | succ n ih =>
    intro o out saw
    have hput := put_in_cs saw o
    have hg := getF_hoonMap Blob.toNoun bl o
    cases e : HoonMap.get bl o with
    | none =>
      rw [e] at hg
      nock_open eval_topo.loop
      simp [nock_exec, dfsT, e, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm, hput, roll.arm_at, roll_arm,
        hex, eval_exits_arm, by.arm_at, by_arm, by.got.arm_at, got_arm, got_gate_nil layer2 hnd _ _ hg]
    | some b =>
      rw [e] at hg
      have hgot := got_gate layer2 hnd _ _ _ hg
      have hexg := eval_exits_gate c b.fin
      -- the step of the fold
      have hstep : ∀ j ∈ Opt.getJmps b.fin, ∀ acc : List Nat × CSet,
          nock (C eval_topo.gate (C (C j.toNoun (topoAccN acc))
            (topoS c gb bl (n + 1) o out (HoonSet.put saw o)))) eval_topo.gate
          = (if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc).map topoAccN := by
        intro j _ acc
        have hhas := has_in_cs acc.2 j.there
        by_cases hm : j.there ∈ HoonSet.toList acc.2
        · nock_open eval_topo.gate
          simp [nock_exec, nock_ite, Jmp.toNoun, topoAccN, hl2, in.arm_at, in_arm, in.has.arm_at, has_in_arm,
            hhas, hm]
        · have hrec := ih j.there acc.1 acc.2
          nock_open eval_topo.gate
          simp [nock_exec, nock_ite, Jmp.toNoun, topoAccN, hl2, hl1, in.arm_at, in_arm, in.has.arm_at,
            has_in_arm, hhas, hm, dec.arm_at, dec_arm, dec_gate, hrec]
      have hroll := roll_gate_T layer2 eval_topo.gate (C (A 0) (A 0))
        (topoS c gb bl (n + 1) o out (HoonSet.put saw o)) Jmp.toNoun topoAccN
        (fun j acc => if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc)
        (Opt.getJmps b.fin) (out, HoonSet.put saw o) hstep
      simp only [← listNoun_eq_listN, topoAccN] at hroll
      nock_open eval_topo.loop
      simp only [topoS] at hroll
      cases er : (Opt.getJmps b.fin).foldlM
          (fun acc j => if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc)
          (out, HoonSet.put saw o) with
      | none =>
        rw [er] at hroll
        simp [nock_exec, dfsT, e, er, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm, hput, roll.arm_at,
          roll_arm, hex, eval_exits_arm, hexg, by.arm_at, by_arm, by.got.arm_at, got_arm, hgot, Blob.toNoun,
          hroll]
      | some r =>
        rw [er] at hroll
        simp [nock_exec, dfsT, e, er, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm, hput, roll.arm_at,
          roll_arm, hex, eval_exits_arm, hexg, by.arm_at, by_arm, by.got.arm_at, got_arm, hgot, Blob.toNoun,
          hroll, topoAccN, listNoun]

@[nock_exec] theorem eval_topo_arm (c : Noun) :
    nock c eval_topo.arm = some (C eval_topo.battery (C (A 0) c)) := by
  nock_open eval_topo.arm; simp only [nock_exec]

/-- `+eval-topo` is `bbTopo` of the optimizer's model, with one more than the number of blocks for fuel. -/
theorem eval_topo_gate (c : Noun) (hc : SaneIn c) (bl : TreapMap mugF Blob) :
    nock (C eval_topo.battery (C (HoonMap.toNoun Blob.toNoun bl) c)) eval_topo.battery
      = (Opt.bbTopo ((HoonMapKeys.keys bl).length + 1) bl).map (listNoun A) := by
  have hl2 := hc.l2
  simp only [read.layer2.axis] at hl2
  have hloop := eval_topo_loop c eval_topo.battery hc bl ((HoonMapKeys.keys bl).length + 1) 0 []
    (HoonSet.empty : CSet)
  rw [← bbTopoT_eq (S := CSet)]
  simp only [topoS, listNoun, HoonSet.toNoun_empty] at hloop
  nock_open eval_topo.battery
  simp only [bbTopoT]
  cases er : dfsT bl ((HoonMapKeys.keys bl).length + 1) 0 (([] : List Nat), (HoonSet.empty : CSet)) with
  | none =>
    rw [er] at hloop
    simp [nock_exec, hl2, by.arm_at, by_arm, by.wyt.arm_at, wyt_by_treap, hloop]
  | some r =>
    rw [er] at hloop
    simp [nock_exec, hl2, by.arm_at, by_arm, by.wyt.arm_at, wyt_by_treap, hloop, topoAccN]

/-! ## `+eval-sane`

```hoon
++  eval-sane
  |=  s=straight-out
  ^-  ?
  =/  topo=(list @uwoo)  (eval-topo blocks.s)
  ?&  =|  don=(set @uwoo)
      |-  ^-  ?
      ?~  topo  &
      =.  don  (~(put in don) i.topo)
      ?&  %+  levy  (eval-exits fin:(~(got by blocks.s) i.topo))
          |=(j=jmp !(~(has in don) there.j))
        ::
          $(topo t.topo)
      ==
    ::
      =|  saw=(set @uvre)
      |-  ^-  ?
      ?~  topo  &
      =/  b=blob-out  (~(got by blocks.s) i.topo)
      =/  def=(list @uvre)  (weld par.b (murn body.b eval-writes))
      |-  ^-  ?
      ?~  def  ^$(topo t.topo)
      ?&  (gte i.def n-args.s)
          !(~(has in saw) i.def)
          $(def t.def, saw (~(put in saw) i.def))
      ==
  ==
```
-/

/-- The first loop of `+eval-flow`: no exit of a block leads to a block that is not after it in the order. -/
noncomputable def saneFwd (bl : TreapMap mugF Blob) : List Nat → CSet → Option Bool
  | [], _ => some true
  | o :: t, don =>
    (HoonMap.get bl o).bind fun b =>
      if (Opt.getJmps b.fin).all (fun j => !decide (j.there ∈ HoonSet.toList (HoonSet.put don o)))
      then saneFwd bl t (HoonSet.put don o) else some false

/-- The innermost loop of `+eval-flow`: the registers a block defines are not arguments and not defined before;
the registers defined so far, `none` when the check fails. -/
noncomputable def saneDefs (nargs : Nat) : List Nat → CSet → Option CSet
  | [], saw => some saw
  | d :: t, saw =>
    if nargs ≤ d ∧ d ∉ HoonSet.toList saw then saneDefs nargs t (HoonSet.put saw d) else none

/-- The registers a block defines: its parameters, and the destinations of its operations. -/
def blobDefs (b : Blob) : List Nat := b.par ++ b.body.filterMap Opt.aliasDst

/-- The second loop of `+eval-flow`: each register is defined once, and none is an argument. -/
noncomputable def saneDef (nargs : Nat) (bl : TreapMap mugF Blob) : List Nat → CSet → Option Bool
  | [], _ => some true
  | o :: t, saw =>
    (HoonMap.get bl o).bind fun b =>
      match saneDefs nargs (blobDefs b) saw with
      | none => some false
      | some saw' => saneDef nargs bl t saw'

/-- **`+eval-flow`** as a model: `none` where the arm crashes (a block that the walk reaches is absent). -/
noncomputable def evalFlowM (s : Straight (TreapMap mugF)) : Option Bool :=
  (Opt.bbTopo ((HoonMapKeys.keys s.blocks).length + 1) s.blocks).bind fun topo =>
    (saneFwd s.blocks topo HoonSet.empty).bind fun a =>
      if a then saneDef s.nargs s.blocks topo HoonSet.empty else some false

theorem murn_loop_T {α β : Type} (c bp bs bc : Noun) (encx : α → Noun) (enc : β → Noun) (g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, nock (C bp (C (encx x) bc)) bp = some (unitNoun enc (g x))) →
    nock (C murn.loop (C murn.battery (C (C (listNoun encx l) (C bp (C bs bc))) c))) murn.loop
      = some (listNoun enc (l.filterMap g)) := by
  intro l
  induction l with
  | nil => intro _; nock_open murn.loop; simp [nock_exec, listNoun]
  | cons x xs ih =>
    intro hf
    have hx := hf x (by simp)
    have hxs := ih (fun y hy => hf y (by simp [hy]))
    nock_open murn.loop
    cases e : g x with
    | none => rw [e] at hx; simp [nock_exec, hx, hxs, unitNoun, listNoun, e]
    | some v => rw [e] at hx; simp [nock_exec, hx, hxs, unitNoun, listNoun, e]

@[nock_exec] theorem murn_arm (c : Noun) :
    nock c murn.arm = some (C murn.battery (C (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) c)) := by
  nock_open murn.arm; simp [nock_exec]

theorem murn_gate_T {α β : Type} (c : Noun) (hc : HomoIn c) (bp bs bc : Noun) (encx : α → Noun) (enc : β → Noun)
    (g : α → Option β) (l : List α)
    (hf : ∀ x ∈ l, nock (C bp (C (encx x) bc)) bp = some (unitNoun enc (g x))) :
    nock (C murn.battery (C (C (listNoun encx l) (C bp (C bs bc))) c)) murn.battery
      = some (listNoun enc (l.filterMap g)) := by
  nock_open murn.battery
  simp only [nock_exec, hc, homo_arm, murn_loop_T c bp bs bc encx enc g l hf]

/-- The subject of the two outer loops of `+eval-flow`: the loop, its set, the order that is left, and the
gate. -/
noncomputable abbrev saneS (lp c : Noun) (s : Straight (TreapMap mugF)) (set : CSet) (topo : List Nat) : Noun :=
  C lp (C (HoonSet.toNoun set) (C (listNoun A topo) (C eval_flow.battery (C s.toNoun c))))

/-- The test of the gate of `+levy` in the first loop, on nouns. -/
noncomputable def fwdP (don : CSet) : Noun → Bool
  | Noun.cell _ (Noun.atom t) => !decide (t ∈ HoonSet.toList don)
  | _ => true

set_option maxHeartbeats 4000000 in
/-- The first loop of `+eval-flow`. -/
theorem eval_flow_loop0 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) :
    ∀ (topo : List Nat) (don : CSet),
    nock (saneS eval_flow.loop0 c s don topo) eval_flow.loop0 = (saneFwd s.blocks topo don).map loob := by
  have hl2 := hc.l2
  have hex := hc.exits
  simp only [read.layer2.axis] at hl2
  simp only [eval_exits.axis] at hex
  have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  intro topo
  induction topo with
  | nil =>
    intro don
    nock_open eval_flow.loop0
    simp [nock_exec, listNoun, saneFwd, loob]
  | cons o t ih =>
    intro don
    have hput := put_in_cs don o
    have hg := getF_hoonMap Blob.toNoun s.blocks o
    cases e : HoonMap.get s.blocks o with
    | none =>
      rw [e] at hg
      nock_open eval_flow.loop0
      simp [nock_exec, listNoun, saneFwd, e, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm, hput,
        levy.arm_at, levy_arm, hex, eval_exits_arm, by.arm_at, by_arm, by.got.arm_at, got_arm, Straight.toNoun,
        got_gate_nil layer2 hnd _ _ hg]
    | some b =>
      rw [e] at hg
      have hgot := got_gate layer2 hnd _ _ _ hg
      have hexg := eval_exits_gate c b.fin
      have hstep : ∀ x ∈ (Opt.getJmps b.fin).map Jmp.toNoun,
          nock (C eval_flow.gate (C x (saneS eval_flow.loop0 c s (HoonSet.put don o) (o :: t)))) eval_flow.gate
            = some (loob (fwdP (HoonSet.put don o) x)) := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        have hhas := has_in_cs (HoonSet.put don o) j.there
        nock_open eval_flow.gate
        by_cases hm : j.there ∈ HoonSet.toList (HoonSet.put don o) <;>
          simp [nock_exec, nock_ite, Jmp.toNoun, fwdP, hl2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas,
            hm, loob]
      have hlevy := levy_gate layer2 eval_flow.gate (C (A 0) (A 0))
        (saneS eval_flow.loop0 c s (HoonSet.put don o) (o :: t)) (fwdP (HoonSet.put don o)) _ hstep
      have hall : ((Opt.getJmps b.fin).map Jmp.toNoun).all (fwdP (HoonSet.put don o))
          = (Opt.getJmps b.fin).all (fun j => !decide (j.there ∈ HoonSet.toList (HoonSet.put don o))) := by
        rw [List.all_map]; rfl
      rw [hall, ← listNoun_eq_listN] at hlevy
      simp only [saneS, listNoun, Straight.toNoun] at hlevy
      have hrec := ih (HoonSet.put don o)
      simp only [saneS, Straight.toNoun] at hrec
      nock_open eval_flow.loop0
      by_cases hp : (Opt.getJmps b.fin).all (fun j => !decide (j.there ∈ HoonSet.toList (HoonSet.put don o)))
          = true
      · rw [hp] at hlevy
        have hm : saneFwd s.blocks (o :: t) don = saneFwd s.blocks t (HoonSet.put don o) := by
          simp only [saneFwd, e, Option.bind_some, hp, ↓reduceIte]
        rw [hm]
        cases er : saneFwd s.blocks t (HoonSet.put don o) with
        | none =>
          rw [er] at hrec
          simp [nock_exec, nock_ite, listNoun, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm,
            hput, levy.arm_at, levy_arm, hex, eval_exits_arm, hexg, by.arm_at, by_arm, by.got.arm_at, got_arm,
            Straight.toNoun, hgot, Blob.toNoun, hlevy, loob, hrec]
        | some r =>
          rw [er] at hrec
          cases r <;>
          simp [nock_exec, nock_ite, listNoun, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm,
            hput, levy.arm_at, levy_arm, hex, eval_exits_arm, hexg, by.arm_at, by_arm, by.got.arm_at, got_arm,
            Straight.toNoun, hgot, Blob.toNoun, hlevy, loob, hrec]
      · have hp' : (Opt.getJmps b.fin).all (fun j => !decide (j.there ∈ HoonSet.toList (HoonSet.put don o)))
            = false := by simpa using hp
        rw [hp'] at hlevy
        have hm : saneFwd s.blocks (o :: t) don = some false := by
          simp only [saneFwd, e, Option.bind_some, hp', Bool.false_eq_true, ↓reduceIte]
        rw [hm]
        simp [nock_exec, nock_ite, listNoun, hl2, in.arm_at, in_arm, in.put.arm_at, put_in_arm,
          hput, levy.arm_at, levy_arm, hex, eval_exits_arm, hexg, by.arm_at, by_arm, by.got.arm_at, got_arm,
          Straight.toNoun, hgot, Blob.toNoun, hlevy, loob]

/-- The subject of the innermost loop of `+eval-flow`. -/
noncomputable abbrev defsS (c : Noun) (s : Straight (TreapMap mugF)) (defs : List Nat) (b : Blob) (saw : CSet)
    (topo : List Nat) : Noun :=
  C eval_flow.loop1 (C (listNoun A defs) (C b.toNoun (saneS eval_flow.loop2 c s saw topo)))

set_option maxHeartbeats 4000000 in
/-- The innermost loop of `+eval-flow`, given the second loop on the rest of the order. -/
theorem eval_flow_loop1 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) (b : Blob) (o : Nat)
    (t : List Nat) (res : CSet → Option Bool)
    (hrec : ∀ saw, nock (saneS eval_flow.loop2 c s saw t) eval_flow.loop2 = (res saw).map loob) :
    ∀ (defs : List Nat) (saw : CSet),
    nock (defsS c s defs b saw (o :: t)) eval_flow.loop1
      = (match saneDefs s.nargs defs saw with
         | none => some false
         | some saw' => res saw').map loob := by
  have hl2 := hc.l2
  have hl1 := slot_tail_of hc.l2 layer2_layer1
  simp only [read.layer2.axis, Nat.reduceMul, Nat.reduceAdd] at hl1 hl2
  intro defs
  induction defs with
  | nil =>
    intro saw
    have h := hrec saw
    simp only [saneS, Straight.toNoun] at h
    nock_open eval_flow.loop1
    simp [nock_exec, listNoun, saneDefs, Straight.toNoun, h]
  | cons d ds ih =>
    intro saw
    have hgte := gte_gate layer1 arith_layer1.2.2.2.1 d s.nargs
    have hhas := has_in_cs saw d
    have hput := put_in_cs saw d
    have hnext := ih (HoonSet.put saw d)
    simp only [defsS, saneS, Straight.toNoun, listNoun] at hnext
    nock_open eval_flow.loop1
    by_cases h1 : s.nargs ≤ d
    · by_cases h2 : d ∈ HoonSet.toList saw
      · simp [nock_exec, nock_ite, listNoun, saneDefs, Straight.toNoun, hl1, hl2, gte.arm_at, gte_arm, hgte, h1,
          h2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas, loob]
      · cases er : (match saneDefs s.nargs ds (HoonSet.put saw d) with
            | none => some false
            | some saw' => res saw') with
        | none =>
          rw [er] at hnext
          simp [nock_exec, nock_ite, listNoun, saneDefs, Straight.toNoun, hl1, hl2, gte.arm_at, gte_arm, hgte, h1,
            h2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas, in.put.arm_at, put_in_arm, hput, loob, hnext,
            er]
        | some r =>
          rw [er] at hnext
          cases r <;>
          simp [nock_exec, nock_ite, listNoun, saneDefs, Straight.toNoun, hl1, hl2, gte.arm_at, gte_arm, hgte, h1,
            h2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas, in.put.arm_at, put_in_arm, hput, loob, hnext,
            er]
    · simp [nock_exec, nock_ite, listNoun, saneDefs, Straight.toNoun, hl1, hl2, gte.arm_at, gte_arm, hgte, h1,
        loob]

set_option maxHeartbeats 4000000 in
/-- The second loop of `+eval-flow`. -/
theorem eval_flow_loop2 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) :
    ∀ (topo : List Nat) (saw : CSet),
    nock (saneS eval_flow.loop2 c s saw topo) eval_flow.loop2 = (saneDef s.nargs s.blocks topo saw).map loob := by
  have hl2 := hc.l2
  have hwr := hc.writes
  simp only [read.layer2.axis] at hl2
  simp only [eval_writes.axis] at hwr
  have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  intro topo
  induction topo with
  | nil =>
    intro saw
    nock_open eval_flow.loop2
    simp [nock_exec, listNoun, saneDef, loob]
  | cons o t ih =>
    intro saw
    have hg := getF_hoonMap Blob.toNoun s.blocks o
    cases e : HoonMap.get s.blocks o with
    | none =>
      rw [e] at hg
      nock_open eval_flow.loop2
      simp [nock_exec, listNoun, saneDef, e, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, Straight.toNoun,
        got_gate_nil layer2 hnd _ _ hg]
    | some b =>
      rw [e] at hg
      have hgot := got_gate layer2 hnd _ _ _ hg
      have hmurn := murn_gate_T layer2 homoIn_layer2 eval_writes.battery eval_writes.bunt c Pole.toNoun A
        Opt.aliasDst b.body (fun p _ => eval_writes_gate c p)
      have hweld := weld_gate_list layer2 (b.par.map A) ((b.body.filterMap Opt.aliasDst).map A)
      rw [← List.map_append, ← listNoun_eq_listN, ← listNoun_eq_listN, ← listNoun_eq_listN] at hweld
      have hl1 := eval_flow_loop1 c hc s b o t (saneDef s.nargs s.blocks t) ih (blobDefs b) saw
      simp only [defsS, saneS, Straight.toNoun, listNoun, blobDefs, Blob.toNoun] at hl1
      nock_open eval_flow.loop2
      simp [nock_exec, listNoun, saneDef, e, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, Straight.toNoun,
        hgot, Blob.toNoun, weld.arm_at, weld_arm, murn.arm_at, murn_arm, hwr, eval_writes_arm, hmurn, hweld,
        blobDefs]
      simpa only [saneS, Straight.toNoun, listNoun, Blob.toNoun] using hl1

/-- The sample that the arm `+eval-flow` builds its gate with. -/
def eval_flow.bunt : Noun := C (C (A 0x656e6f6e) (A 0)) (C (A 0) (A 0))

@[nock_exec] theorem eval_flow_arm (c : Noun) :
    nock c eval_flow.arm = some (C eval_flow.battery (C eval_flow.bunt c)) := by
  nock_open eval_flow.arm; simp only [nock_exec]; rfl

set_option maxHeartbeats 4000000 in
/-- **`+eval-flow`** is its model. -/
theorem eval_flow_gate (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) :
    nock (C eval_flow.battery (C s.toNoun c)) eval_flow.battery = (evalFlowM s).map loob := by
  have htp := hc.topo
  simp only [eval_topo.axis] at htp
  have htopo := eval_topo_gate c hc s.blocks
  nock_open eval_flow.battery
  unfold evalFlowM
  cases et : Opt.bbTopo ((HoonMapKeys.keys s.blocks).length + 1) s.blocks with
  | none =>
    rw [et] at htopo
    simp [nock_exec, Straight.toNoun, htp, eval_topo_arm, htopo]
  | some topo =>
    rw [et] at htopo
    have h0 := eval_flow_loop0 c hc s topo HoonSet.empty
    have h2 := eval_flow_loop2 c hc s topo HoonSet.empty
    simp only [saneS, Straight.toNoun, HoonSet.toNoun_empty] at h0 h2
    cases e0 : saneFwd s.blocks topo HoonSet.empty with
    | none =>
      rw [e0] at h0
      simp [nock_exec, Straight.toNoun, htp, eval_topo_arm, htopo, h0, e0]
    | some a =>
      rw [e0] at h0
      cases a with
      | false => simp [nock_exec, nock_ite, Straight.toNoun, htp, eval_topo_arm, htopo, h0, loob, e0]
      | true =>
        cases e2 : saneDef s.nargs s.blocks topo HoonSet.empty with
        | none =>
          rw [e2] at h2
          simp [nock_exec, nock_ite, Straight.toNoun, htp, eval_topo_arm, htopo, h0, h2, loob, e0, e2]
        | some r =>
          rw [e2] at h2
          cases r <;> simp [nock_exec, nock_ite, Straight.toNoun, htp, eval_topo_arm, htopo, h0, h2, loob, e0, e2]

/-! ## `+eval-ends` -/

/-- Whether a block ends in a `%hop`. -/
def isHop : Termin → Bool
  | Termin.hop _ => true
  | _ => false

/-- The constant of a `%lti` is a direct atom. -/
def ltiOK : Termin → Bool
  | Termin.lti n _ _ _ => decide (n < 2147483648)
  | _ => true

/-- The test of `+eval-ends` on an exit `j` of a block that ends in `fin`: it goes to a block and passes as many
arguments as the block has parameters, none where `fin` is a test. -/
def endOK (bl : TreapMap mugF Blob) (fin : Termin) (j : Jmp) : Bool :=
  match HoonMap.get bl j.there with
  | none => false
  | some t => decide (j.args.length = t.par.length) && (isHop fin || j.args.isEmpty)

/-- A `%dox` returns eight parts at most. -/
def doxOK : Termin → Bool
  | Termin.dox v _ => decide (v.length < 9)
  | _ => true

/-- A `%rtl` takes a part by an index below eight. -/
def rtlOK : Pole → Bool
  | Pole.rtl i _ => decide (i < 8)
  | _ => true

/-- The test of `+eval-ends` on a block. -/
def blobEnds (bl : TreapMap mugF Blob) (b : Blob) : Bool :=
  ltiOK b.fin && (doxOK b.fin && (b.body.all rtlOK && (Opt.getJmps b.fin).all (endOK bl b.fin)))

/-- **`+eval-ends`** as a model: the test on every block of the map. -/
noncomputable def evalEnds (s : Straight (TreapMap mugF)) : Bool :=
  (TreapMap.tap s.blocks).all fun p => blobEnds s.blocks p.2

/-- **`+eval-sane`** as a model: `+eval-ends`, then `+eval-flow`. -/
noncomputable def evalSaneM (s : Straight (TreapMap mugF)) : Option Bool :=
  if evalEnds s then evalFlowM s else some false

/-- The assertion of `+eval-blob` on the code it is about to run. -/
noncomputable def evalSane (s : Straight (TreapMap mugF)) : Bool := decide (evalSaneM s = some true)

theorem levy_loop_T {α : Type} (c bp bs bc : Noun) (enc : α → Noun) (q : α → Bool) : ∀ (l : List α),
    (∀ x ∈ l, nock (C bp (C (enc x) bc)) bp = some (loob (q x))) →
    nock (C levy.loop (C levy.battery (C (C (listNoun enc l) (C bp (C bs bc))) c))) levy.loop
      = some (loob (l.all q)) := by
  intro l
  induction l with
  | nil => intro _; nock_open levy.loop; simp [nock_exec, listNoun]
  | cons x xs ih =>
    intro hf
    have hx := hf x (by simp)
    have hxs := ih (fun y hy => hf y (by simp [hy]))
    nock_open levy.loop
    cases hp : q x <;> simp [nock_exec, listNoun, hx, hxs, hp]

/-- `+levy` on a gate that computes a test `q` of a model, on the nouns of its values. -/
theorem levy_gate_T {α : Type} (c bp bs bc : Noun) (enc : α → Noun) (q : α → Bool) (l : List α)
    (hf : ∀ x ∈ l, nock (C bp (C (enc x) bc)) bp = some (loob (q x))) :
    nock (C levy.battery (C (C (listNoun enc l) (C bp (C bs bc))) c)) levy.battery = some (loob (l.all q)) := by
  nock_open levy.battery
  simp only [nock_exec, levy_loop_T c bp bs bc enc q l hf]

/-- The subject of the gate of `+eval-ends`. -/
noncomputable abbrev endsS (c : Noun) (s : Straight (TreapMap mugF)) : Noun := C eval_ends.battery (C s.toNoun c)

/-- The subject of the test of a block in `+eval-ends`. -/
noncomputable abbrev endsB (c : Noun) (s : Straight (TreapMap mugF)) (o : Nat) (b : Blob) : Noun :=
  C eval_ends.gate2 (C (C (A o) b.toNoun) (endsS c s))

/-- The steps of the test of an exit in `+eval-ends`. -/
local macro "ends0_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [nock_exec, nock_ite, Jmp.toNoun, Termin.toNoun, Blob.toNoun, endOK, isHop, by.arm_at, by_arm,
      by.get.arm_at, get_arm, lent.arm_at, lent_arm, Straight.toNoun, unitNoun, loob, Tag.lti, Tag.clq, Tag.eqq,
      Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, $ts,*])

set_option maxHeartbeats 4000000 in
/-- The test of an exit in `+eval-ends`. -/
theorem eval_ends_gate1 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) (o : Nat) (par : List Nat)
    (body : List Pole) (fin : Termin) (j : Jmp) :
    nock (C eval_ends.gate1 (C j.toNoun (endsB c s o ⟨par, body, fin⟩))) eval_ends.gate1
      = some (loob (endOK s.blocks fin j)) := by
  have hl2 := hc.l2
  simp only [read.layer2.axis] at hl2
  have hnd : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg := getF_hoonMap Blob.toNoun s.blocks j.there
  have hget := get_gate layer2 hnd _ _ _ hg
  have hla : nock (C lent.battery (C (listNoun (unitNoun A) j.args) layer2)) lent.battery
      = some (A j.args.length) := by
    rw [listNoun_listN]; simpa using lent_gate layer2 (j.args.map (unitNoun A))
  nock_open eval_ends.gate1
  cases e : HoonMap.get s.blocks j.there with
  | none =>
    rw [e] at hget
    simp [nock_exec, nock_ite, Jmp.toNoun, endOK, e, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm,
      Straight.toNoun, hget, unitNoun, loob]
  | some t =>
    rw [e] at hget
    have hlp : nock (C lent.battery (C (listNoun A t.par) layer2)) lent.battery = some (A t.par.length) := by
      rw [listNoun_listN]; simpa using lent_gate layer2 (t.par.map A)
    simp only [unitNoun, Blob.toNoun] at hget
    generalize t.fin.toNoun = tfn at hget
    have hE : j.args.isEmpty = decide (A 0 = listNoun (unitNoun A) j.args) := by
      cases j.args <;> simp [listNoun]
    by_cases hz : A 0 = listNoun (unitNoun A) j.args
    · have hz' := eq_true hz
      by_cases h1 : j.args.length = t.par.length <;> cases fin <;> ends0_simp [e, hl2, hget, hla, hlp, hE, hz', h1]
    · have hz' := eq_false hz
      by_cases h1 : j.args.length = t.par.length <;> cases fin <;> ends0_simp [e, hl2, hget, hla, hlp, hE, hz', h1]

/-- The sample that `+eval-ends` builds the test of a block with. -/
def eval_ends.bunt1 : Noun :=
  C (A 0) (C (A 0) (C (A 0) (C (A 0x69746c) (C (A 0) (C (A 0) (C (C (A 0) (A 0)) (C (A 0) (A 0))))))))

set_option maxHeartbeats 4000000 in
/-- The test of a `%rtl` in `+eval-ends`. -/
theorem eval_ends_gate0 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) (o : Nat) (par : List Nat)
    (body : List Pole) (fin : Termin) (p : Pole) :
    nock (C eval_ends.gate0 (C p.toNoun (endsB c s o ⟨par, body, fin⟩))) eval_ends.gate0
      = some (loob (rtlOK p)) := by
  have hl1 := slot_tail_of hc.l2 layer2_layer1
  simp only [read.layer2.axis] at hl1
  have hlth := arith_layer1.2.2.2.1
  nock_open eval_ends.gate0
  cases p with
  | rtl i d =>
    by_cases hi : i < 8 <;>
    simp [nock_exec, nock_ite, Pole.toNoun, rtlOK, endsB, endsS, hl1, lth.arm_at, lth_arm, lth_gate layer1 hlth.2,
      loob, Tag.rtl, hi]
  | _ =>
    simp [nock_exec, nock_ite, Pole.toNoun, rtlOK, loob, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed,
      Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp,
      Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl]

set_option maxHeartbeats 4000000 in
/-- The test of a block in `+eval-ends`. -/
theorem eval_ends_gate2 (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) (o : Nat) (par : List Nat)
    (body : List Pole) (fin : Termin) :
    nock (endsB c s o ⟨par, body, fin⟩) eval_ends.gate2 = some (loob (blobEnds s.blocks ⟨par, body, fin⟩)) := by
  have hl2 := hc.l2
  have hex := hc.exits
  have hl1 := slot_tail_of hc.l2 layer2_layer1
  simp only [read.layer2.axis] at hl2 hl1
  simp only [eval_exits.axis] at hex
  have hlth := arith_layer1.2.2.2.1
  have hexg := eval_exits_gate c fin
  have hlevy := levy_gate_T layer2 eval_ends.gate1 (C (A 0) (A 0)) (endsB c s o ⟨par, body, fin⟩) Jmp.toNoun
    (endOK s.blocks fin) (Opt.getJmps fin) (fun j _ => eval_ends_gate1 c hc s o par body fin j)
  have hlevR := levy_gate_T layer2 eval_ends.gate0 (C (A 0x6c7472) (C (A 0) (A 0)))
    (endsB c s o ⟨par, body, fin⟩) Pole.toNoun rtlOK body (fun p _ => eval_ends_gate0 c hc s o par body fin p)
  simp only [endsB, endsS, Blob.toNoun, Straight.toNoun] at hlevy hlevR
  have hb : blobEnds s.blocks ⟨par, body, fin⟩
      = (ltiOK fin && (doxOK fin && (body.all rtlOK && (Opt.getJmps fin).all (endOK s.blocks fin)))) := rfl
  rw [hb]
  generalize (Opt.getJmps fin).all (endOK s.blocks fin) = av at hlevy ⊢
  generalize body.all rtlOK = ar at hlevR ⊢
  nock_open eval_ends.gate2
  cases av <;> cases ar <;> cases fin with
  | lti n x z o =>
    simp only [Termin.toNoun, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom] at hexg hlevy hlevR
    by_cases hn : n < 2147483648 <;>
    simp [nock_exec, nock_ite, Termin.toNoun, Blob.toNoun, ltiOK, doxOK, endsB, endsS, levy.arm_at, levy_arm,
      eval_exits_arm, lth.arm_at, lth_arm, lent.arm_at, lent_arm, Straight.toNoun, loob, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom,
      hl2, hl1, hex, hexg, hlevy, hlevR, lth_gate layer1 hlth.2, hn]
  | dox v n =>
    have hlv : nock (C lent.battery (C (listNoun A v) layer2)) lent.battery = some (A v.length) := by
      rw [listNoun_listN]; simpa using lent_gate layer2 (v.map A)
    simp only [Termin.toNoun, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom] at hexg hlevy hlevR
    by_cases hn : v.length < 9 <;>
    simp [nock_exec, nock_ite, Termin.toNoun, Blob.toNoun, ltiOK, doxOK, endsB, endsS, levy.arm_at, levy_arm,
      eval_exits_arm, lth.arm_at, lth_arm, lent.arm_at, lent_arm, Straight.toNoun, loob, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom,
      hl2, hl1, hex, hexg, hlevy, hlevR, lth_gate layer1 hlth.2, hlv, hn]
  | _ =>
    simp only [Termin.toNoun, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom] at hexg hlevy hlevR
    simp [nock_exec, nock_ite, Termin.toNoun, Blob.toNoun, ltiOK, doxOK, endsB, endsS, levy.arm_at, levy_arm,
      eval_exits_arm, lth.arm_at, lth_arm, lent.arm_at, lent_arm, Straight.toNoun, loob, Tag.lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp,
      Tag.jsf, Tag.don, Tag.dox, Tag.bom,
      hl2, hl1, hex, hexg, hlevy, hlevR, lth_gate layer1 hlth.2]

set_option maxHeartbeats 4000000 in
/-- **`+eval-ends`** is its model. -/
theorem eval_ends_gate (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) :
    nock (endsS c s) eval_ends.battery = some (loob (evalEnds s)) := by
  have hl2 := hc.l2
  simp only [read.layer2.axis] at hl2
  have ht : tapList (HoonMap.toNoun Blob.toNoun s.blocks)
      = (TreapMap.tap s.blocks).map (Tr.pairNoun Blob.toNoun) := TreapMap.tapList_toNoun Blob.toNoun s.blocks
  have htap : nock (C by.battery (C (HoonMap.toNoun Blob.toNoun s.blocks) layer2)) by.tap.arm
      = some (listNoun (Tr.pairNoun Blob.toNoun) (TreapMap.tap s.blocks)) := by
    rw [tap_arm, tap_loop, show A 0 = listN [] from rfl,
      tapF_list (Tree.of_isMap (isMap_hoonMap Blob.toNoun s.blocks)), List.append_nil, ht, listNoun_listN]
  have hlevy := levy_gate_T layer2 eval_ends.gate2 eval_ends.bunt1 (endsS c s) (Tr.pairNoun Blob.toNoun)
    (fun p => blobEnds s.blocks p.2) (TreapMap.tap s.blocks)
    (fun p _ => by obtain ⟨o, par, body, fin⟩ := p; exact eval_ends_gate2 c hc s o par body fin)
  simp only [endsS, Straight.toNoun, eval_ends.bunt1] at hlevy
  nock_open eval_ends.battery
  simp [nock_exec, endsS, Straight.toNoun, hl2, levy.arm_at, levy_arm, by.arm_at, by_arm, by.tap.arm_at, htap,
    hlevy, evalEnds]

@[nock_exec] theorem eval_ends_arm (c : Noun) :
    nock c eval_ends.arm = some (C eval_ends.battery (C eval_flow.bunt c)) := by
  nock_open eval_ends.arm; simp only [nock_exec]; rfl

@[nock_exec] theorem eval_sane_arm (c : Noun) :
    nock c eval_sane.arm = some (C eval_sane.battery (C eval_flow.bunt c)) := by
  nock_open eval_sane.arm; simp only [nock_exec]; rfl

set_option maxHeartbeats 4000000 in
/-- **`+eval-sane`** is its model. -/
theorem eval_sane_gate (c : Noun) (hc : SaneIn c) (s : Straight (TreapMap mugF)) :
    nock (C eval_sane.battery (C s.toNoun c)) eval_sane.battery = (evalSaneM s).map loob := by
  have hen := hc.ends
  have hfl := hc.flow
  simp only [eval_ends.axis, eval_flow.axis] at hen hfl
  have he := eval_ends_gate c hc s
  have hf := eval_flow_gate c hc s
  simp only [endsS] at he
  nock_open eval_sane.battery
  unfold evalSaneM
  cases ee : evalEnds s with
  | false =>
    rw [ee] at he
    simp [nock_exec, nock_ite, hen, eval_ends_arm, he, loob]
  | true =>
    rw [ee] at he
    cases ef : evalFlowM s with
    | none =>
      rw [ef] at hf
      simp [nock_exec, nock_ite, hen, hfl, eval_ends_arm, eval_flow_arm, he, hf, loob]
    | some r =>
      rw [ef] at hf
      cases r <;> simp [nock_exec, nock_ite, hen, hfl, eval_ends_arm, eval_flow_arm, he, hf, loob]

end Compiler
end Formalization
