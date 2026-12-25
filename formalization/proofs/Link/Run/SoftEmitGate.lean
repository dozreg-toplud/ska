import proofs.Link.Run.SoftEmitArm
import proofs.Link.Run.SoftWalkRe
import proofs.Link.Run.CopyLazy
import proofs.Link.Run.SoftFree
import proofs.Link.Library.TSet
import proofs.Link.Library.Higher
import proofs.Link.Library.LSet
import proofs.Link.Library.SetOps
import proofs.Link.State.Inj

/-!
# The gate `+soft-emit`: its calls of the library as one step each

`seMoves_link`, `seTries_link`: the two `+murn` over `tops.cut`; `seOnce`: the test that
the nouns are distinct; `seTom_link`: the table `tom`; `seRear_link`, `seSnip_link`: the pop of the epilogue
; `seFree`: `+soft-free` at the model's lists.
The formulas of the inner gates are written out here, and an entry gives `bp = ..` by `rfl`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana Hoon Compiler Pill

theorem seBlob_wut (b : Blob) : wut b.toNoun = A 0 := rfl
theorem seJmp_wut (j : Jmp) : wut j.toNoun = A 0 := rfl

/-- A block that ends in a jump without arguments, cell by cell (the subject of the trap `flag` is written so). -/
theorem seBlob_hop (l : List Pole) (n : Nat) : Blob.toNoun ⟨[], l, Termin.hop ⟨[], n⟩⟩
    = C (A 0) (C (listNoun Pole.toNoun l) (C (A Tag.hop) (C (A 0) (A n)))) := rfl

theorem seKin_call : kinNoun 0 = A 0x6c6c6163 := rfl
theorem seKin_tail : kinNoun 1 = A 0x6c696174 := rfl
theorem seKin_mean : kinNoun 2 = A Tag.mean := rfl

theorem seSnocHdp_link (lib : Lib) (l : List Pole) (n r : Nat) (f : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun Pole.toNoun l) (C (A 0x706468) (C (A n) (C (A r) f)))) layer2)) snoc.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [Pole.hdp n r f]))) :=
  snoc_link lib Pole.toNoun l (Pole.hdp n r f) gul tr

/-- The registers of the tries, a list under a name (the script opens a `map` of a cons). -/
def seFlats (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need)) : List (List Nat) :=
  (t :: ts).map fun e => flattenNeed e.2.2

/-- `(turn tries |=([q r ned] (flatten-need ned)))`: `hf` is the link of the inner bell. -/
theorem seFlats_link (lib : Lib) (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need)) {xl bp bs bc : Noun}
    (hl : xl = listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (t :: ts))
    (hf : ∀ (x : Nat × Nat × Need) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A x.1) (C (A x.2.1) (needNoun x.2.2))) bc)) bp = some (Tone.zero (listNoun A (flattenNeed x.2.2))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C xl (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun (listNoun A) (seFlats t ts))) :=
  turnT_link lib (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (listNoun A) (fun e => flattenNeed e.2.2)
    hl (fun x _ => hf x) gul tr

/-- The set of a list at the look sets is its set at the driver's sets. -/
theorem seDfs (lib : Lib) (l : List Nat) :
    HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : LS)) = Treap.setNoun (Treap.silt l : FinMap Nat Unit) := by
  have h := (siltLS_link lib l (A 0) []).symm.trans (siltT_link lib l (A 0) [])
  injection h with h
  injection h

/-- The two tables of the loop start empty (`=|`). -/
theorem seChk_nil : A 0 = softChkN Treap.empty :=
  letI : TKey (Nat × Nat) := pairKey
  (State.setNoun_empty (κ := Nat × Nat)).symm

theorem seGot_nil : A 0 = softGotN Treap.empty :=
  letI : TKey (Nat × Nat) := pairKey
  (State.toNoun_empty (κ := Nat × Nat) A).symm

/-- `(flop req)` at a list that the run has opened, the product under a name. -/
theorem seFlop (lib : Lib) (q0 : Nat × Need × Nat × Nat) (qs : List (Nat × Need × Nat × Nat)) :
    ∃ rl, (∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C flop.battery (C (C (reqNoun q0) (listNoun reqNoun qs)) layer2)) flop.battery
      = some (Tone.zero (listNoun reqNoun rl))) ∧ rl = (q0 :: qs).reverse :=
  ⟨_, fun gul tr => flop_link lib reqNoun (q0 :: qs) gul tr, rfl⟩

/-- The gate of the first `+murn` (the moves). -/
def seMoveF : Noun := C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 55))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 110))) (C (A 1) (A 0)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 58)) (C (A 0) (A 5)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 1) (A 7761773)) (C (C (A 0) (A 58)) (C (A 0) (A 5))))))))))))

/-- The gate of the second `+murn` (the tries). -/
def seTryF : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 54)))))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (C (A 0) (A 222)) (C (A 0) (A 223)))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27))))))))))

theorem seMoves_link (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun} (hb : bp = seMoveF) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) murn.battery = some (Tone.zero (listNoun Pole.toNoun (softMoves L))) := by
  subst hb
  refine murn_link lib _ Pole.toNoun _ rfl (fun x _ gul tr => ?_) gul tr
  obtain ⟨q, r, ned⟩ := x
  refine minkR_of_nock lib gul tr ?_
  cases ned with
  | this d => by_cases h : r = d <;> simp [seMoveF, nock_exec, needNoun, Tag.this, unitNoun, Pole.toNoun, Tag.mov, h]
  | both d a b => by_cases h : r = d <;> simp [seMoveF, nock_exec, needNoun, Tag.both, unitNoun, Pole.toNoun, Tag.mov, h]
  | none => simp [seMoveF, nock_exec, needNoun, Tag.none, unitNoun]
  | lax a b c d => simp [seMoveF, nock_exec, needNoun, Tag.lax, unitNoun]
  | pair a b => cases a <;> simp [seMoveF, nock_exec, needNoun, unitNoun]

theorem seTries_link (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun} (hb : bp = seTryF) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) murn.battery
      = some (Tone.zero (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (softTriesP L))) := by
  subst hb
  refine murn_link lib _ (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) _ rfl (fun x _ gul tr => ?_) gul tr
  obtain ⟨q, r, ned⟩ := x
  refine minkR_of_nock lib gul tr ?_
  cases ned with
  | this d => simp [seTryF, nock_exec, needNoun, Tag.this, unitNoun]
  | both d a b => simp [seTryF, nock_exec, needNoun, Tag.both, unitNoun]
  | none => simp [seTryF, nock_exec, needNoun, Tag.none, unitNoun]
  | lax a b c d => simp [seTryF, nock_exec, needNoun, Tag.lax, unitNoun]
  | pair a b => cases a <;> simp [seTryF, nock_exec, needNoun, unitNoun]

/-- The distinct nouns are as many as the nouns. -/
theorem seOnce {L : List (Nat × Nat × Need)} (h : Lazy.tagsOnce (L.map fun e => e.1) = true) :
    (HoonSet.toList ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : CSet))).length = L.length := by
  have hn := (tagsOnce_iff _).1 h
  generalize hm : (L.map fun e => e.1) = Knowledge at hn ⊢
  have hl : Knowledge.length = L.length := by rw [← hm, List.length_map]
  rw [← hl]
  have h1 : (HoonSet.toList (Knowledge.foldl HoonSet.put (HoonSet.empty : CSet))).Nodup := by
    rw [← ls_toList_cs (Knowledge.foldl HoonSet.put (HoonSet.empty : LS)) _ fun x => by
      rw [mem_foldl_put_empty, mem_foldl_put_empty]]
    exact treapKeys_nodup (Knowledge.foldl HoonSet.put (HoonSet.empty : LS)).t
  exact Nat.le_antisymm
    (nodup_len_le Knowledge _ h1 fun x hx => (mem_foldl_put_empty Knowledge x).1 hx).1
    (nodup_len_le _ Knowledge hn fun x hx => (mem_foldl_put_empty Knowledge x).2 hx).1

/-- `~(wyt in (silt ..))` of the distinct nouns, the set at the look sets (the script's `silt_cs_ls`). -/
theorem seWyt_link (lib : Lib) {L : List (Nat × Nat × Need)} (h : Lazy.tagsOnce (L.map fun e => e.1) = true) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.battery (C (HoonSet.toNoun ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : LS))) layer2))
      by.wyt.arm = some (Tone.zero (A L.length)) := by
  rw [← silt_cs_ls, wytIn_link lib, seOnce h]

/-- The same `+silt`, its list as the script's own step for `+turn` leaves it. -/
theorem seSilt_link (lib : Lib) (L : List (Nat × Nat × Need)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun (fun x : Nat × Nat × Need => A x.1) L) layer2)) silt.battery
      = some (Tone.zero (HoonSet.toNoun ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : CSet)))) := by
  rw [← silt_link lib (L.map fun e => e.1) gul tr, listNoun_map]

theorem alMap_foldr : ∀ m : List (Nat × Nat), alMap m = m.foldr (fun p t => HoonMap.put t p.1 p.2) HoonMap.empty
  | [] => rfl
  | p :: m => by rw [alMap, alMap_foldr m]; rfl

/-- `(malt ..)` is the table that `+soft-cons` reads. -/
theorem seMalt_link (lib : Lib) (L : List (Nat × Nat)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C malt.battery (C (listNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) L) layer2)) malt.battery
      = some (Tone.zero (HoonMap.toNoun A (alMap L.reverse))) := by
  rw [alMap_foldr, List.foldr_reverse]
  exact maltP_link lib A L gul tr

/-- The same table from the list as the script's own step for `+turn` leaves it. -/
theorem seTom_link (lib : Lib) (L : List (Nat × Nat × Need)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C malt.battery (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (A x.2.1)) L) layer2)) malt.battery
      = some (Tone.zero (HoonMap.toNoun A (alMap (L.map fun (q, r, _) => (q, r)).reverse))) := by
  rw [← seMalt_link lib (L.map fun (q, r, _) => (q, r)) gul tr, listNoun_map]

theorem seRear_link (lib : Lib) (i : List Pole) (p : Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C rear.battery (C (listNoun Pole.toNoun (i ++ [p])) c)) rear.battery = some (Tone.zero p.toNoun) := by
  rw [rear_link lib Pole.toNoun (i ++ [p]) c gul tr (by simp), List.getLast_concat]

theorem seSnip_link (lib : Lib) (i : List Pole) (p : Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snip.battery (C (listNoun Pole.toNoun (i ++ [p])) c)) snip.battery
      = some (Tone.zero (listNoun Pole.toNoun i)) := by
  rw [snip_link, List.dropLast_concat]

/-- The noun that a knowledge determines. -/
def seVal (st : Store) : Knowledge → Option Noun
  | .atom n => some (A n)
  | .lit i => some (st.env i)
  | .cell a b => match seVal st a, seVal st b with
    | some x, some y => some (C x y)
    | _, _ => none
  | _ => none

theorem seVal_sound {st : Store} : ∀ (k : Knowledge) (v y : Noun), seVal st k = some v → fits st k y → y = v
  | .atom n, v, y, h, hd => by cases h; exact hd
  | .lit i, v, y, h, hd => by cases h; exact hd
  | .cell a b, v, y, h, hd => by
    obtain ⟨h1, t1, rfl, ha, hb⟩ := hd
    unfold seVal at h
    split at h
    · rename_i x z hx hz
      cases h
      rw [seVal_sound a x h1 hx ha, seVal_sound b z t1 hz hb]
    · cases h
  | .any, _, _, h, _ => by cases h
  | .void, _, _, h, _ => by cases h
  | .when _ _, _, _, h, _ => by cases h

/-- "This noun fits this knowledge" for a trap that holds the core of the door at an EARLIER `gen`: cell by cell as
`prove_fits!`, and the core by `prove_fits_door!`. -/
syntax "prove_fits_soft_emit!" : tactic
macro_rules
  | `(tactic| prove_fits_soft_emit!) => `(tactic| first
      | exact trivial
      | assumption
      | exact fits_lit (by link_kernel_rfl)
      | exact rfl
      | (refine fits_door (mkStore_ok _) ‹fits _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | link_kernel_rfl | prove_fits_gen))
      | (apply fits_cellI <;> prove_fits_soft_emit!))

/-- The body of `+knit:so` on a first sock `[& f]`, as the nomm of `+soft-emit` has it inline (SKA evaluates the call
`(knit:so [& fol.b.s] (tel:so less.b.s))` in place, as it does `+tel:so`: `telSoR` of `SoftWalkRe.lean`), run on its gate.
The text of the nomm follows the pill. -/
noncomputable def knitSoR (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone := nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1684631414)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)))))

theorem knitSoR_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : nommG lib gul tr x
  (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1684631414)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))) = knitSoR lib gul tr x := rfl

theorem knitSoR_val (lib : Lib) (gul : Noun) (tr : Trace) (b c f : Noun) (k : Sock) :
    knitSoR lib gul tr (C b (C (C (C (A 0) f) (telN k)) c))
      = some (Tone.zero (So.knit (Sock.mk Cape.yes f) (So.tel k)).toNoun) := by
  unfold knitSoR telN
  rcases So.tel k with _ | ⟨c2, d2⟩ <;>
    simp [nommG, nock_exec, eqCode, Sock.toNoun, Cape.toNoun, So.knit, Tag.void]

/-- `+soft-free` from its lists: what the model's test says, on the sets of the run. -/
theorem seFree {blocks : TreapMap mugF Blob} {las n o : Nat} {dfn : List Nat} {b : Bool}
    (h : softFreeF blocks las dfn n [o] [] = some b) :
    softFreeT (S := LS) blocks las (Treap.silt dfn) n [o] HoonSet.empty = some b :=
  (softFreeT_eq blocks las _ dfn (softFree_silt dfn) n [o] _ [] SawOf.empty).trans h

theorem seJump_none (b : Bell) (s : Nat) : jumpOpR b Option.none (some s) [] = Termin.jsp b s := rfl
theorem seJump_some (b : Bell) (u : Noun) (s : Nat) : jumpOpR b (some u) (some s) [] = Termin.jsf b s (ringOfNoun u) := rfl

/-! ## The paths as a tree: what the paths share is said once, so that the run is made once -/

/-- The block `pes` of the call of the subject version. -/
inductive SePes (s : SoftCall) (rub : Nat) (g2 : Gen (TreapMap mugF)) (pes : Nat) (g : Gen (TreapMap mugF)) : Prop
  | tail (hk : s.kin = 1) (h1 : emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩ g2 = some (pes, g))
  | call (merge : Nat) (g3 g4 : Gen (TreapMap mugF)) (hk : s.kin = 0)
      (h1 : emit ⟨[g2.re + 1 + 1], [Pole.mov (g2.re + 1 + 1) s.pro], Termin.hop (jmp0 s.out)⟩
        { g2 with re := g2.re + 1 + 1 + 1 } = some (merge, g3))
      (h2 : emir s.plain ⟨[], [match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) g2.re k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) g2.re],
        Termin.hop ⟨[some g2.re], merge⟩⟩ g3 = some ((), g4))
      (h3 : emit ⟨[], [match s.key with
          | some k => Pole.csm s.b rub (g2.re + 1) k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] (g2.re + 1)],
        Termin.hop ⟨[some (g2.re + 1)], merge⟩⟩ g4 = some (pes, g))

/-- What comes after `+soft-cons`: by the kind. -/
inductive SeKin (o : Nat) (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) (g2 : Gen (TreapMap mugF)) (r : Unit × Gen (TreapMap mugF)) : Prop
  | rest (pes : Nat) (g3 : Gen (TreapMap mugF)) (hk : s.kin ≠ 2) (P : SePes s rub g2 pes g3)
      (R : SeRest o s ops tries ht lt wal kon pes g3 r)
  | mean (g3 g4 g5 g6 g7 g8 g9 : Gen (TreapMap mugF)) (epil join fail0 fail f epa epb : Nat) (bdy : Noun)
      (plab epib : List Pole) (plt : Nat) (hb : Bell) (hv : List Nat) (hf : Noun) (ept : Jmp)
      (hk : s.kin = 2) (hx : s.aux = some (epil, bdy))
      (h1 : emit ⟨[g2.re], [], Termin.hop (jmp0 s.out)⟩ { g2 with re := g2.re + 1 } = some (join, g3))
      (h2 : emit ⟨[], kon ++ [Pole.hdp Tag.mean rub bdy], Termin.hop ⟨[some rub], join⟩⟩ g3 = some (fail0, g4))
      (h3 : softWalksM wal fail0 g4 = some (fail, g5))
      (h4 : HoonMap.get g5.blocks s.plain = some ⟨[], plab, Termin.hop (jmp0 plt)⟩)
      (h5 : emir s.plain ⟨[], plab, Termin.hop ⟨[Option.none], join⟩⟩ g5 = some ((), g6))
      (h6 : softFlag s ops tries (jmp0 ht) (jmp0 lt) fail g6 = some (f, g7))
      (h7 : HoonMap.get g7.blocks epil = some ⟨[], epib ++ [Pole.hme hb hv hf], Termin.hop ept⟩)
      (h8 : emit ⟨[], [Pole.hme hb hv hf], Termin.hop ept⟩ g7 = some (epa, g8))
      (h9 : emit ⟨[], [Pole.hde Tag.mean g2.re bdy], Termin.hop ept⟩ g8 = some (epb, g9))
      (h10 : emir epil ⟨[], epib, Termin.brz f (jmp0 epa) (jmp0 epb)⟩ g9 = some r)

/-- What comes after the front: nothing to try, or `+soft-cons` and the kind. -/
inductive SeTail (o : Nat) (s : SoftCall) (tops : List (Nat × Nat × Need)) (ops : List Pole) (ht : Nat)
    (g1 : Gen (TreapMap mugF)) (r : Unit × Gen (TreapMap mugF)) : Prop
  | whole (h0 : softTriesP tops = []) (h1 : emir s.head ⟨[], ops, Termin.hop (jmp0 ht)⟩ g1 = some r)
  | cons (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need)) (lt : Nat) (wal : List SoftWalk) (kon : List Pole)
      (rub : Nat) (g2 : Gen (TreapMap mugF)) (K : SeCons s tops g1 t ts lt wal kon rub g2)
      (B : SeKin o s ops (t :: ts) ht lt wal kon rub g2 r)

theorem seRun_tree {o : Nat} {s : SoftCall} {g : Gen (TreapMap mugF)} {r : Unit × Gen (TreapMap mugF)}
    (h : SeRun o s g r) : (s.req = [] ∧ r = ((), g)) ∨
      ∃ axs opsC tops g1 body ht, SeFront s g axs opsC tops g1 body ht ∧
        SeTail o s tops (body ++ (opsC ++ softMoves tops)) ht g1 r := by
  cases h with
  | nil h hr => exact .inl ⟨h, hr⟩
  | whole axs opsC tops g1 body ht F h0 h1 => exact .inr ⟨axs, opsC, tops, g1, body, ht, F, .whole h0 h1⟩
  | tail axs opsC tops g1 g2 g3 body ht lt t ts wal kon rub pes F K hk h1 R =>
    exact .inr ⟨axs, opsC, tops, g1, body, ht, F,
      .cons t ts lt wal kon rub g2 K (.rest pes g3 (by omega) (.tail hk h1) R)⟩
  | call axs opsC tops g1 g2 g3 g4 g5 body ht lt t ts wal kon rub merge pes F K hk h1 h2 h3 R =>
    exact .inr ⟨axs, opsC, tops, g1, body, ht, F,
      .cons t ts lt wal kon rub g2 K (.rest pes g5 (by omega) (.call merge g3 g4 hk h1 h2 h3) R)⟩
  | mean axs opsC tops g1 g2 g3 g4 g5 g6 g7 g8 g9 body ht lt t ts wal kon rub epil join fail0 fail f epa epb bdy
      plab epib plt hb hv hf ept F K hk hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .inr ⟨axs, opsC, tops, g1, body, ht, F, .cons t ts lt wal kon rub g2 K
      (.mean g3 g4 g5 g6 g7 g8 g9 epil join fail0 fail f epa epb bdy plab epib plt hb hv hf ept hk hx
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)⟩

/-- `seFree` at the registers of the tries. -/
theorem seFree_tries {blocks : TreapMap mugF Blob} {las n o : Nat} {t : Nat × Nat × Need} {ts : List (Nat × Nat × Need)} {b : Bool}
    (h : softFreeF blocks las ((t :: ts).map fun (_, _, n) => flattenNeed n).flatten n [o] [] = some b) :
    softFreeT (S := LS) blocks las (Treap.silt (seFlats t ts).flatten) n [o] HoonSet.empty = some b :=
  seFree h

end Link
end Formalization
