import lemmas.Link.Mold.SoftEmitArm
import lemmas.Link.Mold.SoftWalkRe
import lemmas.Link.Mold.CopyLazy
import lemmas.Link.Pg.SoftFree
import lemmas.Link.Lib.TSet
import lemmas.Link.Lib.Higher
import lemmas.Link.Lib.LSet
import lemmas.Link.Lib.SetOps
import lemmas.Link.State.Inj

/-!
# The gate `+soft-emit`: its calls of the library as one step each (helper k32)

`seMoves_l2`, `seTries_l2`: the two `+murn` over `tops.cut` (Hoon 5475, 5488); `seHeads_l2`, `seOnce`: the test that
the nouns are distinct (5467); `seTom_l2`: the table `tom` (5538); `seRear_l2`, `seSnip_l2`: the pop of the epilogue
(5576, 5580); `seKno`: the sock `kno` of a deferred `%mean` (5544); `seFree`: `+soft-free` at the model's lists.
The formulas of the inner gates are written out here, and an entry pays `bp = ..` by `rfl`.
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

theorem seSnocHdp_l2 (lib : Lib) (l : List Pole) (n r : Nat) (f : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun Pole.toNoun l) (C (A 0x706468) (C (A n) (C (A r) f)))) layer2)) snoc.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [Pole.hdp n r f]))) :=
  snoc_l2 lib Pole.toNoun l (Pole.hdp n r f) gul tr

/-- The registers of the tries, a list under a name (the script opens a `map` of a cons). -/
def seFlats (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need)) : List (List Nat) :=
  (t :: ts).map fun e => flattenNeed e.2.2

/-- `(turn tries |=([q r ned] (flatten-need ned)))`: `hf` is the link of the inner bell. -/
theorem seFlats_l2 (lib : Lib) (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need)) {xl bp bs bc : Noun}
    (hl : xl = listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (t :: ts))
    (hf : ∀ (x : Nat × Nat × Need) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A x.1) (C (A x.2.1) (needNoun x.2.2))) bc)) bp = some (Tone.zero (listNoun A (flattenNeed x.2.2))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C xl (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun (listNoun A) (seFlats t ts))) :=
  turnT_l2 lib (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (listNoun A) (fun e => flattenNeed e.2.2)
    hl (fun x _ => hf x) gul tr

/-- The set of a list at the look sets is its set at the driver's sets. -/
theorem seDfs (lib : Lib) (l : List Nat) :
    HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : LS)) = Treap.setNoun (Treap.silt l : FinMap Nat Unit) := by
  have h := (siltLS_l2 lib l (A 0) []).symm.trans (siltT_l2 lib l (A 0) [])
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
  ⟨_, fun gul tr => flop_l2 lib reqNoun (q0 :: qs) gul tr, rfl⟩

/-- The gate of the first `+murn` (the moves). -/
def seMoveF : Noun := C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 55))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 110))) (C (A 1) (A 0)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 58)) (C (A 0) (A 5)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 1) (A 7761773)) (C (C (A 0) (A 58)) (C (A 0) (A 5))))))))))))

/-- The gate of the second `+murn` (the tries). -/
def seTryF : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 54)))))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 54)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (C (A 0) (A 222)) (C (A 0) (A 223)))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27))))))))))

theorem seMoves_l2 (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun} (hb : bp = seMoveF) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) murn.battery = some (Tone.zero (listNoun Pole.toNoun (softMoves L))) := by
  subst hb
  refine murn_l2 lib _ Pole.toNoun _ rfl (fun x _ gul tr => ?_) gul tr
  obtain ⟨q, r, ned⟩ := x
  refine minkR_of_nock lib gul tr ?_
  cases ned with
  | this d => by_cases h : r = d <;> simp [seMoveF, nock_exec, needNoun, Tag.this, unitNoun, Pole.toNoun, Tag.mov, h]
  | both d a b => by_cases h : r = d <;> simp [seMoveF, nock_exec, needNoun, Tag.both, unitNoun, Pole.toNoun, Tag.mov, h]
  | none => simp [seMoveF, nock_exec, needNoun, Tag.none, unitNoun]
  | lax a b c d => simp [seMoveF, nock_exec, needNoun, Tag.lax, unitNoun]
  | pair a b => cases a <;> simp [seMoveF, nock_exec, needNoun, unitNoun]

theorem seTries_l2 (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun} (hb : bp = seTryF) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) murn.battery
      = some (Tone.zero (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) (softTriesP L))) := by
  subst hb
  refine murn_l2 lib _ (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) _ rfl (fun x _ gul tr => ?_) gul tr
  obtain ⟨q, r, ned⟩ := x
  refine minkR_of_nock lib gul tr ?_
  cases ned with
  | this d => simp [seTryF, nock_exec, needNoun, Tag.this, unitNoun]
  | both d a b => simp [seTryF, nock_exec, needNoun, Tag.both, unitNoun]
  | none => simp [seTryF, nock_exec, needNoun, Tag.none, unitNoun]
  | lax a b c d => simp [seTryF, nock_exec, needNoun, Tag.lax, unitNoun]
  | pair a b => cases a <;> simp [seTryF, nock_exec, needNoun, unitNoun]

/-- `(turn tops |=([q r ned] q))`. -/
theorem seHeads_l2 (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun} (hb : bp = C (A 0) (A 12)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) turn.battery = some (Tone.zero (listNoun A (L.map fun e => e.1))) := by
  subst hb
  exact turnT_l2 lib (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) A (fun e => e.1) rfl (fun x _ gul tr => minkR_of_nock lib gul tr (by simp [nock_exec])) gul tr

/-- The distinct nouns are as many as the nouns. -/
theorem seOnce {L : List (Nat × Nat × Need)} (h : Lazy.tagsOnce (L.map fun e => e.1) = true) :
    (HoonSet.toList ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : CSet))).length = L.length := by
  have hn := (tagsOnce_iff _).1 h
  generalize hm : (L.map fun e => e.1) = K at hn ⊢
  have hl : K.length = L.length := by rw [← hm, List.length_map]
  rw [← hl]
  have h1 : (HoonSet.toList (K.foldl HoonSet.put (HoonSet.empty : CSet))).Nodup := by
    rw [← ls_toList_cs (K.foldl HoonSet.put (HoonSet.empty : LS)) _ fun x => by
      rw [mem_foldl_put_empty, mem_foldl_put_empty]]
    exact treapKeys_nodup (K.foldl HoonSet.put (HoonSet.empty : LS)).t
  exact Nat.le_antisymm
    (nodup_len_le K _ h1 fun x hx => (mem_foldl_put_empty K x).1 hx).1
    (nodup_len_le _ K hn fun x hx => (mem_foldl_put_empty K x).2 hx).1

/-- `~(wyt in (silt ..))` of the distinct nouns, the set at the look sets (the script's `silt_cs_ls`). -/
theorem seWyt_l2 (lib : Lib) {L : List (Nat × Nat × Need)} (h : Lazy.tagsOnce (L.map fun e => e.1) = true) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.battery (C (HoonSet.toNoun ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : LS))) layer2))
      by.wyt.arm = some (Tone.zero (A L.length)) := by
  rw [← silt_cs_ls, wytIn_l2 lib, seOnce h]

/-- The same `+silt`, its list as the script's own step for `+turn` leaves it. -/
theorem seSilt_l2 (lib : Lib) (L : List (Nat × Nat × Need)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun (fun x : Nat × Nat × Need => A x.1) L) layer2)) silt.battery
      = some (Tone.zero (HoonSet.toNoun ((L.map fun e => e.1).foldl HoonSet.put (HoonSet.empty : CSet)))) := by
  rw [← silt_l2 lib (L.map fun e => e.1) gul tr, listNoun_map]

/-- `(turn tops |=([q r ned] [q r]))`. -/
theorem sePairs_l2 (lib : Lib) (L : List (Nat × Nat × Need)) {bp bs bc : Noun}
    (hb : bp = C (C (A 0) (A 12)) (C (A 0) (A 26))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C turn.battery (C (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2))) L)
      (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) (L.map fun (q, r, _) => (q, r)))) := by
  subst hb
  exact turnT_l2 lib (fun x : Nat × Nat × Need => C (A x.1) (C (A x.2.1) (needNoun x.2.2)))
    (fun p : Nat × Nat => C (A p.1) (A p.2)) (fun (q, r, _) => (q, r)) rfl
    (fun x _ gul tr => minkR_of_nock lib gul tr (by obtain ⟨q, r, n⟩ := x; simp [nock_exec])) gul tr

theorem alMap_foldr : ∀ m : List (Nat × Nat), alMap m = m.foldr (fun p t => HoonMap.put t p.1 p.2) HoonMap.empty
  | [] => rfl
  | p :: m => by rw [alMap, alMap_foldr m]; rfl

/-- `(malt ..)` is the table that `+soft-cons` reads. -/
theorem seMalt_l2 (lib : Lib) (L : List (Nat × Nat)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C malt.battery (C (listNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) L) layer2)) malt.battery
      = some (Tone.zero (HoonMap.toNoun A (alMap L.reverse))) := by
  rw [alMap_foldr, List.foldr_reverse]
  exact maltP_l2 lib A L gul tr

/-- The same table from the list as the script's own step for `+turn` leaves it. -/
theorem seTom_l2 (lib : Lib) (L : List (Nat × Nat × Need)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C malt.battery (C (listNoun (fun x : Nat × Nat × Need => C (A x.1) (A x.2.1)) L) layer2)) malt.battery
      = some (Tone.zero (HoonMap.toNoun A (alMap (L.map fun (q, r, _) => (q, r)).reverse))) := by
  rw [← seMalt_l2 lib (L.map fun (q, r, _) => (q, r)) gul tr, listNoun_map]

theorem seRear_l2 (lib : Lib) (i : List Pole) (p : Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C rear.battery (C (listNoun Pole.toNoun (i ++ [p])) c)) rear.battery = some (Tone.zero p.toNoun) := by
  rw [rear_l2 lib Pole.toNoun (i ++ [p]) c gul tr (by simp), List.getLast_concat]

theorem seSnip_l2 (lib : Lib) (i : List Pole) (p : Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snip.battery (C (listNoun Pole.toNoun (i ++ [p])) c)) snip.battery
      = some (Tone.zero (listNoun Pole.toNoun i)) := by
  rw [snip_l2, List.dropLast_concat]

/-- The noun that a knowledge determines. -/
def seVal (st : Store) : K → Option Noun
  | .atom n => some (A n)
  | .lit i => some (st.env i)
  | .cell a b => match seVal st a, seVal st b with
    | some x, some y => some (C x y)
    | _, _ => none
  | _ => none

theorem seVal_sound {st : Store} : ∀ (k : K) (v y : Noun), seVal st k = some v → den st k y → y = v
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
`den_fit!`, and the core by `den_door!`. -/
syntax "se_fit!" : tactic
macro_rules
  | `(tactic| se_fit!) => `(tactic| first
      | exact trivial
      | assumption
      | exact den_lit (by l2_krfl)
      | exact rfl
      | (refine den_door (mkStore_ok _) ‹den _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | l2_krfl | den_gen))
      | (apply den_cellI <;> se_fit!))

/-- What `+knit:so` reads below its core is in a noun `y` of which the bell knows the battery, and in it the arm
`+ca`. -/
theorem seCaOf {st : Store} (hS : st.OK) {k : K} {y : Noun} (h : den st k y)
    (e : ((K.slotD st [false] k).bind (seVal st)).bind (slot? 12) = some ca.lib.arm) : CaOf y := by
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨z, hz, hd⟩ := slotD_slot (ax := 2) hS (by rfl) hr h
  have hz' := seVal_sound r _ z hv hd
  subst hz'
  cases y with
  | atom n => simp [nock_exec] at hz
  | cell u v =>
    have hu : u = z := by simpa [nock_exec] using hz
    subst hu
    exact ⟨ca.lib.arm, C ca.battery (C u v), he, by unfold ca.lib.arm; simp only [nock_exec], ca.con.arm_at _⟩

/-- `(knit:so [& fol] (tel:so less))`, the tail under its name, where the context has the arm `+ca`. -/
theorem seKnit_l2 (lib : Lib) (f : Noun) (k : Sock) {y : Noun} (hy : CaOf y) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.knit.battery (C (C (C (A 0) f) (telN k)) (C so.battery y))) so.knit.battery
      = some (Tone.zero (So.knit (Sock.mk Cape.yes f) (So.tel k)).toNoun) :=
  minkR_of_nock lib gul tr (so_knit_gate _ (Hoon.Below.cell hy) (Sock.mk Cape.yes f) (So.tel k))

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

#print axioms Formalization.Link.seMoves_l2
#print axioms Formalization.Link.seTries_l2
#print axioms Formalization.Link.seOnce
#print axioms Formalization.Link.seMalt_l2
#print axioms Formalization.Link.seFree
#print axioms Formalization.Link.seKnit_l2
#print axioms Formalization.Link.seCaOf
#print axioms Formalization.Link.seSilt_l2
#print axioms Formalization.Link.seTom_l2
#print axioms Formalization.Link.seRun_tree
