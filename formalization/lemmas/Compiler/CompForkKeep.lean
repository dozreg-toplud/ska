import lemmas.Compiler.CompSixFork
import lemmas.Ska.ForkWalk
import lemmas.Ska.ForkSpec

/-!
# What `+fork` keeps

`KM` of `+fork` (`km_forkL`; with `km_forkSure` and the loops, instances
`km_forkSteps` of the one walk of `+fork`'s loops, `Ska/ForkWalk.lean`, track
M12): the counters grow, the mode stays, every tag stays.  `+copy-tag` puts a tag under each new kid label; `TagsUp` only asks
that a block with a tag keep one, and `put` never removes a key, so no
freshness fact about the tags is needed (`km_copyTag`).  `+insert-hop`
writes only `blocks` (`km_insertHop`).

What the loop returns (`fkl_spec`, from the one spec of the loop
`Comp.forkLoop_spec`, `Ska/ForkSpec.lean`, track M18): the registers of the
two new lazy needs together have no duplicate and lie in `[g.re, g'.re)`;
their labels together have no duplicate and lie in `[g.bo, g'.bo)`; the
looks are kept (`lall_copy`: the trees are copies).  `ginv_forkL`: the two goals that `+fork`
returns meet `GInv`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp Lazy

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## `KM` -/

section
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem tagsUp_foldl_put (region : List Nat) : ∀ (tos : List Nat) (m : Map (List Nat)) (o : Nat),
    (HoonMap.get m o).isSome = true →
      (HoonMap.get (tos.foldl (fun m o => HoonMap.put m o region) m) o).isSome = true
  | [], _, _, h => h
  | t :: ts, m, o, h => tagsUp_foldl_put region ts _ o (by
      simp only [HoonMap.get_put]
      split
      · rfl
      · exact h)

/-- **`+copy-tag` keeps every tag**: it only puts. -/
theorem km_copyTag (frm : Nat) (tos : List Nat) : KM (copyTag frm tos : CM Map Unit) := by
  constructor
  · intro g x g' h
    unfold copyTag at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  · intro g x g' h
    unfold copyTag at h
    split at h
    · cases h; exact TagsUp.refl _
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e
      exact fun o ho => tagsUp_foldl_put _ tos _ o ho

/-- **`+insert-hop` writes only `blocks`.** -/
theorem km_insertHop (a o1 o2 : Nat) : KM (insertHop a o1 o2 : CM Map Unit) :=
  KM.of_gen fun g x g' h => by
    unfold insertHop at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · cases h
        · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
      · cases h

/-- **`KM` has the laws of `+fork`'s steps** (`ForkSteps`, `Ska/ForkWalk.lean`, track M12). -/
theorem km_forkSteps : ForkSteps (S := S) (Map := Map) (fun _ _ m => KM m) (fun _ => True) (fun _ => True) where
  mono := fun h _ => h
  pure := fun a => KM.pure' a
  bind := fun hm hf => KM.bind' hm hf
  ooF := fun hf => KM.bind' KM.oo' hf
  fail := KM.fail
  re := KM.re'
  copyTag := fun _ _ => km_copyTag _ _
  proxy := fun r o => KM.proxy' r o
  join := fun _ _ => KM.emit' _
  kid := fun _ _ _ => KM.emir' _ _
  brz := fun _ _ _ => KM.emit' _
  insertHop := fun _ _ _ => km_insertHop _ _ _
  tree := fun _ => ⟨trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial⟩

theorem km_forkSure (sur : Sure S) (o o0 o1 : Nat) : KM (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  fw_forkSure (E := fun _ => True) (km_forkSteps (S := S)).toNeedSteps sur trivial trivial trivial

/-- **The loop of `+fork` keeps the counters growing, the mode and the tags.** -/
theorem km_forkLoop (rc : Nat) : ∀ (laz : Lazy S) (o o0 o1 : Nat),
    KM (forkLoop rc laz o o0 o1 : CM Map (Lazy S × Lazy S)) :=
  fun laz o o0 o1 => fw_forkLoop km_forkSteps rc laz (fun _ => True) o o0 o1 trivial trivial (fun _ _ => trivial) trivial

theorem km_forkForks (rc : Nat) : ∀ fk : List ((Nat × Lazy S) × (Nat × Lazy S)),
    KM (forkForks rc fk : CM Map (List ((Nat × Lazy S) × (Nat × Lazy S)) × List ((Nat × Lazy S) × (Nat × Lazy S)))) :=
  fun fk => fw_forkForks km_forkSteps rc fk (fun _ => True) (fun _ _ => trivial) fun _ _ => ⟨trivial, trivial⟩

theorem km_forkBonds (rc : Nat) : ∀ bd : List (Nat × Lazy S),
    KM (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun bd => fw_forkBonds km_forkSteps rc bd (fun _ => True) (fun _ _ => trivial) fun _ _ => trivial

/-- **`+fork` keeps the counters growing, the mode and the tags.** -/
theorem km_forkL (nex : NextL S) (rc : Nat) : KM (forkL nex rc : CM Map (NextL S × NextL S)) :=
  fw_forkL (E := fun _ => True) km_forkSteps (fun _ _ => trivial) trivial

end

/-! ## What the loop returns -/

mutual
/-- **A copy keeps the looks**: `CrLok` at every sure need of `l` holds at every sure need of a copy. -/
theorem lall_copy : ∀ (l l' : Lazy CSet) (o o' : Nat), LCopy l l' → WalkP (fun _ s => CrLok s) o l →
    WalkP (fun _ s => CrLok s) o' l'
  | Lazy.mk _ f b, Lazy.mk _ f' b', _, _, ⟨_, hk, hf, hb⟩, ⟨hs, wf, wb⟩ =>
    ⟨fun y hy => hs y (by rw [← hk]; exact hy), fall_copy f f' hf wf, ball_copy b b' hb wb⟩

theorem fall_copy : ∀ (f f' : List (Lazy.ForkE CSet)), FCopy f f' → WalkPF (fun _ s => CrLok s) f →
    WalkPF (fun _ s => CrLok s) f'
  | [], [], _, _ => trivial
  | ((_, y), (_, n)) :: r, ((_, y'), (_, n')) :: r', ⟨hy, hn, hr⟩, ⟨wy, wn, wr⟩ =>
    ⟨lall_copy y y' _ _ hy wy, lall_copy n n' _ _ hn wn, fall_copy r r' hr wr⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem ball_copy : ∀ (b b' : List (Nat × Lazy CSet)), BCopy b b' → WalkPB (fun _ s => CrLok s) b →
    WalkPB (fun _ s => CrLok s) b'
  | [], [], _, _ => trivial
  | (_, l) :: r, (_, l') :: r', ⟨hl, hr⟩, ⟨wl, wr⟩ => ⟨lall_copy l l' _ _ hl wl, ball_copy r r' hr wr⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
end

/-- **What the loop of `+fork` returns**: fresh registers, fresh labels, the
looks kept (from `Comp.forkLoop_spec`, `Ska/ForkSpec.lean`). -/
theorem fkl_spec (rc : Nat) : ∀ (laz : Lazy CSet) (o o0 o1 : Nat) (g g' : Gen (TreapMap mugF)) (l0 l1 : Lazy CSet),
    LAll CrLok laz → forkLoop rc laz o o0 o1 g = some ((l0, l1), g') →
    FR g.re g'.re (lregs l0 ++ lregs l1) ∧ FR g.bo g'.bo (llabs l0 ++ llabs l1) ∧ LAll CrLok l0 ∧ LAll CrLok l1 :=
  fun laz o o0 o1 g g' l0 l1 hl h =>
    have O := (Comp.forkLoop_spec rc (fun _ => True) 0 g laz o o0 o1 g g' l0 l1 h).1
    ⟨O.regs, O.labs, lall_copy _ _ _ _ O.cp.1 hl, lall_copy _ _ _ _ O.cp.2 hl⟩

/-! ## The goals of `+fork` -/

mutual
theorem walkP_andK {P Q : Nat → Sure CSet → Prop} : ∀ (o : Nat) (laz : Lazy CSet),
    WalkP P o laz → WalkP Q o laz → WalkP (fun o s => P o s ∧ Q o s) o laz
  | o, Lazy.mk s fk bd, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ => ⟨⟨a1, b1⟩, walkPF_andK fk a2 b2, walkPB_andK bd a3 b3⟩

theorem walkPF_andK {P Q : Nat → Sure CSet → Prop} : ∀ (fk : List (Lazy.ForkE CSet)),
    WalkPF P fk → WalkPF Q fk → WalkPF (fun o s => P o s ∧ Q o s) fk
  | [], _, _ => trivial
  | ((oy, y), (on, n)) :: rest, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ =>
    ⟨walkP_andK oy y a1 b1, walkP_andK on n a2 b2, walkPF_andK rest a3 b3⟩

theorem walkPB_andK {P Q : Nat → Sure CSet → Prop} : ∀ (bd : List (Nat × Lazy CSet)),
    WalkPB P bd → WalkPB Q bd → WalkPB (fun o s => P o s ∧ Q o s) bd
  | [], _, _ => trivial
  | (ob, l) :: rest, ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨walkP_andK ob l a1 b1, walkPB_andK rest a2 b2⟩
end

/-- `LNB` from the looks and the registers. -/
theorem lall_lnb {k : Nat} {laz : Lazy CSet} (hl : LAll CrLok laz) (hr : ∀ r ∈ lregs laz, r < k) :
    LAll (LNB k) laz :=
  walkP_andK 0 laz hl (lall_regs (· < k) laz hr)

theorem fyes_mem : ∀ (f : List (Lazy.ForkE CSet)) (x : Nat), x ∈ f.map (fun e => e.1.1) → x ∈ flabs f
  | [], x, h => by simp at h
  | ((oy, y), (on, n)) :: rest, x, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [flabs, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (fyes_mem rest x h))))

theorem bkey_mem : ∀ (b : List (Nat × Lazy CSet)) (x : Nat), x ∈ b.map (fun e => e.1) → x ∈ blabs b
  | [], x, h => by simp at h
  | (o, l) :: rest, x, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [blabs, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (bkey_mem rest x h))

mutual
/-- **No label twice gives no key twice at a level.** -/
theorem lkeys_of_nodup : ∀ laz : Lazy CSet, (llabs laz).Nodup → LKeys laz
  | Lazy.mk s f b, h => by
    simp only [llabs, List.nodup_append] at h
    obtain ⟨hf, hb, -⟩ := h
    obtain ⟨f1, f2⟩ := fkeys_of_nodup f hf
    obtain ⟨b1, b2⟩ := bkeys_of_nodup b hb
    exact ⟨f1, b1, f2, b2⟩

theorem fkeys_of_nodup : ∀ f : List (Lazy.ForkE CSet), (flabs f).Nodup →
    (f.map fun e => e.1.1).Nodup ∧ FKeys f
  | [], _ => ⟨List.nodup_nil, trivial⟩
  | ((oy, y), (on, n)) :: rest, h => by
    simp only [flabs, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at h
    obtain ⟨⟨-, -, -, h1⟩, -, hy, ⟨hn, hr, -⟩, -⟩ := h
    obtain ⟨r1, r2⟩ := fkeys_of_nodup rest hr
    refine ⟨List.nodup_cons.2 ⟨fun hm => h1 (fyes_mem rest oy hm), r1⟩, lkeys_of_nodup y hy,
      lkeys_of_nodup n hn, r2⟩

theorem bkeys_of_nodup : ∀ b : List (Nat × Lazy CSet), (blabs b).Nodup →
    (b.map fun e => e.1).Nodup ∧ BKeys b
  | [], _ => ⟨List.nodup_nil, trivial⟩
  | (o, l) :: rest, h => by
    simp only [blabs, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at h
    obtain ⟨⟨-, h1⟩, hl, hr, -⟩ := h
    obtain ⟨r1, r2⟩ := bkeys_of_nodup rest hr
    exact ⟨List.nodup_cons.2 ⟨fun hm => h1 (bkey_mem rest o hm), r1⟩, lkeys_of_nodup l hl, r2⟩
end

/-- **What `+fork` returns**: the two goals jump to the two first labels it
takes, with no argument, and their lazy needs have fresh registers and
labels, apart, with the looks kept. -/
theorem forkL_spec {laz : Lazy CSet} {th : Jmp} {rc : Nat} {g g' : Gen (TreapMap mugF)} {n0 n1 : NextL CSet}
    (hl : LAll CrLok laz) (h : forkL ⟨laz, th⟩ rc g = some ((n0, n1), g')) :
    n0.th = jmp0 g.bo ∧ n1.th = jmp0 (g.bo + 1) ∧ FR g.re g'.re (lregs n0.laz ++ lregs n1.laz) ∧
      FR g.bo g'.bo (llabs n0.laz ++ llabs n1.laz) ∧ LAll CrLok n0.laz ∧ LAll CrLok n1.laz := by
  obtain ⟨-, t0, t1, O, -⟩ := Comp.forkL_spec h
  exact ⟨t0, t1, O.regs, O.labs, lall_copy _ _ _ _ O.cp.1 hl, lall_copy _ _ _ _ O.cp.2 hl⟩

/-- **The two goals that `+fork` returns meet `GInv`.** -/
theorem ginv_forkL {laz : Lazy CSet} {th : Jmp} {rc : Nat} {g g' : Gen (TreapMap mugF)} {n0 n1 : NextL CSet}
    (hi : GInv g (CGoalL.next laz th)) (h : forkL ⟨laz, th⟩ rc g = some ((n0, n1), g')) :
    GInv g' n0.goal ∧ GInv g' n1.goal := by
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hi.1.1
  obtain ⟨t0, t1, R, L, W0, W1⟩ := forkL_spec hl h
  obtain ⟨-, -, kd⟩ := (km_forkL (Map := TreapMap mugF) (S := CSet) _ _).keep _ _ _ h
  have hd : g'.drop = false := kd.trans (ginv_drop hi)
  refine ⟨⟨⟨lall_lnb W0 fun r hr => (R.2 r (List.mem_append_left _ hr)).2, R.left.1,
      lkeys_of_nodup _ L.left.1, fun o ho => (L.2 o (List.mem_append_left _ ho)).2⟩, hd, ?_⟩,
    ⟨⟨lall_lnb W1 fun r hr => (R.2 r (List.mem_append_right _ hr)).2, R.right.1,
      lkeys_of_nodup _ L.right.1, fun o ho => (L.2 o (List.mem_append_right _ ho)).2⟩, hd, ?_⟩⟩
  · rw [t0]; exact jmpIn_jmp0 _ _
  · rw [t1]; exact jmpIn_jmp0 _ _

end Compiler
end Formalization
