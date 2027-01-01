import proofs.Sound.Interpreter.ChecksParts

/-!
# The shape of a product, from a statement about the code of the pokes

`RetPass` (`ChecksParts.lean`) is about a run: the interpreter that checks the shape a product comes in returns
what the interpreter without those checks returns.  This file proves it from `RetCode`, a statement about the
code that the pokes answer with and about `rets.cache`, with no run in it.

`RetCode poke rets K Fit`, for a predicate `K` of the states that the pokes keep and a predicate `Fit st r c`,
"at the state `st` the code `c` returns in the shape `r`":

* `fit`: the two pokes keep `Fit st r c`, and `kept`: they keep an entry of `rets.cache`;
* `fin`: a terminator of code with `Fit st r c` is right for `r` (`FinFit`): a `%dox` names `r`, a `%don` and a
  call of the whole subject in tail position stand only where `r` is one noun, and the code that the poke
  answers with for the callee of a tail call has `Fit` at `r` behind that poke;
* `nary`: the code that `%dire a |` answers with is of the bell `a`, `rets.cache` has an entry for `a` behind the
  poke, and the code has `Fit` at that entry;
* `mono`, `full`: the code that `%dire a &` and `%full` answer with has `Fit` at one noun.

**`retPass_of_code`**: `RetCode` gives `RetPass`.  The induction is on the levels of calls (`retSim`) and, inside
one activation, on the loop of `+eval-blob` (`execBlobG_ret`).  A state behind a part of a run is tied to the
state before it by `Kept`: whatever the two pokes keep, it has if the state before had it.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- **What a terminator needs of the shape `r` that the caller of the activation takes.** -/
def FinFit (poke : σ → Ovum → Option (Prod Map × σ)) (Fit : σ → Rets → Straight Map → Prop) (st : σ) (r : Rets) :
    Termin → Prop
  | Termin.dox _ n => n = r
  | Termin.don _ => r = Rets.one
  | Termin.jsp _ _ => r = Rets.one
  | Termin.jsf _ _ _ => r = Rets.one
  | Termin.jmp a _ => ∀ b c n st', poke st (Ovum.dire a false) = some (Prod.ir b c n, st') → Fit st' r c
  | Termin.jmf a _ _ => ∀ b c n st', poke st (Ovum.dire a false) = some (Prod.ir b c n, st') → Fit st' r c
  | _ => True

/-- **The code that the pokes answer with returns in the shape its caller takes**, as a statement with no run
in it. -/
structure RetCode (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets) (K : σ → Prop)
    (Fit : σ → Rets → Straight Map → Prop) : Prop where
  fit : ∀ r c, PokeKeeps poke (fun st => K st ∧ Fit st r c)
  kept : ∀ a v, PokeKeeps poke (fun st => K st ∧ rets st a = some v)
  fin : ∀ st r c o b, K st → Fit st r c → HoonMap.get c.blocks o = some b → FinFit poke Fit st r b.fin
  nary : ∀ st a b c n st', K st → poke st (Ovum.dire a false) = some (Prod.ir b c n, st') →
    b = a ∧ ∃ v, rets st' a = some v ∧ Fit st' v c
  mono : ∀ st a b c n st', K st → poke st (Ovum.dire a true) = some (Prod.ir b c n, st') → Fit st' Rets.one c
  full : ∀ st s f b c n st', K st → poke st (Ovum.full s f) = some (Prod.ir b c n, st') → Fit st' Rets.one c

/-- The state `st'` has whatever the two pokes keep and `st` has. -/
def Kept (poke : σ → Ovum → Option (Prod Map × σ)) (st st' : σ) : Prop :=
  ∀ P : σ → Prop, PokeKeeps poke P → P st → P st'

theorem Kept.refl (poke : σ → Ovum → Option (Prod Map × σ)) (st : σ) : Kept poke st st := fun _ _ h => h

theorem Kept.trans {poke : σ → Ovum → Option (Prod Map × σ)} {a b c : σ} (h1 : Kept poke a b) (h2 : Kept poke b c) :
    Kept poke a c := fun P hP h => h2 P hP (h1 P hP h)

/-- What a call in the mode `m` needs: the call of `+eval-rend` and a tail call are by arguments, and the code of
the callee of a tail call returns in the shape of the caller. -/
def CallOK (poke : σ → Ovum → Option (Prod Map × σ)) (Fit : σ → Rets → Straight Map → Prop) (m : RetMode) (st : σ)
    (a : Bell) (mono : Bool) : Prop :=
  match m with
  | RetMode.own => True
  | RetMode.answer => mono = false
  | RetMode.caller r =>
    mono = false ∧ ∀ b c n st', poke st (Ovum.dire a false) = some (Prod.ir b c n, st') → Fit st' r c

/-- What the oracles `G` answer from a state with `K`, the oracles `F` answer, and the state behind is tied to
the state before. -/
structure RetSim (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop)
    (Fit : σ → Rets → Straight Map → Prop) (G F : RetMode → Oracle σ) : Prop where
  call : ∀ m st a mono vals t gul x, K st → CallOK poke Fit m st a mono →
    (G m).call st a mono vals t gul = some x → (F m).call st a mono vals t gul = some x ∧ Kept poke st x.2
  nok : ∀ m st u f gul x, K st → (G m).nok st u f gul = some x →
    (F m).nok st u f gul = some x ∧ Kept poke st x.2

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {K : σ → Prop}
  {Fit : σ → Rets → Straight Map → Prop}

/-- Behind a call by arguments of `+eval-pole` that returned, `rets.cache` has the entry it had. -/
theorem retStable_of {m : RetMode} {mono : Bool} {a b : Bell} {st1 : σ} {x : Tone × σ}
    (h : m = RetMode.own → mono = false → ∃ v, rets st1 a = some v ∧ rets x.2 a = some v) :
    retStable rets m mono a (retOf rets m mono a b st1) x = true := by
  obtain ⟨ton, st2⟩ := x
  cases m with
  | own =>
    cases mono with
    | true => cases ton <;> rfl
    | false =>
      obtain ⟨v, h1, h2⟩ := h rfl rfl
      have h2' : rets st2 a = some v := h2
      cases ton with
      | zero p => simp [retStable, retOf, h1, h2']
      | one p => rfl
      | two p => rfl
  | answer => cases mono <;> cases ton <;> rfl
  | caller r => cases mono <;> cases ton <;> rfl

/-- **One activation**: the loop of `+eval-blob` without the checks of the shape, from a state with `K` on code
with `Fit` at the shape of the caller, returns what the loop with the checks returns. -/
theorem execBlobG_ret {lib : Lib} (hC : RetCode poke rets K Fit) {G F : RetMode → Oracle σ}
    (hS : RetSim poke K Fit G F) (hrG : (G RetMode.own).rets = (F RetMode.own).rets) (s : Straight Map)
    (scry : Noun) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (hin : List Hin)
      (r : Tone × σ),
      execBlobG (fun op hin regs => evalPair op hin regs) false lib G s scry ret st regs t b params hin = some r →
      K st → Fit st ret s → (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin) →
      execBlobH lib F s scry ret st regs t b params hin = some r ∧ Kept poke st r.2 := by
  refine execBlobG.fixpoint_induct (fun op hin regs => evalPair op hin regs) false lib G s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r → K st → Fit st ret s →
      (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin) →
      execBlobH lib F s scry ret st regs t b params hin = some r ∧ Kept poke st r.2) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr hK hF hb
    have hop : ∀ (j : Jmp),
        (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r →
        (HoonMap.get s.blocks j.there >>= fun b' => execBlobH lib F s scry ret st regs t b' j.args hin) = some r ∧
          Kept poke st r.2 := by
      intro j h
      cases e : HoonMap.get s.blocks j.there with
      | none => rw [e] at h; cases h
      | some b' =>
        rw [e] at h
        exact hf st regs t b' j.args hin r h hK hF ⟨_, b', e, rfl⟩
    obtain ⟨par, body, fin⟩ := b
    rw [execBlobH]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr hK hF hb
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : evalPair p hin regs with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          cases e : execPole lib (G RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            rw [show execPole lib (F RetMode.own) scry st p regs t = some x from
              execPole_at lib scry st
                (fun a m vals t r h => (hS.call RetMode.own st a m vals t scry r hK True.intro h).1)
                (fun u f r h => (hS.nok RetMode.own st u f scry r hK h).1) p regs t x e]
            have hk : Kept poke st x.2.2.2 := execPole_state (fun s' => Kept poke st s') (Kept.refl _ _)
              (fun a m vs t ton st' h => (hS.call RetMode.own st a m vs t scry (ton, st') hK True.intro h).2)
              (fun u f ton st' h => (hS.nok RetMode.own st u f scry (ton, st') hK h).2) e
            obtain ⟨ton, regs', t', st'⟩ := x
            have hk' : Kept poke st st' := hk
            cases ton with
            | zero _ =>
              have hK' : K st' ∧ Fit st' ret s := hk' _ (hC.fit ret s) ⟨hK, hF⟩
              have hr' : (takeParts ((G RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              rw [hrG] at hr'
              show (takeParts ((F RetMode.own).rets st') p regs' rest).bind
                  (fun y => execBlobH lib F s scry ret st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r ∧
                Kept poke st r.2
              cases ey : takeParts ((F RetMode.own).rets st') p regs' rest with
              | none => rw [ey] at hr'; cases hr'
              | some y =>
                rw [ey] at hr'
                obtain ⟨h1, h2⟩ := hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hr' hK'.1 hK'.2 hb
                exact ⟨h1, hk'.trans h2⟩
            | one v =>
              have hr2 : some (Tone.one v, st') = some r := hr
              cases hr2
              exact ⟨rfl, hk'⟩
            | two v =>
              have hr2 : some (Tone.two v, st') = some r := hr
              cases hr2
              exact ⟨rfl, hk'⟩
      | nil =>
        simp only at hr ⊢
        obtain ⟨o0, b0, hb0, hfin⟩ := hb
        have hff := hC.fin st ret s o0 b0 hK hF hb0
        rw [show b0.fin = fin from hfin] at hff
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r ∧ Kept poke st r.2
            have hr' : (if v = A 0 then
                  (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then
                  (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop z hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o hr'
              · rw [ite_eq_right c1] at hr' ⊢
                cases hr'
                exact ⟨rfl, Kept.refl _ _⟩
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | hop j => exact hop j hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK (And.intro rfl hff) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK (And.intro rfl hff) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          have hone : ret = Rets.one := hff
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left (⟨hc0.1, hone⟩ : hin = [] ∧ ret = Rets.one)]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK True.intro hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · cases hr
        | jsf a x y =>
          have hone : ret = Rets.one := hff
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left (⟨hc0.1, hone⟩ : hin = [] ∧ ret = Rets.one)]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK True.intro hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · cases hr
        | don x =>
          have hone : ret = Rets.one := hff
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left (⟨hc0.1, hone⟩ : hin = [] ∧ ret = Rets.one)]
            refine ⟨hr, ?_⟩
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
            obtain ⟨v, -, rfl⟩ := hr
            exact Kept.refl _ _
          · cases hr
        | dox v n =>
          have hn : n = ret := hff
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left (⟨hc0.1, hn⟩ : hin = [] ∧ n = ret)]
            refine ⟨hr, ?_⟩
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
            obtain ⟨vs, -, w, -, rfl⟩ := hr
            exact Kept.refl _ _
          · cases hr
        | bom x =>
          have hr2 : some (Tone.two t, st) = some r := hr
          cases hr2
          exact ⟨rfl, Kept.refl _ _⟩

/-- One frame of `+eval-mook`. -/
theorem evalRend_ret (lib : Lib) {G F : RetMode → Oracle σ} (hS : RetSim poke K Fit G F) {k : Nat} {st : σ}
    {fr : Frame} {r : Noun × σ} (hK : K st) (h : evalRend lib (G RetMode.answer) k st fr = some r) :
    evalRend lib (F RetMode.answer) k st fr = some r ∧ Kept poke st r.2 := by
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    cases h
    exact ⟨rfl, Kept.refl _ _⟩
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        obtain ⟨c1, c2⟩ := hS.call RetMode.answer st a false vs [] (A 0) (ton, st') hK rfl hc
        refine ⟨⟨vs, hvs, a, ha, (ton, st'), c1, h⟩, ?_⟩
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact c2
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by rw [ht]; rfl, Kept.refl _ _⟩

/-- The loop of `+eval-mook`. -/
theorem evalMookLoop_ret (lib : Lib) (hP : PokeKeeps poke K) {G F : RetMode → Oracle σ}
    (hS : RetSim poke K Fit G F) {k : Nat} :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ), K st →
      evalMookLoop lib (G RetMode.answer) k st frs out = some r →
      evalMookLoop lib (F RetMode.answer) k st frs out = some r
  | [], _, _, _, _, h => h
  | fr :: rest, st, out, r, hK, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    obtain ⟨h1, h2⟩ := evalRend_ret lib hS hK hr
    exact ⟨(tank, st'), h1, evalMookLoop_ret lib hP hS rest st' _ r (h2 K hP hK) h⟩

/-- **The levels of calls**: what the interpreter without the checks of the shape answers from a state with `K`,
the interpreter with them answers. -/
theorem retSim (lib : Lib) (hP : PokeKeeps poke K) (hC : RetCode poke rets K Fit) :
    ∀ k, RetSim poke K Fit (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k)
      (interpF lib poke rets (fun _ => true) k)
  | 0 => ⟨fun m st a mono vals t gul x hK hc h => by simp [interpG] at h,
      fun m st u f gul x hK h => by simp [interpG] at h⟩
  | k + 1 => by
    have ih := retSim lib hP hC k
    have hrets : (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k RetMode.own).rets =
        (interpF lib poke rets (fun _ => true) k RetMode.own).rets := by cases k <;> rfl
    have blob := fun c scry ret => execBlobG_ret (lib := lib) hC ih hrets c scry ret
    refine ⟨fun m st a mono vals t gul x hK hc h => ?_, fun m st u f gul x hK h => ?_⟩
    · have hG : callBodyG (fun op hin regs => evalPair op hin regs) false lib poke rets
          (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) m st a mono vals t gul =
          some x := h
      show callBodyF lib poke rets (fun _ => true) (interpF lib poke rets (fun _ => true) k) m st a mono vals t
          gul = some x ∧ Kept poke st x.2
      unfold callBodyG at hG
      obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
      have hK1 : K st1 := hP.dire _ _ _ _ _ hK hp
      have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.dire _ _ _ _ _ h0 hp
      cases p with
      | ir b c n =>
        obtain ⟨y, hy, h2⟩ := Option.bind_eq_some_iff.mp hG
        have hxy : y = x := by
          split at h2
          · exact Option.some.inj h2
          · cases h2
        subst hxy
        unfold execEntryG at hy
        obtain ⟨b0, hb0, hy⟩ := Option.bind_eq_some_iff.mp hy
        have hfit : Fit st1 (retOf rets m mono a b st1) c := by
          cases m with
          | own =>
            cases mono with
            | true => exact hC.mono _ _ _ _ _ _ hK hp
            | false =>
              obtain ⟨-, v, hv, hf⟩ := hC.nary _ _ _ _ _ _ hK hp
              rw [show retOf rets RetMode.own false a b st1 = v from by simp [retOf, hv]]
              exact hf
          | answer =>
            have hm : mono = false := hc
            subst hm
            obtain ⟨hba, v, hv, hf⟩ := hC.nary _ _ _ _ _ _ hK hp
            rw [← hba] at hv
            rw [show retOf rets RetMode.answer false a b st1 = v from by simp [retOf, hv]]
            exact hf
          | caller r0 =>
            obtain ⟨hm, hcc⟩ := hc
            subst hm
            exact hcc _ _ _ _ hp
        obtain ⟨h1, h3⟩ := blob c gul _ st1 _ _ b0 [] [] y hy hK1 hfit ⟨0, b0, hb0, rfl⟩
        have hst : retStable rets m mono a (retOf rets m mono a b st1) y = true := retStable_of (fun hm hmo => by
          subst hm
          subst hmo
          obtain ⟨-, v, hv, -⟩ := hC.nary _ _ _ _ _ _ hK hp
          exact ⟨v, hv, (h3 _ (hC.kept a v) ⟨hK1, hv⟩).2⟩)
        refine ⟨?_, hk1.trans h3⟩
        unfold callBodyF
        refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
        show (execEntryH lib (fun _ => true) (interpF lib poke rets (fun _ => true) k) st1 c vals t gul
            (retOf rets m mono a b st1)).bind
          (fun x => if retStable rets m mono a (retOf rets m mono a b st1) x then some x else none) = some y
        refine Option.bind_eq_some_iff.mpr ⟨y, ?_, ?_⟩
        · unfold execEntryH
          refine Option.bind_eq_some_iff.mpr ⟨b0, hb0, ?_⟩
          simp only [execBlobC, ite_true]
          exact h1
        · show (if retStable rets m mono a (retOf rets m mono a b st1) y = true then some y else none) = some y
          rw [ite_eq_left hst]
      | _ => simp at hG
    · have hG : topBodyG (fun op hin regs => evalPair op hin regs) false lib poke
          (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) k st u f gul = some x := h
      show topBodyH lib poke (fun _ => true) (interpF lib poke rets (fun _ => true) k) k st u f gul = some x ∧
        Kept poke st x.2
      unfold topBodyG at hG
      unfold topBodyH
      cases f with
      | atom a0 =>
        have hG' : some (Tone.two [], st) = some x := hG
        cases hG'
        exact ⟨rfl, Kept.refl _ _⟩
      | cell f1 f2 =>
        simp only at hG ⊢
        by_cases hb : isBare (Noun.cell f1 f2)
        · rw [ite_eq_left hb] at hG ⊢
          refine ⟨hG, ?_⟩
          obtain ⟨r0, -, rfl⟩ := Option.map_eq_some_iff.mp hG
          exact Kept.refl _ _
        · rw [ite_eq_right hb] at hG ⊢
          obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
          have hK1 : K st1 := hP.full _ _ _ _ _ hK hp
          have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.full _ _ _ _ _ h0 hp
          cases p with
          | ir b c n =>
            have hG1 : (if c.nargs = 1 ∧ c.need = NeedOrd.this then
                (HoonMap.get c.blocks 0).bind fun b0 =>
                  if b0.par = [] then
                    execBlobG (fun op hin regs => evalPair op hin regs) false lib
                      (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) c gul Rets.one st1
                      (regsOf [u]) [] b0 [] []
                  else none
              else none) = some x := hG
            by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
            · rw [ite_eq_left hn] at hG1
              obtain ⟨b0, hb0, hG2⟩ := Option.bind_eq_some_iff.mp hG1
              by_cases hq : b0.par = []
              · have hG3 : execBlobG (fun op hin regs => evalPair op hin regs) false lib
                    (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) c gul Rets.one st1
                    (regsOf [u]) [] b0 [] [] = some x := by
                  have hG2' : (if b0.par = [] then
                      execBlobG (fun op hin regs => evalPair op hin regs) false lib
                        (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) c gul Rets.one
                        st1 (regsOf [u]) [] b0 [] []
                    else none) = some x := hG2
                  rw [ite_eq_left hq] at hG2'
                  exact hG2'
                obtain ⟨h1, h2⟩ := blob c gul Rets.one st1 _ _ b0 [] [] x hG3 hK1
                  (hC.full _ _ _ _ _ _ _ hK hp) ⟨0, b0, hb0, rfl⟩
                refine ⟨?_, hk1.trans h2⟩
                refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
                show (if c.nargs = 1 ∧ c.need = NeedOrd.this then
                    (HoonMap.get c.blocks 0).bind fun b0 =>
                      if b0.par = [] then
                        execBlobC lib (fun _ => true) (interpF lib poke rets (fun _ => true) k) c gul Rets.one st1
                          (regsOf [u]) [] b0 []
                      else none
                  else none) = some x
                rw [ite_eq_left hn]
                refine Option.bind_eq_some_iff.mpr ⟨b0, hb0, ?_⟩
                show (if b0.par = [] then
                    execBlobC lib (fun _ => true) (interpF lib poke rets (fun _ => true) k) c gul Rets.one st1
                      (regsOf [u]) [] b0 []
                  else none) = some x
                rw [ite_eq_left hq]
                simp only [execBlobC, ite_true]
                exact h1
              · have hG2' : (if b0.par = [] then
                    execBlobG (fun op hin regs => evalPair op hin regs) false lib
                      (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k) c gul Rets.one
                      st1 (regsOf [u]) [] b0 [] []
                  else none) = some x := hG2
                rw [ite_eq_right hq] at hG2'
                cases hG2'
            · rw [ite_eq_right hn] at hG1
              cases hG1
          | _ => simp at hG

/-- **The shape of a product, from the statement about the code.** -/
theorem retPass_of_code (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hC : RetCode poke rets K Fit) : RetPass lib poke rets R := by
  unfold RetPass
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, ?_⟩, fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  · exact ((retSim lib hP hC k).nok _ _ _ _ _ _ (hR st hr) hk).1
  · obtain ⟨a1, a2⟩ := (retSim lib hP hC k).nok RetMode.own _ _ _ _ _ (hR st hr) h1
    refine ⟨k, ton, st', a1, ?_⟩
    cases ton with
    | zero p => exact h2
    | one p => exact h2
    | two tr =>
      simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
      obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
      exact ⟨(out, st2), evalMookLoop_ret lib hP (retSim lib hP hC k) _ _ _ _ (a2 K hP (hR st hr)) h3, h4⟩

end

end SkaModel
end Formalization
