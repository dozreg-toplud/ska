import proofs.generated.ArmParts.EntryAxes
import proofs.Link.Entries.SureScan
import proofs.Sound.Nary.Choice

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable (g : GenSf TM) (ca ls b : Noun)

theorem door_lower : slot? EntryAxis.doorLayer1 (door g ca ls b) = some layer1 := by
  simp only [EntryAxis.doorLayer1, door,nock_exec]

def layArm := (slot? armtab.«s6/comp/$/lay-of».bax battery).getD (A 0)
def layFol := plainBody layArm
theorem lay_at (d : Noun) : slot? armtab.«s6/comp/$/lay-of».cax (C battery d) = some layArm := by
  have h : slot? armtab.«s6/comp/$/lay-of».bax battery = some layArm := by unfold battery layArm; kernel_rfl
  exact h
theorem lay_gate (d : Noun) : nock d layArm = some (C layFol (C (plainBunt layArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody layArm battery
  kernel_rfl

theorem lay_eq : layFol = Gen.RunShape.formula20 := by
  unfold layFol plainBody layArm battery
  kernel_rfl

theorem lay_fits : fits Gen.RunShape.store Gen.RunShape.lay_of_context (door g ca ls b) := by
  unfold door battery state pay gate genSfNoun genNoun softFrame compileSccContext
  prove_fits

def soundArm := (slot? armtab.«s6/comp/$/cell-sound».bax battery).getD (A 0)
def soundFol := plainBody soundArm
theorem sound_at (d : Noun) : slot? armtab.«s6/comp/$/cell-sound».cax (C battery d) = some soundArm := by
  have h : slot? armtab.«s6/comp/$/cell-sound».bax battery = some soundArm := by unfold battery soundArm; kernel_rfl
  exact h
theorem sound_gate (d : Noun) : nock d soundArm = some (C soundFol (C (plainBunt soundArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody soundArm battery
  kernel_rfl

theorem sound_eq : soundFol = Gen.RunShape.formula68 := by
  unfold soundFol plainBody soundArm battery
  kernel_rfl

theorem sound_fits : fits Gen.RunShape.store Gen.RunShape.cell_sound_context (door g ca ls b) := by
  unfold door battery state pay gate genSfNoun genNoun softFrame compileSccContext
  prove_fits

def layFitsArm := (slot? armtab.«s6/lay-fits».cax compileSccContext).getD (A 0)
def layFitsFol := plainBody layFitsArm
theorem layFits_at : slot? armtab.«s6/lay-fits».cax compileSccContext = some layFitsArm := by
  unfold layFitsArm compileSccContext; kernel_rfl
theorem layFits_gate : nock compileSccContext layFitsArm = some (C layFitsFol (C (plainBunt layFitsArm) compileSccContext)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody layFitsArm compileSccContext
  kernel_rfl

theorem layFits_eq : layFitsFol = Gen.NaryShape.formula8 := by
  unfold layFitsFol plainBody layFitsArm compileSccContext
  kernel_rfl

theorem layFits_fits : fits Gen.NaryShape.store Gen.NaryShape.lay_fits_context compileSccContext := by
  unfold compileSccContext
  prove_fits

def localFitArm := (slot? armtab.«s6/lay-fits-local».cax compileSccContext).getD (A 0)
def localFitFol := plainBody localFitArm
theorem localFit_at : slot? armtab.«s6/lay-fits-local».cax compileSccContext = some localFitArm := by
  unfold localFitArm compileSccContext; kernel_rfl
theorem localFit_gate : nock compileSccContext localFitArm = some (C localFitFol (C (plainBunt localFitArm) compileSccContext)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody localFitArm compileSccContext
  kernel_rfl

theorem localFit_eq : localFitFol = Gen.NaryShape.formula4 := by
  unfold localFitFol plainBody localFitArm compileSccContext
  kernel_rfl

theorem localFit_fits : fits Gen.NaryShape.store Gen.NaryShape.lay_fits_local_context compileSccContext := by
  unfold compileSccContext
  prove_fits

def softArm := (slot? armtab.«s6/need-soft».cax compileSccContext).getD (A 0)
def softFol := plainBody softArm
theorem soft_at : slot? armtab.«s6/need-soft».cax compileSccContext = some softArm := by
  unfold softArm compileSccContext; kernel_rfl
theorem soft_gate : nock compileSccContext softArm = some (C softFol (C (plainBunt softArm) compileSccContext)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody softArm compileSccContext
  kernel_rfl

theorem soft_eq : softFol = Gen.NaryShape.formula14 := by
  unfold softFol plainBody softArm compileSccContext
  kernel_rfl

theorem soft_fits : fits Gen.NaryShape.store Gen.NaryShape.need_soft_context compileSccContext := by
  unfold compileSccContext
  prove_fits

theorem lay_link {n : Nomm} {sub v : Lay} (h : layOf n sub = some v) :
    returns layFol (C n.toNoun (layNoun sub)) (door g ca ls b) (layNoun v) := by
  rw [lay_eq]
  exact nock_of_minkR (Gen.RunShape.«s6/comp/$/lay-of».link libP (lay_fits _ _ _ _) n sub
    (door_lower _ _ _ _) _ h (A 0) [])

theorem sound_link (k : Sock) (t : NeedOrd) :
    returns soundFol (C k.toNoun t.toNoun) (door g ca ls b) (flag (cellSound k t)) := by
  rw [sound_eq]
  exact nock_of_minkR (Gen.RunShape.«s6/comp/$/cell-sound».link libP (sound_fits _ _ _ _) k t (A 0) [])

theorem layFits_link (v : Lay) (t : NeedOrd) :
    returns layFitsFol (C (layNoun v) t.toNoun) compileSccContext (flag (layFits v t)) := by
  rw [layFits_eq]
  exact nock_of_minkR (Gen.NaryShape.«s6/lay-fits».link libP layFits_fits v t (A 0) [])

theorem fits_link {v : Lay} {t sur : NeedOrd} {k : Sock} {ok : Bool} (h : layFitsLocal v t sur k = some ok) :
    returns localFitFol (C (layNoun v) (C t.toNoun (C sur.toNoun k.toNoun))) compileSccContext (flag ok) := by
  rw [localFit_eq]
  exact nock_of_minkR (Gen.NaryShape.«s6/lay-fits-local».link libP localFit_fits v t sur k lower_at _ h (A 0) [])

theorem soft_link {t sur : NeedOrd} {k : Sock} {ok : Bool} (h : needSoft t sur k = some ok) :
    returns softFol (C t.toNoun (C sur.toNoun k.toNoun)) compileSccContext (flag ok) := by
  rw [soft_eq]
  exact nock_of_minkR (Gen.NaryShape.«s6/need-soft».link libP soft_fits t sur k lower_at _ h (A 0) [])

end
end Formalization.Link.Entries.Body
