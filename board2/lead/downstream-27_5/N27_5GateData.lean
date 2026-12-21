import IGBlueprint.CommonGate

/-! The normalized two-opening data are determined by the two
calibrated angles and the order of the starts. The midpoint is an
allowed additional break. No random pole or chart parameter enters
the step-function law supplied to the typicality test. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5GateData

/-- The four prescribed boundary heights in the common coordinate. -/
def gateSteps (k α β : ℝ) : Steps :=
  ⟨fun x=>if x<0 then -lam k-α*chi k else
    if x<1/2 then lam k-α*chi k else
    if x<1 then -lam k-β*chi k else lam k-β*chi k,
    {0,1/2,1}⟩

theorem gateSteps_valid (k α β : ℝ) : (gateSteps k α β).valid := by
  intro y hy
  have hn : y≠0 ∧ y≠1/2 ∧ y≠1 := by
    simpa [gateSteps] using hy
  rcases lt_or_gt_of_ne hn.1 with h0|h0
  · filter_upwards [Iio_mem_nhds h0] with z hz
    simp [gateSteps,h0,hz]
  rcases lt_or_gt_of_ne hn.2.1 with h1|h1
  · filter_upwards [Ioi_mem_nhds h0,Iio_mem_nhds h1] with z hz₁ hz₂
    simp [gateSteps,not_lt_of_gt h0,not_lt_of_gt hz₁,h1,hz₂]
  rcases lt_or_gt_of_ne hn.2.2 with h2|h2
  · filter_upwards [Ioi_mem_nhds h1,Iio_mem_nhds h2] with z hz₁ hz₂
    have hz₀ : 0<z := by linarith
    simp [gateSteps,not_lt_of_gt h0,not_lt_of_gt hz₀,not_lt_of_gt h1,not_lt_of_gt hz₁,h2,hz₂]
  · filter_upwards [Ioi_mem_nhds h2] with z hz
    have hz₀ : 0<z := by linarith
    have hz₁ : (1/2:ℝ)<z := by linarith
    simp [gateSteps,not_lt_of_gt h0,not_lt_of_gt hz₀,not_lt_of_gt h1,not_lt_of_gt hz₁,not_lt_of_gt h2,not_lt_of_gt hz]

/-- The ordered spatial starts may be assigned either traversal role. -/
def normalizedGate (k α β : ℝ) (reverse : Bool) : GatePair :=
  if reverse then ⟨gateSteps k β α,1,0,α,β⟩
  else ⟨gateSteps k α β,0,1,α,β⟩

theorem freeAt_zero_steps (k α β : ℝ) :
    ∀ u∈Ioo (-(1/4:ℝ)) (1/4),u≠0 →
    (gateSteps k α β).value (0+u)=(if u<0 then -lam k else lam k)-α*chi k := by
  intro u hu hne
  have h1 : u<1/2 := by linarith [hu.2]
  simp [gateSteps,h1]

theorem freeAt_one_steps (k α β : ℝ) :
    ∀ u∈Ioo (-(1/4:ℝ)) (1/4),u≠0 →
    (gateSteps k α β).value (1+u)=(if u<0 then -lam k else lam k)-β*chi k := by
  intro u hu hne
  have hn0 : ¬1+u<0 := by linarith [hu.1]
  have hn1 : ¬1+u<1/2 := by linarith [hu.1]
  have he : 1+u<1 ↔ u<0 := by constructor <;> intro h <;> linarith
  simp [gateSteps,hn0,hn1,he]

theorem normalizedGate_valid (k α β : ℝ) (rev : Bool) : (normalizedGate k α β rev).valid k := by
  cases rev
  · refine ⟨gateSteps_valid k α β,by norm_num [normalizedGate],⟨1/4,by norm_num,freeAt_zero_steps k α β⟩,
      ⟨1/4,by norm_num,freeAt_one_steps k α β⟩⟩
  · refine ⟨gateSteps_valid k β α,by norm_num [normalizedGate],⟨1/4,by norm_num,freeAt_one_steps k β α⟩,
      ⟨1/4,by norm_num,freeAt_zero_steps k β α⟩⟩

/-- The chosen common derivative lift changes the height by an
integer ordinary period. Both labels refer to the same field. -/
theorem normalizedGate_height (k a b : ℝ) (m n : ℤ) (rev : Bool) :
    (normalizedGate k (a-fullTurn*m) (b-fullTurn*n) rev).height k =
      (-b*chi k+n*period k)-(-a*chi k+m*period k) := by
  cases rev <;> simp [normalizedGate,GatePair.height,fullTurn,period] <;> ring

/-- All possible gate laws from the countable helper lists and the
integer calibrations are indexed before the actual past is observed. -/
abbrev GateIndex := ℕ×ℕ×ℤ×ℤ×Bool

def listedGate (k : ℝ) (θ : ℕ→ℝ) (i : GateIndex) : GatePair :=
  normalizedGate k (θ i.1-fullTurn*i.2.2.1)
    (θ i.2.1-fullTurn*i.2.2.2.1) i.2.2.2.2

theorem listedGate_valid (k : ℝ) (θ : ℕ→ℝ) (i : GateIndex) : (listedGate k θ i).valid k :=
  normalizedGate_valid _ _ _ _

theorem countable_listedGates (k : ℝ) (θ : ℕ→ℝ) : (Set.range (listedGate k θ)).Countable :=
  Set.countable_range _

end IGBlueprint.Lib.N27_5GateData

#print axioms IGBlueprint.Lib.N27_5GateData.normalizedGate_valid
#print axioms IGBlueprint.Lib.N27_5GateData.normalizedGate_height
#print axioms IGBlueprint.Lib.N27_5GateData.countable_listedGates
