import IGBlueprint.Lib.N3_2BankRelativeHistory
import IGBlueprint.Lib.N3_2RuleLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE Sec6 Restart.DomainMarkov

/-- The actual relative capacity stop is a successive two-curve
Galmarino rule. At time zero the holder alone has been disclosed. -/
def bankRelativeRule (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ) (q : ℝ≥0)
    (i : Fin 2) : (Fin 2→Hist)→(ℚ≥0→ℂ)→ℝ≥0∞ :=
  if i=0 then fun _ _=>⊤ else if q=0 then fun _ _=>0 else bankCutStop G s x q

theorem bank_relative_rule_measurable {G : (ℚ≥0→ℂ)→Curve} (hG : Measurable G)
    (s : Side) (x : ℝ) (q : ℝ≥0) (i : Fin 2) :
    Measurable (Function.uncurry (bankRelativeRule G s x q i)) := by
  by_cases hi : i=0
  · simpa [bankRelativeRule,hi] using (measurable_const (a:=(⊤:ℝ≥0∞)) : Measurable (fun _ : (Fin 2→Hist)×(ℚ≥0→ℂ)=>⊤))
  · by_cases hq : q=0
    · simpa [bankRelativeRule,hi,hq] using (measurable_const (a:=(0:ℝ≥0∞)) : Measurable (fun _ : (Fin 2→Hist)×(ℚ≥0→ℂ)=>0))
    · simpa [bankRelativeRule,hi,hq] using measurable_bankCutStop hG s x q

theorem bank_relative_rule_galmarino (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ) (q : ℝ≥0) (i : Fin 2) :
    IsGalmarino (bankRelativeRule G s x q i) := by
  by_cases hi : i=0
  · intro p c c' h; simp [bankRelativeRule,hi]
  · by_cases hq : q=0
    · intro p c c' h; simp [bankRelativeRule,hi,hq]
    · simpa [bankRelativeRule,hi,hq] using isGalmarino_bankCutStop G s x q

theorem bank_relative_rule_stop {Ω : Type*} (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ) (q : ℝ≥0)
    (L R : Ω→ℝ≥0→ℂ) :
    ruleStop (bankRelativeRule G s x q) (bankRelativePaths L R)=bankRelativeStop G s x L R q := by
  let S := bankRelativeRule G s x q
  let η := bankRelativePaths L R
  have h₀ (ω : Ω) : ruleStop S η 0 ω=⊤ := by rw [ruleStop_eq]; simp [S,bankRelativeRule]
  funext i ω
  fin_cases i
  · simpa [bankRelativeStop,S,η] using h₀ ω
  · rw [show ruleStop (bankRelativeRule G s x q) (bankRelativePaths L R) 1 ω=ruleStop S η 1 ω from rfl,ruleStop_eq]
    have hprev : prevHist (fun i=>pathCoord (η i ω)) (fun i=>ruleStop S η i ω) 1=
        fun i=>if i=0 then (⊤,pathCoord (L ω)) else (0,0) := by
      funext i
      fin_cases i
      · simp [prevHist,histOf,stopCoord_top,h₀,η,bankRelativePaths]
      · simp [prevHist]
    rw [hprev]
    simp [S,η,bankRelativeRule,bankRelativePaths,bankRelativeStop]

end IGBlueprint.Lib.N3_2
