import IGBlueprint.S72Cone

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def upperConeExample : ConeProfile := ⟨8,2*period (dual 8),0,.bare,π⟩
def boundaryConeExample : ConeProfile := ⟨8,period (dual 8)/2,0,.bare,π⟩

theorem n72_9 :
    (∀ᵐ x ∂upperConeExample.law,
      let p := upperConeExample
      let Z := p.banks x
      let field := coordField hWin (localCoord (coverDisk Complex.I))
        coverArgument (chi (dual p.K)) (-p.signed x)
      let A := (Outward.result (dual 8) ⟨fun _ => 0,{0}⟩
        [foreverTurn (-π/2) .right] field).state.past
      ∀ ε > 0, ∃ y ∈ A.trace, 0 < ‖value (coverDisk Complex.I y)‖ ∧
        ‖value (coverDisk Complex.I y)‖ < ε ∧ y ∉ Z.closed) ∧
    (∀ᵐ x ∂boundaryConeExample.law,
      let Z := boundaryConeExample.banks x
      let F := coverDisk Complex.I
      ∃ t ∈ Ioo (0 : ℝ) 1,
        ((Z .left).part 0 t).map F = ((Z .right).part 0 t).map F ∧
        F ((Z .left).run t) ∈ frontier disc \ {pt 1} ∧
        ((Z .left).map F).trace ≠ ((Z .right).map F).trace) := by
  sorry

def halfPlaneCone (K α β : ℝ) : ConeProfile :=
  ⟨K,period (dual K)-2*π*α,β,.bare,π⟩

theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  sorry

def ConeProfile.bankPass (p : ConeProfile) (x : DiskPair)
    (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ) :=
  a ∈ s.ray ∧ b ∈ s.ray ∧ a < b ∧
    Disjoint (Ioo a b) (B.word.sites s) ∧
    (∀ v ∈ Ioo a b, B.word.cum s |v| = p.c) ∧
    B.chart '' (realPt '' Ioo a b) ⊆ frontier disc ∧
    (∀ y ∈ B.chart '' (realPt '' Ioo a b), y ∉ closure (pt '' x.1.dom t))

theorem n72_11 (p : ConeProfile) (hp : p.good) (hc : -2 < p.c) :
    ∀ᵐ x ∂p.law, ∀ (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ),
      B.valid → p.bankPass x t B s a b →
      let S := B.chart '' (realPt '' Ioo a b)
      let A := x.1.path.trace
      (p.c ≤ crit p.K → S ⊆ A) ∧
      (crit p.K < p.c → ∀ u v, a ≤ u → u < v → v ≤ b →
        ¬ B.chart '' (realPt '' Ioo u v) ⊆ A) ∧
      (avoid p.K ≤ p.c → Disjoint S A) := by
  sorry

end IGBlueprint
