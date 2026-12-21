import IGBlueprint.Lib.N4_1ProtectedChartRead

/-! A localization before the complete record uses exactly the same
passive driver, image driver, clock and chart, restricted to its
shorter closed capacity interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

def ProtectedChartGeometry.restrict (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) : ProtectedChartGeometry W t a l r K φ := by
  have hi : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hc := p.clock_mem hi
  have he := p.prefix ht
  have hsub : Icc 0 (p.C t)⊆Icc 0 (p.C T) := Icc_subset_Icc_right hc.2
  have hsub' : Icc (0:ℝ) t⊆Icc 0 (T:ℝ) := Icc_subset_Icc_right hi.2
  exact {
    S := p.S
    vk := p.vk
    V := p.V
    U := p.U
    s := p.s
    uL := p.uL
    uR := p.uR
    uA := p.uA
    vL := p.vL
    vR := p.vR
    δ := p.δ
    hTS := ht.trans_lt p.hTS
    pull := p.pull
    Vcont := p.Vcont
    Vzero := p.Vzero
    Ucont := p.Ucont
    Veq := he.1
    Vhull := he.2.1
    disjoint := he.2.2.1
    leftFlow := isForwardSol_restrict p.leftFlow t.coe_nonneg hi.2
    rightFlow := isForwardSol_restrict p.rightFlow t.coe_nonneg hi.2
    anchorFlow := isForwardSol_restrict p.anchorFlow t.coe_nonneg hi.2
    targetLeft := isForwardSol_restrict p.targetLeft hc.1 hc.2
    targetRight := isForwardSol_restrict p.targetRight hc.1 hc.2
    scont := p.scont.mono hsub
    szero := p.szero
    smono := p.smono.mono hsub
    imageHull := fun u hu => p.imageHull u (hsub hu)
    conjugation := fun u hu => p.conjugation u (hsub hu)
    obstacleHull := fun u hu => p.obstacleHull u (hsub hu)
    δpos := p.δpos
    clearance := fun u hu => p.clearance u (hsub hu)
    driver := fun u hu => p.driver u (hsub' hu)
    clock := fun u hu => p.clock u ⟨hu.1,hu.2.trans_le hi.2⟩ }

@[simp] theorem ProtectedChartGeometry.restrict_clock (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) : (p.restrict ht).C=p.C := rfl

@[simp] theorem ProtectedChartGeometry.restrict_image (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) : (p.restrict ht).U=p.U ∧ (p.restrict ht).s=p.s := ⟨rfl,rfl⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.restrict_clock
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.restrict_image
