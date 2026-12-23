import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N80_3FinDet

/-!
# Node 80.3, the field in the collar: an explicit bound of the mean in the strip

`mean_bound`: `|regularMean| ≤ meanC`, where the constant sees the parameters, the outer datum and a bound of the driver, not the modulus.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

variable {p : PairParameters}

theorem right_near (hp : p.good) (I : AnnularCut) (y : ℝ) :
    |I.rightHeight p y + AnnularCut.γ p * y| ≤ jumpSum I.outer + p.r := by
  have hT := turn_pos
  have hr := r_pos hp
  obtain ⟨t, ht, e⟩ := turn_split 0 y
  rw [sub_zero, zero_add] at e
  set n : ℤ := ⌊y / fullTurn⌋
  have e1 : AnnularCut.γ p * y = n * p.r + p.r * (t / fullTurn) := by
    unfold AnnularCut.γ; rw [e]; field_simp
  have e2 : 0 ≤ p.r * (t / fullTurn) := mul_nonneg hr.le (div_nonneg ht.1 hT.le)
  have e3 : p.r * (t / fullTurn) ≤ p.r := mul_le_of_le_one_right hr.le ((div_le_one hT).2 ht.2.le)
  have e4 : I.rightHeight p y + AnnularCut.γ p * y = I.rightBank.value (y - fullTurn * n) + p.r * (t / fullTurn) := by
    show I.rightBank.value (y - fullTurn * n) - n * p.r + _ = _
    rw [e1]; ring
  rw [e4]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rwa [abs_of_nonneg e2]))
  show |if y - fullTurn * n ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle (y - fullTurn * n)) else 0| ≤ _
  split_ifs
  · exact boundary_le _ _
  · rw [abs_zero]; exact jumpSum_nonneg _

/-- The bound of the mean. -/
def meanC (p : PairParameters) (M : OuterObservation) (K : ℝ) : ℝ :=
  AnnularCut.γ p * K + (π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r) + (jumpSum M + p.r)

theorem mean_bound (hp : p.good) {I : AnnularCut} (hI : I.marked) {K : ℝ} (hK : |I.driver| ≤ K) :
    ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ meanC p I.outer K := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hr := r_pos hp
  have hg : 0 < AnnularCut.γ p := div_pos hr turn_pos
  have hl := lam_pos hp
  have hj := jumpSum_nonneg I.outer
  have hpi := Real.pi_pos
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  have h1 := (N79_1PosSta.cylinder_iff p I _).2 (N79_1PosSta.mean_spec p hI)
  set bank := I.rightBank with hbank
  have hval : bank = N79_2.readSteps (N79_2.jumpSteps I.outer.jumps) I.edgeAngle (2 * π) := rfl
  have hec := I.edgeAngle_continuous hI
  have hei := (I.edgeAngle_mono hI).injective
  have hbm : Measurable bank.value :=
    Measurable.ite measurableSet_Ioo ((N79_2.measurable_jumpSteps I.outer.jumps).comp hec.measurable) measurable_const
  have h0 : (0 : ℝ) ∈ (bank.changes : Set ℝ) := by
    rw [hval]; exact Finset.mem_insert_self _ _
  have hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ (bank.changes : Set ℝ) → ContinuousAt bank.value u := by
    intro u hu hn
    have h := N79_2.eventually_readSteps (N79_2.valid_of_jumps I.outer.jumps) hec.continuousOn hei.injOn hu hn
    exact continuousAt_const.congr (h.mono fun z hz => hz.symm)
  obtain ⟨u, hu, hper, hb, hul, hur⟩ := N79_2.exists_strip_harmonic hm
    (gL := fun y => N79_2.leftData p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y)
    (gR := fun y => N79_2.rightData p.r bank.value y + p.r / (2 * π) * y)
    ((N79_2.measurable_leftData _ _ _ _ _ _).add (measurable_id.const_mul _))
    ((N79_2.measurable_rightData _ hbm).add (measurable_id.const_mul _)) (C := meanC p I.outer K) (fun y => by
      have h2 := left_near hp I y
      have h3 : |AnnularCut.γ p * I.driver| ≤ AnnularCut.γ p * K := by
        rw [abs_mul, abs_of_pos hg]; exact mul_le_mul_of_nonneg_left hK hg.le
      have h4 : |I.leftHeight p y + AnnularCut.γ p * y| ≤ meanC p I.outer K := by
        have h5 := abs_le.1 h2
        have h6 := abs_le.1 h3
        unfold meanC
        rw [abs_le]
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      exact h4) (fun y => by
      have h2 : |I.rightHeight p y + AnnularCut.γ p * y| ≤ meanC p I.outer K := by
        refine (right_near hp I y).trans ?_
        unfold meanC
        have : 0 ≤ AnnularCut.γ p * K := mul_nonneg hg.le hK0
        have : 0 ≤ π * |chi p.q| / 2 := by positivity
        linarith
      exact h2) (N79_2.leftData_periodic _ _ _ _ _ _) (N79_2.rightData_periodic _ _)
  have h2 : N79_2.IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) bank u :=
    ⟨hu, fun z _ => hper z, ⟨_, hb⟩, fun y hy => hul y (N79_2.continuousAt_leftData hy),
      fun y hy => hur y (N79_2.continuousAt_rightData h0 hbc (by simpa using hy))⟩
  intro w hw
  rw [N79_2.isCylinder_unique hm h1 h2 w hw]
  exact hb w hw

end IGBlueprint.Lib.N80_3Fin.Cfd
