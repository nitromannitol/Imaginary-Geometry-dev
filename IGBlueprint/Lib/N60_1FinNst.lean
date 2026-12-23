import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N23_1HarmonicMonotone
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Comp

/-! # Node 60.1: a null set of the line is null seen from a smaller domain (`NestStep`)

The comparison of harmonic measures is `N23_1.volume_null_nested` for charts of the disc; the line is moved to the circle by `2 arctan`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half extended_comp isRegion_half')

/-- The angle of a real point. -/
def ang (x : ℝ) : ℝ := π + 2 * Real.arctan x

theorem ang_mem (x : ℝ) : ang x ∈ Ioo (0 : ℝ) fullTurn := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  unfold ang fullTurn
  constructor <;> linarith

theorem T_real (x : ℝ) : T (realPt x) = cpt (ang x) := by
  have h0 : (x : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  rw [show realPt x = pt (x : ℂ) from rfl, T_pt h0]
  show pt _ = pt _
  congr 1
  unfold ang cis QuantumZipper.CA.cayley
  have h1 : Complex.exp ((Real.arctan x : ℂ) * Complex.I) = (1 + x * Complex.I) / (Real.sqrt (1 + x^2) : ℝ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast; ring
  have h2 : ((π + 2 * Real.arctan x : ℝ) : ℂ) * Complex.I = π * Complex.I + ((Real.arctan x : ℂ) * Complex.I + (Real.arctan x : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h2, Complex.exp_add, Complex.exp_add, h1, Complex.exp_pi_mul_I]
  have h3 : ((Real.sqrt (1 + x^2) : ℝ) : ℂ) * ((Real.sqrt (1 + x^2) : ℝ) : ℂ) = 1 + x^2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have h4 : (1 + (x : ℂ)^2) = (x + Complex.I) * (x - Complex.I) := by linear_combination Complex.I_sq
  have h5 : (x : ℂ) - Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  rw [div_mul_div_comm, h3, h4]
  field_simp
  linear_combination ((x:ℂ)^2 + 1) * Complex.I_sq

theorem ext_symm {f : SphereMap} {U : Region} (hf : Extended f half U) : Extended (f ∘ T.symm) disc U := by
  have hS : T.symm '' disc = half := by
    rw [← T_image_half, ← image_comp]
    simp
  have hdisc : IsRegion disc := ⟨OnePoint.isOpenMap_coe _ isOpen_ball,
    ((convex_ball (0:ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image pt OnePoint.continuous_coe.continuousOn⟩
  have key : ∀ w ∈ ball (0 : ℂ) 1, T.symm (pt w) = pt (QuantumZipper.CA.cayleyInv w) := fun w hw => by
    have h1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    have h2 : 0 < (QuantumZipper.CA.cayleyInv w).im := QuantumZipper.CA.cayleyInv_mem_H hw
    have h0 : QuantumZipper.CA.cayleyInv w + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    rw [T.symm_apply_eq, T_pt h0, QuantumZipper.CA.cayley_cayleyInv h1]
  refine extended_comp (S := T.symm) hf hS hdisc fun z hz => ?_
  obtain ⟨w, hw, e⟩ := hz
  obtain rfl : w = z := OnePoint.coe_injective e
  refine ⟨_, key w hw, ?_⟩
  have h1 : w ≠ 1 := fun h => by rw [h] at hw; simp [D] at hw
  refine (QuantumZipper.CA.differentiableAt_cayleyInv h1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  show value (T.symm (pt v)) = _
  rw [key v hv]; rfl

theorem ext_id : Extended (id ∘ T.symm) disc half :=
  ext_symm ⟨⟨isRegion_half', isRegion_half', bijOn_id _, continuousOn_id, fun _ _ _ => differentiableAt_id⟩, continuousOn_id⟩

theorem nestStep : NestStep := by
  intro f U E hf hU hE hEf h0
  have hg := ext_symm hf
  have hEh : E ⊆ (half : Set Sph)ᶜ := fun p hp h => by
    have := hEf hp
    rw [show frontier (half : Set Sph) = closure half \ half from
      IsOpen.frontier_eq (OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H)] at this
    exact this.2 h
  have hreal : ∀ x : ℝ, T.symm (cpt (ang x)) = realPt x := fun x => by rw [← T_real, T.symm_apply_apply]
  have hA : volume {θ ∈ Icc (0 : ℝ) fullTurn | (id ∘ T.symm) (cpt θ) ∈ E} = 0 := by
    have h1 : volume (ang '' {x : ℝ | realPt x ∈ E}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h0
      exact ((Real.differentiable_arctan.const_mul 2).const_add π).differentiableOn
    refine measure_mono_null (t := ang '' {x : ℝ | realPt x ∈ E} ∪ {0, fullTurn}) ?_
      (measure_union_null h1 ((Set.toFinite _).measure_zero _))
    rintro θ ⟨hθ, h2⟩
    rcases hθ.1.eq_or_lt with h3 | h3
    · exact Or.inr (Or.inl h3.symm)
    rcases hθ.2.eq_or_lt with h4 | h4
    · exact Or.inr (Or.inr h4)
    have h5 : ang (Real.tan ((θ - π) / 2)) = θ := by
      unfold ang
      unfold fullTurn at h4
      rw [Real.arctan_tan (by linarith) (by linarith)]; ring
    refine Or.inl ⟨Real.tan ((θ - π)/2), ?_, h5⟩
    show realPt _ ∈ E
    rw [← hreal, h5]; exact h2
  have hB := N23_1.volume_null_nested ext_id hg hU hE hEh N17_2Comp.pole_not_mem_half hA
  have h1 : volume ((fun θ => Real.tan ((θ - π)/2)) '' (ang '' {x : ℝ | f (realPt x) ∈ E})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (measure_mono_null ?_ hB)
    · rintro _ ⟨x, -, rfl⟩
      have h2 : (ang x - π)/2 = Real.arctan x := by unfold ang; ring
      have h3 : DifferentiableAt ℝ Real.tan ((ang x - π)/2) := by
        rw [h2]; exact Real.differentiableAt_tan.2 (Real.cos_arctan_pos x).ne'
      exact (DifferentiableAt.comp (g := Real.tan) (f := fun θ : ℝ => (θ - π)/2) (ang x) h3 (by fun_prop)).differentiableWithinAt
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Ioo_subset_Icc_self (ang_mem x), by show f (T.symm _) ∈ E; rw [hreal]; exact hx⟩
  refine measure_mono_null (t := (fun θ => Real.tan ((θ - π)/2)) '' (ang '' {x : ℝ | f (realPt x) ∈ E})) (fun x hx => ⟨ang x, ⟨x, hx, rfl⟩, ?_⟩) h1
  show Real.tan ((ang x - π)/2) = x
  rw [show (ang x - π)/2 = Real.arctan x by unfold ang; ring, Real.tan_arctan]

end IGBlueprint.Lib.N60_1Fin
