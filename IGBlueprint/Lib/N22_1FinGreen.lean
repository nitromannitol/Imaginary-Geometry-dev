import IGBlueprint.Lib.N22_1FinSmall
import IGBlueprint.Lib.N30_2GreenLocalL2
import IGBlueprint.Lib.N30_2EnergyDistribution
import LQGMetric.Field.MarkovGermVer2C

/-!
# Node 22.1: Green forms on open sets with an anchor

`Anch A`: one unit test pairs with functions vanishing off `A` at the cost of their energy. This
holds for every open subset of a Greenian window (`anch_of_adm`) and for the complement of a
connected set through the origin (`anch_compl`). Under an anchor every test function on the plane
has a Riesz vector `rz A φ` in the energy space of `A`, whether or not its support lies in `A`, and
the Green form is the Gram form of these vectors (`gc_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB
  IGBlueprint.Lib.N30_2MeanAnchor IGBlueprint.Lib.N30_2PlanarSquare

/-- the energy -/
abbrev En (A : Opens ℂ) (f : ℂ → ℝ) : ℝ := dirichletEnergyOn (A : Set ℂ) f

def Anch (A : Opens ℂ) : Prop := ∃ (ζ : TestC) (c : ℝ), 0 ≤ c ∧ ∫ z, ζ z = 1 ∧
  ∀ f ∈ zeroSpace (A : Set ℂ), (∫ z, f z * ζ z) ^ 2 ≤ c * En A f

variable {A B : Opens ℂ}

theorem en_nonneg (A : Opens ℂ) (f : ℂ → ℝ) : 0 ≤ En A f := by
  unfold En dirichletEnergyOn; positivity

theorem en_eq_grad {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ)) : En A f = gradEnergy f :=
  (gradEnergy_eq_dirichletEnergyOn A hf).symm

theorem en_eq_univ {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ)) :
    dirichletEnergyOn univ f = En A f := by
  rw [en_eq_grad hf]
  unfold dirichletEnergyOn gradEnergy
  rw [Measure.restrict_univ]

theorem zs_mono (hAB : A ≤ B) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ)) :
    f ∈ zeroSpace (B : Set ℂ) := ⟨hf.1, hf.2.1, hf.2.2.trans hAB⟩

theorem Anch.mono (hB : Anch B) (hAB : A ≤ B) : Anch A := by
  obtain ⟨ζ, c, hc, h1, h2⟩ := hB
  refine ⟨ζ, c, hc, h1, fun f hf => ?_⟩
  have := h2 f (zs_mono hAB hf)
  rwa [en_eq_grad (zs_mono hAB hf), ← en_eq_grad hf] at this

theorem anch_of_adm (hU : ZBAdmissible A) (hne : (A : Set ℂ).Nonempty) : Anch A := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 A.isOpen z hz
  let β : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hβ : tsupport (β.normed volume) ⊆ A := by
    rw [β.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by simp [β]; linarith)).trans hball
  let ζ : TestOn A := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hβ⟩
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, subset_univ _⟩,
    √(zeroGFFTestCov A ζ ζ) ^ 2, sq_nonneg _, β.integral_normed, fun f hf => ?_⟩
  have h := InteractingSLE.Sobolev.abs_integral_mul_le_sqrt hU ζ hf
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (en_nonneg A f)] at hs
  exact hs

theorem anch_compl {K : Set ℂ} (hKc : IsClosed K) (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K)
    (hne : ∃ z ∈ K, z ≠ 0) : Anch ⟨Kᶜ, hKc.isOpen_compl⟩ := by
  obtain ⟨z, hz, hz0⟩ := hne
  have hR : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 / ‖z‖ ^ 2 ≤ (4 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ‖z‖ ^ 2) (show (1 : ℝ) < 4 by norm_num)
    exact ⟨n, hn.le⟩
  have hpi := Real.pi_pos
  have hb : 0 ≤ bcost := integral_nonneg fun _ => sq_nonneg _
  refine ⟨nearTest n, (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost), by positivity, mass_nearTest n,
    fun f hf => ?_⟩
  rw [← en_eq_univ hf]
  refine nearTest_bound hK h0 hR ⟨z, hz, le_rfl⟩ ((div_le_iff₀ (by positivity)).1 hn)
    (hf.1.of_le (by simp)) hf.2.1 fun w hw => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hf.2.2 h hw

/-- **Local square bound.** -/
theorem Anch.local_bound (hA : Anch A) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ zeroSpace (A : Set ℂ), ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 ≤ C * En A f := by
  obtain ⟨φ, A0, hA0, hφ1, hφb⟩ := hA
  obtain ⟨R', hR'⟩ := (φ.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : ℂ)
  set S := max (max R R') 0 + 1 with hS
  have hS0 : 0 < S := by positivity
  have hSR : R < S := by rw [hS]; linarith [le_max_left (max R R') 0, le_max_left R R']
  have hSR' : R' < S := by rw [hS]; linarith [le_max_left (max R R') 0, le_max_right R R']
  set l := 2 * S with hl
  have hl0 : 0 < l := by positivity
  set K := meshSquare (-S) (-S) l with hK
  have hball : ∀ ρ < S, Metric.closedBall (0 : ℂ) ρ ⊆ K := fun ρ hρ z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 := (abs_le.1 (Complex.abs_re_le_norm z))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm z))
    show (z.re ∈ Ioc (-S) (-S + l)) ∧ (z.im ∈ Ioc (-S) (-S + l))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hl] at * <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ K := hR'.trans (hball R' hSR')
  set V := ∫ z in K, (φ z) ^ 2 with hV0
  set B := 4 * π * l ^ 2 with hB0
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B + 4 * l ^ 2 * (A0 + B * V), by positivity, fun f hf => ?_⟩
  set E := En A f with hE0
  have hE : 0 ≤ E := en_nonneg A f
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  set m := (∫ z in K, f z) / l ^ 2 with hm
  let g : ℂ → ℝ := fun z => f z - m
  have hg : Continuous g := hf1.continuous.sub continuous_const
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := MarkovGermVer.integrable_norm_fderiv_sq hf.1 hf.2.1
  have hdK : ∫ z in K, ‖fderiv ℝ f z‖ ^ 2 ≤ 2 * π * E := by
    refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (le_of_eq ?_)
    rw [hE0, en_eq_grad hf]
    unfold gradEnergy
    have := Real.pi_pos
    field_simp
  have hdev : ∫ z in K, g z ^ 2 ≤ B * E := by
    refine (integral_sq_sub_mean hf1 (-S) (-S) hl0).trans ?_
    refine (mul_le_mul_of_nonneg_left hdK (by positivity)).trans_eq ?_
    rw [hB0]; ring
  have hφKone : ∫ z in K, φ z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hφK h), hφ1]
  have hfφ : ∫ z in K, f z * φ z = ∫ z, f z * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hφK h), mul_zero]
  have hgφsq : (∫ z in K, g z * φ z) ^ 2 ≤ B * E * V := by
    have h := MarkovVer2.sq_integral_mul_le (μ := volume.restrict K)
      (integrableOn_meshSquare (hg.pow 2) (-S) (-S) l)
      (integrableOn_meshSquare (φ.continuous.pow 2) (-S) (-S) l)
      (integrableOn_meshSquare (hg.mul φ.continuous) (-S) (-S) l)
    exact h.trans (mul_le_mul_of_nonneg_right hdev hV)
  have hmread : m = (∫ z in K, f z * φ z) - ∫ z in K, g z * φ z := by
    have h1 : IntegrableOn (fun z => f z * φ z) K :=
      integrableOn_meshSquare (hf1.continuous.mul φ.continuous) _ _ _
    have h2 : IntegrableOn (fun z => m * φ z) K :=
      integrableOn_meshSquare (continuous_const.mul φ.continuous) _ _ _
    have he : (fun z => g z * φ z) = fun z => f z * φ z - m * φ z := by
      funext z; show (f z - m) * φ z = _; ring
    rw [he, integral_sub h1 h2, integral_const_mul, hφKone]; ring
  have hmSq : m ^ 2 ≤ 2 * (A0 + B * V) * E := by
    have h3 := hφb f hf
    rw [← hfφ] at h3
    rw [hmread]
    nlinarith [sq_nonneg ((∫ z in K, f z * φ z) + ∫ z in K, g z * φ z)]
  have hfsq : ∫ z in K, f z ^ 2 ≤ 2 * (∫ z in K, g z ^ 2) + 2 * l ^ 2 * m ^ 2 := by
    have hfint : IntegrableOn (fun z => f z ^ 2) K :=
      integrableOn_meshSquare (hf1.continuous.pow 2) _ _ _
    have hgint : IntegrableOn (fun z => g z ^ 2) K := integrableOn_meshSquare (hg.pow 2) _ _ _
    have hconst : IntegrableOn (fun _ : ℂ => 2 * m ^ 2 * 1) K :=
      integrableOn_meshSquare continuous_const _ _ _
    refine (integral_mono hfint ((hgint.const_mul 2).add hconst) fun z => ?_).trans (le_of_eq ?_)
    · show f z ^ 2 ≤ 2 * (f z - m) ^ 2 + 2 * m ^ 2 * 1
      nlinarith [sq_nonneg (f z - 2 * m)]
    · show ∫ z in K, (2 * g z ^ 2 + 2 * m ^ 2 * 1) = _
      rw [integral_add (hgint.const_mul 2) hconst, integral_const_mul, integral_const_mul,
        square_area _ _ hl0.le]
      ring
  have hmono : ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 ≤ ∫ z in K, f z ^ 2 :=
    setIntegral_mono_set (integrableOn_meshSquare (hf1.continuous.pow 2) _ _ _)
      (Eventually.of_forall fun _ => sq_nonneg _) (HasSubset.Subset.eventuallyLE (hball R hSR))
  refine hmono.trans (hfsq.trans ?_)
  nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 hmSq)]

end IGBlueprint.Lib.N22_1Fin
