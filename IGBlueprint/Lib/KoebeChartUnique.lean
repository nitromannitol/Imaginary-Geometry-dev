import IGBlueprint.Lib.KoebeReciprocal
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N74_1Scale

open IGBlueprint IGBlueprint.Lib.N74_1Ray

/-! ### The transition map between two reciprocal charts -/

theorem exists_transition {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s t : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K t f₂) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ MapsTo φ D D ∧ φ 0 = 0 ∧
      (∀ z ∈ D, recip f₂ (φ z) = recip f₁ z) ∧
      deriv (recip f₁) 0 = deriv (recip f₂) 0 * deriv φ 0 := by
  have hD : IsOpen D := isOpen_ball
  have hd₂ := differentiableOn_recip h₂ hK
  have hi₂ := injOn_recip h₂ hK
  set E := QuantumZipper.CA.univalentOPH hD hd₂ hi₂ with hE
  have himg : ∀ z ∈ D, recip f₁ z ∈ recip f₂ '' D := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := h₂.1.1.2.2.1.surjOn (mem_of_mem_D h₁ hz)
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, by rw [recip_apply, recip_apply, hyz]⟩
  set φ : ℂ → ℂ := fun z => E.symm (recip f₁ z) with hφ
  have hφD : MapsTo φ D D := fun z hz => by
    have : recip f₁ z ∈ E.target := himg z hz
    exact E.map_target this
  have hφd : DifferentiableOn ℂ φ D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hd₂ hi₂).comp
      (differentiableOn_recip h₁ hK) himg
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hφ0 : φ 0 = 0 := by
    show E.symm (recip f₁ 0) = 0
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hD hd₂ hi₂ h0D
    rw [recip_zero h₂] at h
    rw [recip_zero h₁]
    exact h
  have hcomp : ∀ z ∈ D, recip f₂ (φ z) = recip f₁ z := fun z hz =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hD hd₂ hi₂ (himg z hz)
  refine ⟨φ, hφd, hφD, hφ0, hcomp, ?_⟩
  have hev : recip f₁ =ᶠ[𝓝 0] recip f₂ ∘ φ := by
    filter_upwards [hD.mem_nhds h0D] with z hz
    exact (hcomp z hz).symm
  have hdφ : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hD.mem_nhds h0D)
  have hd2 : DifferentiableAt ℂ (recip f₂) (φ 0) := by
    rw [hφ0]
    exact hd₂.differentiableAt (hD.mem_nhds h0D)
  rw [hev.deriv_eq, deriv_comp 0 hd2 hdφ, hφ0]

/-- Two uniformizations with the same normalization have the same reciprocal chart. -/
theorem eqOn_recip {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K s f₂) :
    EqOn (recip f₁) (recip f₂) D := by
  obtain ⟨φ, hφd, hφD, hφ0, hφc, hφch⟩ := exists_transition hK h₁ h₂
  obtain ⟨ψ, hψd, hψD, hψ0, hψc, -⟩ := exists_transition hK h₂ h₁
  have e₁ : deriv (recip f₁) 0 = (Real.exp (-s) : ℂ) := h₁.2.2
  have e₂ : deriv (recip f₂) 0 = (Real.exp (-s) : ℂ) := h₂.2.2
  rw [e₁, e₂] at hφch
  have hne : ((Real.exp (-s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hφ1 : deriv φ 0 = 1 := by
    have := hφch
    field_simp at this
    exact this.symm
  have hinj := injOn_recip h₁ hK
  have hψφ : ∀ z ∈ D, ψ (φ z) = z := fun z hz =>
    hinj (hψD (hφD hz)) hz (by rw [hψc _ (hφD hz), hφc z hz])
  have hmaps : ∀ {g : ℂ → ℂ}, MapsTo g D D → MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun hg _ hz => ball_subset_closedBall (hg hz)
  have hnorm : ∀ z ∈ D, ‖φ z‖ = ‖z‖ := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have a := Complex.norm_le_norm_of_mapsTo_ball hφd (hmaps hφD) hφ0 hz'
    have b := Complex.norm_le_norm_of_mapsTo_ball hψd (hmaps hψD) hψ0
      (show ‖φ z‖ < 1 from mem_ball_zero_iff.1 (hφD hz))
    rw [hψφ z hz] at b
    exact le_antisymm a b
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set h := dslope φ 0 with hh
  have hhd : DifferentiableOn ℂ h D :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0D)).2 hφd
  have hmul : ∀ z, φ z = z * h z := fun z => by
    have := sub_smul_dslope φ 0 z
    rw [hφ0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hh0 : h 0 = 1 := by rw [hh, dslope_same, hφ1]
  have hmax : IsMaxOn (norm ∘ h) D 0 := by
    intro z hz
    show ‖h z‖ ≤ ‖h 0‖
    rw [hh0, norm_one]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hh0, norm_one]
    · have := hnorm z hz
      rw [hmul z, norm_mul] at this
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have : ‖h z‖ = 1 := by
        have h2 : ‖z‖ * ‖h z‖ = ‖z‖ * 1 := by rw [mul_one]; exact this
        exact mul_left_cancel₀ hzpos.ne' h2
      rw [this]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hhd h0D hmax
  intro z hz
  have hφz : φ z = z := by
    rw [hmul z, hconst hz]
    simp [hh0]
  rw [← hφc z hz, hφz]

/-- **Uniqueness of the exterior map.** -/
theorem eq_of_reciprocalDisk {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K s f₂)
    (o₁ : ∀ x ∉ closure disc, f₁ x = pole) (o₂ : ∀ x ∉ closure disc, f₂ x = pole) :
    f₁ = f₂ := by
  have hdisc : EqOn f₁ f₂ disc := by
    rintro _ ⟨z, hz, rfl⟩
    have h := eqOn_recip hK h₁ h₂ hz
    rw [recip_apply, recip_apply, inv_inj] at h
    have m₁ := mem_of_mem_D h₁ hz
    have m₂ := mem_of_mem_D h₂ hz
    have n : ∀ {y}, y ∈ unboundedComp K → y ∈ ({pt 0}ᶜ : Set Sph) := fun hy hy0 =>
      pt_zero_notMem_unboundedComp hK (mem_singleton_iff.1 hy0 ▸ hy)
    exact value_injOn (n m₁) (n m₂) h
  have hcl : EqOn f₁ f₂ (closure disc) :=
    hdisc.of_subset_closure h₁.1.2 h₂.1.2 subset_closure subset_rfl
  funext x
  by_cases hx : x ∈ closure disc
  · exact hcl hx
  · rw [o₁ x hx, o₂ x hx]

/-- The exterior map is determined by its normalization. -/
theorem exteriorInverse_eq {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K s f) (ho : ∀ x ∉ closure disc, f x = pole) :
    exteriorInverse K s = f := by
  have h := Classical.epsilon_spec
    (p := fun f => reciprocalDisk K s f ∧ ∀ z ∉ closure disc, f z = pole) ⟨f, hf, ho⟩
  exact eq_of_reciprocalDisk hK h.1 hf h.2 ho

end IGBlueprint.Lib.N74_1Scale
