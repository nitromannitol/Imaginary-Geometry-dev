import IGBlueprint.Curves
import InteractingSLE.Spec.Supplement.RetZoneKoebe

/-!
# Node 78.1, `GreenStep`: the Green function of a simply connected domain, pointwise

With the pole at `a`, the Green function of `D` is `-log ‖φ‖` for the Riemann map `φ` with `φ a = 0`, and the growth theorem of Koebe bounds `dist b a` by the
distance of `a` to the complement (`green_pt`). Two consequences: `green_le`, a bound with the integrable singularity `1 / ‖b - a‖`; `green_small`: the function
is small when `a` is near the complement and `b` is not near `a`. `simply_comp`: the components of a set with connected complement on the sphere are simply connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open QuantumZipper (greenH)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA.Koebe (koebeCovConst koebeDistExp koebeCovConst_pos koebeDistExp_pos)
open InteractingSLE.RLC.RetZone (mobH mobH_self chartDisc chartDisc_self isConformalBijection_chartDisc ne_univ_of_subset_H infDist_compl_pos)

namespace IGBlueprint.Lib.N78_Msg

variable {D : Set ℂ} {m : ℂ → ℂ} {a b : ℂ}

/-- The growth theorem, with the factor `‖φ y‖`. -/
theorem growth {φ : ℂ → ℂ} (hDo : IsOpen D) (hDne : D ≠ univ) (hφ : IsConformalBijection φ D (ball 0 1)) (hx : a ∈ D) (hφx : φ a = 0) (hy : b ∈ D) :
    dist b a ≤ ‖φ b‖ * (infDist a Dᶜ / koebeCovConst * (1 - ‖φ b‖) ^ (-koebeDistExp)) := by
  set d := infDist a Dᶜ with hd
  set ψ := Function.invFunOn φ D with hψdef
  have hψφ : ∀ z ∈ D, ψ (φ z) = z := fun z hz => hφ.2.injOn.leftInvOn_invFunOn hz
  have himg : φ '' D = ball 0 1 := hφ.2.image_eq
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hφ.1 hφ.2.injOn hψφ
    rwa [himg] at this
  have hψi : InjOn ψ (ball 0 1) := by
    have := SmallGammaGeodesics.CC.injOn_leftInv hψφ
    rwa [himg] at this
  have hψimg : ψ '' ball 0 1 = D := by
    rw [← himg]; exact SmallGammaGeodesics.CC.image_leftInv_image hψφ subset_rfl
  have hψ0 : ψ 0 = a := by rw [← hφx]; exact hψφ a hx
  have hζ : φ b ∈ ball (0 : ℂ) 1 := hφ.2.mapsTo hy
  have hcov := QuantumZipper.CA.Koebe.ball_subset_image_koebe hψd hψi
  rw [hψimg, hψ0, mul_one] at hcov
  have hK : koebeCovConst * ‖deriv ψ 0‖ ≤ d := InteractingSLE.GFF.le_infDist_of_ball_subset hDne hcov
  have hg := QuantumZipper.CA.Koebe.norm_sub_le_growth_global hψd hψi hζ
  rw [hψφ b hy, hψ0, div_one, dist_zero_right, ← dist_eq_norm] at hg
  have hn1 : ‖φ b‖ < 1 := mem_ball_zero_iff.1 hζ
  have hderiv : ‖deriv ψ 0‖ ≤ d / koebeCovConst := by
    rw [le_div_iff₀ koebeCovConst_pos]; linarith
  have hP : 0 ≤ (1 - ‖φ b‖) ^ (-koebeDistExp) := Real.rpow_nonneg (by linarith) _
  exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hderiv hP) (norm_nonneg _))

/-- **The Green function with its pole at `a`.** -/
theorem green_pt (hDo : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hm : IsConformalBijection m D QuantumZipper.H) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ greenH (m a) (m b) = -Real.log t ∧
      dist b a ≤ t * (infDist a Dᶜ / koebeCovConst * (1 - t) ^ (-koebeDistExp)) := by
  have hφ := isConformalBijection_chartDisc hm ha
  have hne : m b ≠ m a := fun h => hab (hm.2.injOn hb ha h).symm
  have h1 : 0 < ‖m b - m a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h2 : m b - conj (m a) ≠ 0 := InteractingSLE.RLC.RetZone.sub_conj_ne_zero (hm.2.mapsTo ha) (le_of_lt (hm.2.mapsTo hb))
  have h3 : 0 < ‖m b - conj (m a)‖ := norm_pos_iff.2 h2
  have e : ‖chartDisc m a b‖ = ‖m b - m a‖ / ‖m b - conj (m a)‖ := by
    show ‖(m b - m a) / (m b - conj (m a))‖ = _
    rw [norm_div]
  refine ⟨‖chartDisc m a b‖, by rw [e]; positivity, mem_ball_zero_iff.1 (hφ.2.mapsTo hb), ?_,
    growth hDo (ne_univ_of_subset_H hDH) hφ ha (chartDisc_self m a) hb⟩
  rw [e, Real.log_div h1.ne' h3.ne', QuantumZipper.greenH_symm]
  unfold greenH
  ring

/-- The constant of `green_le`. -/
def A0 : ℝ := (1 / 2 : ℝ) ^ (-koebeDistExp) / koebeCovConst

theorem A0_pos : 0 < A0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) koebeCovConst_pos

/-- **A bound with an integrable singularity.** -/
theorem green_le (hDo : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hm : IsConformalBijection m D QuantumZipper.H) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    greenH (m a) (m b) ≤ 1 + A0 * infDist a Dᶜ * ‖b - a‖⁻¹ := by
  obtain ⟨t, h0, h1, h2, h3⟩ := green_pt hDo hDH hm ha hb hab
  have hd : 0 ≤ infDist a Dᶜ := infDist_nonneg
  have hA := A0_pos
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hc := koebeCovConst_pos
  rw [h2]
  rcases le_or_gt t (1 / 2) with ht | ht
  · have h4 : (1 - t) ^ (-koebeDistExp) ≤ (1 / 2 : ℝ) ^ (-koebeDistExp) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith [koebeDistExp_pos])
    have h5 : ‖b - a‖ ≤ t * (A0 * infDist a Dᶜ) := by
      rw [← dist_eq_norm]
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ h0.le)
      calc infDist a Dᶜ / koebeCovConst * (1 - t) ^ (-koebeDistExp) ≤ infDist a Dᶜ / koebeCovConst * (1 / 2 : ℝ) ^ (-koebeDistExp) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = A0 * infDist a Dᶜ := by unfold A0; ring
    have h6 : t⁻¹ ≤ A0 * infDist a Dᶜ * ‖b - a‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hn, inv_mul_le_iff₀ h0]; exact h5
    have h7 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at h7
    linarith
  · have h4 : -Real.log t ≤ 1 := by
      have h7 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
      rw [Real.log_inv] at h7
      have h8 : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 (by norm_num)]; linarith
      linarith
    have : 0 ≤ A0 * infDist a Dᶜ * ‖b - a‖⁻¹ := by positivity
    linarith

/-- **The Green function is small** when its pole is near the complement. -/
theorem green_small (hDo : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hm : IsConformalBijection m D QuantumZipper.H) (ha : a ∈ D) (hb : b ∈ D) {l ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (hab : l ≤ dist b a) (hd : infDist a Dᶜ < koebeCovConst * l * (1 - Real.exp (-ε)) ^ koebeDistExp) :
    greenH (m a) (m b) ≤ ε := by
  have hne : a ≠ b := fun h => by rw [h, dist_self] at hab; linarith
  obtain ⟨t, h0, h1, h2, h3⟩ := green_pt hDo hDH hm ha hb hne
  have hc := koebeCovConst_pos
  rw [h2]
  by_contra hcon
  push Not at hcon
  have ht : t < Real.exp (-ε) := by
    rw [← Real.log_lt_iff_lt_exp h0]; linarith
  have hk : 0 < 1 - Real.exp (-ε) := by
    have : Real.exp (-ε) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  set k := 1 - Real.exp (-ε) with hkd
  have hP : 0 < k ^ koebeDistExp := Real.rpow_pos_of_pos hk _
  have h4 : (1 - t) ^ (-koebeDistExp) ≤ (k ^ koebeDistExp)⁻¹ := by
    rw [← Real.rpow_neg hk.le]
    exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by linarith [koebeDistExp_pos])
  have hd0 : 0 ≤ infDist a Dᶜ := infDist_nonneg
  have h5 : l ≤ infDist a Dᶜ / koebeCovConst * (k ^ koebeDistExp)⁻¹ := by
    refine hab.trans (h3.trans ?_)
    have h6 : 0 ≤ infDist a Dᶜ / koebeCovConst * (1 - t) ^ (-koebeDistExp) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    refine (mul_le_of_le_one_left h6 h1.le).trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  rw [← div_eq_mul_inv, le_div_iff₀ hP, le_div_iff₀ hc] at h5
  linarith

/-- **The components are simply connected.** -/
theorem simply_comp {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hA : IsConnected ((pt '' U)ᶜ)) {y : ℂ} (hy : y ∈ U) :
    IsSimplyConnected (connectedComponentIn U y) := by
  have e : QuantumZipper.H \ (QuantumZipper.H \ U) = U := by rw [sdiff_sdiff_right_self]; exact inter_eq_right.2 hUH
  have e2 : InteractingSLE.LocalSets.lowerUnion (QuantumZipper.H \ U) = Uᶜ := by
    rw [← InteractingSLE.LocalSets.compl_H_diff_eq, e]
  have h := InteractingSLE.LocalSets.isSimplyConnected_connectedComponentIn_compl (S := QuantumZipper.H \ U) (y := y) (by rw [e]; exact hU) (by
    rw [e2]
    intro z hz hb
    obtain ⟨K, hKF, hKc, hzK, hFK⟩ := InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn hU.isClosed_compl hz hb
    have hO1 : IsOpen (pt '' Kᶜ ∪ {pole}) := by
      have : pt '' Kᶜ ∪ {pole} = (pt '' K)ᶜ := by
        ext x
        induction x using OnePoint.rec with
        | infty => simp [pt, pole]
        | coe x => simp [pt, pole]
      rw [this]
      exact OnePoint.isOpen_compl_image_coe.2 ⟨hKc.isClosed, hKc⟩
    have hO2 : IsOpen (pt '' (Uᶜ \ K)ᶜ) := OnePoint.isOpen_image_coe.2 hFK.isOpen_compl
    obtain ⟨x, hx, hx1, hx2⟩ := hA.isPreconnected _ _ hO1 hO2 (fun x _ => by
      induction x using OnePoint.rec with
      | infty => left; right; rfl
      | coe x =>
        by_cases hxK : x ∈ K
        · right; exact ⟨x, fun h => h.2 hxK, rfl⟩
        · left; left; exact ⟨x, hxK, rfl⟩) ⟨pole, by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx, Or.inr rfl⟩
      ⟨pt z, by rintro ⟨x, hx, hxz⟩; exact hz (OnePoint.coe_injective hxz ▸ hx), z, fun h => h.2 hzK, rfl⟩
    obtain ⟨x, hxK, rfl⟩ := hx2
    have h1 : x ∉ U := fun h => hx ⟨x, h, rfl⟩
    have h2 : x ∈ K := by
      by_contra h2; exact hxK ⟨h1, h2⟩
    rcases hx1 with ⟨x', hx', h3⟩ | h3
    · exact hx' (OnePoint.coe_injective h3 ▸ h2)
    · exact OnePoint.coe_ne_infty x h3) (by rw [e]; exact hy)
  rwa [e] at h

end IGBlueprint.Lib.N78_Msg
