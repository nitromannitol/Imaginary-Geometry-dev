import IGBlueprint.Lib.N35_3FinStpRec
import IGBlueprint.Lib.N35_3FinStpPath

/-!
# Node 35.3: the automorphism at a common cut is read from the record of the first branch

* `phase35`: the angle of the automorphism is the direction of `g_p'(z) (1-z)^2`, `z` the image of the second target.
* `recAut35`: for each integer `k` a Borel function of the record; `recAut_eq35`: one `k` gives the automorphism.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The direction which fixes the angle of the automorphism. -/
def recDir35 (z : ℂ) (x : RMk.Rec) : ℂ :=
  (N4_6FieldRandom.exists_measurable_deriv_at (G := fun (x : RMk.Rec) w => recMap35 w x) measurable_recMap35 z).choose x
    * (1-z)^2

theorem measurable_recDir35 (z : ℂ) : Measurable (recDir35 z) :=
  (N4_6FieldRandom.exists_measurable_deriv_at (G := fun (x : RMk.Rec) w => recMap35 w x)
    measurable_recMap35 z).choose_spec.1.mul_const _

theorem recDir_eq35 {r : Radial} (hW : Continuous r.W) (a : CircleWord) (p : ℝ≥0) {z : ℂ} (hz : z ∈ r.dom p) :
    recDir35 z (r.record a p) = deriv (r.g p) z * (1-z)^2 := by
  have ho : IsOpen (radialDomain r.W p) := RadGen.isOpen_radialDomain (contW35 hW p)
  have he : (fun w => recMap35 w (r.record a p)) =ᶠ[𝓝 z] r.g p := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact recMap_eq35 hW a p hw
  have hd : DifferentiableAt ℂ (r.g p) z := (N21_1Pair.radialMap_deriv_inverse (contW35 hW p) hz).differentiableAt
  unfold recDir35
  rw [(N4_6FieldRandom.exists_measurable_deriv_at (G := fun (x : RMk.Rec) w => recMap35 w x)
    measurable_recMap35 z).choose_spec.2 (r.record a p) (he.differentiableAt_iff.2 hd), he.deriv_eq]

/-- The automorphism read from the record, up to the choice of the turn `k`. -/
def recAut35 (z : ℂ) (k : ℤ) (x : RMk.Rec) : Aut35 :=
  ((recDir35 z x).arg + 2*π*k,
    if h : cis (-((recDir35 z x).arg + 2*π*k)) * recMap35 z x ∈ D then ⟨_, h⟩ else ⟨0, mem_ball_self one_pos⟩)

theorem measurable_recAut35 (z : ℂ) (k : ℤ) : Measurable (recAut35 z k) := by
  have h1 : Measurable fun x : RMk.Rec => (recDir35 z x).arg + 2*π*k :=
    (Complex.measurable_arg.comp (measurable_recDir35 z)).add_const _
  have h2 : Measurable fun x : RMk.Rec => cis (-((recDir35 z x).arg + 2*π*k)) * recMap35 z x :=
    (continuous_cis35.measurable.comp h1.neg).mul (measurable_recMap35 z)
  refine h1.prodMk (measurable_comap_iff.2 ?_)
  have e : (Subtype.val ∘ fun x : RMk.Rec => (recAut35 z k x).2) = fun x =>
      if cis (-((recDir35 z x).arg + 2*π*k)) * recMap35 z x ∈ D then
        cis (-((recDir35 z x).arg + 2*π*k)) * recMap35 z x else 0 := by
    funext x
    show ((recAut35 z k x).2 : ℂ) = _
    unfold recAut35
    split_ifs <;> rfl
  exact e ▸ Measurable.ite (h2 RadGen.isOpen_D.measurableSet) h2 measurable_const

theorem hasDerivAt_chart35 (w : ℂ) {f : ℂ → ℂ} {f' d : ℂ} (hf : HasDerivAt f f' d) (h1 : f d ≠ 1) :
    HasDerivAt (fun y => (w - f y * star w)/(1 - f y)) ((w - star w) * f'/(1 - f d)^2) d := by
  have h2 : 1 - f d ≠ 0 := sub_ne_zero.2 h1.symm
  have h3 := ((hasDerivAt_const d w).sub (hf.mul_const (star w))).div ((hasDerivAt_const d (1:ℂ)).sub hf) h2
  refine h3.congr_deriv ?_
  show ((0 - f' * star w) * (1 - f d) - (w - f d * star w) * (0 - f')) / (1 - f d)^2 = _
  congr 1
  ring

theorem ne_one35 {z : ℂ} (hz : z ∈ D) : z ≠ 1 := fun h => by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [h, norm_one] at h1
  exact lt_irrefl _ h1

/-- **The angle of the automorphism.** -/
theorem phase35 {r r2 : Radial} (hr : Good35 r) (hr2 : Good35 r2) {v u z : ℂ} (hv : v ∈ H) (hu : u ∈ H)
    {p σ : ℝ≥0} (hz : z ∈ r.dom p) {θ : ℝ} {c : ℂ} (hc : c ∈ D)
    (hinv : ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (mob35 θ c d))))
    (hT0 : mob35 θ c 0 = r.g p z) :
    ∃ m : ℝ, 0 < m ∧ deriv (r.g p) z * (1-z)^2 = m * cis θ := by
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hd1 := hr.fine.diskGen p
  have hd2 := hr2.fine.diskGen σ
  have hW1 := contW35 hr.fine.1 p
  have hW2 := contW35 hr2.fine.1 σ
  have hsub1 : ∀ d ∈ D, r.inv p d ∈ D := fun d hd => RadSew.radialDomain_subset_D (hd1.2.2.1.mapsTo hd)
  have hsub2 : ∀ d ∈ D, r2.inv σ d ∈ D := fun d hd => RadSew.radialDomain_subset_D (hd2.2.2.1.mapsTo hd)
  have hzz : r.inv p (mob35 θ c 0) = z := by rw [hT0]; exact radialInv_radialMap hz
  have h20 : r2.inv σ 0 = 0 := radialInv_zero hW2
  -- the derivatives
  have hF2 : HasDerivAt (r2.inv σ) (deriv (r2.inv σ) 0) 0 :=
    (hd2.2.1.differentiableAt (RadGen.isOpen_D.mem_nhds h0D)).hasDerivAt
  have hTD : mob35 θ c 0 ∈ D := mob_mem35 θ hc h0D
  have hF1 : HasDerivAt (r.inv p) (deriv (r.inv p) (mob35 θ c 0)) (mob35 θ c 0) :=
    (hd1.2.1.differentiableAt (RadGen.isOpen_D.mem_nhds hTD)).hasDerivAt
  have hcomp := hF1.comp (0:ℂ) (hasDerivAt_mob35 θ hc h0D)
  have hg : HasDerivAt (r.g p) (deriv (r.inv p) (r.g p z))⁻¹ z := N21_1Pair.radialMap_deriv_inverse hW1 hz
  have hg2 : HasDerivAt (r2.g σ) (deriv (r2.inv σ) (r2.g σ 0))⁻¹ 0 := by
    refine N21_1Pair.radialMap_deriv_inverse hW2 ?_
    have h1 := hd2.2.2.1.mapsTo h0D
    have h2 : radialInv r2.W σ 0 = 0 := h20
    rwa [h2] at h1
  have hg20 : r2.g σ 0 = 0 := RadGen.radialMap_zero hW2
  have hE2 : (deriv (r2.inv σ) 0)⁻¹ = (Real.exp σ : ℂ) := by
    rw [hg20] at hg2
    exact hg2.unique (RadGen.hasDerivAt_radialMap_zero hW2)
  have e1 := hasDerivAt_chart35 u hF2 (ne_one35 (hsub2 0 h0D))
  have e2 := hasDerivAt_chart35 v hcomp (ne_one35 (hsub1 _ hTD))
  have hev : (fun y => (u - r2.inv σ y * star u)/(1 - r2.inv σ y)) =ᶠ[𝓝 0]
      fun y => (v - (r.inv p ∘ mob35 θ c) y * star v)/(1 - (r.inv p ∘ mob35 θ c) y) := by
    filter_upwards [RadGen.isOpen_D.mem_nhds h0D] with d hd
    have h1 := hinv d (subset_closure hd)
    rw [diskToHalf_coe35 u _ (ne_one35 (hsub2 d hd)),
      diskToHalf_coe35 v _ (ne_one35 (hsub1 _ (mob_mem35 θ hc hd)))] at h1
    exact OnePoint.coe_injective h1
  have e3 := e1.unique (e2.congr_of_eventuallyEq hev)
  simp only [Function.comp_apply, h20, hzz, mul_zero, add_zero, sub_zero, one_pow, div_one] at e3
  rw [hT0] at e3
  have hA : (deriv (r2.inv σ) 0) ≠ 0 := fun h => by
    rw [h, inv_zero] at hE2
    exact (Complex.ofReal_ne_zero.2 (Real.exp_pos σ).ne') hE2.symm
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := hv
  have hwi : ∀ w : ℂ, w - star w = 2*(w.im:ℂ)*Complex.I := fun w => by
    apply Complex.ext <;> simp [two_mul]
  have hui : (u.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu'.ne'
  have hz1 : (1-z)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (ne_one35 (RadSew.radialDomain_subset_D hz)).symm)
  have hsc : star c * c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨v.im/u.im*Real.exp σ*(1-‖c‖^2), by
    have : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
    positivity, ?_⟩
  rw [hg.deriv]
  set E1 := deriv (r.inv p) (r.g p z)
  set E2 := deriv (r2.inv σ) 0
  rw [hwi u, hwi v, hsc] at e3
  have hE1 : E1 ≠ 0 := fun h => by
    rw [h, zero_mul, mul_zero, zero_div] at e3
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hui) Complex.I_ne_zero) hA e3
  have hE2' : (Real.exp σ : ℂ) * E2 = 1 := by rw [← hE2]; exact inv_mul_cancel₀ hA
  rw [eq_div_iff hz1] at e3
  rw [inv_mul_eq_iff_eq_mul₀ hE1]
  push_cast at e3 ⊢
  have h2I : (2:ℂ)*Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have e4 : (u.im:ℂ) * E2 * (1-z)^2 = (v.im:ℂ) * (E1 * (cis θ * (1-(‖c‖:ℂ)^2))) := by
    refine mul_left_cancel₀ h2I ?_
    linear_combination e3
  have hexp : (Complex.exp (σ:ℂ)) * E2 = 1 := by
    rw [← hE2']; push_cast; rfl
  field_simp
  linear_combination (Complex.exp (σ:ℂ)) * e4 - (u.im:ℂ)*(1-z)^2 * hexp

/-- **One turn gives the automorphism.** -/
theorem recAut_eq35 {r r2 : Radial} (hr : Good35 r) (hr2 : Good35 r2) {v u z : ℂ} (hv : v ∈ H) (hu : u ∈ H)
    (a : CircleWord) {p σ : ℝ≥0} (hz : z ∈ r.dom p) {θ : ℝ} {c : ℂ} (hc : c ∈ D)
    (hinv : ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (mob35 θ c d))))
    (hT0 : mob35 θ c 0 = r.g p z) :
    ∃ k : ℤ, recAut35 z k (r.record a p) = (θ, ⟨c, hc⟩) := by
  obtain ⟨m, hm, he⟩ := phase35 hr hr2 hv hu hz hc hinv hT0
  have h1 : recDir35 z (r.record a p) = m * cis θ := (recDir_eq35 hr.fine.1 a p hz).trans he
  have h2 : cis (recDir35 z (r.record a p)).arg = cis θ := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (recDir35 z (r.record a p))
    have h4 : ‖recDir35 z (r.record a p)‖ = m := by
      rw [h1, norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
    rw [h4] at h3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hm.ne') (h3.trans h1)
  obtain ⟨k, hk⟩ := cis_eq_iff35.1 h2.symm
  refine ⟨k, ?_⟩
  have h5 : cis (-((recDir35 z (r.record a p)).arg + 2*π*k)) * recMap35 z (r.record a p) = c := by
    rw [← hk, recMap_eq35 hr.fine.1 a p hz, ← hT0]
    unfold mob35
    rw [← mul_assoc, ← cis_add35, neg_add_cancel, mul_zero, add_zero, zero_add, div_one,
      show cis 0 = 1 by simp [cis], one_mul]
  unfold recAut35
  refine Prod.ext hk.symm (Subtype.ext ?_)
  rw [dite_eq_left (by rw [h5]; exact hc)]
  exact h5

end IGBlueprint.Lib.N35_3
