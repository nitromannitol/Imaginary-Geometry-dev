import IGBlueprint.Lib.N71_2FinRde
import IGBlueprint.Lib.N71_2FinCho
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N49_2FinSml
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 71.2: the clock of an interior target

`rad_par`: the path to the interior target `u` with null tips has the clock of its radial time: the logarithm of the
inverse conformal radius of the cut with the survivor of the time `S` is `S - log (2 Im u)`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv usr)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N49_1Fin (Cr Ur)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem diskToHalf_pt one_sub_ne)

local notation "I" => unitInterval

/-- The logarithm of the inverse conformal radius, seen from the interior point `u`. -/
def confV (u : Sph) (A : Curve) : ℝ :=
  -Real.log (Classical.epsilon fun r => InteractingSLE.IsConformalRadius (pt ⁻¹' A.survivor half u 1) (value u) r)

variable {u : ℂ} {r : Radial}

theorem dh_hasDeriv (z : ℂ) (hz : z ∈ D) : HasDerivAt (dh u) ((-star u * (1 - z) - (u - z * star u) * (-1)) / (1 - z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => u - z * star u) (-star u) z := by
    simpa using ((hasDerivAt_id z).mul_const (star u)).const_sub u
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  exact h1.div h2 (one_sub_ne hz)

/-- **The conformal radius of the domain of the radial time.** -/
theorem radius_ur (h : Whole r) (hu : u ∈ H) (t : ℝ≥0) :
    InteractingSLE.IsConformalRadius (pt ⁻¹' Ur u r t) u (2 * u.im * Real.exp (-(t : ℝ))) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h.gen t
  have hzD : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hsub : r.dom t ⊆ D := fun z hz => by
    rw [show r.dom t = _ from (h.gen t).2.2.2.2.2] at hz
    exact (connectedComponentIn_subset _ _ hz).1
  have hmaps : MapsTo (radialInv r.W t) D D := fun z hz => hsub (h3.mapsTo hz)
  have hzd : (0 : ℂ) ∈ radialDomain r.W t := N49_1Fin.zero_dom h t
  have h0 : radialInv r.W t 0 = 0 := by
    have h6 := h4.2 hzd
    rwa [RadGen.radialMap_zero (RadSew.contW h.cont t)] at h6
  have hd1 : DifferentiableAt ℂ (radialInv r.W t) 0 := (h2 0 hzD).differentiableAt (Metric.isOpen_ball.mem_nhds hzD)
  have hd2 : DifferentiableAt ℂ (radialMap r.W t) 0 := by
    by_contra hn
    rw [deriv_zero_of_not_differentiableAt hn] at h5
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' h5.symm
  have hinv : deriv (radialInv r.W t) 0 * (Real.exp t : ℂ) = 1 := by
    have h6 : (fun z => radialInv r.W t (radialMap r.W t z)) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem ((RadGen.isOpen_radialDomain (RadSew.contW h.cont t)).mem_nhds hzd) fun z hz => h4.2 hz
    have h7 : HasDerivAt (fun z => radialInv r.W t (radialMap r.W t z)) (deriv (radialInv r.W t) 0 * deriv (radialMap r.W t) 0) 0 := by
      have h8 : HasDerivAt (radialInv r.W t) (deriv (radialInv r.W t) 0) (radialMap r.W t 0) := by
        rw [RadGen.radialMap_zero (RadSew.contW h.cont t)]; exact hd1.hasDerivAt
      exact h8.comp 0 hd2.hasDerivAt
    rw [← h5]
    exact h7.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h6)
  refine ⟨dh u ∘ radialInv r.W t, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.comp (t := D) (fun z hz => (dh_hasDeriv z hz).differentiableAt.differentiableWithinAt) h2 hmaps
  · refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, ?_⟩
    · refine ⟨pt (radialInv r.W t z), ⟨_, h3.mapsTo hz, rfl⟩, ?_⟩
      exact diskToHalf_pt fun e => one_sub_ne (hmaps hz) (by rw [e, sub_self])
    · refine h3.injOn hz hw ?_
      refine OnePoint.coe_injective (N36_2Fin.inj_toHalf hu ?_)
      have e1 := diskToHalf_pt (u := u) (z := radialInv r.W t z) fun e => one_sub_ne (hmaps hz) (by rw [e, sub_self])
      have e2 := diskToHalf_pt (u := u) (z := radialInv r.W t w) fun e => one_sub_ne (hmaps hw) (by rw [e, sub_self])
      exact e1.trans ((congrArg pt e).trans e2.symm)
    · rintro w ⟨_, ⟨x, hx, rfl⟩, e⟩
      obtain ⟨z, hz, rfl⟩ := h3.surjOn hx
      refine ⟨z, hz, OnePoint.coe_injective ?_⟩
      exact (diskToHalf_pt fun e => one_sub_ne (hmaps hz) (by rw [e, sub_self])).symm.trans e
  · show dh u (radialInv r.W t 0) = u
    rw [h0]; unfold dh; simp
  · have h8 := (h0 ▸ dh_hasDeriv (u := u) 0 hzD : HasDerivAt (dh u) _ (radialInv r.W t 0)).comp 0 hd1.hasDerivAt
    rw [h8.deriv, norm_mul]
    have h9 : ‖deriv (radialInv r.W t) 0‖ = Real.exp (-(t : ℝ)) := by
      have := congrArg norm hinv
      rw [norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left this
    rw [h9, h0]
    congr 1
    have hp : (0 : ℝ) < u.im := hu
    have h10 : (-star u * (1 - 0) - (u - 0 * star u) * (-1)) / (1 - 0) ^ 2 = ((2 * u.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [h10, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem surv_one (B : Curve) (x : Sph) : B.survivor half x 1 = Sv B.trace x := by
  unfold Curve.survivor
  rw [N15_1.trace_part B le_rfl zero_le_one le_rfl]; rfl

theorem confV_eq (h : Whole r) (hu : u ∈ H) (t : ℝ≥0) {B : Curve} (hB : Sv B.trace (pt u) = Ur u r t) :
    confV (pt u) B = t + -Real.log (2 * u.im) := by
  have h1 := radius_ur h hu t
  have h2 : Classical.epsilon (fun s => InteractingSLE.IsConformalRadius (pt ⁻¹' Ur u r t) u s) = 2 * u.im * Real.exp (-(t : ℝ)) :=
    InteractingSLE.Certify2426.isConformalRadius_unique (Classical.epsilon_spec (p := fun s => InteractingSLE.IsConformalRadius (pt ⁻¹' Ur u r t) u s) ⟨_, h1⟩) h1
  have hp : (0 : ℝ) < 2 * u.im := by have : (0 : ℝ) < u.im := hu; linarith
  unfold confV
  rw [surv_one, hB]
  show -Real.log (Classical.epsilon (fun s => InteractingSLE.IsConformalRadius (pt ⁻¹' Ur u r t) u s)) = _
  rw [h2, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- An initial part with interior points at a dense set of times. -/
theorem nc_part {X : Curve} (h0 : X.start = pt 0) (hX : X.trace ⊆ closure half) {c : ℝ} (hc : c ∈ I)
    (hd : ∀ a b, 0 ≤ a → a < b → b ≤ c → ∃ t ∈ Icc a b, X.run t ∈ half) : Nc (X.part 0 c) := by
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact (nc_zero h0).1
  have hst : (X.part 0 c).start = pt 0 := by
    show (X.part 0 c).run 0 = _
    rw [N48_3Fin.part_run X hc ⟨le_rfl, zero_le_one⟩, mul_zero]; exact h0
  refine ⟨hst, ?_, .inr fun s hs => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  · rw [N15_1.trace_part X le_rfl hc.1 hc.2]
    rintro _ ⟨t, ht, rfl⟩; exact hX ⟨t, ⟨ht.1, ht.2.trans hc.2⟩, rfl⟩
  · obtain ⟨a, b, ha, hb, hab, h3⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ t ∈ Icc a b, dist s t < ε := by
      rcases le_or_gt s (1/2) with h4 | h4
      · refine ⟨s, min (s + ε / 2) 1, hs.1, min_le_right _ _, lt_min (by linarith) (by linarith), fun t ht => ?_⟩
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2.trans (min_le_left _ _)]
      · refine ⟨max (s - ε / 2) 0, s, le_max_right _ _, hs.2, max_lt (by linarith) (by linarith), fun t ht => ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.2)]
        linarith [(le_max_left _ _).trans ht.1]
    obtain ⟨t, ht, hh⟩ := hd (c * a) (c * b) (mul_nonneg hc.1 ha) (mul_lt_mul_of_pos_left hab hc0) (by nlinarith)
    have h5 : t / c ∈ Icc a b := ⟨(le_div_iff₀ hc0).2 (by linarith [ht.1]), (div_le_iff₀ hc0).2 (by linarith [ht.2])⟩
    have h6 : t / c ∈ I := ⟨ha.trans h5.1, h5.2.trans hb⟩
    refine ⟨t / c, ⟨h6, ?_⟩, h3 _ h5⟩
    rw [N48_3Fin.part_run X hc h6, mul_div_cancel₀ _ hc0.ne']; exact hh

/-- **The clock of the path to an interior target.** -/
theorem rad_par (h : Whole r) (ht : RTips r) (hu : u ∈ H) (hW : r.W 0 = 2 * u.arg) :
    ∃ τ, Par (confV (pt u)) (pt u) (r.path.map (diskToHalf u)) τ (-Real.log (2 * u.im)) := by
  have hT := N59_2Fin.continuous_diskToHalf u hu
  set X := r.path.map (diskToHalf u) with hXd
  obtain ⟨φ, hφ⟩ := clocked_fun h.cont_path
  rw [← path_def] at hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Clocked X (diskToHalf u ∘ r.path.run) ψ :=
    clocked_fun (hT.comp (N17_2Window.continuous_run _)).continuousOn
  have hI : ∀ S : ℝ≥0, usr S ∈ I ∧ usr S < 1 := fun S => N36_2Fin.usr_mem S.coe_nonneg
  have hpF : ∀ S : ℝ≥0, pathF r (usr S) = pt (r.tip S) := fun S => by
    unfold pathF
    rw [ite_eq_left (hI S).2, N36_2Fin.usr_inv S.coe_nonneg, Real.toNNReal_coe]
  have hrun : ∀ S : ℝ≥0, X.run (ψ (φ (usr S))) = diskToHalf u (pt (r.tip S)) := fun S => by
    rw [hψ.run _ (hφ.maps (hI S).1)]
    show diskToHalf u (r.path.run (φ (usr S))) = _
    rw [hφ.run _ (hI S).1, hpF]
  have hmem : ∀ S : ℝ≥0, ψ (φ (usr S)) ∈ I := fun S => hψ.maps (hφ.maps (hI S).1)
  have hmono : ∀ {S S' : ℝ≥0}, S ≤ S' → ψ (φ (usr S)) ≤ ψ (φ (usr S')) := fun {S S'} hS =>
    hψ.mono (hφ.maps (hI _).1) (hφ.maps (hI _).1) (hφ.mono (hI _).1 (hI _).1 (N53_2Fin.usr_le hS))
  have hone : ψ (φ 1) = 1 := by rw [N33_1FinHo.clock_one hφ, N33_1FinHo.clock_one hψ]
  have hXu : X.run 1 = pt u := by
    rw [← hone, hψ.run _ (hφ.maps ⟨zero_le_one, le_rfl⟩)]
    show diskToHalf u (r.path.run (φ 1)) = _
    rw [hφ.run _ ⟨zero_le_one, le_rfl⟩]
    unfold pathF
    rw [ite_eq_right (lt_irrefl _), N49_1Fin.toHalf_zero]
  have hpast : ∀ S : ℝ≥0, Past X (ψ (φ (usr S))) = Cr u r S := fun S => by
    rw [N49_1Fin.past_clk hψ (hφ.maps (hI S).1), image_comp]
    have h1 : r.path.run '' Icc 0 (φ (usr S)) = pathF r '' Icc 0 (usr S) := N49_1Fin.past_clk hφ (hI S).1
    rw [h1, N49_1Fin.pathF_image r ⟨(hI S).1.1, (hI S).2⟩, N36_2Fin.usr_inv S.coe_nonneg, Real.toNNReal_coe]; rfl
  have hnot : ∀ S : ℝ≥0, pt u ∉ Past X (ψ (φ (usr S))) := fun S => by
    rw [hpast]
    intro h1
    have h2 := (N49_1Fin.sv_cr h hu S).2.1
    rw [N36_2Fin.sv_empty h1] at h2
    exact (N49_1Fin.sv_cr h hu S).1.nonempty.ne_empty h2.symm
  have hlt : ∀ S : ℝ≥0, ψ (φ (usr S)) < 1 := fun S => lt_of_le_of_ne (hmem S).2 fun e =>
    hnot S ⟨1, ⟨zero_le_one, e.ge⟩, hXu⟩
  have h00 : ψ (φ (usr ((0 : ℝ≥0) : ℝ))) = 0 := by
    rw [show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr], N36_2Fin.Phy.clock_zero hφ, N36_2Fin.Phy.clock_zero hψ]
  have hst : X.start = pt 0 := by
    show X.run 0 = _
    rw [← h00, hrun, show r.tip 0 = cis (r.W 0) from N23_1.radialTip_at_zero (h.gen 0), hW]
    exact N49_2Fin.dth_start hu
  have hcl : X.trace ⊆ closure half := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hψ.surj ht
    obtain ⟨y, hy, rfl⟩ := hφ.surj hx
    rcases hy.2.lt_or_eq with h1 | h1
    · obtain ⟨S, rfl⟩ := N53_2Fin.usr_surj hy h1
      rw [hrun]
      refine N47_2Fin.dth_mem hu ?_
      have := RadSew.tip_mem_closure h.cont (h.gen S)
      rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero] at this
      exact mem_closedBall_zero_iff.1 this
    · rw [h1, hone, hXu]; exact N49_1Fin.mem_chalf hu
  have hsur : ∀ t ∈ Ico (0 : ℝ) 1, ∃ S : ℝ≥0, ψ (φ (usr S)) = t := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := hψ.surj (Ico_subset_Icc_self ht)
    obtain ⟨y, hy, rfl⟩ := hφ.surj hx
    rcases hy.2.lt_or_eq with h1 | h1
    · obtain ⟨S, rfl⟩ := N53_2Fin.usr_surj hy h1; exact ⟨S, rfl⟩
    · rw [h1, hone] at ht; exact absurd ht.2 (lt_irrefl _)
  obtain ⟨N, Z, hN, hZD, hZ, hNZ⟩ := ht
  have hdh : ∀ z ∈ D, diskToHalf u (pt z) = pt (dh u z) := fun z hz =>
    diskToHalf_pt fun e => one_sub_ne hz (by rw [e, sub_self])
  have hdens : ∀ a b, 0 ≤ a → a < b → b < 1 → ∃ t ∈ Icc a b, X.run t ∈ half := fun a b ha hab hb => by
    obtain ⟨S, hS⟩ := hsur a ⟨ha, hab.trans hb⟩
    obtain ⟨S', hS'⟩ := hsur b ⟨ha.trans hab.le, hb⟩
    have hSS : S < S' := by
      by_contra hn
      have := hmono (not_lt.1 hn)
      rw [hS, hS'] at this; exact absurd hab (not_lt.2 this)
    obtain ⟨x, hx, hxN⟩ : ∃ x ∈ Icc (S : ℝ) S', x ∉ N := by
      by_contra hn
      push Not at hn
      have h1 := measure_mono_null (show Icc (S : ℝ) S' ⊆ N from hn) hN
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
      have h2 : (S : ℝ) < S' := by exact_mod_cast hSS
      linarith
    lift x to ℝ≥0 using S.2.trans hx.1
    refine ⟨ψ (φ (usr x)), ⟨hS ▸ hmono (by exact_mod_cast hx.1), hS' ▸ hmono (by exact_mod_cast hx.2)⟩, ?_⟩
    have h3 := hZD (hNZ x hxN)
    rw [hrun, hdh _ h3]
    exact ⟨_, dh_mem hu h3, rfl⟩
  refine ⟨fun s => ψ (φ (usr s)), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact hmono (S := ⟨s, hs⟩) (S' := ⟨t, ht⟩) hst
  · refine subset_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨(hmem ⟨s, hs⟩).1, hlt ⟨s, hs⟩⟩
    · obtain ⟨S, hS⟩ := hsur t ht; exact ⟨S, S.2, hS⟩
  · refine ⟨N, dh u '' Z, hN, ?_, null_image_disk (fun z hz => (dh_hasDeriv z hz).differentiableAt.differentiableWithinAt) hZD hZ,
      fun s hs hsN => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact dh_mem hu (hZD hz)
    · have h3 := hNZ ⟨s, hs⟩ hsN
      exact ⟨_, ⟨_, h3, rfl⟩, ((hrun ⟨s, hs⟩).trans (hdh _ (hZD h3))).symm⟩
  · intro s hs B _ _ hsv
    lift s to ℝ≥0 using hs
    refine confV_eq h hu s (hsv.trans ?_)
    show Sv (Past X (ψ (φ (usr s)))) (pt u) = _
    rw [hpast]; exact (N49_1Fin.sv_cr h hu _).2.1
  · intro s hs
    lift s to ℝ≥0 using hs
    have e : (X.part 0 (ψ (φ (usr s)))).trace = Past X (ψ (φ (usr s))) :=
      N15_1.trace_part _ le_rfl (hmem s).1 (hmem s).2
    refine ⟨X.part 0 (ψ (φ (usr s))), nc_part hst hcl (hmem s) fun a b ha hab hb =>
      hdens a b ha hab (hb.trans_lt (hlt s)), ?_, by rw [e]⟩
    rw [e]; exact hnot s

end IGBlueprint.Lib.N71_2Fin
