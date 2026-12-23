import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_3FinGreen
import IGBlueprint.Lib.N30_2AnnulusEnergy
import IGBlueprint.Lib.N30_2AnnulusSequence
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 26.3: capacity diverges at a thick boundary

* `log_le_capacity`: a compact set and the complement of the window both meeting all circles
  between two radii force a logarithmic lower bound on the capacity.
* `divergent_of_thick`: connected compacta from a base point whose tips leave every compact subset
  of a window with thick boundary have divergent capacity.
* `thick_of_sc`: a simply connected proper window has thick boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint LQGMetric QuantumZipper LQGMetric.MarkovZB
open IGBlueprint.Lib.N30_2AnnulusEnergy (annulus_lintegral_le lintegral_polar_radius)

variable {U : Window}

/-- the logarithmic weight of an annulus -/
theorem annulus_weight (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ w in {w : ℂ | ‖w - c‖ ∈ Ioo a b}, ENNReal.ofReal (1 / ‖w - c‖ ^ 2) =
      ENNReal.ofReal (2 * π * Real.log (b / a)) := by
  have hD : MeasurableSet {w : ℂ | ‖w - c‖ ∈ Ioo a b} :=
    (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
  have hF : Measurable fun w : ℂ => ENNReal.ofReal (1 / ‖w - c‖ ^ 2) := by fun_prop
  rw [← lintegral_indicator hD, lintegral_polar_radius c (hF.indicator hD)]
  have e : ∀ r ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
      ({w : ℂ | ‖w - c‖ ∈ Ioo a b}.indicator (fun w => ENNReal.ofReal (1 / ‖w - c‖ ^ 2))
        (circleMap c r θ))) =
      (Ioo a b).indicator (fun r => ENNReal.ofReal (2 * π * r⁻¹)) r := fun r hr => by
    have hr0 : 0 < r := hr
    have hn : ∀ θ, ‖circleMap c r θ - c‖ = r := fun θ => by simp [abs_of_pos hr0]
    by_cases h : r ∈ Ioo a b
    · rw [indicator_of_mem h]
      have e1 : ∀ θ, {w : ℂ | ‖w - c‖ ∈ Ioo a b}.indicator
          (fun w => ENNReal.ofReal (1 / ‖w - c‖ ^ 2)) (circleMap c r θ) =
          ENNReal.ofReal (1 / r ^ 2) := fun θ => by
        have hmem : circleMap c r θ ∈ {w : ℂ | ‖w - c‖ ∈ Ioo a b} := by
          show ‖circleMap c r θ - c‖ ∈ Ioo a b
          rwa [hn]
        rw [indicator_of_mem hmem, hn]
      simp only [e1]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    · rw [indicator_of_notMem h]
      have e1 : ∀ θ, {w : ℂ | ‖w - c‖ ∈ Ioo a b}.indicator
          (fun w => ENNReal.ofReal (1 / ‖w - c‖ ^ 2)) (circleMap c r θ) = 0 := fun θ =>
        indicator_of_notMem (show circleMap c r θ ∉ {w : ℂ | ‖w - c‖ ∈ Ioo a b} by
          show ¬ ‖circleMap c r θ - c‖ ∈ Ioo a b
          rwa [hn]) _
      simp only [e1, mul_zero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    show Ioo a b ∩ Ioi 0 = Ioo a b from inter_eq_left.2 fun x hx => ha.trans hx.1]
  have hi : IntegrableOn (fun r : ℝ => 2 * π * r⁻¹) (Ioo a b) := by
    refine ((continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ?_)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (ha.trans_le hx.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
    (ae_of_all _ fun x hx => by
      have : 0 < x := ha.trans hx.1
      show 0 ≤ 2 * π * x⁻¹
      positivity)), integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- the energy as an integral over the plane -/
theorem lintegral_grad {g : ℂ → ℝ} (hz : g ∈ zeroSpace (U : Set ℂ)) :
    ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) = ENNReal.ofReal (2 * π * energy (points U) g) := by
  have hE : energy (points U) g = gradEnergy g := N22_1Fin.en_eq_grad hz
  have hc : HasCompactSupport fun w => ‖fderiv ℝ g w‖ ^ 2 :=
    (hz.2.1.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have hcont : Continuous fun w => ‖fderiv ℝ g w‖ ^ 2 :=
    ((hz.1.continuous_fderiv (by simp)).norm.pow 2)
  rw [hE, gradEnergy, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrable_of_hasCompactSupport hc)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

/-- **A logarithmic lower bound.** -/
theorem log_le_capacity {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h1 : ∀ r ∈ Ioo a b, ∃ w ∈ sphere c r, w ∈ K)
    (h2 : ∀ r ∈ Ioo a b, ∃ w ∈ sphere c r, w ∉ points U) :
    Real.log (b / a) ≤ 16 * π ^ 2 * capacity U K := by
  have key : ∀ g, plateau K U g 1 → Real.log (b / a) / (16 * π ^ 2) ≤ energy (points U) g :=
      fun g hg => by
    have hz := N26_1Fin.zs_plateau hg
    obtain ⟨hs, hc, hU, V, -, hKV, hV⟩ := hg
    have hs1 : ContDiff ℝ 1 g := hz.1.of_le (by simp)
    have hs2 : ContDiff ℝ 1 fun w => 1 - g w := contDiff_const.sub hs1
    have b1 := annulus_lintegral_le hs1 (z := c) ha (b := b) fun r hr => by
      obtain ⟨w, hw, hwU⟩ := h2 r hr
      exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun h => hwU (hU h)⟩
    have b2 := annulus_lintegral_le hs2 (z := c) ha (b := b) fun r hr => by
      obtain ⟨w, hw, hwK⟩ := h1 r hr
      exact ⟨w, hw, by rw [hV (hKV hwK), sub_self]⟩
    have e2 : ∀ w, ‖fderiv ℝ (fun w => 1 - g w) w‖ = ‖fderiv ℝ g w‖ := fun w => by
      rw [fderiv_const_sub, norm_neg]
    simp only [e2] at b2
    have hIE := lintegral_grad hz
    set I := ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) with hI
    have hm : Measurable fun w : ℂ => ENNReal.ofReal (g w ^ 2 / ‖w - c‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hs1.continuous.pow 2).measurable.div (by fun_prop))
    have b3 : ∫⁻ w in {w : ℂ | ‖w - c‖ ∈ Ioo a b}, ENNReal.ofReal (1 / ‖w - c‖ ^ 2) ≤
        2 * (ENNReal.ofReal ((2 * π) ^ 2) * I + ENNReal.ofReal ((2 * π) ^ 2) * I) := by
      refine le_trans ?_ (mul_le_mul_right (add_le_add b1 b2) 2)
      rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun w => ?_
      show _ ≤ 2 * (ENNReal.ofReal _ + ENNReal.ofReal _)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2 * g w - 1)]) (sq_nonneg _)
    have hE0 : 0 ≤ energy (points U) g := N22_1Fin.en_nonneg U g
    rw [annulus_weight c ha hab, hIE, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at b3
    rw [div_le_iff₀ (by positivity)]
    have hπ := Real.pi_pos
    have : 2 * π * Real.log (b / a) ≤ 2 * π * (energy (points U) g * (16 * π ^ 2)) := by
      refine b3.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hne : {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}.Nonempty := by
    obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hK hKU
    exact ⟨_, g, hg, rfl⟩
  have : Real.log (b / a) / (16 * π ^ 2) ≤ capacity U K :=
    le_csInf hne fun _ ⟨g, hg, he⟩ => he ▸ key g hg
  rw [div_le_iff₀ (by positivity)] at this
  exact this.trans_eq (mul_comm _ _)

/-- **A connected set of the sphere crosses circles.** -/
theorem sphere_meets {A : Set Sph} (hA : IsPreconnected A) {c y : ℂ} {r : ℝ} (hy : pt y ∈ A)
    (hyr : ‖y - c‖ < r) {q : Sph} (hq : q ∈ A) (hqr : q ∉ pt '' closedBall c r) :
    ∃ w ∈ sphere c r, pt w ∈ A := by
  by_contra hno
  push Not at hno
  have ho1 : IsOpen (pt '' ball c r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have ho2 : IsOpen (pt '' closedBall c r)ᶜ :=
    ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hcov : A ⊆ pt '' ball c r ∪ (pt '' closedBall c r)ᶜ := fun x hx => by
    by_cases h : x ∈ pt '' closedBall c r
    · obtain ⟨w, hw, rfl⟩ := h
      refine Or.inl ⟨w, ?_, rfl⟩
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact h
      · exact absurd hx (hno w h)
    · exact Or.inr h
  obtain ⟨x, -, ⟨w, hw, rfl⟩, hx⟩ := hA _ _ ho1 ho2 hcov
    ⟨_, hy, y, by rwa [mem_ball, dist_eq_norm], rfl⟩ ⟨q, hq, hqr⟩
  exact hx ⟨w, ball_subset_closedBall hw, rfl⟩

theorem pt_mem_image {w : ℂ} {S : Set ℂ} : pt w ∈ pt '' S ↔ w ∈ S :=
  ⟨fun ⟨_, hv, he⟩ => OnePoint.coe_injective he ▸ hv, fun h => ⟨w, h, rfl⟩⟩

theorem pole_notMem_image (S : Set ℂ) : pole ∉ pt '' S := fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he

/-- **Divergence at a thick boundary.** -/
theorem divergent_of_thick (hU : thickBoundary U) {K : ℕ → Set ℂ} {W : ℕ → Set ℂ} {x₀ : ℂ}
    (hx₀ : x₀ ∈ points U) (hW : ∀ n, IsOpen (W n)) (hWm : Monotone W)
    (hWU : points U ⊆ ⋃ n, W n) (hK : ∀ n, IsCompact (K n)) (hKc : ∀ n, IsPreconnected (K n))
    (hK0 : ∀ n, x₀ ∈ K n) (hKU : ∀ n, K n ⊆ points U) (hy : ∀ n, ∃ y ∈ K n, y ∉ W n) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  choose y hyK hyW using hy
  rw [Filter.tendsto_atTop]
  intro B
  by_contra hB
  have hfr : ∃ᶠ n in atTop, capacity U (K n) < B := by
    simpa only [Filter.Frequently, not_lt] using hB
  set F := atTop ⊓ 𝓟 {n | capacity U (K n) < B} with hF
  have : NeBot F := by rwa [hF, ← frequently_mem_iff_neBot]
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map (fun n => pt (y n)) F)
  have hfreq : ∀ O ∈ 𝓝 p, ∀ N, ∃ n ≥ N, capacity U (K n) < B ∧ pt (y n) ∈ O := fun O hO N => by
    have h1 : ∃ᶠ n in F, pt (y n) ∈ O := mapClusterPt_iff_frequently.1 hp O hO
    have h2 : ∀ᶠ n in F, N ≤ n ∧ capacity U (K n) < B :=
      (eventually_ge_atTop N).filter_mono inf_le_left |>.and
        (eventually_inf_principal.2 (Eventually.of_forall fun _ h => h))
    obtain ⟨n, h3, h4⟩ := (h1.and_eventually h2).exists
    exact ⟨n, h4.1, h4.2, h3⟩
  -- the cluster point is outside the window
  have hpU : p ∈ (onSphere U)ᶜ := by
    rintro ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hWU hw)
    obtain ⟨n, hn, -, v, hv, he⟩ := hfreq _
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ (hW m)).mem_nhds ⟨w, hm, rfl⟩) m
    exact hyW n (hWm hn (OnePoint.coe_injective he ▸ hv))
  obtain ⟨q, hq, hqp⟩ := (hU _ ⟨p, hpU, rfl⟩).exists_ne p
  set A := connectedComponentIn (onSphere U)ᶜ p with hAdef
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hpA : p ∈ A := mem_connectedComponentIn hpU
  have hAU : ∀ w, pt w ∈ A → w ∉ points U := fun w hw hwU =>
    connectedComponentIn_subset _ _ hw ⟨w, hwU, rfl⟩
  have hKmeet : ∀ n (c : ℂ) (r : ℝ), (‖x₀ - c‖ < r ∧ r < ‖y n - c‖ ∨ ‖y n - c‖ < r ∧ r < ‖x₀ - c‖) →
      ∃ w ∈ sphere c r, w ∈ K n := fun n c r h => by
    have hc : IsPreconnected (pt '' K n) := (hKc n).image _ OnePoint.continuous_coe.continuousOn
    have hout : ∀ v : ℂ, r < ‖v - c‖ → pt v ∉ pt '' closedBall c r := fun v hv h => by
      rw [pt_mem_image, mem_closedBall, dist_eq_norm] at h
      exact absurd h (not_le.2 hv)
    obtain ⟨w, hw, hwK⟩ : ∃ w ∈ sphere c r, pt w ∈ pt '' K n := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact sphere_meets hc ⟨_, hK0 n, rfl⟩ h1 ⟨_, hyK n, rfl⟩ (hout _ h2)
      · exact sphere_meets hc ⟨_, hyK n, rfl⟩ h1 ⟨_, hK0 n, rfl⟩ (hout _ h2)
    exact ⟨w, hw, pt_mem_image.1 hwK⟩
  set L := 16 * π ^ 2 * B with hL
  have hfin : ∀ n, capacity U (K n) < B → ∀ (c : ℂ) (a b : ℝ), 0 < a → a * Real.exp L ≤ b →
      0 ≤ L → (∀ r ∈ Ioo a b, ∃ w ∈ sphere c r, w ∈ K n) →
      (∀ r ∈ Ioo a b, ∃ w ∈ sphere c r, w ∉ points U) → False :=
      fun n hn c a b ha hab hL0 h1 h2 => by
    have hab' : a ≤ b := (le_mul_of_one_le_right ha.le (Real.one_le_exp hL0)).trans hab
    have h3 := log_le_capacity (hK n) (hKU n) ha hab' h1 h2
    have h4 : L ≤ Real.log (b / a) := by
      rw [Real.le_log_iff_exp_le (by have := ha.trans_le hab'; positivity), le_div_iff₀ ha]
      linarith
    have h5 : 16 * π ^ 2 * capacity U (K n) < L :=
      mul_lt_mul_of_pos_left hn (by positivity)
    linarith
  have hL0 : 0 ≤ L := by
    obtain ⟨n, -, hn, -⟩ := hfreq univ univ_mem 0
    have := (N26_1Fin.capacity_nonneg (U := U) (K := K n)).trans hn.le
    positivity
  induction p using OnePoint.rec with
  | infty =>
    -- circles around the base point
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, pt u = q := by
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hqp
      | coe u => exact ⟨u, rfl⟩
    set a := ‖u - x₀‖ + 1 with ha
    have ha0 : 0 < a := by positivity
    have hO : (pt '' closedBall x₀ (a * Real.exp L))ᶜ ∈ 𝓝 (pole : Sph) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
        (pole_notMem_image _)
    obtain ⟨n, -, hn, hyn⟩ := hfreq _ hO 0
    have hyn' : a * Real.exp L < ‖y n - x₀‖ := by
      by_contra h
      exact hyn ⟨y n, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h, rfl⟩
    refine hfin n hn x₀ a _ ha0 hyn'.le hL0 (fun r hr => hKmeet n x₀ r (Or.inl ⟨?_, hr.2⟩))
      fun r hr => ?_
    · rw [sub_self, norm_zero]; exact ha0.trans hr.1
    · obtain ⟨w, hw, hwA⟩ := sphere_meets hAc (r := r) hq (by linarith [hr.1]) hpA
        (pole_notMem_image _)
      exact ⟨w, hw, hAU w hwA⟩
  | coe v =>
    have hv : pt v ∈ A := hpA
    have hvx : v ≠ x₀ := fun h => hAU v hv (h ▸ hx₀)
    have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ‖x₀ - v‖ ∧ ∀ r < ρ, q ∉ pt '' closedBall v r := by
      have h0 : 0 < ‖x₀ - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvx.symm)
      induction q using OnePoint.rec with
      | infty => exact ⟨_, h0, le_rfl, fun r _ => pole_notMem_image _⟩
      | coe u =>
        have hu : u ≠ v := fun h => hqp (by rw [h])
        refine ⟨min ‖x₀ - v‖ ‖u - v‖, lt_min h0 (norm_pos_iff.2 (sub_ne_zero.2 hu)),
          min_le_left _ _, fun r hr h => ?_⟩
        have h' : u ∈ closedBall v r := pt_mem_image.1 h
        rw [mem_closedBall, dist_eq_norm] at h'
        exact absurd (hr.trans_le (min_le_right _ _)) (not_lt.2 h')
    obtain ⟨ρ, hρ0, hρx, hρq⟩ := hρ
    set a := ρ * Real.exp (-L) with ha
    have ha0 : 0 < a := by positivity
    obtain ⟨n, -, hn, hyn⟩ := hfreq _ ((OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_ball (x := v) (ε := a))).mem_nhds ⟨v, mem_ball_self ha0, rfl⟩) 0
    have hyn' : ‖y n - v‖ < a := by
      have := (pt_mem_image (S := ball v a)).1 hyn
      rwa [mem_ball, dist_eq_norm] at this
    refine hfin n hn v a ρ ha0 ?_ hL0 (fun r hr => hKmeet n v r (Or.inr ⟨hyn'.trans hr.1,
      hr.2.trans_le hρx⟩)) fun r hr => ?_
    · rw [ha, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · obtain ⟨w, hw, hwA⟩ := sphere_meets hAc (r := r) hv
        (by rw [sub_self, norm_zero]; exact ha0.trans hr.1) hq (hρq r hr.2)
      exact ⟨w, hw, hAU w hwA⟩

end IGBlueprint.Lib.N26_3Fin
