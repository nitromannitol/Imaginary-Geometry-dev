import MoT.S03A3A
import MoT.S03A3Def

/-!
# A3, part B: the smoothed field tends to the field; comparison of two scales
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace IGBlueprint
open Metric (closedBall mem_closedBall ball infDist)
open LQGMetric LQGMetric.MarkovWeyl3 LQGMetric.MarkovWeyl2 LQGMetric.MarkovWeyl
open scoped Distributions Convolution

namespace MoT.S03A3

variable {U : Window}

theorem compl_nonempty (hU : Bornology.IsBounded (points U)) : ((points U)ᶜ).Nonempty := by
  rw [nonempty_compl]
  intro h
  rw [h] at hU
  exact NormedSpace.unbounded_univ ℝ ℂ hU

theorem le_infDist_of (hU : Bornology.IsBounded (points U)) {y : ℂ} {d : ℝ}
    (h : ∀ x, dist y x < d → x ∈ points U) : d ≤ infDist y (points U)ᶜ :=
  (Metric.le_infDist (compl_nonempty hU)).2 fun x hx => not_lt.1 fun h' => hx (h x h')

/-- The smoothed fields tend to the field. -/
theorem sm_lim (hU : Bornology.IsBounded (points U)) (T : Fld U) (ψ : Test U) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s ≤ s₀ →
      |(∫ y, ψ y * T (sm hU hs y)) - T ψ| ≤ η := by
  set Kφ := tsupport (ψ : ℂ → ℝ) with hKφ
  have hKc : IsCompact Kφ := ψ.hasCompactSupport
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open U.isOpen ψ.tsupport_subset
  let K' : Compacts ℂ := ⟨Metric.cthickening δ Kφ, hKc.cthickening⟩
  have hK'V : (K' : Set ℂ) ⊆ U := hδV
  obtain ⟨R, hR0⟩ := hKc.isBounded.subset_closedBall 0
  have hR : ∀ y, R < ‖y‖ → ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR0 h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hφs : ∀ y, ψ y ≠ 0 → y ∈ Kφ := fun y hy => subset_tsupport _ hy
  let L : 𝓓^{⊤}_{K'}(ℂ, ℝ) →L[ℝ] ℝ := T.comp (TestFunction.ofSupportedInCLM ℝ hK'V)
  have hqK : ∀ t : ℂ, closedBall (projB 0 δ t) R ⊆ (ballK0 (R + δ) : Set ℂ) := fun t =>
    Metric.closedBall_subset_closedBall' (by
      have := norm_projB_sub_le hδ 0 t; rw [sub_zero] at this; rw [dist_zero_right]; linarith)
  have hGs : ∀ t, Function.support (fun x => ψ (x - projB 0 δ t)) ⊆ (K' : Set ℂ) :=
    fun t x hx => Metric.mem_cthickening_of_dist_le x (x - projB 0 δ t) δ Kφ (hφs _ hx) (by
      rw [dist_eq_norm, sub_sub_cancel]
      simpa using norm_projB_sub_le hδ 0 t)
  let G : ℂ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun t => ContDiffMapSupportedIn.of_support_subset
    (ψ.contDiff.comp (contDiff_id.sub contDiff_const)) (hGs t)
  have hGc : Continuous G := continuous_of_congr
    (continuous_transFam ψ.contDiff hR hqK (continuous_projB 0 δ)) fun t x => rfl
  let c : ℂ → ℝ := fun t => L (G t)
  have hc : Continuous c := L.continuous.comp hGc
  have hc0 : c 0 = T ψ := by
    show T (TestFunction.ofSupportedIn hK'V (G 0)) = T ψ
    congr 1
    refine TestFunction.ext fun x => ?_
    show ψ (x - projB 0 δ 0) = ψ x
    rw [projB_eq hδ (by simpa using hδ.le), sub_zero]
  have key : ∀ s (hs : 0 < s), s ≤ δ / 3 → ∫ y, ψ y * T (sm hU hs y) = ∫ t, mol s t * c t := by
    intro s hs hsδ
    obtain ⟨IA, hIA, hLA⟩ := pair_cv hU T ψ.continuous hK'V hR hs (fun y x hy hyx =>
      Metric.mem_cthickening_of_dist_le x y δ Kφ (hφs y hy) (by rw [dist_eq_norm]; linarith))
      fun y hy => cut_one hs ((by linarith : 3 * s ≤ δ).trans (le_infDist_of hU fun x hx =>
        hδV (Metric.mem_cthickening_of_dist_le x y δ Kφ (hφs y hy) (by rw [dist_comm]; exact hx.le))))
    obtain ⟨FB, hFB, IB, hIB, hLB⟩ := exists_conv_pairing_on (K' := K') ψ.contDiff
      (R := s) hR (fun y hy => mol_zero hs hy) (mol_cont s) (fun t x htx => by
        have h1 : ‖t‖ ≤ s := not_lt.1 fun h => left_ne_zero_of_mul htx (mol_zero hs h)
        have h2 := hφs _ (right_ne_zero_of_mul htx)
        exact Metric.mem_cthickening_of_dist_le x (x - t) δ Kφ h2 (by
          rw [dist_eq_norm, sub_sub_cancel]; linarith))
    have hIAB : IA = TestFunction.ofSupportedIn hK'V IB := TestFunction.ext fun x => by
      rw [hIA, cv_apply]
      refine Eq.trans ?_ (hIB x).symm
      have := integral_sub_left_eq_self (fun t => mol s t * ψ (x - t)) (volume : Measure ℂ) x
      simp only [sub_sub_cancel] at this
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have hB : ∀ t, L (FB t) = mol s t * c t := by
      intro t
      by_cases ht : ‖t‖ ≤ s
      · have hp : projB 0 δ t = t := projB_eq hδ (by rw [sub_zero]; linarith)
        have : FB t = mol s t • G t := ContDiffMapSupportedIn.ext fun x => by
          rw [hFB]
          show _ = mol s t * ψ (x - projB 0 δ t)
          rw [hp]
        rw [this, map_smul, smul_eq_mul]
      · have h0 := mol_zero hs (not_le.1 ht)
        have : FB t = 0 := ContDiffMapSupportedIn.ext fun x => by rw [hFB, h0, zero_mul]; rfl
        rw [this, map_zero, h0, zero_mul]
    rw [← hLA, hIAB]
    exact (hLB L).trans (integral_congr_ae (Eventually.of_forall hB))
  obtain ⟨ε₀, hε₀, hcε⟩ := Metric.continuous_iff.mp hc 0 η hη
  refine ⟨min (ε₀ / 2) (δ / 3), lt_min (by positivity) (by positivity), fun s hs hs0 => ?_⟩
  have hsε := hs0.trans (min_le_left _ _)
  rw [key s hs (hs0.trans (min_le_right _ _)), ← hc0]
  have hiρ := mol_int hs
  have hint : Integrable fun t => mol s t * c t :=
    ((mol_cont s).mul hc).integrable_of_hasCompactSupport (mol_supp hs).mul_right
  have e : (∫ t, mol s t * c t) - c 0 = ∫ t, mol s t * (c t - c 0) := by
    simp_rw [mul_sub]
    rw [integral_sub hint (hiρ.mul_const _), integral_mul_const, integral_mol hs, one_mul]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ t, mol s t * (c t - c 0)‖ ≤ ∫ t, mol s t * η := by
        refine norm_integral_le_of_norm_le (hiρ.mul_const _) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mol_nonneg s t)]
        by_cases ht : ‖t‖ ≤ s
        · refine mul_le_mul_of_nonneg_left ?_ (mol_nonneg s t)
          have := hcε t (by rw [dist_zero_right]; linarith)
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact this.le
        · rw [mol_zero hs (not_le.1 ht), zero_mul, zero_mul]
    _ = η := by rw [integral_mul_const, integral_mol hs, one_mul]

/-! ## Bumps -/

section
variable {z : ℂ} {r A : ℝ} {ψ : ℂ → ℝ}

theorem IsBump.nonneg (h : IsBump z r A ψ) : 0 ≤ A := (abs_nonneg _).trans (h.bdd z)

theorem IsBump.compact (h : IsBump z r A ψ) : HasCompactSupport ψ :=
  HasCompactSupport.intro (isCompact_closedBall z r) fun x hx =>
    h.supp x (by simpa [mem_closedBall, dist_eq_norm] using hx)

theorem cv_supp (h : IsBump z r A ψ) {s : ℝ} (hs : 0 < s) {x : ℂ} (hx : r + s < ‖x - z‖) :
    cv ψ s x = 0 := by
  rw [cv_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change ψ y * mol s (x - y) = 0
  by_cases h1 : r < ‖y - z‖
  · rw [h.supp y h1, zero_mul]
  · rw [mol_zero hs, mul_zero]
    have := norm_sub_le_norm_sub_add_norm_sub x y z
    linarith [not_lt.1 h1]

theorem cv_sub_le (h : IsBump z r A ψ) (hr : 0 < r) (hψ : Continuous ψ) {s : ℝ} (hs : 0 < s) (x : ℂ) :
    |ψ x - cv ψ s x| ≤ A * s / r := by
  have h1 : ∫ y, mol s (x - y) = 1 := by
    rw [integral_sub_left_eq_self (mol s) (volume : Measure ℂ) x, integral_mol hs]
  have i1 : Integrable fun y => mol s (x - y) := (mol_int hs).comp_sub_left x
  have i2 : Integrable fun y => ψ y * mol s (x - y) :=
    (hψ.mul ((mol_cont s).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      h.compact.mul_right
  have e : ψ x - cv ψ s x = ∫ y, (ψ x - ψ y) * mol s (x - y) := by
    simp_rw [sub_mul]
    rw [integral_sub (i1.const_mul _) i2, integral_const_mul, h1, mul_one, cv_apply]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ y, (ψ x - ψ y) * mol s (x - y)‖ ≤ ∫ y, A * s / r * mol s (x - y) := by
        refine norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mol_nonneg s _)]
        by_cases hy : ‖x - y‖ ≤ s
        · refine mul_le_mul_of_nonneg_right ((h.lip x y).trans ?_) (mol_nonneg s _)
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left hy (div_nonneg h.nonneg hr.le)
        · rw [mol_zero hs (not_le.1 hy), mul_zero, mul_zero]
    _ = A * s / r := by rw [integral_const_mul, h1, mul_one]

end

/-! ## Two scales -/

theorem X_cont (hU : Bornology.IsBounded (points U)) (T : Fld U) {s : ℝ} (hs : 0 < s) :
    Continuous fun y => T (sm hU hs y) := (map_continuous T).comp (sm_cont hU hs)

/-- `cut = 1` near the bump -/
theorem cut_near (hU : Bornology.IsBounded (points U)) {z : ℂ} {r : ℝ}
    (hb : ball z (2 * r) ⊆ points U) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r / 8) {y : ℂ}
    (hy : ‖y - z‖ ≤ r + r / 8) : cut U s y = 1 := by
  refine cut_one hs ((by linarith : 3 * s ≤ 3 * (r / 8)).trans (le_infDist_of hU fun x hx => hb ?_))
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_comm, dist_eq_norm] at hx
  have := norm_sub_le_norm_sub_add_norm_sub x y z
  linarith

theorem swap (hU : Bornology.IsBounded (points U)) (T : Fld U) {z : ℂ} {r A : ℝ} (_hr : 0 < r)
    (hb : ball z (2 * r) ⊆ points U) {ψ : ℂ → ℝ} (h : IsBump z r A ψ) (hψ : Continuous ψ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsr : s ≤ r / 8) (htr : t ≤ r / 8) :
    ∫ y, cv ψ s y * T (sm hU ht y) = ∫ y, cv ψ t y * T (sm hU hs y) := by
  let K : Compacts ℂ := ⟨closedBall z (r + r / 4), isCompact_closedBall _ _⟩
  have hK : (K : Set ℂ) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hb
  have key : ∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t), s ≤ r / 8 → t ≤ r / 8 →
      ∃ I : Test U, (∀ x, I x = cv (cv ψ s) t x) ∧ T I = ∫ y, cv ψ s y * T (sm hU ht y) := by
    intro s t hs ht hsr htr
    have h0 : ∀ y, cv ψ s y ≠ 0 → ‖y - z‖ ≤ r + r / 8 := fun y hy =>
      (not_lt.1 fun h' => hy (cv_supp h hs h')).trans (by linarith)
    refine pair_cv hU T (cv_cont hψ hs) hK (R := ‖z‖ + (r + r / 8)) (fun y hy => ?_) ht
      (fun y x hy hyx => ?_) fun y hy => cut_near hU hb ht htr (h0 y hy)
    · by_contra h1
      have := norm_le_norm_add_norm_sub' y z
      linarith [h0 y h1]
    · have := norm_sub_le_norm_sub_add_norm_sub x y z
      change x ∈ closedBall z (r + r / 4)
      rw [mem_closedBall, dist_eq_norm]
      linarith [h0 y hy]
  obtain ⟨I, hI, hTI⟩ := key hs ht hsr htr
  obtain ⟨I', hI', hTI'⟩ := key ht hs htr hsr
  have : I = I' := TestFunction.ext fun x => by rw [hI, hI', cv_comm hψ h.compact hs ht]
  rw [← hTI, ← hTI', this]

/-- the gain from the smoothness of `ψ` -/
theorem step (hU : Bornology.IsBounded (points U)) (T : Fld U) {z : ℂ} {r A : ℝ} (hr : 0 < r)
    (hb : ball z (2 * r) ⊆ points U) {ψ : ℂ → ℝ} (h : IsBump z r A ψ) (hψ : Continuous ψ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsr : s ≤ r / 8) (htr : t ≤ r / 8) :
    (∫ y, ψ y * T (sm hU ht y)) - ∫ y, ψ y * T (sm hU hs y) =
      (∫ y, (ψ y - cv ψ s y) * T (sm hU ht y)) - ∫ y, (ψ y - cv ψ t y) * T (sm hU hs y) := by
  have i1 : ∀ {t : ℝ} (ht : 0 < t), Integrable fun y => ψ y * T (sm hU ht y) := fun ht =>
    (hψ.mul (X_cont hU T ht)).integrable_of_hasCompactSupport h.compact.mul_right
  have hc : ∀ {s : ℝ}, 0 < s → HasCompactSupport (cv ψ s) := fun {s} hs =>
    HasCompactSupport.intro (isCompact_closedBall z (r + s)) fun x hx =>
      cv_supp h hs (by simpa [mem_closedBall, dist_eq_norm] using hx)
  have i2 : ∀ {s t : ℝ} (_ : 0 < s) (ht : 0 < t), Integrable fun y => cv ψ s y * T (sm hU ht y) :=
    fun hs ht => ((cv_cont hψ hs).mul (X_cont hU T ht)).integrable_of_hasCompactSupport (hc hs).mul_right
  simp_rw [sub_mul]
  rw [integral_sub (i1 ht) (i2 hs ht), integral_sub (i1 hs) (i2 ht hs), swap hU T hr hb h hψ hs ht hsr htr]
  ring

end MoT.S03A3
