import IGBlueprint.Lib.N21_3MomJ
import IGBlueprint.Lib.N21_3Global

set_option autoImplicit false
noncomputable section

open Complex Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)
open scoped NNReal ENNReal

/-! # Node 21.3: a continuous adapted version of `J` (IG.tex 9190-9200)

* `planeVar_nonneg`: the plane kernel of a reciprocal test is a Green variance, hence `≥ 0`;
  with the drop rate of N21_3MomJ the mode variance on `[S, T]` is bounded by its value at `S`.
* `exists_continuous_mod`: a process whose characters are conditionally Gaussian with a
  variance that only drops, and whose fourth increments obey Kolmogorov's bound on bounded
  variance record sets, has a continuous adapted modification on `[S, T]` (localise on
  `{V_S ≤ n}`, Kolmogorov on each, patch along `⌈V_S⌉`).
* `exists_continuous_first`: hence `J_u = h_u'(0) · (Ψ_u^{-1})'(0)` has a continuous adapted
  version on every `[S, T]` (the cosine and sine modes of an annulus test). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint InteractingSLE QuantumZipper.CA.Koebe

/-- **The plane kernel of a reciprocal test is nonnegative.** -/
theorem planeVar_nonneg {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hKs : IsClosed (e.trace s)) (h : LQGMetric.TestOn puncPlane)
    (hh : tsupport h ⊆ recipChart (e.inv s) '' ball 0 1) : 0 ≤ planeVar e s h := by
  set R := recipChart (e.inv s) '' ball 0 1 with hR
  have hRo : IsOpen R := isOpen_recipImage hf
  let Ps : Opens ℂ := ⟨R \ {0}, hRo.sdiff isClosed_singleton⟩
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hDb : Bornology.IsBounded (Ds : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hadm := LQGMetric.zbAdmissible_of_isBounded hDb
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict (isConformalBijection_cInv hf) sdiff_subset (image_cInv_diff hf subset_rfl)
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hf)
  let r : LQGMetric.TestOn Ps :=
    ⟨⇑h, h.contDiff, h.hasCompactSupport, fun x hx => ⟨hh hx, h.tsupport_subset hx⟩⟩
  have pS : ⇑(planeTest h) = ⇑(confPushTest iVs r) :=
    (coe_confPushTest_restrict invPlane iVs hPsP h r rfl).symm
  have hch : greenCov (e.outside s) (confPushTest iVs r) (confPushTest iVs r) =
      zeroGFFTestCov Ds (confPushTest cIs r) (confPushTest cIs r) :=
    (greenCov_outside_eq e s hKs hf.1.1.2.1.1
      (fun z hz => (confPushTest iVs r).zero_on_compl hz)).trans
      ((SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal iVs _ _).trans
      (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIs _ _).symm)
  unfold planeVar
  rw [pS, hch]
  exact LQGMetric.zeroGFFTestCov_self_nonneg hadm _

section Generic

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

include hJ in
/-- **A continuous adapted modification** of a process with conditionally Gaussian characters,
a dropping variance and Kolmogorov's fourth-moment bound on bounded-variance record sets. -/
theorem exists_continuous_mod {φ : PlaneTest} {S T κ L : ℝ} (hST : S ≤ T)
    {m V : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    (hbd : ∀ s t, S ≤ s → s ≤ t → t ≤ T → ∀ᵐ x ∂J, |m t x - m s x| ≤ L)
    (hfour : ∀ s t, S ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
      ∀ K : ℝ, (∀ x ∈ A, |V s x| ≤ K) →
        ∫ x in A, (m t x - m s x) ^ 4 ∂J ≤ 6 * (κ * (t - s)) ^ 2 * J.real A)
    (hdrop : ∀ᵐ x ∂J, ∀ s, S ≤ s → s ≤ T → |V s x| ≤ V S x) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, S ≤ u → u ≤ T → Y u =ᵐ[J] m u) ∧
      (∀ u, S ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J) ∧
      ∀ x, Continuous fun u => Y u x := by
  have : IsProbabilityMeasure J := hJ.1
  have hsub : ∀ u, u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (m u) J ∧
      AEStronglyMeasurable[recFilt J p.ρ u] (V u) J := fun u hu =>
    aestronglyMeasurable_sub_of_charGaussian (m := recFilt J p.ρ u) (μ := J)
      (fun ζ => ⟨_, stronglyMeasurable_condExp, (hchar ζ u hu).symm⟩)
  -- the clamp to `[S, T]`
  set c : ℝ → ℝ := fun u => max S (min u T) with hc
  have hcS : ∀ u, S ≤ c u := fun u => le_max_left _ _
  have hcT : ∀ u, c u ≤ T := fun u => max_le hST (min_le_right _ _)
  have hcu : ∀ u, S ≤ u → u ≤ T → c u = u := fun u h1 h2 => by
    simp only [hc]; rw [min_eq_left h2, max_eq_right h1]
  have hcl : ∀ s t, |c s - c t| ≤ |s - t| := fun s t => by
    simp only [hc]; rw [max_comm S, max_comm S]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max s T t T)
  -- the localising sets `{V_S ≤ n}`
  obtain ⟨g, hgs, hge⟩ := (hsub S hST).2
  set B : ℕ → Set (PlanePair p) := fun n => g ⁻¹' Iic (n : ℝ) with hB
  have hBS : ∀ n, MeasurableSet[recFilt J p.ρ S] (B n) := fun n => hgs.measurable measurableSet_Iic
  have hBm : ∀ n, MeasurableSet (B n) := fun n => (recFilt J p.ρ).le S _ (hBS n)
  have hBs : ∀ n s, S ≤ s → MeasurableSet[recFilt J p.ρ s] (B n) := fun n s h =>
    (recFilt J p.ρ).mono h _ (hBS n)
  have hBK : ∀ (n : ℕ) s, S ≤ s → s ≤ T → ∀ᵐ x ∂J, x ∈ B n → |V s x| ≤ n := fun n s h1 h2 => by
    filter_upwards [hdrop, hge] with x hx hxg hxB
    exact (hx s h1 h2).trans (hxg.trans_le hxB)
  have hfour' : ∀ n s t, S ≤ s → s ≤ t → t ≤ T →
      ∫ x in B n, (m t x - m s x) ^ 4 ∂J ≤ 6 * (κ * (t - s)) ^ 2 * J.real (B n) := by
    intro n s t h1 h2 h3
    obtain ⟨A', hA's, hA'm, hA'e, hA'P⟩ :=
      exists_recSet_ae hJ (hBK n s h1 (h2.trans h3)) (hBs n s h1)
    have h := hfour s t h1 h2 h3 A' hA'm n fun x hx => hA'P x hx (hA's hx)
    rwa [setIntegral_congr_set hA'e, measureReal_congr hA'e] at h
  have hint : ∀ s t, S ≤ s → s ≤ t → t ≤ T → Integrable (fun x => (m t x - m s x) ^ 4) J := by
    intro s t h1 h2 h3
    refine Integrable.of_bound ((((hsub t h3).1.mono ((recFilt J p.ρ).le t)).sub
      ((hsub s (h2.trans h3)).1.mono ((recFilt J p.ρ).le s))).pow 4) (L ^ 4) ?_
    filter_upwards [hbd s t h1 h2 h3] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 4
  -- Kolmogorov on each `B n`
  set X : ℝ → PlanePair p → ℝ := fun u x => m (c u) x with hX
  have hae : ∀ n u, AEMeasurable (X u) (J.restrict (B n)) := fun n u =>
    (((hsub (c u) (hcT u)).1.mono ((recFilt J p.ρ).le _)).aemeasurable).mono_measure
      Measure.restrict_le_self
  set M : ℝ≥0 := ⟨6 * κ ^ 2, by positivity⟩ with hM
  have key : ∀ n s t, c s ≤ c t →
      ∫⁻ x, edist (X s x) (X t x) ^ (4 : ℝ) ∂(J.restrict (B n)) ≤
        ENNReal.ofReal (6 * κ ^ 2 * (c t - c s) ^ 2) := by
    intro n s t hst
    have hpt : ∀ x, edist (X s x) (X t x) ^ (4 : ℝ) =
        ENNReal.ofReal ((m (c t) x - m (c s) x) ^ 4) := fun x => by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_sub_comm,
        (by norm_num : Even 4).pow_abs]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint _ _ (hcS s) hst (hcT t)).integrableOn)
      (ae_of_all _ fun x => by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hfour' n _ _ (hcS s) hst (hcT t)).trans ?_)
    have hJB : J.real (B n) ≤ 1 := measureReal_le_one
    calc 6 * (κ * (c t - c s)) ^ 2 * J.real (B n) ≤ 6 * (κ * (c t - c s)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hJB (by positivity)
      _ = _ := by ring
  have hfin : ∀ s t, ENNReal.ofReal (6 * κ ^ 2 * (c t - c s) ^ 2) ≤
      (M : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
    intro s t
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (c t - c s) ^ 2 ≤ (s - t) ^ 2 := by
      rw [← sq_abs, ← sq_abs (s - t), abs_sub_comm s t]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcl t s) 2
    show 6 * κ ^ 2 * (c t - c s) ^ 2 ≤ 6 * κ ^ 2 * (s - t) ^ 2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hkol : ∀ n, IsAEKolmogorovProcess X (J.restrict (B n)) 4 2 M := by
    intro n
    refine ⟨fun u => (hae n u).mk, ⟨fun s t => measurable_pair_of_measurable
      (fun u => (hae n u).measurable_mk) s t, fun s t => ?_, by norm_num, by norm_num⟩,
      fun u => (hae n u).ae_eq_mk⟩
    rw [lintegral_congr_ae (by
      filter_upwards [(hae n s).ae_eq_mk, (hae n t).ae_eq_mk] with ω h1 h2
      rw [← h1, ← h2])]
    rcases le_total (c s) (c t) with h | h
    · exact (key n s t h).trans (hfin s t)
    · simp_rw [edist_comm (X s _)]
      rw [edist_comm s t]
      exact (key n t s h).trans (hfin t s)
  have hmod := fun n => exists_modification_holder_iSup
    (C := fun n : ℕ ↦ Set.Ioo (-((n : ℝ) + 1)) (n + 1)) (p := fun _ => 4) (q := fun _ => 2)
    (M := fun _ => M) (d := 1)
    InteractingSLE.Sec2.JacobiExists.isCoverWithBoundedCoveringNumber_Ioo_real
    (fun _ => hkol n) (fun _ => by finiteness) one_pos (fun _ => by norm_num)
  choose Z hZm hZe hZH using hmod
  have hZc : ∀ n x, Continuous fun u => Z n u x := fun n x =>
    continuous_iff_continuousAt.2 fun t => by
      have hβ : ((1 / 8 : ℝ≥0) : ℝ) < ⨆ _n : ℕ, ((2 : ℝ) - 1) / 4 := by
        rw [ciSup_const]; norm_num
      obtain ⟨U, hU, C, hC⟩ := hZH n x t (1 / 8) (by norm_num) hβ
      exact (hC.continuousOn (by norm_num)).continuousAt hU
  -- patch along `⌈V_S⌉`
  set N : PlanePair p → ℕ := fun x => ⌈g x⌉₊ with hN
  have hNm : Measurable N :=
    Nat.measurable_ceil.comp (hgs.measurable.mono ((recFilt J p.ρ).le S) le_rfl)
  have hYe : ∀ u, S ≤ u → u ≤ T → (fun x => Z (N x) u x) =ᵐ[J] m u := by
    intro u h1 h2
    have hall : ∀ᵐ x ∂J, ∀ n, x ∈ B n → Z n u x = X u x :=
      ae_all_iff.2 fun n => (ae_restrict_iff' (hBm n)).1 (hZe n u)
    filter_upwards [hall] with x hx
    rw [hx (N x) (Nat.le_ceil (g x))]
    show m (c u) x = m u x
    rw [hcu u h1 h2]
  refine ⟨fun u x => Z (N x) u x, fun u => ?_, hYe, fun u h1 h2 => ?_, fun x => hZc (N x) x⟩
  · exact (measurable_from_prod_countable_left (f := fun q : PlanePair p × ℕ => Z q.2 u q.1)
      fun n => hZm n u).comp (measurable_id.prodMk hNm)
  · exact (hsub u h2).1.congr (hYe u h1 h2).symm

end Generic

section Mode

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hsupp in
theorem tsupport_modeTest_subset (bP : LQGMetric.TestOn puncPlane) {c : ℂ → ℝ}
    (hb : ∀ z, bP z = a z * c z) : tsupport bP ⊆ closedBall 0 δ :=
  tsupport_subset_closedBall (z := 0) fun y hy => by
    rw [hb, hsupp y (by rwa [sub_zero] at hy), zero_mul]

include hJ hδ0 hδ hac hsupp hrad in
/-- The cosine-mode variance on `[S, T]` is bounded by its value at `S`. -/
theorem modeVar_drop_re (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    {S : ℝ} : ∀ᵐ x ∂J, ∀ s, S ≤ s → s ≤ T →
      |modeVar p (planeTest bP) s x| ≤ modeVar p (planeTest bP) S x := by
  filter_upwards [hJ.2.2.1] with x he s h1 h2
  have d := (modeVar_sub_le_re he h1 h2 hδ0 hδ hac hsupp hrad bP hb).1
  have n := planeVar_nonneg (reciprocalDisk_inv he s) (isClosed_trace_of_admissible he s) bP
    ((tsupport_modeTest_subset hsupp bP hb).trans (closedBall_subset_of_le he hδ h2))
  show |planeVar x.1 s bP| ≤ planeVar x.1 S bP
  rw [abs_of_nonneg n]; linarith

include hJ hδ0 hδ hac hsupp hrad in
/-- The sine-mode variance on `[S, T]` is bounded by its value at `S`. -/
theorem modeVar_drop_im (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    {S : ℝ} : ∀ᵐ x ∂J, ∀ s, S ≤ s → s ≤ T →
      |modeVar p (planeTest bP) s x| ≤ modeVar p (planeTest bP) S x := by
  filter_upwards [hJ.2.2.1] with x he s h1 h2
  have d := (modeVar_sub_le_im he h1 h2 hδ0 hδ hac hsupp hrad bP hb).1
  have n := planeVar_nonneg (reciprocalDisk_inv he s) (isClosed_trace_of_admissible he s) bP
    ((tsupport_modeTest_subset hsupp bP hb).trans (closedBall_subset_of_le he hδ h2))
  show |planeVar x.1 s bP| ≤ planeVar x.1 S bP
  rw [abs_of_nonneg n]; linarith

include hJ hδ0 hδ hac hsupp hrad in
/-- **A continuous adapted version of the cosine mode** on `[S, T]`. -/
theorem exists_continuous_modeRe (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.re) {S : ℝ} (hST : S ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, S ≤ u → u ≤ T → Y u =ᵐ[J] modeRe p a u) ∧
      (∀ u, S ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J) ∧
      ∀ x, Continuous fun u => Y u x := by
  refine exists_continuous_mod hJ (φ := planeTest bP) (κ := modeRate a T)
    (L := firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|) (V := modeVar p (planeTest bP)) hST
    (fun ξ u hu => ?_) (fun s t _ h2 h3 => ?_)
    (fun s t _ h2 h3 A hA K hK => setIntegral_fourth_mode_re hJ hδ0 hδ hac hsupp hrad bP hb h2 h3
      hA hK) ?_
  · filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeRe_sub_le he a h2 h3
  · exact modeVar_drop_re hJ hδ0 hδ hac hsupp hrad bP hb

include hJ hδ0 hδ hac hsupp hrad in
/-- **A continuous adapted version of the sine mode** on `[S, T]`. -/
theorem exists_continuous_modeIm (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.im) {S : ℝ} (hST : S ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, S ≤ u → u ≤ T → Y u =ᵐ[J] modeIm p a u) ∧
      (∀ u, S ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J) ∧
      ∀ x, Continuous fun u => Y u x := by
  refine exists_continuous_mod hJ (φ := planeTest bP) (κ := modeRate a T)
    (L := firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|) (V := modeVar p (planeTest bP)) hST
    (fun ξ u hu => ?_) (fun s t _ h2 h3 => ?_)
    (fun s t _ h2 h3 A hA K hK => setIntegral_fourth_mode_im hJ hδ0 hδ hac hsupp hrad bP hb h2 h3
      hA hK) ?_
  · filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeIm_sub_le he a h2 h3
  · exact modeVar_drop_im hJ hδ0 hδ hac hsupp hrad bP hb

end Mode

section First

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

include hJ in
/-- **`J_u = h_u'(0)(Ψ_u^{-1})'(0)` has a continuous adapted version** on every `[S, T]`
(IG.tex 9190-9200, via the modes of an annulus test). -/
theorem exists_continuous_first {S T : ℝ} (hST : S ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℂ, (∀ u, Measurable (Y u)) ∧
      (∀ u, S ≤ u → u ≤ T →
        Y u =ᵐ[J] fun x => deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0) ∧
      (∀ u, S ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J) ∧
      ∀ x, Continuous fun u => Y u x := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test T
  have hψc : Continuous ψ := ψ.contDiff.continuous
  set c : ℝ := ∫ z, ψ z * ‖z‖ ^ 2 with hcdef
  have hc : 0 < c := by
    obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at hψ1
    have hz0' : z0 ≠ 0 := ψ.tsupport_subset (subset_tsupport _ hz0)
    exact (hψc.mul (continuous_norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (ψ.hasCompactSupport.mul_right) (fun z => mul_nonneg (hψ0 z) (by positivity)) (x := z0)
      (mul_ne_zero hz0 (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0')))
  let bR : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.re,
    ψ.contDiff.mul Complex.reCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  let bI : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.im,
    ψ.contDiff.mul Complex.imCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  obtain ⟨Yr, hYrm, hYre, hYra, hYrc⟩ :=
    exists_continuous_modeRe hJ hδ0 hδ hψc hsupp hrad bR (fun z => rfl) hST
  obtain ⟨Yi, hYim, hYie, hYia, hYic⟩ :=
    exists_continuous_modeIm hJ hδ0 hδ hψc hsupp hrad bI (fun z => rfl) hST
  have hF : Continuous fun q : ℝ × ℝ => ((2 * q.1 / c : ℝ) : ℂ) + ((-(2 * q.2) / c : ℝ) : ℂ) * I :=
    by fun_prop
  refine ⟨fun u x => ((2 * Yr u x / c : ℝ) : ℂ) + ((-(2 * Yi u x) / c : ℝ) : ℂ) * I,
    fun u => ?_, fun u h1 h2 => ?_, fun u h1 h2 =>
      aestronglyMeasurable_comp_pair (hYra u h1 h2) (hYia u h1 h2) hF, fun x => ?_⟩
  · have := hYrm u; have := hYim u; fun_prop
  · filter_upwards [hYre u h1 h2, hYie u h1 h2] with x hr hi
    rw [hr, hi]
    simp only [modeRe, modeIm, ← hcdef]
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_self,
        add_zero]
      field_simp
    · simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_add]
      field_simp
      ring
  · have := hYrc x; have := hYic x; fun_prop

end First

section Slope

/-- `k` is continuous on every `[S, T]` with `T` in the geometric range. -/
theorem continuousOn_kCoef_Icc {a : PlaneRay} {S T : ℝ} (hST : S ≤ T) (hg : a.geometricTo T) :
    ContinuousOn (kCoef a) (Icc S T) := by
  have hU : ContinuousOn a.U (Icc S T) := hg.2.1.mono Icc_subset_Iic_self
  have hc : Continuous fun y : ℝ => cis y := by unfold cis; fun_prop
  have hf : ContinuousOn (fun v : ℝ => 2 * (Real.exp v : ℂ) * cis (a.U v)) (Icc S T) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn).mul
      (hc.comp_continuousOn hU)
  have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    (hf.intervalIntegrable_of_Icc hST) (left_mem_uIcc (a := S) (b := T))
  rw [uIcc_of_le hST] at hp
  exact (continuousOn_const.add hp).congr fun t ht => kCoef_sub_eq_integral hg ht.1 ht.2

/-- The slope `S = cW + uV` read from a value `j` of `J`: `(i j − (A + ib) k_u)/(2eᵘ)`. -/
def slopeOf (p : Seed) (e : PlaneRay) (j : ℂ) (u : ℝ) : ℂ :=
  (I * j - ((p.A : ℂ) + I * p.b) * kCoef e u) / (2 * (Real.exp u : ℂ))

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

include hJ in
/-- **A continuous version of the slope `S_t = c W_t + u V_t`** (IG.tex (first)), from a
continuous version `Y` of `J` on `[S, T]`. -/
theorem slope_of_first {S T : ℝ} (hST : S ≤ T) {Y : ℝ → PlanePair p → ℂ}
    (hYe : ∀ u, S ≤ u → u ≤ T →
      Y u =ᵐ[J] fun x => deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0)
    (hYc : ∀ x, Continuous fun u => Y u x) :
    (∀ u, S ≤ u → u ≤ T → (fun x => slopeOf p x.1 (Y u x) u) =ᵐ[J] fun x =>
      ((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (x.1.U u) +
        ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) * cis (x.1.V u)) ∧
    ∀ᵐ x ∂J, ContinuousOn (fun u => slopeOf p x.1 (Y u x) u) (Icc S T) := by
  refine ⟨fun u h1 h2 => ?_, ?_⟩
  · filter_upwards [hYe u h1 h2, hJ.2.2.1] with x hy he
    rw [slopeOf, hy, first_eq (reciprocalDisk_inv he u) p]
    have : (2 * (Real.exp u : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne')
    field_simp
    ring
  · filter_upwards [hJ.2.2.1] with x he
    refine ((continuousOn_const.mul (hYc x).continuousOn).sub (continuousOn_const.mul
      (continuousOn_kCoef_Icc hST (he.2 T).1))).div
      (continuousOn_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn)
      fun u _ => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne')

include hJ in
/-- **A continuous version of `cis V` when `u ≠ 0`**: `cis V = (S − c cis U)/u`. -/
theorem cisV_of_first {S T : ℝ} (hST : S ≤ T) {Y : ℝ → PlanePair p → ℂ}
    (hYe : ∀ u, S ≤ u → u ≤ T →
      Y u =ᵐ[J] fun x => deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0)
    (hYc : ∀ x, Continuous fun u => Y u x) (hu : p.ρ / (2 * Real.sqrt p.q) ≠ 0) :
    (∀ u, S ≤ u → u ≤ T → (fun x => cis (x.1.V u)) =ᵐ[J] fun x =>
      (slopeOf p x.1 (Y u x) u - ((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (x.1.U u)) /
        ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ)) ∧
    ∀ᵐ x ∂J, ContinuousOn (fun u => (slopeOf p x.1 (Y u x) u -
      ((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (x.1.U u)) / ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ))
        (Icc S T) := by
  obtain ⟨h1, h2⟩ := slope_of_first hJ hST hYe hYc
  have hu' : ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
  have hc : Continuous fun y : ℝ => cis y := by unfold cis; fun_prop
  refine ⟨fun u h3 h4 => ?_, ?_⟩
  · filter_upwards [h1 u h3 h4] with x hx
    rw [hx, add_sub_cancel_left, mul_div_cancel_left₀ _ hu']
  · filter_upwards [h2, hJ.2.2.1] with x hx he
    exact (hx.sub (continuousOn_const.mul (hc.comp_continuousOn
      ((he.2 T).1.2.1.mono Icc_subset_Iic_self)))).div_const _

end Slope

section Mart

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

include hJ in
/-- **The localised martingales of a continuous version** (IG.tex (firstS), the inputs of
`ItoData`): with `g` an `𝓡_0` version of `V_0` and `B_K = {|Y_0| ≤ K, g ≤ K}`, the processes
`1_{B_K} Y_{t∧T}` and `1_{B_K} (Y_{t∧T}² + W_t)` are martingales of the record filtration, for an
adapted version `W_t` of `V_{t∧T}`. -/
theorem exists_mode_mart {φ : PlaneTest} (hφ : mass φ = 0) {T L : ℝ} (hT : 0 ≤ T)
    {m V Y : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    (hYm : ∀ u, Measurable (Y u)) (hYe : ∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] m u)
    (hYa : ∀ u, 0 ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J)
    (hbd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ᵐ x ∂J, |m t x - m s x| ≤ L)
    (hdrop : ∀ᵐ x ∂J, ∀ s, 0 ≤ s → s ≤ T → |V s x| ≤ V 0 x) :
    ∃ (g : PlanePair p → ℝ) (W : ℝ≥0 → PlanePair p → ℝ),
      StronglyMeasurable[recFilt J p.ρ 0] g ∧ g =ᵐ[J] V 0 ∧
      StronglyAdapted (recFiltNN J p.ρ) W ∧ (∀ t, W t =ᵐ[J] V (min (t : ℝ) T)) ∧
      ∀ K : ℝ,
        MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
          (Y (min (t : ℝ) T))) (recFiltNN J p.ρ) J ∧
        MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
          (fun x => Y (min (t : ℝ) T) x ^ 2 + W t x)) (recFiltNN J p.ρ) J := by
  have : IsProbabilityMeasure J := hJ.1
  have hsub : ∀ u, u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (m u) J ∧
      AEStronglyMeasurable[recFilt J p.ρ u] (V u) J := fun u hu =>
    aestronglyMeasurable_sub_of_charGaussian (m := recFilt J p.ρ u) (μ := J)
      (fun ζ => ⟨_, stronglyMeasurable_condExp, (hchar ζ u hu).symm⟩)
  set τ : ℝ≥0 → ℝ := fun t => min (t : ℝ) T with hτ
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => le_min t.2 hT
  have hτT : ∀ t, τ t ≤ T := fun t => min_le_right _ _
  have hτt : ∀ t, τ t ≤ t := fun t => min_le_left _ _
  have hτm : Monotone τ := fun s t h => min_le_min_right T (NNReal.coe_le_coe.2 h)
  obtain ⟨g, hgs, hge⟩ := (hsub 0 hT).2
  set W : ℝ≥0 → PlanePair p → ℝ := fun t => (hsub (τ t) (hτT t)).2.mk _ with hW
  have hWe : ∀ t, W t =ᵐ[J] V (τ t) := fun t => (hsub (τ t) (hτT t)).2.ae_eq_mk.symm
  have hWa : StronglyAdapted (recFiltNN J p.ρ) W := fun t =>
    (hsub (τ t) (hτT t)).2.stronglyMeasurable_mk.mono ((recFilt J p.ρ).mono (hτt t))
  have hYr : ∀ t, Measurable[recFilt J p.ρ (τ t)] (Y (τ t)) := fun t =>
    measurable_readSigma_of_ae J _ (hYm _) (hYa _ (hτ0 t) (hτT t))
  have hY0 : Measurable[recFilt J p.ρ 0] (Y 0) :=
    measurable_readSigma_of_ae J _ (hYm _) (hYa _ le_rfl hT)
  refine ⟨g, W, hgs, hge.symm, hWa, hWe, fun K => ?_⟩
  set B := {x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K with hB
  have hB0 : MeasurableSet[recFilt J p.ρ 0] B :=
    ((continuous_abs.measurable.comp hY0) measurableSet_Iic).inter
      (hgs.measurable measurableSet_Iic)
  have hBt : ∀ t : ℝ, 0 ≤ t → MeasurableSet[recFilt J p.ρ t] B := fun t h =>
    (recFilt J p.ρ).mono h _ hB0
  have hBm : MeasurableSet B := (recFilt J p.ρ).le 0 _ hB0
  -- the a.e. bounds on `B`
  have hbB : ∀ u, 0 ≤ u → u ≤ T → ∀ᵐ x ∂J, x ∈ B →
      |m u x| ≤ K + L ∧ |V u x| ≤ K := fun u h1 h2 => by
    filter_upwards [hYe 0 le_rfl hT, hbd 0 u le_rfl h1 h2, hdrop, hge] with x h0 hd hv hg hx
    refine ⟨?_, (hv u h1 h2).trans (hg.trans_le hx.2)⟩
    have : |m 0 x| ≤ K := by rw [← h0]; exact hx.1
    calc |m u x| = |(m u x - m 0 x) + m 0 x| := by ring_nf
      _ ≤ |m u x - m 0 x| + |m 0 x| := abs_add_le _ _
      _ ≤ K + L := by linarith
  have hYV : ∀ t, ∀ᵐ x ∂J, x ∈ B → Y (τ t) x = m (τ t) x ∧ W t x = V (τ t) x ∧
      |m (τ t) x| ≤ K + L ∧ |V (τ t) x| ≤ K := fun t => by
    filter_upwards [hYe _ (hτ0 t) (hτT t), hWe t, hbB _ (hτ0 t) (hτT t)] with x h1 h2 h3 hx
    exact ⟨h1, h2, h3 hx⟩
  have hmart : ∀ (F : ℝ≥0 → PlanePair p → ℝ) (G : ℝ → PlanePair p → ℝ) (C : ℝ),
      StronglyAdapted (recFiltNN J p.ρ) F →
      (∀ t, ∀ᵐ x ∂J, F t x = B.indicator (G (τ t)) x ∧ (x ∈ B → |G (τ t) x| ≤ C)) →
      (∀ s t : ℝ≥0, s ≤ t → (s : ℝ) < T → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
        ∫ x in A ∩ B, G (τ t) x ∂J = ∫ x in A ∩ B, G (τ s) x ∂J) →
      MeasureTheory.Martingale F (recFiltNN J p.ρ) J := by
    intro F G C hFa hFG hset
    have hint : ∀ t, Integrable (F t) J := fun t => by
      refine Integrable.of_bound ((hFa t).mono ((recFilt J p.ρ).le _)).aestronglyMeasurable
        (max C 0) ?_
      filter_upwards [hFG t] with x ⟨h1, h2⟩
      rw [h1, Real.norm_eq_abs]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; exact (h2 hx).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, abs_zero]; exact le_max_right _ _
    refine ⟨hFa, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq
      ((recFilt J p.ρ).le s) (hint t) (fun _ _ _ => (hint s).integrableOn)
      (fun A hA _ => ?_) ((hFa s).aestronglyMeasurable)).symm⟩
    have hAm : MeasurableSet A := (recFilt J p.ρ).le s _ hA
    rw [setIntegral_congr_ae hAm ((hFG s).mono fun x hx _ => hx.1),
      setIntegral_congr_ae hAm ((hFG t).mono fun x hx _ => hx.1),
      setIntegral_indicator hBm, setIntegral_indicator hBm]
    by_cases hsT : (s : ℝ) < T
    · exact (hset s t hst hsT A hA).symm
    · have e : τ s = τ t := by
        simp only [hτ]
        rw [min_eq_right (not_lt.1 hsT),
          min_eq_right ((not_lt.1 hsT).trans (NNReal.coe_le_coe.2 hst))]
      rw [e]
  -- the shrinking of `A ∩ B` to a record set with pointwise bounds
  have hshr : ∀ s t : ℝ≥0, s ≤ t → (s : ℝ) < T → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
      ∃ A' ⊆ A ∩ B, MeasurableSet[recFilt J p.ρ (τ s)] A' ∧ A' =ᵐ[J] A ∩ B ∧
        ∀ x ∈ A', (Y (τ t) x = m (τ t) x ∧ W t x = V (τ t) x ∧
          |m (τ t) x| ≤ K + L ∧ |V (τ t) x| ≤ K) ∧ (Y (τ s) x = m (τ s) x ∧
          W s x = V (τ s) x ∧ |m (τ s) x| ≤ K + L ∧ |V (τ s) x| ≤ K) := by
    intro s t hst hsT A hA
    have hτs : τ s = s := min_eq_left hsT.le
    have hAB : MeasurableSet[recFilt J p.ρ (τ s)] (A ∩ B) := by
      rw [hτs]; exact hA.inter (hBt s s.2)
    have hP : ∀ᵐ x ∂J, x ∈ A ∩ B → (Y (τ t) x = m (τ t) x ∧ W t x = V (τ t) x ∧
          |m (τ t) x| ≤ K + L ∧ |V (τ t) x| ≤ K) ∧ (Y (τ s) x = m (τ s) x ∧
          W s x = V (τ s) x ∧ |m (τ s) x| ≤ K + L ∧ |V (τ s) x| ≤ K) := by
      filter_upwards [hYV t, hYV s] with x h1 h2 hx using ⟨h1 hx.2, h2 hx.2⟩
    obtain ⟨A', h1, h2, h3, h4⟩ := exists_recSet_ae hJ hP hAB
    exact ⟨A', h1, h2, h3, fun x hx => h4 x hx (h1 hx)⟩
  have hmean : ∀ s t : ℝ≥0, s ≤ t → (s : ℝ) < T → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
      ∫ x in A ∩ B, Y (τ t) x ∂J = ∫ x in A ∩ B, Y (τ s) x ∂J ∧
      ∫ x in A ∩ B, (Y (τ t) x ^ 2 + V (τ t) x) ∂J =
        ∫ x in A ∩ B, (Y (τ s) x ^ 2 + V (τ s) x) ∂J := by
    intro s t hst hsT A hA
    obtain ⟨A', hA's, hA'm, hA'e, hA'P⟩ := hshr s t hst hsT A hA
    have hA'M : MeasurableSet A' := (recFilt J p.ρ).le _ _ hA'm
    have h := setIntegral_mean_of_char hJ hφ hchar (hτm hst) (hτT t) hA'm (K := max (K + L) K)
      fun x hx => ⟨(hA'P x hx).1.2.2.1.trans (le_max_left _ _),
        (hA'P x hx).1.2.2.2.trans (le_max_right _ _),
        (hA'P x hx).2.2.2.1.trans (le_max_left _ _), (hA'P x hx).2.2.2.2.trans (le_max_right _ _)⟩
    have e1 : ∫ x in A ∩ B, Y (τ t) x ∂J = ∫ x in A', m (τ t) x ∂J := by
      rw [← setIntegral_congr_set hA'e]
      exact setIntegral_congr_fun hA'M fun x hx => (hA'P x hx).1.1
    have e2 : ∫ x in A ∩ B, Y (τ s) x ∂J = ∫ x in A', m (τ s) x ∂J := by
      rw [← setIntegral_congr_set hA'e]
      exact setIntegral_congr_fun hA'M fun x hx => (hA'P x hx).2.1
    have e3 : ∫ x in A ∩ B, (Y (τ t) x ^ 2 + V (τ t) x) ∂J =
        ∫ x in A', (m (τ t) x ^ 2 + V (τ t) x) ∂J := by
      rw [← setIntegral_congr_set hA'e]
      exact setIntegral_congr_fun hA'M fun x hx => by
        show Y (τ t) x ^ 2 + V (τ t) x = _; rw [(hA'P x hx).1.1]
    have e4 : ∫ x in A ∩ B, (Y (τ s) x ^ 2 + V (τ s) x) ∂J =
        ∫ x in A', (m (τ s) x ^ 2 + V (τ s) x) ∂J := by
      rw [← setIntegral_congr_set hA'e]
      exact setIntegral_congr_fun hA'M fun x hx => by
        show Y (τ s) x ^ 2 + V (τ s) x = _; rw [(hA'P x hx).2.1]
    rw [e1, e2, e3, e4]
    exact h
  refine ⟨hmart _ Y (K + L) (fun t => ?_) (fun t => ?_) fun s t hst hsT A hA =>
    (hmean s t hst hsT A hA).1, hmart _ (fun u x => Y u x ^ 2 + V u x) ((K + L) ^ 2 + K)
    (fun t => ?_) (fun t => ?_) fun s t hst hsT A hA => (hmean s t hst hsT A hA).2⟩
  · exact ((hYr t).mono ((recFilt J p.ρ).mono (hτt t)) le_rfl).indicator
      (hBt t t.2) |>.stronglyMeasurable
  · filter_upwards [hYV t] with x hx
    exact ⟨rfl, fun hxB => by rw [(hx hxB).1]; exact (hx hxB).2.2.1⟩
  · exact (((((hYr t).mono ((recFilt J p.ρ).mono (hτt t)) le_rfl).pow_const 2).add
      (hWa t).measurable).indicator (hBt t t.2)).stronglyMeasurable
  · filter_upwards [hYV t] with x hx
    refine ⟨?_, fun hxB => ?_⟩
    · by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, indicator_of_mem hxB, (hx hxB).2.1]
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
    · obtain ⟨h1, -, h3, h4⟩ := hx hxB
      rw [h1]
      calc |m (τ t) x ^ 2 + V (τ t) x| ≤ |m (τ t) x ^ 2| + |V (τ t) x| := abs_add_le _ _
        _ ≤ (K + L) ^ 2 + K := by
          rw [abs_pow]
          gcongr

end Mart

section ModeMart

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The cosine mode: continuous version and localised martingales with bracket `−dV`.** -/
theorem exists_modeRe_mart (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    (hT : 0 ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] modeRe p a u) ∧ (∀ x, Continuous fun u => Y u x) ∧
      ∃ (g : PlanePair p → ℝ) (W : ℝ≥0 → PlanePair p → ℝ),
        StronglyMeasurable[recFilt J p.ρ 0] g ∧ g =ᵐ[J] modeVar p (planeTest bP) 0 ∧
        StronglyAdapted (recFiltNN J p.ρ) W ∧
        (∀ t, W t =ᵐ[J] modeVar p (planeTest bP) (min (t : ℝ) T)) ∧
        ∀ K : ℝ,
          MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
            (Y (min (t : ℝ) T))) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
            (fun x => Y (min (t : ℝ) T) x ^ 2 + W t x)) (recFiltNN J p.ρ) J := by
  obtain ⟨Y, hYm, hYe, hYa, hYc⟩ := exists_continuous_modeRe hJ hδ0 hδ hac hsupp hrad bP hb hT
  refine ⟨Y, hYm, hYe, hYc, exists_mode_mart hJ (mass_planeTest_re hrad bP hb) hT
    (L := firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|) (fun ξ u hu => ?_) hYm hYe hYa
    (fun s t _ h2 h3 => ?_) (modeVar_drop_re hJ hδ0 hδ hac hsupp hrad bP hb)⟩
  · filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeRe_sub_le he a h2 h3

include hJ hδ0 hδ hac hsupp hrad in
/-- **The sine mode: continuous version and localised martingales with bracket `−dV`.** -/
theorem exists_modeIm_mart (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    (hT : 0 ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] modeIm p a u) ∧ (∀ x, Continuous fun u => Y u x) ∧
      ∃ (g : PlanePair p → ℝ) (W : ℝ≥0 → PlanePair p → ℝ),
        StronglyMeasurable[recFilt J p.ρ 0] g ∧ g =ᵐ[J] modeVar p (planeTest bP) 0 ∧
        StronglyAdapted (recFiltNN J p.ρ) W ∧
        (∀ t, W t =ᵐ[J] modeVar p (planeTest bP) (min (t : ℝ) T)) ∧
        ∀ K : ℝ,
          MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
            (Y (min (t : ℝ) T))) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
            (fun x => Y (min (t : ℝ) T) x ^ 2 + W t x)) (recFiltNN J p.ρ) J := by
  obtain ⟨Y, hYm, hYe, hYa, hYc⟩ := exists_continuous_modeIm hJ hδ0 hδ hac hsupp hrad bP hb hT
  refine ⟨Y, hYm, hYe, hYc, exists_mode_mart hJ (mass_planeTest_im hrad bP hb) hT
    (L := firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|) (fun ξ u hu => ?_) hYm hYe hYa
    (fun s t _ h2 h3 => ?_) (modeVar_drop_im hJ hδ0 hδ hac hsupp hrad bP hb)⟩
  · filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeIm_sub_le he a h2 h3

end ModeMart

end IGBlueprint.Lib.N21_3
