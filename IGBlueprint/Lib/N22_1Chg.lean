import IGBlueprint.Lib.N22_1ChgGeo
import IGBlueprint.Lib.N22_1ChgPath
import IGBlueprint.Lib.N22_1ChgMom
import IGBlueprint.Lib.N22_1ChgLaw
import IGBlueprint.Lib.N22_1PasFinal

/-!
# Node 22.1, uniqueness: the separator of a charged seed is passive up to the exit

`passive_of_char`: under a coupling with the flat field (`PlaneChar`) with a nonzero weight `ρ`, the
separator of the ray follows the separator equation up to the exit. For a cut `S` the measure is
turned into a probability measure (`exists_prob`); the linear modes of the field at tests far away
have Gaussian characters given the stopped record, which gives the two moments of the leading
coefficient (`mom_of_char`), and `passive_to_stop` applies (`passive_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

namespace IGBlueprint.Lib.N22_1Chg

variable {V : Window} {p : Seed}

section Cut

variable {Q : Measure (RayPath × Fld ⊤)} {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ}
  (h : PlaneChar p V Q Mh) {R : ℝ} (hR : ∀ᵐ y ∂Q, (rayDecode y.1).exitTime V ≤ R)
  {P : Measure (RayPath × Fld ⊤)} [IsProbabilityMeasure P] {S : ℝ} (hPQ : P ≪ Q)

/-- the ray of a sample -/
def rayQ (y : RayPath × Fld ⊤) : PlaneRay := rayDecode y.1

theorem measurable_rayQ : Measurable rayQ := measurable_rayDecode.comp measurable_fst

/-- the stop of a sample -/
def stopQ (V : Window) (R S : ℝ) (y : RayPath × Fld ⊤) : ℝ≥0 := stopT V R S y.1

theorem measurable_stopQ (V : Window) (R S : ℝ) : Measurable (stopQ V R S) :=
  (measurable_stopT V R S).comp measurable_fst

include h hR hPQ

omit hR [IsProbabilityMeasure P] in
theorem stop_adapted (t : ℝ≥0) : MeasurableSet[Fil V P S t] {y | stopQ V R S y ≤ t} := by
  classical
  refine mem_readSigma.2 ⟨measurableSet_le (measurable_stopQ V R S) measurable_const,
    {r | R ≤ S + t ∨ r.2.η (S + t) ∉ points V}, ?_, ?_⟩
  · exact (MeasurableSet.const _).union
      (((N22_1Fin.measurable_rayη (S + t)).comp measurable_snd) V.isOpen.measurableSet).compl
  · filter_upwards [hPQ.ae_le h.adm] with y hy using stop_read hy t

omit [IsProbabilityMeasure P] in
theorem read_adapted (t : ℝ≥0) : Measurable[Fil V P S t] fun y =>
    (cis (rU (S + min (t : ℝ) (stopQ V R S y)) (rayQ y)),
      rX (S + min (t : ℝ) (stopQ V R S y)) (rayQ y)) := by
  have hτ : Measurable fun y => S + min (t : ℝ) (stopQ V R S y : ℝ) :=
    measurable_const.add (measurable_const.min (measurable_stopQ V R S).coe_nnreal_real)
  refine fil_meas (measurable_rU_at measurable_rayQ hτ)
    (g := fun r => (cis (r.2.U (S + t)), r.2.X (S + t))) ?_ ?_
  · exact (N21_3.continuous_cis.measurable.comp ((N22_1Fin.measurable_rayU _).comp
      measurable_snd)).prodMk ((N22_1Fin.measurable_rayX _).comp measurable_snd)
  · filter_upwards [hPQ.ae_le h.adm, hPQ.ae_le hR] with y hy hyR
    have hg := adm_goodRay hy
    have h1 := clock_read (S := S) hy hyR t
    show (cis (rU _ (rayDecode y.1)), rX _ (rayDecode y.1)) = _
    rw [rU_eq hg, rX_eq hg]
    exact Prod.ext (congrArg cis h1.1) h1.2

variable {d : ℝ × PlaneRay → ℂ} (hdm : Measurable d) (hdb : ∃ C, ∀ r, ‖d r‖ ≤ C)
  (hdi : Integrable (fun y => d (recQ V S y)) Q)
  (hd : ∀ f : RayPath × Fld ⊤ → ℂ, ∫ y, f y ∂P = ∫ y, d (recQ V S y) * f y ∂Q)
include hdm hdb hdi hd

/-- **The first two moments of the leading coefficient up to the exit.** -/
theorem mom_of_char (α β : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A : Set (RayPath × Fld ⊤))
    (hA : MeasurableSet[Fil V P S s] A) :
    ∫ y in A, (leadL p α β S (S + min (t : ℝ) (stopQ V R S y)) (rayQ y) -
      leadL p α β S (S + min (s : ℝ) (stopQ V R S y)) (rayQ y)) ∂P = 0 ∧
    ∫ y in A, (leadL p α β S (S + min (t : ℝ) (stopQ V R S y)) (rayQ y) ^ 2 -
      leadL p α β S (S + min (s : ℝ) (stopQ V R S y)) (rayQ y) ^ 2 -
      ∫ v in (S + min (s : ℝ) (stopQ V R S y))..(S + min (t : ℝ) (stopQ V R S y)),
        leadD α β v (rayQ y)) ∂P = 0 := by
  -- the test
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test R
  have hψc : Continuous ψ := ψ.contDiff.continuous
  set c : ℝ := ∫ z, ψ z * ‖z‖ ^ 2 with hcdef
  have hc : 0 < c := by
    obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ 0 := by
      by_contra h
      push Not at h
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
  have hre : ∀ z, bR z = ψ z * z.re := fun _ => rfl
  have him : ∀ z, bI z = ψ z * z.im := fun _ => rfl
  let φ : TestC := planeTest (linTest bR bI α β)
  have hadm : ∀ᵐ y ∂P, Adm p V (rayDecode y.1) := hPQ.ae_le h.adm
  have hR' : ∀ᵐ y ∂P, (rayDecode y.1).exitTime V ≤ R := hPQ.ae_le hR
  -- measurability of the frozen coefficients
  have H : N22_1Pas.Stp p (0 : Measure (RayPath × Fld ⊤)) (Fil V P S) rayQ S (R - S).toNNReal
      (stopQ V R S) := ⟨measurable_rayQ, fun y => stopT_le V R S y.1,
        stop_adapted h hPQ, read_adapted h hR hPQ, fun _ _ _ _ _ _ _ => by simp⟩
  set T' : ℝ := S + ((R - S).toNNReal : ℝ) with hT'
  have hτ1 : ∀ (u : ℝ≥0) y, S ≤ S + min (u : ℝ) (stopQ V R S y) := fun u y =>
    N22_1Pas.Stp.le_time u y
  have hτ2 : ∀ (u : ℝ≥0) y, S + min (u : ℝ) (stopQ V R S y) ≤ T' := fun u y => H.time_le u y
  have hτ3 : ∀ y, S + min (s : ℝ) (stopQ V R S y) ≤ S + min (t : ℝ) (stopQ V R S y) := fun y =>
    N22_1Pas.Stp.time_mono hst y
  have hii : ∀ y a b, IntervalIntegrable (fun v => leadD α β v (rayQ y)) volume a b :=
    fun y a b => (continuous_leadD α β (rayQ y)).intervalIntegrable a b
  let m : ℝ≥0 → RayPath × Fld ⊤ → ℝ := fun u y =>
    modeLin p ψ α β (cap V (S + u) (rayDecode y.1)) (rayDecode y.1, default)
  let W : ℝ≥0 → RayPath × Fld ⊤ → ℝ := fun u y =>
    planeVar (rayDecode y.1) (cap V (S + u) (rayDecode y.1)) (linTest bR bI α β)
  -- the characters
  have hchar : ∀ (u : ℝ≥0) (ξ : ℝ),
      P[fun y : RayPath × Fld ⊤ => cis (y.2 (ξ • φ)) | Fil V P S u] =ᵐ[P]
        fun y => charGaussian (ξ * m u y) (ξ ^ 2 * W u y) := fun u ξ => by
    filter_upwards [cond_char h hPQ hdm hdb hdi hd u (ξ • φ), hadm, hR',
      hPQ.ae_le (h.off (S + u) (ξ • φ))] with y h1 h2 h3 h4
    have hg := h2.geometricTo_le le_rfl
    have hc1 : cap V (S + u) (rayDecode y.1) ≤ (rayDecode y.1).exitTime V := cap_le V _ _
    have hs : tsupport ⇑(ξ • φ) ⊆ outP V (S + u) y.1 :=
      (tsupport_smul_subset_right (fun _ => ξ) ⇑φ).trans
        ((tsupport_lin_outside hδ hsupp hre him hg hc1 (hc1.trans h3) α β).trans
          (exterior_subset_outside (geo_recip hg hc1)))
    rw [h1, h4 hs, mean_linTest hδ0 hδ hψc hsupp hrad hre him hg hc1 (hc1.trans h3) α β ξ default]
    congr 1
    exact planeVar_smul hδ hsupp hre him hg hc1 (hc1.trans h3) α β ξ
  set B := max ((|α| + |β|) * leadB p S T' * (c / 2))
    ((2 * Real.exp T' * (|α| + |β|)) ^ 2 * (T' - S) * (c / 2) ^ 2) with hB
  have hc2 : 0 ≤ c / 2 := by positivity
  have hi : ∀ y, |∫ v in (S + min (s : ℝ) (stopQ V R S y))..(S + min (t : ℝ) (stopQ V R S y)),
      leadD α β v (rayQ y)| ≤ (2 * Real.exp T' * (|α| + |β|)) ^ 2 * (T' - S) := fun y => by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 * Real.exp T' * (|α| + |β|)) ^ 2) fun v hv => ?_).trans ?_
    · rw [uIoc_of_le (hτ3 y)] at hv
      exact abs_leadD_le α β (hv.2.trans (hτ2 t y)) _
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [abs_of_nonneg (sub_nonneg.2 (hτ3 y))]
      linarith [hτ1 s y, hτ2 t y]
  have hDm : Measurable fun y => ∫ v in (S + min (s : ℝ) (stopQ V R S y))..(S +
      min (t : ℝ) (stopQ V R S y)), leadD α β v (rayQ y) := by
    have h1 := ((H.measurable_leadD_int α β t).mono ((Fil V P S).le t) le_rfl).sub
      ((H.measurable_leadD_int α β s).mono ((Fil V P S).le s) le_rfl)
    refine (congrArg (fun f => Measurable f) (funext fun y => ?_)).mp h1
    exact intervalIntegral.integral_interval_sub_left (hii y _ _) (hii y _ _)
  have key := moments_of_char' ((Fil V P S).le s) ((Fil V P S).le t) ((Fil V P S).mono hst)
    (fil_null P S s) (Y := fun ξ y => cis (y.2 (ξ • φ)))
    (fun ξ => Integrable.of_bound (N21_3.continuous_cis.measurable.comp
      ((measurable_distOn_apply _).comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => (N22_1Fin.norm_cis _).le))
    (hchar s) (hchar t)
    (Ps := fun y => leadL p α β S (S + min (s : ℝ) (stopQ V R S y)) (rayQ y) * (c / 2))
    (Pt := fun y => leadL p α β S (S + min (t : ℝ) (stopQ V R S y)) (rayQ y) * (c / 2))
    (D := fun y => (∫ v in (S + min (s : ℝ) (stopQ V R S y))..(S + min (t : ℝ) (stopQ V R S y)),
      leadD α β v (rayQ y)) * (c / 2) ^ 2) (B := B)
    ((H.measurable_leadL α β s).mul_const _)
    (((H.measurable_leadL α β t).mono ((Fil V P S).le t) le_rfl).mul_const _)
    (hDm.mul_const _)
    (fun y => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β (hτ1 s y) (hτ2 s y) _) hc2).trans
        (le_max_left _ _))
    (fun y => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β (hτ1 t y) (hτ2 t y) _) hc2).trans
        (le_max_left _ _))
    (fun y => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (c / 2))]
      exact (mul_le_mul_of_nonneg_right (hi y) (sq_nonneg _)).trans (le_max_right _ _))
    (by
      filter_upwards [hadm, hR'] with y h2 h3
      have hg := h2.geometricTo_le le_rfl
      have hcc : cap V (S + s) (rayDecode y.1) ≤ cap V (S + t) (rayDecode y.1) :=
        min_le_min_right _ (by gcongr)
      show modeLin p ψ α β _ (rayDecode y.1, _) - modeLin p ψ α β _ (rayDecode y.1, _) =
        leadL p α β S (S + min (t : ℝ) (stopT V R S y.1)) (rayDecode y.1) * _ -
          leadL p α β S (S + min (s : ℝ) (stopT V R S y.1)) (rayDecode y.1) * _
      rcases clock_cases (S := S) h3 with ⟨-, -, e⟩ | ⟨-, e, e'⟩
      · rw [e s, e t]
        exact modeLin_sub' hg (adm_goodRay h2) ψ α β S hcc (cap_le V _ _) default
      · rw [e s, e t, e' s, e' t, sub_self, sub_self])
    (by
      filter_upwards [hadm, hR'] with y h2 h3
      have hg := h2.geometricTo_le le_rfl
      have hcc : cap V (S + s) (rayDecode y.1) ≤ cap V (S + t) (rayDecode y.1) :=
        min_le_min_right _ (by gcongr)
      show planeVar (rayDecode y.1) _ _ - planeVar (rayDecode y.1) _ _ =
        (∫ v in (S + min (s : ℝ) (stopT V R S y.1))..(S + min (t : ℝ) (stopT V R S y.1)),
          leadD α β v (rayDecode y.1)) * (c / 2) ^ 2
      rcases clock_cases (S := S) h3 with ⟨-, -, e⟩ | ⟨-, e, e'⟩
      · rw [e s, e t, planeVar_sub_lin' hg hcc (cap_le V _ _) ((cap_le V _ _).trans h3) hδ0 hδ
          hψc hsupp hrad hre him α β, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [leadD, rU_eq (adm_goodRay h2), ← hcdef]
        ring
      · rw [e s, e t, e' s, e' t, sub_self, intervalIntegral.integral_same, zero_mul]) hA
  have hc0 : c / 2 ≠ 0 := by positivity
  constructor
  · have h := key.1
    simp_rw [← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right hc0
  · have h := key.2
    simp_rw [mul_pow, ← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hc0)

/-- **The separator equation from a cut to the exit.** -/
theorem passive_cut (hp : p.good) (hk : kap p ≠ 0) :
    ∀ᵐ y ∂P, S ≤ (rayDecode y.1).exitTime V →
      (∀ᵐ v ∂(volume.restrict (Ioc S ((rayDecode y.1).exitTime V))),
        0 < Real.sin ((rayDecode y.1).X v / 2)) ∧
      IntegrableOn (fun v => (Real.sin ((rayDecode y.1).X v / 2))⁻¹)
        (Ioc S ((rayDecode y.1).exitTime V)) ∧
      ∀ t ∈ Icc S ((rayDecode y.1).exitTime V), ((rayDecode y.1).U t + (rayDecode y.1).X t) -
        ((rayDecode y.1).U S + (rayDecode y.1).X S) =
          ∫ v in S..t, Real.cot ((rayDecode y.1).X v / 2) := by
  have hadm : ∀ᵐ y ∂P, Adm p V (rayDecode y.1) := hPQ.ae_le h.adm
  have hR' : ∀ᵐ y ∂P, (rayDecode y.1).exitTime V ≤ R := hPQ.ae_le hR
  have key := N22_1Pas.passive_to_stop p hp hk P (Fil V P S) rayQ measurable_rayQ S
    (R - S).toNNReal (stopQ V R S) (fun y => stopT_le V R S y.1) (stop_adapted h hPQ)
    (hadm.mono fun y hy => adm_goodRay hy) (read_adapted h hR hPQ)
    (mom_of_char h hR hPQ hdm hdb hdi hd) (by
      filter_upwards [hadm, hR'] with y h2 h3 a b hSa hab hb hin
      have hco : (rayDecode y.1).coherentTo ((rayDecode y.1).exitTime V) := h2.2.1.2
      rcases clock_cases (S := S) h3 with ⟨-, e, -⟩ | ⟨-, e, -⟩
      · have h4 := passive_off' h2.continuous_U h2.continuous_X hco hab (hb.trans e.le) hin
        show ((rayDecode y.1).U b + (rayDecode y.1).X b) -
          ((rayDecode y.1).U a + (rayDecode y.1).X a) =
            ∫ v in a..b, Real.cot ((rayDecode y.1).X v / 2)
        linarith
      · have e1 := e (stopT V R S y.1)
        rw [min_self] at e1
        have hb' : b ≤ S := hb.trans e1.le
        have : a = b := le_antisymm hab (hb'.trans hSa)
        subst this
        simp)
  filter_upwards [key, hR'] with y h1 h3 hS
  rcases clock_cases (S := S) h3 with ⟨-, e, -⟩ | ⟨e, -, -⟩
  · have e' : S + (stopQ V R S y : ℝ) = (rayDecode y.1).exitTime V := e
    rw [e'] at h1
    exact h1
  · exact absurd hS (not_le.2 e)

end Cut

/-- The equation from the cuts `-n` gives it from every cut. -/
theorem passiveUp_of_cuts {e : PlaneRay} {T : ℝ} (hX : Continuous e.X)
    (h : ∀ n : ℕ, -(n : ℝ) ≤ T →
      (∀ᵐ v ∂(volume.restrict (Ioc (-(n : ℝ)) T)), 0 < Real.sin (e.X v / 2)) ∧
      IntegrableOn (fun v => (Real.sin (e.X v / 2))⁻¹) (Ioc (-(n : ℝ)) T) ∧
      ∀ t ∈ Icc (-(n : ℝ)) T, (e.U t + e.X t) - (e.U (-(n : ℝ)) + e.X (-(n : ℝ))) =
        ∫ v in (-(n : ℝ))..t, Real.cot (e.X v / 2)) : PassiveUp e T := by
  intro S hS
  obtain ⟨n, hn⟩ := exists_nat_ge (-S)
  have hnS : -(n : ℝ) ≤ S := by linarith
  obtain ⟨h1, h2, h3⟩ := h n (hnS.trans hS)
  have hsub : Ioc S T ⊆ Ioc (-(n : ℝ)) T := Ioc_subset_Ioc_left hnS
  refine ⟨ae_restrict_of_ae_restrict_of_subset hsub h1, h2.mono_set hsub, fun t ht => ?_⟩
  have hi : IntegrableOn (fun v => Real.cot (e.X v / 2)) (Ioc (-(n : ℝ)) T) := by
    refine Integrable.mono' h2
      (GapContraction.measurable_cot'.comp (hX.measurable.div_const 2)).aestronglyMeasurable ?_
    filter_upwards [h1] with v hv
    rw [Real.norm_eq_abs, Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hv, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hv.le) (Real.abs_cos_le_one _)
  have hI : ∀ u ∈ Icc (-(n : ℝ)) T,
      IntervalIntegrable (fun v => Real.cot (e.X v / 2)) volume (-(n : ℝ)) u := fun u hu =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).2
      (hi.mono_set (Ioc_subset_Ioc_right hu.2))
  have mt : t ∈ Icc (-(n : ℝ)) T := ⟨hnS.trans ht.1, ht.2⟩
  have mS : S ∈ Icc (-(n : ℝ)) T := ⟨hnS, hS⟩
  rw [← intervalIntegral.integral_interval_sub_left (hI t mt) (hI S mS), ← h3 t mt, ← h3 S mS]
  ring

theorem kap_ne_zero (hp : p.good) (hρ : p.ρ ≠ 0) : kap p ≠ 0 := by
  have h1 := Real.sqrt_pos.2 hp.1
  unfold kap uco
  exact mul_ne_zero (mul_ne_zero four_ne_zero (cco_pos hp).ne')
    (div_ne_zero hρ (by positivity))

/-- **The separator of a charged seed is passive up to the exit.** -/
theorem passive_of_char (hp : p.good) (hρ : p.ρ ≠ 0) (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V))) {Q : Measure (RayPath × Fld ⊤)}
    {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} (h : PlaneChar p V Q Mh) :
    ∀ᵐ y ∂Q, PassiveUp (rayDecode y.1) ((rayDecode y.1).exitTime V) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  obtain ⟨r, hr⟩ := hVc.isBounded.subset_closedBall (0 : ℂ)
  have hr1 : points V ⊆ Metric.closedBall 0 (max r 1) :=
    subset_closure.trans (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hR : ∀ᵐ y ∂Q, (rayDecode y.1).exitTime V ≤ Real.log (max r 1) := by
    filter_upwards [h.adm] with y hy using
      adm_exit_le hy (lt_of_lt_of_le one_pos (le_max_right _ _)) hV0 hr1
  have key : ∀ n : ℕ, ∀ᵐ y ∂Q, _ := fun n => by
    obtain ⟨P, d, hP, hQP, hPQ, hdm, hdb, hdi, hd⟩ := exists_prob (h.fin (-(n : ℝ))) hQ
    exact hQP.ae_le (passive_cut h hR hPQ hdm hdb hdi hd hp (kap_ne_zero hp hρ))
  filter_upwards [ae_all_iff.2 key, h.adm] with y h1 h2
  exact passiveUp_of_cuts h2.continuous_X h1

end IGBlueprint.Lib.N22_1Chg
