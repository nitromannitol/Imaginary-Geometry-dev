import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_1ReferenceGraph
import IGBlueprint.Lib.N24_1MeasurableCut
import IGBlueprint.Lib.N24_5
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_1PairInitial
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.RMkStop
import QuantumZipper.Proofs.GFF.K3.MixedPoincare
import InteractingSLE.Spec.Sobolev.CondMean
import LQGMetric.Dimension.GMCCircle
import Mathlib.Topology.MetricSpace.Thickening

/-! # Node 24.1: `PlaneWindows p` from the disk opening graph (acyclic over `S24Window`)

Given `∀ q b C o, 0 < q → o.valid → ∀ J, DiskSurvival q b C o.a J → o.graph q b C J`,
this module proves the parameterized `PlaneWindows p` assertion completely strictly without
importing `IGBlueprint.S24Window`, so `IGBlueprint.S24Window` can instantiate `PlaneWindows p`
directly inside `theorem n24_1`'s proof body.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC QuantumZipper

/-! ### Smooth bumps and anchoring half-widths -/

/-- Existence of a smooth nonnegative compactly supported unit-mass bump inside any open interval. -/
theorem exists_smooth_bump_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo a b ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1 := by
  let c : ℝ := (a + b) / 2
  let d : ℝ := (b - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let B : ContDiffBump c := ⟨d / 4, d / 2, by linarith, by linarith⟩
  refine ⟨B.normed volume, B.contDiff_normed (n := ⊤), B.hasCompactSupport_normed, ?_,
    B.nonneg_normed, B.integral_normed⟩
  rw [B.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro y hy
  have h1 : c - d / 2 ≤ y := hy.1
  have h2 : y ≤ c + d / 2 := hy.2
  dsimp only [c, d] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- For any valid opening, there exists an anchoring half-width `δ > 0` keeping `[o.x - δ, o.x + δ]`
in the annulus `3R/2 < |y| < 2R` and disjoint from `o.word.marks`. -/
theorem exists_opening_halfWidth {o : Opening} (hv : o.valid) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks := by
  have hcl : IsClosed o.word.marks := by
    unfold Word.marks InteractingSLE.forceJumpSet
    exact (((finite_range _).union (finite_range _)).insert 0).isClosed
  set S := {y : ℝ | |y| ∈ Ioo (3 * o.R / 2) (2 * o.R)} ∩ o.word.marksᶜ
  have hS : IsOpen S := (isOpen_Ioo.preimage continuous_abs).inter hcl.isOpen_compl
  have hx : o.x ∈ S := ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS o.x hx
  refine ⟨ε / 2, by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-! ### Reciprocal entrance record set (acyclic via `RMkStop`) -/

def reciprocalWordSetLocal (ρ : ℝ) : Set CircleWord :=
  {a | a.data[1]? = none ∧ a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 1)})}

theorem measurableSet_reciprocalWordSetLocal (ρ : ℝ) :
    MeasurableSet (reciprocalWordSetLocal ρ) := by
  show MeasurableSet ((fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
    (fun a : CircleWord => a.data[0]?) ⁻¹' (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 1)}))
  refine ((RMk.measurable_getElem 1) ?_).inter ((RMk.measurable_getElem 0) ?_)
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
    exact measurable_snd (measurableSet_singleton _)

theorem eq_reciprocal_of_mem_local {ρ : ℝ} {a : CircleWord} (h : a ∈ reciprocalWordSetLocal ρ) :
    a = CircleWord.reciprocal a.w (RMk.headV a) ρ := by
  obtain ⟨h1, ⟨p, hp, h0⟩⟩ := h
  rcases a with ⟨w, l⟩
  rcases l with _ | ⟨p', _ | ⟨p'', l⟩⟩
  · simp at h0
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    obtain ⟨v, ρ', k⟩ := p
    have hp' : (ρ', k) = (ρ, 1) := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
    rfl
  · simp at h1

def reciprocalRecordSetLocal (ρ : ℝ) : Set CircleWord :=
  reciprocalWordSetLocal ρ ∩ {a | RMk.headV a + fullTurn - a.w ∈ Icc (0 : ℝ) fullTurn}

theorem measurableSet_reciprocalRecordSetLocal (ρ : ℝ) :
    MeasurableSet (reciprocalRecordSetLocal ρ) :=
  (measurableSet_reciprocalWordSetLocal ρ).inter
    (isClosed_Icc.measurableSet.preimage ((RMk.measurable_headV.add_const fullTurn).sub RMk.measurable_cw))

theorem initial_mem_reciprocalRecordSetLocal {e : PlaneRay} (he : e.generated) (ρ t : ℝ) :
    e.initial ρ t ∈ reciprocalRecordSetLocal ρ := by
  change CircleWord.reciprocal (e.w t) (e.v t) ρ ∈ reciprocalRecordSetLocal ρ
  refine ⟨⟨rfl, ⟨(e.v t, ρ, 1), rfl, rfl⟩⟩, ?_⟩
  have hX := ((he t).2.2.2 t le_rfl).1
  change e.v t + fullTurn - e.w t ∈ Icc (0 : ℝ) fullTurn
  unfold PlaneRay.v
  exact ⟨by linarith [hX.2], by linarith [hX.1]⟩

/-! ### Bank test support, mass, mean, and Dirichlet variance -/

private def bankFunParam (ψ_h ψ_v : ℝ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  ψ_h z.re * (2 : ℝ) ^ n * ψ_v ((2 : ℝ) ^ n * z.im)

private theorem tsupport_bankFunParam (ψ_h ψ_v : ℝ → ℝ) (n : ℕ) :
    tsupport (bankFunParam ψ_h ψ_v n) ⊆
      {z : ℂ | z.re ∈ tsupport ψ_h ∧ (2 : ℝ) ^ n * z.im ∈ tsupport ψ_v} := by
  have hc1 : IsClosed {z : ℂ | z.re ∈ tsupport ψ_h} :=
    (isClosed_tsupport ψ_h).preimage Complex.continuous_re
  have hc2 : IsClosed {z : ℂ | (2 : ℝ) ^ n * z.im ∈ tsupport ψ_v} :=
    (isClosed_tsupport ψ_v).preimage (continuous_const.mul Complex.continuous_im)
  refine closure_minimal (fun z hz => ⟨?_, ?_⟩) (hc1.inter hc2)
  · by_contra h; apply hz; unfold bankFunParam
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
  · by_contra h; apply hz; unfold bankFunParam
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

private theorem integral_bankFunParam {ψ_h ψ_v : ℝ → ℝ}
    (hψh : ∫ x, ψ_h x = 1) (hψv : ∫ y, ψ_v y = 1) (n : ℕ) :
    ∫ z, bankFunParam ψ_h ψ_v n z = 1 := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have e1 : (∫ z, bankFunParam ψ_h ψ_v n z) =
      ∫ q : ℝ × ℝ, ψ_h q.1 * ((2 : ℝ) ^ n * ψ_v ((2 : ℝ) ^ n * q.2)) := by
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
    congr 1; funext z; simp only [bankFunParam, Complex.measurableEquivRealProd_apply]; ring
  rw [e1, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (f := ψ_h) (g := fun y => (2 : ℝ) ^ n * ψ_v ((2 : ℝ) ^ n * y)), hψh,
    one_mul, integral_const_mul, Measure.integral_comp_mul_left (fun y => ψ_v y), hψv]
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [abs_inv, abs_of_pos hd, smul_eq_mul, mul_one, mul_inv_cancel₀ hd.ne']

private theorem eventually_bankTest_param {o : Opening} {δ : ℝ} (hδ : 0 < δ)
    (hδ_ann : ∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R))
    {ψ_h ψ_v : ℝ → ℝ}
    (hψhc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_h) (hψhcs : HasCompactSupport ψ_h)
    (hψhsub : tsupport ψ_h ⊆ Ioo (o.x - δ) (o.x + δ)) (hψhmass : ∫ x, ψ_h x = 1)
    (hψvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_v) (hψvcs : HasCompactSupport ψ_v)
    (hψvsub : tsupport ψ_v ⊆ Ioo (1 / 2) 1) (hψvmass : ∫ y, ψ_v y = 1) :
    ∀ᶠ n : ℕ in atTop,
      (∀ z, asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n) z = bankFunParam ψ_h ψ_v n z) ∧
      mass (asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n)) = 1 := by
  have hK : IsCompact (tsupport ψ_h) := hψhcs
  have hK_lt : ∃ M : ℝ, M < 2 * o.R ∧ ∀ x ∈ tsupport ψ_h, |x| ≤ M := by
    by_cases hne : (tsupport ψ_h).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_abs.continuousOn
      have hx₀_lt : |x₀| < 2 * o.R := (hδ_ann x₀ (Ioo_subset_Icc_self (hψhsub hx₀))).2
      exact ⟨|x₀|, hx₀_lt, fun x hx => hmax hx⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      have hpos : 0 < 2 * o.R := by
        have h := hδ_ann o.x ⟨by linarith, by linarith⟩
        linarith [abs_nonneg o.x, h.2]
      exact ⟨0, hpos, fun x hx => by simp [hne] at hx⟩
  obtain ⟨M, hM_lt, hM_le⟩ := hK_lt
  have hgap : 0 < 2 * o.R - M := by linarith
  have hp : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hp.eventually (eventually_lt_nhds hgap)] with n hn
  have hd : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bankFunParam ψ_h ψ_v n) :=
    ((hψhc.comp Complex.reCLM.contDiff).mul contDiff_const).mul
      (hψvc.comp (contDiff_const.mul Complex.imCLM.contDiff))
  have hcs : HasCompactSupport (bankFunParam ψ_h ψ_v n) := by
    have hcomp_prod : IsCompact (tsupport ψ_h ×ˢ ((fun y : ℝ => ((2 : ℝ) ^ n)⁻¹ * y) '' tsupport ψ_v)) :=
      hψhcs.prod (hψvcs.image (continuous_const.mul continuous_id))
    have hcomp_C : IsCompact (Complex.equivRealProdCLM.symm ''
        (tsupport ψ_h ×ˢ ((fun y : ℝ => ((2 : ℝ) ^ n)⁻¹ * y) '' tsupport ψ_v))) :=
      hcomp_prod.image Complex.equivRealProdCLM.symm.continuous
    refine HasCompactSupport.of_support_subset_isCompact hcomp_C fun z hz => ?_
    have hz' := tsupport_bankFunParam ψ_h ψ_v n (subset_tsupport _ hz)
    refine ⟨(z.re, z.im), ⟨hz'.1, (2 : ℝ) ^ n * z.im, hz'.2, ?_⟩, ?_⟩
    · dsimp only; rw [inv_mul_cancel_left₀ hd.ne']
    · exact Complex.ext rfl rfl
  have hsub : tsupport (bankFunParam ψ_h ψ_v n) ⊆ points (hCap (2 * o.R)) := by
    intro z hz
    have hz' := tsupport_bankFunParam ψ_h ψ_v n hz
    have hv := hψvsub hz'.2
    have hy_pos : 0 < z.im := pos_of_mul_pos_right (by linarith [hv.1]) hd.le
    have hy_lt : z.im < ((2 : ℝ) ^ n)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hd]; linarith [hv.2]
    have hnorm_lt : ‖z‖ < 2 * o.R := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
        calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by congr 1; exact (Complex.re_add_im z).symm
          _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |z.re| + |z.im| := by simp
      have h2 := hM_le z.re hz'.1
      rw [abs_of_pos hy_pos] at h1
      linarith
    have hopen : IsOpen (halfDisk (2 * o.R)) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
    change z ∈ interior (halfDisk (2 * o.R))
    rw [hopen.interior_eq]
    exact ⟨hy_pos, by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt⟩
  have heq : ∀ z, asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n) z = bankFunParam ψ_h ψ_v n z :=
    N4_7Inv.asTest_apply_of (bankFunParam ψ_h ψ_v n) hsm hcs hsub
  refine ⟨heq, ?_⟩
  unfold mass
  simp_rw [heq]
  exact integral_bankFunParam hψhmass hψvmass n

private theorem bank_integral_tendsto_zero_param {o : Opening} {δ : ℝ} (hδ : 0 < δ)
    (hδ_ann : ∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R))
    {ψ_h ψ_v : ℝ → ℝ}
    (hψhc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_h) (hψhcs : HasCompactSupport ψ_h)
    (hψhsub : tsupport ψ_h ⊆ Ioo (o.x - δ) (o.x + δ)) (hψhnon : ∀ x, 0 ≤ ψ_h x) (hψhmass : ∫ x, ψ_h x = 1)
    (hψvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_v) (hψvcs : HasCompactSupport ψ_v)
    (hψvsub : tsupport ψ_v ⊆ Ioo (1 / 2) 1) (hψvnon : ∀ y, 0 ≤ ψ_v y) (hψvmass : ∫ y, ψ_v y = 1)
    {f : ℂ → ℝ} (hlim : ∀ x ∈ tsupport ψ_h, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z * asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n) z) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := Complex.ofReal '' tsupport ψ_h
  have hK : IsCompact K := hψhcs.image Complex.continuous_ofReal
  let W := {z : ℂ | ∃ r > 0, ∀ w ∈ ball z r ∩ H, |f w| < ε / 2}
  have hWo : IsOpen W := by
    apply isOpen_iff_mem_nhds.2
    intro z ⟨r, hr, h⟩
    refine mem_of_superset (ball_mem_nhds z (show 0 < r / 2 by positivity)) fun w hw =>
      ⟨r / 2, by positivity, fun v hv => h v ⟨?_, hv.2⟩⟩
    exact mem_ball.2 ((dist_triangle v w z).trans_lt (by linarith [mem_ball.1 hw, mem_ball.1 hv.1]))
  have hKW : K ⊆ W := by
    rintro z ⟨x, hx, rfl⟩
    have h := hlim x hx
    rw [Metric.tendsto_nhdsWithin_nhds] at h
    obtain ⟨r, hr, h⟩ := h (ε / 2) (by positivity)
    exact ⟨r, hr, fun w hw => by simpa [Real.dist_eq] using h hw.2 hw.1⟩
  obtain ⟨r, hr, hrcov⟩ := hK.exists_thickening_subset_open hWo hKW
  have hp : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hevent := (eventually_bankTest_param hδ hδ_ann hψhc hψhcs hψhsub hψhmass
    hψvc hψvcs hψvsub hψvmass).and (hp.eventually (eventually_lt_nhds hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨⟨he, hm⟩, hsmall⟩
  let φ := asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n)
  have hφ_eq : (φ : ℂ → ℝ) = bankFunParam ψ_h ψ_v n := funext he
  have hφnon (z : ℂ) : 0 ≤ φ z := by
    change 0 ≤ (φ : ℂ → ℝ) z
    rw [hφ_eq]
    exact mul_nonneg (mul_nonneg (hψhnon _) (by positivity)) (hψvnon _)
  have hφsupp (z : ℂ) (hz : z ∈ tsupport (φ : ℂ → ℝ)) : |f z| < ε / 2 := by
    rw [hφ_eq] at hz
    obtain ⟨hre, him⟩ := tsupport_bankFunParam ψ_h ψ_v n hz
    have hband := hψvsub him
    have hd : 0 < (2 : ℝ) ^ n := by positivity
    have hy : 0 < z.im := pos_of_mul_pos_right (by linarith [hband.1]) hd.le
    have hy' : z.im ≤ ((2 : ℝ) ^ n)⁻¹ := by rw [← one_div, le_div_iff₀ hd]; nlinarith [hband.2]
    have hdist : dist z (z.re : ℂ) = z.im := by
      rw [dist_eq_norm]
      have heq : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I, mul_one]
    have hzW : z ∈ W := hrcov (mem_thickening_iff.2 ⟨z.re, ⟨z.re, hre, rfl⟩, by rw [hdist]; exact hy'.trans_lt hsmall⟩)
    obtain ⟨ρ, hρ, hf⟩ := hzW
    exact hf z ⟨mem_ball_self hρ, hy⟩
  have hint : Integrable (fun z => ε / 2 * φ z) :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  have hbound : ∀ᵐ z ∂(volume : Measure ℂ), ‖f z * φ z‖ ≤ ε / 2 * φ z := Eventually.of_forall fun z => by
    by_cases h : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφnon z)]
      exact mul_le_mul_of_nonneg_right (hφsupp z h).le (hφnon z)
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, norm_zero]
  have h := norm_integral_le_of_norm_le hint hbound
  rw [integral_const_mul, show ∫ z, φ z = 1 from hm, mul_one] at h
  rw [dist_zero_right]
  exact h.trans_lt (by linarith)

/-! ### Reciprocal opening boundary mean calibration (acyclic) -/

private theorem seed_r_eq (p : Seed) : p.r = π * (2 + p.ρ) / Real.sqrt p.q := by
  unfold Seed.r lam InteractingSLE.sleLambda
  ring

private theorem reciprocal_boundary_mean_local {p : Seed} (hp : p.good) (U X : ℝ)
    (hX : X ∈ Icc 0 fullTurn) {x : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hne : x ≠ fullTurn - X) :
    (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C (cis (x - U)) =
      p.C - p.r / fullTurn * (x - U) + p.r / 2 + (if x < fullTurn - X then 0 else p.ρ * π / Real.sqrt p.q) := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have hword := congrFun (N21_1.harmonic_cis (CircleWord.reciprocal (-U) (-(U + X)) p.ρ) p.q p.C) (x - U)
  have hdriver : N21_1.A x = x / 2 - π / 2 := by
    have h := N21_1.A_eq_of (θ := x) (k := 0) (by simpa [fullTurn] using hx)
    simpa using h
  have hforce : N21_1.A (x + X) = (x + X) / 2 - π / 2 - (if x < fullTurn - X then 0 else π) := by
    by_cases hh : x < fullTurn - X
    · have h := N21_1.A_eq_of (θ := x + X) (k := 0) (by
        simp only [Int.cast_zero, mul_zero, sub_zero, mem_Ioo]
        unfold fullTurn at hx hh hX
        exact ⟨by linarith [hx.1, hX.1], by linarith⟩)
      simpa [hh] using h
    · have hh' : fullTurn - X < x := lt_of_le_of_ne (le_of_not_gt hh) hne.symm
      have h := N21_1.A_eq_of (θ := x + X) (k := 1) (by
        simp only [Int.cast_one, mul_one, mem_Ioo]
        unfold fullTurn at hx hh' hX
        exact ⟨by linarith, by linarith [hx.2, hX.2]⟩)
      rw [if_neg hh]
      linarith
  have hs1 : (∑ i, (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).ρ i *
      (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).v i) = p.ρ * (-(U + X)) := by
    change (∑ _i : Fin 1, p.ρ * (-(U + X))) = _; simp
  have hs2 : (∑ i, (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).ρ i / Real.sqrt p.q *
      N21_1.A (x - U - (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).v i)) =
      p.ρ / Real.sqrt p.q * N21_1.A (x + X) := by
    change (∑ _i : Fin 1, p.ρ / Real.sqrt p.q * N21_1.A (x - U - (-(U + X)))) = _
    rw [Fin.sum_univ_one, show x - U - (-(U + X)) = x + X by ring]
  rw [show (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C (cis (x - U)) = _ from hword,
    hs1, hs2]
  simp only [CircleWord.reciprocal, show x - U - (-U) = x by ring, hdriver, hforce]
  rw [seed_r_eq p]
  unfold fullTurn
  split_ifs <;> (field_simp [hs.ne', Real.pi_ne_zero]; ring)

private theorem heights_at_unforced_local {o : Opening} (ho : o.unforced) (q : ℝ) :
    o.word.heights q o.x = if o.x < 0 then -lam q else lam q := by
  by_cases hx : o.x < 0
  · have hnil : o.word.left = [] := by
      unfold Opening.word
      have hp : ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter fun i =>
          decide (o.pivot < o.a.gap i)) = [] := by
        refine List.filter_eq_nil_iff.2 fun i _ h => ?_
        exact (not_lt_of_gt hx) ((ho i).2 (of_decide_eq_true h))
      simp [hp]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos hx, if_pos hx]
    have : IsEmpty (Fin o.word.left.length) := by rw [hnil]; change IsEmpty (Fin 0); infer_instance
    simp [lam, InteractingSLE.sleLambda]
  · have hnil : o.word.right = [] := by
      unfold Opening.word
      have hp : ((List.ofFn (fun i : o.a.Idx => i)).filter fun i =>
          decide (o.a.gap i < o.pivot)) = [] := by
        refine List.filter_eq_nil_iff.2 fun i _ h => ?_
        exact hx ((ho i).1 (of_decide_eq_true h))
      simp [hp]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_neg hx, if_neg hx]
    have : IsEmpty (Fin o.word.right.length) := by rw [hnil]; change IsEmpty (Fin 0); infer_instance
    simp [lam, InteractingSLE.sleLambda]

private theorem anchor_interval_sign_local {o : Opening} (hv : o.valid) {δ : ℝ} (hδ : 0 < δ)
    (hδ_ann : ∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R))
    {u : ℝ} (hu : u ∈ Ioo (o.x - δ) (o.x + δ)) :
    |u| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ (u < 0 ↔ o.x < 0) := by
  have hu' := hδ_ann u ⟨hu.1.le, hu.2.le⟩
  have hno : (0 : ℝ) ∉ Ioo (o.x - δ) (o.x + δ) := by
    intro h
    have hzero := (hδ_ann 0 ⟨h.1.le, h.2.le⟩).1
    rw [abs_zero] at hzero
    linarith [hv.2.1]
  have hx : o.x ∈ Ioo (o.x - δ) (o.x + δ) := ⟨by linarith, by linarith⟩
  refine ⟨hu', ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · by_contra! h; exact hno ⟨hu.1.trans hh, lt_of_le_of_lt h hx.2⟩
  · by_contra! h; exact hno ⟨hx.1.trans hh, lt_of_le_of_lt h hu.2⟩

private theorem opening_real_mean_eq_local {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hv : (PlaneTurn.before (-U) (-(U + X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U + X)) p.ρ z R x).unforced)
    (hδ_ann : ∀ y ∈ Icc (x - δ) (x + δ), |y| ∈ Ioo (3 * R / 2) (2 * R))
    {u : ℝ} (hmem : u ∈ Ioo (x - δ) (x + δ)) :
    let o := PlaneTurn.before (-U) (-(U + X)) p.ρ z R x
    o.a.harmonic p.q p.C (o.f (u : ℂ)) + o.correction p.q p.b (u : ℂ) = o.word.heights p.q o.x := by
  intro o
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  obtain ⟨ha, hsign⟩ := anchor_interval_sign_local hv hδ hδ_ann hmem
  have huI : u ∈ Ioo (-(3 * o.R)) (3 * o.R) := abs_lt.1 (ha.2.trans (by linarith))
  let θ := (o.lift (u : ℂ)).im + U
  obtain ⟨hmono, h0, hgap⟩ := opening_real_gap o hR hz
  obtain ⟨hreal, hcis, hder⟩ := opening_real_arguments o hR hz u huI
  obtain ⟨hpiv, hpiv'⟩ := opening_pivot_spec o (by linarith)
  have haw : o.a.w = -U := rfl
  have hθgap : θ ∈ Ioo (o.pivot - fullTurn) o.pivot := by
    have hg := hgap u huI; dsimp only at hg; rw [haw, sub_neg_eq_add] at hg; exact hg
  have h0I : (0 : ℝ) ∈ Ioo (-(3 * o.R)) (3 * o.R) := ⟨by linarith, by linarith⟩
  have hθpos : 0 < u → 0 < θ := fun hh => by
    have h := hmono h0I huI hh; dsimp only at h h0; rw [h0, haw, sub_neg_eq_add] at h; exact h
  have hθneg : u < 0 → θ < 0 := fun hh => by
    have h := hmono huI h0I hh; dsimp only at h h0; rw [h0, haw, sub_neg_eq_add] at h; exact h
  have hcut : o.a.gap (0 : Fin 1) = fullTurn - X := by
    change -(U + X) + 2 * π * ((1 : ℤ) : ℝ) - (-U) = _
    unfold fullTurn; push_cast; ring
  have hcutne : fullTurn - X ≠ o.pivot := by
    intro he
    have hmark := hv.2.2.2.1 (0 : Fin 1)
    change cis (-(U + X)) ≠ o.poleImage at hmark
    apply hmark
    rw [← hpiv', ← he, haw, show -U + (fullTurn - X) = -(U + X) + fullTurn by ring]
    unfold fullTurn
    rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa using N21_2.cis_int 1, mul_one]
  have hcoef : o.a.strength p.q - chi p.q = p.r / fullTurn := by
    unfold CircleWord.strength CircleWord.total
    change chi p.q + (2 + (∑ _i : Fin 1, p.ρ)) / (2 * Real.sqrt p.q) - chi p.q = _
    simp only [Fin.sum_univ_one]
    rw [seed_r_eq]
    unfold fullTurn
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hp.1).ne']
    ring
  have ho : o.a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ := rfl
  have hcorr : o.correction p.q p.b (u : ℂ) = p.r / fullTurn * (o.lift (u : ℂ)).im - chi p.q * (π / 2) := by
    unfold Opening.correction
    rw [hreal, hder]
    linear_combination (o.lift (u : ℂ)).im * hcoef
  rw [hcorr, heights_at_unforced_local hu]
  have hq := Real.sqrt_pos.2 hp.1
  by_cases hxneg : x < 0
  · have huneg : u < 0 := hsign.mpr hxneg
    have hθn := hθneg huneg
    have hcutlt : fullTurn - X < o.pivot :=
      lt_of_le_of_ne (le_of_not_gt fun hh => (not_lt_of_ge hxneg.le) ((hu (0 : Fin 1)).2 (by rwa [hcut]))) hcutne
    have hgap' : θ + fullTurn ∈ Ioo 0 fullTurn := ⟨by linarith [hθgap.1, hpiv.1], by linarith⟩
    have hside : fullTurn - X < θ + fullTurn := by linarith [hθgap.1]
    have hf : o.f (u : ℂ) = cis (θ + fullTurn - U) := by
      rw [hcis, show θ + fullTurn - U = (o.lift (u : ℂ)).im + fullTurn by dsimp [θ]; ring]
      unfold fullTurn
      rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa using N21_2.cis_int 1, mul_one]
    rw [ho, hf, reciprocal_boundary_mean_local hp U X hX hgap' (ne_of_gt hside),
      if_neg (not_lt_of_gt hside), if_pos hxneg]
    rw [show lam p.q = π / Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [seed_r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne', Real.pi_ne_zero]
    ring
  · have hup : 0 < u := by
      have h := ha.1
      have hn : ¬ u < 0 := fun hu' => hxneg (hsign.mp hu')
      rw [abs_of_nonneg (le_of_not_gt hn)] at h
      linarith
    have hθp := hθpos hup
    have hcutgt : o.pivot < fullTurn - X :=
      lt_of_le_of_ne (le_of_not_gt fun hh => hxneg ((hu (0 : Fin 1)).1 (by rwa [hcut]))) hcutne.symm
    have hgap' : θ ∈ Ioo 0 fullTurn := ⟨hθp, hθgap.2.trans hpiv.2⟩
    have hside : θ < fullTurn - X := hθgap.2.trans hcutgt
    have hf : o.f (u : ℂ) = cis (θ - U) := by rw [hcis]; congr 1; dsimp [θ]; ring
    rw [ho, hf, reciprocal_boundary_mean_local hp U X hX hgap' hside.ne,
      if_pos hside, if_neg hxneg]
    rw [show lam p.q = π / Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [seed_r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne', Real.pi_ne_zero]
    ring

private theorem harmonic_continuousAt_cis_local (a : CircleWord) (q C θ : ℝ)
    (hw : cis θ ≠ cis a.w) (hv : ∀ i, cis θ ≠ cis (a.v i)) :
    ContinuousAt (a.harmonic q C) (cis θ) := by
  have hc (w : ℝ) (hne : cis θ ≠ cis w) :
      ContinuousAt (fun z : ℂ => (1 - z * cis (-w)).arg) (cis θ) := by
    have hn : cis θ * cis (-w) ≠ 1 := by
      intro he
      have he' := congrArg (fun z : ℂ => z * cis w) he
      rw [mul_assoc, ← N21_2.cis_add, neg_add_cancel, show cis 0 = 1 by simp [cis], mul_one, one_mul] at he'
      exact hne he'
    have hnorm : ‖cis θ * cis (-w)‖ = 1 := by
      rw [norm_mul, show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        show ‖cis (-w)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
    have hre : (cis θ * cis (-w)).re < 1 := by
      have hl := Complex.re_le_norm (cis θ * cis (-w))
      rw [hnorm] at hl
      refine lt_of_le_of_ne hl fun he => ?_
      have hs := Complex.sq_norm (cis θ * cis (-w))
      rw [Complex.normSq_apply, hnorm, he] at hs
      have hi : (cis θ * cis (-w)).im = 0 := by nlinarith
      exact hn (Complex.ext (by simpa using he) (by simpa using hi))
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using sub_pos.2 hre)))).comp
      (continuousAt_const.sub (continuous_id.continuousAt.mul continuousAt_const))
  unfold CircleWord.harmonic
  exact (continuousAt_const.sub (continuousAt_const.mul (hc _ hw))).sub
    (tendsto_finset_sum _ fun i _ => (continuousAt_const.mul (hc _ (hv i))).tendsto)

/-! ### Dirichlet energy bound and almost-sure bank reading (acyclic) -/

private theorem vertical_energy_bound_local {f : ℂ → ℝ} (hf : f ∈ zeroSpace QuantumZipper.H)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal z.im *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨z.re, t⟩‖ ^ 2) := by
  have hpos : 0 < z.im := hz
  have hdiff := hf.1.differentiable (by simp)
  have hcf := hf.1.continuous_fderiv (by simp)
  let γ := fun t : ℝ => (z.re : ℂ) + (t : ℂ) * Complex.I
  have hγc : Continuous γ := by fun_prop
  have hγd (t : ℝ) : HasDerivAt γ Complex.I t := by
    simpa [γ] using (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ))
  have hγeq (t : ℝ) : γ t = ⟨z.re, t⟩ := Complex.ext (by simp [γ]) (by simp [γ])
  have hzero : f (γ 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hf.2.2 h
    simpa [γ, QuantumZipper.H] using this
  have hγz : γ z.im = z := by rw [hγeq]
  let φ' := fun t => fderiv ℝ f (γ t) Complex.I
  have hφc : Continuous φ' := (hcf.comp hγc).clm_apply continuous_const
  have hderiv (t : ℝ) : HasDerivAt (fun t => f (γ t)) (φ' t) t :=
    (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)
  have hftc : ∫ t in (0 : ℝ)..z.im, φ' t = f z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hφc.intervalIntegrable _ _),
      hγz, hzero, sub_zero]
  have hφle (t : ℝ) : φ' t ^ 2 ≤ ‖fderiv ℝ f (γ t)‖ ^ 2 := by
    have h := (fderiv ℝ f (γ t)).le_opNorm Complex.I
    have hh : |φ' t| ≤ ‖fderiv ℝ f (γ t)‖ := by simpa [φ', Real.norm_eq_abs] using h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hgc : Continuous (fun t => ‖fderiv ℝ f (γ t)‖ ^ 2) := (hcf.comp hγc).norm.pow 2
  have hreal : f z ^ 2 ≤ z.im * ∫ t in (0 : ℝ)..z.im, ‖fderiv ℝ f (γ t)‖ ^ 2 := by
    rw [← hftc]
    refine (QuantumZipper.K3.mixedPoincare_cs hφc hpos).trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    exact intervalIntegral.integral_mono_on hpos.le ((hφc.pow 2).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) fun t _ => hφle t
  have hlin : ENNReal.ofReal (∫ t in (0 : ℝ)..z.im, ‖fderiv ℝ f (γ t)‖ ^ 2) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨z.re, t⟩‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hpos.le, ofReal_integral_eq_lintegral_ofReal
      (hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun t => sq_nonneg _)]
    simp_rw [hγeq]
    exact lintegral_mono_set (fun t ht => ht.1)
  calc
    ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (z.im * ∫ t in (0 : ℝ)..z.im, ‖fderiv ℝ f (γ t)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal z.im * ENNReal.ofReal (∫ t in (0 : ℝ)..z.im, ‖fderiv ℝ f (γ t)‖ ^ 2) :=
      ENNReal.ofReal_mul hpos.le
    _ ≤ _ := by gcongr

private theorem vertical_energy_integral_local {f : ℂ → ℝ} (hf : f ∈ zeroSpace QuantumZipper.H) :
    (∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨x, t⟩‖ ^ 2)) =
      ENNReal.ofReal (∫ z in QuantumZipper.H, ‖fderiv ℝ f z‖ ^ 2) := by
  have hc : Continuous (fun z => ‖fderiv ℝ f z‖ ^ 2) := (hf.1.continuous_fderiv (by simp)).norm.pow 2
  have hcs : HasCompactSupport (fun z => ‖fderiv ℝ f z‖ ^ 2) :=
    (hf.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  let E := fun z : ℂ => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  let F := QuantumZipper.H.indicator E
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp hc.measurable).indicator QuantumZipper.isOpen_H.measurableSet
  have hFm' : Measurable fun p : ℝ × ℝ => F ⟨p.1, p.2⟩ :=
    hFm.comp Complex.measurableEquivRealProd.symm.measurable
  rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs).integrableOn
    (Eventually.of_forall fun z => sq_nonneg _), ← lintegral_indicator QuantumZipper.isOpen_H.measurableSet]
  change (∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), E ⟨x, t⟩) = ∫⁻ z, F z
  have he (x : ℝ) : (∫⁻ t in Ioi (0 : ℝ), E ⟨x, t⟩) = ∫⁻ t, F ⟨x, t⟩ := by
    rw [← lintegral_indicator measurableSet_Ioi]; rfl
  simp_rw [he]
  rw [← lintegral_prod _ hFm'.aemeasurable, ← Measure.volume_eq_prod]
  exact Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F

private theorem separated_bank_cov_le_local {ψ η : ℝ → ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x, 0 ≤ ψ x) (hη : ∀ y, 0 ≤ η y)
    (hψmass : ∫ x, ψ x = 1) (hηmass : ∫ y, η y = 1)
    {M ε : ℝ} (hM : ∀ x, ψ x ≤ M) (hε : 0 < ε)
    (hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ ε) :
    0 ≤ zeroGFFTestCov QuantumZipper.H (fun z => ψ z.re * η z.im) (fun z => ψ z.re * η z.im) ∧
      zeroGFFTestCov QuantumZipper.H (fun z => ψ z.re * η z.im) (fun z => ψ z.re * η z.im) ≤ 2 * π * ε * M := by
  let φ := fun z : ℂ => ψ z.re * η z.im
  have hM0 : 0 ≤ M := (hψ 0).trans (hM 0)
  have hφ0 (z : ℂ) : 0 ≤ φ z := mul_nonneg (hψ _) (hη _)
  have hφc : Continuous φ := (hψc.comp Complex.continuous_re).mul (hηc.comp Complex.continuous_im)
  have hmass : ∫ z, φ z = 1 := by
    have he : (∫ z, φ z) = ∫ p : ℝ × ℝ, ψ p.1 * η p.2 := by
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      rfl
    rw [he, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul, hψmass, hηmass, one_mul]
  have hφi : Integrable φ := by
    by_contra hn; rw [integral_undef hn] at hmass; norm_num at hmass
  let ν := testMeasPos φ
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change (volume.withDensity fun z => ENNReal.ofReal (φ z)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφi (Eventually.of_forall hφ0), hmass, ENNReal.ofReal_one]
  haveI := hν
  have hηi : Integrable η := by
    by_contra hn; rw [integral_undef hn] at hηmass; norm_num at hηmass
  have hηlin : ∫⁻ y, ENNReal.ofReal (η y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hηi (Eventually.of_forall hη), hηmass, ENNReal.ofReal_one]
  have hdim (f : ℂ → ℝ) (hf : f ∈ zeroSpace QuantumZipper.H) :
      ENNReal.ofReal ((∫ z, f z ∂ν) ^ 2) ≤ ENNReal.ofReal (2 * π * ε * M * dirichletEnergyOn QuantumZipper.H f) := by
    have hJ := InteractingSLE.Sobolev.ofReal_sq_integral_le_prob ν hf.1.continuous.measurable
    let Q := fun x : ℝ => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨x, t⟩‖ ^ 2)
    have hQc : Measurable Q := by
      have hc := (hf.1.continuous_fderiv (by simp)).norm.pow 2
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1, p.2⟩‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hc.measurable.comp Complex.measurableEquivRealProd.symm.measurable)
      exact hm.lintegral_prod_right'
    have hpoint (z : ℂ) : ENNReal.ofReal (φ z) * ENNReal.ofReal (f z ^ 2) ≤
        (ENNReal.ofReal (ε * M) * Q z.re) * ENNReal.ofReal (η z.im) := by
      by_cases he : η z.im = 0
      · simp [φ, he]
      obtain ⟨hz0, hzε⟩ := hηsupp _ he
      have hzH : z ∈ QuantumZipper.H := hz0
      have hE := vertical_energy_bound_local hf hzH
      calc
        ENNReal.ofReal (φ z) * ENNReal.ofReal (f z ^ 2) =
            ENNReal.ofReal (ψ z.re) * ENNReal.ofReal (η z.im) * ENNReal.ofReal (f z ^ 2) := by
          dsimp [φ]; rw [ENNReal.ofReal_mul (hψ _)]
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (η z.im) * (ENNReal.ofReal ε * Q z.re) := by
          gcongr
          · exact hM _
          · exact hE.trans (by gcongr)
        _ = _ := by rw [ENNReal.ofReal_mul hε.le]; ac_rfl
    have hI : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂ν) ≤ ENNReal.ofReal (ε * M) * (∫⁻ x, Q x) := by
      change (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂(volume.withDensity fun z => ENNReal.ofReal (φ z))) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul _
        (f := fun z => ENNReal.ofReal (φ z)) (ENNReal.measurable_ofReal.comp hφc.measurable)
        (g := fun z => ENNReal.ofReal (f z ^ 2)) (ENNReal.measurable_ofReal.comp (hf.1.continuous.pow 2).measurable)]
      refine (lintegral_mono hpoint).trans_eq ?_
      have hp := Complex.volume_preserving_equiv_real_prod
      rw [← hp.symm.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
      change (∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (ε * M) * Q p.1) * ENNReal.ofReal (η p.2)) = _
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_prod_mul (f := fun x => ENNReal.ofReal (ε * M) * Q x)
          (g := fun y => ENNReal.ofReal (η y)) ((hQc.const_mul _).aemeasurable)
          (ENNReal.measurable_ofReal.comp hηc.measurable).aemeasurable,
        hηlin, mul_one, lintegral_const_mul _ hQc]
    have hQint := vertical_energy_integral_local hf
    change (∫⁻ x, Q x) = _ at hQint
    refine hJ.trans (hI.trans_eq ?_)
    rw [hQint, ← ENNReal.ofReal_mul (mul_nonneg hε.le hM0)]
    congr 1; unfold dirichletEnergyOn; field_simp
  have hdual : dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) ν ≤ ENNReal.ofReal (2 * π * ε * M) := by
    unfold dualNormSq
    refine iSup₂_le fun f hf => ?_
    have he := hdim f hf.1
    have hE := hf.2
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * π * ε * M * dirichletEnergyOn QuantumZipper.H f)).1 he
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 hreal)
  have hneg : testMeasNeg φ = 0 := by
    unfold testMeasNeg
    have he : (fun z => ENNReal.ofReal (-φ z)) = 0 := by
      funext z; exact ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hφ0 z))
    rw [he, withDensity_zero]
  have hzero : dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) (0 : Measure ℂ) = 0 := by simp [dualNormSq]
  have hcov : zeroGFFTestCov QuantumZipper.H φ φ = (dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) ν).toReal := by
    unfold zeroGFFTestCov
    rw [hneg]
    change dualCov _ _ ν ν - dualCov _ _ ν 0 - dualCov _ _ 0 ν + dualCov _ _ 0 0 = _
    rw [LQGMetric.dualCov_self_eq]
    simp [dualCov, hzero]
  rw [hcov]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono (by simp) hdual).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩

private theorem ae_zero_of_summable_second_moments_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (hL : ∀ n, Integrable (fun ω => Y n ω ^ 2) P)
    (hs : Summable (fun n => ∫ ω, Y n ω ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  let A := fun n (ω : Ω) => ENNReal.ofReal (Y n ω ^ 2)
  have hA (n : ℕ) : Measurable (A n) := ((hY n).pow_const 2).ennreal_ofReal
  have hI (n : ℕ) : ∫⁻ ω, A n ω ∂P = ENNReal.ofReal (∫ ω, Y n ω ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hL n) (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hsum : (∫⁻ ω, ∑' n, A n ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hA n).aemeasurable)]
    simp_rw [hI]
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_
    have hn (n : ℕ) : 0 ≤ ∫ ω, Y n ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    simpa only [Real.coe_toNNReal', max_eq_left (hn _)] using hs
  have hfinite := ae_lt_top (Measurable.ennreal_tsum hA) hsum
  filter_upwards [hfinite] with ω hω
  have hs' : Summable (fun n => Y n ω ^ 2) := by
    have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hω.ne
    simpa only [Real.coe_toNNReal', max_eq_left (sq_nonneg _)] using h
  have hlim := hs'.tendsto_atTop_zero
  have ht : Tendsto (fun n => Real.sqrt (Y n ω ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_apply, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using ht

private theorem ae_centered_gff_geometric_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {g : Ω → Fld U} {m : ℂ → ℝ} (hg : GFF P g m)
    (φ : ℕ → Test U) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ᶠ n in atTop, greenCov (points U) (φ n) (φ n) ≤ C * ((1 / 2 : ℝ) ^ n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => g ω (φ n) - ∫ z, m z * φ n z) atTop (𝓝 0) := by
  let X := fun (ψ : Test U) ω => g ω ψ - ∫ z, m z * ψ z
  have hX : IsZBGFFProcess U X P := hg.2.2
  have hL (n : ℕ) : Integrable (fun ω => X (φ n) ω ^ 2) P :=
    (hX.gaussian.hasGaussianLaw_eval (φ n)).memLp_two.integrable_sq
  have hvar (n : ℕ) : (∫ ω, X (φ n) ω ^ 2 ∂P) = greenCov (points U) (φ n) (φ n) := by
    change (∫ ω, X (φ n) ω ^ 2 ∂P) = QuantumZipper.zeroGFFTestCov (U : Set ℂ) (φ n) (φ n)
    rw [← hX.covariance_eq (φ n) (φ n), covariance_self (hX.measurable (φ n)).aemeasurable,
      variance_of_integral_eq_zero (hX.measurable (φ n)).aemeasurable (hX.centered (φ n))]
  refine ae_zero_of_summable_second_moments_local (fun n => X (φ n)) (fun n => hX.measurable (φ n)) hL ?_
  have hg' : Summable (fun n => C * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  refine hg'.of_norm_bounded_eventually_nat ?_
  filter_upwards [hV] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hvar]
  exact hn

private theorem ae_opening_disk_reads_param {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn) (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U + X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U + X)) p.ρ z R x).unforced)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_spec : ∀ y ∈ Icc (x - δ) (x + δ), |y| ∈ Ioo (3 * R / 2) (2 * R) ∧ y ∉ (PlaneTurn.before (-U) (-(U + X)) p.ρ z R x).word.marks)
    {ψ_h ψ_v : ℝ → ℝ}
    (hψhc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_h) (hψhcs : HasCompactSupport ψ_h)
    (hψhsub : tsupport ψ_h ⊆ Ioo (x - δ) (x + δ)) (hψhnon : ∀ u, 0 ≤ ψ_h u) (hψhmass : ∫ u, ψ_h u = 1)
    (hψvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_v) (hψvcs : HasCompactSupport ψ_v)
    (hψvsub : tsupport ψ_v ⊆ Ioo (1 / 2) 1) (hψvnon : ∀ y, 0 ≤ ψ_v y) (hψvmass : ∫ y, ψ_v y = 1)
    {g : Ω → DiskField}
    (hg : GFF P g ((CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C)) :
    let o := PlaneTurn.before (-U) (-(U + X)) p.ρ z R x
    ∀ᵐ ω ∂P, Tendsto (fun n => pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b)
        (restrictField punctured (g ω)) (asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n)))
      atTop (𝓝 (o.word.heights p.q o.x)) := by
  intro o
  let φ := fun n => asTest (hCap (2 * o.R)) (bankFunParam ψ_h ψ_v n)
  let V := hCap (2 * o.R)
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz' : 0 < o.z.im := by linarith
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
  have hc : ContinuousOn (o.correction p.q p.b) (points V) :=
    (continuousOn_correction o hR hz p.q p.b).mono fun w hw =>
      mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])
  obtain ⟨P_op, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := punctured) hd hi hm hc
  let Φ := fun n => (⟨(φ n : ℂ → ℝ), (φ n).contDiff, (φ n).hasCompactSupport,
    (φ n).tsupport_subset.trans fun _ hw => (mem_of_points_hCap hw).1⟩ : HTest)
  have hbij : IsConformalBijection o.f hWin dWin := opening_full_disk o hz'
  let ψ := fun n => confPushTest hbij (Φ n)
  have hψsupport (n : ℕ) : tsupport (ψ n : ℂ → ℝ) ⊆ o.f '' points V := by
    have hsub_ts : tsupport (ψ n : ℂ → ℝ) ⊆ o.f '' tsupport (Φ n : ℂ → ℝ) := by
      refine closure_minimal (fun y hy => ?_)
        (((Φ n).hasCompactSupport.isCompact.image_of_continuousOn
          (hbij.1.continuousOn.mono (Φ n).tsupport_subset)).isClosed)
      by_contra hn
      apply hy
      change confPullFun (Function.invFunOn o.f hWin) dWin (Φ n) y = 0
      by_cases hv : y ∈ (dWin : Set ℂ)
      · rw [confPullFun_of_mem hv]
        have hy' : y ∈ o.f '' (hWin : Set ℂ) := hbij.2.image_eq.symm ▸ hv
        have hzero : Φ n (Function.invFunOn o.f hWin y) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hn ⟨_, h, Function.invFunOn_eq hy'⟩
        rw [hzero, mul_zero]
      · exact confPullFun_of_notMem hv
    exact hsub_ts.trans (image_mono (φ n).tsupport_subset)
  let Ψ := fun n => (⟨(ψ n : ℂ → ℝ), (ψ n).contDiff, (ψ n).hasCompactSupport,
    (hψsupport n).trans (image_subset_iff.2 hm)⟩ : Test punctured)
  have hEq (n : ℕ) : P_op (φ n) = Ψ n := by
    ext y
    by_cases hy : y ∈ o.f '' points V
    · obtain ⟨w, hw, rfl⟩ := hy
      have hH : w ∈ (hWin : Set ℂ) := (mem_of_points_hCap hw).1
      have hD : o.f w ∈ (dWin : Set ℂ) := hbij.2.mapsTo hH
      have hψJ : Ψ n (o.f w) * ‖deriv o.f w‖ ^ 2 = φ n w := by
        change confPullFun (Function.invFunOn o.f hWin) dWin (Φ n) (o.f w) * ‖deriv o.f w‖ ^ 2 = _
        rw [confPullFun_of_mem hD, hbij.2.injOn.leftInvOn_invFunOn hH]
        have hinv := inverse_deriv_mul hbij hH
        have hnorm := congrArg norm hinv
        rw [norm_mul, norm_one] at hnorm
        have he : ‖deriv (Function.invFunOn o.f hWin) (o.f w)‖ ^ 2 * ‖deriv o.f w‖ ^ 2 = 1 := by
          rw [← mul_pow, hnorm, one_pow]
        change ‖deriv (Function.invFunOn o.f hWin) (o.f w)‖ ^ 2 * φ n w * ‖deriv o.f w‖ ^ 2 = _
        rw [mul_right_comm, he, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hw))) ((hPj (φ n) w hw).trans hψJ.symm)
    · change P_op (φ n) y = ψ n y
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hPs (φ n) h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hψsupport n h))]
  have hpull_eq (n : ℕ) (K : DiskField) :
      pullAdd V o.f (o.correction p.q p.b) (restrictField punctured K) (φ n) =
        K (ψ n) + ∫ w, o.correction p.q p.b w * φ n w := by
    rw [hPe (restrictField punctured K) (φ n), hEq, N25_2.restrictField_eq hsub,
      InteractingSLE.GFF.restrictDist_apply]
    have hincl : InteractingSLE.GFF.testIncl punctured dWin (Ψ n) = ψ n := by
      ext y; exact congrFun (InteractingSLE.GFF.coe_testIncl hsub (Ψ n)) y
    rw [hincl]
  have hInt_eq (n : ℕ) (m : ℂ → ℝ) : ∫ w, m w * ψ n w = ∫ w, m (o.f w) * φ n w := by
    have hI := hPi m (φ n); rwa [hEq] at hI
  -- Uniform bound on `ψ_h` for Dirichlet covariance bound
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u, ψ_h u ≤ M := by
    obtain ⟨M, hM⟩ := hψhc.continuous.bounded_above_of_compact_support hψhcs
    exact ⟨M, fun u => (le_abs_self (ψ_h u)).trans (by simpa [Real.norm_eq_abs] using hM u)⟩
  have hM0 : 0 ≤ M := (hψhnon 0).trans (hM 0)
  have hvar : ∀ᶠ n : ℕ in atTop, greenCov (points dWin) (ψ n) (ψ n) ≤ (2 * π * M) * ((1 / 2 : ℝ) ^ n) := by
    filter_upwards [eventually_bankTest_param (o := o) hδ (fun y hy => (hδ_spec y hy).1)
      hψhc hψhcs hψhsub hψhmass hψvc hψvcs hψvsub hψvmass] with n ⟨he, _⟩
    change QuantumZipper.zeroGFFTestCov dWin (confPushTest hbij (Φ n)) (confPushTest hbij (Φ n)) ≤ _
    rw [zeroGFFTestCov_conformal hbij]
    let η : ℝ → ℝ := fun y => (2 : ℝ) ^ n * ψ_v ((2 : ℝ) ^ n * y)
    have hΦ_eq : (Φ n : ℂ → ℝ) = fun w => ψ_h w.re * η w.im := by
      funext w; change (φ n : ℂ → ℝ) w = _; rw [he w]; unfold bankFunParam η; ring
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hηmass : ∫ y, η y = 1 := by
      dsimp only [η]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => ψ_v y), hψvmass,
        abs_inv, abs_of_pos hd_pos, smul_eq_mul, mul_one, mul_inv_cancel₀ hd_pos.ne']
    have hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ (1 / 2 : ℝ) ^ n := by
      intro y hy
      have hne : ψ_v ((2 : ℝ) ^ n * y) ≠ 0 := fun h0 => hy (by simp [η, h0])
      have hmem := hψvsub (subset_tsupport _ hne)
      refine ⟨pos_of_mul_pos_right (by linarith [hmem.1]) hd_pos.le, ?_⟩
      rw [one_div_pow, le_div_iff₀ hd_pos]; nlinarith [hmem.2]
    have hcov := (separated_bank_cov_le_local hψhc.continuous
      (continuous_const.mul (hψvc.continuous.comp (continuous_const.mul continuous_id)))
      hψhnon (fun y => mul_nonneg hd_pos.le (hψvnon _)) hψhmass hηmass hM (by positivity : (0 : ℝ) < (1 / 2) ^ n) hηsupp).2
    rw [hΦ_eq]
    exact hcov.trans_eq (by ring)
  -- Deterministic bank mean limit
  have hmean : Tendsto (fun n => ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ n w)
      atTop (𝓝 0) := by
    refine bank_integral_tendsto_zero_param hδ (fun y hy => (hδ_spec y hy).1)
      hψhc hψhcs hψhsub hψhnon hψhmass hψvc hψvcs hψvsub hψvnon hψvmass fun u hu' => ?_
    have hmem := hψhsub hu'
    have ha := (anchor_interval_sign_local hv hδ (fun y hy => (hδ_spec y hy).1) hmem).1
    have hnot : u ∉ o.word.marks := (hδ_spec u (Ioo_subset_Icc_self hmem)).2
    have hden : (u : ℂ) - star o.z ≠ 0 := by
      intro h; have hh := congrArg Complex.im h; simp at hh; linarith
    have hfc : ContinuousAt o.f (u : ℂ) := (hasDerivAt_f o hden).continuousAt
    have hu0 : u ≠ 0 := fun h => by rw [h, abs_zero] at ha; linarith [ha.1]
    have hdriver : o.f (u : ℂ) ≠ cis o.a.w := by
      have hf0 : o.f 0 = cis o.a.w := by
        have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz'
        unfold Opening.f Opening.poleImage; field_simp [hz0, star_ne_zero.2 hz0]; ring
      intro he
      have h1 := (N29_1.opening_inv_f_real o hz' u).2
      have h0 := (N29_1.opening_inv_f_real o hz' 0).2
      rw [he, ← hf0] at h1
      rw [Complex.ofReal_zero] at h0
      rw [h0] at h1
      exact hu0 (Complex.ofReal_eq_zero.1 h1.symm)
    have hmark : o.location (0 : Fin 1) ∈ o.word.marks := by
      have hne := gap_ne_pivot_of_valid hv (0 : Fin 1)
      have hlist : (0 : Fin 1) ∈ List.ofFn (fun i : o.a.Idx => i) := List.mem_ofFn.2 ⟨(0 : Fin 1), rfl⟩
      rcases lt_or_gt_of_ne hne with hl | hr
      · have hm' : (o.location (0 : Fin 1), o.a.ρ (0 : Fin 1)) ∈ o.word.right :=
          List.mem_map.2 ⟨(0 : Fin 1), List.mem_filter.2 ⟨hlist, decide_eq_true hl⟩, rfl⟩
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm'
        exact Or.inr (Or.inr ⟨j, congrArg Prod.fst hj⟩)
      · have hm' : (o.location (0 : Fin 1), o.a.ρ (0 : Fin 1)) ∈ o.word.left :=
          List.mem_map.2 ⟨(0 : Fin 1), List.mem_filter.2 ⟨List.mem_reverse.2 hlist, decide_eq_true hr⟩, rfl⟩
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm'
        exact Or.inr (Or.inl ⟨j, congrArg Prod.fst hj⟩)
    have hforce : o.f (u : ℂ) ≠ cis (-(U + X)) := by
      intro he
      have h1 := (N29_1.opening_inv_f_real o hz' u).2
      rw [he] at h1
      have hloc : o.location (0 : Fin 1) = u := by
        change (o.inv (cis (-(U + X)))).re = u; rw [h1, Complex.ofReal_re]
      exact hnot (hloc ▸ hmark)
    have hI' : u ∈ Ioo (-(3 * o.R)) (3 * o.R) := abs_lt.1 (ha.2.trans (by linarith))
    have hf := (opening_real_arguments o hR hz u hI').2.1
    have hd_cis : cis (o.lift (u : ℂ)).im ≠ cis o.a.w := by rw [← hf]; exact hdriver
    have hm_cis (i : o.a.Idx) : cis (o.lift (u : ℂ)).im ≠ cis (o.a.v i) := by
      have hi' : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
      subst hi'; rw [← hf]; exact hforce
    have hh := harmonic_continuousAt_cis_local o.a p.q p.C (o.lift (u : ℂ)).im hd_cis hm_cis
    rw [← hf] at hh
    have huB : (u : ℂ) ∈ ball (0 : ℂ) (3 * o.R) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hI'
    have hcc : ContinuousAt (o.correction p.q p.b) (u : ℂ) :=
      (continuousOn_correction o hR hz p.q p.b).continuousAt (isOpen_ball.mem_nhds huB)
    have hcont := ((hh.comp hfc).add hcc).sub (continuousAt_const (y := o.word.heights p.q o.x))
    have h := hcont.tendsto.mono_left (show 𝓝[H] (u : ℂ) ≤ 𝓝 (u : ℂ) from nhdsWithin_le_nhds)
    have heq := opening_real_mean_eq_local hp U X hX z R x hδ hv hu (fun y hy => (hδ_spec y hy).1) hmem
    change Tendsto _ _ (𝓝 (o.a.harmonic p.q p.C (o.f (u : ℂ)) + o.correction p.q p.b (u : ℂ) - o.word.heights p.q o.x)) at h
    rwa [heq, sub_self] at h
  -- Combine with a.e. centered GFF convergence
  have hcent := ae_centered_gff_geometric_local hg ψ (2 * π * M) (by positivity) hvar
  have hmass_ev := eventually_bankTest_param (o := o) hδ (fun y hy => (hδ_spec y hy).1)
    hψhc hψhcs hψhsub hψhmass hψvc hψvcs hψvsub hψvmass
  have hmc : ContinuousOn (o.a.harmonic p.q p.C) (points punctured) := by
    rw [points_punctured]
    exact (IGBlueprint.Lib.N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hMean : ContinuousOn ((o.a.harmonic p.q p.C) ∘ o.f) (points V) := hmc.comp hd.continuousOn hm
  filter_upwards [hcent] with ω hω
  let m := o.a.harmonic p.q p.C
  let b := o.word.heights p.q o.x
  have hlimit : Tendsto (fun n => (g ω (ψ n) - ∫ w, m w * ψ n w) +
      ∫ w, (m (o.f w) + o.correction p.q p.b w - b) * φ n w) atTop (𝓝 0) := by
    simpa only [add_zero] using hω.add hmean
  have hl := hlimit.add_const b
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [hmass_ev] with n ⟨_, hmn⟩
  have hiM : Integrable (fun w => m (o.f w) * φ n w) := N4_6FieldCompose.integrable_mul_test hMean (φ n)
  have hiC : Integrable (fun w => o.correction p.q p.b w * φ n w) := N4_6FieldCompose.integrable_mul_test hc (φ n)
  have hib : Integrable (fun w => b * φ n w) := N4_6FieldCompose.integrable_mul_test continuousOn_const (φ n)
  have hEq' : (fun w => (m (o.f w) + o.correction p.q p.b w - b) * φ n w) =
      fun w => (m (o.f w) * φ n w + o.correction p.q p.b w * φ n w) - b * φ n w := funext fun _ => by ring
  have hInt_split : (∫ w, (m (o.f w) + o.correction p.q p.b w - b) * φ n w) =
      (∫ w, m (o.f w) * φ n w) + (∫ w, o.correction p.q p.b w * φ n w) - ∫ w, b * φ n w := by
    rw [hEq']
    exact (integral_sub (hiM.add hiC) hib).trans (congrArg (· - _) (integral_add hiM hiC))
  rw [hpull_eq n (g ω), hInt_eq n m, hInt_split,
    integral_const_mul, show ∫ w, φ n w = 1 from hmn, mul_one]
  ring

/-! ### Punctured pullback, quotient anchoring, and parameterized `PlaneWindows` -/

theorem localField_eq_pullAdd_punctured {q b C : ℝ} {o : Opening}
    (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (hcal : o.calibration q b C = 0) (h : DiskField) :
    o.localField q b C h =
      pullAdd (hCap (2 * o.R)) o.f (o.correction q b) (restrictField punctured h) := by
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
  have hc : ContinuousOn (o.correction q b) (points (hCap (2 * o.R))) :=
    (continuousOn_correction o hR hz q b).mono fun w hw =>
      mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])
  have hc_sub : ContinuousOn (fun z => o.correction q b z - o.calibration q b C) (points (hCap (2 * o.R))) := by
    simp only [hcal, sub_zero]; exact hc
  obtain ⟨P, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := punctured) hd hi hm hc
  obtain ⟨P', hP's, hP'e, -, hP'j⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) hd hi (hm.mono_right hsub) hc_sub
  refine N25_2.fld_ext fun φ => ?_
  unfold Opening.localField
  rw [hPe (restrictField punctured h) φ, hP'e h φ]
  simp only [hcal, sub_zero]
  congr 1
  have hincl : InteractingSLE.GFF.testIncl punctured dWin (P φ) = P' φ := by
    ext y
    rw [InteractingSLE.GFF.coe_testIncl hsub (P φ)]
    by_cases hy : y ∈ o.f '' points (hCap (2 * o.R))
    · obtain ⟨w, hw, rfl⟩ := hy
      have hne : ‖deriv o.f w‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2
          (QuantumZipper.CA.deriv_ne_zero_of_injOn (hCap (2 * o.R)).isOpen hd hi hw))
      exact mul_right_cancel₀ hne ((hPj φ w hw).trans (hP'j φ w hw).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (hPs φ hh)),
        image_eq_zero_of_notMem_tsupport (fun hh => hy (hP's φ hh))]
  rw [N25_2.restrictField_eq hsub, InteractingSLE.GFF.restrictDist_apply, hincl]

theorem reduceField_pullAdd_eq_quotient {p : Seed} (hp : p.good) {o : Opening}
    (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (h : DiskField) :
    reduceField p.r (pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured h)) =
      (reduceField p.r (restrictField punctured h)).inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) := by
  have hV : (points punctured).Nonempty := by
    rw [points_punctured]
    exact ⟨(1 / 2 : ℂ), by simp [D, Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  let K := restrictField punctured h
  obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
  have hc : ContinuousOn (o.correction p.q p.b) (points (hCap (2 * o.R))) :=
    (continuousOn_correction o hR hz p.q p.b).mono fun w hw =>
      mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])
  let m : ℤ := -⌊K (unitTest punctured) / p.r⌋
  have hrep : (reduceField p.r K).rep = shift K ((m : ℝ) * p.r) :=
    N25_2Pin.rep_reduce hV hr K
  unfold ModField.inChart
  rw [hrep, N21_2.pullAdd_shift_window hd hi hm hc K ((m : ℝ) * p.r)]
  exact N25_2Pin.reduce_eq_iff.2 ⟨m, rfl⟩

private theorem anchored_unique_param {p : Seed} (hp : p.good) {o : Opening}
    {φ : ℕ → Test (hCap (2 * o.R))} (hmass : ∀ᶠ n in atTop, mass (φ n) = 1)
    {k₁ k₂ : Fld (hCap (2 * o.R))} (hred : reduceField p.r k₁ = reduceField p.r k₂)
    (h₁ : Tendsto (fun n => k₁ (φ n)) atTop (𝓝 (o.word.heights p.q o.x)))
    (h₂ : Tendsto (fun n => k₂ (φ n)) atTop (𝓝 (o.word.heights p.q o.x))) : k₁ = k₂ := by
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hred
  have hlim_diff : Tendsto (fun n => k₂ (φ n) - k₁ (φ n)) atTop (𝓝 0) := by
    simpa only [sub_self] using h₂.sub h₁
  have hconst : Tendsto (fun n => k₂ (φ n) - k₁ (φ n)) atTop (𝓝 ((j : ℝ) * p.r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmass] with n hn
    rw [hj, N25_2Pin.shift_apply, hn, mul_one]; ring
  have hjr : (j : ℝ) * p.r = 0 := tendsto_nhds_unique hconst hlim_diff
  have hj0 : j = 0 := by
    rcases mul_eq_zero.1 hjr with h1 | h2
    · exact_mod_cast h1
    · exact absurd h2 (N21_2.seed_r_pos hp).ne'
  rw [hj, hj0]
  simp only [Int.cast_zero, zero_mul]
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, zero_mul, add_zero]

private def anchoredBorelParam (o : Opening) (p : Seed) (φ : ℕ → Test (hCap (2 * o.R)))
    (h : ModField punctured p.r) : Fld (hCap (2 * o.R)) :=
  let K := pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep
  let L := limUnder atTop fun n => K (φ n)
  let j : ℤ := ⌊(L - o.word.heights p.q o.x) / p.r + 1 / 2⌋
  shift K (-(j : ℝ) * p.r)

private theorem measurable_anchoredBorelParam {p : Seed} (hp : p.good) {o : Opening}
    (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (φ : ℕ → Test (hCap (2 * o.R))) :
    Measurable (anchoredBorelParam o p φ) := by
  have hV : (points punctured).Nonempty := by
    rw [points_punctured]
    exact ⟨(1 / 2 : ℂ), by simp [D, Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hrep_m : Measurable (fun h : ModField punctured p.r => h.rep) :=
    N21_2.measurable_rep_window hr (N25_2Pin.mass_unitTest hV)
  obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
  have hc : ContinuousOn (o.correction p.q p.b) (points (hCap (2 * o.R))) :=
    (continuousOn_correction o hR hz p.q p.b).mono fun w hw =>
      mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])
  have hK_m : Measurable (fun h : ModField punctured p.r =>
      pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep) := by
    obtain ⟨P, -, hPe, -, -⟩ := N4_6FieldCompose.pullAdd_rule (U := punctured) hd hi hm hc
    refine N25_2.measurable_fld_iff.2 fun ψ => ?_
    have he : (fun h : ModField punctured p.r =>
        pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep ψ) =
        fun h => h.rep (P ψ) + ∫ z, o.correction p.q p.b z * ψ z :=
      funext fun h => hPe h.rep ψ
    rw [he]
    exact ((N25_2.measurable_eval (P ψ)).comp hrep_m).add measurable_const
  have hL_m : Measurable (fun h : ModField punctured p.r =>
      limUnder atTop fun n => pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep (φ n)) :=
    (StronglyMeasurable.limUnder fun n => ((N25_2.measurable_eval _).comp hK_m).stronglyMeasurable).measurable
  have hj_m : Measurable (fun h : ModField punctured p.r =>
      (⌊(limUnder atTop (fun n => pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep (φ n)) -
        o.word.heights p.q o.x) / p.r + 1 / 2⌋ : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp (((hL_m.sub_const _).div_const _).add_const _))
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  have he : (fun h : ModField punctured p.r => anchoredBorelParam o p φ h ψ) =
      fun h => pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep ψ +
        -(⌊(limUnder atTop (fun n => pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep (φ n)) -
          o.word.heights p.q o.x) / p.r + 1 / 2⌋ : ℝ) * p.r * mass ψ := by
    funext h; unfold anchoredBorelParam; rw [N25_2Pin.shift_apply]
  rw [he]
  exact ((N25_2.measurable_eval ψ).comp hK_m).add (((hj_m.neg).mul_const _).mul_const _)

private theorem anchoredBorelParam_eq {p : Seed} (hp : p.good) {o : Opening}
    {φ : ℕ → Test (hCap (2 * o.R))} (hmass : ∀ᶠ n in atTop, mass (φ n) = 1)
    {h : ModField punctured p.r} {k : Fld (hCap (2 * o.R))}
    (hred : reduceField p.r k = h.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b))
    (hreads : Tendsto (fun n => k (φ n)) atTop (𝓝 (o.word.heights p.q o.x))) :
    anchoredBorelParam o p φ h = k := by
  let K := pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) h.rep
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hred
  change K = shift k ((j : ℝ) * p.r) at hj
  have hlim : Tendsto (fun n => K (φ n)) atTop (𝓝 (o.word.heights p.q o.x + (j : ℝ) * p.r)) := by
    refine (hreads.add_const ((j : ℝ) * p.r)).congr' ?_
    filter_upwards [hmass] with n hn
    rw [hj, N25_2Pin.shift_apply, hn, mul_one]
  have hL : limUnder atTop (fun n => K (φ n)) = o.word.heights p.q o.x + (j : ℝ) * p.r := hlim.limUnder_eq
  have hr : p.r ≠ 0 := (N21_2.seed_r_pos hp).ne'
  have hdiv : (o.word.heights p.q o.x + (j : ℝ) * p.r - o.word.heights p.q o.x) / p.r = (j : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hr]
  have hfl : ⌊(j : ℝ) + 1 / 2⌋ = j := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  unfold anchoredBorelParam
  dsimp only [K] at hL hj ⊢
  rw [hL, hdiv, hfl, hj]
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

theorem measurable_diskReduction (r : ℝ) : Measurable (diskReduction r) := by
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  have hred : Measurable (reduceField (U := punctured) r) := fun _ hs => hs
  exact measurable_fst.prodMk (hred.comp ((N25_2.measurable_restrictField hsub).comp measurable_snd))

/-- Parameterized `PlaneWindows p` theorem (completely acyclic over `IGBlueprint.S24Window`):
instantiating `ψ_h := fun o => bumpIn o.interval`, `ψ_v := bumpIn (Ioo (1/2) 1)`, and
`φ := fun o n => bankTest (hCap (2 * o.R)) (bumpIn o.interval) n` inside `S24Window.lean`
yields `PlaneWindows p` definitionally. -/
theorem planeWindows_of_diskGraph_param
    (hDiskGraph : ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J)
    {p : Seed} (hp : p.good)
    (ψ_h : Opening → ℝ → ℝ) (ψ_v : ℝ → ℝ)
    (φ : ∀ (o : Opening), ℕ → Test (hCap (2 * o.R)))
    (hφ_def : ∀ o n, φ o n = asTest (hCap (2 * o.R)) (fun z => ψ_h o z.re * (2 : ℝ) ^ n * ψ_v ((2 : ℝ) ^ n * z.im)))
    (hψv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_v ∧ HasCompactSupport ψ_v ∧
      tsupport ψ_v ⊆ Ioo (1 / 2) 1 ∧ (∀ y, 0 ≤ ψ_v y) ∧ (∫ y, ψ_v y) = 1)
    (hψh : ∀ o : Opening, o.valid → ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ_h o) ∧ HasCompactSupport (ψ_h o) ∧
      tsupport (ψ_h o) ⊆ Ioo (o.x - δ) (o.x + δ) ∧ (∀ x, 0 ≤ ψ_h o x) ∧ (∫ x, ψ_h o x) = 1) :
    ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1))
        (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
        (fun z J => ∀ o : Opening, o.a = z.2.2 → o.valid → o.unforced →
          o.calibration p.q p.b p.C = 0 ∧
          (∀ᵐ x ∂J, ‖o.inv (x.1.tip (o.time x.1))‖ = o.R ∧
            ∃! k, reduceField p.r k = x.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) ∧
              Tendsto (fun n => k (φ o n)) atTop (𝓝 (o.word.heights p.q o.x))) ∧
          o.Law p.q (J.map fun x => (o.cut x.1,
            Classical.epsilon fun k =>
              reduceField p.r k = x.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) ∧
              Tendsto (fun n => k (φ o n)) atTop (𝓝 (o.word.heights p.q o.x))))) := by
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  obtain ⟨L, hL, hRest⟩ := hEnt.2.2.2
  intro τ hτ
  have hτ' : RecordStop ((entrance p).map Prod.fst) PlaneRay.past τ := by rwa [hEnt.1.1]
  have hGiven := hRest τ hτ'
  refine ⟨fun z => (L z.2.2).map (diskReduction p.r), hGiven, ?_⟩
  have hword : ∀ᵐ z ∂(entrance p).map (fun x : PlanePair p => x.1.record p.ρ (τ x.1)),
      z.2.2 ∈ reciprocalRecordSetLocal p.ρ := by
    have hm : MeasurableSet {z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord | z.2.2 ∈ reciprocalRecordSetLocal p.ρ} :=
      (measurableSet_reciprocalRecordSetLocal p.ρ).preimage (measurable_snd.comp measurable_snd)
    refine (ae_map_iff hGiven.1 hm).2 ?_
    filter_upwards [hEnt.2.2.1] with x hx
    exact initial_mem_reciprocalRecordSetLocal (fun t => (hx.2 t).1) p.ρ (τ x.1)
  filter_upwards [hword] with z hz o hoa hv hu
  have hR : 0 < o.R := hv.2.1
  have hz_im : 8 * o.R < o.z.im := hv.2.2.1
  obtain ⟨δ, hδ, hδ_spec, hψhc, hψhcs, hψhsub, hψhnon, hψhmass⟩ := hψh o hv
  have hφ_eq : ∀ n, φ o n = asTest (hCap (2 * o.R)) (bankFunParam (ψ_h o) ψ_v n) := fun n => hφ_def o n
  have hmass_ev : ∀ᶠ n in atTop, mass (φ o n) = 1 := by
    filter_upwards [eventually_bankTest_param hδ (fun y hy => (hδ_spec y hy).1)
      hψhc hψhcs hψhsub hψhmass hψv.1 hψv.2.1 hψv.2.2.1 hψv.2.2.2.2] with n hn
    rw [hφ_eq n]; exact hn.2
  let U : ℝ := -z.2.2.w
  let X : ℝ := z.2.2.w - RMk.headV z.2.2
  have hX : X ∈ Icc 0 fullTurn := by
    have hmem := hz.2
    change RMk.headV z.2.2 + fullTurn - z.2.2.w ∈ Icc (0 : ℝ) fullTurn at hmem
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have ho_eq : o = PlaneTurn.before (-U) (-(U + X)) p.ρ o.z o.R o.x := by
    cases o with
    | mk oa oz oR ox =>
      dsimp only at hoa ⊢
      have ha_eq : oa = CircleWord.reciprocal (-U) (-(U + X)) p.ρ := by
        rw [hoa, eq_reciprocal_of_mem_local hz.1]
        congr 1 <;> dsimp [U, X] <;> ring
      rw [ha_eq]
  have ha_eq : o.a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ := congrArg Opening.a ho_eq
  -- 1. Calibration vanishes at `u = o.x`
  have hcal : o.calibration p.q p.b p.C = 0 := by
    have hx_mem : o.x ∈ Ioo (o.x - δ) (o.x + δ) := ⟨by linarith, by linarith⟩
    have heq := opening_real_mean_eq_local hp U X hX o.z o.R o.x hδ
      (ho_eq ▸ hv) (ho_eq ▸ hu) (fun y hy => (hδ_spec y hy).1) hx_mem
    have heq' : o.a.harmonic p.q p.C (o.f (o.x : ℂ)) + o.correction p.q p.b (o.x : ℂ) = o.word.heights p.q o.x := by
      rw [ha_eq]; simpa only [← ho_eq] using heq
    unfold Opening.calibration
    linarith
  -- 2. `L o.a` satisfies `DiskSurvival`, hence `o.graph`
  have hSurv : DiskSurvival p.q p.b p.C o.a (L o.a) :=
    diskSurvival_of_diskKernels hp.1 hL hv.1
  have hGraph : o.graph p.q p.b p.C (L o.a) :=
    hDiskGraph p.q p.b p.C o hp.1 hv (L o.a) hSurv
  haveI : IsProbabilityMeasure (L o.a) := hSurv.1
  -- 3. `o.reads` holds a.e. under `L o.a`
  have hGFF : GFF (L o.a) Prod.snd (o.a.harmonic p.q p.C) := by
    have hlaw : (L o.a).map Prod.snd = gffLaw dWin (o.a.harmonic p.q p.C) := hSurv.2.1.2
    have hm_harm : Harmonic (points dWin) (o.a.harmonic p.q p.C) := by
      change Harmonic (interior (Metric.ball 0 1)) _; rw [isOpen_ball.interior_eq]; exact N21_1.harmonic_harmonic _ _ _
    have hloc := hm_harm.continuousOn.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
    have hadm : LQGMetric.ZBAdmissible dWin :=
      LQGMetric.zbAdmissible_of_isBounded (by
        change Bornology.IsBounded (interior (Metric.ball (0 : ℂ) 1))
        rw [isOpen_ball.interior_eq]; exact isBounded_ball)
    refine (N25_2.gff_iff hloc).2 ⟨inferInstance, measurable_snd, ?_⟩
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq
      (N25_2.isZeroBoundaryGFF_gffLaw hadm hloc)
      ((N25_2.measurable_sub_fld _).comp measurable_snd) ?_
    rw [show (fun x : DiskPair => x.2 - regular dWin (o.a.harmonic p.q p.C)) =
        (fun T : Fld dWin => T - regular dWin (o.a.harmonic p.q p.C)) ∘ Prod.snd from rfl,
      ← Measure.map_map (N25_2.measurable_sub_fld _) measurable_snd, hlaw]
  have hreads_ae : ∀ᵐ x ∂L o.a,
      Tendsto (fun n => o.localField p.q p.b p.C x.2 (φ o n)) atTop (𝓝 (o.word.heights p.q o.x)) := by
    have hGFF' : GFF (L o.a) Prod.snd ((CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C) := by
      rwa [← ha_eq]
    have h1 := ae_opening_disk_reads_param hp U X hX o.z o.R o.x (ho_eq ▸ hv) (ho_eq ▸ hu)
      hδ (fun y hy => by simpa only [← ho_eq] using hδ_spec y hy)
      hψhc hψhcs hψhsub hψhnon hψhmass hψv.1 hψv.2.1 hψv.2.2.1 hψv.2.2.2.1 hψv.2.2.2.2 hGFF'
    filter_upwards [h1] with x hx
    rw [localField_eq_pullAdd_punctured hR hz_im hcal x.2]
    simpa only [hφ_eq, ← ho_eq] using hx
  -- 4. Pushforward to `(L o.a).map (diskReduction p.r)`
  have hred_m : Measurable (diskReduction p.r) := measurable_diskReduction p.r
  have huniq_ae : ∀ᵐ x ∂L o.a,
      ‖o.inv (x.1.tip (o.time x.1))‖ = o.R ∧
      anchoredBorelParam o p (φ o) (diskReduction p.r x).2 = o.localField p.q p.b p.C x.2 := by
    filter_upwards [hGraph.1, hreads_ae] with x hnorm hread
    have hred_eq : reduceField p.r (o.localField p.q p.b p.C x.2) =
        (diskReduction p.r x).2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) := by
      rw [localField_eq_pullAdd_punctured hR hz_im hcal x.2]
      exact reduceField_pullAdd_eq_quotient hp hR hz_im x.2
    exact ⟨hnorm, anchoredBorelParam_eq hp hmass_ev hred_eq hread⟩
  have hsolves_rad : ∀ᵐ r ∂radial p.q (p.b / Real.sqrt p.q) o.a,
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = o.a.w := by
    have hex := ((n21_1 p.q p.b p.C hp.1).1 o.a hv.1.1).2.1.exists
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec hex
    have hm_full : MeasurableSet {r : Radial | (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = o.a.w} := by
      have hdec : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
        measurable_snd.snd.snd.comp N20_1T.measurable_tuple
      have he : {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} =
          (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
        ext r; simp
      exact (he ▸ hdec (measurableSet_singleton true)).inter
        (((measurable_pi_apply 0).comp N20_1T.measurable_W) (measurableSet_singleton o.a.w))
    unfold radial
    rw [← hlaw, ae_map_iff hXm hm_full]
    filter_upwards [hSDE.2.2.2.2, hSDE.2.2.1.1.eval_zero_ae_eq_zero] with ω hs hb0
    exact ⟨⟨hs.1.1, hs.1.2.1⟩, (N21_1Pair.radial_initial_state hs hb0).1⟩
  have hval1 := ((n21_1 p.q p.b p.C hp.1).1 o.a hv.1.1).2.2.2.2
  have hlife1 := ae_life_eq_top_of_legal (μ := p.b / Real.sqrt p.q) hp.1 hv.1
  have hrad_good : ∀ᵐ x ∂L o.a, x.1.valid ∧ x.1.life = ⊤ ∧ Continuous x.1.W ∧ x.1.W 0 = o.a.w := by
    have hr_all : ∀ᵐ r ∂(L o.a).map Prod.fst, r.valid ∧ r.life = ⊤ ∧ Continuous r.W ∧ r.W 0 = o.a.w := by
      rw [hSurv.2.1.1]
      filter_upwards [hval1, hlife1, hsolves_rad] with r hv1 hl hs
      exact ⟨hv1.1, hl, hs.1.1, hs.2⟩
    exact ae_of_ae_map measurable_fst.aemeasurable hr_all
  rw [← hoa]
  have hanch_m : Measurable (anchoredBorelParam o p (φ o)) :=
    measurable_anchoredBorelParam hp hR hz_im (φ o)
  have hreads_m : MeasurableSet {y : Radial × ModField punctured p.r |
      Tendsto (fun n => anchoredBorelParam o p (φ o) y.2 (φ o n)) atTop (𝓝 (o.word.heights p.q o.x))} := by
    let B : ℕ → Radial × ModField punctured p.r → ℝ :=
      fun n y => anchoredBorelParam o p (φ o) y.2 (φ o n)
    have hBm (n : ℕ) : Measurable (B n) := (N25_2.measurable_eval _).comp (hanch_m.comp measurable_snd)
    exact measurableSet_tendsto_fun (l := atTop) hBm measurable_const
  have hfst_map : ((L o.a).map (diskReduction p.r)).map Prod.fst = (L o.a).map Prod.fst := by
    rw [Measure.map_map measurable_fst hred_m]; rfl
  have hnorm_y : ∀ᵐ y ∂(L o.a).map (diskReduction p.r), ‖o.inv (y.1.tip (o.time y.1))‖ = o.R := by
    refine ae_of_ae_map (p := fun r : Radial => ‖o.inv (r.tip (o.time r))‖ = o.R) measurable_fst.aemeasurable ?_
    rw [hfst_map, hSurv.2.1.1]
    filter_upwards [hval1, hlife1, hsolves_rad] with r hv1 hl hs
    exact (opening_exit_norm hR hz_im hv1.1 hl hs.1.1 hs.2).1
  have hcut_y : ∀ᵐ y ∂(L o.a).map (diskReduction p.r), o.cut y.1 = cutM o y.1 := by
    refine ae_of_ae_map (p := fun r : Radial => o.cut r = cutM o r) measurable_fst.aemeasurable ?_
    rw [hfst_map, hSurv.2.1.1]
    filter_upwards [hval1, hlife1, hsolves_rad] with r hv1 hl hs
    exact cutM_eq hR hz_im hv1.1 hl hs.1.1 hs.2
  have hreads_y : ∀ᵐ y ∂(L o.a).map (diskReduction p.r),
      Tendsto (fun n => anchoredBorelParam o p (φ o) y.2 (φ o n)) atTop (𝓝 (o.word.heights p.q o.x)) := by
    rw [ae_map_iff hred_m.aemeasurable hreads_m]
    filter_upwards [huniq_ae, hreads_ae] with x hx hr
    rw [hx.2]; exact hr
  have hanch_red : ∀ y : Radial × ModField punctured p.r,
      reduceField p.r (anchoredBorelParam o p (φ o) y.2) =
        y.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) := by
    intro y
    unfold anchoredBorelParam ModField.inChart
    let K := pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) y.2.rep
    let j : ℤ := ⌊(limUnder atTop (fun n => K (φ o n)) - o.word.heights p.q o.x) / p.r + 1 / 2⌋
    change reduceField p.r (shift K (-(j : ℝ) * p.r)) = reduceField p.r K
    refine N25_2Pin.reduce_eq_iff.2 ⟨j, ?_⟩
    refine N25_2.fld_ext fun ψ => ?_
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  refine ⟨hcal, ?_, ?_⟩
  · filter_upwards [hnorm_y, hreads_y] with y hny hry
    refine ⟨hny, anchoredBorelParam o p (φ o) y.2, ⟨hanch_red y, hry⟩, fun k hk => ?_⟩
    exact (anchored_unique_param hp hmass_ev ((hanch_red y).trans hk.1.symm) hry hk.2).symm
  · have hanch_ae_y : ∀ᵐ y ∂(L o.a).map (diskReduction p.r),
        (Classical.epsilon fun k => reduceField p.r k = y.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) ∧
          Tendsto (fun n => k (φ o n)) atTop (𝓝 (o.word.heights p.q o.x))) =
          anchoredBorelParam o p (φ o) y.2 := by
      filter_upwards [hreads_y] with y hry
      have hspec := Classical.epsilon_spec (p := fun k =>
        reduceField p.r k = y.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) ∧
        Tendsto (fun n => k (φ o n)) atTop (𝓝 (o.word.heights p.q o.x)))
        ⟨anchoredBorelParam o p (φ o) y.2, hanch_red y, hry⟩
      exact anchored_unique_param hp hmass_ev (hspec.1.trans (hanch_red y).symm) hspec.2 hry
    have hmap_ae : (fun y : Radial × ModField punctured p.r => (o.cut y.1,
        Classical.epsilon fun k => reduceField p.r k = y.2.inChart (hCap (2 * o.R)) o.f (o.correction p.q p.b) ∧
          Tendsto (fun n => k (φ o n)) atTop (𝓝 (o.word.heights p.q o.x)))) =ᵐ[(L o.a).map (diskReduction p.r)]
        (fun y => (cutM o y.1, anchoredBorelParam o p (φ o) y.2)) := by
      filter_upwards [hcut_y, hanch_ae_y] with y hc ha
      exact Prod.ext hc ha
    have hmeas_pair : Measurable (fun y : Radial × ModField punctured p.r =>
        (cutM o y.1, anchoredBorelParam o p (φ o) y.2)) :=
      ((measurable_cutM o).comp measurable_fst).prodMk (hanch_m.comp measurable_snd)
    rw [Measure.map_congr hmap_ae, Measure.map_map hmeas_pair hred_m]
    have hcomp_ae : ((fun y : Radial × ModField punctured p.r => (cutM o y.1, anchoredBorelParam o p (φ o) y.2)) ∘
        diskReduction p.r) =ᵐ[L o.a] (fun x : DiskPair => (o.cut x.1, o.localField p.q p.b p.C x.2)) := by
      filter_upwards [hrad_good, huniq_ae] with x hrg hu'
      exact Prod.ext (cutM_eq hR hz_im hrg.1 hrg.2.1 hrg.2.2.1 hrg.2.2.2).symm hu'.2
    rw [Measure.map_congr hcomp_ae]
    exact hGraph.2

end IGBlueprint.Lib.N24_1
