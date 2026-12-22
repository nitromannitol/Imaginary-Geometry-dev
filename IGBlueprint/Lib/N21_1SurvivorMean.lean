import IGBlueprint.Lib.N21_1DiskDriftCut
import IGBlueprint.Lib.N21_1SurvivorFlow

/-!
# Node 21.1, survivor mean: the second order expansion of the explicit mean

Along one solution of the radial equation, on a compact set `K` of points surviving to time `T`:

* `survivorMean_expr`: the explicit mean is the sum of the angular terms of the driver and the marks,
  and of the time integral of an analytic factor.
* `drift_identity`: the sum of all drift terms is the imaginary part of `diskComplexDrift`.
* `local_survivorMean`: the increments of the mean have a second order expansion with noise
  coefficient `-P` (the Poisson factor) and no drift, uniformly on `K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Survivor

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (diskSol_restrict)

variable {T : ℝ≥0} {K : Set ℂ} {q b C : ℝ} {a : CircleWord} {r : Radial}

/-- The density of the two logarithms. -/
def logDens (r : Radial) (a : CircleWord) (q b : ℝ) (z : ℂ) (u : ℝ) : ℝ :=
  (((a.strength q:ℂ)+(b:ℂ)*I) * radQ (gz r.W z u * cis (-r.W u.toNNReal)) -
    (chi q:ℂ) * radialDerivFactor (gz r.W z u * cis (-r.W u.toNNReal))).im

theorem dom_mono {W : Angle} {s t : ℝ≥0} (h : s ≤ t) : radialDomain W t ⊆ radialDomain W s := by
  rintro z ⟨y, hy⟩
  exact ⟨y, diskSol_restrict hy h⟩

theorem image_continuousOn {W : Angle} (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    {z : ℂ} (hz : z ∈ radialDomain W T) :
    ContinuousOn (fun u : ℝ => gz W z u * cis (-W u.toNNReal)) (Icc 0 (T:ℝ)) := by
  have hg := (gz_continuousOn hW (K := {z}) (by simpa using hz)).comp
    (f := fun u : ℝ => (⟨z, rfl⟩, u)) (by fun_prop) fun r hr => ⟨mem_univ _, hr⟩
  exact hg.mul (continuous_cis'.comp_continuousOn hW.neg)

theorem image_mapsTo {W : Angle} {z : ℂ} (hz : z ∈ radialDomain W T) :
    MapsTo (fun u : ℝ => gz W z u * cis (-W u.toNNReal)) (Icc 0 (T:ℝ)) D := fun u hu => by
  rw [mem_D_iff, norm_mul_cis]
  exact gz_mem (K := {z}) (by simpa using hz) rfl hu

theorem logDens_continuousOn (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)))
    {z : ℂ} (hz : z ∈ radialDomain r.W T) : ContinuousOn (logDens r a q b z) (Icc 0 (T:ℝ)) :=
  Complex.continuous_im.comp_continuousOn
    ((continuousOn_const.mul (continuousOn_radialQ.comp (image_continuousOn hW hz) (image_mapsTo hz))).sub
      (continuousOn_const.mul (continuousOn_radialDerivFactor.comp (image_continuousOn hW hz)
        (image_mapsTo hz))))

/-- The explicit mean as a sum of angular terms and a time integral. -/
theorem survivorMean_expr (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain r.W T) (z : K) {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) :
    r.survivorMean a q b C u.toNNReal z = C + (angF r.W q 2 z u (r.W u.toNNReal) +
      ∑ i : a.Idx, angF r.W q (a.ρ i) z u (r.V i.val u.toNNReal) + ∫ s in (0:ℝ)..u, logDens r a q b z s) := by
  have hut : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
  have hcu : ((u.toNNReal:ℝ≥0):ℝ) = u := Real.coe_toNNReal u hu.1
  have hz : (z:ℂ) ∈ radialDomain r.W u.toNNReal := dom_mono hut (hK z.2)
  have hW' : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 ((u.toNNReal:ℝ≥0):ℝ)) :=
    hW.mono (Icc_subset_Icc_right (by exact_mod_cast hut))
  have hI := (image_continuousOn hW' hz)
  have hM := image_mapsTo (W := r.W) hz
  have i1 : IntervalIntegrable (fun s : ℝ => radQ (radialImageFactor r.W s z)) volume 0 (u.toNNReal:ℝ≥0) :=
    (continuousOn_radialQ.comp hI hM).intervalIntegrable_of_Icc (u.toNNReal:ℝ≥0).2
  have i2 : IntervalIntegrable (fun s : ℝ => radialDerivFactor (radialImageFactor r.W s z)) volume 0
      (u.toNNReal:ℝ≥0) :=
    (continuousOn_radialDerivFactor.comp hI hM).intervalIntegrable_of_Icc (u.toNNReal:ℝ≥0).2
  rw [radial_survivorMean_complex, show r.dom u.toNNReal = radialDomain r.W u.toNNReal from rfl,
    show r.g u.toNNReal = radialMap r.W u.toNNReal from rfl, radialMap_logRatio_integral hW' hz,
    radialMap_logDeriv_integral hW' hz]
  have e : (∫ s in (0:ℝ)..u, logDens r a q b z s) =
      (((a.strength q:ℂ)+(b:ℂ)*I) * (∫ s in (0:ℝ)..(u.toNNReal:ℝ≥0), radQ (radialImageFactor r.W s z)) -
        (chi q:ℂ) * ∫ s in (0:ℝ)..(u.toNNReal:ℝ≥0), radialDerivFactor (radialImageFactor r.W s z)).im := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _)]
    rw [hcu]
    have := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := u)
      (f := fun s : ℝ => ((a.strength q:ℂ)+(b:ℂ)*I) * radQ (radialImageFactor r.W s z) -
        (chi q:ℂ) * radialDerivFactor (radialImageFactor r.W s z)) (by
          have := (i1.const_mul ((a.strength q:ℂ)+(b:ℂ)*I)).sub (i2.const_mul (chi q:ℂ))
          rwa [hcu] at this)
    exact this
  rw [e]
  simp only [angF, gz, Complex.add_im, Complex.sub_im, Complex.im_sum]
  ring

theorem cot_add_int_pi (x : ℝ) (n : ℤ) : Real.cot (x + n * π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))]

theorem cot_mark (r : Radial) (a : CircleWord) (i : a.Idx) (t : ℝ≥0) :
    Real.cot ((r.W t - r.V i.val t)/2) = -Real.cot (r.gap a i t/2) := by
  have e : (r.W t - r.V i.val t)/2 = -(r.gap a i t/2 + ((-a.turns i:ℤ):ℝ) * π) := by
    unfold Radial.gap CircleWord.offset; push_cast; ring
  rw [e, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, ← Real.cot_eq_cos_div_sin,
    cot_add_int_pi]

/-- The drift of the driver. -/
def driftW (r : Radial) (a : CircleWord) (q b : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt q * b - (∑ i : a.Idx, a.ρ i * Real.cot (r.gap a i u.toNNReal/2))/2

/-- All drift terms of the explicit mean together. -/
theorem drift_identity (hq : 0 < q) (z : K) (u : ℝ) (hz : ‖gz r.W z u‖ < 1) :
    (angT r.W q 2 z u (r.W u.toNNReal) + angW r.W q 2 z u (r.W u.toNNReal) * driftW r a q b u +
        (Real.sqrt q)^2/2 * angWW r.W q 2 z u (r.W u.toNNReal)) +
      ∑ i : a.Idx, (angT r.W q (a.ρ i) z u (r.V i.val u.toNNReal) +
        angW r.W q (a.ρ i) z u (r.V i.val u.toNNReal) * Real.cot (r.gap a i u.toNNReal/2)) +
      logDens r a q b z u =
    (diskComplexDrift (r.atCut a u.toNNReal) q b (gz r.W z u * cis (-r.W u.toNNReal))).im := by
  set t := u.toNNReal
  set x := gz r.W z u * cis (-r.W t) with hx
  have hs : (Real.sqrt q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  set s : ℂ := (Real.sqrt q:ℂ) with hsdef
  have hy : ∀ i : a.Idx, cis (r.W t - r.V i.val t) * x = gz r.W z u * cis (-r.V i.val t) := by
    intro i
    have : cis (r.W t - r.V i.val t) * cis (-r.W t) = cis (-r.V i.val t) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hx, mul_left_comm, this]
  have hD : diskComplexDrift (r.atCut a t) q b x =
      (((2/Real.sqrt q:ℝ):ℂ) * cis (-r.W t) / (1 - x) * (gz r.W z u * radQ x) +
        (-I * ((2/(2*Real.sqrt q):ℝ):ℂ) * radQ x) * (driftW r a q b u:ℂ) +
        (((Real.sqrt q)^2/2:ℝ):ℂ) * (-((2/Real.sqrt q:ℝ):ℂ) * x / (1 - x)^2)) +
      ∑ i : a.Idx, (((a.ρ i/Real.sqrt q:ℝ):ℂ) * cis (-r.V i.val t) /
          (1 - gz r.W z u * cis (-r.V i.val t)) * (gz r.W z u * radQ x) +
        (-I * ((a.ρ i/(2*Real.sqrt q):ℝ):ℂ) * radQ (gz r.W z u * cis (-r.V i.val t))) *
          (Real.cot (r.gap a i t/2):ℂ)) +
      (((a.strength q:ℂ)+(b:ℂ)*I) * radQ x - (chi q:ℂ) * radialDerivFactor x) := by
    unfold diskComplexDrift
    simp only [← Equiv.sum_comp (cutLabel r a t), cutLabel_ρ, cutLabel_v, cutWord_strength]
    rw [show (r.atCut a t).w = r.W t from rfl]
    simp only [cot_mark, hy, driftW]
    have hx1 : 1 - x ≠ 0 := one_sub_ne (by rw [hx, norm_mul_cis]; exact hz)
    have eA : ∑ i : a.Idx, ((a.ρ i/Real.sqrt q:ℝ):ℂ) * cis (-r.V i.val t) /
        (1 - gz r.W z u * cis (-r.V i.val t)) * (gz r.W z u * radQ x) =
        (∑ i : a.Idx, (a.ρ i:ℂ) * (gz r.W z u * cis (-r.V i.val t)) /
          (1 - gz r.W z u * cis (-r.V i.val t))) * radQ x / s := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have eB : ∑ i : a.Idx, (-I * ((a.ρ i/(2*Real.sqrt q):ℝ):ℂ) * radQ (gz r.W z u * cis (-r.V i.val t))) *
        (Real.cot (r.gap a i t/2):ℂ) =
        (∑ i : a.Idx, I * (a.ρ i:ℂ) * ((-Real.cot (r.gap a i t/2):ℝ):ℂ) *
          radQ (gz r.W z u * cis (-r.V i.val t))) / (2*s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have eC : ∑ i : a.Idx, (a.ρ i:ℂ) * ((-Real.cot (r.gap a i t/2):ℝ):ℂ) =
        -((∑ i : a.Idx, a.ρ i * Real.cot (r.gap a i t/2) : ℝ):ℂ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have eF : radialDerivFactor x = radQ x + x*(2/(1-x)^2) := by
      unfold radialDerivFactor radQ; field_simp; ring
    have eG : cis (-r.W t) * gz r.W z u = x := by rw [hx, mul_comm]
    rw [Finset.sum_add_distrib, eA, eB, eC, eF]
    have eH : ((2/Real.sqrt q:ℝ):ℂ) * cis (-r.W t) / (1 - x) * (gz r.W z u * radQ x) =
        2/s*x/(1-x)*radQ x := by
      rw [← eG]; push_cast; ring
    rw [eH]
    push_cast
    rw [← hsdef]
    field_simp
    ring
  rw [hD]
  simp only [angT, angW, angWW, logDens, Complex.add_im, Complex.im_sum, Complex.im_mul_ofReal,
    Complex.im_ofReal_mul]
  rfl

/-- The noise coefficient of the driver term is minus the Poisson factor. -/
theorem angW_noise (hq : 0 < q) (hK : K ⊆ radialDomain r.W T) (z : K) {u : ℝ}
    (hu : u ∈ Icc 0 (T:ℝ)) :
    Real.sqrt q * angW r.W q 2 z u (r.W u.toNNReal) = -r.poisson u.toNNReal z := by
  have hz : (z:ℂ) ∈ r.dom u.toNNReal := dom_mono (Real.toNNReal_le_iff_le_coe.2 hu.2) (hK z.2)
  have h := diskAngleTerm_driver_noise hq (gz r.W z u * cis (-r.W u.toNNReal))
  rw [Complex.im_ofReal_mul] at h
  rw [Radial.poisson, ite_eq_left hz]
  exact h

/-- The variance coefficient of the explicit mean. -/
def varCoef (r : Radial) (q : ℝ) (z : K) (u : ℝ) : ℝ :=
  q/2 * angWW r.W q 2 z u (r.W u.toNNReal)

/-- The control of the drift terms. -/
def ctrl (r : Radial) (a : CircleWord) (q b : ℝ) (u : ℝ) : ℝ :=
  |driftW r a q b u| + ∑ i : a.Idx, |Real.cot (r.gap a i u.toNNReal/2)|

theorem mean_bookkeeping {ι : Type*} [Fintype ι]
    {C F0v F0u Lv Lu L I0 P k g gg σ x y d X V0 ε ε' : ℝ} {Fv Fu I V : ι → ℝ}
    (hL : Lv - Lu = L) (h0 : I0 + ∑ i, I i + L = 0) (hP : σ * g = -P) (hk : k = σ^2/2 * gg)
    (e0 : |F0v - F0u - σ * g * x - I0 - σ^2/2 * gg * y| ≤ ε' * (d + V0 + X))
    (e1 : ∀ i, |Fv i - Fu i - I i| ≤ ε' * (d + V i + X))
    (hε : ε' * ((Fintype.card ι:ℝ) + 1) = ε) (hε' : 0 ≤ ε')
    (hV0 : 0 ≤ V0) (hV : ∀ i, 0 ≤ V i) :
    |C + (F0v + ∑ i, Fv i + Lv) - (C + (F0u + ∑ i, Fu i + Lu)) + P * x - k * y| ≤
      ε * (d + (V0 + ∑ i, V i) + X) := by
  have hid : C + (F0v + ∑ i, Fv i + Lv) - (C + (F0u + ∑ i, Fu i + Lu)) + P * x - k * y =
      (F0v - F0u - σ * g * x - I0 - σ^2/2 * gg * y) + ∑ i, (Fv i - Fu i - I i) := by
    simp only [Finset.sum_sub_distrib, hP, hk]
    linear_combination hL + h0
  have hs := (Finset.abs_sum_le_sum_abs (fun i => Fv i - Fu i - I i) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => e1 i)
  have hs' : ∑ i : ι, ε' * (d + V i + X) = ε' * ((Fintype.card ι:ℝ) * (d + X) + ∑ i, V i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add e0 (hs.trans_eq hs')).trans ?_)
  rw [← hε, ← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε'
  have hc : 0 ≤ (Fintype.card ι:ℝ) := by positivity
  have hVs : 0 ≤ ∑ i, V i := Finset.sum_nonneg fun i _ => hV i
  nlinarith [mul_nonneg hc hV0, mul_nonneg hc hVs]

section Solution

variable {B : Angle}

theorem cot_integrable {μ : ℝ} (h : r.solves q μ a B) (hT : (T:ℝ≥0∞) ≤ r.life) (i : a.Idx) :
    IntervalIntegrable (fun u : ℝ => Real.cot (r.gap a i u.toNNReal/2)) volume 0 T :=
  GapContraction.intervalIntegrable_cot (((h.1.2.1 i.val).add continuous_const).sub h.1.1)
    ((h.2 T hT).2.2.1 i).1

theorem driftW_integrable {μ : ℝ} (h : r.solves q μ a B) (hT : (T:ℝ≥0∞) ≤ r.life) :
    IntervalIntegrable (driftW r a q b) volume 0 T := by
  unfold driftW
  refine intervalIntegrable_const.sub (IntervalIntegrable.div_const ?_ _)
  have := IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
    (f := fun i (u : ℝ) => a.ρ i * Real.cot (r.gap a i u.toNNReal/2))
    (μ := volume) (a := 0) (b := (T:ℝ)) fun i _ => (cot_integrable h hT i).const_mul _
  refine this.congr fun u _ => ?_
  simp

theorem ctrl_integrable {μ : ℝ} (h : r.solves q μ a B) (hT : (T:ℝ≥0∞) ≤ r.life) :
    IntervalIntegrable (ctrl r a q b) volume 0 T := by
  unfold ctrl
  refine (driftW_integrable h hT).abs.add ?_
  have := IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
    (f := fun i (u : ℝ) => |Real.cot (r.gap a i u.toNNReal/2)|)
    (μ := volume) (a := 0) (b := (T:ℝ)) fun i _ => (cot_integrable h hT i).abs
  refine this.congr fun u _ => ?_
  simp

/-- **The second order expansion of the explicit mean**, uniformly on `K`. -/
theorem local_survivorMean (hq : 0 < q) (h : r.solves q (b/Real.sqrt q) a B)
    (hT : (T:ℝ≥0∞) ≤ r.life) (hKc : IsCompact K) (hK : K ⊆ radialDomain r.W T)
    (hB : ContinuousOn (fun u : ℝ => B u.toNNReal) (Icc 0 (T:ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (z : K) (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ T → v - u ≤ δ →
      |r.survivorMean a q b C v.toNNReal z - r.survivorMean a q b C u.toNNReal z +
          r.poisson u.toNNReal z * (B v.toNNReal - B u.toNNReal) -
          varCoef r q z u * ((B v.toNNReal - B u.toNNReal)^2 - (v-u))| ≤
        ε * ((v-u) + (∫ s in u..v, ctrl r a q b s) + (B v.toNNReal - B u.toNNReal)^2) := by
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (h.1.1.comp continuous_real_toNNReal).continuousOn
  have hT0 : (0:ℝ) ≤ T := T.2
  have hle : ∀ u ∈ Icc 0 (T:ℝ), (u.toNNReal:ℝ≥0∞) ≤ r.life := fun u hu =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)).trans hT
  have hqs : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.2 hq
  have hqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hcotI := cot_integrable h hT
  have hsub : ∀ (i : a.Idx), ∀ u ∈ Icc 0 (T:ℝ), IntervalIntegrable
      (fun s : ℝ => a.ρ i * Real.cot (r.gap a i s.toNNReal/2)) volume 0 u := fun i u hu =>
    ((hcotI i).mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hT0]; exact Icc_subset_Icc_right hu.2)).const_mul _
  -- the driver
  have hWeq : ∀ u ∈ Icc 0 (T:ℝ), r.W u.toNNReal = a.w + Real.sqrt q * B u.toNNReal +
      ∫ s in (0:ℝ)..u, driftW r a q b s := by
    intro u hu
    have hcu : ((u.toNNReal:ℝ≥0):ℝ) = u := Real.coe_toNNReal u hu.1
    rw [(h.2 u.toNNReal (hle u hu)).2.2.2]
    have hI : ∫ s in (0:ℝ)..u, driftW r a q b s = Real.sqrt q * b * u -
        (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) u.toNNReal)/2 := by
      unfold driftW
      have hsI : IntervalIntegrable (fun s : ℝ => (∑ i : a.Idx,
          a.ρ i * Real.cot (r.gap a i s.toNNReal/2))/2) volume 0 u := by
        refine IntervalIntegrable.div_const ?_ _
        have := IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
          (f := fun i (s : ℝ) => a.ρ i * Real.cot (r.gap a i s.toNNReal/2))
          (μ := volume) (a := 0) (b := u) fun i _ => hsub i u hu
        exact this.congr fun s _ => by simp
      rw [intervalIntegral.integral_sub intervalIntegrable_const hsI,
        intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_finsetSum fun i _ => hsub i u hu]
      simp only [intervalIntegral.integral_const_mul, cotInt, hcu, smul_eq_mul, sub_zero]
      ring
    rw [hI, hcu]
    have : q * (b/Real.sqrt q) = Real.sqrt q * b := by
      field_simp
      rw [sq, hqq]; ring
    rw [this]; ring
  have hVeq : ∀ (i : a.Idx), ∀ u ∈ Icc 0 (T:ℝ), r.V i.val u.toNNReal = a.v i + 0 * B u.toNNReal +
      ∫ s in (0:ℝ)..u, Real.cot (r.gap a i s.toNNReal/2) := by
    intro i u hu
    rw [((h.2 u.toNNReal (hle u hu)).2.2.1 i).2, zero_mul, add_zero, cotInt, Real.coe_toNNReal u hu.1]
  have hn : 0 < (Fintype.card a.Idx:ℝ) + 1 := by positivity
  set ε' := ε/((Fintype.card a.Idx:ℝ) + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε hn
  obtain ⟨δ0, hδ0, H0⟩ := local_ito (Z := K) hT0 (jcont_angT hW hK q 2) (jcont_angW hW hK q 2)
    (jcont_angWW hW hK q 2) (angF_sub hW hK q 2) (fun z u hu w => hasDerivAt_angF hK hq z hu w)
    (fun z u hu w => hasDerivAt_angW hK hq z hu w) hB (driftW_integrable h hT) hWeq hε'0
  have Hm := fun i : a.Idx => local_ito (Z := K) hT0 (jcont_angT hW hK q (a.ρ i))
    (jcont_angW hW hK q (a.ρ i)) (jcont_angWW hW hK q (a.ρ i)) (angF_sub hW hK q (a.ρ i))
    (fun z u hu w => hasDerivAt_angF hK hq z hu w) (fun z u hu w => hasDerivAt_angW hK hq z hu w)
    hB (hcotI i) (hVeq i) hε'0
  choose δ1 hδ1 H1 using Hm
  obtain ⟨δ2, hδ2, H2⟩ : ∃ δ2 > 0, ∀ i, δ2 ≤ δ1 i := by
    rcases isEmpty_or_nonempty a.Idx with he | he
    · exact ⟨1, one_pos, fun i => (he.false i).elim⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_min δ1
      exact ⟨δ1 i0, hδ1 i0, hi0⟩
  refine ⟨min δ0 δ2, lt_min hδ0 hδ2, fun z u v hu huv hv hd => ?_⟩
  have huI : u ∈ Icc 0 (T:ℝ) := ⟨hu, huv.trans hv⟩
  have hvI : v ∈ Icc 0 (T:ℝ) := ⟨hu.trans huv, hv⟩
  have e0 := H0 z u v hu huv hv (hd.trans (min_le_left _ _))
  have e1 := fun i => H1 i z u v hu huv hv ((hd.trans (min_le_right _ _)).trans (H2 i))
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    sub_zero] at e1
  -- the integrals
  have hsubI : Icc u v ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc hu hv
  have hmono : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T → IntervalIntegrable g volume u v :=
    fun hg => hg.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hT0]; exact hsubI)
  have hci : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 (T:ℝ)) → IntervalIntegrable g volume u v :=
    fun hg => (hg.mono hsubI).intervalIntegrable_of_Icc huv
  have hVc : ∀ i : a.Idx, ContinuousOn (fun u : ℝ => r.V i.val u.toNNReal) (Icc 0 (T:ℝ)) := fun i =>
    ((h.1.2.1 i.val).comp continuous_real_toNNReal).continuousOn
  have hprod : ∀ {g k : ℝ → ℝ}, ContinuousOn g (Icc 0 (T:ℝ)) → IntervalIntegrable k volume 0 T →
      IntervalIntegrable (fun s => g s * k s) volume u v := fun hg hk =>
    (hmono hk).continuousOn_mul (by rw [uIcc_of_le huv]; exact hg.mono hsubI)
  have i0 : IntervalIntegrable (fun s : ℝ => angT r.W q 2 z s (r.W s.toNNReal) +
      angW r.W q 2 z s (r.W s.toNNReal) * driftW r a q b s +
      (Real.sqrt q)^2/2 * angWW r.W q 2 z s (r.W s.toNNReal)) volume u v :=
    ((hci ((jcont_angT hW hK q 2).along hW z)).add (hprod ((jcont_angW hW hK q 2).along hW z)
      (driftW_integrable h hT))).add ((hci ((jcont_angWW hW hK q 2).along hW z)).const_mul _)
  have i1 : ∀ i : a.Idx, IntervalIntegrable (fun s : ℝ => angT r.W q (a.ρ i) z s (r.V i.val s.toNNReal) +
      angW r.W q (a.ρ i) z s (r.V i.val s.toNNReal) * Real.cot (r.gap a i s.toNNReal/2)) volume u v :=
    fun i => (hci ((jcont_angT hW hK q (a.ρ i)).along (hVc i) z)).add
      (hprod ((jcont_angW hW hK q (a.ρ i)).along (hVc i) z) (hcotI i))
  have i1' : IntervalIntegrable (fun s : ℝ => ∑ i : a.Idx,
      (angT r.W q (a.ρ i) z s (r.V i.val s.toNNReal) +
      angW r.W q (a.ρ i) z s (r.V i.val s.toNNReal) * Real.cot (r.gap a i s.toNNReal/2))) volume u v := by
    have := IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
      (f := fun i (s : ℝ) => angT r.W q (a.ρ i) z s (r.V i.val s.toNNReal) +
        angW r.W q (a.ρ i) z s (r.V i.val s.toNNReal) * Real.cot (r.gap a i s.toNNReal/2))
      (μ := volume) (a := u) (b := v) fun i _ => i1 i
    exact this.congr fun s _ => by simp
  have hLc := logDens_continuousOn (q := q) (b := b) (a := a) hW (hK z.2)
  have i2 : IntervalIntegrable (logDens r a q b z) volume u v := hci hLc
  have hzero : (∫ s in u..v, (angT r.W q 2 z s (r.W s.toNNReal) +
      angW r.W q 2 z s (r.W s.toNNReal) * driftW r a q b s +
      (Real.sqrt q)^2/2 * angWW r.W q 2 z s (r.W s.toNNReal))) +
      (∑ i : a.Idx, ∫ s in u..v, (angT r.W q (a.ρ i) z s (r.V i.val s.toNNReal) +
      angW r.W q (a.ρ i) z s (r.V i.val s.toNNReal) * Real.cot (r.gap a i s.toNNReal/2))) +
      (∫ s in u..v, logDens r a q b z s) = 0 := by
    rw [← intervalIntegral.integral_finsetSum fun i _ => i1 i,
      ← intervalIntegral.integral_add i0 i1', ← intervalIntegral.integral_add (i0.add i1') i2]
    refine intervalIntegral.integral_zero_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Icc).1 (ae_diskComplexDrift_im_zero hq h hT)
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le huv] at hsI
    have hsI' : s ∈ Icc 0 (T:ℝ) := hsubI (Ioc_subset_Icc_self hsI)
    have hgz := gz_mem hK z.2 hsI'
    rw [drift_identity hq z s hgz]
    exact hs hsI' _ (by rw [norm_mul_cis]; exact hgz)
  have hlogI : (∫ s in (0:ℝ)..v, logDens r a q b z s) - ∫ s in (0:ℝ)..u, logDens r a q b z s =
      ∫ s in u..v, logDens r a q b z s := by
    refine intervalIntegral.integral_interval_sub_left ?_ ?_
    · exact (hLc.mono (Icc_subset_Icc_right hvI.2)).intervalIntegrable_of_Icc hvI.1
    · exact (hLc.mono (Icc_subset_Icc_right huI.2)).intervalIntegrable_of_Icc huI.1
  have hcI : ∫ s in u..v, ctrl r a q b s = (∫ s in u..v, |driftW r a q b s|) +
      ∑ i : a.Idx, ∫ s in u..v, |Real.cot (r.gap a i s.toNNReal/2)| := by
    unfold ctrl
    have hsI : IntervalIntegrable (fun s : ℝ => ∑ i : a.Idx, |Real.cot (r.gap a i s.toNNReal/2)|)
        volume u v := by
      have := IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
        (f := fun i (s : ℝ) => |Real.cot (r.gap a i s.toNNReal/2)|)
        (μ := volume) (a := u) (b := v) fun i _ => (hmono (hcotI i)).abs
      exact this.congr fun s _ => by simp
    rw [intervalIntegral.integral_add (hmono (driftW_integrable h hT)).abs hsI,
      intervalIntegral.integral_finsetSum fun i _ => (hmono (hcotI i)).abs]
  rw [survivorMean_expr hW hK z hvI, survivorMean_expr hW hK z huI, hcI]
  exact mean_bookkeeping hlogI hzero (angW_noise hq hK z huI)
    (by rw [varCoef, sq, hqq]) e0 e1 (by rw [hε']; field_simp) hε'0.le
    (intervalIntegral.integral_nonneg huv fun _ _ => abs_nonneg _)
    fun i => intervalIntegral.integral_nonneg huv fun _ _ => abs_nonneg _

end Solution

end IGBlueprint.Lib.N21_1Survivor
