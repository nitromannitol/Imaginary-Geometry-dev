import IGBlueprint.Lib.ExtZhanGen
import InteractingSLE.Spec.Sec2.OneForceLaw

/-! # Scaling, and independence of the probability space -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper QuantumZipper.RS InteractingSLE

namespace IGBlueprint.Lib.ExtZhan

section Path

variable {W W' : ℝ → ℝ} {ι : Type} [Fintype ι] {t a : ℝ}

theorem scale_int (g : ℝ → ℝ) (a t : ℝ) :
    a ^ 2 * ∫ s in (0 : ℝ)..t, g (a ^ 2 * s) = ∫ s in (0 : ℝ)..a ^ 2 * t, g s := by
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := t) (f := g) (a ^ 2)
  simpa using this

theorem scale_sol (h : Alive W) (ha : 0 < a) (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) {y : ℝ}
    (hy : 0 < y) (T : ℝ) :
    IsForwardSol W' (y : ℂ) T (fun s => ((X W (a * y) (a ^ 2 * s) / a : ℝ) : ℂ)) := by
  have hay := mul_pos ha hy
  have hmap : MapsTo (fun r => a ^ 2 * r) (Icc 0 T) (Ici 0) := fun r hr =>
    mem_Ici.2 (mul_nonneg (by positivity) hr.1)
  refine ⟨Complex.continuous_ofReal.comp_continuousOn
    (((h.contOn hay).comp (by fun_prop) hmap).div_const _), fun r hr => ⟨?_, ?_⟩⟩
  · exact Complex.ofReal_ne_zero.2 (div_pos (h.X_pos hay (hmap hr)) ha).ne'
  · have h1 := h.X_eq hay (hmap hr)
    have h2 := scale_int (fun s => 2 / X W (a * y) s) a r
    have h5 : (∫ s in (0 : ℝ)..r, (2 : ℂ) / ((X W (a * y) (a ^ 2 * s) / a : ℝ) : ℂ)) =
        ((a * ∫ s in (0 : ℝ)..r, 2 / X W (a * y) (a ^ 2 * s) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div]
      congr 1; field_simp
    have h6 : X W (a * y) (a ^ 2 * r) / a =
        y - W (a ^ 2 * r) / a + a * ∫ s in (0 : ℝ)..r, 2 / X W (a * y) (a ^ 2 * s) := by
      rw [h1, ← h2]; field_simp
    rw [h5, hW r hr.1]
    change ((X W (a * y) (a ^ 2 * r) / a : ℝ) : ℂ) = _
    rw [h6]; push_cast; ring

theorem Alive.scale (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) : Alive W' :=
  ⟨hc, by rw [hW 0 le_rfl]; simp [h.zero], fun _ hy T _ => ⟨_, scale_sol h ha hW hy T⟩⟩

theorem X_scale (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) {y : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    X W' y t = X W (a * y) (a ^ 2 * t) / a := by
  have := InteractingSLE.fwdMap_eq_of_isForwardSol hc (scale_sol h ha hW hy t) ⟨ht, le_rfl⟩
  unfold X at this ⊢
  rw [this]; simp

theorem In_scale (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) {y : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    In W' y t = In W (a * y) (a ^ 2 * t) := by
  rw [In, In, ← scale_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [X_scale h ha hc hW hy hs.1]
  have := (h.X_pos (mul_pos ha hy) (mul_nonneg (sq_nonneg a) hs.1)).ne'
  field_simp

theorem L2_scale (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (ht : 0 ≤ t) :
    L2 W' y z t = L2 W (a * y) (a * z) (a ^ 2 * t) := by
  rw [L2, L2, ← scale_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [X_scale h ha hc hW hy hs.1, X_scale h ha hc hW hz hs.1]
  have := (h.X_pos (mul_pos ha hy) (mul_nonneg (sq_nonneg a) hs.1)).ne'
  have := (h.X_pos (mul_pos ha hz) (mul_nonneg (sq_nonneg a) hs.1)).ne'
  field_simp

theorem Tame.scale (hT : Tame W) (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) : Tame W' := by
  intro u v hu huv
  have hv := hu.trans huv
  obtain ⟨S, η, hS, hη, hb⟩ := hT (a * u) (a * v) (by positivity) (by gcongr)
  refine ⟨(a + 1) * S, η, by positivity, hη, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hb (a ^ 2 * t) (by positivity)
  rw [L2_scale h ha hc hW hu hv ht, D_eq, X_scale h ha hc hW hu ht, In_scale h ha hc hW hu ht,
    In_scale h ha hc hW hv ht]
  rw [D_eq] at h1
  have hE := Real.exp_pos (-(η * In W (a * u) (a ^ 2 * t)))
  constructor
  · calc Real.exp (-In W (a * v) (a ^ 2 * t)) / (X W (a * u) (a ^ 2 * t) / a)
        = a * (Real.exp (-In W (a * v) (a ^ 2 * t)) / X W (a * u) (a ^ 2 * t)) := by field_simp
      _ ≤ a * (S * Real.exp (-(η * In W (a * u) (a ^ 2 * t)))) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hS hE]
  · nlinarith

theorem acc_scale (h : Alive W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (m : ι → ι → ℝ) (ht : 0 ≤ t) :
    acc W' x (lamR m) t = acc W (a • x) (lamR m) (a ^ 2 * t) := by
  rw [acc, acc, ← scale_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [lamR, Finset.mul_sum, Xv, X_scale h ha hc hW (hx _) hs.1, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := (h.X_pos (mul_pos ha (hx i)) (mul_nonneg (sq_nonneg a) hs.1)).ne'
  have := (h.X_pos (mul_pos ha (hx j)) (mul_nonneg (sq_nonneg a) hs.1)).ne'
  field_simp

omit [Fintype ι] in
theorem Cfg.smul {i j : ι} {x : ι → ℝ} (hx : x ∈ Cfg i j) (ha : 0 < a) : a • x ∈ Cfg i j :=
  ⟨mul_pos ha hx.1, mul_lt_mul_of_pos_left hx.2.1 ha, fun k h1 h2 =>
    ⟨mul_lt_mul_of_pos_left (hx.2.2 k h1 h2).1 ha, mul_lt_mul_of_pos_left (hx.2.2 k h1 h2).2 ha⟩⟩

theorem Lam_scale (h : Alive W) (hT : Tame W) (ha : 0 < a) (hc : Continuous W')
    (hW : ∀ s, 0 ≤ s → W' s = W (a ^ 2 * s) / a) (m : ι → ι → ℝ) {i j : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg i j) : Lam W' m x = Lam W m (a • x) := by
  have h1 := tendsto_acc (h.scale ha hc hW) (hT.scale h ha hc hW) m hx
  have h2 := (tendsto_acc h hT m (Cfg.smul hx ha)).comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < a ^ 2 by positivity))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (acc_scale h ha hc hW (Cfg.pos hx) m ht).symm

end Path

variable {κ : ℝ} {ι : Type} [Fintype ι]
variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {𝓕' : Filtration ℝ≥0 mΩ'}
  {B' : ℝ≥0 → Ω' → ℝ}

/-- The function does not depend on the probability space. -/
theorem FF_congr (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) (tf' : TFrame κ P' 𝓕' B')
    (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : FF κ P B m x = FF κ P' B' m x := by
  have hP := tf.bm.isProbabilityMeasure'
  have hP' := tf'.bm.isProbabilityMeasure'
  have hBm : ∀ t, Measurable (B t) := fun t => (tf.bm.2.1 t).mono (𝓕.le t) le_rfl
  have hBm' : ∀ t, Measurable (B' t) := fun t => (tf'.bm.2.1 t).mono (𝓕'.le t) le_rfl
  obtain ⟨G, hG⟩ := exists_canon hκ hκ4 tf.toFrame
  have hl := map_toCPath_eq tf.bm.1.toIsPreBrownianReal tf'.bm.1.toIsPreBrownianReal hBm hBm' tf.cont tf'.cont
  rw [FF_eq_Psi tf hG m hx, FF_eq_Psi tf' (hl ▸ hG) m hx, hl]

theorem exists_tframe (hκ : 0 < κ) (hκ4 : κ < 4) : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ), TFrame κ P 𝓕 B := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, hB, hc, -⟩ := InteractingSLE.OneForce.exists_filteredBrownian
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  obtain ⟨G, -, -, -, 𝓖, tf⟩ := exists_goodset hκ hκ4
    (isBrownianReal_canonBM hB.1.toIsPreBrownianReal hBm hc)
  exact ⟨G, _, _, 𝓖, _, tf⟩

/-- **Scale invariance.** -/
theorem FF_scale (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) (m : ι → ι → ℝ) {i j : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg i j) {a : ℝ} (ha : 0 < a) : FF κ P B m (a • x) = FF κ P B m x := by
  have hBm : ∀ t, Measurable (B t) := fun t => (tf.bm.2.1 t).mono (𝓕.le t) le_rfl
  set c : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩ with hc
  have hc0 : c ≠ 0 := fun h => by
    have : (c : ℝ) = 0 := by rw [h]; rfl
    exact (pow_pos ha 2).ne' this
  have hpre := tf.bm.1.toIsPreBrownianReal.smul hc0
  set B1 : ℝ≥0 → Ω → ℝ := fun t ω => (√(c : ℝ))⁻¹ * B (c * t) ω with hB1
  have hsq : √(c : ℝ) = a := Real.sqrt_sq ha.le
  have hc1 : ∀ ω, Continuous (B1 · ω) := fun ω =>
    continuous_const.mul ((tf.cont ω).comp (continuous_const.mul continuous_id))
  have hm1 : ∀ t, Measurable (B1 t) := fun t => (hBm _).const_mul _
  have hbm1 : IsBrownianReal B1 P := ⟨hpre, ae_of_all _ hc1⟩
  have hdr : ∀ ω, ∀ s : ℝ, 0 ≤ s → drive κ B1 ω s = drive κ B ω (a ^ 2 * s) / a := by
    intro ω s hs
    have e : (a ^ 2 * s).toNNReal = c * s.toNNReal := by
      rw [Real.toNNReal_mul (sq_nonneg a)]
      congr 1; exact Real.toNNReal_of_nonneg (sq_nonneg a)
    simp only [drive, hB1, hsq, e]; ring
  have tf1 : TFrame κ P _ B1 := ⟨⟨ZhanGT4.A1RefCD.isFilteredBrownianReal_natural hbm1 hm1, hc1,
    fun ω => (tf.alive ω).scale ha (drive_cont (hc1 ω)) (hdr ω)⟩,
    fun ω => (tf.tame ω).scale (tf.alive ω) ha (drive_cont (hc1 ω)) (hdr ω)⟩
  rw [FF_congr hκ hκ4 tf tf1 m hx]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Lam_scale (tf.alive ω) (tf.tame ω) ha (drive_cont (hc1 ω)) (hdr ω) m hx]

/-- The Euler equation. -/
theorem euler_FF (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) (m : ι → ι → ℝ) {i j : ι}
    (hF : ContDiffOn ℝ 1 (FF κ P B m) (Cfg i j)) {x : ι → ℝ} (hx : x ∈ Cfg i j) :
    fderiv ℝ (FF κ P B m) x x = 0 := by
  have h1 : HasFDerivAt (FF κ P B m) (fderiv ℝ (FF κ P B m) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((hF.contDiffAt ((isOpen_Cfg i j).mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h3 := h1.comp_hasDerivAt (1 : ℝ) h2
  have h4 : HasDerivAt (fun s : ℝ => FF κ P B m (s • x)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (FF κ P B m x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
    exact FF_scale hκ hκ4 tf m hx hs
  exact h3.unique h4

end IGBlueprint.Lib.ExtZhan
