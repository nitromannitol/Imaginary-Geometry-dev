import IGBlueprint.Lib.N29_4FinLast

/-!
# Node 44.2, step `EdgeStep`: the energy of a high bump along a path

`var_inc`: while the path stays far below the bump, the Green energy of the bump in the exterior decreases, and at most at the speed of
the capacity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Restart
open QuantumZipper (greenH)

variable {a : HalfPath} {s t : ℝ≥0} {M : ℝ}

theorem log_ratio {x y ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (h : |y - x| ≤ ε * x) : |Real.log y - Real.log x| ≤ 2 * ε := by
  have h1 := abs_le.1 h
  have hy : 0 < y := by nlinarith
  have h2 : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy.ne' hx.ne').symm
  rw [h2, abs_le]
  have hr1 : 1 - ε ≤ y / x := by rw [le_div_iff₀ hx]; nlinarith
  have hr2 : y / x ≤ 1 + ε := by rw [div_le_iff₀ hx]; nlinarith
  have hr0 : 0 < y / x := div_pos hy hx
  constructor
  · have h3 := Real.one_sub_inv_le_log_of_pos hr0
    have h4 : (y / x)⁻¹ ≤ 1 + 2 * ε := by
      rw [inv_le_comm₀ hr0 (by linarith)]
      refine le_trans ?_ hr1
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hr0
    linarith

/-- **The Green kernel of a small hull at high points.** -/
theorem green_small {C : Set ℂ} (hC : IsHPHull C) (hM : 1 ≤ M) (hCM : C ⊆ closedBall 0 (6 * M)) {δ : ℝ} (hδ : HPHull.hcap ⟨C, hC⟩ = 2 * δ)
    (hδM : δ ≤ M ^ 2 / 2) {u v : ℂ} (hu : 25 * M ≤ u.im) (hv : 25 * M ≤ v.im) :
    |greenH u v - greenH (ConformalImage.mapOut C u) (ConformalImage.mapOut C v)| ≤ 2 * δ := by
  have hM0 : 0 < M := by linarith
  have hδ0 : 0 ≤ δ := by have := HPHull.hcap_nonneg ⟨C, hC⟩; linarith
  have hg := ConformalImage.isMapOut_mapOut hC
  set k : ℂ → ℂ := fun u => ConformalImage.mapOut C u - u with hk
  have hin : ∀ w : ℂ, 24 * M ≤ w.im → w ∈ QuantumZipper.H \ C := fun w hw => by
    refine ⟨show 0 < w.im by linarith, fun hwC => ?_⟩
    have h2 := mem_closedBall_zero_iff.1 (hCM hwC)
    linarith [N29_4Fin.im_le_norm (z := w)]
  have hsub : ∀ w : ℂ, 25 * M ≤ w.im → ∀ v ∈ closedBall w M, 24 * M ≤ v.im := fun w hw v hv => by
    have h1 := (abs_im_le_norm (v - w)).trans (mem_closedBall_iff_norm.1 hv)
    rw [sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have hd : DifferentiableOn ℂ k (QuantumZipper.H \ C) := hg.1.1.sub differentiableOn_id
  have hder : ∀ w : ℂ, 25 * M ≤ w.im → ‖deriv k w‖ ≤ δ / (3 * M ^ 2) ∧ DifferentiableAt ℂ k w := fun w hw => by
    have hD : closedBall w M ⊆ QuantumZipper.H \ C := fun v hv => hin v (hsub w hw v hv)
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hM0 (hd.diffContOnCl_ball hD)
      (fun u hu => small_sub hC hM0 hCM hδ (hsub w hw u (sphere_subset_closedBall hu)))
    refine ⟨h1.trans (le_of_eq ?_), (hd.differentiableAt (mem_of_superset (closedBall_mem_nhds w hM0) hD))⟩
    field_simp
  have hcv : Convex ℝ {w : ℂ | 25 * M ≤ w.im} := convex_halfSpace_im_ge _
  set ε := δ / (3 * M ^ 2) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hε, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg M]
  have hεδ : 4 * ε ≤ 2 * δ := by
    have : ε ≤ δ / 3 := div_le_div_of_nonneg_left hδ0 (by norm_num) (by nlinarith)
    linarith
  have hlip := hcv.norm_image_sub_le_of_norm_deriv_le (f := k) (C := ε) (fun w hw => (hder w hw).2) (fun w hw => (hder w hw).1) hv hu
  have e1 : ConformalImage.mapOut C u - ConformalImage.mapOut C v = (u - v) + (k u - k v) := by simp only [hk]; ring
  have h1 : |Real.log ‖ConformalImage.mapOut C u - ConformalImage.mapOut C v‖ - Real.log ‖u - v‖| ≤ 2 * ε := by
    rcases eq_or_ne u v with rfl | hne
    · simp; positivity
    refine log_ratio (norm_pos_iff.2 (sub_ne_zero.2 hne)) hε0 hε1 ?_
    rw [e1]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]; exact hlip
  have e2 : ConformalImage.mapOut C u - conj (ConformalImage.mapOut C v) = (u - conj v) + (k u - conj (k v)) := by
    simp only [hk, map_sub]; ring
  have hbig : 50 * M ≤ ‖u - conj v‖ := by
    refine le_trans ?_ (N29_4Fin.im_le_norm (z := u - conj v))
    simp only [sub_im, conj_im]; linarith
  have h2 : |Real.log ‖ConformalImage.mapOut C u - conj (ConformalImage.mapOut C v)‖ - Real.log ‖u - conj v‖| ≤ 2 * ε := by
    refine log_ratio (by linarith) hε0 hε1 ?_
    rw [e2]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    have h3 := small_sub hC hM0 hCM hδ (w := u) (by linarith)
    have h4 := small_sub hC hM0 hCM hδ (w := v) (by linarith)
    have h5 : δ / (3 * M) = ε * M := by rw [hε]; field_simp
    rw [h5] at h3 h4
    nlinarith
  unfold QuantumZipper.greenH
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The Green kernel along a path at high points.** -/
theorem green_inc (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) (hst : s ≤ t) {x y : ℂ} (hx : 26 * M ≤ x.im)
    (hy : 26 * M ≤ y.im) : |greenH (Gf a s x) (Gf a s y) - greenH (Gf a t x) (Gf a t y)| ≤ 2 * ((a.cap t : ℝ) - a.cap s) := by
  have hM' : 0 < M := by linarith
  obtain ⟨C, hC, hCM, hcap, h⟩ := incr_hull ha hM' hM hst
  have hm : ∀ {z : ℂ}, 26 * M ≤ z.im → z ∈ QuantumZipper.H \ Kf a t := fun {z} hz =>
    mem_ext hM'.le hM (by linarith) (by linarith [N29_4Fin.im_le_norm (z := z)])
  have hi : ∀ {z : ℂ}, 26 * M ≤ z.im → 25 * M ≤ (Gf a s z).im := fun {z} hz => by
    have := im_far ha hM' (fun u hu => hM u (hu.trans hst)) (z := z) (by linarith)
    linarith
  rw [(h x (hm hx)).2.1, (h y (hm hy)).2.1]
  refine green_small hC hM0 hCM hcap ?_ (hi hx) (hi hy)
  have h3 := two_cap_le ha hM' hM
  have h4 : (0 : ℝ) ≤ a.cap s := NNReal.coe_nonneg _
  linarith

/-- The energy of a bump in the exterior, as an integral. -/
theorem var_int (ha : a.valid) {z : ℂ} (hz : closedBall z 1 ⊆ a.exterior t) :
    Integrable (fun p : ℂ × ℂ => GFF.bumpFun z 1 p.1 * GFF.bumpFun z 1 p.2 * greenH (Gf a t p.1) (Gf a t p.2)) ((volume : Measure ℂ).prod volume) ∧
    greenCov (a.exterior t) (GFF.bumpFun z 1) (GFF.bumpFun z 1) =
      ∫ p : ℂ × ℂ, GFF.bumpFun z 1 p.1 * GFF.bumpFun z 1 p.2 * greenH (Gf a t p.1) (Gf a t p.2) ∂((volume : Measure ℂ).prod volume) := by
  have hop := isOpen_ext ha t
  let V : TopologicalSpace.Opens ℂ := ⟨a.exterior t, hop⟩
  have hVH : (V : Set ℂ) ⊆ QuantumZipper.H := ext_sub ha t
  have hg := mapOut ha t
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (Gf a t) (V : Set ℂ) QuantumZipper.H := by
    change SupercriticalConformalCovariance.IsConformalBijection (Gf a t) (a.exterior t) QuantumZipper.H
    rw [ext_eq ha]; exact hg.1
  have hm : QuantumZipper.K3.IsConformalOnto (Gf a t) V QuantumZipper.H :=
    (isConformalBijection_iff_isConformalOnto hop).1 hbij
  let φ : LQGMetric.TestOn V := GFF.bumpTest z one_pos hz
  have g := LQGMetric.zeroGFFTestCov_eq_green (V := V) hVH hm φ φ
  refine ⟨?_, g⟩
  obtain ⟨M1, R1, b1⟩ := LQGMetric.bddDens_test φ.continuous φ.hasCompactSupport
  have hf0 : ∀ x ∉ (V : Set ℂ), φ x = 0 := fun x hx => φ.zero_on_compl hx
  have hφ0 : ∀ x, 0 ≤ φ x := GFF.bumpFun_nonneg z 1
  have hi := LQGMetric.integrable_greenDensProd hm φ.continuous φ.continuous hf0 hf0 (LQGMetric.kerInt_ne_top hm hVH b1 b1)
  refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [LQGMetric.greenDensProd]
  by_cases h1 : p.1 ∈ (V : Set ℂ)
  · by_cases h2 : p.2 ∈ (V : Set ℂ)
    · rw [QuantumZipper.K3.confMod_eqOn h1, QuantumZipper.K3.confMod_eqOn h2, max_eq_left (hφ0 _), max_eq_left (hφ0 _)]; rfl
    · have : GFF.bumpFun z 1 p.2 = 0 := hf0 _ h2
      simp [hf0 _ h2, this]
  · have : GFF.bumpFun z 1 p.1 = 0 := hf0 _ h1
    simp [hf0 _ h1, this]

/-- The energy of the bump at `z` in the exterior. -/
def bv (a : HalfPath) (z : ℂ) (t : ℝ≥0) : ℝ := greenCov (a.exterior t) (GFF.bumpFun z 1) (GFF.bumpFun z 1)

/-- **The energy of a high bump decreases at most at the speed of the capacity.** -/
theorem var_inc (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) (hst : s ≤ t) {z : ℂ} (hz : 26 * M + 1 ≤ z.im) :
    0 ≤ bv a z s - bv a z t ∧ bv a z s - bv a z t ≤ 2 * mass ^ 2 * ((a.cap t : ℝ) - a.cap s) := by
  have hbt : closedBall z 1 ⊆ a.exterior t := ball_ext ha hM0 hM (by linarith)
  have hbs : closedBall z 1 ⊆ a.exterior s := ball_ext ha hM0 (fun u hu => hM u (hu.trans hst)) (by linarith)
  constructor
  · have h1 := LocalSets.zeroGFFTestCov_mono (isOpen_ext ha t) (isOpen_ext ha s) (by
      rw [ext_eq ha, ext_eq ha]; exact ext_anti hst) (ext_sub ha s) (tst z (ball_win (by linarith)))
    exact sub_nonneg.2 h1
  · obtain ⟨i1, e1⟩ := var_int ha hbs
    obtain ⟨i2, e2⟩ := var_int ha hbt
    unfold bv
    rw [e1, e2, ← integral_sub i1 i2]
    have hB0 := GFF.bumpFun_nonneg z 1
    have hsupp : ∀ x : ℂ, GFF.bumpFun z 1 x ≠ 0 → 26 * M ≤ x.im := fun x hx => by
      have h1 : x ∈ closedBall z 1 := by
        by_contra h
        rw [mem_closedBall, not_le] at h
        exact hx (GFF.bumpFun_eq_zero one_pos h.le)
      have h2 := (abs_im_le_norm (x - z)).trans (mem_closedBall_iff_norm.1 h1)
      rw [sub_im] at h2
      linarith [(abs_le.1 h2).1]
    have hmass : ∫ x, GFF.bumpFun z 1 x = mass := by
      have := GFF.integral_mul_bumpFun_of_harmonic (g := fun _ => (1 : ℝ)) isOpen_univ
        (fun x _ => InnerProductSpace.harmonicAt_const (1 : ℝ)) one_pos (subset_univ (closedBall z 1))
      simpa using this
    have hBi : Integrable (GFF.bumpFun z 1) := (tst z (ball_win (by linarith : 1 < z.im))).contDiff.continuous.integrable_of_hasCompactSupport
      (tst z (ball_win (by linarith))).hasCompactSupport
    have h3 : ∫ p : ℂ × ℂ, GFF.bumpFun z 1 p.1 * GFF.bumpFun z 1 p.2 * (2 * ((a.cap t : ℝ) - a.cap s)) ∂((volume : Measure ℂ).prod volume) =
        2 * mass ^ 2 * ((a.cap t : ℝ) - a.cap s) := by
      rw [integral_mul_const, integral_prod_mul, hmass]; ring
    rw [← h3]
    refine integral_mono (i1.sub i2) ((hBi.mul_prod hBi).mul_const _) fun p => ?_
    show _ - _ ≤ _
    rw [← mul_sub]
    by_cases hp : GFF.bumpFun z 1 p.1 = 0 ∨ GFF.bumpFun z 1 p.2 = 0
    · rcases hp with hp | hp <;> simp [hp]
    · push Not at hp
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (green_inc ha hM0 hM hst (hsupp _ hp.1) (hsupp _ hp.2)))
        (mul_nonneg (hB0 _) (hB0 _))

/-- A bound for the tested mean of a high bump. -/
def Lb (q : ℝ) (w : Word) (b : ℝ) : ℝ := |b| + cc q * ((2 + ∑ i, |rr w i|) * π + 0) + |chi q|

theorem mean_le {q b W : ℝ} {w : Word} (hq : 0 < q) (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) {z : ℂ} (hz : 49 * M ≤ z.im) :
    |Nz a q w b t W 0 z| ≤ Lb q w b := by
  have hM' : 0 < M := by linarith
  have h1 := im_far ha hM' hM (z := z) (by linarith)
  refine NN_abs_le (cc_pos hq).le (by linarith) (LR ha t) (by simp) ?_
  have h2 : ‖Lf a t z‖ ≤ 2 * (a.cap t : ℝ) / (3 * M ^ 2) :=
    small_log (hull ha t) hM' ((Kf_subset hM'.le hM).trans (closedBall_subset_closedBall (by linarith))) (two_cap ha t).symm
      (by linarith [two_cap_le ha hM' hM]) hz
  refine (Complex.abs_im_le_norm _).trans (h2.trans ?_)
  rw [div_le_one (by positivity)]
  nlinarith [two_cap_le ha hM' hM, sq_nonneg M]

end IGBlueprint.Lib.N44_2Fin
