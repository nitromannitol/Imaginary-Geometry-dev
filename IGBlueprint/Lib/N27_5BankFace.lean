import IGBlueprint.Lib.N27_1_FaceSecant
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N27_5BankLift
import IGBlueprint.Lib.N27_5BankBoundary

/-! The two sides of an isolated point of the past cover its neighbourhood off
the past, and a chart which reaches such a point reads as one side composed
with a map that reflects across the flat side. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

variable {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ} {g : ℂ → ℂ}
  {p : ℝ → ℝ}

theorem mem_closure_halfDisk {ρ : ℝ} {z : ℂ} (hz : ‖z‖ < ρ) (h0 : 0 ≤ z.im) :
    z ∈ closure (halfDisk ρ) := by
  have ht : Tendsto (fun n : ℕ => z + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 z) := by
    have h1 := ((continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const I
    simpa using h1.const_add z
  refine mem_closure_of_tendsto ht ?_
  have h2 : ∀ᶠ n : ℕ in atTop, z + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I ∈ ball (0 : ℂ) ρ :=
    ht.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  filter_upwards [h2] with n hn
  refine ⟨?_, hn⟩
  show 0 < (z + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im
  have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [add_im, mul_I_im, ofReal_re]
  linarith

theorem face_im_pos {ρ : ℝ} {v : ℂ} (hv : v ∈ halfDisk ρ) : 0 < v.im ∧ ‖v‖ < ρ :=
  ⟨hv.1, mem_ball_zero_iff.1 hv.2⟩

theorem face_point_mem {v : ℂ} (hv : v ∈ halfDisk r) :
    exp (I * ((c : ℂ) + v)) ∈ (puncDisc : Set ℂ) := by
  refine ⟨?_, exp_ne_zero _⟩
  rw [mem_ball_zero_iff, norm_exp]
  refine Real.exp_lt_one_iff.2 ?_
  have h1 := (face_im_pos hv).1
  simp only [mul_re, I_re, I_im, add_re, add_im, ratCast_re, ratCast_im]
  linarith

theorem face_value (hf : FaceData U b T s q e c r g p) {v : ℂ} (hv : v ∈ halfDisk r) :
    g v = chart (b.inv q) (exp (I * ((c : ℂ) + v))) := by
  rw [hf.2.2.1 hv]
  have hH : v ∈ IGBlueprint.H := hv.1
  exact if_pos hH

theorem isOpen_halfDisk_face (ρ : ℝ) : IsOpen (halfDisk ρ) :=
  (isOpen_lt continuous_const continuous_im).inter isOpen_ball

theorem convex_halfDisk_face (ρ : ℝ) : Convex ℝ (halfDisk ρ) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem face_differentiableOn (he : reciprocalDisk (b.trace q) q (b.inv q))
    (hf : FaceData U b T s q e c r g p) : DifferentiableOn ℂ g (halfDisk r) := by
  have h1 := (isConformalBijection_chart he).1
  have h2 : DifferentiableOn ℂ (fun v => chart (b.inv q) (exp (I * ((c : ℂ) + v))))
      (halfDisk r) :=
    h1.comp (((differentiable_id.const_add (c : ℂ)).const_mul I).cexp.differentiableOn)
      fun v hv => face_point_mem hv
  exact h2.congr fun v hv => face_value hf hv

theorem face_isOpen_image (he : reciprocalDisk (b.trace q) q (b.inv q))
    (hf : FaceData U b T s q e c r g p) : IsOpen (g '' halfDisk r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hf.1
  have hinj : InjOn g (halfDisk r) := hf.2.2.2.2.1.mono subset_closure
  have hm : (((r : ℝ) / 2 : ℝ) : ℂ) * I ∈ halfDisk r := by
    refine ⟨?_, ?_⟩
    · show 0 < ((((r : ℝ) / 2 : ℝ) : ℂ) * I).im
      rw [mul_I_im, ofReal_re]; linarith
    · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
  have hA : AnalyticOnNhd ℂ g (halfDisk r) :=
    (face_differentiableOn he hf).analyticOnNhd (isOpen_halfDisk_face _)
  rcases hA.is_constant_or_isOpen (convex_halfDisk_face _).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_halfDisk_face (r : ℝ)) _ hm
    have h2 : (((r : ℝ) / 2 : ℝ) : ℂ) * I + ((δ / 2 : ℝ) : ℂ) ∈ halfDisk r := by
      refine hb ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have h3 := hinj h2 hm (by rw [hw _ h2, hw _ hm])
    have h4 : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination h3
    have := ofReal_eq_zero.1 h4
    linarith
  · exact h _ subset_rfl (isOpen_halfDisk_face _)

/-- The two sides of one time look into disjoint parts of the exterior. -/
theorem faces_disjoint (he : reciprocalDisk (b.trace q) q (b.inv q))
    {cL rL cR rR : ℚ} {gL gR : ℂ → ℂ} {pL pR : ℝ → ℝ}
    (hL : FaceData U b T s q Side.left cL rL gL pL)
    (hR : FaceData U b T s q Side.right cR rR gR pR) :
    Disjoint (gL '' halfDisk rL) (gR '' halfDisk rR) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  rw [face_value hL hv, face_value hR hw] at h
  have h1 := (isConformalBijection_chart he).2.injOn (face_point_mem hw) (face_point_mem hv) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : (cR : ℝ) + w.re = (cL : ℝ) + v.re + n * (2 * π) := by
    have h3 := congrArg Complex.im hn
    simpa [mul_comm] using h3
  have hvr : v.re ∈ Ioo (-(rL : ℝ)) rL :=
    abs_lt.1 (lt_of_le_of_lt (abs_re_le_norm v) (face_im_pos hv).2)
  have hwr : w.re ∈ Ioo (-(rR : ℝ)) rR :=
    abs_lt.1 (lt_of_le_of_lt (abs_re_le_norm w) (face_im_pos hw).2)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hedgeL, -⟩ := hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hedgeR, -⟩ := hR
  have sL : (cL : ℝ) + v.re + b.U q ∈ Ioo (-(b.X q)) 0 := by
    have h4 := (hedgeL _ hvr).2.1
    simpa [inSector, Side.select] using h4
  have sR : (cR : ℝ) + w.re + b.U q ∈ Ioo 0 (fullTurn - b.X q) := by
    have h4 := (hedgeR _ hwr).2.1
    simpa [inSector, Side.select] using h4
  have htwo : fullTurn = 2 * π := rfl
  have h5 : (0 : ℝ) < n * (2 * π) := by linarith [sL.2, sR.1, h2]
  have h6 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [sL.1, sR.2, h2, htwo]
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h7 : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left h5 hpi.le
  have h8 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h6 hpi.le
  have h9 : (0 : ℤ) < n := by exact_mod_cast h7
  have h10 : n < (1 : ℤ) := by exact_mod_cast h8
  omega

/-- A side map with its real boundary run along the past. -/
theorem face_real (hf : FaceData U b T s q e c r g p) {x : ℝ} (hx : x ∈ Ioo (-(r : ℝ)) r) :
    g x = b.η (p x) :=
  (hf.2.2.2.2.2.2.2.2.2.2.1 x hx).1

theorem face_strict (hf : FaceData U b T s q e c r g p) :
    (e = Side.left ∧ StrictMonoOn p (Ioo (-(r : ℝ)) r)) ∨
      (e = Side.right ∧ StrictAntiOn p (Ioo (-(r : ℝ)) r)) := by
  have hord := hf.2.2.2.2.2.2.2.2.2.2.2
  cases e
  · refine Or.inl ⟨rfl, fun x hx y hy hxy => (hord x hx y hy).2 ?_⟩
    simp only [Side.sign]; linarith
  · refine Or.inr ⟨rfl, fun x hx y hy hxy => (hord y hy x hx).2 ?_⟩
    simp only [Side.sign]; linarith

theorem face_injOn_p (hf : FaceData U b T s q e c r g p) : InjOn p (Ioo (-(r : ℝ)) r) := by
  rcases face_strict hf with ⟨-, h⟩ | ⟨-, h⟩
  · exact h.injOn
  · exact h.injOn

/-- A side reaches every time near its base time. -/
theorem face_reaches (hf : FaceData U b T s q e c r g p) {x1 δ : ℝ}
    (hδ : 0 < δ) (hsub : Icc (x1 - δ) (x1 + δ) ⊆ Ioo (-(r : ℝ)) r) :
    ∀ᶠ u in 𝓝 (p x1), u ∈ p '' Icc (x1 - δ) (x1 + δ) := by
  have hpc : ContinuousOn p (Icc (x1 - δ) (x1 + δ)) := hf.2.2.2.2.2.2.2.2.2.1.mono hsub
  have hle : x1 - δ ≤ x1 + δ := by linarith
  have ha : x1 - δ ∈ Ioo (-(r : ℝ)) r := hsub (left_mem_Icc.2 hle)
  have hb : x1 + δ ∈ Ioo (-(r : ℝ)) r := hsub (right_mem_Icc.2 hle)
  have h1 : x1 ∈ Ioo (-(r : ℝ)) r := hsub ⟨by linarith, by linarith⟩
  rcases face_strict hf with ⟨-, h⟩ | ⟨-, h⟩
  · have u1 : p (x1 - δ) < p x1 := h ha h1 (by linarith)
    have u2 : p x1 < p (x1 + δ) := h h1 hb (by linarith)
    filter_upwards [Ioo_mem_nhds u1 u2] with u hu
    exact intermediate_value_Icc hle hpc ⟨hu.1.le, hu.2.le⟩
  · have u1 : p x1 < p (x1 - δ) := h ha h1 (by linarith)
    have u2 : p (x1 + δ) < p x1 := h h1 hb (by linarith)
    filter_upwards [Ioo_mem_nhds u2 u1] with u hu
    exact intermediate_value_Icc' hle hpc ⟨hu.1.le, hu.2.le⟩

/-- **The two sides cover a neighbourhood.** Off the past, every point near
the point of an isolated time is seen through one of its two sides. -/
theorem faces_cover (he : reciprocalDisk (b.trace q) q (b.inv q)) (hqT : q ≤ T)
    {cL rL cR rR : ℚ} {gL gR : ℂ → ℂ} {pL pR : ℝ → ℝ}
    (hL : FaceData U b T s q Side.left cL rL gL pL)
    (hR : FaceData U b T s q Side.right cR rR gR pR) :
    ∃ ε > 0, ball (b.η s) ε \ b.trace T ⊆ gL '' halfDisk rL ∪ gR '' halfDisk rR := by
  obtain ⟨x1, hx1, hx1s⟩ := hL.2.2.2.2.2.2.2.1
  obtain ⟨y1, hy1, hy1s⟩ := hR.2.2.2.2.2.2.2.1
  have hx1a : |x1| < (rL : ℝ) := abs_lt.2 hx1
  have hy1a : |y1| < (rR : ℝ) := abs_lt.2 hy1
  set δ : ℝ := ((rL : ℝ) - |x1|) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set K : Set ℝ := Icc (x1 - δ) (x1 + δ) with hKdef
  have hKsub : K ⊆ Ioo (-(rL : ℝ)) rL := fun x hx => by
    refine abs_lt.1 ?_
    have h1 : |x - x1| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |x| ≤ |x1| + |x - x1| := by
      have := abs_add_le x1 (x - x1); simpa using this
    rw [hδdef] at h1; linarith
  have hreach : ∀ᶠ y in 𝓝 y1, y ∈ Ioo (-(rR : ℝ)) rR ∧ pR y ∈ pL '' K := by
    have h1 := face_reaches hL hδ hKsub
    rw [hx1s, ← hy1s] at h1
    have h2 : ContinuousAt pR y1 :=
      hR.2.2.2.2.2.2.2.2.2.1.continuousAt (Ioo_mem_nhds hy1.1 hy1.2)
    exact (show ∀ᶠ y in 𝓝 y1, y ∈ Ioo (-(rR : ℝ)) rR from Ioo_mem_nhds hy1.1 hy1.2).and
      (h2.eventually h1)
  obtain ⟨η, hη, hηsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hreach
  set K' : Set ℝ := closedBall y1 η with hK'def
  -- the change of parameter
  have hex : ∀ y : K', ∃ x : K, pL x.1 = pR y.1 := fun y => by
    obtain ⟨x, hx, h⟩ := (hηsub y.2).2
    exact ⟨⟨x, hx⟩, h⟩
  choose h' hh' using hex
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  have hpLK : Topology.IsClosedEmbedding fun x : K => pL x.1 := by
    refine Continuous.isClosedEmbedding ?_ fun x y hxy => ?_
    · exact (hL.2.2.2.2.2.2.2.2.2.1.mono hKsub).restrict
    · exact Subtype.ext (face_injOn_p hL (hKsub x.2) (hKsub y.2) hxy)
  have h'c : Continuous h' := by
    refine hpLK.isInducing.continuous_iff.2 ?_
    have h1 : ((fun x : K => pL x.1) ∘ h') = fun y : K' => pR y.1 := funext hh'
    rw [h1]
    exact (hR.2.2.2.2.2.2.2.2.2.1.mono fun y hy => (hηsub hy).1).restrict
  set h : ℝ → ℝ := fun y => if hy : y ∈ K' then (h' ⟨y, hy⟩).1 else 0 with hhdef
  have hhK : ∀ y (hy : y ∈ K'), h y = (h' ⟨y, hy⟩).1 := fun y hy => dif_pos hy
  have hhc : ContinuousOn h K' := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : (fun y : K' => h y.1) = fun y => (h' y).1 := funext fun y => hhK y.1 y.2
    change Continuous fun y : K' => h y.1
    rw [h1]
    exact continuous_subtype_val.comp h'c
  have hy1K : y1 ∈ K' := mem_closedBall_self hη.le
  have hhy1 : h y1 = x1 := by
    have h1 : h y1 ∈ K := by rw [hhK y1 hy1K]; exact (h' _).2
    have h2 : pL (h y1) = pR y1 := by rw [hhK y1 hy1K]; exact hh' ⟨y1, hy1K⟩
    exact face_injOn_p hL (hKsub h1) hx1 (by rw [h2, hy1s, hx1s])
  have hcont : ∀ᶠ y in 𝓝[K'] y1, dist (h y) (h y1) < δ :=
    Metric.tendsto_nhds.1 (hhc y1 hy1K) δ hδ
  obtain ⟨η', hη', hη'sub⟩ := Metric.mem_nhdsWithin_iff.1 hcont
  set ρ : ℝ := min (min η (η' / 2)) (min δ (((rR : ℝ) - |y1|) / 2)) with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min hη (by linarith)) (lt_min hδ (by linarith))
  have hρη : ρ ≤ η := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρη' : ρ ≤ η' / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρδ : ρ ≤ δ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρr : ρ ≤ ((rR : ℝ) - |y1|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρv : ∀ v : ℂ, v ∈ closedBall (0 : ℂ) 1 → |ρ * v.re| ≤ ρ ∧ |ρ * v.im| ≤ ρ ∧
      ‖(ρ : ℂ) * v‖ ≤ ρ := fun v hv => by
    have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le ((abs_re_le_norm v).trans h1)
    · rw [abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le ((abs_im_le_norm v).trans h1)
    · rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le h1
  have hyK : ∀ v : ℂ, v ∈ closedBall (0 : ℂ) 1 → y1 + ρ * v.re ∈ K' := fun v hv => by
    rw [hK'def, mem_closedBall, Real.dist_eq, add_sub_cancel_left]
    exact (hρv v hv).1.trans hρη
  have hnear : ∀ v : ℂ, v ∈ closedBall (0 : ℂ) 1 → |h (y1 + ρ * v.re) - x1| < δ := fun v hv => by
    have h1 : y1 + ρ * v.re ∈ ball y1 η' ∩ K' := by
      refine ⟨?_, hyK v hv⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt ((hρv v hv).1.trans hρη') (by linarith)
    have h2 : dist (h (y1 + ρ * v.re)) (h y1) < δ := hη'sub h1
    rwa [hhy1, Real.dist_eq] at h2
  set wR : ℂ → ℂ := fun v => (y1 : ℂ) + (ρ : ℂ) * v with hwR
  set wL : ℂ → ℂ := fun v =>
    ((h (y1 + ρ * v.re) : ℝ) : ℂ) + ((-(ρ * v.im) : ℝ) : ℂ) * I with hwL
  have hwRim : ∀ v, (wR v).im = ρ * v.im := fun v => by simp [hwR]
  have hwLre : ∀ v, (wL v).re = h (y1 + ρ * v.re) := fun v => by
    simp only [hwL, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hwLim : ∀ v, (wL v).im = -(ρ * v.im) := fun v => by
    simp only [hwL, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have hwRn : ∀ v ∈ closedBall (0 : ℂ) 1, ‖wR v‖ < rR := fun v hv => by
    have h1 : ‖wR v‖ ≤ |y1| + ρ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hρv v hv).2.2)
      rw [norm_real, Real.norm_eq_abs]
    linarith
  have hwLn : ∀ v ∈ closedBall (0 : ℂ) 1, ‖wL v‖ < rL := fun v hv => by
    have h1 : ‖wL v‖ ≤ |h (y1 + ρ * v.re)| + |ρ * v.im| := by
      refine (norm_le_abs_re_add_abs_im _).trans_eq ?_
      rw [hwLre, hwLim, abs_neg]
    have h2 : |h (y1 + ρ * v.re)| ≤ |x1| + |h (y1 + ρ * v.re) - x1| := by
      have := abs_add_le x1 (h (y1 + ρ * v.re) - x1); simpa using this
    have h3 := hnear v hv
    have h4 := (hρv v hv).2.1.trans hρδ
    rw [hδdef] at h3 h4; linarith
  have hwRmem : ∀ v ∈ closedBall (0 : ℂ) 1, 0 ≤ v.im → wR v ∈ closure (halfDisk rR) :=
    fun v hv h0 => mem_closure_halfDisk (hwRn v hv) (by rw [hwRim]; exact mul_nonneg hρ.le h0)
  have hwLmem : ∀ v ∈ closedBall (0 : ℂ) 1, v.im ≤ 0 → wL v ∈ closure (halfDisk rL) :=
    fun v hv h0 => mem_closure_halfDisk (hwLn v hv) (by
      rw [hwLim]; nlinarith [hρ])
  have hglue : ∀ v ∈ closedBall (0 : ℂ) 1, v.im = 0 →
      gR (wR v) = gL (wL v) ∧ gR (wR v) ∈ b.trace T := fun v hv h0 => by
    have hy := hyK v hv
    have hyr := (hηsub hy).1
    have hx : h (y1 + ρ * v.re) ∈ K := by rw [hhK _ hy]; exact (h' _).2
    have hxy : pL (h (y1 + ρ * v.re)) = pR (y1 + ρ * v.re) := by
      rw [hhK _ hy]; exact hh' ⟨_, hy⟩
    have e1 : wR v = ((y1 + ρ * v.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hwR]
      · rw [hwRim, h0, mul_zero, ofReal_im]
    have e2 : wL v = ((h (y1 + ρ * v.re) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hwLre, ofReal_re]
      · rw [hwLim, h0, mul_zero, neg_zero, ofReal_im]
    rw [e1, e2, face_real hR hyr, face_real hL (hKsub hx), hxy]
    refine ⟨rfl, mem_insert_of_mem _ ⟨_, ?_, rfl⟩⟩
    have h1 : pR (y1 + ρ * v.re) < q := hR.2.2.2.2.2.2.2.2.1 hyr
    exact (h1.le.trans hqT : _)
  set Φ : ℂ → ℂ := fun v => if 0 ≤ v.im then gR (wR v) else gL (wL v) with hΦ
  have hwRc : Continuous wR := continuous_const.add (continuous_const.mul continuous_id)
  have hwLc : ContinuousOn wL (closedBall 0 1) := by
    refine ContinuousOn.add ?_ (by fun_prop)
    refine continuous_ofReal.comp_continuousOn (hhc.comp ?_ fun v hv => hyK v hv)
    exact (by fun_prop : Continuous fun v : ℂ => y1 + ρ * v.re).continuousOn
  have hΦc : ContinuousOn Φ (closedBall 0 1) := by
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h0 : v.im = 0 := by
        have h1 : v ∈ frontier {z : ℂ | (0 : ℝ) ≤ z.im} := hv.2
        rw [Complex.frontier_setOf_le_im] at h1
        exact h1
      exact (hglue v hv.1 h0).1
    · have h1 : closure {z : ℂ | (0 : ℝ) ≤ z.im} = {z : ℂ | (0 : ℝ) ≤ z.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [h1]
      exact hR.2.2.2.1.comp hwRc.continuousOn fun v hv => hwRmem v hv.1 hv.2
    · have h1 : closure {z : ℂ | ¬ (0 : ℝ) ≤ z.im} = {z : ℂ | z.im ≤ 0} := by
        simp only [not_le]; exact Complex.closure_setOf_im_lt 0
      rw [h1]
      exact hL.2.2.2.1.comp (hwLc.mono inter_subset_left) fun v hv => hwLmem v hv.1 hv.2
  have hΦR : ∀ v : ℂ, 0 ≤ v.im → Φ v = gR (wR v) := fun v hv => if_pos hv
  have hΦL : ∀ v : ℂ, v.im < 0 → Φ v = gL (wL v) := fun v hv => if_neg (not_le.2 hv)
  have hinR : ∀ v ∈ closedBall (0 : ℂ) 1, 0 < v.im → wR v ∈ halfDisk rR := fun v hv h0 =>
    ⟨show 0 < (wR v).im by rw [hwRim]; exact mul_pos hρ h0,
      mem_ball_zero_iff.2 (hwRn v hv)⟩
  have hinL : ∀ v ∈ closedBall (0 : ℂ) 1, v.im < 0 → wL v ∈ halfDisk rL := fun v hv h0 =>
    ⟨show 0 < (wL v).im by rw [hwLim]; nlinarith, mem_ball_zero_iff.2 (hwLn v hv)⟩
  have hmix : ∀ v1 ∈ closedBall (0 : ℂ) 1, ∀ v2 ∈ closedBall (0 : ℂ) 1, 0 ≤ v1.im → v2.im < 0 →
      gR (wR v1) ≠ gL (wL v2) := fun v1 h1 v2 h2 i1 i2 heq => by
    have hm := hinL v2 h2 i2
    rcases i1.lt_or_eq with i1 | i1
    · exact Set.disjoint_left.1 (faces_disjoint he hL hR) ⟨_, hm, rfl⟩
        ⟨_, hinR v1 h1 i1, heq⟩
    · have h3 := (hL.2.2.2.2.2.2.1 hm).2
      exact h3 (heq ▸ (hglue v1 h1 i1.symm).2)
  have hΦi : InjOn Φ (closedBall 0 1) := by
    intro v1 h1 v2 h2 heq
    by_cases i1 : 0 ≤ v1.im <;> by_cases i2 : 0 ≤ v2.im
    · rw [hΦR _ i1, hΦR _ i2] at heq
      have h3 := hR.2.2.2.2.1 (hwRmem _ h1 i1) (hwRmem _ h2 i2) heq
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hρ.ne') (add_left_cancel h3)
    · rw [hΦR _ i1, hΦL _ (not_le.1 i2)] at heq
      exact absurd heq (hmix _ h1 _ h2 i1 (not_le.1 i2))
    · rw [hΦL _ (not_le.1 i1), hΦR _ i2] at heq
      exact absurd heq.symm (hmix _ h2 _ h1 i2 (not_le.1 i1))
    · rw [hΦL _ (not_le.1 i1), hΦL _ (not_le.1 i2)] at heq
      have h3 := hL.2.2.2.2.1 (hwLmem _ h1 (not_le.1 i1).le) (hwLmem _ h2 (not_le.1 i2).le) heq
      have hre := congrArg Complex.re h3
      have him := congrArg Complex.im h3
      rw [hwLre, hwLre] at hre
      rw [hwLim, hwLim] at him
      have hy1' := hyK v1 h1
      have hy2' := hyK v2 h2
      have h4 : pR (y1 + ρ * v1.re) = pR (y1 + ρ * v2.re) := by
        have a1 : pL (h (y1 + ρ * v1.re)) = pR (y1 + ρ * v1.re) := by
          rw [hhK _ hy1']; exact hh' ⟨_, hy1'⟩
        have a2 : pL (h (y1 + ρ * v2.re)) = pR (y1 + ρ * v2.re) := by
          rw [hhK _ hy2']; exact hh' ⟨_, hy2'⟩
        rw [← a1, ← a2, hre]
      have h5 := face_injOn_p hR (hηsub hy1').1 (hηsub hy2').1 h4
      apply Complex.ext
      · exact mul_left_cancel₀ hρ.ne' (add_left_cancel h5)
      · exact mul_left_cancel₀ hρ.ne' (neg_injective him)
  have hΦ0 : Φ 0 = b.η s := by
    have h1 : wR 0 = (y1 : ℂ) := by simp [hwR]
    rw [hΦR 0 (by simp), h1, face_real hR hy1, hy1s]
  have hint := mem_interior_image_ball hΦc hΦi
  rw [hΦ0] at hint
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  refine ⟨ε, hε, ?_⟩
  rintro z ⟨hz, hzT⟩
  obtain ⟨v, hv, rfl⟩ := hεsub hz
  have hvc : v ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hv
  rcases lt_trichotomy v.im 0 with i | i | i
  · rw [hΦL v i]; exact Or.inl ⟨_, hinL v hvc i, rfl⟩
  · rw [hΦR v i.symm.le] at hzT
    exact absurd (hglue v hvc i).2 hzT
  · rw [hΦR v i.le]; exact Or.inr ⟨_, hinR v hvc i, rfl⟩

end IGBlueprint.Lib.N27_5
