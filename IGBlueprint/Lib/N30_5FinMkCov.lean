import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N22_1FinGreen
import IGBlueprint.Lib.N4_5O

/-!
# Node 30.5, `CutCov`: the Green form along decreasing windows

`W n` are decreasing windows, `W'` is a window below all of them, and on every compact subset of `W 0` the windows `W n`
agree with `W'` for `n` large. Then the Green forms of `W n` tend to the Green form of `W'` (`tendsto_green_anti`).
A vector in all energy spaces is the limit of functions `g i` of `W i`. The function `2 g a² / (a² + g² + δ²)`, with
`g = g k` and `a = g i`, is close to `g i`, its energy is bounded, and its support lies in the supports of both, so in `W'`
if `k` is large. Hence the vector is a weak limit of functions of `W'`. No maximum principle is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_5FinMkCov

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovGerm
  LQGMetric.MarkovExt LQGMetric.MarkovAsm QuantumZipper
  QuantumZipper.K3

/-! ### The truncation -/

/-- A smooth function of `a` and `b` which vanishes with each of them and is close to `b` if `a` is. -/
def tr (δ a b : ℝ) : ℝ := 2 * a * b ^ 2 / (a ^ 2 + b ^ 2 + δ ^ 2)

theorem tr_sub {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) : |b - tr δ a b| ≤ 2 * |a - b| + δ := by
  have hs : 0 < a ^ 2 + b ^ 2 + δ ^ 2 := by positivity
  have e : b - tr δ a b = b * ((a - b) ^ 2 + δ ^ 2) / (a ^ 2 + b ^ 2 + δ ^ 2) := by
    unfold tr; field_simp; ring
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, abs_of_pos (by positivity : 0 < (a - b) ^ 2 + δ ^ 2),
    ← sq_abs (a - b), ← sq_abs a, ← sq_abs b]
  have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg (a - b)
  have h2 : |b| * |a - b| ≤ 2 * (|a| ^ 2 + |b| ^ 2 + δ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hb, sq_nonneg (|a| - |b|), sq_nonneg |a|, sq_nonneg δ]
  have h3 : |b| * δ ≤ |a| ^ 2 + |b| ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg (|b| - δ), sq_nonneg |a|, sq_nonneg |b|]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc, mul_le_mul_of_nonneg_left h3 hδ.le]

variable {δ : ℝ} {u g : ℂ → ℝ}

theorem tr_smooth (hδ : 0 < δ) {n : WithTop ℕ∞} (hu : ContDiff ℝ n u) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun z => tr δ (u z) (g z) :=
  ((contDiff_const.mul hu).mul (hg.pow 2)).div (((hu.pow 2).add (hg.pow 2)).add contDiff_const)
    fun z => ne_of_gt (by positivity)

theorem tr_fderiv (hδ : 0 < δ) {z : ℂ} (hu : DifferentiableAt ℝ u z) (hg : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ (fun z => tr δ (u z) (g z)) z‖ ≤ 2 * ‖fderiv ℝ u z‖ + 2 * ‖fderiv ℝ g z‖ := by
  set a := u z with ha
  set b := g z with hb
  set s := a ^ 2 + b ^ 2 + δ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have h1 := hu.hasFDerivAt
  have h2 := hg.hasFDerivAt
  have h3 : HasFDerivAt (fun z => u z ^ 2 + g z ^ 2 + δ ^ 2) ((2 * a) • fderiv ℝ u z + (2 * b) • fderiv ℝ g z) z := by
    refine (((h1.pow 2).add (h2.pow 2)).add_const (δ ^ 2)).congr_fderiv ?_
    ext v; simp [ha, hb]
  have h4 := (hasDerivAt_inv hs0.ne').comp_hasFDerivAt z h3
  have h5 := ((h1.const_mul 2).mul (h2.pow 2)).mul h4
  have h6 : fderiv ℝ (fun z => tr δ (u z) (g z)) z =
      (2 * b ^ 2 * (s - 2 * a ^ 2) / s ^ 2) • fderiv ℝ u z + (4 * a * b * (s - b ^ 2) / s ^ 2) • fderiv ℝ g z := by
    refine HasFDerivAt.fderiv (h5.congr_fderiv ?_)
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp, ← ha, ← hb,
      ← hs]
    field_simp
    simp
    ring
  have hle : ∀ c x : ℝ, |x| ≤ 2 * s ^ 2 → c = x / s ^ 2 → |c| ≤ 2 := fun c x hx hc => by
    rw [hc, abs_div, abs_of_pos (by positivity : 0 < s ^ 2), div_le_iff₀ (by positivity)]; exact hx
  have ka : |2 * b ^ 2 * (s - 2 * a ^ 2) / s ^ 2| ≤ 2 := by
    refine hle _ _ ?_ rfl
    have k1 : b ^ 2 ≤ s := by rw [hs]; nlinarith [sq_nonneg a, sq_nonneg δ]
    have k2 : |s - 2 * a ^ 2| ≤ s := abs_le.2 ⟨by rw [hs]; nlinarith [sq_nonneg b, sq_nonneg δ], by nlinarith [sq_nonneg a]⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b ^ 2)]
    nlinarith [mul_le_mul k1 k2 (abs_nonneg _) hs0.le]
  have kb : |4 * a * b * (s - b ^ 2) / s ^ 2| ≤ 2 := by
    refine hle _ _ ?_ rfl
    have k1 : |2 * a * b| ≤ s := abs_le.2 ⟨by rw [hs]; nlinarith [sq_nonneg (a + b), sq_nonneg δ],
      by rw [hs]; nlinarith [sq_nonneg (a - b), sq_nonneg δ]⟩
    have k2 : |s - b ^ 2| ≤ s := abs_le.2 ⟨by nlinarith [sq_nonneg a, sq_nonneg δ], by nlinarith [sq_nonneg b]⟩
    rw [show 4 * a * b * (s - b ^ 2) = 2 * ((2 * a * b) * (s - b ^ 2)) by ring, abs_mul, abs_mul, abs_two]
    nlinarith [mul_le_mul k1 k2 (abs_nonneg _) hs0.le]
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right ka (norm_nonneg _)) (mul_le_mul_of_nonneg_right kb (norm_nonneg _))

/-- The truncation of two functions, in a window which contains the common part of the supports. -/
def cutF (hδ : 0 < δ) {W : Set ℂ} (u g : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (h : tsupport u.1 ∩ tsupport g.1 ⊆ W) : zsSub W :=
  ⟨fun z => tr δ (u.1 z) (g.1 z), by
    have h1 : tsupport (fun z => tr δ (u.1 z) (g.1 z)) ⊆ tsupport u.1 := closure_mono fun z hz h0 => hz (by
      show tr δ (u.1 z) (g.1 z) = 0
      rw [h0]; simp [tr])
    have h2 : tsupport (fun z => tr δ (u.1 z) (g.1 z)) ⊆ tsupport g.1 := closure_mono fun z hz h0 => hz (by
      show tr δ (u.1 z) (g.1 z) = 0
      rw [h0]; simp [tr])
    exact ⟨tr_smooth hδ u.2.1 g.2.1, u.2.2.1.of_isClosed_subset (isClosed_tsupport _) h1, fun z hz => h ⟨h1 hz, h2 hz⟩⟩⟩

theorem norm_cutF (hδ : 0 < δ) {W : Set ℂ} (u g : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (h : tsupport u.1 ∩ tsupport g.1 ⊆ W) :
    ‖gd (up (cutF hδ u g h))‖ ^ 2 ≤ 8 * ‖gd u‖ ^ 2 + 8 * ‖gd g‖ ^ 2 := by
  rw [norm_gd_sq, norm_gd_sq, norm_gd_sq]
  have hi : ∀ f : zsSub ((⊤ : Opens ℂ) : Set ℂ), Integrable fun z => ‖fderiv ℝ f.1 z‖ ^ 2 := fun f =>
    MarkovGermVer.integrable_norm_fderiv_sq f.2.1 f.2.2.1
  have hd : ∀ (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) z, DifferentiableAt ℝ f.1 z := fun f z =>
    (f.2.1.differentiable (by simp)) z
  have h1 : ∫ z, ‖fderiv ℝ (up (cutF hδ u g h)).1 z‖ ^ 2 ≤
      8 * (∫ z, ‖fderiv ℝ u.1 z‖ ^ 2) + 8 * ∫ z, ‖fderiv ℝ g.1 z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi u).const_mul 8) ((hi g).const_mul 8)]
    refine integral_mono (hi _) (((hi u).const_mul 8).add ((hi g).const_mul 8)) fun z => ?_
    have h2 : ‖fderiv ℝ (up (cutF hδ u g h)).1 z‖ ≤ 2 * ‖fderiv ℝ u.1 z‖ + 2 * ‖fderiv ℝ g.1 z‖ := tr_fderiv hδ (hd u z) (hd g z)
    show ‖fderiv ℝ (up (cutF hδ u g h)).1 z‖ ^ 2 ≤ 8 * ‖fderiv ℝ u.1 z‖ ^ 2 + 8 * ‖fderiv ℝ g.1 z‖ ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖fderiv ℝ u.1 z‖ - ‖fderiv ℝ g.1 z‖)]
  unfold gradEnergy
  have hpi := Real.pi_pos
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * π)⁻¹)
  linarith

/-! ### Functions of small energy are small on compact sets -/

theorem norm_gd_up {W : Opens ℂ} (f : zsSub (W : Set ℂ)) : ‖gd (up f)‖ ^ 2 = N22_1Fin.En W f.1 := by
  rw [norm_gd_sq, N22_1Fin.en_eq_grad f.2]; rfl

/-- The integral against a fixed test is at most a multiple of the energy norm. -/
theorem int_abs_le {W : Opens ℂ} (hW : ZBAdmissible W) (hne : (W : Set ℂ).Nonempty) (ψ : TestC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : zsSub (W : Set ℂ), ∫ z, |ψ z| * |f.1 z| ≤ C * ‖gd (up f)‖ := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC, hb⟩ := (N22_1Fin.anch_of_adm hW hne).local_bound R
  have hc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  set V := ∫ z in Metric.closedBall (0 : ℂ) R, |ψ z| ^ 2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨√(V * C), Real.sqrt_nonneg _, fun f => ?_⟩
  have h1 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
    (ρ := fun z => |ψ z|) (f := fun z => |f.1 z|)
    ((ψ.continuous.abs.pow 2).continuousOn.integrableOn_compact hc)
    ((f.2.1.continuous.abs.pow 2).continuousOn.integrableOn_compact hc)
    ((ψ.continuous.abs.mul f.2.1.continuous.abs).continuousOn.integrableOn_compact hc)
  have h2 : ∫ z in Metric.closedBall (0 : ℂ) R, |ψ z| * |f.1 z| = ∫ z, |ψ z| * |f.1 z| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [show ψ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hR h), abs_zero, zero_mul]
  have h3 := hb f.1 f.2
  simp only [sq_abs] at h1
  rw [h2] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_gd_up]
  refine h1.trans ?_
  have h4 : ∫ z in Metric.closedBall (0 : ℂ) R, ψ z ^ 2 = V := by simp only [V, sq_abs]
  rw [h4, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hV

/-! ### Decreasing windows -/

/-- The window of a function may be made larger. -/
theorem up_mono {W W' : Opens ℂ} (h : W ≤ W') (f : zsSub (W : Set ℂ)) : ∃ f' : zsSub (W' : Set ℂ), up f' = up f :=
  ⟨⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans h⟩, rfl⟩

/-- **A vector in the energy spaces of all `W n` which is orthogonal to that of `W'` vanishes.** -/
theorem eq_zero_of_forall {W : ℕ → Opens ℂ} {W' : Opens ℂ} (hW : ZBAdmissible (W 0)) (hanti : Antitone W)
    (hloc : ∀ L, IsCompact L → L ⊆ (W 0 : Set ℂ) → ∃ n, (W n : Set ℂ) ∩ L ⊆ W') {v : HH} (hv : ∀ n, v ∈ rg (W n))
    (ho : v ∈ (rg W')ᗮ) : v = 0 := by
  have happ : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ f : zsSub (W n : Set ℂ), ‖v - gd (up f)‖ ≤ ε := fun n ε hε => by
    obtain ⟨f, hf⟩ := exists_seq_rg (hv n)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hf) ε hε
    refine ⟨f k, ?_⟩
    rw [← dist_eq_norm, dist_comm]; exact (hk k le_rfl).le
  rcases (W 0 : Set ℂ).eq_empty_or_nonempty with h0 | hne
  · obtain ⟨f, hf⟩ := exists_seq_rg (hv 0)
    refine tendsto_nhds_unique hf (tendsto_const_nhds.congr fun n => ?_)
    have h1 : f n = 0 := Subtype.ext (funext fun z => image_eq_zero_of_notMem_tsupport fun hz => by
      have := (f n).2.2.2 hz
      rw [h0] at this; exact this)
    rw [h1]; exact (map_zero gd).symm
  set M := ‖v‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg v
  -- one step
  have key : ∀ ε > 0, M ^ 2 ≤ 5 * ε * M := by
    intro ε hε
    obtain ⟨f, hf⟩ := happ 0 ε hε
    set ψ : TestC := (cmTest0 (zsTest (up f).2)).1 with hψ
    have hpair : ∀ h : zsSub ((⊤ : Opens ℂ) : Set ℂ), ⟪gd (up f), gd h⟫ = ∫ z, ψ z * h.1 z := fun h => by
      rw [← pr_lap (up f), inner_pr_gd]
    obtain ⟨C, hC, hCb⟩ := int_abs_le hW hne ψ
    set I := ∫ z, |ψ z| with hI
    have hstep : ∀ η > 0, M ^ 2 ≤ M * η + (ε * (5 * (M + η)) + (2 * (C * (2 * η)) + η * I)) := by
      intro η hη
      obtain ⟨g, hg⟩ := happ 0 η hη
      obtain ⟨k, hk⟩ := hloc (tsupport g.1) g.2.2.1 g.2.2.2
      obtain ⟨u, hu⟩ := happ k η hη
      set w := cutF hη (W := W') (up u) (up g) (fun z hz => hk ⟨u.2.2.2 hz.1, hz.2⟩) with hw
      have hng : ‖gd (up g)‖ ≤ M + η := by
        have h1 := norm_sub_norm_le (gd (up g)) v
        rw [norm_sub_rev] at h1; linarith
      have hnu : ‖gd (up u)‖ ≤ M + η := by
        have h1 := norm_sub_norm_le (gd (up u)) v
        rw [norm_sub_rev] at h1; linarith
      have hnw : ‖gd (up w)‖ ≤ 4 * (M + η) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h1 := norm_cutF hη (W := W') (up u) (up g) (fun z hz => hk ⟨u.2.2.2 hz.1, hz.2⟩)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hng 2, pow_le_pow_left₀ (norm_nonneg _) hnu 2]
      have h0 : ⟪v, gd (up w)⟫ = 0 := (Submodule.mem_orthogonal' _ _).1 ho _ (gd_mem w)
      have e : M ^ 2 = ⟪v, v - gd (up g)⟫ + (⟪v - gd (up f), gd (up g) - gd (up w)⟫ +
          ⟪gd (up f), gd (up g) - gd (up w)⟫) := by
        rw [← inner_add_left, sub_add_cancel, inner_sub_right, inner_sub_right, h0, real_inner_self_eq_norm_sq]; ring
      have i1 : ⟪v, v - gd (up g)⟫ ≤ M * η :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hg hM0)
      have i2 : ⟪v - gd (up f), gd (up g) - gd (up w)⟫ ≤ ε * (5 * (M + η)) := by
        refine (real_inner_le_norm _ _).trans (mul_le_mul hf ?_ (norm_nonneg _) hε.le)
        linarith [norm_sub_le (gd (up g)) (gd (up w))]
      have i3 : ⟪gd (up f), gd (up g) - gd (up w)⟫ ≤ 2 * (C * (2 * η)) + η * I := by
        obtain ⟨u', hu'⟩ := up_mono (hanti (Nat.zero_le k)) u
        have h1 := hCb (u' - g)
        have h2 : ‖gd (up (u' - g))‖ ≤ 2 * η := by
          have h3 : gd (up (u' - g)) = (gd (up u) - v) + (v - gd (up g)) := by
            rw [sub_add_sub_cancel, ← hu', ← map_sub]; rfl
          rw [h3]
          refine (norm_add_le _ _).trans ?_
          rw [norm_sub_rev (gd (up u))]; linarith
        have h3 : ∀ z, (u' - g).1 z = u.1 z - g.1 z := fun z => by
          show u'.1 z - g.1 z = _
          rw [show u'.1 = u.1 from congrArg Subtype.val hu']
        have h4 : Integrable fun z => |ψ z| * |(u' - g).1 z| :=
          (ψ.continuous.abs.mul (u' - g).2.1.continuous.abs).integrable_of_hasCompactSupport
            (ψ.hasCompactSupport.abs.mul_right)
        have h5 : Integrable fun z => |ψ z| :=
          ψ.continuous.abs.integrable_of_hasCompactSupport ψ.hasCompactSupport.abs
        rw [← map_sub, hpair]
        refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
        calc ∫ z, |ψ z * (up g - up w).1 z| ≤ ∫ z, (2 * (|ψ z| * |(u' - g).1 z|) + η * |ψ z|) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) ((h4.const_mul 2).add (h5.const_mul η))
                (ae_of_all _ fun z => ?_)
              show |ψ z * (g.1 z - tr η (u.1 z) (g.1 z))| ≤ 2 * (|ψ z| * |(u' - g).1 z|) + η * |ψ z|
              rw [abs_mul, h3]
              nlinarith [mul_le_mul_of_nonneg_left (tr_sub hη (u.1 z) (g.1 z)) (abs_nonneg (ψ z))]
          _ = 2 * (∫ z, |ψ z| * |(u' - g).1 z|) + η * I := by
              rw [integral_add (h4.const_mul 2) (h5.const_mul η), integral_const_mul, integral_const_mul]
          _ ≤ _ := by
              have := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
              linarith
      linarith
    have hc : Tendsto (fun η : ℝ => M * η + (ε * (5 * (M + η)) + (2 * (C * (2 * η)) + η * I))) (𝓝[>] 0)
        (𝓝 (M * 0 + (ε * (5 * (M + 0)) + (2 * (C * (2 * 0)) + 0 * I)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    refine (ge_of_tendsto hc (eventually_mem_nhdsWithin.mono hstep)).trans (le_of_eq (by ring))
  have hz : M ^ 2 ≤ 0 := by
    have hc : Tendsto (fun ε : ℝ => 5 * ε * M) (𝓝[>] 0) (𝓝 (5 * 0 * M)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    refine (ge_of_tendsto hc (eventually_mem_nhdsWithin.mono key)).trans (le_of_eq (by ring))
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg M)))

/-- **The Riesz vectors along decreasing windows.** -/
theorem tendsto_rv_anti {W : ℕ → Opens ℂ} {W' : Opens ℂ} (hW : ZBAdmissible (W 0)) (hanti : Antitone W)
    (hle : ∀ n, W' ≤ W n) (hloc : ∀ L, IsCompact L → L ⊆ (W 0 : Set ℂ) → ∃ n, (W n : Set ℂ) ∩ L ⊆ W') (φ : TestC) :
    Tendsto (fun n => rv (W n) φ) atTop (𝓝 (rv W' φ)) := by
  have h := N4_5O.tendsto_starProjection_anti (fun n => rg (W n)) (fun _ _ h => rg_mono (hanti h))
    (fun n => isClosed_rg (W n)) (rg W') (fun n => rg_mono (hle n))
    (fun v hv ho => eq_zero_of_forall hW hanti hloc hv ho) (rv (W 0) φ)
  rw [starProjection_rv (hle 0) hW φ] at h
  exact h.congr fun n => starProjection_rv (hanti (Nat.zero_le n)) hW φ

variable {U : Window}

theorem green_sq {W : Window} (hW : ZBAdmissible W) (φ : Test U) : greenCov (points W) φ φ = ‖rv W (extC U φ)‖ ^ 2 := by
  rw [norm_rv_sq hW, coe_extC]; rfl

/-- **The Green forms along decreasing windows.** -/
theorem tendsto_green_anti {W : ℕ → Window} {W' : Window} (hW : ZBAdmissible (W 0)) (hanti : Antitone W)
    (hle : ∀ n, W' ≤ W n) (hloc : ∀ L, IsCompact L → L ⊆ points (W 0) → ∃ n, points (W n) ∩ L ⊆ points W') (φ : Test U) :
    Tendsto (fun n => greenCov (points (W n)) φ φ) atTop (𝓝 (greenCov (points W') φ φ)) := by
  have ha : ∀ n, ZBAdmissible (W n) := fun n => InteractingSLE.GFF.zbAdmissible_mono (hanti (Nat.zero_le n)) hW
  rw [green_sq (InteractingSLE.GFF.zbAdmissible_mono (hle 0) hW)]
  simp only [fun n => green_sq (ha n) φ]
  exact (tendsto_rv_anti hW hanti hle hloc _).norm.pow 2

/-- **The Green forms along increasing windows.** -/
theorem tendsto_green_mono {W : ℕ → Window} {W' : Window} (hW : ZBAdmissible W') (hmono : Monotone W)
    (hle : ∀ n, W n ≤ W') (hsup : points W' ⊆ ⋃ n, points (W n)) (φ : Test U) :
    Tendsto (fun n => greenCov (points (W n)) φ φ) atTop (𝓝 (greenCov (points W') φ φ)) := by
  rw [green_sq hW]
  simp only [fun n => green_sq (InteractingSLE.GFF.zbAdmissible_mono (hle n) hW) φ]
  exact (tendsto_rv hmono hle hsup hW _).norm.pow 2

theorem green_mono {W W' : Window} (hW : ZBAdmissible W') (h : W ≤ W') (φ : Test U) :
    0 ≤ greenCov (points W) φ φ ∧ greenCov (points W) φ φ ≤ greenCov (points W') φ φ := by
  rw [green_sq hW, green_sq (InteractingSLE.GFF.zbAdmissible_mono h hW)]
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (norm_rv_le h hW _) 2⟩

end IGBlueprint.Lib.N30_5FinMkCov
