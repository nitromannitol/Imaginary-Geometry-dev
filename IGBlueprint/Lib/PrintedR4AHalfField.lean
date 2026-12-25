import InteractingSLE.Spec.Sec5.Aux61CovCut
import IGBlueprint.Lib.ExtMillerWuGr
import IGBlueprint.Lib.ExtMillerWuZs
import IGBlueprint.Lib.N27_1Q14
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.PrintedR4AHalfDefs

/-!
# Half discs at real points: the field near the point

`exists_shift`: near a real point `p` below the height of `z`, at which the data do not change, the field with a
singularity at `z` is a field with constant boundary data minus the singular part, on the principal branch.

The field with constant data keeps its null sets when a smooth function with compact support, odd under complex
conjugation, is added. Near `p` the difference of the two means, together with the singular part, is such a function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open InteractingSLE InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM
open InteractingSLE.Restart.FlowStopIdentCMI
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {k : ℝ} {b : Steps}

/-! ## The shift by an odd function -/

/-- **An almost sure property stays almost sure** when a smooth odd function with compact support is added. -/
theorem cut_shift (hk : flowing k) (hb : b.valid) (F : CMCut) {Q : HField → Prop} (hQ : ∀ᵐ g ∂b.law, Q g) :
    ∀ᵐ g ∂b.law, Q (g + smoothDist hWin F.f) := by
  have := N42_1Fin.prob_law hk hb
  have hH := N27_4Fin.gff_law hb
  have hs := N25_6Fin.mean_spec hb
  have huc : ContinuousOn b.mean QuantumZipper.H := fun z hz =>
    ((hs.1 z hz).1.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hs.2.1
  have hΛ := F.neg.ae_tendsto_pair huc hC (hH.2 b.mean hs)
  have hΛm : Measurable fun x : HField => F.neg.pair x := F.neg.measurable_pair
  have hint := integrable_exp_neg_of_isGFF hb hH F.neg F.neg.abs_testSeq_le hΛm hΛ
  have hE := integral_exp_pos hint
  have hp : IsProbabilityMeasure (b.law.withDensity fun x =>
      ENNReal.ofReal ((∫ g, Real.exp (-F.neg.pair g) ∂b.law)⁻¹ * Real.exp (-F.neg.pair x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
        (ae_of_all _ fun x => (mul_pos (inv_pos.2 hE) (Real.exp_pos _)).le),
      integral_const_mul, inv_mul_cancel₀ hE.ne', ENNReal.ofReal_one]
  have h := isGFFWithBoundaryData_shift hb F.neg (bR := b.value) (Ĵ := b.changes) (q := fun _ => 0)
    (FlowLocalityGen.isBoundedHarmonicExtension_sub_self _ _) hH F.neg.abs_testSeq_le F.neg.tendsto_testSeq
    hΛm hΛ hint (inv_pos.2 hE) hp
  have hm := ExtMillerWu.map_field hk hb h
  have h2 := hQ
  rw [← hm] at h2
  have h3 := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h2
  have h4 := (absolutelyContinuous_withDensity_exp (Q₀ := b.law) hΛm (inv_pos.2 hE)).ae_le h3
  have e : (fun z => (0 : ℝ) - F.neg.f z) = F.f := funext fun z => by
    show (0 : ℝ) - -F.f z = F.f z
    ring
  rw [e] at h4
  exact h4

/-- The sum of two odd functions. -/
def addCut (F G : CMCut) : CMCut where
  f := fun z => F.f z + G.f z
  smooth := F.smooth.add G.smooth
  compact := F.compact.add G.compact
  odd := fun z => by rw [F.odd, G.odd]; ring

/-! ## The odd function -/

/-- The singular part at `0`, on the principal branch. -/
def sing (α β : ℝ) (w : ℂ) : ℝ := -α * w.arg - β * Real.log ‖w‖

/-- The singular part together with its mirror image. -/
def pair₂ (α β : ℝ) (z w : ℂ) : ℝ := mirrorPart α β z w + sing α β (w - z)

theorem pair₂_eq (α β : ℝ) (z w : ℂ) : pair₂ α β z w =
    -α * ((Complex.log (w - conj z)).im + (Complex.log (w - z)).im) +
      β * ((Complex.log (w - conj z)).re - (Complex.log (w - z)).re) := by
  simp only [pair₂, mirrorPart, sing, Complex.log_im, Complex.log_re]
  ring

/-- The two differences do not vanish and are not on the cut, for points at a height between `-im z` and `im z`. -/
theorem slit_pair {z w : ℂ} (hw : |w.im| < z.im) :
    w - conj z ∈ Complex.slitPlane ∧ w - z ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hw
  refine ⟨Complex.mem_slitPlane_iff.2 (Or.inr ?_), Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
  · rw [Complex.sub_im, Complex.conj_im]
    exact ne_of_gt (by linarith)
  · rw [Complex.sub_im]
    exact ne_of_lt (by linarith)

theorem pair₂_odd (α β : ℝ) {z w : ℂ} (hw : |w.im| < z.im) : pair₂ α β z (conj w) = -pair₂ α β z w := by
  obtain ⟨h1, h2⟩ := slit_pair hw
  have e1 : conj w - conj z = conj (w - z) := (map_sub _ _ _).symm
  have e2 : conj w - z = conj (w - conj z) := by rw [map_sub, Complex.conj_conj]
  rw [pair₂_eq, pair₂_eq, e1, e2, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi h2),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi h1)]
  simp only [Complex.conj_im, Complex.conj_re]
  ring

theorem pair₂_smooth (α β : ℝ) {z w : ℂ} (hw : |w.im| < z.im) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pair₂ α β z) w := by
  obtain ⟨h1, h2⟩ := slit_pair hw
  have hl : ∀ a : ℂ, w - a ∈ Complex.slitPlane →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => Complex.log (v - a)) w := fun a ha =>
    ContDiffAt.comp w ((Complex.contDiffAt_log ha).restrict_scalars ℝ) (contDiffAt_id.sub contDiffAt_const)
  have hi : ∀ a : ℂ, w - a ∈ Complex.slitPlane →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => (Complex.log (v - a)).im) w := fun a ha =>
    Complex.imCLM.contDiff.contDiffAt.comp w (hl a ha)
  have hr : ∀ a : ℂ, w - a ∈ Complex.slitPlane →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => (Complex.log (v - a)).re) w := fun a ha =>
    Complex.reCLM.contDiff.contDiffAt.comp w (hl a ha)
  have e : pair₂ α β z = fun w => -α * ((Complex.log (w - conj z)).im + (Complex.log (w - z)).im) +
      β * ((Complex.log (w - conj z)).re - (Complex.log (w - z)).re) := funext fun w => pair₂_eq α β z w
  rw [e]
  exact (contDiffAt_const.mul ((hi _ h1).add (hi _ h2))).add
    (contDiffAt_const.mul ((hr _ h1).sub (hr _ h2)))

/-- In a ball about a real point the height is less than the radius. -/
theorem im_lt_of_ball {p r : ℝ} {w : ℂ} (hw : w ∈ ball (p : ℂ) r) : |w.im| < r := by
  have h := (Complex.abs_im_le_norm (w - (p : ℂ))).trans_lt (mem_ball_iff_norm.1 hw)
  simpa using h

theorem conj_ball {p r : ℝ} {w : ℂ} (hw : conj w ∈ ball (p : ℂ) r) : w ∈ ball (p : ℂ) r := by
  rw [mem_ball] at hw ⊢
  rwa [← Complex.dist_conj_conj, Complex.conj_ofReal]

theorem conj_closedBall {p r : ℝ} {w : ℂ} (hw : w ∈ closedBall (p : ℂ) r) : conj w ∈ closedBall (p : ℂ) r := by
  rw [mem_closedBall] at hw ⊢
  rwa [← Complex.dist_conj_conj, Complex.conj_ofReal, Complex.conj_conj]

/-- **The singular part with its mirror image, cut off** outside a ball about the real point. -/
theorem cut_pair (α β : ℝ) {z : ℂ} {p r r₀ : ℝ} (hr₀ : r < r₀) (hrz : r₀ ≤ z.im) :
    ∃ F : CMCut, ∀ w ∈ closedBall (p : ℂ) r, F.f w = pair₂ α β z w := by
  obtain ⟨χ, hχs, hχc, hχU, hχ1⟩ := exists_smooth_cutoff (isCompact_closedBall (p : ℂ) r) isOpen_ball
    (closedBall_subset_ball hr₀)
  have h1 : ∀ w ∈ closedBall (p : ℂ) r, χ w = 1 := fun w hw =>
    (eventually_nhdsSet_iff_forall.1 hχ1 w hw).self_of_nhds
  have hcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : ℂ => conj w :=
    Complex.conjCLE.toContinuousLinearMap.contDiff
  have h0 : ∀ w : ℂ, w ∉ ball (p : ℂ) r₀ → (fun v => (χ v + χ (conj v)) / 2) =ᶠ[𝓝 w] 0 := by
    intro w hw
    have h2 : χ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hχU h)
    have h3 : χ =ᶠ[𝓝 (conj w)] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hw (conj_ball (hχU h))
    have h4 : (fun v => χ (conj v)) =ᶠ[𝓝 w] 0 := (Complex.continuous_conj.tendsto w).eventually h3
    filter_upwards [h2, h4] with v hv hv'
    simp only [Pi.zero_apply] at hv hv' ⊢
    rw [hv, hv']; norm_num
  have hcc : HasCompactSupport fun v => (χ v + χ (conj v)) / 2 := by
    have h2 : HasCompactSupport fun v => χ (conj v) := hχc.comp_homeomorph Complex.conjLIE.toHomeomorph
    have h3 : HasCompactSupport fun v => χ v + χ (conj v) := hχc.add h2
    have e : (fun v => (χ v + χ (conj v)) / 2) = fun v => (1 / 2 : ℝ) * (χ v + χ (conj v)) :=
      funext fun v => by ring
    rw [e]
    exact h3.mul_left
  refine ⟨⟨fun v => (χ v + χ (conj v)) / 2 * pair₂ α β z v, ?_, hcc.mul_right, fun w => ?_⟩, fun w hw => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ ball (p : ℂ) r₀
    · exact ((hχs.add (hχs.comp hcs)).div_const 2).contDiffAt.mul
        (pair₂_smooth α β ((im_lt_of_ball hw).trans_le hrz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0 w hw] with v hv
      simp only [Pi.zero_apply] at hv
      rw [hv, zero_mul]
  · show (χ (conj w) + χ (conj (conj w))) / 2 * pair₂ α β z (conj w) = -((χ w + χ (conj w)) / 2 * pair₂ α β z w)
    by_cases hw : w ∈ ball (p : ℂ) r₀
    · rw [pair₂_odd α β ((im_lt_of_ball hw).trans_le hrz), Complex.conj_conj]
      ring
    · have h2 : (χ w + χ (conj w)) / 2 = 0 := (h0 w hw).self_of_nhds
      have h3 : (χ (conj w) + χ (conj (conj w))) / 2 = 0 := by rw [Complex.conj_conj, add_comm]; exact h2
      rw [h2, h3, zero_mul, zero_mul, neg_zero]
  · show (χ w + χ (conj w)) / 2 * pair₂ α β z w = pair₂ α β z w
    rw [h1 w hw, h1 _ (conj_closedBall hw)]
    ring

/-- The data have one value on an interval without changes. -/
theorem value_const (hb : b.valid) {s : Set ℝ} (hs : IsPreconnected s) (hd : ∀ x ∈ s, x ∉ b.changes) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : b.value x = b.value y := by
  refine hs.induction₂ (fun x y => b.value x = b.value y) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hx hy
  have h : ∀ᶠ y in 𝓝 x, b.value y = b.value x := hb x (hd x hx)
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm

/-- **The odd function**: near `p` it is the difference of the means together with the singular part. -/
theorem exists_cut (hb : b.valid) (α β : ℝ) {z : ℂ} {p r r₀ : ℝ} (hr : 0 < r) (hr₀ : r < r₀) (hrz : r₀ ≤ z.im)
    (hd : ∀ x ∈ b.changes, r₀ ≤ |x - p|) :
    ∃ F : CMCut, ∀ w ∈ closedBall (p : ℂ) r ∩ points hWin,
      F.f w = mirrorMean b α β z w - (flat (b.value p)).mean w + sing α β (w - z) := by
  have hs := N25_6Fin.mean_spec hb
  have hf : (flat (b.value p)).valid := N27_1Q3.flat_valid (b.value p)
  have hs' := N25_6Fin.mean_spec hf
  have hO : ∀ x ∈ Ioo (p - r₀) (p + r₀), x ∉ b.changes := fun x hx h =>
    absurd (hd x h) (not_le.2 (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hv : ∀ x ∈ Ioo (p - r₀) (p + r₀), b.value x = b.value p := fun x hx =>
    value_const hb isPreconnected_Ioo hO hx ⟨by linarith, by linarith⟩
  obtain ⟨N, F, -, hKN, hF, -⟩ := Sec5.Aux61Cov.exists_cmCut_of_harmonic
    (q := fun w => b.mean w - (flat (b.value p)).mean w) (O := Ioo (p - r₀) (p + r₀)) isOpen_Ioo
    (fun w hw => (hs.1 w hw).sub (hs'.1 w hw)) (fun x hx => by
      have h1 := hs.2.2 x (hO x hx)
      have h2 := hs'.2.2 x (by simp [flat])
      have h3 := h1.sub h2
      have e : b.value x - (flat (b.value p)).value x = 0 := by rw [hv x hx]; exact sub_self _
      rwa [e] at h3)
    (isCompact_closedBall (p : ℂ) r) (fun w hw h0 => by
      have h1 := (Complex.abs_re_le_norm (w - (p : ℂ))).trans (mem_closedBall_iff_norm.1 hw)
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      exact ⟨by linarith, by linarith⟩)
  obtain ⟨G, hG⟩ := cut_pair α β (p := p) hr₀ hrz
  refine ⟨addCut F G, fun w hw => ?_⟩
  show F.f w + G.f w = _
  rw [hF.eq w (hKN hw.1) hw.2, hG w hw.1]
  simp only [pair₂, mirrorMean]
  ring

/-! ## The field -/

/-- Moving back what has been moved. -/
theorem move_undo (z : ℂ) (h : HField) :
    moveField hWin (-z) 0 (moveField (around hWin z) z 0 h) = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply maps_around, moveField_apply around_maps]
  have : bk z around_maps (bk (-z) maps_around φ) = φ := by
    ext w
    rw [bk_apply, bk_apply, sub_neg_eq_add, sub_add_cancel]
  rw [this]; ring

/-- **The field with a singularity near `p`.** There is a map `Φ` of the field to a field with the constant boundary
data `b.value p`, up to a law with the same null sets, such that near `p` the field `Φ g`, seen from `z`, is `g`
together with the singular part on the principal branch. -/
theorem exists_shift (hk : flowing k) (hb : b.valid) (α β : ℝ) {z : ℂ} (hz : 0 < z.im) {p r r₀ : ℝ} (hr : 0 < r)
    (hr₀ : r < r₀) (hrz : r₀ ≤ z.im) (hd : ∀ x ∈ b.changes, r₀ ≤ |x - p|) :
    ∃ Φ : Fld (around hWin z) → HField, Measurable Φ ∧
      (∀ g, ∀ ψ : Test (around hWin z), (∀ w, ψ w ≠ 0 → w + z ∈ ball (p : ℂ) r) →
        moveField (around hWin z) z 0 (Φ g) ψ = g ψ + ∫ w, sing α β w * ψ w) ∧
      ∀ Q : HField → Prop, (∀ᵐ g' ∂(flat (b.value p)).law, Q g') → ∀ᵐ g ∂(moved b α β z).law, Q (Φ g) := by
  obtain ⟨F, hF⟩ := exists_cut hb α β hr hr₀ hrz hd
  obtain ⟨hHG, hHt, -, -⟩ := N43_1Fin.half_greenian
  have hf : (flat (b.value p)).valid := N27_1Q3.flat_valid (b.value p)
  have hm : ContinuousOn (mirrorMean b α β z) (points hWin) := fun w hw =>
    (IGBlueprint.PrintedIV.harmonic_mirrorMean hb α β hz w hw).1.continuousAt.continuousWithinAt
  have hm0 : ContinuousOn (flat (b.value p)).mean (points hWin) := fun w hw =>
    ((N25_6Fin.mean_spec hf).1 w hw).1.continuousAt.continuousWithinAt
  set D : ℂ → ℝ := fun w => mirrorMean b α β z w - (flat (b.value p)).mean w with hD
  have hDc : ContinuousOn D (points hWin) := hm.sub hm0
  have hDl : LocallyIntegrableOn D (points hWin) := hDc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hFc : ContinuousOn F.f (points hWin) := F.smooth.continuous.continuousOn
  have hFl : LocallyIntegrableOn F.f (points hWin) := hFc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hS : ∀ φ : Test hWin, smoothDist hWin F.f φ = ∫ w, F.f w * φ w := fun φ => by
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply (B := hWin) hFc]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)
  have hM : Measurable (moveField hWin (-z) 0 : Fld (around hWin z) → HField) := measurable_moveField maps_around
  have hM' : Measurable (moveField (around hWin z) z 0 : HField → Fld (around hWin z)) :=
    measurable_moveField around_maps
  set Φ : Fld (around hWin z) → HField := fun g =>
    moveField hWin (-z) 0 g + (smoothDist hWin F.f - regular hWin D) with hΦ
  have hΦm : Measurable Φ := (N25_2.measurable_add_fld _).comp hM
  refine ⟨Φ, hΦm, fun g ψ hψ => ?_, fun Q hQ => ?_⟩
  · have e0 : bk (-z) maps_around (bk z around_maps ψ) = ψ := by
      ext w
      rw [bk_apply, bk_apply, sub_neg_eq_add, add_sub_cancel_right]
    have e1 : Φ g (bk z around_maps ψ) = moveField hWin (-z) 0 g (bk z around_maps ψ) +
        (smoothDist hWin F.f (bk z around_maps ψ) - regular hWin D (bk z around_maps ψ)) := rfl
    rw [moveField_apply around_maps, e1, moveField_apply maps_around, e0, hS, N25_2.regular_apply hDl,
      ← integral_sub (N37_3.integrable_mul_test_of_loc hFl _) (N37_3.integrable_mul_test_of_loc hDl _)]
    have e2 : ∫ w, (F.f w * bk z around_maps ψ w - D w * bk z around_maps ψ w) =
        ∫ w, sing α β (w - z) * ψ (w - z) := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show F.f w * ψ (w - z) - D w * ψ (w - z) = _
      by_cases h : ψ (w - z) = 0
      · simp only [h, mul_zero, sub_zero]
      · have h1 : w ∈ ball (p : ℂ) r := by simpa using hψ _ h
        have h2 : w ∈ points hWin := by
          have h3 := around_maps _ (ψ.tsupport_subset (subset_tsupport _ h))
          rwa [sub_add_cancel] at h3
        rw [hF w ⟨ball_subset_closedBall h1, h2⟩]
        simp only [hD]
        ring
    rw [e2, integral_sub_right_eq_self (fun w => sing α β w * ψ w) z]
    ring
  · have h1 := cut_shift hk hf F hQ
    obtain ⟨S, hSQ, hSm, hS0⟩ : ∃ S : Set HField, (∀ g ∈ S, Q g) ∧ MeasurableSet S ∧
        ∀ᵐ g ∂(flat (b.value p)).law, g + smoothDist hWin F.f ∈ S := by
      refine ⟨(toMeasurable (flat (b.value p)).law {g | ¬ Q g})ᶜ, fun g hg => ?_,
        (measurableSet_toMeasurable _ _).compl, cut_shift hk hf F ?_⟩
      · by_contra h
        exact hg (subset_toMeasurable _ _ h)
      · have h2 : (flat (b.value p)).law (toMeasurable (flat (b.value p)).law {g | ¬ Q g}) = 0 := by
          rw [measure_toMeasurable]; exact hQ
        exact measure_eq_zero_iff_ae_notMem.1 h2
    have e1 : gffLaw hWin (mirrorMean b α β z) = (flat (b.value p)).law.map (· + regular hWin D) := by
      have h2 := N37_3Kr.gffLaw_map_add (hm0.locallyIntegrableOn hWin.isOpen.measurableSet) hDl
      have h3 : (flat (b.value p)).mean + D = mirrorMean b α β z := funext fun w => by
        simp only [hD, Pi.add_apply]; ring
      rw [h3] at h2
      exact h2.symm
    have hne : around hWin z ≠ ⊤ := N27_1Q14.around_proper N25_6Fin.hWin_ne_top z
    have e2 : (moved b α β z).law = (gffLaw hWin (mirrorMean b α β z)).map (moveField (around hWin z) z 0) := by
      rw [moveField_law hHG hm]
      simp only [add_zero]
      exact ite_eq_right hne
    rw [e2, e1, Measure.map_map hM' (N25_2.measurable_add_fld _)]
    have h4 : ∀ᵐ g ∂(flat (b.value p)).law.map (moveField (around hWin z) z 0 ∘ (· + regular hWin D)), Φ g ∈ S := by
      refine (ae_map_iff (hM'.comp (N25_2.measurable_add_fld _)).aemeasurable (hΦm hSm)).2 ?_
      filter_upwards [hS0] with g hg
      have e3 : Φ (moveField (around hWin z) z 0 (g + regular hWin D)) = g + smoothDist hWin F.f := by
        show moveField hWin (-z) 0 (moveField (around hWin z) z 0 (g + regular hWin D)) + _ = _
        rw [move_undo]
        abel
      show Φ (moveField (around hWin z) z 0 (g + regular hWin D)) ∈ S
      rw [e3]
      exact hg
    exact h4.mono fun g hg => hSQ _ hg

end IGBlueprint.PrintedIV.HalfDisc
