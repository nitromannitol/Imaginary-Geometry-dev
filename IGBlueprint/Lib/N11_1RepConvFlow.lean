import InteractingSLE.Spec.Sec2.MartingaleFinalImage
import QuantumZipper.Proofs.Loewner.ForwardHolo

/-! # Node 11.1, `Conv`: angles between the flow of an interior point and the flow of real points

For a point `y > 0` which is not swallowed the angle `arg (G_s ζ - X_s)` increases, with a speed which
decreases in `y`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper (H fwdHull fwdMap IsForwardSol)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

variable {W : ℝ → ℝ} {ζ : ℂ} {r y v : ℝ}

theorem isSol_fwdMap (hW : Continuous W) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r) :
    IsForwardSol W ζ r fun s => fwdMap W s ζ := by
  obtain ⟨h0, T', hT', u, hu⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hr).1 hζ
  have he : ∀ s ∈ Icc 0 r, fwdMap W s ζ = u s := fun s hs =>
    QuantumZipper.fwdMap_eq hW h0 hu ⟨hs.1, hs.2.trans hT'.le⟩
  refine ⟨(hu.1.mono (Icc_subset_Icc_right hT'.le)).congr he, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hu.2 t ⟨ht.1, ht.2.trans hT'.le⟩
  beta_reduce
  rw [he t ht]
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  show 2 / u s = 2 / fwdMap W s ζ
  rw [he s ⟨hs.1, hs.2.trans ht.2⟩]

theorem im_flow_pos (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) {s : ℝ} (hs : s ∈ Icc 0 r) :
    0 < (fwdMap W s ζ).im :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs.1
    ⟨hζ.1, fun h => hζ.2 ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hs.2)⟩⟩

/-- The angle of the interior point seen from the real point. -/
def ang (W : ℝ → ℝ) (ζ : ℂ) (y s : ℝ) : ℝ := (fwdMap W s ζ - (cflow W y s : ℝ)).arg

theorem continuousOn_ang (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) (hr : 0 ≤ r) (hy : Alive W y r) :
    ContinuousOn (ang W ζ y) (Icc 0 r) := by
  have h1 : ContinuousOn (fun s => fwdMap W s ζ - (cflow W y s : ℝ)) (Icc 0 r) :=
    (isSol_fwdMap hW hr hζ).1.sub (Complex.continuous_ofReal.comp_continuousOn (hy.isPosSol hW).1)
  intro s hs
  refine ContinuousWithinAt.comp (t := univ) (Complex.continuousAt_arg ?_).continuousWithinAt (h1 s hs) (mapsTo_univ _ _)
  refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact (im_flow_pos hW hζ hs).ne'

theorem hasDerivAt_ang (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) (hy : Alive W y r) {s : ℝ}
    (hs : s ∈ Ioo 0 r) : HasDerivAt (ang W ζ y)
      (2 * (fwdMap W s ζ).im / (Complex.normSq (fwdMap W s ζ) * cflow W y s)) s := by
  have hr : 0 ≤ r := hs.1.le.trans hs.2.le
  have hs' : s ∈ Icc 0 r := ⟨hs.1.le, hs.2.le⟩
  have hx := hy.cflow_pos hW hs'
  have hp := im_flow_pos hW hζ hs'
  set u := fwdMap W s ζ with hu
  have hu0 : u ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl _ hp
  have h1 := (QuantumZipper.FwdHolo.hasDerivWithinAt_shift (isSol_fwdMap hW hr hζ) hs').hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  have h2 := (hy.hasDerivAt_gImg hW hs).ofReal_comp
  have h3 : HasDerivAt (fun t => fwdMap W t ζ - (cflow W y t : ℝ)) (2 / u - ((2 / cflow W y s : ℝ) : ℂ)) s := by
    refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, gImg]
    push_cast
    ring
  have hD : u - (cflow W y s : ℝ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hp.ne'))
  have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h3.clog_real hD)
  rw [show ang W ζ y = Complex.imCLM ∘ fun t => Complex.log (fwdMap W t ζ - (cflow W y t : ℝ)) from
    funext fun t => (Complex.log_im _).symm]
  refine h4.congr_deriv ?_
  have hx' : ((cflow W y s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hD0 : u - (cflow W y s : ℝ) ≠ 0 := Complex.slitPlane_ne_zero hD
  have e : (2 / u - ((2 / cflow W y s : ℝ) : ℂ)) / (u - (cflow W y s : ℝ)) = ((-(2 / cflow W y s) : ℝ) : ℂ) * u⁻¹ := by
    push_cast
    field_simp
    ring
  show ((2 / u - ((2 / cflow W y s : ℝ) : ℂ)) / (u - (cflow W y s : ℝ))).im = _
  rw [e, Complex.im_ofReal_mul, Complex.inv_im]
  have hn : Complex.normSq u ≠ 0 := (Complex.normSq_pos.2 hu0).ne'
  field_simp

/-- **The angle seen from a real point increases.** -/
theorem ang_mono (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) (hr : 0 ≤ r) (hy : Alive W y r) :
    MonotoneOn (ang W ζ y) (Icc 0 r) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) (continuousOn_ang hW hζ hr hy)
    (f' := fun s => 2 * (fwdMap W s ζ).im / (Complex.normSq (fwdMap W s ζ) * cflow W y s))
    (fun s hs => ?_) fun s hs => ?_
  · rw [interior_Icc] at hs
    exact (hasDerivAt_ang hW hζ hy hs).hasDerivWithinAt
  · rw [interior_Icc] at hs
    have h1 := im_flow_pos hW hζ (Ioo_subset_Icc_self hs)
    have h2 := hy.cflow_pos hW (Ioo_subset_Icc_self hs)
    exact div_nonneg (by positivity) (mul_nonneg (Complex.normSq_nonneg _) h2.le)

/-- **The increase of the angle is smaller for the farther point.** -/
theorem ang_sub_mono (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) (hr : 0 ≤ r) (hy : Alive W y r) (hyv : y ≤ v) :
    MonotoneOn (fun s => ang W ζ y s - ang W ζ v s) (Icc 0 r) := by
  have hv := hy.of_le hW hyv hr
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
    ((continuousOn_ang hW hζ hr hy).sub (continuousOn_ang hW hζ hr hv))
    (fun s hs => ?_) (f' := fun s => 2 * (fwdMap W s ζ).im / (Complex.normSq (fwdMap W s ζ) * cflow W y s) -
      2 * (fwdMap W s ζ).im / (Complex.normSq (fwdMap W s ζ) * cflow W v s)) fun s hs => ?_
  · rw [interior_Icc] at hs
    exact ((hasDerivAt_ang hW hζ hy hs).sub (hasDerivAt_ang hW hζ hv hs)).hasDerivWithinAt
  · rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    have h1 := im_flow_pos hW hζ hs'
    have h2 := hy.cflow_pos hW hs'
    have h3 : cflow W y s ≤ cflow W v s := by
      rcases hyv.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (cflow_lt_and_sub_le hW hy h hr hs').1.le
    have h4 : 0 < Complex.normSq (fwdMap W s ζ) := Complex.normSq_pos.2 fun h => by
      rw [h] at h1; exact lt_irrefl _ h1
    exact sub_nonneg.2 (div_le_div_of_nonneg_left (by positivity) (mul_pos h4 h2)
      (mul_le_mul_of_nonneg_left h3 h4.le))

/-! ### The angle seen from a mark -/

theorem hasDerivAt_arg_sub {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (w - (x : ℝ)).arg) (w.im / Complex.normSq (w - (x : ℝ))) x := by
  have hD : w - (x : ℝ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hw.ne'))
  have h1 : HasDerivAt (fun x : ℝ => w - (x : ℝ)) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub w
  have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (h1.clog_real hD)
  rw [show (fun x : ℝ => (w - (x : ℝ)).arg) = Complex.imCLM ∘ fun t : ℝ => Complex.log (w - (t : ℝ)) from
    funext fun t => (Complex.log_im _).symm]
  refine h4.congr_deriv ?_
  show (-1 / (w - (x : ℝ))).im = _
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem arg_sub_mono {w : ℂ} (hw : 0 < w.im) {p q : ℝ} (h : p ≤ q) : (w - (p : ℝ)).arg ≤ (w - (q : ℝ)).arg :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_arg_sub hw)
    (fun _ => div_nonneg hw.le (Complex.normSq_nonneg _)) h

theorem continuous_arg_sub {w : ℂ} (hw : 0 < w.im) : Continuous fun x : ℝ => (w - (x : ℝ)).arg :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_arg_sub hw x).continuousAt

/-- The angle of the interior point seen from the image of the mark `x`. -/
def mang (W : ℝ → ℝ) (ζ : ℂ) (x s : ℝ) : ℝ := (fwdMap W s ζ - ((rightImg W x s - W s : ℝ) : ℂ)).arg

theorem mang_le_ang (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) {s x : ℝ} (hs : s ∈ Icc 0 r) (hxy : x < y)
    (hy : Alive W y s) : mang W ζ x s ≤ ang W ζ y s := by
  refine arg_sub_mono (im_flow_pos hW hζ hs) ?_
  have := rightImg_le_gImg hW hs.1 hxy hy
  simp only [gImg] at this
  linarith

/-- A bound for all surviving points beyond the mark is a bound for the mark. -/
theorem le_mang (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) {s x y c : ℝ} (hs : s ∈ Icc 0 r) (hxy : x < y)
    (hy : Alive W y s) (h : ∀ v, x < v → v ≤ y → Alive W v s → c ≤ ang W ζ v s) : c ≤ mang W ζ x s := by
  have hp := im_flow_pos hW hζ hs
  have h1 := (continuous_arg_sub hp).continuousWithinAt (s := Ioi (rightImg W x s - W s)) (x := rightImg W x s - W s)
  refine ge_of_tendsto h1.tendsto (eventually_nhdsWithin_of_forall fun q hq => ?_)
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_lt_of_rightImg_lt hW hs.1 (show rightImg W x s < q + W s by
    have : rightImg W x s - W s < q := hq
    linarith)
  rcases le_total v y with hvy | hvy
  · refine (h v hv1 hvy hv2).trans (arg_sub_mono hp ?_)
    simp only [gImg] at hv3
    linarith
  · refine (h y hxy le_rfl hy).trans (arg_sub_mono hp ?_)
    have h2 : cflow W y s ≤ cflow W v s := by
      rcases hvy.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (cflow_lt_and_sub_le hW hy h hs.1 ⟨hs.1, le_rfl⟩).1.le
    simp only [gImg] at hv3
    linarith

theorem exists_alive (hW : Continuous W) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : ∃ y, x < y ∧ Alive W y s := by
  obtain ⟨_, y, h1, h2, -⟩ := imgSet_nonempty hW x hs
  exact ⟨y, h1, h2⟩

/-- **The angle seen from a mark increases.** -/
theorem mang_mono (hW : Continuous W) (hζ : ζ ∈ H \ fwdHull W r) (x : ℝ) : MonotoneOn (mang W ζ x) (Icc 0 r) := by
  intro s hs t ht hst
  obtain ⟨y, h1, h2⟩ := exists_alive hW x ht.1
  refine le_mang hW hζ ht h1 h2 fun v hv _ hv' => ?_
  refine (mang_le_ang hW hζ hs hv (hv'.mono hst)).trans ?_
  have hζ' : ζ ∈ H \ fwdHull W t := ⟨hζ.1, fun h => hζ.2 ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ht.2)⟩⟩
  exact ang_mono hW hζ' ht.1 hv' ⟨hs.1, hst⟩ ⟨ht.1, le_rfl⟩ hst

theorem fwdMap_zero (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r) : fwdMap W 0 ζ = ζ := by
  have := ((isSol_fwdMap hW hr hζ).2 0 ⟨le_rfl, hr⟩).2
  simpa [h0] using this

theorem ang_zero (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r) (hy : Alive W y r) :
    ang W ζ y 0 = (ζ - (y : ℝ)).arg := by
  have := ((hy.isPosSol hW).2 0 ⟨le_rfl, hr⟩).2
  rw [ang, fwdMap_zero hW h0 hr hζ, this, h0]
  simp

theorem alive_pos (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hy : Alive W y r) : 0 < y := by
  have := (hy.isPosSol hW).2 0 ⟨le_rfl, hr⟩
  rw [this.2, h0] at this
  simpa using this.1

/-- The mark at `0+` sees at least the initial angle. -/
theorem arg_le_mang (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r) {s : ℝ}
    (hs : s ∈ Icc 0 r) : ζ.arg ≤ mang W ζ 0 s := by
  have h1 := mang_mono hW hζ 0 ⟨le_rfl, hr⟩ hs hs.1
  rw [mang, fwdMap_zero hW h0 hr hζ, rightImg_zero hW h0 le_rfl, h0] at h1
  simpa using h1

/-- **The increase of the angle of a surviving point is at most the hidden angle.** -/
theorem ang_le_add (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r) (hy : Alive W y r) :
    ang W ζ y r ≤ (ζ - (y : ℝ)).arg + (mang W ζ 0 r - ζ.arg) := by
  have h1 : ang W ζ y r - (ζ - (y : ℝ)).arg + ζ.arg ≤ mang W ζ 0 r := by
    refine le_mang hW hζ ⟨hr, le_rfl⟩ (alive_pos hW h0 hr hy) hy fun v hv hvy hv' => ?_
    have h2 := ang_sub_mono hW hζ hr hv' hvy ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    simp only at h2
    rw [ang_zero hW h0 hr hζ hv', ang_zero hW h0 hr hζ hy] at h2
    have h3 := arg_sub_mono hζ.1 hv.le
    rw [Complex.ofReal_zero, sub_zero] at h3
    linarith
  linarith

/-- **A point which is seen beyond the hidden angle survives.** -/
theorem alive_of_lt (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) (hζ : ζ ∈ H \ fwdHull W r)
    (h : mang W ζ 0 r < (ζ - (y : ℝ)).arg) : Alive W y r := by
  by_contra hn
  refine absurd h (not_lt.2 ?_)
  obtain ⟨v₀, h1, h2⟩ := exists_alive hW 0 hr
  refine le_mang hW hζ ⟨hr, le_rfl⟩ h1 h2 fun v hv _ hv' => ?_
  have h3 : y ≤ v := (not_le.1 fun h => hn (hv'.of_le hW h hr)).le
  have h4 := ang_mono hW hζ hr hv' ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  rw [ang_zero hW h0 hr hζ hv'] at h4
  exact (arg_sub_mono hζ.1 h3).trans h4

end IGBlueprint.Lib.N11_1Rep
