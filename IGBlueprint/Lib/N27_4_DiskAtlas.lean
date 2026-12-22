import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Spec.Restart.ChartMeasRandom
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N62_4WindowReflection
import IGBlueprint.Lib.N1_1Aut

/-!
# Node 27.4: rational separating disks, their charts to the half-plane and countable approximations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Explicit Möbius bijection `Metric.ball q r ≃ H` sending `q + r * I` to `∞` -/

/-- Conformal bijection sending `Metric.ball q r` onto `H`, with `q + r * I ↦ ∞`. -/
def mobiusDiskToH (q : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  let w := (z - q) / ((r : ℂ) * Complex.I)
  Complex.I * ((1 + w) / (1 - w))

/-- Inverse conformal bijection sending `H` onto `Metric.ball q r`. -/
def mobiusHToDisk (q : ℂ) (r : ℝ) (ζ : ℂ) : ℂ :=
  q + ((r : ℂ) * Complex.I) * ((ζ - Complex.I) / (ζ + Complex.I))

theorem mobiusDiskToH_im_pos {q : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.ball q r) :
    mobiusDiskToH q r z ∈ QuantumZipper.H := by
  let w := (z - q) / ((r : ℂ) * Complex.I)
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
    have hlt : ‖z - q‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact (div_lt_one hr).2 hlt
  have h1w : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.1 h0).symm
    rw [hw1, norm_one] at hw_lt
    exact lt_irrefl 1 hw_lt
  have hnorm_sq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  change 0 < (Complex.I * ((1 + w) / (1 - w))).im
  rw [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, normSq_eq_norm_sq]
  have hden : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h1w)
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, zero_add, zero_sub]
    ring
  rw [← add_div, hnum]
  exact div_pos (sub_pos.2 hnorm_sq) hden

theorem mobiusHToDisk_mem_ball {q : ℂ} {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    mobiusHToDisk q r ζ ∈ Metric.ball q r := by
  have hζ_im : 0 < ζ.im := hζ
  have hden_ne : ζ + Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  rw [Metric.mem_ball, dist_eq_norm]
  unfold mobiusHToDisk
  rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_I, mul_one, norm_div]
  have hlt : ‖ζ - Complex.I‖ < ‖ζ + Complex.I‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im, sub_zero, add_zero]
    nlinarith
  have hdiv : ‖ζ - Complex.I‖ / ‖ζ + Complex.I‖ < 1 := (div_lt_one (norm_pos_iff.2 hden_ne)).2 hlt
  nlinarith

theorem mobiusHToDisk_mobiusDiskToH {q : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ≠ q + (r : ℂ) * Complex.I) :
    mobiusHToDisk q r (mobiusDiskToH q r z) = z := by
  have hrI : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
  let w := (z - q) / ((r : ℂ) * Complex.I)
  have h1w : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.1 h0).symm
    have : z - q = (r : ℂ) * Complex.I := (div_eq_one_iff_eq hrI).1 hw1
    exact hz (eq_add_of_sub_eq' this)
  have hsum_ne : Complex.I * ((1 + w) / (1 - w)) + Complex.I ≠ 0 := by
    have h1 : Complex.I * ((1 + w) / (1 - w)) + Complex.I = Complex.I * (2 / (1 - w)) := by
      field_simp [h1w]; ring
    rw [h1]
    exact mul_ne_zero Complex.I_ne_zero (div_ne_zero two_ne_zero h1w)
  unfold mobiusHToDisk mobiusDiskToH
  change q + (r : ℂ) * Complex.I *
    ((Complex.I * ((1 + w) / (1 - w)) - Complex.I) / (Complex.I * ((1 + w) / (1 - w)) + Complex.I)) = z
  have hfrac : (Complex.I * ((1 + w) / (1 - w)) - Complex.I) /
      (Complex.I * ((1 + w) / (1 - w)) + Complex.I) = w := by
    rw [div_eq_iff hsum_ne]
    field_simp [h1w]
    ring
  rw [hfrac]
  dsimp [w]
  rw [mul_div_cancel₀ _ hrI]
  ring

theorem mobiusDiskToH_mobiusHToDisk {q : ℂ} {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ≠ -Complex.I) :
    mobiusDiskToH q r (mobiusHToDisk q r ζ) = ζ := by
  have hrI : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
  have hζp : ζ + Complex.I ≠ 0 := fun h0 => hζ (eq_neg_of_add_eq_zero_left h0)
  unfold mobiusDiskToH mobiusHToDisk
  simp only [add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hrI]
  have h1 : 1 - (ζ - Complex.I) / (ζ + Complex.I) = 2 * Complex.I / (ζ + Complex.I) := by
    field_simp [hζp]; ring
  have h2 : 1 + (ζ - Complex.I) / (ζ + Complex.I) = 2 * ζ / (ζ + Complex.I) := by
    field_simp [hζp]; ring
  rw [h1, h2]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hζp, h2I]

theorem continuousOn_mobiusDiskToH {q : ℂ} {r : ℝ} (hr : 0 < r) {F : Set ℂ}
    (hF : q + (r : ℂ) * Complex.I ∉ F) :
    ContinuousOn (mobiusDiskToH q r) F := by
  have hrI : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
  unfold mobiusDiskToH
  refine continuousOn_const.mul ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const _)).div
    (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const _)) fun z hz h0 => ?_)
  have hw1 : (z - q) / ((r : ℂ) * Complex.I) = 1 := (sub_eq_zero.1 h0).symm
  have hzq : z - q = (r : ℂ) * Complex.I := (div_eq_one_iff_eq hrI).1 hw1
  exact hF (eq_add_of_sub_eq' hzq ▸ hz)

theorem differentiableOn_mobiusHToDisk (q : ℂ) (r : ℝ) :
    DifferentiableOn ℂ (mobiusHToDisk q r) QuantumZipper.H := by
  unfold mobiusHToDisk
  refine (differentiableOn_const q).add ((differentiableOn_const _).mul
    (((differentiableOn_id.sub (differentiableOn_const _)).div
      (differentiableOn_id.add (differentiableOn_const _)) fun ζ hζ h0 => ?_)))
  have h1 := congrArg Complex.im h0
  simp at h1
  have hpos : 0 < ζ.im := hζ
  linarith

/-- A rational separating disk specification around an active tip in `H`. -/
structure SepDisk where
  re : ℚ
  im : ℚ
  rad : ℚ
  δ : ℚ
  deriving DecidableEq

instance : Countable SepDisk :=
  Countable.of_equiv (ℚ × ℚ × ℚ × ℚ)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun d => (d.re, d.im, d.rad, d.δ)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

namespace SepDisk

def center (d : SepDisk) : ℂ := ⟨d.re, d.im⟩
def ball (d : SepDisk) : Set ℂ := Metric.ball d.center d.rad
def cball (d : SepDisk) : Set ℂ := Metric.closedBall d.center d.rad
def northPole (d : SepDisk) : ℂ := d.center + (d.rad : ℂ) * Complex.I
def valid (d : SepDisk) : Prop :=
  0 < (d.rad : ℝ) ∧ 0 < (d.δ : ℝ) ∧ (d.rad : ℝ) < (d.im : ℝ) ∧ (d.δ : ℝ) < (d.rad : ℝ) / 4

theorem cball_subset_H {d : SepDisk} (hv : d.valid) : d.cball ⊆ QuantumZipper.H := by
  intro z hz
  have h1 : |z.im - (d.im : ℝ)| ≤ (d.rad : ℝ) := by
    calc |z.im - (d.im : ℝ)| = |(z - d.center).im| := by simp [center]
      _ ≤ ‖z - d.center‖ := Complex.abs_im_le_norm _
      _ ≤ (d.rad : ℝ) := by simpa [cball, Metric.mem_closedBall, dist_eq_norm] using hz
  change 0 < z.im
  linarith [(abs_le.1 h1).1, hv.2.2.1]

/-- The compact excised disk `cball \ ball northPole δ`, strictly avoiding `northPole`. -/
def compactBase (d : SepDisk) : Set ℂ := d.cball \ Metric.ball d.northPole d.δ

theorem isCompact_compactBase (d : SepDisk) : IsCompact d.compactBase :=
  (isCompact_closedBall d.center d.rad).diff Metric.isOpen_ball

theorem northPole_notMem_compactBase {d : SepDisk} (hv : d.valid) :
    d.northPole ∉ d.compactBase := fun h =>
  h.2 (Metric.mem_ball_self hv.2.1)

end SepDisk

/-! ### 2. Injective Schwarz reflection from `Im → 0` (via `N62_4.exists_window_reflection` + `FieldLawler`) -/

theorem exists_schwarz_inj_extension_of_im_zero {Φ : ℂ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℂ Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (him_pos : ∀ z ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (Φ z).im)
    (hinj : InjOn Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (him0 : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∃ Φ_ext : ℂ → ℂ,
      DifferentiableOn ℂ Φ_ext (Metric.ball (x₀ : ℂ) δ) ∧
      EqOn Φ_ext Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im = 0 → (Φ_ext z).im = 0) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im < 0 → (Φ_ext z).im < 0) ∧
      InjOn Φ_ext (Metric.ball (x₀ : ℂ) δ) := by
  have hsym_ball : MapsTo conj (Metric.ball (x₀ : ℂ) δ) (Metric.ball (x₀ : ℂ) δ) := fun z hz =>
    QuantumZipper.CA.conj_mem_ball_ofReal hz
  have hlim' : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x₀ : ℂ) δ →
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hy
    exact him0 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨G, hGd, hGeq, hGreal, hGsym⟩ :=
    N62_4.exists_window_reflection Metric.isOpen_ball hsym_ball hdiff hlim'
  have hGneg : ∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im < 0 → (G z).im < 0 := fun z hz hneg => by
    have hcz : conj z ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
      ⟨hsym_ball hz, by change 0 < (conj z).im; simp [hneg]⟩
    have hpos : 0 < (G (conj z)).im := hGeq hcz ▸ him_pos (conj z) hcz
    rw [hGsym z hz, Complex.conj_im] at hpos
    linarith
  -- Real derivative `t ↦ (deriv G t).re` is continuous and nonzero on `Ioo (x₀ - δ) (x₀ + δ)`,
  -- hence has constant sign, making `t ↦ (G t).re` strictly monotone and therefore injective!
  have hIoo_ball : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv_nz : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (deriv G (t : ℂ)).re ≠ 0 := fun t ht => by
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) (hIoo_ball t ht)
    have him0_d : (deriv G (t : ℂ)).im = 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_real hr (hGd.mono hrsub) fun z hz => hGsym z (hrsub hz)
    have hne : deriv G (t : ℂ) ≠ 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hr (hGd.mono hrsub)
        (hGreal (t : ℂ) (hIoo_ball t ht) (by simp))
        (fun z hz => hGeq ⟨hrsub hz.2, hz.1⟩ ▸ him_pos z ⟨hrsub hz.2, hz.1⟩)
    intro hre0
    exact hne (Complex.ext hre0 him0_d)
  have hreal_deriv : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun s : ℝ => (G (s : ℂ)).re) (deriv G (t : ℂ)).re t := fun t ht => by
    have hdG : HasDerivAt G (deriv G (t : ℂ)) (t : ℂ) :=
      (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds (hIoo_ball t ht))).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => G (s : ℂ)) (deriv G (t : ℂ)) t := by
      simpa using hdG.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp)
  have hderiv_cont : ContinuousOn (fun s : ℝ => (deriv G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    intro t ht
    have ha : AnalyticAt ℂ G (t : ℂ) := hGd.analyticAt (Metric.isOpen_ball.mem_nhds (hIoo_ball t ht))
    exact (ha.deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hsign_const : (∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < (deriv G (t : ℂ)).re) ∨
      (∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (deriv G (t : ℂ)).re < 0) := by
    have h0_mem : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hderiv_nz x₀ h0_mem) with hneg0 | hpos0
    · right; intro t ht; by_contra hge; push_neg at hge
      have hpos : 0 < (deriv G (t : ℂ)).re := lt_of_le_of_ne hge (hderiv_nz t ht).symm
      rcases le_total x₀ t with hle | hle
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le h0_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩) ⟨hneg0.le, hpos.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le h0_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 h0_mem.2⟩) ⟨hneg0.le, hpos.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 h0_mem.2⟩ hc0
    · left; intro t ht; by_contra hle; push_neg at hle
      have hneg : (deriv G (t : ℂ)).re < 0 := lt_of_le_of_ne hle (hderiv_nz t ht)
      rcases le_total x₀ t with hle' | hle'
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle'
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le h0_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩) ⟨hneg.le, hpos0.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le h0_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle'
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 h0_mem.2⟩) ⟨hneg.le, hpos0.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 h0_mem.2⟩ hc0
  have hreal_inj : InjOn (fun s : ℝ => (G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) := by
    have hcont_re : ContinuousOn (fun s : ℝ => (G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) :=
      fun t ht => (hreal_deriv t ht).continuousAt.continuousWithinAt
    rcases hsign_const with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont_re fun t ht => by
        rw [(hreal_deriv t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht)).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont_re fun t ht => by
        rw [(hreal_deriv t (interior_subset ht)).deriv]; exact hneg t (interior_subset ht)).injOn
  have hGinj : InjOn G (Metric.ball (x₀ : ℂ) δ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases lt_trichotomy z₁.im 0 with hn1 | h01 | hp1
    · have him1 : (G z₁).im < 0 := hGneg z₁ hz₁ hn1
      have hn2 : z₂.im < 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · exact h
        · rw [heq, hGreal z₂ hz₂ h] at him1; exact absurd him1 (lt_irrefl 0)
        · have := hGeq ⟨hz₂, h⟩ ▸ him_pos z₂ ⟨hz₂, h⟩; rw [← heq] at this; linarith
      have hcz : G (conj z₁) = G (conj z₂) := by rw [hGsym z₁ hz₁, hGsym z₂ hz₂, heq]
      have h1 : conj z₁ ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
        ⟨hsym_ball hz₁, by change 0 < (conj z₁).im; simp [hn1]⟩
      have h2 : conj z₂ ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
        ⟨hsym_ball hz₂, by change 0 < (conj z₂).im; simp [hn2]⟩
      rw [hGeq h1, hGeq h2] at hcz
      have := hinj h1 h2 hcz
      simpa using congrArg conj this
    · have him1 : (G z₁).im = 0 := hGreal z₁ hz₁ h01
      have h02 : z₂.im = 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · have := hGneg z₂ hz₂ h; rw [← heq, him1] at this; exact absurd this (lt_irrefl 0)
        · exact h
        · have := hGeq ⟨hz₂, h⟩ ▸ him_pos z₂ ⟨hz₂, h⟩; rw [← heq, him1] at this; exact absurd this (lt_irrefl 0)
      have hz1_r : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [h01])
      have hz2_r : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simp [h02])
      have ht1 : z₁.re ∈ Ioo (x₀ - δ) (x₀ + δ) := by
        rw [hz1_r, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz₁
        exact ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩
      have ht2 : z₂.re ∈ Ioo (x₀ - δ) (x₀ + δ) := by
        rw [hz2_r, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz₂
        exact ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩
      have hre_eq : z₁.re = z₂.re := hreal_inj ht1 ht2 (by show (G (z₁.re : ℂ)).re = (G (z₂.re : ℂ)).re; rw [← hz1_r, ← hz2_r, heq])
      exact Complex.ext hre_eq (h01.trans h02.symm)
    · have him1 : 0 < (G z₁).im := hGeq ⟨hz₁, hp1⟩ ▸ him_pos z₁ ⟨hz₁, hp1⟩
      have hp2 : 0 < z₂.im := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · have := hGneg z₂ hz₂ h; rw [← heq] at this; linarith
        · rw [heq, hGreal z₂ hz₂ h] at him1; exact absurd him1 (lt_irrefl 0)
        · exact h
      rw [hGeq ⟨hz₁, hp1⟩, hGeq ⟨hz₂, hp2⟩] at heq
      exact hinj ⟨hz₁, hp1⟩ ⟨hz₂, hp2⟩ heq
  exact ⟨G, hGd, hGeq, hGreal, hGneg, hGinj⟩

/-! ### 3. Rotated Möbius local-disk chart at a dense countable Pythagorean pole direction `u ∈ S¹` -/

/-- Countable dense family of rational unit-circle directions `(p^2 - q^2 + 2pq i) / (p^2 + q^2)`. -/
abbrev PythDir := {pq : ℤ × ℤ // pq.1 ≠ 0 ∨ pq.2 ≠ 0}

def pythUnit (d : PythDir) : ℂ :=
  let p : ℝ := (d.1.1 : ℝ)
  let q : ℝ := (d.1.2 : ℝ)
  ⟨(p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2), (2 * p * q) / (p ^ 2 + q ^ 2)⟩

theorem pythUnit_denom_pos (d : PythDir) : 0 < (d.1.1 : ℝ) ^ 2 + (d.1.2 : ℝ) ^ 2 := by
  rcases d.2 with hp | hq
  · have : (d.1.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hp; positivity
  · have : (d.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq; positivity

theorem norm_pythUnit (d : PythDir) : ‖pythUnit d‖ = 1 := by
  have hd : 0 < (d.1.1 : ℝ) ^ 2 + (d.1.2 : ℝ) ^ 2 := pythUnit_denom_pos d
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp [pythUnit]
  field_simp [hd.ne']
  ring

/-- Density of `pythUnit` on the unit circle `S¹`: for any `u : ℂ` with `‖u‖ = 1` and `ε > 0`,
there exists `d : PythDir` with `‖pythUnit d - u‖ < ε`. -/
theorem exists_pythUnit_near {u : ℂ} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : PythDir, ‖pythUnit d - u‖ < ε := by
  by_cases hneg1 : u = -1
  · refine ⟨⟨(0, 1), Or.inr one_ne_zero⟩, ?_⟩
    have h1 : pythUnit ⟨(0, 1), Or.inr one_ne_zero⟩ = -1 := by
      apply Complex.ext <;> simp [pythUnit]
    rw [h1, hneg1, sub_self, norm_zero]; exact hε
  · -- Stereographic parameter `t = u.im / (1 + u.re)` satisfies `(1 - t^2)/(1 + t^2) + i * 2t/(1 + t^2) = u`!
    have hre_gt : -1 < u.re := by
      have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sq] using this
      have hge : -1 ≤ u.re := by nlinarith
      refine lt_of_le_of_ne hge fun h => hneg1 ?_
      have him0 : u.im = 0 := by nlinarith
      exact Complex.ext h.symm (by simpa using him0)
    let t : ℝ := u.im / (1 + u.re)
    let σ : ℝ → ℂ := fun s => ⟨(1 - s ^ 2) / (1 + s ^ 2), (2 * s) / (1 + s ^ 2)⟩
    have hσ_t : σ t = u := by
      have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sq] using this
      have hden1 : 1 + u.re ≠ 0 := by linarith
      have hden2 : 1 + t ^ 2 ≠ 0 := by positivity
      have h2 : 1 + t ^ 2 = 2 / (1 + u.re) := by
        rw [eq_div_iff hden1]; dsimp only [t]; field_simp; linear_combination hsq
      apply Complex.ext
      · show (1 - t ^ 2) / (1 + t ^ 2) = u.re
        rw [div_eq_iff hden2, show (1 : ℝ) - t ^ 2 = 2 - (1 + t ^ 2) by ring, h2,
          mul_div_assoc', eq_div_iff hden1, sub_mul, div_mul_cancel₀ _ hden1]
        ring
      · show 2 * t / (1 + t ^ 2) = u.im
        rw [div_eq_iff hden2, h2]
        show 2 * (u.im / (1 + u.re)) = u.im * (2 / (1 + u.re))
        ring
    have hσ_cont : Continuous σ := by
      have h1 : Continuous fun s : ℝ => (1 - s ^ 2) / (1 + s ^ 2) :=
        (continuous_const.sub (continuous_pow 2)).div (continuous_const.add (continuous_pow 2)) fun s => by positivity
      have h2 : Continuous fun s : ℝ => (2 * s) / (1 + s ^ 2) :=
        (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)) fun s => by positivity
      have hσ_eq : σ = fun s => ((((1 - s ^ 2) / (1 + s ^ 2) : ℝ)) : ℂ) +
          ((((2 * s) / (1 + s ^ 2) : ℝ)) : ℂ) * Complex.I := by
        funext s; exact Complex.mk_eq_add_mul_I _ _
      rw [hσ_eq]
      exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hσ_cont.continuousAt ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    let p : ℤ := (r.den : ℤ)
    let q : ℤ := r.num
    have hp_ne : p ≠ 0 := Int.natCast_ne_zero.2 r.den_nz
    let d : PythDir := ⟨(p, q), Or.inl hp_ne⟩
    have hd_eq : pythUnit d = σ (r : ℝ) := by
      have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.2 hp_ne
      have hr_eq : (r : ℝ) = (q : ℝ) / (p : ℝ) := by
        rw [Rat.cast_def]; rfl
      have hden1 : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := (pythUnit_denom_pos d).ne'
      have hden2 : 1 + ((r : ℝ)) ^ 2 ≠ 0 := by positivity
      apply Complex.ext <;> dsimp [pythUnit, σ, d] <;> rw [hr_eq] <;> field_simp [hp', hden1, hden2] <;> ring
    refine ⟨d, ?_⟩
    rw [hd_eq, ← hσ_t, ← dist_eq_norm]
    exact hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)

/-- Rigid rotation around `D.center` sending `D.pole u := D.center + D.rad * u` to `D.northPole`. -/
def rotPole (D : SepDisk) (u : ℂ) : ℂ := D.center + (D.rad : ℂ) * u

def rotToNorth (D : SepDisk) (u : ℂ) (z : ℂ) : ℂ :=
  D.center + (Complex.I * u⁻¹) * (z - D.center)

def rotFromNorth (D : SepDisk) (u : ℂ) (w : ℂ) : ℂ :=
  D.center + (-Complex.I * u) * (w - D.center)

def rotCompactBase (D : SepDisk) (u : ℂ) : Set ℂ :=
  D.cball \ Metric.ball (rotPole D u) (D.δ : ℝ)

def rotMobiusDiskToH (D : SepDisk) (u : ℂ) (z : ℂ) : ℂ :=
  mobiusDiskToH D.center D.rad (rotToNorth D u z)

def rotMobiusHToDisk (D : SepDisk) (u : ℂ) (ζ : ℂ) : ℂ :=
  rotFromNorth D u (mobiusHToDisk D.center D.rad ζ)

theorem norm_rotToNorth_sub (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖rotToNorth D u z - D.center‖ = ‖z - D.center‖ := by
  simp [rotToNorth, norm_mul, hu]

theorem norm_rotFromNorth_sub (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    ‖rotFromNorth D u w - D.center‖ = ‖w - D.center‖ := by
  simp [rotFromNorth, norm_mul, hu]

theorem rotFromNorth_rotToNorth (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    rotFromNorth D u (rotToNorth D u z) = z := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotFromNorth, rotToNorth, add_sub_cancel_left]
  have h1 : (-Complex.I * u) * (Complex.I * u⁻¹) = 1 := by
    calc (-Complex.I * u) * (Complex.I * u⁻¹) = (-(Complex.I * Complex.I)) * (u * u⁻¹) := by ring
      _ = 1 * 1 := by rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hne]
      _ = 1 := one_mul 1
  rw [← mul_assoc, h1, one_mul, add_sub_cancel]

theorem rotToNorth_rotFromNorth (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    rotToNorth D u (rotFromNorth D u w) = w := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotToNorth, rotFromNorth, add_sub_cancel_left]
  have h1 : (Complex.I * u⁻¹) * (-Complex.I * u) = 1 := by
    calc (Complex.I * u⁻¹) * (-Complex.I * u) = (-(Complex.I * Complex.I)) * (u⁻¹ * u) := by ring
      _ = 1 * 1 := by rw [Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hne]
      _ = 1 := one_mul 1
  rw [← mul_assoc, h1, one_mul, add_sub_cancel]

theorem rotToNorth_pole (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) :
    rotToNorth D u (rotPole D u) = D.northPole := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotToNorth, rotPole, SepDisk.northPole, add_sub_cancel_left]
  congr 1
  calc Complex.I * u⁻¹ * ((D.rad : ℂ) * u) = (D.rad : ℂ) * Complex.I * (u⁻¹ * u) := by ring
    _ = (D.rad : ℂ) * Complex.I := by rw [inv_mul_cancel₀ hne, mul_one]

theorem rotMobiusDiskToH_im_pos {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ}
    (hz : z ∈ D.ball) : rotMobiusDiskToH D u z ∈ QuantumZipper.H := by
  apply mobiusDiskToH_im_pos hDv.1
  rw [Metric.mem_ball, dist_eq_norm, norm_rotToNorth_sub D hu]
  simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm] using hz

theorem rotMobiusHToDisk_mem_ball {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) : rotMobiusHToDisk D u ζ ∈ D.ball := by
  rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotMobiusHToDisk, norm_rotFromNorth_sub D hu]
  simpa [Metric.mem_ball, dist_eq_norm] using mobiusHToDisk_mem_ball hDv.1 hζ

theorem rotMobiusHToDisk_rotMobiusDiskToH {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hz : z ≠ rotPole D u) : rotMobiusHToDisk D u (rotMobiusDiskToH D u z) = z := by
  have hne : rotToNorth D u z ≠ D.northPole := fun h =>
    hz (by rw [← rotFromNorth_rotToNorth D hu z, h, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu])
  rw [rotMobiusHToDisk, rotMobiusDiskToH, mobiusHToDisk_mobiusDiskToH hDv.1 hne,
    rotFromNorth_rotToNorth D hu]

theorem rotMobiusDiskToH_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {ζ : ℂ} (hζ : ζ ≠ -Complex.I) : rotMobiusDiskToH D u (rotMobiusHToDisk D u ζ) = ζ := by
  rw [rotMobiusDiskToH, rotMobiusHToDisk, rotToNorth_rotFromNorth D hu,
    mobiusDiskToH_mobiusHToDisk hDv.1 hζ]

theorem isCompact_rotCompactBase (D : SepDisk) (u : ℂ) : IsCompact (rotCompactBase D u) :=
  (isCompact_closedBall _ _).diff Metric.isOpen_ball

theorem rotPole_notMem_rotCompactBase {D : SepDisk} (hDv : D.valid) (u : ℂ) :
    rotPole D u ∉ rotCompactBase D u :=
  fun h => h.2 (Metric.mem_ball_self hDv.2.1)

theorem continuousOn_rotMobiusDiskToH {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {S : Set ℂ} (hS : rotPole D u ∉ S) : ContinuousOn (rotMobiusDiskToH D u) S := by
  have hrot_c : Continuous (rotToNorth D u) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  refine (continuousOn_mobiusDiskToH hDv.1 ?_).comp hrot_c.continuousOn (mapsTo_image _ _)
  rintro ⟨z, hzS, hzeq⟩
  exact hS (by
    have h1 := congrArg (rotFromNorth D u) hzeq
    rw [rotFromNorth_rotToNorth D hu, show D.center + ((D.rad : ℝ) : ℂ) * Complex.I = D.northPole by
        rw [Complex.ofReal_ratCast]; rfl, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu] at h1
    rwa [← h1])

theorem differentiableOn_rotMobiusHToDisk (D : SepDisk) (u : ℂ) :
    DifferentiableOn ℂ (rotMobiusHToDisk D u) QuantumZipper.H := by
  have h1 : Differentiable ℂ (rotFromNorth D u) :=
    (differentiable_const _).add ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
  exact h1.differentiableOn.comp (differentiableOn_mobiusHToDisk D.center D.rad) (mapsTo_univ _ _)

/-! ### 10. Dyadic complex grid rounding (`gridPt`) for measurability of `f(z_ω)` -/

/-- Rounds `z` down to the dyadic lattice of mesh `2⁻ⁿ` in both coordinates. -/
def gridPt (n : ℕ) (z : ℂ) : ℂ :=
  ⟨(⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n, (⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n⟩

theorem gridPt_eq (n : ℕ) (z : ℂ) :
    gridPt n z = (((⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) +
      (((⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I :=
  Complex.mk_eq_add_mul_I _ _

theorem measurable_gridPt (n : ℕ) : Measurable (gridPt n) := by
  have hcast : Measurable fun k : ℤ => (k : ℝ) := measurable_from_top
  have hre : Measurable fun z : ℂ => (⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n :=
    (hcast.comp (Int.measurable_floor.comp (Complex.measurable_re.mul_const _))).div_const _
  have him : Measurable fun z : ℂ => (⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n :=
    (hcast.comp (Int.measurable_floor.comp (Complex.measurable_im.mul_const _))).div_const _
  rw [show gridPt n = fun z => (((⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) +
      (((⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I from funext (gridPt_eq n)]
  exact (Complex.measurable_ofReal.comp hre).add ((Complex.measurable_ofReal.comp him).mul_const _)

theorem countable_range_gridPt (n : ℕ) : (Set.range (gridPt n)).Countable := by
  let g : ℤ × ℤ → ℂ := fun p => ⟨(p.1 : ℝ) / (2 : ℝ) ^ n, (p.2 : ℝ) / (2 : ℝ) ^ n⟩
  refine (Set.countable_range g).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨(⌊z.re * (2 : ℝ) ^ n⌋, ⌊z.im * (2 : ℝ) ^ n⌋), rfl⟩

theorem abs_floor_div_sub_le (x : ℝ) {c : ℝ} (hc : 0 < c) : |(⌊x * c⌋ : ℝ) / c - x| ≤ 1 / c := by
  have h1 := Int.floor_le (x * c)
  have h2 := Int.lt_floor_add_one (x * c)
  have h3 : (⌊x * c⌋ : ℝ) / c - x = ((⌊x * c⌋ : ℝ) - x * c) / c := by
    rw [sub_div, mul_div_cancel_right₀ _ hc.ne']
  rw [h3, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hc.le

theorem tendsto_gridPt (z : ℂ) : Tendsto (fun n => gridPt n z) atTop (𝓝 z) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hcoord : ∀ x : ℝ, Tendsto (fun n : ℕ => (⌊x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 x) :=
    fun x => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => abs_floor_div_sub_le x (by positivity)) h0)
  have h := ((Complex.continuous_ofReal.tendsto _).comp (hcoord z.re)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hcoord z.im)).mul_const Complex.I)
  rw [Complex.re_add_im] at h
  exact h.congr fun n => (gridPt_eq n z).symm

/-! ### 1. Pointwise measurability of `ψ ω = (mapOut (B ω))⁻¹` on `H` -/

/-- Enumeration of a countable dense set of points in `QuantumZipper.H` (`ℚ × ℚ_{>0}`). -/
def denseHPtEquiv : ℕ ≃ ℚ × {q : ℚ // 0 < q} :=
  haveI : Infinite {q : ℚ // 0 < q} := (Set.Ioi_infinite (0 : ℚ)).to_subtype
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := ℚ × {q : ℚ // 0 < q}))

def denseHPt : ℕ → ℂ :=
  fun n => ((denseHPtEquiv n).1 : ℂ) + (((denseHPtEquiv n).2.1 : ℝ) : ℂ) * Complex.I

theorem denseHPt_mem_H (n : ℕ) : denseHPt n ∈ QuantumZipper.H := by
  change 0 < (denseHPt n).im
  simp only [denseHPt, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
    add_zero, zero_add]
  exact_mod_cast (denseHPtEquiv n).2.2

theorem dense_range_denseHPt : ∀ z ∈ QuantumZipper.H, ∀ ε > 0, ∃ n : ℕ, ‖denseHPt n - z‖ < ε := by
  intro z hz ε hε
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  have hpos_lo : max 0 (z.im - ε / 2) < z.im := max_lt hz (by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn hpos_lo
  have hq₂_pos : (0 : ℚ) < q₂ := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hq₂a
  let p : ℚ × {q : ℚ // 0 < q} := (q₁, ⟨q₂, hq₂_pos⟩)
  let n : ℕ := denseHPtEquiv.symm p
  refine ⟨n, ?_⟩
  have hpt : denseHPt n = (q₁ : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I := by
    simp [denseHPt, n, p]
  rw [hpt]
  have hsub : ((q₁ : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I) - z =
      (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsub]
  calc ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := by
        have h1 : |(q₁ : ℝ) - z.re| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        have h2 : |(q₂ : ℝ) - z.im| < ε / 2 := abs_lt.2 ⟨by linarith [le_max_right 0 (z.im - ε / 2)], by linarith⟩
        linarith
    _ = ε := by ring

/-! ### Dyadic-cover characterization and measurability of `IsPreconnected (K ∪ lowerHalf)` -/

theorem isPreconnected_union_lowerHalf_iff_dyadicCover {K : Set ℂ} (hK : IsCompact K) :
    IsPreconnected (K ∪ Restart.lowerHalf) ↔
      ∀ n : ℕ, IsPreconnected (Restart.dyadicCover n K ∪ Restart.lowerHalf) := by
  constructor
  · intro hpre n
    -- Every square in `dyadicIdx n K` is convex (hence preconnected) and intersects `K ⊆ K ∪ lowerHalf`.
    have heq : Restart.dyadicCover n K ∪ Restart.lowerHalf =
        (K ∪ Restart.lowerHalf) ∪ ⋃ k ∈ Restart.dyadicIdx n K, Restart.dyadicSquare n k := by
      ext z
      simp only [mem_union, Restart.dyadicCover, mem_iUnion]
      constructor
      · rintro (⟨k, hk, hzk⟩ | hz)
        · exact Or.inr ⟨k, hk, hzk⟩
        · exact Or.inl (Or.inr hz)
      · rintro ((hzK | hzL) | ⟨k, hk, hzk⟩)
        · left
          exact mem_iUnion₂.1 (Restart.subset_dyadicCover n hzK)
        · exact Or.inr hzL
        · exact Or.inl ⟨k, hk, hzk⟩
    rw [heq]
    -- Union of a preconnected base `B` with a family of preconnected sets each meeting `B` is preconnected.
    intro U V hUo hVo hsub hU hV
    by_cases hBU : ((K ∪ Restart.lowerHalf) ∩ U).Nonempty
    · by_cases hBV : ((K ∪ Restart.lowerHalf) ∩ V).Nonempty
      · obtain ⟨z, hzB, hzU, hzV⟩ := hpre U V hUo hVo (subset_union_left.trans hsub) hBU hBV
        exact ⟨z, Or.inl hzB, hzU, hzV⟩
      · -- `K ∪ lowerHalf ⊆ U`: any `z ∈ V` lies in some dyadic square `Q` meeting `K ⊆ U`, so `Q ∩ U ∩ V ≠ ∅`!
        obtain ⟨z, hzS, hzV⟩ := hV
        rcases hzS with hzB | hzQ
        · exact (hBV ⟨z, hzB, hzV⟩).elim
        · simp only [mem_iUnion] at hzQ
          obtain ⟨k, hk, hzk⟩ := hzQ
          obtain ⟨w, hwQ, hwK⟩ := id hk
          have hwU : w ∈ U := by
            rcases hsub (Or.inl (Or.inl hwK)) with hwU | hwV
            · exact hwU
            · exact (hBV ⟨w, Or.inl hwK, hwV⟩).elim
          have hQ_conn : IsPreconnected (Restart.dyadicSquare n k) :=
            (Restart.convex_dyadicSquare n k).isPreconnected
          obtain ⟨y, hyQ, hyU, hyV⟩ := hQ_conn U V hUo hVo
            ((subset_biUnion_of_mem hk).trans subset_union_right |>.trans hsub)
            ⟨w, hwQ, hwU⟩ ⟨z, hzk, hzV⟩
          exact ⟨y, Or.inr (mem_biUnion hk hyQ), hyU, hyV⟩
    · -- `K ∪ lowerHalf ⊆ V`: symmetric!
      obtain ⟨z, hzS, hzU⟩ := hU
      rcases hzS with hzB | hzQ
      · exact (hBU ⟨z, hzB, hzU⟩).elim
      · simp only [mem_iUnion] at hzQ
        obtain ⟨k, hk, hzk⟩ := hzQ
        obtain ⟨w, hwQ, hwK⟩ := id hk
        have hwV : w ∈ V := by
          rcases hsub (Or.inl (Or.inl hwK)) with hwU | hwV
          · exact (hBU ⟨w, Or.inl hwK, hwU⟩).elim
          · exact hwV
        have hQ_conn : IsPreconnected (Restart.dyadicSquare n k) :=
          (Restart.convex_dyadicSquare n k).isPreconnected
        obtain ⟨y, hyQ, hyU, hyV⟩ := hQ_conn U V hUo hVo
          ((subset_biUnion_of_mem hk).trans subset_union_right |>.trans hsub)
          ⟨z, hzk, hzU⟩ ⟨w, hwQ, hwV⟩
        exact ⟨y, Or.inr (mem_biUnion hk hyQ), hyU, hyV⟩
  · -- Converse: if `K ∪ lowerHalf` separates into `U, V`, then for large `n` `dyadicCover n K ⊆ U ∪ V`
    -- (since `dyadicCover n K ⊆ Metric.thickening (√2 / 2^n) K` and `U ∪ V` is an open neighborhood of compact `K`),
    -- contradicting preconnectedness of `dyadicCover n K ∪ lowerHalf`!
    intro hall U V hUo hVo hsub ⟨z₁, hz₁, hz₁U⟩ ⟨z₂, hz₂, hz₂V⟩
    by_contra hdisj
    -- Note `U ∪ V` is open and contains compact `K`; hence `∃ ε > 0, Metric.thickening ε K ⊆ U ∪ V`!
    have hK_sub : K ⊆ U ∪ V := subset_union_left.trans hsub
    have hex_ε : ∃ ε > 0, Metric.thickening ε K ⊆ U ∪ V := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, one_pos, by simp⟩
      · have hcl : IsClosed (U ∪ V)ᶜ := (hUo.union hVo).isClosed_compl
        obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open (hUo.union hVo) hK_sub
        exact ⟨ε, hε, hth⟩
    obtain ⟨ε, hε, hth⟩ := hex_ε
    -- Pick `n` so the diameter `√2 / 2^n` of a level-`n` dyadic square is `< ε`.
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcov_sub : Restart.dyadicCover n K ⊆ U ∪ V := by
      intro z hz
      apply hth
      rw [Metric.mem_thickening_iff]
      simp only [Restart.dyadicCover, mem_iUnion] at hz
      obtain ⟨k, hk, hzk⟩ := hz
      obtain ⟨w, hwQ, hwK⟩ := id hk
      refine ⟨w, hwK, ?_⟩
      have hdiam : dist z w ≤ 2 / (2 : ℝ) ^ n := by
        rw [dist_eq_norm]; exact Restart.norm_sub_le_of_mem_dyadicSquare hzk hwQ
      have hpow_eq : (2 : ℝ) / (2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      calc dist z w ≤ 2 * (1 / 2 : ℝ) ^ n := hpow_eq ▸ hdiam
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hn two_pos
        _ = ε := by ring
    have hsub_n : Restart.dyadicCover n K ∪ Restart.lowerHalf ⊆ U ∪ V :=
      union_subset hcov_sub (subset_union_right.trans hsub)
    have hz₁_n : z₁ ∈ Restart.dyadicCover n K ∪ Restart.lowerHalf :=
      hz₁.elim (fun h => Or.inl (Restart.subset_dyadicCover n h)) Or.inr
    have hz₂_n : z₂ ∈ Restart.dyadicCover n K ∪ Restart.lowerHalf :=
      hz₂.elim (fun h => Or.inl (Restart.subset_dyadicCover n h)) Or.inr
    -- Also `U ∩ V` must stay disjoint from `dyadicCover n K ∪ lowerHalf`? Wait: we only know `(K ∪ lowerHalf) ∩ (U ∩ V) = ∅`!
    -- Refine `U' := U \ closure V'`? Better: since `K ∩ (U ∩ V) = ∅` and `K = (K ∩ U) ∪ (K ∩ V)`, `K ∩ U` and `K ∩ V`
    -- are disjoint COMPACT sets, and `(K ∪ lowerHalf) ∩ U` and `(K ∪ lowerHalf) ∩ V` are disjoint CLOSED sets!
    -- Wait: `U' := U \ (K ∩ V)` and `V' := V \ (K ∩ U)` — even cleaner: use `hdisj` directly with `U₁, V₁` disjoint open sets!
    -- Wait: `U` and `V` might intersect OFF `K ∪ lowerHalf`! Let's separate the two closed disjoint pieces
    -- `A := (K ∪ lowerHalf) \ V` and `B := (K ∪ lowerHalf) \ U` in the normal metric space `ℂ`!
    have hA_cl : IsClosed ((K ∪ Restart.lowerHalf) \ V) :=
      (hK.isClosed.union (isClosed_le Complex.continuous_im continuous_const : IsClosed Restart.lowerHalf)).sdiff hVo
    have hB_cl : IsClosed ((K ∪ Restart.lowerHalf) \ U) :=
      (hK.isClosed.union (isClosed_le Complex.continuous_im continuous_const : IsClosed Restart.lowerHalf)).sdiff hUo
    have hAB_disj : Disjoint ((K ∪ Restart.lowerHalf) \ V) ((K ∪ Restart.lowerHalf) \ U) := by
      rw [Set.disjoint_left]
      intro z hzA hzB
      rcases hsub hzA.1 with hU | hV
      · exact hzB.2 hU
      · exact hzA.2 hV
    obtain ⟨U', V', hU'o, hV'o, hAU', hBV', hU'V'⟩ := normal_separation hA_cl hB_cl hAB_disj
    have hsub' : K ∪ Restart.lowerHalf ⊆ U' ∪ V' := fun z hz => by
      by_cases hV' : z ∈ V
      · by_cases hU' : z ∈ U
        · exact (hdisj ⟨z, hz, hU', hV'⟩).elim
        · exact Or.inr (hBV' ⟨hz, hU'⟩)
      · exact Or.inl (hAU' ⟨hz, hV'⟩)
    have hK_sub' : K ⊆ U' ∪ V' := subset_union_left.trans hsub'
    obtain ⟨ε', hε', hth'⟩ := hK.exists_thickening_subset_open (hU'o.union hV'o) hK_sub'
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε' / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcov_sub' : Restart.dyadicCover m K ⊆ U' ∪ V' := fun z hz => by
      apply hth'
      rw [Metric.mem_thickening_iff]
      simp only [Restart.dyadicCover, mem_iUnion] at hz
      obtain ⟨k, hk, hzk⟩ := hz
      obtain ⟨w, hwQ, hwK⟩ := id hk
      refine ⟨w, hwK, ?_⟩
      have hdiam : dist z w ≤ 2 / (2 : ℝ) ^ m := by
        rw [dist_eq_norm]; exact Restart.norm_sub_le_of_mem_dyadicSquare hzk hwQ
      have hpow_eq : (2 : ℝ) / (2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      calc dist z w ≤ 2 * (1 / 2 : ℝ) ^ m := hpow_eq ▸ hdiam
        _ < 2 * (ε' / 2) := mul_lt_mul_of_pos_left hm two_pos
        _ = ε' := by ring
    have hz₁_m : z₁ ∈ Restart.dyadicCover m K ∪ Restart.lowerHalf :=
      hz₁.elim (fun h => Or.inl (Restart.subset_dyadicCover m h)) Or.inr
    have hz₂_m : z₂ ∈ Restart.dyadicCover m K ∪ Restart.lowerHalf :=
      hz₂.elim (fun h => Or.inl (Restart.subset_dyadicCover m h)) Or.inr
    have hz₁_U' : z₁ ∈ U' := hAU' ⟨hz₁, fun hz₁V => hdisj ⟨z₁, hz₁, hz₁U, hz₁V⟩⟩
    have hz₂_V' : z₂ ∈ V' := hBV' ⟨hz₂, fun hz₂U => hdisj ⟨z₂, hz₂, hz₂U, hz₂V⟩⟩
    obtain ⟨y, -, hyU', hyV'⟩ := hall m U' V' hU'o hV'o
      (union_subset hcov_sub' (subset_union_right.trans hsub')) ⟨z₁, hz₁_m, hz₁_U'⟩ ⟨z₂, hz₂_m, hz₂_V'⟩
    exact Set.disjoint_left.1 hU'V' hyU' hyV'

/-- For any dyadic-hit measurable compact family `K : Ω → Set ℂ`, the preconnectedness event
`{ω | IsPreconnected (K ω ∪ lowerHalf)}` is strictly measurable! -/
theorem measurableSet_isPreconnected_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → Set ℂ} (hK : Restart.IsDyadicHitMeasurable K) (hKc : ∀ ω, IsCompact (K ω)) :
    MeasurableSet {ω | IsPreconnected (K ω ∪ Restart.lowerHalf)} := by
  have heq : {ω | IsPreconnected (K ω ∪ Restart.lowerHalf)} =
      ⋂ n : ℕ, {ω | IsPreconnected (Restart.coverOf n (Restart.dyadicIdx n (K ω)) ∪ Restart.lowerHalf)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, ← Restart.dyadicCover_eq_coverOf]
    exact isPreconnected_union_lowerHalf_iff_dyadicCover (hKc ω)
  rw [heq]
  exact MeasurableSet.iInter fun n =>
    Restart.measurableSet_comp_dyadicIdx hK (fun ω => (hKc ω).isBounded) n
      fun S => IsPreconnected (Restart.coverOf n S ∪ Restart.lowerHalf)

end IGBlueprint.Lib.N27_4
