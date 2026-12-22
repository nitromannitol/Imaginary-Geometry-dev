import IGBlueprint.Lib.ExtBeffaraTilt
import QuantumZipper.Proofs.RS.TailBounds
import QuantumZipper.Proofs.RS.TraceGrid
import InteractingSLE.SLE8.Counting
import QuantumZipper.Proofs.Zipper.B2Driver

/-!
# One-time moments of the inverse Loewner maps on the good event

`orb W t y s = f̂^{(t-s)}_s(iy)` is the backward orbit of the tip, `Good` the event that it keeps a
good angle at all times `s ≤ t`, and `dens` the weight `|f̂_t'(iy)|^a` on the good event. The moments
of `dens` are of the exact order `y^ζ`, and a singular weight at small times is integrable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- The backward orbit of the tip from time `t`. -/
def orb (W : ℝ → ℝ) (y t s : ℝ) : ℂ := fwdMapInv (shiftDrive W (t - s)) s (y * Complex.I)

/-- The good event at time `t`. -/
def Good (Λ δ : ℝ) (W : ℝ → ℝ) (y t : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) t, ‖orb W y t s‖ < Λ * (orb W y t s).im ^ (1 - δ)

open Classical in
/-- The weight at time `t`. -/
def dens (Λ δ a : ℝ) (W : ℝ → ℝ) (y t : ℝ) : ℝ≥0∞ :=
  if Good Λ δ W y t then ENNReal.ofReal (‖deriv (fwdMapInv W t) (y * Complex.I)‖ ^ a) else 0

theorem mulI_mem {y : ℝ} (hy : 0 < y) : (y : ℂ) * Complex.I ∈ H := by
  show 0 < ((y : ℂ) * Complex.I).im
  simpa using hy

theorem orb_eq {W : ℝ → ℝ} (hW : Continuous W) {y t s : ℝ} (hy : 0 < y) (hs : 0 ≤ s) :
    orb W y t s = revMap (SLE8.revDriver W t) s (y * Complex.I) := by
  unfold orb
  rw [fwdMapInv_eq_revMap_timeRev _ (continuous_shiftDrive hW _) (shiftDrive_zero W _) hs
    (mulI_mem hy), SLE8.shiftDrive_timeRev_eq_revDriver]

theorem good_iff {W : ℝ → ℝ} (hW : Continuous W) {Λ δ y t : ℝ} (hy : 0 < y) :
    Good Λ δ W y t ↔ GoodRev Λ δ (SLE8.revDriver W t) t (y * Complex.I) := by
  unfold Good GoodRev
  refine forall₂_congr fun s hs => ?_
  rw [orb_eq hW hy hs.1]

/-- **Growth of the height on the good event.** -/
theorem GoodRev.im_ge {Λ δ : ℝ} (hΛ : 0 < Λ) (hδ : δ < 1) {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    {z : ℂ} (hz : z ∈ H) (h : GoodRev Λ δ V T z) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (4 - 4 * δ) / Λ ^ 2 * s ≤ (revMap V s z).im ^ (2 - 2 * δ) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  set Y : ℝ → ℝ := fun s => (revMap V s z).im with hY
  have hYpos : ∀ r, 0 ≤ r → 0 < Y r := fun r hr => TwoPoint.im_revMap_pos hV hz hr
  have hder : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt Y
      (2 * Y r / ‖revMap V r z‖ ^ 2) (Icc 0 T) r := by
    intro r hr
    have h1 := SLE8.hasDerivWithinAt_revFlow hV hz hT hr
    have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r h1)
    have e : (⇑Complex.imCLM ∘ fun r => SLE8.revFlow V r z) = Y := by
      funext q; simp [SLE8.im_revFlow, hY]
    rw [e] at h2
    refine h2.congr_deriv ?_
    rw [← SLE8.revMap_eq_revFlow_sub]
    simp only [Complex.imCLM_apply]
    rw [Complex.div_im, ← Complex.sq_norm]
    simp [hY, neg_div]
  set p := 2 - 2 * δ with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  set c := (4 - 4 * δ) / Λ ^ 2 with hc
  have hder2 : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => c * r - Y r ^ p)
      (c * 1 - 2 * Y r / ‖revMap V r z‖ ^ 2 * p * Y r ^ (p - 1)) (Icc 0 T) r := fun r hr =>
    ((hasDerivWithinAt_id r _).const_mul c).sub
      ((hder r hr).rpow_const (Or.inl (hYpos r hr.1).ne'))
  have hanti := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hder2 fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr
    have hy := hYpos r hr'.1
    have hn : 0 < ‖revMap V r z‖ := hy.trans_le (Complex.im_le_norm _)
    have h1 := h r hr'
    have h2 : ‖revMap V r z‖ ^ 2 ≤ Λ ^ 2 * Y r ^ p := by
      have h3 : ‖revMap V r z‖ ^ 2 ≤ (Λ * Y r ^ (1 - δ)) ^ 2 := by gcongr
      refine h3.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (Y r ^ (1 - δ)) 2, ← Real.rpow_mul hy.le]
      congr 2; rw [hp]; push_cast; ring
    have hYp : 0 < Y r ^ p := Real.rpow_pos_of_pos hy _
    have e : 2 * Y r / ‖revMap V r z‖ ^ 2 * p * Y r ^ (p - 1) =
        2 * p * Y r ^ p / ‖revMap V r z‖ ^ 2 := by
      rw [Real.rpow_sub_one hy.ne']; field_simp
    rw [e, sub_nonpos, mul_one, hc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (0 : ℝ) ≤ 2 * p := by positivity
    calc (4 - 4 * δ) * ‖revMap V r z‖ ^ 2 = 2 * p * ‖revMap V r z‖ ^ 2 := by rw [hp]; ring
      _ ≤ 2 * p * (Λ ^ 2 * Y r ^ p) := mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
  have h0 := hanti ⟨le_rfl, hT⟩ hs hs.1
  have h1 : 0 ≤ Y 0 ^ p := Real.rpow_nonneg (hYpos 0 le_rfl).le _
  simp only [mul_zero, zero_sub] at h0
  linarith

section Moments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- On `[0, t]` the driver of the reversed Brownian motion is the reversed driver. -/
theorem drive_revBM_eqOn (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) {t s : ℝ} (hs : s ∈ Icc 0 t) :
    drive κ (revBM B t.toNNReal) ω s = SLE8.revDriver (drive κ B ω) t s := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  rw [B2.drive_revBM_eq B ht ω hs]
  rfl

theorem good_iff_revBM (hBc : ∀ ω, Continuous (B · ω)) (κ : ℝ) {Λ δ y t : ℝ} (hy : 0 < y) (ω : Ω) :
    Good Λ δ (drive κ B ω) y t ↔
      GoodRev Λ δ (drive κ (revBM B t.toNNReal) ω) t (y * Complex.I) := by
  rw [good_iff (continuous_drive_path (hBc ω)) hy]
  unfold GoodRev
  refine forall₂_congr fun s hs => ?_
  rw [ReverseFlow.revMap_congr_drive _ (fun r hr =>
    drive_revBM_eqOn κ B ω ⟨hr.1, hr.2.trans hs.2⟩)]

/-- The constants of the moment estimates. -/
structure Par (κ r δ Λ : ℝ) : Prop where
  hκ : 0 < κ
  hκ8 : κ < 8
  hr0 : 0 < r
  hr : r < 1 / 2
  hδ0 : 0 < δ
  hδ1 : δ < 1
  hq : rsLam κ r + rsZeta κ r < 2 - 2 * δ
  hΛ : 1 ≤ Λ
  mass : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsPreBrownianReal B P → (∀ ω, Continuous (B · ω)) → (∀ t, Measurable (B t)) →
        (∀ ω, B 0 ω = 0) → ∀ T : ℝ≥0, (T : ℝ) ≤ 2 → ∀ y : ℝ, 0 < y → y ≤ 1 →
        ENNReal.ofReal (y ^ rsZeta κ r / 2) ≤
          ∫⁻ ω, {ω | GoodRev Λ δ (drive κ B ω) T (y * Complex.I)}.indicator
            (fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B (y * Complex.I) T ω))) ω ∂P

theorem exists_par {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ δ Λ : ℝ, Par κ r δ Λ := by
  obtain ⟨δ, Λ, h1, h2, h3, h4, h5⟩ := exists_params hκ hκ8 hr0 hr
  exact ⟨δ, Λ, hκ, hκ8, hr0, hr, h1, h2, h3, h4, h5⟩

/-- The reversed Brownian motion is a good version. -/
theorem revBM_good (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) (τ : ℝ≥0) :
    IsBrownianReal (revBM B τ) P ∧ (∀ ω, Continuous (revBM B τ · ω)) ∧
      (∀ t, Measurable (revBM B τ t)) ∧ ∀ ω, revBM B τ 0 ω = 0 := by
  have hc : ∀ ω, Continuous (revBM B τ · ω) := fun ω => SLE8.continuous_revBM hBc τ ω
  exact ⟨isBrownianReal_revBM hB.toIsPreBrownianReal hBc τ, hc, fun t => SLE8.measurable_revBM hBm τ t,
    fun ω => SLE8.revBM_zero τ ω⟩

variable {κ r δ Λ : ℝ}

/-- **Upper moment** with the singular weight. -/
theorem Par.upper (hp : Par κ r δ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) → ∀ y t : ℝ, 0 < y → 0 < t →
      ∫⁻ ω, dens Λ δ (rsLam κ r) (drive κ B ω) y t *
          ENNReal.ofReal ((fwdMapInv (drive κ B ω) t (y * Complex.I)).im ^ (-rsLam κ r)) ∂P ≤
        ENNReal.ofReal (C * y ^ rsZeta κ r *
          t ^ (-((rsLam κ r + rsZeta κ r) / (2 - 2 * δ)))) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hp.hΛ
  have hδ1 := hp.hδ1
  set q := rsLam κ r + rsZeta κ r with hq
  have hq0 : 0 < q := add_pos (lam_pos hp.hκ hp.hκ8 hp.hr0 hp.hr)
    (zeta_pos hp.hκ hp.hκ8 hp.hr0 hp.hr)
  set p := 2 - 2 * δ with hpd
  have hp0 : 0 < p := by rw [hpd]; linarith
  set c := (4 - 4 * δ) / Λ ^ 2 with hc
  have hc0 : 0 < c := div_pos (by linarith) (by positivity)
  refine ⟨c ^ (-(q / p)), Real.rpow_pos_of_pos hc0 _, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 y t hy ht
  set β := revBM B t.toNNReal with hβ
  obtain ⟨hβB, hβc, -, -⟩ := revBM_good hB hBc hBm t.toNNReal
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hbd := rs_martingale_bound hβB hp.hκ hp.hr0.le ht.le hz
  set K := c ^ (-(q / p)) * t ^ (-(q / p)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ ω, dens Λ δ (rsLam κ r) (drive κ B ω) y t *
      ENNReal.ofReal ((fwdMapInv (drive κ B ω) t (y * Complex.I)).im ^ (-rsLam κ r)) ≤
      ENNReal.ofReal K * ENNReal.ofReal
        (‖deriv (revMap (drive κ β ω) t) (y * Complex.I)‖ ^ rsLam κ r
        * (revMap (drive κ β ω) t (y * Complex.I)).im ^ rsZeta κ r
        * ((revMap (drive κ β ω) t (y * Complex.I)).im /
          ‖revMap (drive κ β ω) t (y * Complex.I)‖) ^ (-2 * r)) := by
    intro ω
    unfold dens
    split_ifs with hG
    swap
    · rw [zero_mul]; exact zero_le
    rw [good_iff_revBM hBc κ hy ω] at hG
    rw [fwdMapInv_drive_eq_revMap_revBM κ B ht.le (hBc ω) (hB0 ω) hz,
      deriv_fwdMapInv_eq_deriv_revMap_revBM κ ht.le (hBc ω) (hB0 ω) hz]
    have hV : Continuous (drive κ β ω) := continuous_drive_path (hβc ω)
    have hge := hG.im_ge hΛ0 hδ1 hV hz (s := t) ⟨ht.le, le_rfl⟩
    set u := revMap (drive κ β ω) t (y * Complex.I) with hu
    set D := ‖deriv (revMap (drive κ β ω) t) (y * Complex.I)‖ with hD
    have hu0 : 0 < u.im := TwoPoint.im_revMap_pos hV hz ht.le
    have hD0 : 0 ≤ D ^ rsLam κ r := Real.rpow_nonneg (norm_nonneg _) _
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : u.im ^ (-q) ≤ K := by
      rw [hK, ← Real.mul_rpow hc0.le ht.le]
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hge
        (show -(q / p) ≤ 0 by rw [neg_nonpos]; positivity)
      refine le_of_eq_of_le ?_ h2
      rw [← Real.rpow_mul hu0.le, mul_neg, mul_div_cancel₀ _ hp0.ne']
    have h2 : 1 ≤ (u.im / ‖u‖) ^ (-2 * r) := by
      have hn : 0 < ‖u‖ := hu0.trans_le (Complex.im_le_norm _)
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hu0 hn)
        ((div_le_one hn).2 (Complex.im_le_norm _)) (by linarith [hp.hr0])
    have h3 : u.im ^ (-rsLam κ r) = u.im ^ (-q) * u.im ^ rsZeta κ r := by
      rw [← Real.rpow_add hu0]; congr 1; rw [hq]; ring
    have h4 : 0 ≤ D ^ rsLam κ r * u.im ^ rsZeta κ r := mul_nonneg hD0 (Real.rpow_nonneg hu0.le _)
    calc D ^ rsLam κ r * u.im ^ (-rsLam κ r) = u.im ^ (-q) * (D ^ rsLam κ r * u.im ^ rsZeta κ r) := by
          rw [h3]; ring
      _ ≤ K * (D ^ rsLam κ r * u.im ^ rsZeta κ r * (u.im / ‖u‖) ^ (-2 * r)) :=
          mul_le_mul h1 (le_mul_of_one_le_right h4 h2) h4 hK0
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hbd _).trans ?_
  rw [← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hn : ‖(y : ℂ) * Complex.I‖ = y := by simp [abs_of_pos hy]
  have hi : ((y : ℂ) * Complex.I).im = y := by simp
  rw [hn, hi, div_self hy.ne', Real.one_rpow, hK]
  ring

/-- **Upper moment at macroscopic times.** -/
theorem Par.upper' (hp : Par κ r δ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) → ∀ y t : ℝ, 0 < y → y ≤ 1 → t ∈ Icc (1 : ℝ) 2 →
      ∫⁻ ω, dens Λ δ (rsLam κ r) (drive κ B ω) y t ∂P ≤ ENNReal.ofReal (C * y ^ rsZeta κ r) := by
  obtain ⟨C, hC, h⟩ := hp.upper
  have ha := lam_pos hp.hκ hp.hκ8 hp.hr0 hp.hr
  refine ⟨3 ^ rsLam κ r * C, by positivity, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 y t hy hy1 ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hpt : ∀ ω, dens Λ δ (rsLam κ r) (drive κ B ω) y t ≤ ENNReal.ofReal (3 ^ rsLam κ r) *
      (dens Λ δ (rsLam κ r) (drive κ B ω) y t *
        ENNReal.ofReal ((fwdMapInv (drive κ B ω) t (y * Complex.I)).im ^ (-rsLam κ r))) := by
    intro ω
    have hW := continuous_drive_path (κ := κ) (hBc ω)
    have hW0 : drive κ B ω 0 = 0 := drive_zero (hB0 ω)
    rw [mul_left_comm]
    refine le_mul_of_one_le_right zero_le ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    set Y := (fwdMapInv (drive κ B ω) t (y * Complex.I)).im with hY
    have hY0 : 0 < Y := fwdMapInv_mem_H hW hW0 ht0.le hz
    have hY3 : Y ≤ 3 := by
      rw [hY, fwdMapInv_eq_revMap_timeRev _ hW hW0 ht0.le hz]
      refine (SLE8.im_revMap_mem_Icc (by fun_prop) hz ht0.le).2.trans ?_
      rw [Real.sqrt_le_left (by norm_num)]
      have hi : ((y : ℂ) * Complex.I).im = y := by simp
      rw [hi]; nlinarith [ht.2]
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY0 _)]
    exact Real.rpow_le_rpow hY0.le hY3 ha.le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h hB hBc hBm hB0 y t hy ht0) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq0 : 0 ≤ (rsLam κ r + rsZeta κ r) / (2 - 2 * δ) :=
    div_nonneg (add_pos ha (zeta_pos hp.hκ hp.hκ8 hp.hr0 hp.hr)).le (by linarith [hp.hδ1])
  have h1 : t ^ (-((rsLam κ r + rsZeta κ r) / (2 - 2 * δ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht.1 (by linarith)
  have h2 : 0 ≤ 3 ^ rsLam κ r * (C * y ^ rsZeta κ r) := by positivity
  calc _ = 3 ^ rsLam κ r * (C * y ^ rsZeta κ r) *
        t ^ (-((rsLam κ r + rsZeta κ r) / (2 - 2 * δ))) := by ring
    _ ≤ 3 ^ rsLam κ r * (C * y ^ rsZeta κ r) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- **Lower moment at macroscopic times.** -/
theorem Par.lower (hp : Par κ r δ Λ) : ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) → ∀ y t : ℝ, 0 < y → y ≤ 1 → t ∈ Icc (1 : ℝ) 2 →
      ENNReal.ofReal (c * y ^ rsZeta κ r) ≤
        ∫⁻ ω, dens Λ δ (rsLam κ r) (drive κ B ω) y t ∂P := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hp.hΛ
  have hδ1 := hp.hδ1
  have hζ := zeta_pos hp.hκ hp.hκ8 hp.hr0 hp.hr
  set p := 2 - 2 * δ with hpd
  have hp0 : 0 < p := by rw [hpd]; linarith
  set c := (4 - 4 * δ) / Λ ^ 2 with hc
  have hc0 : 0 < c := div_pos (by linarith) (by positivity)
  set c₀ := c ^ (1 / p) with hc₀
  have hc₀0 : 0 < c₀ := Real.rpow_pos_of_pos hc0 _
  set K := 3 ^ rsZeta κ r * (Λ * c₀ ^ (-δ)) ^ (2 * r) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(2 * K)⁻¹, by positivity, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 y t hy hy1 ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  set β := revBM B t.toNNReal with hβ
  obtain ⟨hβB, hβc, hβm, hβ0⟩ := revBM_good hB hBc hBm t.toNNReal
  have htt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have hmass := hp.mass P β hβB.toIsPreBrownianReal hβc hβm hβ0 t.toNNReal
    (by rw [htt]; exact ht.2) y hy hy1
  have hpt : ∀ ω, {ω | GoodRev Λ δ (drive κ β ω) t.toNNReal (y * Complex.I)}.indicator
      (fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ β (y * Complex.I) t.toNNReal ω))) ω ≤
      ENNReal.ofReal K * dens Λ δ (rsLam κ r) (drive κ B ω) y t := by
    intro ω
    by_cases hG : GoodRev Λ δ (drive κ β ω) t (y * Complex.I)
    swap
    · rw [indicator_of_notMem (by simpa only [mem_ofPred_eq, htt] using hG)]; exact zero_le
    rw [indicator_of_mem (by simpa only [mem_ofPred_eq, htt] using hG)]
    unfold dens
    rw [if_pos ((good_iff_revBM hBc κ hy ω).2 hG),
      deriv_fwdMapInv_eq_deriv_revMap_revBM κ ht0.le (hBc ω) (hB0 ω) hz]
    have hV : Continuous (drive κ β ω) := continuous_drive_path (hβc ω)
    have hge := hG.im_ge hΛ0 hδ1 hV hz (s := t) ⟨ht0.le, le_rfl⟩
    have hgood := hG t ⟨ht0.le, le_rfl⟩
    have h0 := rsTest_revMap hV κ r ht0.le hz
    simp only [rsProc, htt]
    rw [h0, ← ENNReal.ofReal_mul hK0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    set u := revMap (drive κ β ω) t (y * Complex.I) with hu
    set D := ‖deriv (revMap (drive κ β ω) t) (y * Complex.I)‖ with hD
    have hu0 : 0 < u.im := TwoPoint.im_revMap_pos hV hz ht0.le
    have hn : 0 < ‖u‖ := hu0.trans_le (Complex.im_le_norm _)
    have hD0 : 0 ≤ D ^ rsLam κ r := Real.rpow_nonneg (norm_nonneg _) _
    have hu3 : u.im ≤ 3 := by
      refine (SLE8.im_revMap_mem_Icc hV hz ht0.le).2.trans ?_
      rw [Real.sqrt_le_left (by norm_num)]
      have hi : ((y : ℂ) * Complex.I).im = y := by simp
      rw [hi]; nlinarith [ht.2]
    have hu1 : c₀ ≤ u.im := by
      have h1 : c ≤ u.im ^ p := le_trans (by nlinarith [ht.1]) hge
      have h2 := Real.rpow_le_rpow hc0.le h1 (show 0 ≤ 1 / p by positivity)
      rw [← Real.rpow_mul hu0.le] at h2
      rwa [mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
    have hratio : (u.im / ‖u‖) ^ (-2 * r) ≤ (Λ * c₀ ^ (-δ)) ^ (2 * r) := by
      rw [show -2 * r = -(2 * r) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith [hp.hr0])
      rw [div_le_iff₀ hu0]
      calc ‖u‖ ≤ Λ * u.im ^ (1 - δ) := hgood.le
        _ = Λ * u.im ^ (-δ) * u.im := by
            rw [show (1 - δ) = -δ + 1 by ring, Real.rpow_add_one hu0.ne']; ring
        _ ≤ Λ * c₀ ^ (-δ) * u.im := by
            have := Real.rpow_le_rpow_of_nonpos hc₀0 hu1 (by linarith [hp.hδ0] : -δ ≤ 0)
            gcongr
    calc D ^ rsLam κ r * u.im ^ rsZeta κ r * (u.im / ‖u‖) ^ (-2 * r)
        ≤ D ^ rsLam κ r * 3 ^ rsZeta κ r * (Λ * c₀ ^ (-δ)) ^ (2 * r) := by
          have h1 : u.im ^ rsZeta κ r ≤ 3 ^ rsZeta κ r := Real.rpow_le_rpow hu0.le hu3 hζ.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hD0) hratio
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = K * D ^ rsLam κ r := by rw [hK]; ring
  have h1 := hmass.trans (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have h2 : ENNReal.ofReal (y ^ rsZeta κ r / 2) =
      ENNReal.ofReal K * ENNReal.ofReal ((2 * K)⁻¹ * y ^ rsZeta κ r) := by
    rw [← ENNReal.ofReal_mul hK0.le]; congr 1; field_simp
  rw [h2] at h1
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hK0).ne' ENNReal.ofReal_ne_top).1 h1

end Moments

end IGBlueprint.Lib.ExtBeffara
