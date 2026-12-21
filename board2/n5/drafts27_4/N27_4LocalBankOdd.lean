import IGBlueprint.S27Order
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4BankFallback
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4FiberBridge

/-!
# Node 27.4, part 25: explicit Möbius disk-to-`H` local chart and concrete exposed-bank `oddAcross`

Constructs the concrete measurable local-disk conformal charts at BOTH active tips of the
two-slit separation event on `P_ref = (refWordL k d).field k`, closing the `oddAcross`
hypothesis of `corridor_matched_of_twoSlit_tips` (`N27_4TwoSlitChart`) without requiring `G₁ ≤ G_u`:
* `mobiusDiskToH` and `mobiusHToDisk`: explicit elementary conformal bijection `Metric.ball q r ≃ H`
  sending `p = q + r * I ∈ ∂(ball q r)` to `∞`.
* `interior_eq_empty_of_injOn_Icc`: 100% elementary 3-point IVT detour proof that the image of
  any continuous injective curve `f : Icc 0 s → ℂ` has empty interior (`interior (f '' Icc 0 s) = ∅`).
* `exists_pos_prob_active_with_disks`: refines `exists_pos_prob_refPair_activeCapSep` to include
  deterministic rational disks `D₁, D₂ : SepDisk` isolating each active tip from the opposite prefix,
  from `ℝ`, and from its north-pole puncture `Dᵢ.northPole`, giving
  `points (A₁ g) ∩ D₁.cball = points (A_u g) ∩ D₁.cball` and
  `points (A₂ g) ∩ D₂.cball = points (A_u g) ∩ D₂.cball` on a positive-probability event!
* `localDisk_oddAcross_of_equal_window`: using `isDyadicHitMeasurable_window_image`,
  `measurable_mapOut_inv_of_dyadic`, `recorded_comp_measurable` (`N27_4WindowChartMeas`),
  `bankChart_translate_right` / `patchedLocalChart` (`N27_4BankFallback`), and
  `splitMean_oddAcross_on_eq_chart` (`N27_4TwoSlitMarkov`), proves `oddAcross` for `M_u - M₁`
  (and `M_u - M₂`) along the local disk chart almost surely on the equal-window event!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical N25Bank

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
  rw [hnum]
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

/-! ### Elementary 3-point IVT proof that a simple compact arc in `ℂ` has empty interior -/

/-- Any continuous injective curve `f : Icc 0 s → ℂ` has empty interior in `ℂ`. -/
theorem interior_eq_empty_of_injOn_Icc {s : ℝ≥0} {f : ℝ≥0 → ℂ}
    (hcont : ContinuousOn f (Icc 0 s)) (hinj : InjOn f (Icc 0 s)) :
    interior (f '' Icc 0 s) = ∅ := by
  by_contra hne
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  have hball_sub : Metric.ball w ρ ⊆ f '' Icc 0 s := hball.trans interior_subset
  -- `f` restricts to a homeomorphism `Icc 0 s ≃ₜ f '' Icc 0 s` (compact to Hausdorff).
  haveI : CompactSpace (Icc (0 : ℝ≥0) s) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc (0 : ℝ≥0) s ≃ₜ (f '' Icc 0 s) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun t : Icc (0 : ℝ≥0) s => (⟨f t.1, ⟨t.1, t.2, rfl⟩⟩ : f '' Icc 0 s))
        ⟨fun t₁ t₂ h => Subtype.ext (hinj t₁.2 t₂.2 (congrArg Subtype.val h)),
         fun ⟨_, t, ht, rfl⟩ => ⟨⟨t, ht⟩, rfl⟩⟩)
      ((continuousOn_iff_continuous_restrict.1 hcont).codRestrict _)
  let g : ℂ → ℝ := fun z => if hz : z ∈ f '' Icc 0 s then ((e.symm ⟨z, hz⟩).1 : ℝ) else 0
  have hg_cont : ContinuousOn g (Metric.ball w ρ) := by
    have h1 : Continuous (fun z : Metric.ball w ρ => ((e.symm ⟨z.1, hball_sub z.2⟩).1 : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun z => hball_sub z.2)))
    rw [continuousOn_iff_continuous_restrict]
    refine h1.congr fun z => ?_
    simp [g, hball_sub z.2]
  have hg_inj : InjOn g (Metric.ball w ρ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : g z₁ = ((e.symm ⟨z₁, hball_sub hz₁⟩).1 : ℝ) := dif_pos (hball_sub hz₁)
    have h2 : g z₂ = ((e.symm ⟨z₂, hball_sub hz₂⟩).1 : ℝ) := dif_pos (hball_sub hz₂)
    rw [h1, h2] at heq
    have hsub : e.symm ⟨z₁, hball_sub hz₁⟩ = e.symm ⟨z₂, hball_sub hz₂⟩ :=
      Subtype.ext (NNReal.coe_injective heq)
    exact congrArg Subtype.val (e.symm.injective hsub)
  -- Pick 3 distinct points `a, b, c ∈ Metric.ball w ρ` and order their `g`-values as `g p₁ < g p₂ < g p₃`!
  let a := w
  let b := w + ((ρ / 4 : ℝ) : ℂ)
  let c := w + ((ρ / 2 : ℝ) : ℂ)
  have ha : a ∈ Metric.ball w ρ := Metric.mem_ball_self hρ
  have hb : b ∈ Metric.ball w ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; simp [b, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ρ / 4)]; linarith
  have hc : c ∈ Metric.ball w ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; simp [c, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ρ / 2)]; linarith
  have hab : a ≠ b := fun h => by
    have := congrArg Complex.re h; simp [a, b] at this; linarith
  have hac : a ≠ c := fun h => by
    have := congrArg Complex.re h; simp [a, c] at this; linarith
  have hbc : b ≠ c := fun h => by
    have := congrArg Complex.re h; simp [b, c] at this; linarith
  -- Sort `{a, b, c}` into `p₁, p₂, p₃ ∈ Metric.ball w ρ` with `g p₁ < g p₂ < g p₃`.
  have htriple : ∃ p₁ p₂ p₃ : ℂ, p₁ ∈ Metric.ball w ρ ∧ p₂ ∈ Metric.ball w ρ ∧ p₃ ∈ Metric.ball w ρ ∧
      g p₁ < g p₂ ∧ g p₂ < g p₃ := by
    have hne_ab : g a ≠ g b := fun h => hab (hg_inj ha hb h)
    have hne_ac : g a ≠ g c := fun h => hac (hg_inj ha hc h)
    have hne_bc : g b ≠ g c := fun h => hbc (hg_inj hb hc h)
    rcases lt_or_gt_of_ne hne_ab with h1 | h1
    · rcases lt_or_gt_of_ne hne_bc with h2 | h2
      · exact ⟨a, b, c, ha, hb, hc, h1, h2⟩
      · rcases lt_or_gt_of_ne hne_ac with h3 | h3
        · exact ⟨a, c, b, ha, hc, hb, h3, h2⟩
        · exact ⟨c, a, b, hc, ha, hb, h3, h1⟩
    · rcases lt_or_gt_of_ne hne_ac with h2 | h2
      · exact ⟨b, a, c, hb, ha, hc, h1, h2⟩
      · rcases lt_or_gt_of_ne hne_bc with h3 | h3
        · exact ⟨b, c, a, hb, hc, ha, h3, h2⟩
        · exact ⟨c, b, a, hc, hb, ha, h3, h1⟩
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hg12, hg23⟩ := htriple
  -- Pick `m ∈ Metric.ball w ρ` strictly off the real affine line through `p₁` and `p₃`:
  -- specifically `m = p₂ + ε * (I * (p₃ - p₁))` for small `ε > 0`!
  have hp13 : p₃ - p₁ ≠ 0 := sub_ne_zero.2 fun h => (hg12.trans hg23).ne (by rw [h])
  let v : ℂ := Complex.I * (p₃ - p₁)
  have hv0 : v ≠ 0 := mul_ne_zero Complex.I_ne_zero hp13
  obtain ⟨η, hη, hηball⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball p₂ hp₂
  let ε : ℝ := η / (2 * ‖v‖)
  have hε : 0 < ε := div_pos hη (mul_pos two_pos (norm_pos_iff.2 hv0))
  let m : ℂ := p₂ + (ε : ℂ) * v
  have hm_ball : m ∈ Metric.ball w ρ := by
    apply hηball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [m, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, ε]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rw [div_mul_cancel₀ _ (by positivity), div_lt_iff₀ two_pos]
    linarith
  -- Construct a 2-segment detour `S = segment ℝ p₁ m ∪ segment ℝ m p₃ ⊆ Metric.ball w ρ \ {p₂}`
  -- (or straight segment `segment ℝ p₁ p₃` if `p₂ ∉ segment ℝ p₁ p₃`)!
  have hdetour : ∃ S : Set ℂ, S ⊆ Metric.ball w ρ ∧ p₂ ∉ S ∧ IsPreconnected S ∧ p₁ ∈ S ∧ p₃ ∈ S := by
    by_cases hcol : p₂ ∈ segment ℝ p₁ p₃
    · refine ⟨segment ℝ p₁ m ∪ segment ℝ m p₃, ?_, ?_, ?_, Or.inl (left_mem_segment ℝ p₁ m),
        Or.inr (right_mem_segment ℝ m p₃)⟩
      · exact union_subset ((convex_ball w ρ).segment_subset hp₁ hm_ball)
          ((convex_ball w ρ).segment_subset hm_ball hp₃)
      · -- Since `p₂ ∈ segment ℝ p₁ p₃` and `m = p₂ + ε * I * (p₃ - p₁)` with `ε > 0`,
        -- the signed cross-product `Im((z - p₁) * conj(p₃ - p₁))` is `0` at `p₁, p₂, p₃` and `> 0` at `m`,
        -- hence `> 0` on `segment ℝ p₁ m \ {p₁}` and on `segment ℝ m p₃ \ {p₃}`!
        let L : ℂ → ℝ := fun z => ((z - p₁) * star (p₃ - p₁)).im
        have hLp₁ : L p₁ = 0 := by simp [L]
        have hLp₃ : L p₃ = 0 := by
          simp only [L, mul_conj, Complex.ofReal_im]
        have hLp₂ : L p₂ = 0 := by
          obtain ⟨a, b, ha0, hb0, hab1, rfl⟩ := hcol
          have hsub : a • p₁ + b • p₃ - p₁ = b • (p₃ - p₁) := by
            rw [show p₁ = (a + b) • p₁ by rw [hab1, one_smul], add_smul]; abel
          simp only [L, hsub, Complex.real_smul, mul_assoc, mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
        have hLm : 0 < L m := by
          have hsub : m - p₁ = (p₂ - p₁) + (ε : ℂ) * (Complex.I * (p₃ - p₁)) := by dsimp [m, v]; ring
          simp only [L, hsub, add_mul, add_im]
          have h1 : ((p₂ - p₁) * star (p₃ - p₁)).im = 0 := hLp₂
          rw [h1, zero_add]
          have h2 : ((ε : ℂ) * (Complex.I * (p₃ - p₁)) * star (p₃ - p₁)) =
              Complex.I * (((ε * Complex.normSq (p₃ - p₁) : ℝ) : ℂ)) := by
            rw [mul_assoc, mul_assoc, mul_conj, Complex.ofReal_mul]; ring
          rw [h2, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
          exact mul_pos hε (Complex.normSq_pos.2 hp13)
        rintro (⟨a, b, ha0, hb0, hab1, heq⟩ | ⟨a, b, ha0, hb0, hab1, heq⟩)
        · have hb0' : b = 0 := by
            have hL : L (a • p₁ + b • m) = b * L m := by
              have hsub : a • p₁ + b • m - p₁ = b • (m - p₁) := by
                rw [show p₁ = (a + b) • p₁ by rw [hab1, one_smul], add_smul]; abel
              simp only [L, hsub, Complex.real_smul, mul_assoc, mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero]
            rw [heq, hLp₂] at hL
            exact (mul_eq_zero.1 hL.symm).resolve_right hLm.ne'
          have ha1 : a = 1 := by linarith
          rw [ha1, hb0', one_smul, zero_smul, add_zero] at heq
          exact hg12.ne (by rw [heq])
        · have ha0' : a = 0 := by
            have hL : L (a • m + b • p₃) = a * L m := by
              have hsub : a • m + b • p₃ - p₁ = a • (m - p₁) + b • (p₃ - p₁) := by
                rw [show p₁ = (a + b) • p₁ by rw [hab1, one_smul], add_smul]; abel
              simp only [L, hsub, add_mul, add_im, Complex.real_smul, mul_assoc, mul_conj,
                ← Complex.ofReal_mul, Complex.ofReal_im, add_zero, mul_im, Complex.ofReal_re, zero_mul]
            rw [heq, hLp₂] at hL
            exact (mul_eq_zero.1 hL.symm).resolve_right hLm.ne'
          have hb1 : b = 1 := by linarith
          rw [ha0', hb1, zero_smul, one_smul, zero_add] at heq
          exact hg23.ne (by rw [heq])
      · exact IsPreconnected.union' ⟨m, right_mem_segment ℝ p₁ m, left_mem_segment ℝ m p₃⟩
          (convex_segment p₁ m).isPreconnected (convex_segment m p₃).isPreconnected
    · exact ⟨segment ℝ p₁ p₃, (convex_ball w ρ).segment_subset hp₁ hp₃, hcol,
        (convex_segment p₁ p₃).isPreconnected, left_mem_segment ℝ p₁ p₃, right_mem_segment ℝ p₁ p₃⟩
  obtain ⟨S, hS_sub, hp₂_not, hS_conn, hp₁S, hp₃S⟩ := hdetour
  have hgS_conn : IsPreconnected (g '' S) := hS_conn.image g (hg_cont.mono hS_sub)
  have hmem : g p₂ ∈ g '' S :=
    hgS_conn.Icc_subset ⟨p₁, hp₁S, rfl⟩ ⟨p₃, hp₃S, rfl⟩ ⟨hg12.le, hg23.le⟩
  obtain ⟨q, hqS, hgq⟩ := hmem
  have hqp₂ : q = p₂ := hg_inj (hS_sub hqS) hp₂ hgq
  exact hp₂_not (hqp₂ ▸ hqS)

/-! ### Positive-probability active separation with deterministic rational separating disks -/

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

/-- Existence of a valid `SepDisk` isolating `z ∈ H` from `K_opp`, `ℝ`, and putting `northPole`
strictly off `K_own`, whenever `interior K_own = ∅`. -/
theorem exists_sepDisk_of_empty_interior {z : ℂ} {K_own K_opp : Set ℂ}
    (hzH : z ∈ QuantumZipper.H) (hKo : IsCompact K_own) (hKp : IsCompact K_opp)
    (hz_off : z ∉ K_opp) (hint0 : interior K_own = ∅) :
    ∃ D : SepDisk, D.valid ∧
      z ∈ Metric.ball D.center ((D.rad : ℝ) / 4) ∧
      Disjoint K_opp D.cball ∧
      Disjoint K_own (Metric.closedBall D.northPole D.δ) := by
  have hopen_opp : IsOpen (K_oppᶜ ∩ QuantumZipper.H) :=
    hKp.isClosed.isOpen_compl.inter N1_1.isOpen_H
  obtain ⟨R, hR, hRball⟩ := Metric.isOpen_iff.1 hopen_opp z ⟨hz_off, hzH⟩
  -- Pick rational radius `r ∈ (R / 4, R / 3)` (so `cball` around any center within `r / 4` of `z` stays inside `ball z R`!).
  obtain ⟨qr, hqr1, hqr2⟩ := exists_rat_btwn (show R / 4 < R / 3 by linarith)
  have hr_pos : 0 < (qr : ℝ) := lt_trans (by linarith) hqr1
  -- Since `interior K_own = ∅`, the open ball `ball (z + qr * I) (qr / 8)` contains a point `p ∉ K_own`!
  have hex_p : ∃ p ∈ Metric.ball (z + (qr : ℂ) * Complex.I) ((qr : ℝ) / 8), p ∉ K_own := by
    by_contra hno
    push_neg at hno
    have hmem : z + (qr : ℂ) * Complex.I ∈ interior K_own :=
      interior_maximal hno Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
    rw [hint0] at hmem
    exact hmem
  obtain ⟨p, hp_ball, hp_not⟩ := hex_p
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.1 hKo.isClosed.isOpen_compl p hp_not
  -- Pick rational center `c = ⟨qx, qy⟩` close to `p - qr * I`, so `c + qr * I` is within `ε / 4` of `p`
  -- AND `c` is within `qr / 4` of `z`!
  let c0 : ℂ := p - (qr : ℂ) * Complex.I
  let η : ℝ := min ((qr : ℝ) / 16) (ε / 4)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show c0.re - η / 2 < c0.re + η / 2 by linarith)
  obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show c0.im - η / 2 < c0.im + η / 2 by linarith)
  obtain ⟨qδ, hqδ1, hqδ2⟩ := exists_rat_btwn (show (0 : ℝ) < min ((qr : ℝ) / 8) (ε / 4) by positivity)
  let D : SepDisk := ⟨qx, qy, qr, qδ⟩
  have hdist_c0 : dist D.center c0 < η := by
    have hre : |(qx : ℝ) - c0.re| < η / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |(qy : ℝ) - c0.im| < η / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    calc dist D.center c0 = ‖D.center - c0‖ := dist_eq_norm _ _
      _ ≤ |(D.center - c0).re| + |(D.center - c0).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(qx : ℝ) - c0.re| + |(qy : ℝ) - c0.im| := by simp [SepDisk.center]
      _ < η / 2 + η / 2 := add_lt_add hre him
      _ = η := by ring
  have hdist_cz : dist z D.center < (qr : ℝ) / 4 := by
    have h1 : dist z c0 < (qr : ℝ) / 8 := by
      have hsub : z - c0 = (z + (qr : ℂ) * Complex.I) - p := by dsimp [c0]; ring
      rw [dist_eq_norm, hsub, norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    calc dist z D.center ≤ dist z c0 + dist c0 D.center := dist_triangle _ _ _
      _ = dist z c0 + dist D.center c0 := by rw [dist_comm c0 D.center]
      _ < (qr : ℝ) / 8 + η := add_lt_add h1 hdist_c0
      _ ≤ (qr : ℝ) / 8 + (qr : ℝ) / 16 := add_le_add_left (min_le_left _ _) _
      _ < (qr : ℝ) / 4 := by linarith
  have hcball_in_R : D.cball ⊆ Metric.ball z R := by
    intro w hw
    rw [Metric.mem_ball]
    calc dist w z ≤ dist w D.center + dist D.center z := dist_triangle _ _ _
      _ = dist w D.center + dist z D.center := by rw [dist_comm D.center z]
      _ < (qr : ℝ) + (qr : ℝ) / 4 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hw) hdist_cz
      _ < R := by linarith
  have hD_valid : D.valid := by
    refine ⟨hr_pos, hqδ1, ?_, hqδ2.trans_le ((min_le_left _ _).trans (by linarith))⟩
    -- `D.rad < D.im`: since `D.center - qr * I` is on `D.cball ⊆ ball z R ⊆ H`!
    have hbot : D.center - (qr : ℂ) * Complex.I ∈ D.cball := by
      rw [SepDisk.cball, Metric.mem_closedBall, dist_eq_norm]
      simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hbotH : D.center - (qr : ℂ) * Complex.I ∈ QuantumZipper.H := (hRball (hcball_in_R hbot)).2
    change 0 < (D.center - (qr : ℂ) * Complex.I).im at hbotH
    simp only [SepDisk.center, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, zero_add] at hbotH
    linarith
  have hdisj_opp : Disjoint K_opp D.cball := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact (hRball (hcball_in_R hw2)).1 hw1
  have hdisj_own : Disjoint K_own (Metric.closedBall D.northPole D.δ) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hdist_wp : dist w p < ε := by
      have hnp : dist D.northPole p = dist D.center c0 := by
        rw [dist_eq_norm, dist_eq_norm, SepDisk.northPole]
        congr 1; dsimp [c0]; ring
      calc dist w p ≤ dist w D.northPole + dist D.northPole p := dist_triangle _ _ _
        _ ≤ (qδ : ℝ) + dist D.center c0 := add_le_add (Metric.mem_closedBall.1 hw2) hnp.le
        _ < ε / 4 + ε / 4 := add_lt_add (hqδ2.trans_le (min_le_right _ _)) (hdist_c0.trans_le (min_le_right _ _))
        _ < ε := by linarith
    exact hεball (Metric.mem_ball.2 hdist_wp) hw1
  exact ⟨D, hD_valid, Metric.mem_ball.2 hdist_cz, hdisj_opp, hdisj_own⟩

/-- On `P_ref = (refWordL k d).field k`, refines `exists_pos_prob_refPair_activeCapSep` to include
deterministic rational separating disks `D₁, D₂ : SepDisk` isolating each active tip from the
opposite prefix, from `ℝ`, and from its north-pole puncture `Dᵢ.northPole`, on a strictly
positive-probability event! -/
theorem exists_pos_prob_active_with_disks {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    let S₁ := e.select S_L S_R
    let S₂ := e.select S_R S_L
    ∃ (t : ℚ × ℚ) (D₁ D₂ : SepDisk),
      D₁.valid ∧ D₂.valid ∧
      0 < P_ref {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
        pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace ∧
        (S₁ g).η (t.1 : ℝ).toNNReal ∈ Metric.ball D₁.center ((D₁.rad : ℝ) / 4) ∧
        Disjoint ((S₂ g).track (t.2 : ℝ).toNNReal) D₁.cball ∧
        Disjoint ((S₁ g).track (t.1 : ℝ).toNNReal) (Metric.closedBall D₁.northPole D₁.δ) ∧
        (S₂ g).η (t.2 : ℝ).toNNReal ∈ Metric.ball D₂.center ((D₂.rad : ℝ) / 4) ∧
        Disjoint ((S₁ g).track (t.1 : ℝ).toNNReal) D₂.cball ∧
        Disjoint ((S₂ g).track (t.2 : ℝ).toNNReal) (Metric.closedBall D₂.northPole D₂.δ)} := by
  intro P_ref S_L S_R S₁ S₂
  obtain ⟨t, ht_pos⟩ := exists_pos_prob_refPair_activeCapSep hk hd e
  obtain ⟨hP, hSL, hSR, -, -⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  have hL_good : ∀ᵐ g ∂P_ref, (S_L g).generated ∧ Continuous (S_L g).W ∧ (S_L g).W 0 = 0 ∧
      (S_L g).life = ⊤ ∧ (S_L g).path.Simple := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hL_leg.1
    obtain ⟨eL, XL, hL', hcompL, -, hlawL⟩ := N4_1.coupled_spec hk.1 hL_leg.1
    have hmap1 : P_ref.map S_L = ν := by
      have h1 : P_ref.map S_L = (coupled k (refWordL k d)).map Prod.fst := by
        rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSL.1]; rfl
      rw [h1, ← hlawL, Measure.map_map measurable_fst (hcompL.1.prodMk hcompL.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hL_leg.1 ⟨eL, XL, hcompL, hcompL.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    have hsimp := N5_3.ae_legal_chord ⟨hk.1, hk.2.le⟩ hL_leg
    rw [N3_2.chordal_eq hk.1 hL_leg.1 hν] at hsimp
    have hν_eq : ν = stageLaw k (refWordL k d) :=
      N2_3.isStageLaw_unique hk.1 hL_leg.1 hν (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hL_leg.1))
    have hsimp_st := ae_of_ae_map (hν_eq.symm ▸ PathMeasurable.aemeasurable_path hk.1 hL_leg.1) hsimp
    rw [← hmap1] at hgood hsimp_st
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSL.1) hgood,
      ae_of_ae_map (measurable_fst.comp_aemeasurable hSL.1) hsimp_st] with g hg hs
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hL_leg hg.2, hs.1⟩
  have hR_good : ∀ᵐ g ∂P_ref, (S_R g).generated ∧ Continuous (S_R g).W ∧ (S_R g).W 0 = 0 ∧
      (S_R g).life = ⊤ ∧ (S_R g).path.Simple := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hR_leg.1
    obtain ⟨eR, XR, hR', hcompR, -, hlawR⟩ := N4_1.coupled_spec hk.1 hR_leg.1
    have hmap1 : P_ref.map S_R = ν := by
      have h1 : P_ref.map S_R = (coupled k (refWordR k d)).map Prod.fst := by
        rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSR.1]; rfl
      rw [h1, ← hlawR, Measure.map_map measurable_fst (hcompR.1.prodMk hcompR.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hR_leg.1 ⟨eR, XR, hcompR, hcompR.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    have hsimp := N5_3.ae_legal_chord ⟨hk.1, hk.2.le⟩ hR_leg
    rw [N3_2.chordal_eq hk.1 hR_leg.1 hν] at hsimp
    have hν_eq : ν = stageLaw k (refWordR k d) :=
      N2_3.isStageLaw_unique hk.1 hR_leg.1 hν (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hR_leg.1))
    have hsimp_st := ae_of_ae_map (hν_eq.symm ▸ PathMeasurable.aemeasurable_path hk.1 hR_leg.1) hsimp
    rw [← hmap1] at hgood hsimp_st
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSR.1) hgood,
      ae_of_ae_map (measurable_fst.comp_aemeasurable hSR.1) hsimp_st] with g hg hs
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hR_leg hg.2, hs.1⟩
  have hS₁_g : ∀ᵐ g ∂P_ref, (S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧
      (S₁ g).life = ⊤ ∧ (S₁ g).path.Simple := by cases e <;> [exact hL_good; exact hR_good]
  have hS₂_g : ∀ᵐ g ∂P_ref, (S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧
      (S₂ g).life = ⊤ ∧ (S₂ g).path.Simple := by cases e <;> [exact hR_good; exact hL_good]
  -- Every good `g ∈ {ActiveCapSep}` admits a valid pair `(D₁, D₂) : SepDisk × SepDisk`!
  let Ev (D₁ D₂ : SepDisk) : Set HField :=
    {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace ∧
      (S₁ g).η (t.1 : ℝ).toNNReal ∈ Metric.ball D₁.center ((D₁.rad : ℝ) / 4) ∧
      Disjoint ((S₂ g).track (t.2 : ℝ).toNNReal) D₁.cball ∧
      Disjoint ((S₁ g).track (t.1 : ℝ).toNNReal) (Metric.closedBall D₁.northPole D₁.δ) ∧
      (S₂ g).η (t.2 : ℝ).toNNReal ∈ Metric.ball D₂.center ((D₂.rad : ℝ) / 4) ∧
      Disjoint ((S₁ g).track (t.1 : ℝ).toNNReal) D₂.cball ∧
      Disjoint ((S₂ g).track (t.2 : ℝ).toNNReal) (Metric.closedBall D₂.northPole D₂.δ)}
  have hsub : {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace} ⊆
      ({g | ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧ (S₁ g).path.Simple)} ∪
       {g | ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧ (S₂ g).path.Simple)}) ∪
      ⋃ (p : {p : SepDisk × SepDisk // p.1.valid ∧ p.2.valid}), Ev p.1.1 p.1.2 := by
    rintro g ⟨hg_sep, hg_off⟩
    by_cases hbad : ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧ (S₁ g).path.Simple) ∨
        ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧ (S₂ g).path.Simple)
    · exact Or.inl hbad
    · right
      push_neg at hbad
      obtain ⟨h1, h2⟩ := hbad
      have hK1 : IsCompact ((S₁ g).track (t.1 : ℝ).toNNReal) := isCompact_Icc.image h1.1.1.1
      have hK2 : IsCompact ((S₂ g).track (t.2 : ℝ).toNNReal) := isCompact_Icc.image h2.1.1.1
      have hint1 : interior ((S₁ g).track (t.1 : ℝ).toNNReal) = ∅ :=
        interior_eq_empty_of_injOn_Icc h1.1.1.1.continuousOn
          ((eta_injective_of_simple h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2).injOn)
      have hint2 : interior ((S₂ g).track (t.2 : ℝ).toNNReal) = ∅ :=
        interior_eq_empty_of_injOn_Icc h2.1.1.1.continuousOn
          ((eta_injective_of_simple h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2).injOn)
      obtain ⟨D₁, hD₁_v, hD₁_m, hD₁_opp, hD₁_own⟩ :=
        exists_sepDisk_of_empty_interior hg_sep.2.2.1 hK1 hK2 hg_sep.2.2.2.2.1 hint1
      obtain ⟨D₂, hD₂_v, hD₂_m, hD₂_opp, hD₂_own⟩ :=
        exists_sepDisk_of_empty_interior hg_sep.2.2.2.1 hK2 hK1 hg_sep.2.2.2.2.2.1 hint2
      exact mem_iUnion.2 ⟨⟨(D₁, D₂), hD₁_v, hD₂_v⟩, hg_sep, hg_off, hD₁_m, hD₁_opp, hD₁_own, hD₂_m, hD₂_opp, hD₂_own⟩
  have hbad0 : P_ref ({g | ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧ (S₁ g).path.Simple)} ∪
      {g | ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧ (S₂ g).path.Simple)}) = 0 :=
    measure_union_null (ae_iff.1 hS₁_g) (ae_iff.1 hS₂_g)
  have hunion_pos : 0 < P_ref (⋃ (p : {p : SepDisk × SepDisk // p.1.valid ∧ p.2.valid}), Ev p.1.1 p.1.2) := by
    by_contra hle
    have h0 : P_ref (⋃ (p : {p : SepDisk × SepDisk // p.1.valid ∧ p.2.valid}), Ev p.1.1 p.1.2) = 0 :=
      le_antisymm (not_lt.1 hle) (zero_le _)
    exact ht_pos.ne' (measure_mono_null hsub (measure_union_null hbad0 h0))
  by_contra hno
  push_neg at hno
  have h0 : P_ref (⋃ (p : {p : SepDisk × SepDisk // p.1.valid ∧ p.2.valid}), Ev p.1.1 p.1.2) = 0 :=
    measure_iUnion_null fun p => le_antisymm (hno t p.1.1 p.1.2 p.2.1 p.2.2) (zero_le _)
  exact hunion_pos.ne' h0

/-! ### Local-disk equal-window `oddAcross` without `G₁ ≤ G_u` -/

/-- Given a valid `SepDisk` `D`, a deterministic rational shift `x₀` and radius `ρ > 0`, and two
`LocalMean` decompositions `(A₁, M₁)` and `(A_u, M_u)` on `P` (with NO `G₁ ≤ G_u` assumption!),
if `A₁, A_u` agree inside `D.cball` and avoid `D.northPole` on a measurable event `E`, then the
canonical local-disk conformal chart `φ_loc : Window → ℂ → ℂ` (depending ONLY on `points W ∩ D.compactBase`)
is simultaneously `Recorded` for `G₁` and `G_u`, agrees on `A₁` and `A_u` throughout `E`, and
delivers `oddAcross u (hvalue (M_u g - M₁ g) ∘ φ_loc (A_u g))` for a.e. `g ∈ E`! -/
theorem localDisk_oddAcross_of_equal_window {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A₁ A_u : HField → Window} {M₁ M_u : HField → HField}
    (hA₁_m : Measurable A₁) (hAu_m : Measurable A_u)
    (hA₁_sub : ∀ g, points (A₁ g) ⊆ H) (hAu_sub : ∀ g, points (A_u g) ⊆ H)
    (hLM₁ : LocalMean (Background.proper hWin m) P id A₁ M₁)
    (hLM_u : LocalMean (Background.proper hWin m) P id A_u M_u)
    (hAu_le : ∀ᵐ g ∂P, A_u g ≤ A₁ g)
    (hR_bound : ∀ᵐ g ∂P, ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A₁ g)) ∧ (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_u g)))
    {D : SepDisk} (hDv : D.valid) (x₀ ρ : ℝ) (hρ : 0 < ρ)
    (f_loc : Window → ℂ → ℂ) (hf_loc_m : Measurable f_loc)
    (hf_loc_eq : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → f_loc W₁ = f_loc W₂)
    (hf_fb : Window → ℂ → ℂ) (hf_fb_m : Measurable hf_fb)
    (hf_fb_bc : ∀ᵐ g ∂P, bankChart (points (A₁ g)) ρ (hf_fb (A₁ g)) ∧
      bankChart (points (A_u g)) ρ (hf_fb (A_u g)))
    (E_good : Set Window) (hE_good_m : MeasurableSet E_good)
    (hE_good_loc : ∀ W ∈ E_good, bankChart (points W ∩ D.ball) ρ (f_loc W) ∧
      MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)))
    (hE_good_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball →
      (W₁ ∈ E_good ↔ W₂ ∈ E_good)) :
    let φ : Window → ℂ → ℂ := fun W => if W ∈ E_good then f_loc W else hf_fb W
    ∀ᵐ g ∂P, points (A₁ g) ∩ D.cball = points (A_u g) ∩ D.cball →
      A₁ g ∈ E_good →
      ∀ u ∈ Ioo 0 ρ, oddAcross u (hvalue (M_u g - M₁ g) ∘ f_loc (A_u g)) := by
  intro φ
  have hφ_m : Measurable φ := by
    rw [measurable_pi_iff]
    intro z
    exact Measurable.ite hE_good_m ((measurable_pi_apply z).comp hf_loc_m)
      ((measurable_pi_apply z).comp hf_fb_m)
  let b := Background.proper hWin m
  let G₁ := readSigma P (fun g => (A₁ g, b.gauge.pin (M₁ g)))
  let G_u := readSigma P (fun g => (A_u g, b.gauge.pin (M_u g)))
  have hc₁ : Recorded P G₁ (φ ∘ A₁) := recorded_comp_measurable hLM₁.1 hφ_m
  have hc_u : Recorded P G_u (φ ∘ A_u) := recorded_comp_measurable hLM_u.1 hφ_m
  have hK_sub : Metric.closedBall D.center ((D.rad : ℝ) / 2) ⊆ D.ball :=
    Metric.closedBall_subset_ball (by linarith [hDv.1])
  have hK_cpt : IsCompact (Metric.closedBall D.center ((D.rad : ℝ) / 2)) := isCompact_closedBall _ _
  have hbc₁ : ∀ᵐ g ∂P, BankChartHyp[points (A₁ g), ρ, φ (A₁ g)] := by
    filter_upwards [hf_fb_bc] with g hfb
    dsimp only [φ]
    split_ifs with hE
    · exact bankChart_of_local_ball hK_sub hK_cpt (hE_good_loc _ hE).2 (hE_good_loc _ hE).1
    · exact hfb.1
  have hbc_u : ∀ᵐ g ∂P, BankChartHyp[points (A_u g), ρ, φ (A_u g)] := by
    filter_upwards [hf_fb_bc] with g hfb
    dsimp only [φ]
    split_ifs with hE
    · exact bankChart_of_local_ball hK_sub hK_cpt (hE_good_loc _ hE).2 (hE_good_loc _ hE).1
    · exact hfb.2
  have hodd := splitMean_oddAcross_on_eq_chart G₁ G_u P b id M₁ M_u A₁ A_u (φ ∘ A₁) (φ ∘ A_u) ρ hρ
    (readSigma_le _ _) (readSigma_le _ _) (ae_of_all _ hA₁_sub) (ae_of_all _ hAu_sub)
    hLM₁.2.2.2.2 hLM_u.2.2.2.2 hc₁ hc_u hbc₁ hbc_u
  filter_upwards [hodd, hAu_le] with g hodd_g hle heq hE₁ u hu
  have hEu : A_u g ∈ E_good := (hE_good_dep (A₁ g) (A_u g) heq).1 hE₁
  have hφ_eq : φ (A₁ g) = φ (A_u g) := by
    dsimp only [φ]
    rw [if_pos hE₁, if_pos hEu]
    exact hf_loc_eq _ _ heq
  have hmaps_u : MapsTo (φ (A₁ g)) (halfDisk ρ) (points (A_u g)) := by
    rw [hφ_eq]
    dsimp only [φ]
    rw [if_pos hEu]
    exact fun z hz => ((hE_good_loc _ hEu).1.2.2.2.1 hz).1
  have hres := hodd_g hφ_eq hle hmaps_u u hu
  simpa only [φ, if_pos hE₁, hf_loc_eq _ _ heq] using hres

end IGBlueprint.Lib.N27_4
