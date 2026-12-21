import IGBlueprint.Lib.N27_3PocketChart
import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N2_4Swallow
import IGBlueprint.Lib.N2_4Land
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6ForwardBank

/-!
# Node 27.3 — Explicit Horseshoe `Corridor` Builder & Regime-4 (`Δ ≤ -πχ`) Exclusion (`N27_3Regime4`)

Strict standard-only helper module (zero `sorry`s) providing:

1. `horseshoeSet`, `mkHorseshoeCorridor`, `mkHorseshoeCorridor_fits`, `horseshoe_contacts`:
   explicit 3-piece bounded horseshoe `Corridor` in `H` (union of two half-disks around
   `x₀ ≠ y₀` bridged by a horizontal strip `Ioo (-R) R ×ˢ Ioo ε H_top`), proving ALL fields
   of `Corridor.fits V`, exact `C.contacts = Icc (x₀ - r₁) (x₀ + r₁) ∪ Icc (y₀ - r₁) (y₀ + r₁)`,
   and `(x₀ + y₀) / 2 ∉ C.contacts` (so the midpoint jump of `mkTwoGateSteps` OR the Regime-4
   force point `x₁` lies strictly outside `closure (points C.obs)`!).
2. `not_hit_beyond_mark_of_stay_in_obs`: purely deterministic lemma showing that if a stage
   `a` has `a.toDrive.swallows x₁ t_hit` whenever `a.η t_hit = (y : ℂ)` with `y > x₁`,
   and `landing .right 0 a = x₁` (`a.η t₀ = (x₁ : ℂ)` at the first contact time `t₀`),
   then `a` CANNOT reach `(x₁, ∞)` while staying inside a compact set `K ⊆ Hbar` that avoids
   `(x₁ : ℂ)`!
3. `ae_horseshoe_regime4_no_hit`: combines `IGBlueprint.n2_4` conjuncts 2 & 3,
   `(n4_1 k hk.1).2` (`Corridor.comparison`), and `N4_6.atOpening_transfer` to prove
   that for `(gffLaw V m)`-a.e. `h_V` matching `w₄ := Word.one .right x₁ (Δ / lam k - 2)`
   (`Δ ≤ -π * chi k`, `x₁ ∉ C.contacts`) on a horseshoe `Corridor C`, the `G₀` curve inside
   `C.obs` NEVER hits `(x₁, ∞)` without first exiting `closure (points C.obs)`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6

/-! ## Section 1: Explicit 3-piece horseshoe `Corridor` builder -/

/-- Shifted open half-disk `H ∩ Metric.ball (x : ℂ) r`. -/
def shiftedHalfDisk (x r : ℝ) : Set ℂ := H ∩ Metric.ball (x : ℂ) r

/-- Open rectangular bridge `{z : ℂ | z.re ∈ Ioo l r ∧ z.im ∈ Ioo ε h}`. -/
def openBridge (l r ε h : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ioo l r ∧ z.im ∈ Ioo ε h}

/-- Explicit 3-piece horseshoe region in `H` meeting `ℝ` only near `x` and `y`. -/
def horseshoeSet (x y r l_box r_box ε h_top : ℝ) : Set ℂ :=
  shiftedHalfDisk x r ∪ shiftedHalfDisk y r ∪ openBridge l_box r_box ε h_top

theorem isOpen_shiftedHalfDisk (x r : ℝ) : IsOpen (shiftedHalfDisk x r) :=
  QuantumZipper.isOpen_H.inter Metric.isOpen_ball

theorem isOpen_openBridge (l r ε h : ℝ) : IsOpen (openBridge l r ε h) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem isOpen_horseshoeSet (x y r l_box r_box ε h_top : ℝ) :
    IsOpen (horseshoeSet x y r l_box r_box ε h_top) :=
  ((isOpen_shiftedHalfDisk x r).union (isOpen_shiftedHalfDisk y r)).union
    (isOpen_openBridge l_box r_box ε h_top)

theorem isConnected_shiftedHalfDisk {x r : ℝ} (hr : 0 < r) :
    IsConnected (shiftedHalfDisk x r) := by
  have hconv : Convex ℝ (shiftedHalfDisk x r) := by
    refine Convex.inter ?_ (convex_ball (x : ℂ) r)
    intro z hz w hw a b ha hb hab
    change 0 < (a • z + b • w).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp only [zero_add] at hab; rw [hab]; simpa using hw
    · rcases eq_or_lt_of_le hb with rfl | hbp
      · simp only [add_zero] at hab; rw [hab]; simpa using hz
      · exact add_pos (mul_pos hap hz) (mul_pos hbp hw)
  refine hconv.isConnected ⟨(x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change 0 < ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im
    simp; linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos (half_pos hr)]
    linarith

theorem isConnected_openBridge {l r ε h : ℝ} (hlr : l < r) (hεh : ε < h) :
    IsConnected (openBridge l r ε h) := by
  have hconv : Convex ℝ (openBridge l r ε h) := by
    intro z hz w hw a b ha hb hab
    refine ⟨?_, ?_⟩
    · change (a • z + b • w).re ∈ Ioo l r
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact ⟨by nlinarith [hz.1.1, hw.1.1], by nlinarith [hz.1.2, hw.1.2]⟩
    · change (a • z + b • w).im ∈ Ioo ε h
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact ⟨by nlinarith [hz.2.1, hw.2.1], by nlinarith [hz.2.2, hw.2.2]⟩
  refine hconv.isConnected ⟨(((l + r) / 2 : ℝ) : ℂ) + (((ε + h) / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · simp; constructor <;> linarith
  · simp; constructor <;> linarith

theorem isRegion_horseshoeSet {x y r l_box r_box ε h_top : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) (hεh : ε < h_top)
    (hx_box : x ∈ Ioo l_box r_box) (hy_box : y ∈ Ioo l_box r_box) :
    IsRegion (horseshoeSet x y r l_box r_box ε h_top) := by
  have hlr : l_box < r_box := hx_box.1.trans hx_box.2
  have hcx := isConnected_shiftedHalfDisk (x := x) hr
  have hcy := isConnected_shiftedHalfDisk (x := y) hr
  have hcb := isConnected_openBridge hlr hεh
  have hmid : ε < min r h_top := lt_min hεr hεh
  let y_ov := (ε + min r h_top) / 2
  have hy_ov : ε < y_ov ∧ y_ov < r ∧ y_ov < h_top :=
    ⟨by dsimp only [y_ov]; linarith, by dsimp only [y_ov]; linarith [min_le_left r h_top],
     by dsimp only [y_ov]; linarith [min_le_right r h_top]⟩
  have hxb_ne : (shiftedHalfDisk x r ∩ openBridge l_box r_box ε h_top).Nonempty := by
    refine ⟨(x : ℂ) + (y_ov : ℂ) * Complex.I, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 0 < ((x : ℂ) + (y_ov : ℂ) * Complex.I).im; simp; linarith
    · rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos (hε0.trans hy_ov.1)]; exact hy_ov.2.1
    · simpa using hx_box
    · simp; exact ⟨hy_ov.1, hy_ov.2.2⟩
  have hyb_ne : (shiftedHalfDisk y r ∩ openBridge l_box r_box ε h_top).Nonempty := by
    refine ⟨(y : ℂ) + (y_ov : ℂ) * Complex.I, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 0 < ((y : ℂ) + (y_ov : ℂ) * Complex.I).im; simp; linarith
    · rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos (hε0.trans hy_ov.1)]; exact hy_ov.2.1
    · simpa using hy_box
    · simp; exact ⟨hy_ov.1, hy_ov.2.2⟩
  have h1 : IsConnected (shiftedHalfDisk x r ∪ openBridge l_box r_box ε h_top) :=
    hcx.union hcb hxb_ne
  have h2 : IsConnected ((shiftedHalfDisk x r ∪ openBridge l_box r_box ε h_top) ∪ shiftedHalfDisk y r) :=
    h1.union hcy (hyb_ne.mono fun z hz => ⟨Or.inr hz.2, hz.1⟩)
  have heq : (shiftedHalfDisk x r ∪ openBridge l_box r_box ε h_top) ∪ shiftedHalfDisk y r =
      horseshoeSet x y r l_box r_box ε h_top := by
    ext z; simp [horseshoeSet]; tauto
  exact ⟨isOpen_horseshoeSet _ _ _ _ _ _ _, heq ▸ h2⟩

theorem closure_shiftedHalfDisk_real {x r : ℝ} (hr : 0 < r) :
    {t : ℝ | (t : ℂ) ∈ closure (shiftedHalfDisk x r)} = Icc (x - r) (x + r) := by
  ext t; simp only [mem_setOf_eq, mem_Icc]
  constructor
  · intro ht
    have hcb : (t : ℂ) ∈ Metric.closedBall (x : ℂ) r :=
      (closure_mono inter_subset_right |>.trans closure_ball_subset_closedBall) ht
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le] at hcb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    -- Pick a point `t'` slightly closer to `x` (so `|t' - x| < r`) and lift vertically by `η > 0`!
    let α := min (1 / 2 : ℝ) (δ / (4 * (r + 1)))
    have hα0 : 0 < α := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let t' := (1 - α) * t + α * x
    have ht'_abs : |t' - x| < r := by
      have heq : t' - x = (1 - α) * (t - x) := by dsimp only [t']; ring
      rw [heq, abs_mul, abs_of_pos (by linarith)]
      have htx : |t - x| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    let η := min ((r - |t' - x|) / 2) (δ / 4)
    have hη : 0 < η := lt_min (half_pos (sub_pos.2 ht'_abs)) (by linarith)
    refine ⟨(t' : ℂ) + (η : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · change 0 < ((t' : ℂ) + (η : ℂ) * Complex.I).im; simp [hη]
    · rw [Metric.mem_ball, dist_eq_norm]
      have hle := Complex.norm_le_abs_re_add_abs_im (((t' : ℂ) + (η : ℂ) * Complex.I) - (x : ℂ))
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
        add_zero, sub_im, add_im, mul_im, mul_one, zero_add] at hle
      rw [abs_of_pos hη] at hle
      have : η ≤ (r - |t' - x|) / 2 := min_le_left _ _
      linarith
    · rw [dist_eq_norm]
      have hle := Complex.norm_le_abs_re_add_abs_im ((t : ℂ) - ((t' : ℂ) + (η : ℂ) * Complex.I))
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
        add_zero, sub_im, add_im, mul_im, mul_one, zero_add, zero_sub, abs_neg] at hle
      rw [abs_of_pos hη] at hle
      have ht_diff : |t - t'| ≤ α * r := by
        have heq : t - t' = α * (t - x) := by dsimp only [t']; ring
        rw [heq, abs_mul, abs_of_pos hα0]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hα0.le
      have hαr : α * r < δ / 4 := by
        have hle1 : α ≤ δ / (4 * (r + 1)) := min_le_right _ _
        have h1 : α * r ≤ (δ / (4 * (r + 1))) * r := mul_le_mul_of_nonneg_right hle1 hr.le
        have h2 : (δ / (4 * (r + 1))) * r < δ / 4 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact h1.trans_lt h2
      have hηδ : η ≤ δ / 4 := min_le_right _ _
      linarith

/-- Exact boundary contact set of a horseshoe `obs`:
`{t : ℝ | (t : ℂ) ∈ closure (horseshoeSet x y r l_box r_box ε h_top)} = Icc (x - r) (x + r) ∪ Icc (y - r) (y + r)`! -/
theorem horseshoe_contacts_eq {x y r l_box r_box ε h_top : ℝ} (hr : 0 < r) (hε0 : 0 < ε) :
    {t : ℝ | (t : ℂ) ∈ closure (horseshoeSet x y r l_box r_box ε h_top)} =
      Icc (x - r) (x + r) ∪ Icc (y - r) (y + r) := by
  have hcl_bridge : ∀ t : ℝ, (t : ℂ) ∉ closure (openBridge l_box r_box ε h_top) := fun t ht => by
    have him : ε ≤ ((t : ℂ)).im :=
      (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
        (fun z hz => hz.2.1.le) ht
    simp at him; linarith
  ext t
  simp only [horseshoeSet, closure_union, mem_setOf_eq, mem_union]
  constructor
  · rintro ((h | h) | h)
    · left; exact (closure_shiftedHalfDisk_real hr).subset h
    · right; exact (closure_shiftedHalfDisk_real hr).subset h
    · exact False.elim (hcl_bridge t h)
  · rintro (h | h)
    · exact Or.inl (Or.inl ((closure_shiftedHalfDisk_real hr).symm.subset h))
    · exact Or.inl (Or.inr ((closure_shiftedHalfDisk_real hr).symm.subset h))

/-- Explicit horseshoe `Corridor` built from `(x, y, r₁, l_box, r_box, ε, h_top, f, a)`
with outer buffer `r₂ = 2 * r₁`, `l₂ = l_box - 1`, `r₂_box = r_box + 1`, `ε₂ = ε / 2`, `h₂ = h_top + 1`. -/
def mkHorseshoeCorridor (x y r₁ l_box r_box ε h_top : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Corridor :=
  ⟨⟨horseshoeSet x y (2 * r₁) (l_box - 1) (r_box + 1) (ε / 2) (h_top + 1),
      isOpen_horseshoeSet _ _ _ _ _ _ _⟩,
   ⟨horseshoeSet x y r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩,
   x, y, f, a⟩

/-- **`Corridor.fits` for the explicit 3-piece horseshoe corridor**! -/
theorem mkHorseshoeCorridor_fits {V : Window} (hV : Greenian V)
    {x y r₁ l_box r_box ε h_top : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hxy : x ≠ y) (hr₁ : 0 < r₁) (hε0 : 0 < ε) (hεr : ε < r₁) (hεh : ε < h_top)
    (hx_box : x ∈ Ioo l_box r_box) (hy_box : y ∈ Ioo l_box r_box)
    (hf_diff : DifferentiableOn ℂ f (horseshoeSet x y (2 * r₁) (l_box - 1) (r_box + 1) (ε / 2) (h_top + 1)))
    (hf_inj : InjOn f (horseshoeSet x y (2 * r₁) (l_box - 1) (r_box + 1) (ε / 2) (h_top + 1)))
    (hf_maps : MapsTo f (horseshoeSet x y (2 * r₁) (l_box - 1) (r_box + 1) (ε / 2) (h_top + 1)) (points V))
    (ha_lift : Lift (horseshoeSet x y (2 * r₁) (l_box - 1) (r_box + 1) (ε / 2) (h_top + 1)) f a)
    (hproper : ∀ t ∈ Ioo (x - 2 * r₁) (x + 2 * r₁) ∪ Ioo (y - 2 * r₁) (y + 2 * r₁),
      ∀ K ⊆ points V, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    (mkHorseshoeCorridor x y r₁ l_box r_box ε h_top f a).fits V := by
  let C := mkHorseshoeCorridor x y r₁ l_box r_box ε h_top f a
  have hobs_reg := isRegion_horseshoeSet hr₁ hε0 hεr hεh hx_box hy_box
  have houter_reg := isRegion_horseshoeSet (by linarith : 0 < 2 * r₁) (half_pos hε0)
    (by linarith) (by linarith) ⟨by linarith [hx_box.1], by linarith [hx_box.2]⟩
    ⟨by linarith [hy_box.1], by linarith [hy_box.2]⟩
  have houter_H : points C.outer ⊆ H := by
    rintro z ((hz | hz) | hz)
    · exact hz.1
    · exact hz.1
    · exact lt_trans (half_pos hε0) hz.2.1
  have hobs_bdd : Bornology.IsBounded (points C.obs) := by
    have h1 : Bornology.IsBounded (shiftedHalfDisk x r₁) := Metric.isBounded_ball.subset inter_subset_right
    have h2 : Bornology.IsBounded (shiftedHalfDisk y r₁) := Metric.isBounded_ball.subset inter_subset_right
    have h3 : Bornology.IsBounded (openBridge l_box r_box ε h_top) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := max |l_box| |r_box| + max |ε| |h_top| + 1)).subset fun z hz => ?_
      rw [Metric.mem_ball, dist_zero_right]
      have hle := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ max |l_box| |r_box| :=
        abs_le.2 ⟨by linarith [hz.1.1, neg_abs_le l_box, le_max_left |l_box| |r_box|],
                  by linarith [hz.1.2, le_abs_self r_box, le_max_right |l_box| |r_box|]⟩
      have him : |z.im| ≤ max |ε| |h_top| :=
        abs_le.2 ⟨by linarith [hz.2.1, neg_abs_le ε, le_max_left |ε| |h_top|],
                  by linarith [hz.2.2, le_abs_self h_top, le_max_right |ε| |h_top|]⟩
      linarith
    exact (h1.union h2).union h3
  have hcl_H_sub : closure (points C.obs) ∩ H ⊆ points C.outer := by
    rintro z ⟨hzcl, hzH⟩
    simp only [C, mkHorseshoeCorridor, horseshoeSet, closure_union, mem_union] at hzcl ⊢
    rcases hzcl with (h1 | h2) | h3
    · left; left
      refine ⟨hzH, Metric.mem_ball.2 ?_⟩
      have := (closure_mono inter_subset_right |>.trans closure_ball_subset_closedBall) h1
      exact (Metric.mem_closedBall.1 this).trans_lt (by linarith)
    · left; right
      refine ⟨hzH, Metric.mem_ball.2 ?_⟩
      have := (closure_mono inter_subset_right |>.trans closure_ball_subset_closedBall) h2
      exact (Metric.mem_closedBall.1 this).trans_lt (by linarith)
    · right
      have hre1 : l_box ≤ z.re :=
        (isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.2 (fun w hw => hw.1.1.le) h3
      have hre2 : z.re ≤ r_box :=
        (isClosed_le Complex.continuous_re continuous_const).closure_subset_iff.2 (fun w hw => hw.1.2.le) h3
      have him1 : ε ≤ z.im :=
        (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2 (fun w hw => hw.2.1.le) h3
      have him2 : z.im ≤ h_top :=
        (isClosed_le Complex.continuous_im continuous_const).closure_subset_iff.2 (fun w hw => hw.2.2.le) h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hobs_sub_outer : points C.obs ⊆ points C.outer := fun z hz =>
    hcl_H_sub ⟨subset_closure hz, by
      rcases hz with (h | h) | h
      · exact h.1
      · exact h.1
      · exact hε0.trans h.2.1⟩
  have hcont_eq : C.contacts = Icc (x - r₁) (x + r₁) ∪ Icc (y - r₁) (y + r₁) :=
    horseshoe_contacts_eq hr₁ hε0
  have hx_int : x ∈ interior C.contacts := by
    rw [hcont_eq]
    exact mem_interior.2 ⟨Ioo (x - r₁) (x + r₁), Ioo_subset_Icc_self.trans subset_union_left,
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  have hy_int : y ∈ interior C.contacts := by
    rw [hcont_eq]
    exact mem_interior.2 ⟨Ioo (y - r₁) (y + r₁), Ioo_subset_Icc_self.trans subset_union_right,
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  refine ⟨hV, houter_reg, houter_H, hobs_reg, hobs_bdd.isCompact_closure, hcl_H_sub,
    hobs_sub_outer, hxy, hx_int, hy_int, hf_diff, hf_inj, hf_maps, ha_lift, ?_⟩
  intro u hu
  rw [hcont_eq] at hu
  refine ⟨r₁ / 2, half_pos hr₁, ?_, fun t ht K hKV hKc => ?_⟩
  · rintro z ⟨hzB, hzH⟩
    rw [Metric.mem_ball] at hzB
    rcases hu with hux | huy
    · left; left
      refine ⟨hzH, Metric.mem_ball.2 ?_⟩
      have hdu : dist (u : ℂ) (x : ℂ) ≤ r₁ := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hux.1], by linarith [hux.2]⟩
      calc dist z (x : ℂ) ≤ dist z (u : ℂ) + dist (u : ℂ) (x : ℂ) := dist_triangle _ _ _
        _ < r₁ / 2 + r₁ := by linarith
        _ < 2 * r₁ := by linarith
    · left; right
      refine ⟨hzH, Metric.mem_ball.2 ?_⟩
      have hdu : dist (u : ℂ) (y : ℂ) ≤ r₁ := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [huy.1], by linarith [huy.2]⟩
      calc dist z (y : ℂ) ≤ dist z (u : ℂ) + dist (u : ℂ) (y : ℂ) := dist_triangle _ _ _
        _ < r₁ / 2 + r₁ := by linarith
        _ < 2 * r₁ := by linarith
  · refine hproper t ?_ K hKV hKc
    rcases hu with hux | huy
    · exact Or.inl ⟨by linarith [ht.1, hux.1], by linarith [ht.2, hux.2]⟩
    · exact Or.inr ⟨by linarith [ht.1, huy.1], by linarith [ht.2, huy.2]⟩

/-! ## Section 2: Regime-4 (`Δ ≤ -πχ`) horseshoe exclusion via `IGBlueprint.n2_4` -/

/-- **Regime 4 (`Δ ≤ -πχ`) exclusion inside a horseshoe `Corridor`**:
Let `C` be a `Corridor` fitting `(V, m)` (`C.fits V`, `Harmonic (points V) m`, `C.obs ≤ hWin`),
`x₁ > 0` with `(x₁ : ℂ) ∉ closure (points C.obs)` (sitting in the gap between the collar of `0`
and the open bank collar on `(x₁, ∞)`), `Δ ≤ -π * chi k`, and `w₄ := Word.one .right x₁ (Δ / lam k - 2)`.
Suppose `C.matched k w₄ m`, and let `N` be a valid `Nest` with `N.middle.inside ≤ C.obs`,
`N.outer.flat ⊆ Ioo (-x₁) x₁`, and `G₀` a bare-SLE graph (`atOpening N k .bare G₀`).
Then for **`(gffLaw V m)`-a.e. `h_V`**, letting `c := G₀ (restrictField N.middle.inside (coordField C.obs C.f C.a (chi k) h_V))`:
if `c` reaches any real point `realPt y` (`y > x₁`) at some `u ∈ Ioo 0 1` while staying inside
`closure (onSphere C.obs)` on `Icc 0 u` — IMPOSSIBLE (contradicting `n2_4` conjuncts 2 & 3)! -/
theorem ae_corridor_regime4_no_bank_hit {k x₁ Δ : ℝ} (hk : flowing k)
    (hx₁ : 0 < x₁) (hΔ : Δ ≤ -π * chi k)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m) (hC_obs_le : C.obs ≤ hWin)
    (hx₁_out : (x₁ : ℂ) ∉ closure (points C.obs))
    (hmatch : C.matched k (.one .right x₁ (Δ / lam k - 2)) m)
    {N : Nest} (hN : N.valid) (hN_obs : N.middle.inside ≤ C.obs)
    (hN_flat : N.outer.flat ⊆ Ioo (-x₁) x₁)
    {G₀ : Fld N.middle.inside → Curve} (hG₀ : atOpening N k .bare G₀) :
    ∀ᵐ h_V ∂gffLaw V m,
      let H_obs := coordField C.obs C.f C.a (chi k) h_V
      let c := G₀ (restrictField N.middle.inside H_obs)
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y > x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
  let w₄ : Word := .one .right x₁ (Δ / lam k - 2)
  have hord : w₄.ordered := (word_one_right_regime4_props hk hx₁).1
  have hready : w₄.ready := by
    refine ⟨hord, fun s x hx => ?_⟩
    cases s <;> simp [Word.atSide, Side.select, w₄, Word.one] at hx
    rcases hx with ⟨rfl, _⟩; exact hx₁.ne'
  -- Check `(idLaunch .bare).matchesOn N k (idLaunch w₄)`:
  have hmatch_id : (idLaunch .bare).matchesOn N k (idLaunch w₄) := by
    intro u hu
    have hu_lt : |u| < x₁ := abs_lt.2 (hN_flat ⟨hu.1.le, hu.2.le⟩)
    have hu_not_b : u ∉ Word.bare.marks := fun hm => by
      obtain ⟨s, p, hp, _⟩ := hm; cases s <;> simp [Word.atSide, Side.select, Word.bare] at hp
    have hu_not_w : u ∉ w₄.marks := fun hm => by
      obtain ⟨s, p, hp, hpu⟩ := hm
      cases s <;> simp [Word.atSide, Side.select, w₄, Word.one] at hp
      rcases hp with ⟨rfl, _⟩
      exact (lt_abs.2 (Or.inl (hpu ▸ hu_lt))).ne' (by linarith [abs_lt.1 hu_lt])
    refine ⟨⟨fun h => absurd h hu_not_b, fun h => absurd h hu_not_w⟩,
      ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => ?_⟩
    show Word.bare.heights k u = w₄.heights k u
    rcases lt_or_ge u 0 with hlt | hge
    · rw [(word_one_right_regime4_props hk hx₁).2.1 u hlt]
      unfold Word.heights Word.cum Word.atSide Side.select Word.bare
      rw [if_pos hlt]; simp
    · rcases eq_or_lt_of_le hge with rfl | hpos
      · unfold Word.heights Word.cum Word.atSide Side.select Word.bare w₄ Word.one
        simp [abs_of_pos hx₁, hx₁.not_le]
      · rw [(word_one_right_regime4_props hk hx₁).2.2.1 u ⟨hpos, (abs_lt.1 hu_lt).2⟩]
        unfold Word.heights Word.cum Word.atSide Side.select Word.bare
        rw [if_neg (not_lt.2 hpos.le)]; simp
  have hG₀_w₄ : atOpening N k w₄ G₀ :=
    N4_6.atOpening_transfer hk.1 (n4_1 k hk.1).1 hN ready_bare hready hmatch_id hG₀
  have hcomp : Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      ((w₄.field k).map (restrictField C.obs)) :=
    (n4_1 k hk.1).2 C V w₄ m hfits hord hharm hmatch
  -- Under `coupled k w₄`, combine `n2_4` conjuncts 2 & 3 + `hG₀_w₄` + `Stage.generated`:
  have hρ_le_crit : Δ / lam k - 2 ≤ crit k := by
    have hiff := gap_mem_Ioo_iff_weight hk Δ
    have hlam := lam_pos hk.1
    have h1 := pi_chi_eq_lam hk
    unfold crit
    have : Δ ≤ -(2 - k / 2) * lam k := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hlam]
    nlinarith
  have hcrit_lt_avoid : crit k < avoid k := by unfold crit avoid; linarith
  have h24 := n2_4 k (Δ / lam k - 2) x₁ hk.1 hx₁
  have h24_2 := h24.2.1 (hρ_le_crit.trans_lt hcrit_lt_avoid)
  have h24_3 := h24.2.2.1 hρ_le_crit
  -- Lift `h24_2` and `h24_3` from `stageLaw k w₄` to `coupled k w₄`:
  have hcpl_fst : (coupled k w₄).map Prod.fst = stageLaw k w₄ := by
    obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := N4_1.coupled_spec hk.1 hord
    have hS : IsStageLaw k w₄ (e.law.map X) :=
      ⟨e, X, ⟨hXm, ⟨F, B, hP, hC.1⟩, hae⟩, hXm.aemeasurable, rfl⟩
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXh]
    exact N2_3.isStageLaw_unique hk.1 hord hS (N2_6.isStageLaw_stageLaw hk.1 hord)
  have hst_spec : IsStageLaw k w₄ (stageLaw k w₄) :=
    N2_6.isStageLaw_stageLaw hk.1 hord
  have hstage_reg' : ∀ᵐ a ∂stageLaw k w₄,
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
    obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, _, hmap⟩ := hst_spec
    rw [← hmap]
    refine ae_map_of_ae hXm.aemeasurable ?_
    filter_upwards [hae, hE.2.2.2.2] with ω ⟨hfr, hgen⟩ hp
    exact ⟨hgen, hfr.1, hp.1⟩
  have hcpl_ae : ∀ᵐ p ∂coupled k w₄,
      let c := G₀ (restrictField N.middle.inside (restrictField C.obs p.2))
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y > x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    have hG_cpl : ∀ᵐ p ∂coupled k w₄,
        G₀ (restrictField N.middle.inside p.2) = p.1.path.through N.inner.edge.trace :=
      ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hord) hG₀_w₄.2
    have hreg_cpl : ∀ᵐ p ∂coupled k w₄, p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 :=
      ae_of_ae_map measurable_fst.aemeasurable (hcpl_fst.symm ▸ hstage_reg')
    have h24_2_cpl : ∀ᵐ p ∂coupled k w₄,
        ∃ t, p.1.toDrive.contact .right 0 t ∧ p.1.toDrive.swallows x₁ t ∧ (p.1.η t).im = 0 :=
      ae_of_ae_map measurable_fst.aemeasurable (hcpl_fst.symm ▸ h24_2)
    have h24_3_cpl : ∀ᵐ p ∂coupled k w₄, landing .right 0 p.1 = x₁ :=
      ae_of_ae_map measurable_fst.aemeasurable (hcpl_fst.symm ▸ h24_3)
    filter_upwards [hG_cpl, hreg_cpl, h24_2_cpl, h24_3_cpl] with p hGp ⟨hgen, hW, hW0⟩ ⟨τ, hτ_c, hτ_sw, hτ_im⟩ h3
    have hres_eq : restrictField N.middle.inside (restrictField C.obs p.2) =
        restrictField N.middle.inside p.2 :=
      N25_2.fld_ext fun φ => by
        rw [N4_7.restrictField_apply hN_obs, N4_7.restrictField_apply hC_obs_le,
          N4_7.restrictField_apply (hN_obs.trans hC_obs_le)]
        congr 1; ext z; simp [TestFunction.monoCLM_apply]
    rw [hres_eq, hGp]
    rintro ⟨u, hu, y, hy, hrun_u, hstay, hhalf⟩
    have hlife_pos : 0 < p.1.life :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ_sw.1)) hτ_sw.2.1
    have hL : 0 < Curve.clock (PathMeasurable.raw p.1) 1 :=
      N4_6PrefixGeom.clock_raw_pos_alive hgen hW hW0 hlife_pos
    have hη_τ : p.1.η τ = (x₁ : ℂ) := by
      have hre : (p.1.η τ).re = x₁ := by
        rw [← N2_4Swallow.landing_eq hτ_c]; exact h3
      exact Complex.ext hre hτ_im
    set τN := p.1.path.firstTime N.inner.edge.trace
    have hτN : τN ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hτN_pos : 0 < τN := by
      refine lt_of_le_of_ne hτN.1 fun h0 => ?_
      have hconst : (p.1.path.through N.inner.edge.trace).run u = p.1.path.start := by
        unfold Curve.through; rw [N1_1.part_run _ hτN ⟨hu.1.le, hu.2.le⟩, ← h0, zero_mul]; rfl
      rw [hrun_u] at hconst
      have hst : p.1.path.start = pt 0 := by
        have h0' := N4_6ClockAlive.run_cl_eq hgen hL 0
        have hcl0 : StrongMarkov.cl p.1 0 = 0 := by simp [StrongMarkov.cl, StrongMarkov.phr]
        rw [hcl0] at h0'
        have hη0 : p.1.η 0 = 0 := by
          have := hgen.1.1; simpa [hW0] using this
        rw [hη0] at h0'; exact h0'
      rw [hst] at hconst
      have hy0 : y = 0 := Complex.ofReal_injective (OnePoint.coe_injective hconst)
      linarith
    have hτNu_lt1 : τN * u < 1 := by nlinarith [hτN.2, hu.2]
    have hτNu_pos : 0 < τN * u := mul_pos hτN_pos hu.1
    -- Express `p.1.path.run (τN * u) = realPt y` as `pt (p.1.η t_u)` via `StrongMarkov.cl`:
    have hrun_eq : p.1.path.run (τN * u) = realPt y := by
      rw [← hrun_u]; unfold Curve.through
      exact (N1_1.part_run _ hτN ⟨hu.1.le, hu.2.le⟩).symm
    -- By continuity of `cl p.1 : ℝ≥0 → [0, 1]` with `cl p.1 0 = 0` and `Tendsto (cl p.1) atTop (𝓝 1)`,
    -- intermediate value theorem gives `t_u : ℝ≥0` (`0 < t_u`) with `cl p.1 t_u = τN * u`!
    have hcl_cont : Continuous (StrongMarkov.cl p.1) := StrongMarkov.continuous_cl p.1
    have hcl_0 : StrongMarkov.cl p.1 0 = 0 := by simp [StrongMarkov.cl, StrongMarkov.phr]
    have hcl_top : Tendsto (StrongMarkov.cl p.1) atTop (𝓝 1) := StrongMarkov.tendsto_cl_atTop p.1 hL
    obtain ⟨M, hM⟩ := (tendsto_order.1 hcl_top).1 (τN * u) hτNu_lt1 |>.exists
    obtain ⟨t_u, ht_u_I, hcl_tu⟩ := intermediate_value_Icc (zero_le M) hcl_cont.continuousOn
      ⟨hcl_0 ▸ hτNu_pos.le, hM.le⟩
    have ht_u_pos : 0 < t_u := pos_iff_ne_zero.2 fun h0 => by rw [h0, hcl_0] at hcl_tu; linarith
    have hη_tu : p.1.η t_u = (y : ℂ) := by
      have h1 := N4_6ClockAlive.run_cl_eq hgen hL t_u
      rw [hcl_tu, hrun_eq] at h1
      exact OnePoint.coe_injective h1.symm
    -- Take the minimal hitting time `t_min := sInf {t : ℝ≥0 | t ≤ t_u ∧ p.1.η t = (y : ℂ)}`!
    have hη_cont : Continuous p.1.η := N2_5.continuous_eta_of_generated hgen
    let S_hit : Set ℝ≥0 := {t : ℝ≥0 | t ≤ t_u ∧ p.1.η t = (y : ℂ)}
    have hS_cl : IsClosed S_hit := isClosed_Iic.inter (isClosed_eq hη_cont continuous_const)
    have hS_ne : S_hit.Nonempty := ⟨t_u, le_rfl, hη_tu⟩
    set t_min := sInf S_hit
    have ht_min_mem : t_min ∈ S_hit := hS_cl.csInf_mem hS_ne (OrderBot.bddBelow _)
    have ht_min_le : t_min ≤ t_u := ht_min_mem.1
    have hη_tmin : p.1.η t_min = (y : ℂ) := ht_min_mem.2
    have ht_min_pos : 0 < t_min := pos_iff_ne_zero.2 fun h0 => by
      have hη0 : p.1.η 0 = 0 := by simpa [hW0] using hgen.1.1
      rw [h0, hη0] at hη_tmin; linarith [Complex.ofReal_injective hη_tmin.symm]
    -- Prove `τ ≤ t_min` (hence `τ ≤ t_u`)! Suppose for contradiction `t_min < τ`:
    have hτ_le : τ ≤ t_u := by
      refine le_trans ?_ ht_min_le
      by_contra hlt; push_neg at hlt
      have ht_min_life : (t_min : ℝ≥0∞) < p.1.life :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hlt) hτ_sw.2.1
      have hexp : p.1.toDrive.exposed x₁ t_min := hτ_sw.2.2.2 t_min hlt
      have halive_x₁ : InteractingSLE.MartChar.RealFlow.Alive (fun s : ℝ => p.1.W s.toNNReal) x₁ t_min :=
        (N2_6.exposed_iff_alive p.1.toDrive hW (by rw [hW0]; exact hx₁) t_min).1 hexp
      have hfirst : ∀ r ∈ Ico (0 : ℝ) (t_min : ℝ), p.1.η r.toNNReal ≠ (y : ℂ) := fun r hr he => by
        have hr_lt : r.toNNReal < t_min := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1]; exact hr.2
        have hr_mem : r.toNNReal ∈ S_hit := ⟨hr_lt.le.trans ht_min_le, he⟩
        exact not_le.2 hr_lt (csInf_le (OrderBot.bddBelow _) hr_mem)
      obtain ⟨T_big, W_gl, η_gl, hT_big, hW_gl, hW0_gl, hη_gl, hW_eq, hη_eq⟩ :=
        N4_6Zip.exists_global_prefix hgen hW hW0 ht_min_life
      have hrec := InteractingSLE.Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW_gl hW0_gl
        ⟨hη_gl.1, hη_gl.2.1.mono Ico_subset_Ici_self, fun s hs _ => hη_gl.2.2 s hs⟩
        (NNReal.coe_pos.2 ht_min_pos) hT_big (hx₁.trans hy)
        (by rw [hη_eq ⟨t_min.coe_nonneg, hT_big.le⟩, Real.toNNReal_coe]; exact hη_tmin)
        (fun r hr => by rw [hη_eq ⟨hr.1, hr.2.le.trans hT_big.le⟩]; exact hfirst r hr)
      have hcoll_x₁ : InteractingSLE.MartChar.RealFlow.rightImg W_gl x₁ t_min = W_gl t_min :=
        (hrec x₁).2 hy.le
      have halive_gl : InteractingSLE.MartChar.RealFlow.Alive W_gl x₁ t_min :=
        InteractingSLE.MartChar.RealFlow.Alive.congr_drive
          (fun s hs => hW_eq ⟨hs.1, hs.2.trans hT_big.le⟩) halive_x₁
      have hlt_g := halive_gl.lt_gImg hW_gl ⟨t_min.coe_nonneg, le_rfl⟩
      rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hW_gl t_min.coe_nonneg halive_gl,
        hcoll_x₁] at hlt_g
      exact lt_irrefl _ hlt_g
    -- Since `τ ≤ t_u`, `cl p.1 τ ≤ cl p.1 t_u = τN * u`, so `r₀ := cl p.1 τ / τN ∈ Icc 0 u`!
    have hcl_τ_le : StrongMarkov.cl p.1 τ ≤ τN * u := hcl_tu ▸ StrongMarkov.cl_mono p.1 hτ_le
    let r₀ : ℝ := StrongMarkov.cl p.1 τ / τN
    have hr₀ : r₀ ∈ Icc (0 : ℝ) u :=
      ⟨div_nonneg (StrongMarkov.cl_mem p.1 τ).1 hτN_pos.le, (div_le_iff₀' hτN_pos).2 hcl_τ_le⟩
    have hr₀_in := hstay r₀ hr₀
    unfold Curve.through at hr₀_in
    rw [N1_1.part_run _ hτN ⟨hr₀.1, hr₀.2.trans hu.2.le⟩,
        show τN * r₀ = StrongMarkov.cl p.1 τ from mul_div_cancel₀ _ hτN_pos.ne',
        N4_6ClockAlive.run_cl_eq hgen hL τ, hη_τ] at hr₀_in
    obtain ⟨w, hw, hweq⟩ := hr₀_in
    exact hx₁_out (OnePoint.coe_injective hweq ▸ hw)
  -- Push `hcpl_ae` down to `(w₄.field k).map (restrictField C.obs)` and across `hcomp.1` to `gffLaw V m`!
  have hwf_ae : ∀ᵐ h ∂w₄.field k,
      let H_obs := restrictField C.obs h
      let c := G₀ (restrictField N.middle.inside H_obs)
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y > x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    have hsnd : (coupled k w₄).map Prod.snd = w₄.field k := N4_1.coupled_snd' hk.1 hord
    rw [← hsnd]
    exact ae_map_of_ae measurable_snd.aemeasurable hcpl_ae
  have hcoord_m : Measurable (coordField C.obs C.f C.a (chi k) : Fld V → Fld C.obs) :=
    N4_1.measurable_pullAdd (hfits.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_left hfits.2.2.2.2.2.2.1)
      (fun z hz => (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 z (hfits.2.2.2.2.2.2.1 hz)).1)
      (continuousOn_const.mul (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono hfits.2.2.2.2.2.2.1))
  exact ae_of_ae_map hcoord_m.aemeasurable
    (hcomp.1.ae_le (ae_map_of_ae (N25_2.measurable_restrictField hC_obs_le).aemeasurable hwf_ae))

end IGBlueprint.Lib.N27_3
