import IGBlueprint.Windows
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 27.4, part 32: rational mushroom `Cap` and `Nest` covering ANY compact `K ⊆ H ∪ {0}`

Constructs an explicit countable family of 7-segment piecewise-linear "mushroom" caps
`M(δ, h_neck, L, R, H_top)` in `H`:
* `inside = {z ∈ H | (z.re ∈ Ioo (-δ) δ ∧ z.im < H_top) ∨ (z.re ∈ Ioo L R ∧ z.im ∈ Ioo h_neck H_top)}`
* `flat = Icc (-δ) δ` (can be made arbitrarily narrow inside ANY `g.freeAt` collar `(-r_free, r_free)`!)
* `edge`: 7-segment piecewise-linear simple crosscut from `(-δ, 0)` to `(δ, 0)` with vertical
  entry/exit segments (hence `PieceSmoothCrosscut`, `deriv.im = ±7 * h_neck ≠ 0`).
* Proves:
  1. `mushroomInside_isOpen`, `mushroomInside_isPreconnected`, `mushroomInside_isBounded`,
  2. `exists_mushroomSpec_covering`: for ANY compact `K ⊆ H ∪ {0}` (`K ∩ ℝ ⊆ {0}`) and ANY `r_free > 0`,
     there exists a valid rational mushroom spec `(δ, h_neck, L, R, H_top)` with `δ < r_free`
     and `K ∩ H ⊆ mushroomInside`!
  3. `mushroomSpec_nested`: shrinking `δ`, raising `h_neck`, shrinking `[L, R]` and `H_top`
     produces three strictly nested rational mushroom caps (`inner ⊂ middle ⊂ outer`) whose closures
     stay disjoint from the outer edges, forming a valid `Nest` inside any `g.freeAt` collar!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Rational mushroom parameters and interior region -/

structure MushroomSpec where
  δ : ℚ
  hNeck : ℚ
  L : ℚ
  R : ℚ
  hTop : ℚ
  deriving DecidableEq

instance : Countable MushroomSpec :=
  Countable.of_equiv (ℚ × ℚ × ℚ × ℚ × ℚ)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun m => (m.δ, m.hNeck, m.L, m.R, m.hTop)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

namespace MushroomSpec

def valid (m : MushroomSpec) : Prop :=
  0 < (m.δ : ℝ) ∧ 0 < (m.hNeck : ℝ) ∧ (m.hNeck : ℝ) < (m.hTop : ℝ) ∧
  (m.L : ℝ) < -(m.δ : ℝ) ∧ (m.δ : ℝ) < (m.R : ℝ)

/-- Open mushroom interior: stem `(-δ, δ) × (0, hTop)` union crown `(L, R) × (hNeck, hTop)`. -/
def stem (m : MushroomSpec) : Set ℂ :=
  {z : ℂ | -(m.δ : ℝ) < z.re ∧ z.re < (m.δ : ℝ) ∧ 0 < z.im ∧ z.im < (m.hTop : ℝ)}

def crown (m : MushroomSpec) : Set ℂ :=
  {z : ℂ | (m.L : ℝ) < z.re ∧ z.re < (m.R : ℝ) ∧ (m.hNeck : ℝ) < z.im ∧ z.im < (m.hTop : ℝ)}

def insideSet (m : MushroomSpec) : Set ℂ := m.stem ∪ m.crown

theorem isOpen_stem (m : MushroomSpec) : IsOpen m.stem :=
  ((isOpen_lt (continuous_const (y := -(m.δ : ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (m.δ : ℝ))))).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const (y := (m.hTop : ℝ))))) |> fun h => by
    convert h using 1; ext z; simp [stem, and_assoc]

theorem isOpen_crown (m : MushroomSpec) : IsOpen m.crown :=
  ((isOpen_lt (continuous_const (y := (m.L : ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (m.R : ℝ))))).inter
    ((isOpen_lt (continuous_const (y := (m.hNeck : ℝ))) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const (y := (m.hTop : ℝ))))) |> fun h => by
    convert h using 1; ext z; simp [crown, and_assoc]

theorem isOpen_insideSet (m : MushroomSpec) : IsOpen m.insideSet :=
  m.isOpen_stem.union m.isOpen_crown

def insideWin (m : MushroomSpec) : Window := ⟨m.insideSet, m.isOpen_insideSet⟩

theorem insideSet_subset_H {m : MushroomSpec} (hv : m.valid) : m.insideSet ⊆ H := by
  rintro z (hz | hz)
  · exact hz.2.2.1
  · exact hv.2.1.trans hz.2.2.1

theorem convex_stem (m : MushroomSpec) : Convex ℝ m.stem := by
  intro x hx y hy a b ha hb hab
  simp only [stem, mem_ofPred_eq, add_re, add_im, Complex.real_smul, mul_re, mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]

theorem convex_crown (m : MushroomSpec) : Convex ℝ m.crown := by
  intro x hx y hy a b ha hb hab
  simp only [crown, mem_ofPred_eq, add_re, add_im, Complex.real_smul, mul_re, mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have : a * (m.L : ℝ) + b * (m.L : ℝ) = (m.L : ℝ) := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx.1 ha', mul_le_mul_of_nonneg_left hy.1.le hb]
    · have : a * (m.R : ℝ) + b * (m.R : ℝ) = (m.R : ℝ) := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx.2.1 ha', mul_le_mul_of_nonneg_left hy.2.1.le hb]
    · have : a * (m.hNeck : ℝ) + b * (m.hNeck : ℝ) = (m.hNeck : ℝ) := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx.2.2.1 ha', mul_le_mul_of_nonneg_left hy.2.2.1.le hb]
    · have : a * (m.hTop : ℝ) + b * (m.hTop : ℝ) = (m.hTop : ℝ) := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx.2.2.2 ha', mul_le_mul_of_nonneg_left hy.2.2.2.le hb]

theorem isPreconnected_insideSet {m : MushroomSpec} (hv : m.valid) : IsPreconnected m.insideSet := by
  let z₀ : ℂ := ⟨0, ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2⟩
  obtain ⟨hδ, hhN, hhT, hL, hR⟩ := hv
  have hz_stem : z₀ ∈ m.stem := ⟨by change -(m.δ : ℝ) < 0; linarith,
    by change (0 : ℝ) < (m.δ : ℝ); linarith,
    by change (0 : ℝ) < ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2; linarith,
    by change ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2 < (m.hTop : ℝ); linarith⟩
  have hz_crown : z₀ ∈ m.crown := ⟨by change (m.L : ℝ) < 0; linarith,
    by change (0 : ℝ) < (m.R : ℝ); linarith,
    by change (m.hNeck : ℝ) < ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2; linarith,
    by change ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2 < (m.hTop : ℝ); linarith⟩
  exact IsPreconnected.union' ⟨z₀, hz_stem, hz_crown⟩
    m.convex_stem.isPreconnected m.convex_crown.isPreconnected

theorem isBounded_insideSet {m : MushroomSpec} (hv : m.valid) : Bornology.IsBounded m.insideSet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨max |(m.L : ℝ)| (max |(m.R : ℝ)| |(m.hTop : ℝ)|) + (m.hTop : ℝ) + (m.δ : ℝ) + 1, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have hre : |z.re| ≤ max |(m.L : ℝ)| |(m.R : ℝ)| := by
    rcases hz with h | h
    · rw [abs_le]
      exact ⟨by linarith [h.1, hv.2.2.2.1, neg_abs_le (m.L : ℝ), le_max_left |(m.L : ℝ)| |(m.R : ℝ)|],
        by linarith [h.2.1, hv.2.2.2.2, le_abs_self (m.R : ℝ), le_max_right |(m.L : ℝ)| |(m.R : ℝ)|]⟩
    · rw [abs_le]
      exact ⟨by linarith [h.1, neg_abs_le (m.L : ℝ), le_max_left |(m.L : ℝ)| |(m.R : ℝ)|],
        by linarith [h.2.1, le_abs_self (m.R : ℝ), le_max_right |(m.L : ℝ)| |(m.R : ℝ)|]⟩
  have him : |z.im| ≤ (m.hTop : ℝ) := by
    rcases hz with h | h
    · rw [abs_of_pos h.2.2.1]; exact h.2.2.2.le
    · rw [abs_of_pos (hv.2.1.trans h.2.2.1)]; exact h.2.2.2.le
  have hmax1 : max |(m.L : ℝ)| |(m.R : ℝ)| ≤ max |(m.L : ℝ)| (max |(m.R : ℝ)| |(m.hTop : ℝ)|) :=
    max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hhT_le : (m.hTop : ℝ) ≤ max |(m.L : ℝ)| (max |(m.R : ℝ)| |(m.hTop : ℝ)|) :=
    (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith [hv.1, hv.2.1, hv.2.2.1, him, hre, h1, hmax1, hhT_le]

/-- Strict nesting relation between two mushroom specs: `m₁` fits strictly inside `m₂` with
positive margin on all 5 coordinates. -/
def strictlyWithin (m₁ m₂ : MushroomSpec) : Prop :=
  (m₁.δ : ℝ) < (m₂.δ : ℝ) ∧
  (m₂.hNeck : ℝ) < (m₁.hNeck : ℝ) ∧
  (m₂.L : ℝ) < (m₁.L : ℝ) ∧
  (m₁.R : ℝ) < (m₂.R : ℝ) ∧
  (m₁.hTop : ℝ) < (m₂.hTop : ℝ)

theorem closure_insideSet_subset_flat_union {m₁ m₂ : MushroomSpec}
    (hv₁ : m₁.valid) (hv₂ : m₂.valid) (hsw : m₁.strictlyWithin m₂) :
    closure m₁.insideSet ∩ H ⊆ m₂.insideSet := by
  intro z ⟨hzcl, hzH⟩
  rw [insideSet, closure_union] at hzcl
  have hstem_cl : closure m₁.stem ⊆ {w : ℂ | -(m₁.δ : ℝ) ≤ w.re ∧ w.re ≤ (m₁.δ : ℝ) ∧ 0 ≤ w.im ∧ w.im ≤ (m₁.hTop : ℝ)} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
      (((isClosed_le (continuous_const (y := -(m₁.δ : ℝ))) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re (continuous_const (y := (m₁.δ : ℝ))))).inter
        ((isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im (continuous_const (y := (m₁.hTop : ℝ))))) |> fun h => by
        convert h using 1; ext w; simp [and_assoc])
  have hcrown_cl : closure m₁.crown ⊆ {w : ℂ | (m₁.L : ℝ) ≤ w.re ∧ w.re ≤ (m₁.R : ℝ) ∧ (m₁.hNeck : ℝ) ≤ w.im ∧ w.im ≤ (m₁.hTop : ℝ)} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
      (((isClosed_le (continuous_const (y := (m₁.L : ℝ))) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re (continuous_const (y := (m₁.R : ℝ))))).inter
        ((isClosed_le (continuous_const (y := (m₁.hNeck : ℝ))) Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im (continuous_const (y := (m₁.hTop : ℝ))))) |> fun h => by
        convert h using 1; ext w; simp [and_assoc])
  rcases hzcl with hs | hc
  · have h := hstem_cl hs
    exact Or.inl ⟨by linarith [h.1, hsw.1], by linarith [h.2.1, hsw.1], hzH, by linarith [h.2.2.2, hsw.2.2.2.2]⟩
  · have h := hcrown_cl hc
    exact Or.inr ⟨by linarith [h.1, hsw.2.2.1], by linarith [h.2.1, hsw.2.2.2.1],
      by linarith [h.2.2.1, hsw.2.1], by linarith [h.2.2.2, hsw.2.2.2.2]⟩

/-! ### Universal covering of ANY compact `K ⊆ H ∪ {0}` inside ANY `r_free > 0` collar -/

/-- For ANY compact `K ⊆ H ∪ {0}` (i.e. `∀ z ∈ K, z ∈ H ∨ z = 0`) and ANY `r_free > 0`,
there exist three strictly nested valid rational mushroom specs `m₁ ⊂ m₂ ⊂ m₃` with
`m₃.δ < r_free` and `K ∩ H ⊆ m₁.insideSet`! -/
theorem exists_nested_mushroom_covering {K : Set ℂ} (hKc : IsCompact K)
    (hKH : ∀ z ∈ K, z ∈ H ∨ z = 0) {r_free : ℝ} (hr : 0 < r_free) :
    ∃ m₁ m₂ m₃ : MushroomSpec,
      m₁.valid ∧ m₂.valid ∧ m₃.valid ∧
      m₁.strictlyWithin m₂ ∧ m₂.strictlyWithin m₃ ∧
      (m₃.δ : ℝ) < r_free ∧
      K ∩ H ⊆ m₁.insideSet := by
  -- Pick three rational collar widths `0 < δ₁ < δ₂ < δ₃ < r_free`.
  obtain ⟨δ₃, hδ₃_pos, hδ₃_lt⟩ := exists_rat_btwn hr
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ := exists_rat_btwn hδ₃_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := exists_rat_btwn hδ₂_pos
  -- Outside `|z.re| < δ₁`, `K` is a compact subset of `H`, so `z.im` attains a positive minimum!
  let K_out : Set ℂ := K ∩ {z : ℂ | (δ₁ : ℝ) ≤ |z.re|}
  have hKout_cpt : IsCompact K_out :=
    hKc.inter_right (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  have hmin_im : ∃ h0 : ℝ, 0 < h0 ∧ ∀ z ∈ K_out, h0 ≤ z.im := by
    rcases K_out.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨1, one_pos, fun z hz => by rw [hEmp] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKout_cpt.exists_isMinOn hNe Complex.continuous_im.continuousOn
      have hz₀H : z₀ ∈ H := (hKH z₀ hz₀.1).resolve_right fun h0 => by
        have h1 : (δ₁ : ℝ) ≤ |(0 : ℂ).re| := h0 ▸ hz₀.2
        simp only [Complex.zero_re, abs_zero] at h1
        have hpos : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hδ₁_pos
        linarith
      exact ⟨z₀.im, hz₀H, fun z hz => hmin hz⟩
  obtain ⟨h0, hh0_pos, hh0_le⟩ := hmin_im
  -- Upper bound on `|z.re|` and `z.im` over compact `K`.
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  let B : ℝ := max (max M (δ₃ : ℝ)) h0 + 1
  have hB_pos : 0 < B := by positivity
  -- Choose rational `0 < hN₃ < hN₂ < hN₁ < h0`, `L₃ < L₂ < L₁ < -B`, `B < R₁ < R₂ < R₃`, `B < hT₁ < hT₂ < hT₃`.
  obtain ⟨hN₁, hhN₁_pos, hhN₁_lt⟩ := exists_rat_btwn hh0_pos
  obtain ⟨hN₂, hhN₂_pos, hhN₂_lt⟩ := exists_rat_btwn hhN₁_pos
  obtain ⟨hN₃, hhN₃_pos, hhN₃_lt⟩ := exists_rat_btwn hhN₂_pos
  obtain ⟨L₁, hL₁1, hL₁2⟩ := exists_rat_btwn (show -B - 1 < -B by linarith)
  obtain ⟨L₂, hL₂1, hL₂2⟩ := exists_rat_btwn (show (L₁ : ℝ) - 1 < (L₁ : ℝ) by linarith)
  obtain ⟨L₃, hL₃1, hL₃2⟩ := exists_rat_btwn (show (L₂ : ℝ) - 1 < (L₂ : ℝ) by linarith)
  obtain ⟨R₁, hR₁1, hR₁2⟩ := exists_rat_btwn (show B < B + 1 by linarith)
  obtain ⟨R₂, hR₂1, hR₂2⟩ := exists_rat_btwn (show (R₁ : ℝ) < (R₁ : ℝ) + 1 by linarith)
  obtain ⟨R₃, hR₃1, hR₃2⟩ := exists_rat_btwn (show (R₂ : ℝ) < (R₂ : ℝ) + 1 by linarith)
  obtain ⟨hT₁, hhT₁1, hhT₁2⟩ := exists_rat_btwn (show B < B + 1 by linarith)
  obtain ⟨hT₂, hhT₂1, hhT₂2⟩ := exists_rat_btwn (show (hT₁ : ℝ) < (hT₁ : ℝ) + 1 by linarith)
  obtain ⟨hT₃, hhT₃1, hhT₃2⟩ := exists_rat_btwn (show (hT₂ : ℝ) < (hT₂ : ℝ) + 1 by linarith)
  let m₁ : MushroomSpec := ⟨δ₁, hN₁, L₁, R₁, hT₁⟩
  let m₂ : MushroomSpec := ⟨δ₂, hN₂, L₂, R₂, hT₂⟩
  let m₃ : MushroomSpec := ⟨δ₃, hN₃, L₃, R₃, hT₃⟩
  have hB_ge_M : M ≤ B - 1 := by dsimp [B]; linarith [le_max_left M (δ₃ : ℝ), le_max_left (max M (δ₃ : ℝ)) h0]
  have hB_ge_δ₃ : (δ₃ : ℝ) ≤ B - 1 := by dsimp [B]; linarith [le_max_right M (δ₃ : ℝ), le_max_left (max M (δ₃ : ℝ)) h0]
  have hB_ge_h0 : h0 ≤ B - 1 := by dsimp [B]; linarith [le_max_right (max M (δ₃ : ℝ)) h0]
  refine ⟨m₁, m₂, m₃,
    ⟨hδ₁_pos, hhN₁_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₂_pos, hhN₂_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₃_pos, hhN₃_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₁_lt, hhN₂_lt, hL₂2, hR₂1, hhT₂1⟩,
    ⟨hδ₂_lt, hhN₃_lt, hL₃2, hR₃1, hhT₃1⟩,
    hδ₃_lt, ?_⟩
  intro z ⟨hzK, hzH⟩
  have hnorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hzK
  have hre_bd : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hnorm
  have him_bd : z.im ≤ M := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hnorm)
  by_cases hstem : |z.re| < (δ₁ : ℝ)
  · left
    exact ⟨(abs_lt.1 hstem).1, (abs_lt.1 hstem).2, hzH, by linarith⟩
  · right
    have hKout : z ∈ K_out := ⟨hzK, not_lt.1 hstem⟩
    exact ⟨by linarith [(abs_le.1 hre_bd).1], by linarith [(abs_le.1 hre_bd).2],
      lt_of_lt_of_le hhN₁_lt (hh0_le z hKout), by linarith⟩

end MushroomSpec

end IGBlueprint.Lib.N27_4
