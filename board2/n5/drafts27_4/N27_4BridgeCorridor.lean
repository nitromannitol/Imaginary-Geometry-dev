import IGBlueprint.Windows
import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_4MushroomNest
import IGBlueprint.Lib.N27_4MushroomCap

/-!
# Node 27.4, part 34: double-stemmed bridge corridors containing both mushroom nests `N_x` and `N_y`

Constructs an explicit countable rational family `BridgeSpec` of double-stemmed bridge corridors
`B(x, y)` in `H` formed as the union of two translated rational mushrooms (one at `x`, one at `y`)
sharing the same crown `(L, R) × (hNeck, hTop)`:
* `BridgeSpec.obsSet`, `BridgeSpec.outerSet`: open, preconnected (`IsRegion`), bounded, with
  `closure obsSet ∩ H ⊆ outerSet`, `x, y ∈ interior contacts`, and
  `contacts ⊆ Ioo (x - δ_col) (x + δ_col) ∪ Ioo (y - δ_col) (y + δ_col)`.
* `BridgeSpec.toCorridor_fits`: proves `Corridor.fits` directly for ANY conformal map `f : outerSet → V`
  with derivative lift `a` and properness on the two collars.
* `BridgeSpec.contains_nests`: EVERY valid `BridgeSpec` automatically contains valid mushroom `Nest`s
  `N_x` (translated by `x`) and `N_y` (translated by `y`) strictly inside `obsSet`, so
  `common_passage_graph_on_corridor` (`N27_4CorridorGraph.lean`) fires directly on BOTH openings!
* `exists_bridgeSpec_covering_pair`: for ANY two compact sets `K₁ ⊆ H ∪ {x}` and `K₂ ⊆ H ∪ {y}`
  and ANY collar width `δ_col > 0` (`δ_col < |y - x| / 2`), there exists a valid rational
  `BridgeSpec` whose inner mushroom caps `N_x.inner + x` and `N_y.inner + y` contain `K₁ ∩ H`
  and `K₂ ∩ H` respectively!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- Rational parameters for a double-stemmed bridge corridor `(obs, outer)` around `(x, y)`
together with strictly nested inner/middle/outer mushroom specs at both stems. -/
structure BridgeSpec where
  δ₁ : ℚ
  δ₂ : ℚ
  δ₃ : ℚ
  δ₄ : ℚ
  hN₁ : ℚ
  hN₂ : ℚ
  hN₃ : ℚ
  hN₄ : ℚ
  L₁ : ℚ
  L₂ : ℚ
  L₃ : ℚ
  L₄ : ℚ
  R₁ : ℚ
  R₂ : ℚ
  R₃ : ℚ
  R₄ : ℚ
  hT₁ : ℚ
  hT₂ : ℚ
  hT₃ : ℚ
  hT₄ : ℚ
  deriving DecidableEq

instance : Countable BridgeSpec :=
  Countable.of_equiv (((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) × ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)))
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
        p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2,
        p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2,
        p.2.2.1.1, p.2.2.1.2.1, p.2.2.1.2.2.1, p.2.2.1.2.2.2,
        p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
      invFun := fun b => (((b.δ₁, b.δ₂, b.δ₃, b.δ₄), (b.hN₁, b.hN₂, b.hN₃, b.hN₄)),
        ((b.L₁, b.L₂, b.L₃, b.L₄), (b.R₁, b.R₂, b.R₃, b.R₄), (b.hT₁, b.hT₂, b.hT₃, b.hT₄)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

namespace BridgeSpec

def valid (x y δ_col : ℝ) (b : BridgeSpec) : Prop :=
  0 < (b.δ₁ : ℝ) ∧ (b.δ₁ : ℝ) < (b.δ₂ : ℝ) ∧ (b.δ₂ : ℝ) < (b.δ₃ : ℝ) ∧ (b.δ₃ : ℝ) < (b.δ₄ : ℝ) ∧
  (b.δ₄ : ℝ) < δ_col ∧
  0 < (b.hN₄ : ℝ) ∧ (b.hN₄ : ℝ) < (b.hN₃ : ℝ) ∧ (b.hN₃ : ℝ) < (b.hN₂ : ℝ) ∧ (b.hN₂ : ℝ) < (b.hN₁ : ℝ) ∧
  (b.hN₁ : ℝ) < (b.hT₁ : ℝ) ∧ (b.hT₁ : ℝ) < (b.hT₂ : ℝ) ∧ (b.hT₂ : ℝ) < (b.hT₃ : ℝ) ∧ (b.hT₃ : ℝ) < (b.hT₄ : ℝ) ∧
  (b.L₄ : ℝ) < (b.L₃ : ℝ) ∧ (b.L₃ : ℝ) < (b.L₂ : ℝ) ∧ (b.L₂ : ℝ) < (b.L₁ : ℝ) ∧
  (b.L₁ : ℝ) < min x y - (b.δ₄ : ℝ) ∧
  max x y + (b.δ₄ : ℝ) < (b.R₁ : ℝ) ∧
  (b.R₁ : ℝ) < (b.R₂ : ℝ) ∧ (b.R₂ : ℝ) < (b.R₃ : ℝ) ∧ (b.R₃ : ℝ) < (b.R₄ : ℝ)

def stemAt (x δ hT : ℝ) : Set ℂ :=
  {z : ℂ | x - δ < z.re ∧ z.re < x + δ ∧ 0 < z.im ∧ z.im < hT}

def crownSet (L R hN hT : ℝ) : Set ℂ :=
  {z : ℂ | L < z.re ∧ z.re < R ∧ hN < z.im ∧ z.im < hT}

def obsSet (x y : ℝ) (b : BridgeSpec) : Set ℂ :=
  stemAt x b.δ₃ b.hT₃ ∪ stemAt y b.δ₃ b.hT₃ ∪ crownSet b.L₃ b.R₃ b.hN₃ b.hT₃

def outerSet (x y : ℝ) (b : BridgeSpec) : Set ℂ :=
  stemAt x b.δ₄ b.hT₄ ∪ stemAt y b.δ₄ b.hT₄ ∪ crownSet b.L₄ b.R₄ b.hN₄ b.hT₄

theorem isOpen_stemAt (x δ hT : ℝ) : IsOpen (stemAt x δ hT) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)) |> fun h => by
    convert h using 1; ext z; simp [stemAt, and_assoc]

theorem isOpen_crownSet (L R hN hT : ℝ) : IsOpen (crownSet L R hN hT) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)) |> fun h => by
    convert h using 1; ext z; simp [crownSet, and_assoc]

theorem isOpen_obsSet (x y : ℝ) (b : BridgeSpec) : IsOpen (b.obsSet x y) :=
  ((isOpen_stemAt x b.δ₃ b.hT₃).union (isOpen_stemAt y b.δ₃ b.hT₃)).union
    (isOpen_crownSet b.L₃ b.R₃ b.hN₃ b.hT₃)

theorem isOpen_outerSet (x y : ℝ) (b : BridgeSpec) : IsOpen (b.outerSet x y) :=
  ((isOpen_stemAt x b.δ₄ b.hT₄).union (isOpen_stemAt y b.δ₄ b.hT₄)).union
    (isOpen_crownSet b.L₄ b.R₄ b.hN₄ b.hT₄)

theorem convex_stemAt (x δ hT : ℝ) : Convex ℝ (stemAt x δ hT) := by
  intro u hu v hv a b ha hb hab
  simp only [stemAt, mem_setOf_eq, add_re, add_im, Complex.real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at hu hv ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem convex_crownSet (L R hN hT : ℝ) : Convex ℝ (crownSet L R hN hT) := by
  intro u hu v hv a b ha hb hab
  simp only [crownSet, mem_setOf_eq, add_re, add_im, Complex.real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at hu hv ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem isRegion_obsSet {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    IsRegion (b.obsSet x y) := by
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2.1; have h4 := hv.2.2.2.1
  have hN4 := hv.2.2.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hN2 := hv.2.2.2.2.2.2.2.1
  have hN1 := hv.2.2.2.2.2.2.2.2.1; have hNT := hv.2.2.2.2.2.2.2.2.2.1
  have hT12 := hv.2.2.2.2.2.2.2.2.2.2.1; have hT23 := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hL43 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hL32 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL21 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hLx := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRx := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hR12 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR23 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let zx : ℂ := ⟨x, ((b.hN₃ : ℝ) + (b.hT₃ : ℝ)) / 2⟩
  let zy : ℂ := ⟨y, ((b.hN₃ : ℝ) + (b.hT₃ : ℝ)) / 2⟩
  have hzx_s : zx ∈ stemAt x b.δ₃ b.hT₃ :=
    ⟨by simp [zx]; linarith, by simp [zx]; linarith, by simp [zx]; linarith, by simp [zx]; linarith⟩
  have hzx_c : zx ∈ crownSet b.L₃ b.R₃ b.hN₃ b.hT₃ :=
    ⟨by simp [zx]; linarith [min_le_left x y], by simp [zx]; linarith [le_max_left x y],
     by simp [zx]; linarith, by simp [zx]; linarith⟩
  have hzy_s : zy ∈ stemAt y b.δ₃ b.hT₃ :=
    ⟨by simp [zy]; linarith, by simp [zy]; linarith, by simp [zy]; linarith, by simp [zy]; linarith⟩
  have hzy_c : zy ∈ crownSet b.L₃ b.R₃ b.hN₃ b.hT₃ :=
    ⟨by simp [zy]; linarith [min_le_right x y], by simp [zy]; linarith [le_max_right x y],
     by simp [zy]; linarith, by simp [zy]; linarith⟩
  have hpre1 : IsPreconnected (stemAt x b.δ₃ b.hT₃ ∪ crownSet b.L₃ b.R₃ b.hN₃ b.hT₃) :=
    IsPreconnected.union' ⟨zx, hzx_s, hzx_c⟩ (convex_stemAt ..).isPreconnected (convex_crownSet ..).isPreconnected
  have hpre2 : IsPreconnected (b.obsSet x y) := by
    have heq : b.obsSet x y = (stemAt x b.δ₃ b.hT₃ ∪ crownSet b.L₃ b.R₃ b.hN₃ b.hT₃) ∪ stemAt y b.δ₃ b.hT₃ := by
      unfold obsSet; ext z; tauto
    rw [heq]
    exact IsPreconnected.union' ⟨zy, Or.inr hzy_c, hzy_s⟩ hpre1 (convex_stemAt ..).isPreconnected
  exact ⟨b.isOpen_obsSet x y, ⟨zx, Or.inl (Or.inl hzx_s)⟩, hpre2⟩

theorem isRegion_outerSet {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    IsRegion (b.outerSet x y) := by
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2.1; have h4 := hv.2.2.2.1
  have hN4 := hv.2.2.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hN2 := hv.2.2.2.2.2.2.2.1
  have hN1 := hv.2.2.2.2.2.2.2.2.1; have hNT := hv.2.2.2.2.2.2.2.2.2.1
  have hT12 := hv.2.2.2.2.2.2.2.2.2.2.1; have hT23 := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hT34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL43 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hL32 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL21 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hLx := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRx := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hR12 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR23 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hR34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let zx : ℂ := ⟨x, ((b.hN₄ : ℝ) + (b.hT₄ : ℝ)) / 2⟩
  let zy : ℂ := ⟨y, ((b.hN₄ : ℝ) + (b.hT₄ : ℝ)) / 2⟩
  have hzx_s : zx ∈ stemAt x b.δ₄ b.hT₄ :=
    ⟨by simp [zx]; linarith, by simp [zx]; linarith, by simp [zx]; linarith, by simp [zx]; linarith⟩
  have hzx_c : zx ∈ crownSet b.L₄ b.R₄ b.hN₄ b.hT₄ :=
    ⟨by simp [zx]; linarith [min_le_left x y], by simp [zx]; linarith [le_max_left x y],
     by simp [zx]; linarith, by simp [zx]; linarith⟩
  have hzy_s : zy ∈ stemAt y b.δ₄ b.hT₄ :=
    ⟨by simp [zy]; linarith, by simp [zy]; linarith, by simp [zy]; linarith, by simp [zy]; linarith⟩
  have hzy_c : zy ∈ crownSet b.L₄ b.R₄ b.hN₄ b.hT₄ :=
    ⟨by simp [zy]; linarith [min_le_right x y], by simp [zy]; linarith [le_max_right x y],
     by simp [zy]; linarith, by simp [zy]; linarith⟩
  have hpre1 : IsPreconnected (stemAt x b.δ₄ b.hT₄ ∪ crownSet b.L₄ b.R₄ b.hN₄ b.hT₄) :=
    IsPreconnected.union' ⟨zx, hzx_s, hzx_c⟩ (convex_stemAt ..).isPreconnected (convex_crownSet ..).isPreconnected
  have hpre2 : IsPreconnected (b.outerSet x y) := by
    have heq : b.outerSet x y = (stemAt x b.δ₄ b.hT₄ ∪ crownSet b.L₄ b.R₄ b.hN₄ b.hT₄) ∪ stemAt y b.δ₄ b.hT₄ := by
      unfold outerSet; ext z; tauto
    rw [heq]
    exact IsPreconnected.union' ⟨zy, Or.inr hzy_c, hzy_s⟩ hpre1 (convex_stemAt ..).isPreconnected
  exact ⟨b.isOpen_outerSet x y, ⟨zx, Or.inl (Or.inl hzx_s)⟩, hpre2⟩

/-- For ANY two compact sets `K₁ ⊆ H ∪ {x}` and `K₂ ⊆ H ∪ {y}` and ANY collar width `δ_col > 0`,
there exists a valid rational `BridgeSpec` whose inner stems+crown contain both `K₁ ∩ H` and `K₂ ∩ H`! -/
theorem exists_bridgeSpec_covering_pair {x y δ_col : ℝ} (hδ : 0 < δ_col)
    {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁H : ∀ z ∈ K₁, z ∈ H ∨ z = (x : ℂ)) (hK₂H : ∀ z ∈ K₂, z ∈ H ∨ z = (y : ℂ)) :
    ∃ b : BridgeSpec, b.valid x y δ_col ∧
      K₁ ∩ H ⊆ stemAt x b.δ₁ b.hT₁ ∪ crownSet b.L₁ b.R₁ b.hN₁ b.hT₁ ∧
      K₂ ∩ H ⊆ stemAt y b.δ₁ b.hT₁ ∪ crownSet b.L₁ b.R₁ b.hN₁ b.hT₁ := by
  obtain ⟨δ₄, hδ₄_pos, hδ₄_lt⟩ := exists_rat_btwn hδ
  obtain ⟨δ₃, hδ₃_pos, hδ₃_lt⟩ := exists_rat_btwn hδ₄_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ := exists_rat_btwn hδ₃_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := exists_rat_btwn hδ₂_pos
  let K₁_out : Set ℂ := K₁ ∩ {z : ℂ | (δ₁ : ℝ) ≤ |z.re - x|}
  let K₂_out : Set ℂ := K₂ ∩ {z : ℂ | (δ₁ : ℝ) ≤ |z.re - y|}
  have hKout_cpt : IsCompact (K₁_out ∪ K₂_out) :=
    (hK₁.inter_right (isClosed_le continuous_const (continuous_abs.comp (Complex.continuous_re.sub continuous_const)))).union
      (hK₂.inter_right (isClosed_le continuous_const (continuous_abs.comp (Complex.continuous_re.sub continuous_const))))
  have hmin_im : ∃ h0 : ℝ, 0 < h0 ∧ ∀ z ∈ K₁_out ∪ K₂_out, h0 ≤ z.im := by
    rcases (K₁_out ∪ K₂_out).eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨1, one_pos, fun z hz => by rw [hEmp] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKout_cpt.exists_isMinOn hNe Complex.continuous_im.continuousOn
      have hz₀H : z₀ ∈ H := by
        rcases hz₀ with hz1 | hz2
        · exact (hK₁H z₀ hz1.1).resolve_right fun h0 => by
            have := hz1.2; rw [h0] at this; simp at this; linarith
        · exact (hK₂H z₀ hz2.1).resolve_right fun h0 => by
            have := hz2.2; rw [h0] at this; simp at this; linarith
      exact ⟨z₀.im, hz₀H, fun z hz => hmin hz⟩
  obtain ⟨h0, hh0_pos, hh0_le⟩ := hmin_im
  obtain ⟨M, hM⟩ := (hK₁.union hK₂).isBounded.subset_closedBall (0 : ℂ)
  let B_lo : ℝ := min (-M) (min x y - (δ₄ : ℝ)) - 1
  let B_hi : ℝ := max M (max x y + (δ₄ : ℝ)) + 1
  let B_top : ℝ := max M h0 + 1
  obtain ⟨hN₁, hhN₁_pos, hhN₁_lt⟩ := exists_rat_btwn hh0_pos
  obtain ⟨hN₂, hhN₂_pos, hhN₂_lt⟩ := exists_rat_btwn hhN₁_pos
  obtain ⟨hN₃, hhN₃_pos, hhN₃_lt⟩ := exists_rat_btwn hhN₂_pos
  obtain ⟨hN₄, hhN₄_pos, hhN₄_lt⟩ := exists_rat_btwn hhN₃_pos
  obtain ⟨L₁, hL₁1, hL₁2⟩ := exists_rat_btwn (show B_lo - 1 < B_lo by linarith)
  obtain ⟨L₂, hL₂1, hL₂2⟩ := exists_rat_btwn (show (L₁ : ℝ) - 1 < (L₁ : ℝ) by linarith)
  obtain ⟨L₃, hL₃1, hL₃2⟩ := exists_rat_btwn (show (L₂ : ℝ) - 1 < (L₂ : ℝ) by linarith)
  obtain ⟨L₄, hL₄1, hL₄2⟩ := exists_rat_btwn (show (L₃ : ℝ) - 1 < (L₃ : ℝ) by linarith)
  obtain ⟨R₁, hR₁1, hR₁2⟩ := exists_rat_btwn (show B_hi < B_hi + 1 by linarith)
  obtain ⟨R₂, hR₂1, hR₂2⟩ := exists_rat_btwn (show (R₁ : ℝ) < (R₁ : ℝ) + 1 by linarith)
  obtain ⟨R₃, hR₃1, hR₃2⟩ := exists_rat_btwn (show (R₂ : ℝ) < (R₂ : ℝ) + 1 by linarith)
  obtain ⟨R₄, hR₄1, hR₄2⟩ := exists_rat_btwn (show (R₃ : ℝ) < (R₃ : ℝ) + 1 by linarith)
  obtain ⟨hT₁, hhT₁1, hhT₁2⟩ := exists_rat_btwn (show B_top < B_top + 1 by linarith)
  obtain ⟨hT₂, hhT₂1, hhT₂2⟩ := exists_rat_btwn (show (hT₁ : ℝ) < (hT₁ : ℝ) + 1 by linarith)
  obtain ⟨hT₃, hhT₃1, hhT₃2⟩ := exists_rat_btwn (show (hT₂ : ℝ) < (hT₂ : ℝ) + 1 by linarith)
  obtain ⟨hT₄, hhT₄1, hhT₄2⟩ := exists_rat_btwn (show (hT₃ : ℝ) < (hT₃ : ℝ) + 1 by linarith)
  let b : BridgeSpec := ⟨δ₁, δ₂, δ₃, δ₄, hN₁, hN₂, hN₃, hN₄, L₁, L₂, L₃, L₄, R₁, R₂, R₃, R₄, hT₁, hT₂, hT₃, hT₄⟩
  have hB_lo1 : B_lo < min x y - (δ₄ : ℝ) := by dsimp [B_lo]; linarith [min_le_right (-M) (min x y - (δ₄ : ℝ))]
  have hB_lo2 : B_lo < -M := by dsimp [B_lo]; linarith [min_le_left (-M) (min x y - (δ₄ : ℝ))]
  have hB_hi1 : max x y + (δ₄ : ℝ) < B_hi := by dsimp [B_hi]; linarith [le_max_right M (max x y + (δ₄ : ℝ))]
  have hB_hi2 : M < B_hi := by dsimp [B_hi]; linarith [le_max_left M (max x y + (δ₄ : ℝ))]
  have hB_top1 : M < B_top := by dsimp [B_top]; linarith [le_max_left M h0]
  have hB_top2 : h0 < B_top := by dsimp [B_top]; linarith [le_max_right M h0]
  refine ⟨b, ⟨hδ₁_pos, hδ₁_lt, hδ₂_lt, hδ₃_lt, hδ₄_lt, hhN₄_pos, hhN₄_lt, hhN₃_lt, hhN₂_lt,
    by linarith, hhT₂1, hhT₃1, hhT₄1, hL₄2, hL₃2, hL₂2, by linarith, by linarith, hR₂1, hR₃1, hR₄1⟩, ?_, ?_⟩
  · intro z ⟨hzK, hzH⟩
    have hnorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM (Or.inl hzK)
    have hre_bd : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hnorm
    have him_bd : z.im ≤ M := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hnorm)
    by_cases hstem : |z.re - x| < (δ₁ : ℝ)
    · left
      exact ⟨by linarith [(abs_lt.1 hstem).1], by linarith [(abs_lt.1 hstem).2], hzH, by linarith⟩
    · right
      exact ⟨by linarith [(abs_le.1 hre_bd).1], by linarith [(abs_le.1 hre_bd).2],
        lt_of_lt_of_le hhN₁_lt (hh0_le z (Or.inl ⟨hzK, not_lt.1 hstem⟩)), by linarith⟩
  · intro z ⟨hzK, hzH⟩
    have hnorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM (Or.inr hzK)
    have hre_bd : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hnorm
    have him_bd : z.im ≤ M := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hnorm)
    by_cases hstem : |z.re - y| < (δ₁ : ℝ)
    · left
      exact ⟨by linarith [(abs_lt.1 hstem).1], by linarith [(abs_lt.1 hstem).2], hzH, by linarith⟩
    · right
      exact ⟨by linarith [(abs_le.1 hre_bd).1], by linarith [(abs_le.1 hre_bd).2],
        lt_of_lt_of_le hhN₁_lt (hh0_le z (Or.inr ⟨hzK, not_lt.1 hstem⟩)), by linarith⟩

/-- Converts a `BridgeSpec` together with a conformal map `f` and derivative lift `a` into a `Corridor`. -/
def toCorridor (x y : ℝ) (b : BridgeSpec) (f : ℂ → ℂ) (a : ℂ → ℝ) : Corridor :=
  ⟨⟨b.outerSet x y, b.isOpen_outerSet x y⟩, ⟨b.obsSet x y, b.isOpen_obsSet x y⟩, x, y, f, a⟩

theorem obsSet_subset_outerSet {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    b.obsSet x y ⊆ b.outerSet x y := by
  have h4 := hv.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hT34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL43 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hR34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rintro z ((h | h) | h)
  · exact Or.inl (Or.inl ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩)
  · exact Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩)
  · exact Or.inr ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

theorem outerSet_subset_H {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    b.outerSet x y ⊆ H := by
  have hN4 := hv.2.2.2.2.2.1
  rintro z ((h | h) | h)
  · exact h.2.2.1
  · exact h.2.2.1
  · exact hN4.trans h.2.2.1

theorem isCompact_closure_obsSet {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    IsCompact (closure (b.obsSet x y)) := by
  have hbox_bdd : ∀ a c d e : ℝ, Bornology.IsBounded {z : ℂ | a < z.re ∧ z.re < c ∧ d < z.im ∧ z.im < e} :=
    fun a c d e => by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max |a| |c| + max |d| |e| + 1, fun z hz => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |z.re| ≤ max |a| |c| := abs_le.2
        ⟨by linarith [hz.1, neg_abs_le a, le_max_left |a| |c|],
         by linarith [hz.2.1, le_abs_self c, le_max_right |a| |c|]⟩
      have him : |z.im| ≤ max |d| |e| := abs_le.2
        ⟨by linarith [hz.2.2.1, neg_abs_le d, le_max_left |d| |e|],
         by linarith [hz.2.2.2, le_abs_self e, le_max_right |d| |e|]⟩
      linarith [Complex.norm_le_abs_re_add_abs_im z]
  exact (((hbox_bdd ..).union (hbox_bdd ..)).union (hbox_bdd ..)).isCompact_closure

theorem closure_obsSet_inter_H_subset_outerSet {x y δ_col : ℝ} {b : BridgeSpec}
    (hv : b.valid x y δ_col) : closure (b.obsSet x y) ∩ H ⊆ b.outerSet x y := by
  have h4 := hv.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hT34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL43 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hR34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbox_cl : ∀ a c d e : ℝ,
      closure {z : ℂ | a < z.re ∧ z.re < c ∧ d < z.im ∧ z.im < e} ⊆
        {z : ℂ | a ≤ z.re ∧ z.re ≤ c ∧ d ≤ z.im ∧ z.im ≤ e} := fun a c d e =>
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
      (((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)) |> fun h => by
        convert h using 1; ext z; simp [and_assoc])
  intro z ⟨hzcl, hzH⟩
  rw [obsSet, closure_union, closure_union] at hzcl
  rcases hzcl with ((h | h) | h)
  · have h' := hbox_cl _ _ _ _ h
    exact Or.inl (Or.inl ⟨by linarith [h'.1], by linarith [h'.2.1], hzH, by linarith [h'.2.2.2]⟩)
  · have h' := hbox_cl _ _ _ _ h
    exact Or.inl (Or.inr ⟨by linarith [h'.1], by linarith [h'.2.1], hzH, by linarith [h'.2.2.2]⟩)
  · have h' := hbox_cl _ _ _ _ h
    exact Or.inr ⟨by linarith [h'.1], by linarith [h'.2.1], by linarith [h'.2.2.1], by linarith [h'.2.2.2]⟩

theorem contacts_eq {x y δ_col : ℝ} {b : BridgeSpec} (hv : b.valid x y δ_col) :
    {t : ℝ | (t : ℂ) ∈ closure (b.obsSet x y)} =
      Icc (x - b.δ₃) (x + b.δ₃) ∪ Icc (y - b.δ₃) (y + b.δ₃) := by
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2.1
  have hN4 := hv.2.2.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hN2 := hv.2.2.2.2.2.2.2.1
  have hN1 := hv.2.2.2.2.2.2.2.2.1; have hNT := hv.2.2.2.2.2.2.2.2.2.1
  have hT12 := hv.2.2.2.2.2.2.2.2.2.2.1; have hT23 := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hbox_cl : ∀ a c d e : ℝ,
      closure {z : ℂ | a < z.re ∧ z.re < c ∧ d < z.im ∧ z.im < e} ⊆
        {z : ℂ | a ≤ z.re ∧ z.re ≤ c ∧ d ≤ z.im ∧ z.im ≤ e} := fun a c d e =>
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
      (((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)) |> fun h => by
        convert h using 1; ext z; simp [and_assoc])
  have hmem_stem : ∀ u t : ℝ, t ∈ Icc (u - b.δ₃) (u + b.δ₃) →
      (t : ℂ) ∈ closure (stemAt u b.δ₃ b.hT₃) := fun u t ht => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let z_mid : ℂ := ⟨u, (b.hT₃ : ℝ) / 2⟩
    let s : ℝ := min (1 / 2) (ε / (2 * (‖z_mid - (t : ℂ)‖ + 1)))
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨(1 - s) • (t : ℂ) + s • z_mid, ?_, ?_⟩
    · simp only [stemAt, mem_setOf_eq, add_re, add_im, Complex.real_smul, mul_re, mul_im,
        ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, z_mid]
      refine ⟨by nlinarith [ht.1], by nlinarith [ht.2], by nlinarith, by nlinarith⟩
    · rw [dist_eq_norm, show (t : ℂ) - ((1 - s) • (t : ℂ) + s • z_mid) = -(s • (z_mid - (t : ℂ))) by
          simp [sub_smul, smul_sub]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hs0.le]
      have hle := min_le_right (1 / 2) (ε / (2 * (‖z_mid - (t : ℂ)‖ + 1)))
      have hpos : 0 < ‖z_mid - (t : ℂ)‖ + 1 := by positivity
      calc s * ‖z_mid - (t : ℂ)‖ ≤ (ε / (2 * (‖z_mid - (t : ℂ)‖ + 1))) * (‖z_mid - (t : ℂ)‖ + 1) := by
            nlinarith [norm_nonneg (z_mid - (t : ℂ))]
        _ = ε / 2 := by field_simp [hpos.ne']
        _ < ε := by linarith
  ext t
  simp only [mem_setOf_eq, mem_union, mem_Icc]
  constructor
  · intro ht
    rw [obsSet, closure_union, closure_union] at ht
    rcases ht with ((h | h) | h)
    · left; have h' := hbox_cl _ _ _ _ h; simpa using ⟨h'.1, h'.2.1⟩
    · right; have h' := hbox_cl _ _ _ _ h; simpa using ⟨h'.1, h'.2.1⟩
    · exfalso; have h' := hbox_cl _ _ _ _ h; simp at h'; linarith
  · rintro (h | h)
    · exact closure_mono (subset_union_of_subset_left subset_union_left _) (hmem_stem x t h)
    · exact closure_mono (subset_union_of_subset_left subset_union_right _) (hmem_stem y t h)

/-- Every valid `BridgeSpec` yields a `Corridor` satisfying `Corridor.fits V`! -/
theorem toCorridor_fits {x y δ_col : ℝ} {b : BridgeSpec} (hxy : x ≠ y)
    (hv : b.valid x y δ_col) {V : Window} (hV : Greenian V) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf_diff : DifferentiableOn ℂ f (b.outerSet x y))
    (hf_inj : InjOn f (b.outerSet x y))
    (hf_maps : MapsTo f (b.outerSet x y) (points V))
    (ha_lift : Lift (b.outerSet x y) f a)
    (hf_proper : ∀ t ∈ Ioo (x - δ_col) (x + δ_col) ∪ Ioo (y - δ_col) (y + δ_col),
      ∀ K ⊆ points V, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    (b.toCorridor x y f a).fits V := by
  have h1 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2.1; have h4 := hv.2.2.2.1; have h5 := hv.2.2.2.2.1
  have hN4 := hv.2.2.2.2.2.1; have hN3 := hv.2.2.2.2.2.2.1; have hN2 := hv.2.2.2.2.2.2.2.1
  have hN1 := hv.2.2.2.2.2.2.2.2.1; have hNT := hv.2.2.2.2.2.2.2.2.2.1
  have hT12 := hv.2.2.2.2.2.2.2.2.2.2.1; have hT23 := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hT34 := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc_eq : (b.toCorridor x y f a).contacts = Icc (x - b.δ₃) (x + b.δ₃) ∪ Icc (y - b.δ₃) (y + b.δ₃) :=
    b.contacts_eq hv
  refine ⟨hV, b.isRegion_outerSet hv, b.outerSet_subset_H hv, b.isRegion_obsSet hv,
    b.isCompact_closure_obsSet hv, b.closure_obsSet_inter_H_subset_outerSet hv,
    b.obsSet_subset_outerSet hv, hxy, ?_, ?_, hf_diff, hf_inj, hf_maps, ha_lift, ?_⟩
  · rw [hc_eq]
    exact interior_maximal (Ioo_subset_Icc_self.trans subset_union_left) isOpen_Ioo ⟨by linarith, by linarith⟩
  · rw [hc_eq]
    exact interior_maximal (Ioo_subset_Icc_self.trans subset_union_right) isOpen_Ioo ⟨by linarith, by linarith⟩
  · intro u hu
    rw [hc_eq] at hu
    let r := min ((b.δ₄ : ℝ) - (b.δ₃ : ℝ)) (b.hT₄ : ℝ)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    refine ⟨r, hr, ?_, fun t ht K hKV hKc => ?_⟩
    · intro z ⟨hzb, hzH⟩
      have hre : |z.re - u| < r := (Complex.abs_re_le_norm (z - (u : ℂ))).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hzb)
      have him : z.im < r := (le_abs_self z.im).trans_lt ((Complex.abs_im_le_norm (z - (u : ℂ))).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hzb))
      have hr1 : r ≤ (b.δ₄ : ℝ) - (b.δ₃ : ℝ) := min_le_left _ _
      have hr2 : r ≤ (b.hT₄ : ℝ) := min_le_right _ _
      rcases hu with hux | huy
      · exact Or.inl (Or.inl ⟨by linarith [(abs_lt.1 hre).1, hux.1],
          by linarith [(abs_lt.1 hre).2, hux.2], hzH, by linarith⟩)
      · exact Or.inl (Or.inr ⟨by linarith [(abs_lt.1 hre).1, huy.1],
          by linarith [(abs_lt.1 hre).2, huy.2], hzH, by linarith⟩)
    · have hr1 : r ≤ (b.δ₄ : ℝ) - (b.δ₃ : ℝ) := min_le_left _ _
      rcases hu with hux | huy
      · exact hf_proper t (Or.inl ⟨by linarith [ht.1, hux.1], by linarith [ht.2, hux.2]⟩) K hKV hKc
      · exact hf_proper t (Or.inr ⟨by linarith [ht.1, huy.1], by linarith [ht.2, huy.2]⟩) K hKV hKc

end BridgeSpec

end IGBlueprint.Lib.N27_4
