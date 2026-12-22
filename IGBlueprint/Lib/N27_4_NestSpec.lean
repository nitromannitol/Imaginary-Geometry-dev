import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4MushroomCap
import IGBlueprint.Lib.N27_4BridgeCorridor

/-!
# Node 27.4: countable families of nested caps and corridors
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Countable rational `MushroomNestSpec` and `CorridorNestSpec` -/

/-- A countable rational triple of nested `MushroomSpec`s defining a valid `Nest`. -/
structure MushroomNestSpec where
  m₁ : MushroomSpec
  m₂ : MushroomSpec
  m₃ : MushroomSpec
  hv₁ : m₁.valid
  hv₂ : m₂.valid
  hv₃ : m₃.valid
  h12 : m₁.strictlyWithin m₂
  h23 : m₂.strictlyWithin m₃

instance : Countable MushroomNestSpec := by
  let enc : MushroomNestSpec → MushroomSpec × MushroomSpec × MushroomSpec :=
    fun s => (s.m₁, s.m₂, s.m₃)
  have hinj : Function.Injective enc := fun a b h => by
    cases a; cases b
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

def MushroomNestSpec.toNest (s : MushroomNestSpec) : Nest :=
  ⟨s.m₁.toCap, s.m₂.toCap, s.m₃.toCap⟩

theorem MushroomNestSpec.toNest_valid (s : MushroomNestSpec) : s.toNest.valid :=
  ⟨MushroomSpec.toCap_valid s.hv₁, MushroomSpec.toCap_valid s.hv₂, MushroomSpec.toCap_valid s.hv₃,
   MushroomSpec.toCap_within s.hv₁ s.hv₂ s.h12, MushroomSpec.toCap_within s.hv₂ s.hv₃ s.h23⟩

/-- Every translated `s.m₂.insideSet` is bounded and its closure lies in `H ∪ Ioo (x - r) (x + r)`
whenever `(s.m₂.δ : ℝ) < r`. -/
theorem MushroomNestSpec.closure_middle_trans_compact_and_sub (s : MushroomNestSpec) (x r : ℝ)
    (hr : (s.m₂.δ : ℝ) < r) :
    let M := closure ((fun z => z + (x : ℂ)) '' points s.toNest.middle.inside)
    IsCompact M ∧ M ⊆ H ∪ (Complex.ofReal '' Ioo (x - r) (x + r)) := by
  intro M
  have hpts : points s.toNest.middle.inside = s.m₂.insideSet := rfl
  -- `s.m₂.insideSet ⊆ {w | w.re ∈ Icc (min (-δ) L) (max δ R) ∧ w.im ∈ Icc 0 hTop}` (compact rectangle!).
  let a_re := min (-(s.m₂.δ : ℝ)) (s.m₂.L : ℝ)
  let b_re := max (s.m₂.δ : ℝ) (s.m₂.R : ℝ)
  let box : Set ℂ := {w | w.re ∈ Icc (a_re + x) (b_re + x) ∧ w.im ∈ Icc 0 (s.m₂.hTop : ℝ)}
  have hbox_comp : IsCompact box := by
    have heq : box = Complex.equivRealProdCLM.symm '' (Icc (a_re + x) (b_re + x) ×ˢ Icc 0 (s.m₂.hTop : ℝ)) := by
      ext w
      simp only [box, mem_setOf_eq, mem_image, mem_prod, Prod.exists]
      constructor
      · intro hw; exact ⟨w.re, w.im, hw, Complex.ext rfl rfl⟩
      · rintro ⟨u, v, huv, rfl⟩; simpa using huv
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hsub_box : (fun z => z + (x : ℂ)) '' points s.toNest.middle.inside ⊆ box := by
    rw [hpts]
    rintro _ ⟨z, hz, rfl⟩
    have hv := s.hv₂
    have ha1 : a_re ≤ -(s.m₂.δ : ℝ) := min_le_left _ _
    have ha2 : a_re ≤ (s.m₂.L : ℝ) := min_le_right _ _
    have hb1 : (s.m₂.δ : ℝ) ≤ b_re := le_max_left _ _
    have hb2 : (s.m₂.R : ℝ) ≤ b_re := le_max_right _ _
    rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨⟨by rw [Complex.add_re, Complex.ofReal_re]; linarith, by rw [Complex.add_re, Complex.ofReal_re]; linarith⟩, ⟨by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith, by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hv.2.2.1]⟩⟩
    · exact ⟨⟨by rw [Complex.add_re, Complex.ofReal_re]; linarith, by rw [Complex.add_re, Complex.ofReal_re]; linarith⟩, ⟨by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith [hv.2.1], by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith⟩⟩
  have hM_comp : IsCompact M := hbox_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub_box hbox_comp.isClosed)
  -- Closure of translated `s.m₂.insideSet = stem ∪ crown` meets `ℝ` ONLY in `[x - δ, x + δ] ⊆ (x - r, x + r)`!
  have hcl_sub : M ⊆ {w : ℂ | w.re ∈ Icc (x - (s.m₂.δ : ℝ)) (x + (s.m₂.δ : ℝ)) ∧
        w.im ∈ Icc 0 (s.m₂.hTop : ℝ)} ∪
      {w : ℂ | w.re ∈ Icc (x + (s.m₂.L : ℝ)) (x + (s.m₂.R : ℝ)) ∧
        w.im ∈ Icc (s.m₂.hNeck : ℝ) (s.m₂.hTop : ℝ)} := by
    refine closure_minimal ?_ (IsClosed.union ?_ ?_)
    · rw [hpts]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left; exact ⟨⟨by rw [Complex.add_re, Complex.ofReal_re]; linarith, by rw [Complex.add_re, Complex.ofReal_re]; linarith⟩, ⟨by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith, by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith⟩⟩
      · right; exact ⟨⟨by rw [Complex.add_re, Complex.ofReal_re]; linarith, by rw [Complex.add_re, Complex.ofReal_re]; linarith⟩, ⟨by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith, by rw [Complex.add_im, Complex.ofReal_im, add_zero]; linarith⟩⟩
    · exact ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
    · exact ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
  refine ⟨hM_comp, fun w hw => ?_⟩
  rcases hcl_sub hw with ⟨⟨hre1, hre2⟩, ⟨him1, _⟩⟩ | ⟨_, ⟨him1, _⟩⟩
  · rcases eq_or_lt_of_le him1 with him0 | him_pos
    · right
      exact ⟨w.re, ⟨by linarith, by linarith⟩, Complex.ext rfl (by simp [him0.symm])⟩
    · left; exact him_pos
  · left; exact lt_of_lt_of_le s.hv₂.2.1 him1

/-- A countable rational triple `(b, nx, ny)` specifying a deterministic bridge corridor
`W_p = win (b.obsSet g.x g.y)` together with two valid `MushroomNestSpec`s `nx, ny` whose
translated middle domains lie inside `b.obsSet g.x g.y`. -/
structure CorridorNestSpec (g : GatePair) (δ_col : ℝ) where
  b : BridgeSpec
  nx : MushroomNestSpec
  ny : MushroomNestSpec
  hb : b.valid g.x g.y δ_col
  hx_col : (nx.m₃.δ : ℝ) < δ_col
  hy_col : (ny.m₃.δ : ℝ) < δ_col
  hsub_x : (fun z => z + (g.x : ℂ)) '' points nx.toNest.middle.inside ⊆ b.obsSet g.x g.y
  hsub_y : (fun z => z + (g.y : ℂ)) '' points ny.toNest.middle.inside ⊆ b.obsSet g.x g.y

instance (g : GatePair) (δ_col : ℝ) : Countable (CorridorNestSpec g δ_col) := by
  let enc : CorridorNestSpec g δ_col → BridgeSpec × MushroomNestSpec × MushroomNestSpec :=
    fun p => (p.b, p.nx, p.ny)
  have hinj : Function.Injective enc := fun p₁ p₂ h => by
    cases p₁; cases p₂
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

def CorridorNestSpec.obsWin {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) : Window :=
  win (p.b.obsSet g.x g.y)

theorem CorridorNestSpec.obsWin_points {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) :
    points p.obsWin = p.b.obsSet g.x g.y :=
  (p.b.isOpen_obsSet g.x g.y).interior_eq

theorem CorridorNestSpec.obsWin_sub_H {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) :
    points p.obsWin ⊆ H := by
  rw [p.obsWin_points]
  exact (p.b.obsSet_subset_outerSet p.hb).trans (p.b.outerSet_subset_H p.hb)

/-- A contact pair `(s, t)` is captured inside `p : CorridorNestSpec g δ_col` when
the initial arc of `a` through `s` (translated by `-g.x`) lies strictly inside
`p.nx.toNest.inner.inside` on `Ioc 0 s`, and the initial arc of `b` through `t`
(translated by `-g.y`) lies strictly inside `p.ny.toNest.inner.inside` on `Ioc 0 t`. -/
def CorridorNestSpec.captures {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col)
    (a b : Passage) (q : ℝ × ℝ) : Prop :=
  (∀ u ∈ Ioc (0 : ℝ) q.1, a.pos u - (g.x : ℂ) ∈ points p.nx.toNest.inner.inside) ∧
  (∀ v ∈ Ioc (0 : ℝ) q.2, b.pos v - (g.y : ℂ) ∈ points p.ny.toNest.inner.inside)

end IGBlueprint.Lib.N27_4
