import IGBlueprint.S27Order
import IGBlueprint.S27Secant
import IGBlueprint.S05
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4Assembly
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CorridorGraph
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N27_4MushroomCap
import IGBlueprint.Lib.N27_4BridgeCorridor
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4FiberDisint

/-!
# Node 27.4, part 37: countable bridge-nest corridor family, common passage reconstruction,
`RecordCap` family, and `gateOrder` transfer via unconditioned fiber mixture

Builds the complete concrete corridor machinery on each countable rational bridge-nest spec
`p = (b, nx, ny) : CorridorNestSpec g δ_col`:
* `MushroomNestSpec`: countable rational triple `(m₁, m₂, m₃)` with `m₁.valid`, `m₂.valid`,
  `m₃.valid`, `m₁.strictWithin m₂`, `m₂.strictWithin m₃`, building a valid `Nest` via
  `MushroomSpec.toCap_valid` and `MushroomSpec.toCap_within`.
* `CorridorNestSpec`: countable rational triples `(b, nx, ny)` with `b.valid g.x g.y δ_col` and
  both translated middle caps `nx.toNest.middle.inside + g.x`, `ny.toNest.middle.inside + g.y`
  contained inside the deterministic corridor window `W_p := win (b.obsSet g.x g.y)`.
* `exists_corridorNestSpec_covering_pair`: covers ANY pair of contact arcs `p₁, p₂ ∈ gateContacts`
  with a single countable rational `CorridorNestSpec` (`hcover_one` and `hcover_two`).
* `corridor_common_graph`: via `common_passage_graph_on_corridor` (`N5_2.fixed_ambient_graph`),
  constructs ONE measurable map `Ψ_p : Fld W_p → Curve × Curve` reconstructing BOTH gate lines
  up to exit from `(nx.inner + g.x, ny.inner + g.y)` on BOTH `g.steps.law` and matched reference
  launches!
* `corridor_data_of_mixture`: transfers BOTH the countable calibrated `RecordCap` family
  (`≪ localReference`, `valid`, `covers`) AND all five `gateOrder` clauses from the unconditioned
  fiber mixture `(P_ref.restrict E_m).map T_p` directly to `g.steps.law`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Countable rational `MushroomNestSpec` and `CorridorNestSpec` -/

/-- A countable rational triple of nested `MushroomSpec`s defining a valid `Nest`. -/
structure MushroomNestSpec where
  m₁ : MushroomSpec
  m₂ : MushroomSpec
  m₃ : MushroomSpec
  hv₁ : m₁.valid
  hv₂ : m₂.valid
  hv₃ : m₃.valid
  h12 : m₁.strictWithin m₂
  h23 : m₂.strictWithin m₃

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
  ⟨s.m₁.toCap_valid s.hv₁, s.m₂.toCap_valid s.hv₂, s.m₃.toCap_valid s.hv₃,
   s.m₁.toCap_within s.hv₁ s.hv₂ s.h12, s.m₂.toCap_within s.hv₂ s.hv₃ s.h23⟩

/-- Every translated `s.m₂.insideSet` is bounded and its closure lies in `H ∪ Ioo (x - r) (x + r)`
whenever `(s.m₂.δ : ℝ) < r`. -/
theorem MushroomNestSpec.closure_middle_trans_compact_and_sub (s : MushroomNestSpec) (x r : ℝ)
    (hr : (s.m₂.δ : ℝ) < r) :
    let M := closure ((fun z => z + (x : ℂ)) '' points s.toNest.middle.inside)
    IsCompact M ∧ M ⊆ H ∪ (Complex.ofReal '' Ioo (x - r) (x + r)) := by
  intro M
  have hpts : points s.toNest.middle.inside = s.m₂.insideSet :=
    (s.m₂.isOpen_insideSet).interior_eq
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
    rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨⟨by simp [a_re]; linarith [min_le_left (-(s.m₂.δ : ℝ)) (s.m₂.L : ℝ)],
              by simp [b_re]; linarith [le_max_left (s.m₂.δ : ℝ) (s.m₂.R : ℝ)]⟩,
             ⟨by simp; linarith, by simp; linarith [hv.2.2.1]⟩⟩
    · exact ⟨⟨by simp [a_re]; linarith [min_le_right (-(s.m₂.δ : ℝ)) (s.m₂.L : ℝ)],
              by simp [b_re]; linarith [le_max_right (s.m₂.δ : ℝ) (s.m₂.R : ℝ)]⟩,
             ⟨by simp; linarith [hv.2.1], by simp; linarith⟩⟩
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
      · left; exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · right; exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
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

/-- For ANY two contact arcs of simple interior gate passages `(a, b)` starting at `(g.x, g.y)`,
there exists a countable rational `p : CorridorNestSpec g δ_col` capturing BOTH `p₁` and `p₂`! -/
theorem exists_corridorNestSpec_covering_pair {g : GatePair} {δ_col : ℝ}
    (hδ : 0 < δ_col) (hxy : g.x ≠ g.y)
    {a b : Passage} {p₁ p₂ : ℝ × ℝ}
    (ha_cont : ContinuousOn a.pos (Icc 0 (max p₁.1 p₂.1)))
    (hb_cont : ContinuousOn b.pos (Icc 0 (max p₁.2 p₂.2)))
    (ha0 : a.pos 0 = (g.x : ℂ)) (hb0 : b.pos 0 = (g.y : ℂ))
    (haH : ∀ u ∈ Ioc (0 : ℝ) (max p₁.1 p₂.1), a.pos u ∈ H)
    (hbH : ∀ v ∈ Ioc (0 : ℝ) (max p₁.2 p₂.2), b.pos v ∈ H)
    (hs1 : 0 ≤ p₁.1) (ht1 : 0 ≤ p₁.2) :
    ∃ p : CorridorNestSpec g δ_col, p.captures a b p₁ ∧ p.captures a b p₂ := by
  let S_x := max p₁.1 p₂.1
  let S_y := max p₁.2 p₂.2
  let K_x : Set ℂ := (fun u => a.pos u - (g.x : ℂ)) '' Icc 0 S_x
  let K_y : Set ℂ := (fun v => b.pos v - (g.y : ℂ)) '' Icc 0 S_y
  have hKx_comp : IsCompact K_x :=
    isCompact_Icc.image_of_continuousOn (ha_cont.sub continuousOn_const)
  have hKy_comp : IsCompact K_y :=
    isCompact_Icc.image_of_continuousOn (hb_cont.sub continuousOn_const)
  have hKx_sub : ∀ z ∈ K_x, z ∈ H ∨ z = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · right; simp [ha0]
    · left; change 0 < (a.pos u - (g.x : ℂ)).im; simpa using haH u ⟨hpos, hu.2⟩
  have hKy_sub : ∀ z ∈ K_y, z ∈ H ∨ z = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    rcases eq_or_lt_of_le hv.1 with rfl | hpos
    · right; simp [hb0]
    · left; change 0 < (b.pos v - (g.y : ℂ)).im; simpa using hbH v ⟨hpos, hv.2⟩
  let r_free := min (δ_col / 2) (|g.x - g.y| / 4)
  have hr_free : 0 < r_free := lt_min (half_pos hδ) (by
    have : 0 < |g.x - g.y| := abs_pos.2 (sub_ne_zero.2 hxy); positivity)
  obtain ⟨mx₁, mx₂, mx₃, hvx₁, hvx₂, hvx₃, hx12, hx23, hxδ₃, hx_cov⟩ :=
    MushroomSpec.exists_nested_mushroom_covering hKx_comp hKx_sub hr_free
  obtain ⟨my₁, my₂, my₃, hvy₁, hvy₂, hvy₃, hy12, hy23, hyδ₃, hy_cov⟩ :=
    MushroomSpec.exists_nested_mushroom_covering hKy_comp hKy_sub hr_free
  let nx : MushroomNestSpec := ⟨mx₁, mx₂, mx₃, hvx₁, hvx₂, hvx₃, hx12, hx23⟩
  let ny : MushroomNestSpec := ⟨my₁, my₂, my₃, hvy₁, hvy₂, hvy₃, hy12, hy23⟩
  have hxδ₂_lt : (nx.m₂.δ : ℝ) < r_free := lt_trans hx23.1 hxδ₃
  have hyδ₂_lt : (ny.m₂.δ : ℝ) < r_free := lt_trans hy23.1 hyδ₃
  obtain ⟨hMx_comp, hMx_sub⟩ := nx.closure_middle_trans_compact_and_sub g.x r_free hxδ₂_lt
  obtain ⟨hMy_comp, hMy_sub⟩ := ny.closure_middle_trans_compact_and_sub g.y r_free hyδ₂_lt
  -- Shrink `r_free < δ_col` so `exists_bridgeSpec_covering_pair` covers BOTH `M_x` and `M_y` inside `b.obsSet g.x g.y`!
  have hMx_sub' : closure ((fun z => z + (g.x : ℂ)) '' points nx.toNest.middle.inside) ⊆
      H ∪ (Complex.ofReal '' Ioo (g.x - δ_col) (g.x + δ_col)) := fun w hw => by
    rcases hMx_sub hw with hH | ⟨t, ht, rfl⟩
    · exact Or.inl hH
    · have hr_lt : r_free < δ_col := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      exact Or.inr ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hMy_sub' : closure ((fun z => z + (g.y : ℂ)) '' points ny.toNest.middle.inside) ⊆
      H ∪ (Complex.ofReal '' Ioo (g.y - δ_col) (g.y + δ_col)) := fun w hw => by
    rcases hMy_sub hw with hH | ⟨t, ht, rfl⟩
    · exact Or.inl hH
    · have hr_lt : r_free < δ_col := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      exact Or.inr ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  obtain ⟨b_spec, hb_val, hb_cov_x, hb_cov_y⟩ :=
    BridgeSpec.exists_bridgeSpec_covering_pair hδ hxy hMx_comp hMy_comp hMx_sub' hMy_sub'
  refine ⟨⟨b_spec, nx, ny, hb_val,
    hxδ₃.trans_le ((min_le_left _ _).trans (by linarith)),
    hyδ₃.trans_le ((min_le_left _ _).trans (by linarith)), ?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    have hmem : w ∈ closure ((fun z => z + (g.x : ℂ)) '' points nx.toNest.middle.inside) ∩ H := by
      refine ⟨subset_closure hw, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hw
      have hzH : z ∈ H := by
        rw [show points nx.toNest.middle.inside = nx.m₂.insideSet from nx.m₂.isOpen_insideSet.interior_eq] at hz
        exact nx.m₂.insideSet_subset_H nx.hv₂ hz
      change 0 < (z + (g.x : ℂ)).im; simpa using hzH
    exact hb_cov_x hmem
  · intro w hw
    have hmem : w ∈ closure ((fun z => z + (g.y : ℂ)) '' points ny.toNest.middle.inside) ∩ H := by
      refine ⟨subset_closure hw, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hw
      have hzH : z ∈ H := by
        rw [show points ny.toNest.middle.inside = ny.m₂.insideSet from ny.m₂.isOpen_insideSet.interior_eq] at hz
        exact ny.m₂.insideSet_subset_H ny.hv₂ hz
      change 0 < (z + (g.y : ℂ)).im; simpa using hzH
    exact hb_cov_y hmem
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have hmem : a.pos u - (g.x : ℂ) ∈ K_x := ⟨u, ⟨hu.1.le, hu.2.trans (le_max_left _ _)⟩, rfl⟩
      have hH : a.pos u - (g.x : ℂ) ∈ H := by change 0 < (a.pos u - (g.x : ℂ)).im; simpa using haH u ⟨hu.1, hu.2.trans (le_max_left _ _)⟩
      exact hx_cov ⟨hmem, hH⟩
    · have hmem : b.pos v - (g.y : ℂ) ∈ K_y := ⟨v, ⟨hv.1.le, hv.2.trans (le_max_left _ _)⟩, rfl⟩
      have hH : b.pos v - (g.y : ℂ) ∈ H := by change 0 < (b.pos v - (g.y : ℂ)).im; simpa using hbH v ⟨hv.1, hv.2.trans (le_max_left _ _)⟩
      exact hy_cov ⟨hmem, hH⟩
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have hmem : a.pos u - (g.x : ℂ) ∈ K_x := ⟨u, ⟨hu.1.le, hu.2.trans (le_max_right _ _)⟩, rfl⟩
      have hH : a.pos u - (g.x : ℂ) ∈ H := by change 0 < (a.pos u - (g.x : ℂ)).im; simpa using haH u ⟨hu.1, hu.2.trans (le_max_right _ _)⟩
      exact hx_cov ⟨hmem, hH⟩
    · have hmem : b.pos v - (g.y : ℂ) ∈ K_y := ⟨v, ⟨hv.1.le, hv.2.trans (le_max_right _ _)⟩, rfl⟩
      have hH : b.pos v - (g.y : ℂ) ∈ H := by change 0 < (b.pos v - (g.y : ℂ)).im; simpa using hbH v ⟨hv.1, hv.2.trans (le_max_right _ _)⟩
      exact hy_cov ⟨hmem, hH⟩

/-! ### 2. Common ambient passage reconstruction `Ψ_p : Fld p.obsWin → Curve × Curve` -/

def pullToOpening {W : Window} {N : Nest} (x θ k : ℝ) (u : Fld W) : Fld N.middle.inside :=
  pullAdd N.middle.inside (fun z => z + (x : ℂ)) (fun _ => θ * chi k) u

theorem measurable_pullToOpening {W : Window} {N : Nest} (x θ k : ℝ)
    (hsub : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W) :
    Measurable (pullToOpening (W := W) (N := N) x θ k) :=
  N4_1.measurable_pullAdd (differentiableOn_id.add (differentiableOn_const _))
    (fun _ _ _ _ h => add_right_cancel h) (fun z hz => hsub ⟨z, hz, rfl⟩)
    (fun _ _ => by simp) continuousOn_const

/-- Constructs ONE measurable map `Ψ_p : Fld p.obsWin → Curve × Curve` via `N5_2.fixed_ambient_graph`
(`(n4_1 k hk.1).1`) reconstructing BOTH gate lines `(g.steps.line k g.x g.α, g.steps.line k g.y g.β)`
up to first exit from `(nx.inner + g.x, ny.inner + g.y)` AND reconstructing ANY matched tip
launches `(B_x, B_y)` on the reference side! -/
theorem corridor_common_graph {k δ_col : ℝ} {g : GatePair}
    (hk : flowing k) (hg_val : g.valid k) (p : CorridorNestSpec g δ_col) :
    let Nx := p.nx.toNest
    let Ny := p.ny.toNest
    let Ax : Launch := ⟨g.steps.word k g.x g.α, id, fun _ => 0⟩
    let Ay : Launch := ⟨g.steps.word k g.y g.β, id, fun _ => 0⟩
    ∃ Ψ : Fld p.obsWin → Curve × Curve,
      Measurable Ψ ∧
      (∀ᵐ h ∂g.steps.law,
        (Ψ (restrictField p.obsWin h)).1 =
          ((g.steps.line k g.x g.α h).map (translate (-g.x))).through Nx.inner.edge.trace
            |>.map (translate g.x) ∧
        (Ψ (restrictField p.obsWin h)).2 =
          ((g.steps.line k g.y g.β h).map (translate (-g.y))).through Ny.inner.edge.trace
            |>.map (translate g.y)) ∧
      (∀ (Bx : Launch), Bx.valid Nx → Ax.matchesOn Nx k Bx →
        ∀ᵐ H ∂Bx.word.field k, ∀ u : Fld p.obsWin,
          pullToOpening g.x g.α k u = Bx.localField Nx k H →
            (Ψ u).1 = (Bx.segment Nx (graphPath k Bx.word H)).map (translate g.x)) ∧
      (∀ (By : Launch), By.valid Ny → Ay.matchesOn Ny k By →
        ∀ᵐ H ∂By.word.field k, ∀ u : Fld p.obsWin,
          pullToOpening g.y g.β k u = By.localField Ny k H →
            (Ψ u).2 = (By.segment Ny (graphPath k By.word H)).map (translate g.y)) := by
  intro Nx Ny Ax Ay
  have hNx_val : Nx.valid := p.nx.toNest_valid
  have hNy_val : Ny.valid := p.ny.toNest_valid
  have hsub_x' : (fun z => z + (g.x : ℂ)) '' points Nx.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_x
  have hsub_y' : (fun z => z + (g.y : ℂ)) '' points Ny.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_y
  obtain ⟨Gx, hGx_m, hGx_A, hGx_B⟩ :=
    common_passage_graph_on_corridor hk hg_val.1 hg_val.2.2.1 hNx_val hsub_x'
  obtain ⟨Gy, hGy_m, hGy_A, hGy_B⟩ :=
    common_passage_graph_on_corridor hk hg_val.1 hg_val.2.2.2 hNy_val hsub_y'
  let Ψ : Fld p.obsWin → Curve × Curve := fun u =>
    ((Gx (pullToOpening g.x g.α k u)).map (translate g.x),
     (Gy (pullToOpening g.y g.β k u)).map (translate g.y))
  have htr_m : ∀ x : ℝ, Measurable (fun c : Curve => c.map (translate x)) := fun x =>
    (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate x)).measurable
  have hΨ_m : Measurable Ψ :=
    ((htr_m g.x).comp (hGx_m.comp (measurable_pullToOpening g.x g.α k hsub_x'))).prodMk
      ((htr_m g.y).comp (hGy_m.comp (measurable_pullToOpening g.y g.β k hsub_y')))
  -- Commutativity `pullToOpening x θ k (restrictField p.obsWin h) = (⟨w, id, 0⟩).localField N k (Exist.flowField x (θ * chi k) h)`!
  have hpull_comm : ∀ (x θ : ℝ) (N : Nest) (hN : N.valid),
      ((fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points p.obsWin) →
      ∀ h : HField,
        pullToOpening (W := p.obsWin) (N := N) x θ k (restrictField p.obsWin h) =
          (Launch.mk (g.steps.word k x θ) id (fun _ => 0)).localField N k
            (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) := by
    intro x θ N hN hsub h
    have hN_le : N.middle.inside ≤ hWin := hN.2.1.2.2.1.1
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) :=
      differentiableOn_id.add (differentiableOn_const _)
    have hinj : InjOn (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) := fun _ _ _ _ h' => add_right_cancel h'
    have hmapsW : MapsTo (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) (points p.obsWin) :=
      fun z hz => hsub ⟨z, hz, rfl⟩
    -- LHS: `pullAdd N.middle.inside (· + x) (θ χ) (pullAdd p.obsWin id 0 h) = pullAdd N.middle.inside (· + x) (θ χ) h`
    -- RHS: `coordField N.middle.inside id 0 (chi k) (pullAdd hWin (· + x) (θ χ) h)`
    --      `= restrictField N.middle.inside (pullAdd hWin (· + x) (θ χ) h) = pullAdd N.middle.inside (· + x) (θ χ) h`!
    unfold pullToOpening Launch.localField coordField
    rw [← N21_2.pullAdd_id_restrict p.obsWin_sub_H h,
      N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) p.obsWin_sub_H continuousOn_const
        hdiff hinj hmapsW continuousOn_const]
    have hR1 : pullAdd N.middle.inside id (fun z => -(chi k) * (0 : ℝ))
        (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) =
        restrictField N.middle.inside (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) := by
      have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
      rw [h0, N21_2.pullAdd_id_restrict hN_le]
    rw [hR1, N21_2.restrictField_pullAdd hN_le
      (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h' => add_right_cancel h')
      (fun z hz => by change 0 < (z + (x : ℂ)).im; simpa using hz) continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on (fun _ _ => rfl) (fun _ _ => by simp)
  have htr_cancel : ∀ (x : ℝ) (c : Curve), (c.map (translate x)).map (translate (-x)) = c := fun x c => by
    rw [N61_1.map_comp_curve (N5_2.continuous_translate x) (N5_2.continuous_translate (-x))]
    have hid : translate (-x) ∘ translate x = id := by
      funext p
      cases p with
      | infty => simp [translate, OnePoint.map]
      | coe z => simp [translate, OnePoint.map]
    rw [hid]
    exact N1_2.map_eq_self (N4_3Rep.hasRep c) fun _ _ => rfl
  have hlaw_x := N42_1WordField.word_flow_field_law hg_val.1 hk.1 g.x g.α
  have hlaw_y := N42_1WordField.word_flow_field_law hg_val.1 hk.1 g.y g.β
  have hm_tr_x : Measurable (fun h : HField => pullAdd hWin (fun z => z + (g.x : ℂ)) (fun _ => g.α * chi k) h) :=
    N4_1.measurable_pullAdd (differentiableOn_id.add (differentiableOn_const _))
      (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by change 0 < (z + (g.x : ℂ)).im; simpa using hz)
      (fun _ _ => by simp) continuousOn_const
  have hm_tr_y : Measurable (fun h : HField => pullAdd hWin (fun z => z + (g.y : ℂ)) (fun _ => g.β * chi k) h) :=
    N4_1.measurable_pullAdd (differentiableOn_id.add (differentiableOn_const _))
      (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by change 0 < (z + (g.y : ℂ)).im; simpa using hz)
      (fun _ _ => by simp) continuousOn_const
  have hAx_ae : ∀ᵐ h ∂g.steps.law,
      (Ψ (restrictField p.obsWin h)).1 =
        ((g.steps.line k g.x g.α h).map (translate (-g.x))).through Nx.inner.edge.trace
          |>.map (translate g.x) := by
    rw [← hlaw_x] at hGx_A
    filter_upwards [ae_of_ae_map hm_tr_x.aemeasurable hGx_A] with h hh
    simp only [Ψ]
    rw [hpull_comm g.x g.α Nx hNx_val hsub_x' h, hh]
    unfold Steps.line Launch.segment
    rw [htr_cancel]
    rfl
  have hAy_ae : ∀ᵐ h ∂g.steps.law,
      (Ψ (restrictField p.obsWin h)).2 =
        ((g.steps.line k g.y g.β h).map (translate (-g.y))).through Ny.inner.edge.trace
          |>.map (translate g.y) := by
    rw [← hlaw_y] at hGy_A
    filter_upwards [ae_of_ae_map hm_tr_y.aemeasurable hGy_A] with h hh
    simp only [Ψ]
    rw [hpull_comm g.y g.β Ny hNy_val hsub_y' h, hh]
    unfold Steps.line Launch.segment
    rw [htr_cancel]
    rfl
  refine ⟨Ψ, hΨ_m, hAx_ae.and hAy_ae, fun Bx hBx hMA => ?_, fun By hBy hMB => ?_⟩
  · filter_upwards [hGx_B Bx hBx hMA] with H hH u hu
    simp only [Ψ, hu, hH]
  · filter_upwards [hGy_B By hBy hMB] with H hH u hu
    simp only [Ψ, hu, hH]

/-! ### 3. Corridor-local `RecordCap` & `gateOrder` transfer via unconditioned mixture `≪` -/

/-- Transfers BOTH the countable calibrated `RecordCap` family (with `≪ localReference`, `valid`,
and `covers`) AND all five `gateOrder` clauses on a single `p : CorridorNestSpec g δ_col` from
the unconditioned reference mixture `(P_ref.restrict E_m).map T_p` directly to `g.steps.law`,
using `N27_4FiberDisint.ac_transfer_of_mixture` and `ae_transfer_of_mixture`! -/
theorem corridor_data_of_mixture {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col)
    {P_ref : Measure HField} [IsProbabilityMeasure P_ref]
    {E_m : Set HField} {T_p : HField → Fld p.obsWin}
    (hTp_aem : AEMeasurable T_p (P_ref.restrict E_m))
    (hac : g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_m).map T_p)
    {Ψ : Fld p.obsWin → Curve × Curve}
    {κ : Type} [Countable κ]
    (B_obs : κ → Set (Fld p.obsWin)) (hB_m : ∀ j, MeasurableSet (B_obs j))
    (R_obs : κ → Fld p.obsWin → RecordCap)
    (R_lift : κ → HField → RecordCap)
    (seg_obs : κ → Fld p.obsWin → Curve × Fld (hCap 2))
    (hseg_m : ∀ j, Measurable (seg_obs j))
    (hseg_g : ∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
      seg_obs j (restrictField p.obsWin h) =
        ((R_lift j h).segment (g.second k h),
         (R_lift j h).field k g.β h))
    (href_ac : ∀ j,
      ((P_ref.restrict (E_m ∩ T_p ⁻¹' B_obs j)).map (seg_obs j ∘ T_p)) ≪
        localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)))
    (href_valid : ∀ j, ∀ᵐ h ∂P_ref.restrict E_m,
      T_p h ∈ B_obs j →
        let c := Ψ (T_p h)
        (R_obs j (T_p h)).valid e (boundaryPassage k g.α c.1) (boundaryPassage k g.β c.2))
    (href_cov : ∀ᵐ h ∂P_ref.restrict E_m,
      let c := Ψ (T_p h)
      let a := boundaryPassage k g.α c.1
      let b := boundaryPassage k g.β c.2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ j, T_p h ∈ B_obs j ∧ (R_obs j (T_p h)).covers a b q.1 q.2)
    (href_order : ∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) →
      ∀ᵐ h ∂P_ref.restrict E_m,
        let c := Ψ (T_p h)
        let a := boundaryPassage k g.α c.1
        let b := boundaryPassage k g.β c.2
        (∀ q ∈ a.gateContacts b, p.captures a b q →
          a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e (g.height k) ∧
          a.noCommonNear b q.1 q.2 ∧
          (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
        (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
          p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2)))
    (hagree_valid : ∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
      (R_obs j (restrictField p.obsWin h)).valid e
        (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) →
      (R_lift j h).valid e (g.first k h) (g.second k h))
    (hagree_cov : ∀ᵐ h ∂g.steps.law,
      let c := Ψ (restrictField p.obsWin h)
      let a := boundaryPassage k g.α c.1
      let b := boundaryPassage k g.β c.2
      (∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ j, restrictField p.obsWin h ∈ B_obs j ∧ (R_obs j (restrictField p.obsWin h)).covers a b q.1 q.2) →
      ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
        ∃ j, restrictField p.obsWin h ∈ B_obs j ∧
          (R_lift j h).covers (g.first k h) (g.second k h) q.1 q.2)
    (hagree_order : ∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) →
      ∀ᵐ h ∂g.steps.law,
        let c := Ψ (restrictField p.obsWin h)
        let a := boundaryPassage k g.α c.1
        let b := boundaryPassage k g.β c.2
        ((∀ q ∈ a.gateContacts b, p.captures a b q →
            a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e (g.height k) ∧
            a.noCommonNear b q.1 q.2 ∧
            (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
          (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
            p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) →
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
            (g.first k h).onSide (g.second k h) q.1 q.2 e ∧
            (g.first k h).signed (g.second k h) k q.1 q.2 e (g.height k) ∧
            (g.first k h).noCommonNear (g.second k h) q.1 q.2 ∧
            (∀ n, ¬ (g.first k h).returning q.1 (K n) ∧ ¬ (g.second k h).returning q.2 (K n))) ∧
          (∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
            ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
              p.captures (g.first k h) (g.second k h) q₁ →
              p.captures (g.first k h) (g.second k h) q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) :
    let π := restrictField p.obsWin
    (∀ j,
      let μ := g.steps.law.restrict (π ⁻¹' B_obs j)
      let obs := fun h => ((R_lift j h).segment (g.second k h), (R_lift j h).field k g.β h)
      AEMeasurable obs μ ∧
      μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) ∧
      ∀ᵐ h ∂μ, (R_lift j h).valid e (g.first k h) (g.second k h)) ∧
    (∀ᵐ h ∂g.steps.law,
      ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
        ∃ j, π h ∈ B_obs j ∧ (R_lift j h).covers (g.first k h) (g.second k h) q.1 q.2) ∧
    (∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) →
      ∀ᵐ h ∂g.steps.law,
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
            (g.first k h).onSide (g.second k h) q.1 q.2 e ∧
            (g.first k h).signed (g.second k h) k q.1 q.2 e (g.height k) ∧
            (g.first k h).noCommonNear (g.second k h) q.1 q.2 ∧
            (∀ n, ¬ (g.first k h).returning q.1 (K n) ∧ ¬ (g.second k h).returning q.2 (K n))) ∧
          (∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
            ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
              p.captures (g.first k h) (g.second k h) q₁ →
              p.captures (g.first k h) (g.second k h) q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) := by
  intro π
  have hπ_m : Measurable π := N25_2.measurable_restrictField p.obsWin_sub_H
  refine ⟨fun j => ?_, ?_, fun K hK => ?_⟩
  · let μ := g.steps.law.restrict (π ⁻¹' B_obs j)
    let obs := fun h => ((R_lift j h).segment (g.second k h), (R_lift j h).field k g.β h)
    have hobs_aem : AEMeasurable obs μ :=
      ((hseg_m j).comp hπ_m).aemeasurable.congr (hseg_g j)
    have hmap_eq : μ.map obs = μ.map (seg_obs j ∘ π) := (Measure.map_congr (hseg_g j)).symm
    have hac_j : μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) := by
      rw [hmap_eq]
      exact ac_transfer_of_mixture hTp_aem hπ_m.aemeasurable hac (hB_m j) (hseg_m j) (href_ac j)
    have hval_tr := ae_transfer_of_mixture hTp_aem hπ_m.aemeasurable hac (href_valid j)
    have hval_μ : ∀ᵐ h ∂μ, (R_lift j h).valid e (g.first k h) (g.second k h) := by
      filter_upwards [(ae_restrict_iff' (hπ_m (hB_m j))).2 (hval_tr.mono fun h hh hm => hh hm),
        hagree_valid j] with h h1 h2
      exact h2 h1
    exact ⟨hobs_aem, hac_j, hval_μ⟩
  · have hcov_tr := ae_transfer_of_mixture hTp_aem hπ_m.aemeasurable hac href_cov
    filter_upwards [hcov_tr, hagree_cov] with h h1 h2
    exact h2 h1
  · have hord_tr := ae_transfer_of_mixture hTp_aem hπ_m.aemeasurable hac (href_order K hK)
    filter_upwards [hord_tr, hagree_order K hK] with h h1 h2
    exact h2 h1

end IGBlueprint.Lib.N27_4
