import IGBlueprint.Lib.N78_MzhTxt
import IGBlueprint.Lib.N78_MvqLft
import IGBlueprint.Lib.N78_MvpTur
import IGBlueprint.Lib.N77_3FinSuh

/-!
# Node 78.1, `WalkStep`, 1: one chart with two walls

`wall_facts`: a chart into the half plane which is real on an interval has one integer there, and covers the half plane next to the wall. `two_walls`: the integers of two walls of one chart are tied
by the order of two points and of their images. `coord_lim`, `along_fin`: the chart `F` in the plane; on a run it has no pole. `beside`: the wall next to the edge, on each side of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzh
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mzd
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

attribute [-instance] IGBlueprint.curveTopology

theorem real_ne (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x

/-- What is known at a point of a wall with the integer `n`. -/
structure WallPt (φ : ℂ → ℂ) (a : ℂ → ℝ) (n : ℤ) (x : ℝ) : Prop where
  refl : ∃ G r, IsPosReflect φ G x r ∧ G x = (((φ x).re : ℝ) : ℂ)
  lim : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[H] (((φ x).re : ℝ) : ℂ))
  arg : Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))
  im : (φ x).im = 0
  cov : ∀ᶠ y in 𝓝[H] (((φ x).re : ℝ) : ℂ), y ∈ φ '' H

section Wall
variable {φ : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ φ H) (hm : MapsTo φ H H) (hi : InjOn φ H) (ha : Lift H φ a)
include hd hm hi ha

/-- **One wall.** -/
theorem wall_facts {s t : ℝ} (hst : s < t) (hc : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)) (h0 : ∀ x ∈ Ioo s t, (φ x).im = 0) :
    ∃ n : ℤ, ∀ x ∈ Ioo s t, WallPt φ a n x := by
  have hl : ∀ x ∈ Ioo s t, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (φ x)) := fun x hx => (hc x (.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  have him : ∀ x ∈ Ioo s t, Tendsto (fun u => (φ u).im) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have := (Complex.continuous_im.tendsto _).comp (hl x hx)
    rwa [h0 x hx] at this
  obtain ⟨n, m, -, -, h3, h4, Θ, h5⟩ := N78_Mvq.wall_lift hd hm hi ha hst him
  obtain ⟨m', -, -, h6⟩ := N78_Mva.real_map hd hm hi him
  have e : ∀ x ∈ Ioo s t, ∀ y : ℝ, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) → (φ x).re = y := fun x hx y hy => by
    have := real_ne x
    rw [tendsto_nhds_unique (hl x hx) (hy.mono_right nhdsWithin_le_nhds), Complex.ofReal_re]
  refine ⟨n, fun x hx => ?_⟩
  have e1 := e x hx _ (h3 x hx)
  have e2 := e x hx _ (h6 x hx).1
  refine ⟨e2 ▸ (h6 x hx).2, e1 ▸ h3 x hx, h4 x hx, h0 x hx, e1 ▸ ?_⟩
  obtain ⟨b1, b2⟩ := h5 x hx
  filter_upwards [b2, b1.eventually self_mem_nhdsWithin] with y c1 c2 using ⟨Θ y, c2, c1⟩

/-- **Two walls of one chart.** -/
theorem two_walls {x₁ x₂ : ℝ} {n₁ n₂ : ℤ} (hx : x₁ < x₂) (h₁ : WallPt φ a n₁ x₁) (h₂ : WallPt φ a n₂ x₂) :
    ((φ x₁).re < (φ x₂).re → n₂ = n₁) ∧ ((φ x₂).re < (φ x₁).re → n₂ = n₁ + 1) :=
  N78_Mvp.turn hd hm hi ha hx ⟨h₁.refl, h₁.arg⟩ ⟨h₂.refl, h₂.arg⟩

end Wall

/-! ### The chart `F` in the plane -/

section Coord
variable {F : SphereMap} {V : Set Sph}

theorem coord_eq {z : ℂ} (h : F (pt z) ≠ pole) : pt (localCoord F z) = F (pt z) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  show pt (value (F (pt z))) = _
  rw [← hw]; rfl

variable (hF : Extended F half V)
include hF

theorem bd_cont : Continuous fun x : ℝ => F (realPt x) :=
  hF.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) N9_8.realPt_mem_closure_half

omit hF in
theorem cl_pt {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  rcases hz.lt_or_eq with h | h
  · exact subset_closure ⟨z, h, rfl⟩
  · have : pt z = realPt z.re := congrArg pt (Complex.ext (by simp) (by simp [← h]))
    rw [this]; exact N9_8.realPt_mem_closure_half _

/-- The chart is continuous up to an interval without poles. -/
theorem coord_cont (hp : pole ∉ V) {s t : ℝ} (h : ∀ x ∈ Ioo s t, F (realPt x) ≠ pole) :
    ContinuousOn (localCoord F) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) := by
  have him : ∀ z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t, 0 ≤ z.im := by
    rintro z (hz | ⟨x, -, rfl⟩)
    · exact le_of_lt hz
    · simp
  have hne : ∀ z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t, F (pt z) ≠ pole := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact fun e => hp (e ▸ hF.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    · exact h x hx
  have h1 : ContinuousOn (fun z => F (pt z)) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) :=
    hF.2.comp OnePoint.continuous_coe.continuousOn fun z hz => cl_pt (him z hz)
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
  exact h1.congr fun z hz => coord_eq (hne z hz)

/-- **On a run the chart has no pole.** -/
theorem along_fin {c : Curve} {τ : ℝ → ℝ} {s t : ℝ} (h : Along (localCoord F) c τ s t) : ∀ x ∈ Ioo s t, F (realPt x) ≠ pole := by
  have hc := bd_cont hF
  have hrun : ContinuousOn (fun x => c.run (τ x)) (Ioo s t) := (N17_2Window.continuous_run c).comp_continuousOn h.1
  have hv : ∀ x : ℝ, F (realPt x) = pole → localCoord F x = 0 := fun x hx => by
    show value (F (realPt x)) = 0
    rw [hx]; rfl
  by_contra! hex
  obtain ⟨x, hx, e⟩ := hex
  -- the set where the run is at `0` and the chart infinite is open and closed
  have key : ∀ y ∈ Ioo s t, F (realPt y) = pole → ∀ᶠ z in 𝓝 y, F (realPt z) = pole := fun y hy ey => by
    by_contra hn
    have h1 : ∃ᶠ z in 𝓝 y, F (realPt z) ≠ pole := not_eventually.1 hn
    have h2 : Tendsto (fun z => c.run (τ z)) (𝓝 y) (𝓝 (pt 0)) := by
      have := (hrun.continuousAt (isOpen_Ioo.mem_nhds hy)).tendsto
      simp only [← (h.2 y hy).2] at this
      rwa [hv y ey] at this
    have h3 : Tendsto (fun z => F (realPt z)) (𝓝 y) (𝓝 pole) := ey ▸ hc.tendsto y
    have h4 : ∃ᶠ z in 𝓝 y, F (realPt z) = c.run (τ z) := (h1.and_eventually (isOpen_Ioo.mem_nhds hy)).mono fun z ⟨a, b⟩ => by
      rw [← (h.2 z b).2]; exact (coord_eq a).symm
    exact OnePoint.coe_ne_infty (0 : ℂ) (tendsto_nhds_unique_of_frequently_eq h3 h2 h4).symm
  have hcl : ∀ y ∈ Ioo s t, F (realPt y) = pole := by
    have ho : IsOpen {y | y ∈ Ioo s t ∧ F (realPt y) = pole} := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [isOpen_Ioo.mem_nhds hy.1, key y hy.1 hy.2] with z a b using ⟨a, b⟩
    have ho' : IsOpen {y | F (realPt y) ≠ pole} := (isOpen_compl_singleton (x := pole)).preimage hc
    intro y hy
    by_contra hne
    obtain ⟨z, hz, h1, h2⟩ := isPreconnected_Ioo _ _ ho ho' (fun z hz => by
      by_cases h5 : F (realPt z) = pole
      · exact .inl ⟨hz, h5⟩
      · exact .inr h5) ⟨x, hx, hx, e⟩ ⟨y, hy, hne⟩
    exact h2 h1.2
  exact N77_3Fin.Sup.ext_const hF (hx.1.trans hx.2) pole hcl

end Coord

/-! ### The wall next to the edge -/

/-- An interval without the points of a finite set. -/
theorem avoid (E₀ : Finset ℝ) {u v : ℝ} (h : u < v) : ∃ u' v', u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧ ∀ x ∈ Ioo u' v', x ∉ E₀ := by
  obtain ⟨x, hx, hx'⟩ := (Ioo_infinite h).exists_notMem_finset E₀
  have h1 : ((E₀ : Set ℝ)ᶜ) ∈ 𝓝 x := E₀.finite_toSet.isClosed.isOpen_compl.mem_nhds hx'
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨x, min (x + ε) v, hx.1.le, lt_min (by linarith) hx.2, min_le_right _ _, fun y hy => h2 ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hy.1], hy.2.trans_le (min_le_left _ _)⟩

/-- Next to a closed set `K` of the line, on the side of `0`, there is an interval with a property which holds near `K`. -/
theorem beside {K : Set ℝ} (hK : IsClosed K) (h0 : (0 : ℝ) ∉ K) {G : ℝ → Prop} (hG : ∀ q ∈ K, ∀ᶠ x in 𝓝 q, x ∉ K → G x) (E₀ : Finset ℝ) {t : ℝ} (ht : t ∈ K)
    (hpos : 0 < t) : ∃ u v, 0 ≤ u ∧ u < v ∧ v < t ∧ ∀ x ∈ Ioo u v, x ∉ K ∧ x ∉ E₀ ∧ G x := by
  set A := K ∩ Icc 0 t with hA
  have hAc : IsCompact A := isCompact_Icc.inter_left hK
  have hne : A.Nonempty := ⟨t, ht, hpos.le, le_rfl⟩
  obtain ⟨q, ⟨hqK, hq0, hqt⟩, hmin⟩ := hAc.exists_isLeast hne
  have hq : 0 < q := hq0.lt_of_ne fun e => h0 (e ▸ hqK)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hG q hqK)
  obtain ⟨u, v, a1, a2, a3, a4⟩ := avoid E₀ (show max 0 (q - ε) < q from max_lt hq (by linarith))
  obtain ⟨w, b1, b2⟩ := exists_between a2
  refine ⟨u, w, (le_max_left _ _).trans a1, b1, (b2.trans_le a3).trans_le hqt, fun x hx => ?_⟩
  have hx0 : 0 < x := ((le_max_left _ _).trans a1).trans_lt hx.1
  have hxq : x < q := (hx.2.trans b2).trans_le a3
  have hxK : x ∉ K := fun h => absurd (hmin ⟨h, hx0.le, hxq.le.trans hqt⟩) (not_le.2 hxq)
  refine ⟨hxK, a4 x ⟨hx.1, hx.2.trans b2⟩, h1 ?_ hxK⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [((le_max_right (0 : ℝ) (q - ε)).trans a1).trans_lt hx.1], by linarith⟩

theorem beside_neg {K : Set ℝ} (hK : IsClosed K) (h0 : (0 : ℝ) ∉ K) {G : ℝ → Prop} (hG : ∀ q ∈ K, ∀ᶠ x in 𝓝 q, x ∉ K → G x) (E₀ : Finset ℝ) {t : ℝ} (ht : t ∈ K)
    (hneg : t < 0) : ∃ u v, t < u ∧ u < v ∧ v ≤ 0 ∧ ∀ x ∈ Ioo u v, x ∉ K ∧ x ∉ E₀ ∧ G x := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := beside (K := Neg.neg ⁻¹' K) (G := fun x => G (-x)) (hK.preimage continuous_neg) (by simpa using h0)
    (fun q hq => (continuous_neg.tendsto q).eventually (hG (-q) hq)) (E₀.image Neg.neg) (t := -t) (by simpa using ht) (by linarith)
  refine ⟨-v, -u, by linarith, by linarith, by linarith, fun x hx => ?_⟩
  obtain ⟨a, b, c⟩ := h4 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨by simpa using a, fun h => b (Finset.mem_image.2 ⟨x, h, rfl⟩), by simpa using c⟩

end IGBlueprint.Lib.N78_Mzh
