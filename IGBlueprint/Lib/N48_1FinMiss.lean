import IGBlueprint.Lib.N48_1FinBank
import IGBlueprint.Lib.N29_15FinPair

/-!
# Node 48.1: a fixed simple point of the first ray is missed by the second ray

`miss_real`: a chord with one weight on each side misses a given real point. `fibre_miss`: in the fibre over the first ray a
point at a given time, visited once by the first ray, is not on the second ray. `ae_miss`: the same for a sample.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)
open IGBlueprint.Lib.N29_1 (ProperLine)

theorem miss_real {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ c ∂adjLaw k l r, realPt x ∉ c.trace := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact N15_7Fin.miss_neg hk hl hr h
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap N3_2.continuous_mirror
  have hM : MeasurableSet {c : Curve | realPt x ∉ c.trace} := by
    convert N6_3Fin.measurableSet_miss (isClosed_singleton (x := realPt x)) using 1
    ext c
    exact (disjoint_singleton_right).symm
  rw [← N3_2.adj_mirror k l r hk.1, inChart]
  refine (ae_map_iff hm.aemeasurable hM).2 ?_
  filter_upwards [N15_7Fin.miss_neg hk hr hl (show -x < 0 by linarith)] with c hc h
  refine hc ?_
  rw [N6_3Fin.map_trace_of N3_2.continuous_mirror] at h
  obtain ⟨z, hz, e⟩ := h
  have : z = realPt (-x) := by
    rw [← N1_1.mirror_mirror z, e, N5_4.mirror_realPt]
  exact this ▸ hz

variable {Ω : Type} [MeasurableSpace Ω]

section Fibre
variable {κ : Measure Ω} {p : Seed} {θ φ : ℝ} {a : PlaneRay} {b : Ω → PlaneRay} {g : Ω → PlaneField} {D : ℚ → Ω → PlaneField}

/-- The crossing of a given lens is a chordal path with the weights of the cone. -/
theorem crossing_law (hp : p.good) (hk : p.q < 4) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ)) (F : FibreData κ p θ φ a b g D)
    {l : Lens} (hl : l.based p θ a.sequence) (hs : l.scaled) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), Q c) : ∀ᵐ x ∂κ, Q (l.transit p φ (b x).sequence) := by
  have h1 := N15_6.hasLawOn_graphPath hp.1 (cone_ordered p ((φ - θ) * p.σ))
  rw [cone_field hp] at h1
  rw [← h1.2] at hQ
  have h2 := ae_of_ae_map h1.1 hQ
  rw [← (F.law l hl).2] at h2
  filter_upwards [ae_of_ae_map (F.law l hl).1 h2, N29_8Fib.fibre_graph hp hk hd F l hl hs] with x h3 h4
  rw [h4]; exact h3

theorem fibre_miss (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b g D) {s : ℝ} (hs : ∀ s', a.η s' = a.η s → s' = s) : ∀ᵐ x ∂κ, ∀ u, (b x).η u ≠ a.η s := by
  have := F.prob
  obtain ⟨x₀, hP₀⟩ := F.pair.exists
  have hoff : ∀ {i j : ℤ} {s' : ℝ}, deck i (a.tipLog s') = deck j (a.tipLog s) → s' = s ∧ i = j := by
    intro i j s' h
    have h1 := congrArg Complex.exp h
    rw [N29_5Fin.exp_deck, N29_5Fin.exp_deck, hP₀.old.exp, hP₀.old.exp] at h1
    have h2 := hs s' h1
    refine ⟨h2, ?_⟩
    by_contra hij
    exact N29_5Fin.deck_ne hij (a.tipLog s) (by rw [h2] at h; exact h)
  have d0 : ∀ w : ℂ, deck 0 w = w := fun w => by simp [deck]
  have r1 : a.tipLog s ∉ range (deck 1 ∘ a.tipLog) := by
    rintro ⟨s', h⟩
    have := (hoff (i := 1) (j := 0) (by rw [d0]; exact h)).2
    norm_num at this
  have r2 : deck 1 (a.tipLog s) ∉ range a.tipLog := by
    rintro ⟨s', h⟩
    have := (hoff (i := 0) (j := 1) (by rw [d0]; exact h)).2
    norm_num at this
  obtain ⟨l₁, h1, h1s, x₁, hx₁, e₁⟩ := lens_right hP₀ r1
  obtain ⟨l₂, h2, h2s, x₂, hx₂, e₂⟩ := lens_left hP₀ r2
  have hg := N29_15Fin.gap_mem hσ hd
  have hl0 := N29_8Fib.lam_pos hp
  have g1 : 0 < (p.r - (φ - θ) * p.σ) / lam p.q := div_pos (sub_pos.2 hg.2) hl0
  have g2 : 0 < (φ - θ) * p.σ / lam p.q := div_pos hg.1 hl0
  have hm : ∀ {x : ℝ}, x ≠ 0 → ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), realPt x ∉ c.trace := fun hx =>
    miss_real ⟨hp.1, hk⟩ (by linarith) (by linarith) hx
  filter_upwards [F.pair, crossing_law hp hk hd F h1 h1s (hm hx₁.ne'), crossing_law hp hk hd F h2 h2s (hm hx₂.ne)]
    with x hP m1 m2 u hu
  have hexp : Complex.exp ((b x).tipLog u) = Complex.exp (a.tipLog s) := by rw [hP.new.exp, hP.old.exp, hu]
  obtain ⟨k, hk'⟩ := N29_5Fin.exp_eq_deck hexp
  rcases N29_15Fin.on_walls hP hu with ⟨s', h3⟩ | ⟨s', h3⟩
  · rw [hk'] at h3
    have h4 := hoff (i := 0) (j := k) (by rw [d0]; exact h3)
    rw [← h4.2, d0] at hk'
    exact m1 (of_touch hP h1.1 hx₁.ne' (hk'.trans e₁.symm))
  · rw [hk'] at h3
    have h4 := hoff (i := 1) (j := k) h3
    rw [← h4.2] at hk'
    exact m2 (of_touch hP h2.1 hx₂.ne (hk'.trans e₂.symm))

end Fibre

theorem meas_hit (s : ℝ) : MeasurableSet {z : RayPath × RayPath | ∃ u, (rayDecode z.2).η u = (rayDecode z.1).η s} := by
  have h : IsClosed {q : (RayPath × RayPath) × ℝ | q.1.2.2.2 q.2 = q.1.1.2.2 s} := isClosed_eq (by fun_prop) (by fun_prop)
  exact measurableSet_setOfPred.2 (N29_8Plane.meas_ex h)

variable {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- **At a given time the first ray is at a multiple point or off the second ray.** -/
theorem ae_miss {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (S : Smp P p θ h γ e j) (hσ : 0 < p.σ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (s : ℝ) :
    ∀ᵐ x ∂P, (∀ s', (e x 0).η s' = (e x 0).η s → s' = s) → ∀ u, (nu e j x).η u ≠ (e x 0).η s := by
  have h1 := N29_15Fin.from_fibres S hd (A := fun a => ∀ s', a.η s' = a.η s → s' = s) (meas_hit s) fun a κ hA F => by
    filter_upwards [fibre_miss S.good S.lt hσ hd F hA] with y hy hn
    obtain ⟨u, hu⟩ := hn
    exact hy u hu
  filter_upwards [h1] with x hx hA u hu
  obtain ⟨c, d, hc, hd', hn⟩ := hx hA
  exact hn ⟨u, by rw [hc, hd']; exact hu⟩

end IGBlueprint.Lib.N48_1Fin
