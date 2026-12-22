import IGBlueprint.Lib.N29_15FinGeo
import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N14_1Pocket

/-!
# Node 29.15: the second ray for a fixed first ray

For a fixed first ray, the crossing of one lens is a chordal path with the weights of the cone. `fibre_meet`: if the gap
is so small that the chord touches the right half line, then the second ray meets the first ray almost surely.
`fibre_apart`: if the chord touches no half line and the first ray is injective, then the rays are disjoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

/-- The two rays have a common point. -/
def Meets (a b : PlaneRay) : Prop := ∃ s u, b.η u = a.η s

/-- The pairs of coded rays with a common point are a Borel set. -/
theorem measurable_meets : MeasurableSet {z : RayPath × RayPath | Meets (rayDecode z.1) (rayDecode z.2)} := by
  have h : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.1.2.2.2 q.2.2 = q.1.1.2.2 q.2.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert measurableSet_setOfPred.2 (N29_8Plane.meas_ex h) using 1
  ext z
  constructor
  · rintro ⟨s, u, h⟩; exact ⟨(s, u), h⟩
  · rintro ⟨⟨s, u⟩, h⟩; exact ⟨s, u, h⟩

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {p : Seed} {θ φ : ℝ} {a : PlaneRay}
  {b : Ω → PlaneRay} {g : Ω → PlaneField} {D : ℚ → Ω → PlaneField}

/-- The crossing of one lens is a chordal path with the weights of the cone. -/
theorem exists_crossing (hp : p.good) (hk : p.q < 4) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ)) (F : FibreData κ p θ φ a b g D) :
    ∃ l : Lens, l.based p θ a.sequence ∧ ∀ Q : Curve → Prop,
      (∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), Q c) → ∀ᵐ x ∂κ, Q (l.transit p φ (b x).sequence) := by
  have := F.prob
  obtain ⟨x, hx⟩ := F.pair.exists
  obtain ⟨l, hl, hs⟩ := exists_lens hx
  refine ⟨l, hl, fun Q hQ => ?_⟩
  have h1 := N15_6.hasLawOn_graphPath hp.1 (cone_ordered p ((φ - θ) * p.σ))
  rw [cone_field hp] at h1
  rw [← h1.2] at hQ
  have h2 := ae_of_ae_map h1.1 hQ
  rw [← (F.law l hl).2] at h2
  filter_upwards [ae_of_ae_map (F.law l hl).1 h2, N29_8Fib.fibre_graph hp hk hd F l hl hs] with x h3 h4
  rw [h4]; exact h3

theorem gap_mem (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ)) : (φ - θ) * p.σ ∈ Ioo 0 p.r :=
  ⟨mul_pos hd.1 hσ, (lt_div_iff₀ hσ).1 hd.2⟩

/-- **A small gap**: the second ray meets the first ray. -/
theorem fibre_meet (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b g D) (hs : (φ - θ) * p.σ / lam p.q - 2 < avoid p.q) : ∀ᵐ x ∂κ, Meets a (b x) := by
  obtain ⟨l, hl, h⟩ := exists_crossing hp hk hd F
  have hg := gap_mem hσ hd
  have hl0 := N29_8Fib.lam_pos hp
  have h1 : 0 < (p.r - (φ - θ) * p.σ) / lam p.q := div_pos (sub_pos.2 hg.2) hl0
  have h2 : 0 < (φ - θ) * p.σ / lam p.q := div_pos hg.1 hl0
  have h3 := N15_7Fin.early_ae (k := p.q) ⟨hp.1, hk⟩ (l := (p.r - (φ - θ) * p.σ) / lam p.q - 2)
    (r := (φ - θ) * p.σ / lam p.q - 2) (by linarith) (by linarith) .right hs
  filter_upwards [F.pair, h _ h3] with x hP ⟨t, ht, y, hy, _, he⟩
  refine touch_meet hP hl.1 (fun h0 => ?_) ht he
  rw [h0] at hy
  exact absurd (show 0 < Side.right.sign * (0 : ℝ) from hy) (by simp)

/-- **A large gap on both sides**: the second ray does not meet the first ray. -/
theorem fibre_apart (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b g D) (hr : avoid p.q ≤ (φ - θ) * p.σ / lam p.q - 2)
    (hl' : avoid p.q ≤ (p.r - (φ - θ) * p.σ) / lam p.q - 2) (ha : Function.Injective a.η) :
    ∀ᵐ x ∂κ, ¬ Meets a (b x) := by
  obtain ⟨l, hl, h⟩ := exists_crossing hp hk hd F
  have hg := gap_mem hσ hd
  have hw := N29_8Fib.cone_legal hp hg
  have h3 := N14_1.ae_avoid_full_of_threshold (k := p.q) ⟨hp.1, hk.le⟩ hw .right fun r h0 => by
    rw [coneWord, N7_1.cum_adj_right _ _ h0]; exact hr
  have h4 := N14_1.ae_avoid_full_of_threshold (k := p.q) ⟨hp.1, hk.le⟩ hw .left fun r h0 => by
    rw [coneWord, N7_1.cum_adj_left _ _ h0]; exact hl'
  filter_upwards [F.pair, h _ h3, h _ h4] with x hP h5 h6
  rintro ⟨s, u, he⟩
  obtain ⟨y, hy, hyt⟩ := meet_touch hP ha hl.1 he
  rcases lt_or_gt_of_ne hy with h7 | h7
  · exact Set.disjoint_left.1 h6 hyt (show 0 < Side.left.sign * y by
      show 0 < -1 * y; linarith)
  · exact Set.disjoint_left.1 h5 hyt (show 0 < Side.right.sign * y by
      show 0 < 1 * y; linarith)

end IGBlueprint.Lib.N29_15Fin
