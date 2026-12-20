import IGBlueprint.Lib.N29_4ObservedMark
import IGBlueprint.Lib.N29_4HighRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The derivative of the decoded hydrodynamic map, set to zero outside
its surviving domain. -/
def observedDeriv (a : HalfPath) (t : ℝ≥0) (z : ℂ) : ℂ :=
  let K := decodedPrefix a t '' Icc 0 t
  if z ∈ H \ fillH K then deriv (ConformalImage.mapOut (fillH K)) z else 0

theorem measurable_observedDeriv {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hA : ∀ u, Measurable[F u] fun x => (X x).η u) (t : ℝ≥0) (z : ℂ) :
    Measurable[F t] fun x => observedDeriv (X x) t z := by
  let η := fun x => decodedPrefix (X x) t
  let K := fun x => η x '' Icc 0 t
  have hc : ∀ x, Continuous (η x) := fun x => decodedPrefix_continuous (X x) t
  have hKc : ∀ x, IsCompact (K x) := fun x => isCompact_Icc.image (hc x)
  have hKp : ∀ x, IsPreconnected (K x ∪ Restart.lowerHalf) := by
    intro x
    have h0 : (0 : ℂ) ∈ K x := ⟨0,⟨le_rfl,by positivity⟩,decodedPrefix_zero (X x) t⟩
    exact (isPreconnected_Icc.image _ (hc x).continuousOn).union 0 h0 Restart.zero_mem_lowerHalf isPreconnected_lowerHalf
  have hdy := @Restart.RetAux79.isDyadicHitMeasurable_prefix Ω (F t) η t hc
    (fun u _ => measurable_decodedPrefix hA t u)
  have hm := @Restart.measurable_indicator_deriv_mapOut Ω (F t) K hdy hKc hKp z
  convert hm using 1
  funext x
  unfold observedDeriv
  simp [Set.indicator,K,η]
  rfl

theorem observedDeriv_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {z : ℂ} (hz : z ∈ a.exterior t) :
    observedDeriv a t z = deriv (a.g t) z := by
  have he : decodedPrefix a t '' Icc 0 t = a.track t := by
    unfold HalfPath.track
    rw [decodedPrefix_eq ha]
    apply image_congr
    intro u hu
    rw [min_eq_left hu.2]
  have hz' := hz
  rw [exterior_eq_fill ha] at hz'
  unfold observedDeriv
  dsimp only
  rw [he,if_pos hz']
  apply EventuallyEq.deriv_eq
  filter_upwards [(exterior_open ha t).mem_nhds hz] with v hv
  rw [exterior_eq_fill ha] at hv
  exact IsMapOut.eqOn (prefix_hull ha t) (ConformalImage.isMapOut_mapOut (prefix_hull ha t)) (actual_mapOut ha t) hv

/-- The actual support edge is the side-specific zero mark. -/
theorem mark_zero_eq_edge {a : HalfPath} (ha : a.valid) (s : Side) (t : ℝ≥0) :
    a.mark s 0 t = a.edge s t := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have he : 0 ≤ a.extent s t := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
  simp [HalfPath.mark,he]

end IGBlueprint.Lib.N29_4
