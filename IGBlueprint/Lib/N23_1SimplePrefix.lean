import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_7Dim

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- For a transient generated ray with a nonzero injective physical tip,
the entire normalized curve is simple, including the seed and infinity. -/
theorem path_simple_of_tip_inj {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hne : ∀ t, e.η t ≠ 0)
    (hi : Function.Injective e.η) : e.path.Simple := by
  rw [N24_5Ray.path_eq_ofRaw hg ht]
  apply N4_5B.simple_ofRaw
  have hlt (u v : unitInterval) (huv : (u : ℝ) < v) :
      N24_5Ray.rawPath hg ht u ≠ N24_5Ray.rawPath hg ht v := by
    intro he
    change N24_5Ray.pathFun e u = N24_5Ray.pathFun e v at he
    unfold N24_5Ray.pathFun at he
    have hv0 : ¬ (v : ℝ) ≤ 0 := not_le.2 (u.2.1.trans_lt huv)
    have hu1 : (u : ℝ) < 1 := huv.trans_le v.2.2
    by_cases hu0 : (u : ℝ) ≤ 0
    · rw [if_pos hu0,if_neg hv0] at he
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1] at he
        exact hne _ (OnePoint.coe_injective he).symm
      · rw [if_neg hv1] at he
        exact OnePoint.coe_ne_infty _ he
    · rw [if_neg hu0,if_pos hu1,if_neg hv0] at he
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1] at he
        have hl := hi (OnePoint.coe_injective he)
        have hq := Real.log_injOn_pos (div_pos (lt_of_not_ge hu0) (sub_pos.2 hu1))
          (div_pos (lt_of_not_ge hv0) (sub_pos.2 hv1)) hl
        have hh := (div_eq_div_iff (sub_ne_zero.2 hu1.ne') (sub_ne_zero.2 hv1.ne')).1 hq
        nlinarith
      · rw [if_neg hv1] at he
        exact OnePoint.coe_ne_infty _ he
  intro u v he
  rcases lt_trichotomy (u : ℝ) v with h | h | h
  · exact (hlt u v h he).elim
  · exact Subtype.ext h
  · exact (hlt v u h he.symm).elim

/-- At each capacity cut a simple generated plane path has a simple
prefix with exactly the prescribed past trace. Its complement has just
the one reciprocal disk component. -/
theorem prefix_simple_and_complement {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple) (T : ℝ) :
    (e.prefixTo T).Simple ∧ (e.prefixTo T).traceᶜ = e.domain T := by
  let f := fun u : ℝ => pt (N24_5Ray.arcFun e T u)
  have hf : ContinuousOn f unitInterval := OnePoint.continuous_coe.continuousOn.comp
    (N24_5Ray.continuousOn_arcFun hg T) (fun _ _ => mem_univ _)
  let q := N1_1.rawOf hf
  have hp : e.prefixTo T = Curve.ofRaw q := by
    unfold PlaneRay.prefixTo
    have he : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) = f := by
      funext t
      dsimp only [f,N24_5Ray.arcFun]
      split_ifs <;> rfl
    rw [he]
    exact N1_1.ofFun_eq_rawOf hf
  constructor
  · rw [hp]
    exact N4_5B.simple_ofRaw fun u v he => Subtype.ext
      (N24_5Ray.injOn_arcFun hg ht hs T u.2 v.2 (OnePoint.coe_injective he))
  · rw [hp,N4_7Dim.trace_ofRaw,N24_5Ray.domain_eq hg ht hs T,← N24_5Ray.image_arcFun e T]
    congr 1
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨N24_5Ray.arcFun e T u,⟨u,u.2,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩

/-- Every complementary component of a simple generated prefix has an
extended disk chart and the multiply visited set has zero harmonic
measure in every such chart. -/
theorem invisible_multiple_of_simple {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple) (T : ℝ) :
    ∀ V : Region, IsComp (e.prefixTo T).traceᶜ V → (∃ f, Extended f disc V) ∧
      ∀ f, Extended f disc V → volume {x ∈ Icc (0 : ℝ) fullTurn |
        1 < (e.prefixTo T).visits (f (cpt x))} = 0 := by
  obtain ⟨hS,hc⟩ := prefix_simple_and_complement hg ht hs T
  have hP : IsPreconnected (e.prefixTo T).traceᶜ := by
    rw [hc]
    exact isPreconnected_connectedComponentIn
  intro V hV
  obtain ⟨z,hz,rfl⟩ := hV
  rw [hP.connectedComponentIn hz,hc]
  refine ⟨⟨e.inv T,(N24_5Ray.atTip_of_generated hg T).1.1⟩,?_⟩
  intro f _
  have hset : {x ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo T).visits (f (cpt x))} = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have hv : ((e.prefixTo T).times (f (cpt x))).Subsingleton := fun a ha b hb =>
      hS ha.1 hb.1 (ha.2.trans hb.2.symm)
    exact (not_lt_of_ge (Set.encard_le_one_iff_subsingleton.2 hv)) hx.2
  rw [hset,measure_empty]

end IGBlueprint.Lib.N23_1
