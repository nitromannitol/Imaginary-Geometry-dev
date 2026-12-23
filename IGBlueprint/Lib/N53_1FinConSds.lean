import IGBlueprint.Lib.N53_1FinConNub
import IGBlueprint.Lib.N53_1FinConTwo
import IGBlueprint.Lib.N53_1FinHHit
import IGBlueprint.Lib.N53_1FinInt
import IGBlueprint.Lib.N53_1FinMea

/-!
# Node 53.1: `SideStep` from its form given the walls

`low_dk`: the interpolation in another section. `past_aem`: the past of a label is measurable. `sideStep_two`: `SideTwo → SideStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_12Fin (Pt)
open IGBlueprint.Lib.N36_2Fin (dk dk_vertex dk_pk)
open IGBlueprint.Lib.N42_4Fin (r_pos prob_wp)
open IGBlueprint.Lib.N46_2Fin (rayOf)

variable {K : ℝ} {G : HGraph} {p : Seed} {S : ℝ → ℂ}

theorem strip_dk (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) (n : ℤ) :
    (strip fun s => deck n (S s)) = (strip S).map (dk n) := by
  have c1 : ContinuousOn (fun t => pt (stp S t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot)
  have h1 : (strip S).map (dk n) = Curve.ofFun fun t => dk n (pt (stp S t)) := N62_7Fin.map_ofFun c1 ((dk n).continuous.comp_continuousOn c1)
  rw [h1]
  refine N1_2.ofFun_congr fun t ht => ?_
  show pt (stp (fun s => deck n (S s)) t) = dk n (pt (stp S t))
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [stp_zero, stp_zero]; exact (dk_vertex _).2.symm
  · rw [stp_one, stp_one]; exact (dk_vertex _).1.symm
  · rw [stp_mid _ h, stp_mid _ h, dk_pk]

/-- **The interpolation in another section.** -/
theorem low_dk (I : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, lowInterpolation K G p (shift x.rep (n * p.r)) = (lowInterpolation K G p x.rep).map (dk n) := by
  filter_upwards [pathStep' K G p I hp] with x ⟨S, H⟩ n
  rw [H.low_eq n, H.eq0]
  exact strip_dk H.cont H.top H.bot n

theorem past_aem (I : Inp K G) (hp : p.sector K) (n : ℤ) (u : ℂ) :
    AEMeasurable (fun x : WPField p.r => (lowInterpolation K G p (shift x.rep (n * p.r))).through {packed u}) (wpField p.r) := by
  have hm : Measurable fun c : Curve => (c.map (dk n)).through {packed u} := (N37_3.measurable_through isClosed_singleton).comp (N61_1.measurable_cmap (dk n).continuous)
  refine (hm.comp_aemeasurable (measStep' K G p I hp)).congr ?_
  filter_upwards [low_dk I hp] with x hx
  show ((lowInterpolation K G p x.rep).map (dk n)).through _ = _
  rw [hx n]

/-- **`SideStep` from `SideTwo`.** -/
theorem sideStep_two (h : SideTwo) : SideStep := by
  intro K G p v I hp hv
  have := prob_wp hp
  have hg := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  refine full_of_two hp (A := fun g => ∀ j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p g) →
    Between (regularArms p g (deck j v.log)).1 (regularArms p g (deck j v.log)).2 (pastSet (lowInterpolation K G p g) (deck j v.log))) ?_ (h K G p v I hp hv)
  have key : ∀ n j : ℤ, NullMeasurableSet {x : WPField p.r | deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) →
      Between (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).1 (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).2
        (pastSet (lowInterpolation K G p (shift x.rep (n * p.r))) (deck j v.log))} (wpField p.r) := fun n j => by
    obtain ⟨a, a1, a2⟩ := N46_2Fin.ray_measurable p hg hq (deck j v.log) (period p.q / 4) n
    obtain ⟨b, b1, b2⟩ := N46_2Fin.ray_measurable p hg hq (deck j v.log) (3 * period p.q / 4) n
    have h1 := btw_event a1.aemeasurable b1.aemeasurable (past_aem I hp n (deck j v.log))
    refine ((band_null I.narrow hp hv n j).compl.union h1).congr ?_
    filter_upwards [a2, b2] with x a3 b3
    have e1 := a3.2
    have e2 := b3.2
    have e3 : regularArms p (shift x.rep (n * p.r)) (deck j v.log) = (rayOf (a x), rayOf (b x)) := by unfold regularArms; rw [e1, e2]
    refine propext ⟨?_, fun h => ?_⟩
    · rintro (h | h) hu
      · exact absurd hu h
      · rw [e3]; exact h
    · by_cases hu : deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r)))
      · have h2 := h hu
        rw [e3] at h2
        exact .inr h2
      · exact .inl hu
  simp only [ofPred_forall] at key ⊢
  exact .iInter fun n => .iInter fun j => key n j

end IGBlueprint.Lib.N53_1Fin
