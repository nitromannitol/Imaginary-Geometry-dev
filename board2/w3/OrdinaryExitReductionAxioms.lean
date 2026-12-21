import IGBlueprint.S23
import IGBlueprint.Lib.N23_1EntranceGeometry
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.CurvePartClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- The ordinary prefix assertions persist when the ray is stopped precisely
at the endpoint of that prefix. -/
theorem ordinaryTo_absolute_of_generated {e : PlaneRay} (hg : e.generated) {T : ℝ}
    (ho : e.ordinaryTo T) : (e.absolute T).ordinaryTo T := by
  have hgeom := N30_1PastGeometry.geometricTo_absolute (hg T) le_rfl
  refine ⟨noCross_of_geometricTo hgeom,?_,?_⟩
  · obtain ⟨l,hc,hi,he⟩ := ho.2.1
    refine ⟨l,hc,hi,fun t ht => ?_⟩
    change Complex.exp (l t) = e.η (min T t)
    rw [min_eq_right ht]
    exact he t ht
  · intro t ht
    obtain ⟨hn,hinv⟩ := ho.2.2 t ht
    have hpre : (e.absolute T).prefixTo t = e.prefixTo t := by
      unfold PlaneRay.prefixTo
      apply N5_2.ofFun_congr
      intro u hu
      by_cases hu0 : u ≤ 0
      · simp [hu0]
      · have hlog : Real.log u ≤ 0 := Real.log_nonpos (by linarith) hu.2
        have htu : t+Real.log u ≤ T := by linarith
        simp [hu0,PlaneRay.absolute,Function.comp_def,min_eq_right htu]
    refine ⟨?_,?_⟩
    · change e.η (min T t) ≠ 0
      rwa [min_eq_right ht]
    · rw [hpre]
      exact hinv

/-- Strictly stopped entrance samples satisfy ordinary geometry at their
compact exit time. This is the deterministic portion of the transfer
requested in IG.tex 9808. -/
theorem ae_ordinary_stopped_entrance {p : Seed} (hp : p.good) (hq : p.q < 4) {V U : Window}
    (hV : exitWindow V U) :
    ∀ᵐ e ∂p.rayLaw, (e.exitRay V).ordinaryTo ((e.exitRay V).exitTime V) := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,ae_ordinary_prefix_geometry hp hq,
    (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with e hg ho hInfty
  have htip : N29_1.TipProps e := ⟨N24_5.continuous_η_of_generated hg.1,(hg.1 0).1,N24_5.tendsto_cobounded_of_pt hInfty⟩
  have hVb : Bornology.IsBounded (points V) := hV.2.2.1.isBounded.subset subset_closure
  have hT := N29_1.exitTime_absolute htip hV.1 hVb
  change (e.absolute (e.exitTime V)).ordinaryTo ((e.absolute (e.exitTime V)).exitTime V)
  rw [hT]
  exact ordinaryTo_absolute_of_generated hg.1 (ho _)

/-- Exact remaining proper-exit premise for the frozen conjunction. All
other clauses are supplied by the verified actual law geometry. -/
theorem n23_1_of_exit_geometry (p : Seed) (hp : p.good) (hq : p.q < 4)
    (hexit : ∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip := by
  exact ⟨ae_ordinary_prefix_geometry hp hq,hexit,chordal_clause hp hq,
    fun w g hg y hy hyw => ae_radial_circle_polar ⟨hp.1,hq⟩ hp.2 hg hy hyw⟩

/-- A proper-exit density construction needs only a supported reference
exit law and finite positive tilt to transfer the ordinary geometry. -/
theorem ae_ordinary_exit_of_tilt {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J₀ : Measure (ExitPair U)} {w : ExitPair U → ℝ}
    (h₀ : ∀ᵐ x ∂J₀, x.1.ordinaryTo (x.1.exitTime V))
    (hTilt : IsTilt (exitJoint p m V U) J₀ w) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V) := by
  have hAC : exitJoint p m V U ≪ J₀ := by
    rw [hTilt.2.2.2]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  exact hAC.ae_le h₀

end IGBlueprint.Lib.N23_1
#print axioms IGBlueprint.Lib.N23_1.ordinaryTo_absolute_of_generated
#print axioms IGBlueprint.Lib.N23_1.ae_ordinary_stopped_entrance
#print axioms IGBlueprint.Lib.N23_1.n23_1_of_exit_geometry
#print axioms IGBlueprint.Lib.N23_1.ae_ordinary_exit_of_tilt
