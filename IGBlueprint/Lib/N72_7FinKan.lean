import IGBlueprint.Lib.N72_7FinKanLaw
import IGBlueprint.Lib.N72_7FinFkrDefs

/-!
# Node 72.7, the foot at the critical weight: `AngleStep`

The walk with the angles lowered by `a` in the field higher by `a χ` is the same walk (`angleStep`). `sh_valid`, `sh_permits`: the changed plan. `cu_eq`: the two curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_7Fin.Fot (up cu)

namespace Kan

variable {k a : ℝ} {b : Steps} {u : BoundaryPlan}

theorem meas_low (a : ℝ) : Measurable (low a) := by
  refine measurable_map (l := fun l : WordLog => l) measurable_id (f := fun _ (e : WordEvent) => (⟨e.θ - a, e.active, e.direction, e.duration, e.naturalEnd, e.used⟩ : WordEvent)) ?_
  have h0 : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) := comap_measurable _
  have h1 : Measurable fun e : WordEvent => (⟨e.θ - a, e.active, e.direction, e.duration, e.naturalEnd, e.used⟩ : WordEvent) :=
    measurable_comap_iff.2 (((measurable_fst.comp h0).sub_const a).prodMk (measurable_snd.comp h0))
  exact h1.comp measurable_snd

theorem sh_valid (hu : u.valid) (a : ℝ) : BoundaryPlan.valid (u.map (sh a)) := by
  refine ⟨fun h => hu.1 (List.map_eq_nil_iff.1 h), fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨i, h1, rfl⟩ := List.mem_map.1 hi
    obtain ⟨h2, h3, h4⟩ := hu.2.1 i h1
    exact ⟨h2.comp (((meas_low _).comp measurable_fst).prodMk measurable_snd), h3.comp (((meas_low _).comp measurable_fst).prodMk measurable_snd),
      fun r x y t h => h4 _ x y t h⟩
  · obtain ⟨i, h1, rfl⟩ := List.mem_map.1 hi
    obtain ⟨j, h2, rfl⟩ := List.mem_map.1 hj
    show |i.θ - a - (j.θ - a)| ≤ π
    rw [sub_sub_sub_cancel_right]
    exact hu.2.2 i h1 j h2

theorem sh_permits (h : b.permits k u) (a : ℝ) : (b.withHeight (a * chi k)).permits k (u.map (sh a)) := by
  intro i hi s x hx hc
  obtain ⟨i, h1, rfl⟩ := List.mem_map.1 hi
  have e : (b.withHeight (a * chi k)).reading k (sh a i).θ s x = b.reading k i.θ s x := by
    show -1 + s.sign * (b.value x + a * chi k + (i.θ - a) * chi k) / lam k = -1 + s.sign * (b.value x + i.θ * chi k) / lam k
    congr 3; ring
  rw [e]
  exact h i h1 s x hx hc

theorem map_up (u : BoundaryPlan) (θ a : ℝ) (s : Side) : up (u.map (sh a)) (θ - a) s = (up u θ s).map (sh a) := by
  unfold up
  rw [List.map_append]; rfl

/-- **The two curves are almost surely equal.** -/
theorem cu_eq (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (a : ℝ) :
    ∀ᵐ h ∂b.law, cu k (b.withHeight (a * chi k)) (u.map (sh a)) (shift h (a * chi k)) = cu k b u h := by
  filter_upwards [ae_all_iff.2 (ae_lk hk hb hu ha (sh_valid hu a) (sh_permits ha a))] with h g
  have hc : Outward.count k (b.withHeight (a * chi k)) (u.map (sh a)) (shift h (a * chi k)) = Outward.count k b u h := by
    unfold Outward.count
    exact congrArg sInf (Set.ext fun n => (g n).ended)
  unfold cu Outward.result
  rw [hc]
  exact (g _).past

/-- The empty plan does not move. -/
theorem cu_nil (k : ℝ) (b : Steps) (h : HField) : cu k b [] h = .const (realPt 0) := by
  have h1 : ∀ n, Outward.atStage k b [] h n = Outward.initial k b h := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [atStage_succ, ih]; exact step_ended (Or.inr (Nat.zero_le _))
  unfold cu Outward.result
  rw [h1]; rfl

end Kan

open Kan in
/-- **The walk with other angles.** -/
theorem Fkr.angleStep : Fkr.AngleStep := by
  intro k b u θ a s hk hb hu ha
  refine ⟨u.map (sh a), ?_, ?_, ?_⟩
  · rw [map_up]; exact sh_valid hu a
  · rw [map_up]; exact sh_permits ha a
  have h2 := cu_eq hk hb hu ha a
  have h1 : ∀ᵐ h ∂b.law, cu k (b.withHeight (a * chi k)) (u.map (sh a)) (shift h (a * chi k)) = cu k b u h := by
    by_cases h0 : u = []
    · subst h0
      exact Eventually.of_forall fun h => (cu_nil _ _ _).trans (cu_nil _ _ _).symm
    have hm : ∀ i ∈ u, i ∈ up u θ s := fun i hi => List.mem_append_left _ hi
    exact cu_eq hk hb ⟨h0, fun i hi => hu.2.1 i (hm i hi), fun i hi j hj => hu.2.2 i (hm i hi) j (hm j hj)⟩ (fun i hi => ha i (hm i hi)) a
  filter_upwards [h1, h2] with h g1 g2
  exact ⟨g1, by rw [map_up]; exact g2⟩

end IGBlueprint.Lib.N72_7Fin
