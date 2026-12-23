import IGBlueprint.Lib.N40_4FinBta

/-!
# Node 40.4: the entry of a gap does not change under the slides over the gap

`inv_ae`: given the walls, the data of the switched ray at the entry of a gap do not change if a smooth function with support over
the gap is added to the field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.Lib.N22_1Fin (SamePast)

variable {p : Seed} {K : ℝ} {u : StrictPlan} {d : Walls} {h h' : PlaneField} {l : Lens}

/-- The run is the same up to the time `T`. -/
structure SameTo (c c' : HeldRay) (T : ℝ) : Prop where
  ray : SamePast c'.e c.e T
  marks : ∀ t ≤ T, c'.marks t = c.marks t
  stages : c'.stages.filter (fun i => decide (i.2 ≤ T)) = c.stages.filter (fun i => decide (i.2 ≤ T))

theorem SameTo.trace {c c' : HeldRay} {T : ℝ} (H : SameTo c c' T) : c'.e.trace T = c.e.trace T :=
  congrArg (insert 0) (image_congr fun _ ht => H.ray.η ht)

theorem SameTo.observed {c c' : HeldRay} {T : ℝ} (H : SameTo c c' T) : c'.observedTo T = c.observedTo T := by
  have hU : c'.e.U T = c.e.U T := H.ray.U self_mem_Iic
  have hi : c'.e.index T = c.e.index T := by unfold PlaneRay.index; rw [hU]
  have hn : c'.e.noLift T = c.e.noLift T := by
    have k1 : (fun s => fracTurn (c'.e.U T) + (c'.e.U (min s T) - c'.e.U T)) = fun s => fracTurn (c.e.U T) + (c.e.U (min s T) - c.e.U T) :=
      funext fun s => by rw [hU, H.ray.U (min_le_right s T)]
    have k2 : c'.e.X ∘ min T = c.e.X ∘ min T := funext fun s => H.ray.X (min_le_left T s)
    have k3 : c'.e.η ∘ min T = c.e.η ∘ min T := funext fun s => H.ray.η (min_le_left T s)
    unfold PlaneRay.noLift
    rw [k1, k2, k3]
  have hm : (fun t => c'.marks (min t T)) = fun t => c.marks (min t T) := funext fun t => H.marks _ (min_le_right t T)
  have k (c : HeldRay) : c.observedTo T = (c.e.noLift T, c.stages.filter (fun i => decide (i.2 ≤ T)),
    fun t => (((fun t => c.marks (min t T)) t).w + c.e.index T * fullTurn,
      ((fun t => c.marks (min t T)) t).data.map fun x => (x.1 + c.e.index T * fullTurn, x.2))) := rfl
  rw [k, k, hi, hn, H.stages, hm]

/-- **The data at the entry agree.** -/
theorem before_eq (B : Btw u p d h) (B' : Btw u p d h') (hl : l.occupied p d)
    (hA : ∀ s, packed ((line u p h).pos s) = l.entry → SameTo (run u p h) (run u p h') s) :
    beforeGap u p l h' = beforeGap u p l h := by
  by_cases hne : l.entry = pt (-1)
  · unfold beforeGap; rw [ite_eq_left hne, ite_eq_left hne]
  · obtain ⟨s, h1, -⟩ := B.hit hl hne
    have H := hA s h1
    have h2 : packed ((line u p h').pos s) = l.entry := by
      rw [← h1, B.pos, B'.pos, N29_1.tipLog_congr (H.ray.U self_mem_Iic) H.trace]
    have hi : (run u p h').e.index s = (run u p h).e.index s := by
      unfold PlaneRay.index; rw [H.ray.U self_mem_Iic]
    unfold beforeGap
    rw [ite_eq_right hne, ite_eq_right hne, B.time h1, B'.time h2]
    show some (s, (run u p h').e.index s, (run u p h').observedTo s) = some (s, (run u p h).e.index s, (run u p h).observedTo s)
    rw [hi, H.observed]

/-- **The data at the entry under the slides over the gap.** -/
theorem inv_ae (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) {J : Walls → Measure PlaneField}
    (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {ι : Type} [Countable ι] (F : ι → Sl) :
    ∀ᵐ d ∂(wpField p.r).map (walls p), (∀ᵐ h ∂J d, Btw u p d h) ∧ ∀ l : Lens, l.occupied p d → ∀ i,
      tsupport (F i).1 ⊆ Complex.exp '' points l.dom →
        (J d).map (fun h => h + regular ⊤ (F i).1) = (J d).withDensity (dens (F i)) ∧
        ∀ᵐ h ∂J d, beforeGap u p l (h + regular ⊤ (F i).1) = beforeGap u p l h := by
  have := prob_wp hp
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hW := std_walls hp hJ.1
  have hP : N22_1Fin.StdAe (wpField p.r) := stdAe_wp hr
  have t1 := trans_ae hJ hP hW (q := fun d h => Btw u p d h) (btw_ae h403 hp hu)
  have t2 : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ i, ∀ᵐ h ∂J d, d ∈ Off (F i) →
      ∀ T, Disjoint (tsupport (F i).1) ((run u p h).e.trace T) → SameTo (run u p h) (run u p (h + regular ⊤ (F i).1)) T := by
    refine ae_all_iff.2 fun i => trans_ae hJ hP hW (q := fun d h => d ∈ Off (F i) →
      ∀ T, Disjoint (tsupport (F i).1) ((run u p h).e.trace T) → SameTo (run u p h) (run u p (h + regular ⊤ (F i).1)) T) ?_
    filter_upwards [run_slid hp hu (F i), off_avoid hp (F i)] with x a1 a2 a3 T hT
    obtain ⟨b1, b2, b3⟩ := a1 (a2 a3).1 (a2 a3).2 T hT
    exact ⟨b1, b2, b3⟩
  have t3 : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ i, d ∈ Off (F i) →
      (J d).map (fun h => h + regular ⊤ (F i).1) = (J d).withDensity (dens (F i)) := ae_all_iff.2 fun i => tilt_ker hp hJ (F i)
  obtain ⟨L, hL, he, -⟩ := exists_cl hJ
  filter_upwards [t1, t2, t3, he] with d a1 a2 a3 a4
  have : IsProbabilityMeasure (J d) := a4 ▸ hL.isProbabilityMeasure d
  refine ⟨a1, fun l hl i hi => ?_⟩
  obtain ⟨h₀, B₀⟩ := a1.exists
  have hoff := B₀.off hl (F i) hi
  have hm := a3 i hoff
  have hadd : Measurable fun h : PlaneField => h + regular ⊤ (F i).1 := N25_2.measurable_add_fld _
  have hac : (J d).map (fun h => h + regular ⊤ (F i).1) ≪ J d := hm ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hm, ?_⟩
  filter_upwards [a1, ae_of_ae_map hadd.aemeasurable (hac.ae_le a1), a2 i] with h B B' b
  refine before_eq B B' hl fun s hs => b hoff s ?_
  by_cases hne : l.entry = pt (-1)
  · have := congrArg id (hs.trans hne)
    exact absurd (OnePoint.coe_injective this) fun h' => N29_5Fin.neg_one_notMem_Diam (h' ▸ N29_5Fin.pk_mem _)
  · obtain ⟨s', h1, h2⟩ := B.hit hl hne
    have : s = s' := B.hb.inj (N29_5Fin.pk_injective (OnePoint.coe_injective (hs.trans h1.symm)))
    rw [this]; exact h2 _ hi

end IGBlueprint.Lib.N40_4Fin
