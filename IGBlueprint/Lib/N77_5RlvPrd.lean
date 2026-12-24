import IGBlueprint.Lib.N77_5RlvSlw
import IGBlueprint.Lib.N77_5FinPrdAsm
import IGBlueprint.Lib.N77_5FinPrdFgo
import IGBlueprint.Lib.N77_5FinPrdSgo

/-!
# 77.5 at real levels: the product clause

`goal_real`: the proof of `N77_5FinPrd.goal_of` with real levels and with its parts put in.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5Rlv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The product clause of 77.5 at real levels.** -/
theorem goal_real : GoalReal := by
  have h3 := clean_real
  have h4 := first_real
  have h5 := firstGeo
  have h6 := second_real
  have h7 := secondGeo
  intro p hp P hP s t hm hn K hKm hK hkeep
  filter_upwards [core_real p hp P hP s t hm hn K hK hkeep, h3 p hp P hP s t hm hn K hK hkeep, h4 p hp P hP s t hm hn K hK hkeep,
    h6 p hp P hP s t hm hn K hK hkeep, hkeep] with w a1 a3 a4 a6 hk hd
  obtain ⟨a, b, Z, hZ, M, hMg, hM⟩ := a4 hd
  obtain ⟨κ, hκ, hκM⟩ := a6 hd
  have a1 := a1 hd
  have a3 := a3 hd
  generalize invertedReverse w.2.1 = D at *
  generalize w.1 = A at *
  generalize w.2.2 = j at *
  generalize hμ : K w = μ at *
  have : IsProbabilityMeasure μ := by rw [← hμ]; infer_instance
  refine ⟨fun a' b' => if a' = a ∧ b' = b then Z else 0, fun a' b' => by dsimp only; split_ifs <;> infer_instance, fun B C hr hpos => ?_⟩
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ribbon_open hr
  have hB := meas_core o1 o2
  have hC := meas_core o3 o4
  have mm := meas_mid A D
  have mc := meas_cutUp C.entry C.exit
  have := fin_ref hp N77_3Fin.Sup.bare_ok B
  have := fin_ref hp (word_legal hp) C
  set T₁ : Set Curve := {X | mid A D X ∈ core B ∧ (mid A D X).openTrace ⊆ B.outer} with hT₁
  have hT₁m : MeasurableSet T₁ := (mm hB).inter (mm (N77_3Fin.Sup.meas_open o2))
  set S : Set (Curve × (Curve × Curve)) := {v | v.1 ∈ core C} with hS
  have hSm : MeasurableSet S := measurable_fst hC
  -- the event, in the two forms
  have e1 : {x : DirectedPair | inStubRibbons B C x} =ᵐ[μ] {x : DirectedPair | x.1 ∈ T₁ ∧ cutUp C.entry C.exit x.2 ∈ S} := by
    filter_upwards [hk, a1, a3] with x k1 k2 k3
    obtain ⟨c1, c2⟩ := k2 B C hr
    have k4 : mid A D x.1 = x.1.between B.entry B.exit := by rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
    refine propext ⟨fun h => ?_, fun h => ⟨k4 ▸ c1.2 h.1.1, c2.2 h.2⟩⟩
    have h' : B.confined (mid A D x.1) := k4 ▸ h.1
    exact ⟨⟨c1.1 h', (k3 B C hr h' h.2).1⟩, c2.1 h.2⟩
  have hc : ∀ᵐ x ∂μ, x.2 ∈ held B C → mid A D x.1 ∈ core B → (mid A D x.1).openTrace ⊆ B.outer := by
    filter_upwards [a1, a3] with x k2 k3 k4 k5
    obtain ⟨c1, c2⟩ := k2 B C hr
    exact (k3 B C hr (c1.2 k5) (c2.2 k4.1)).1
  have e2 : {x : DirectedPair | inStubRibbons B C x} =ᵐ[μ] {x : DirectedPair | x.2 ∈ held B C ∧ mid A D x.1 ∈ core B} := by
    filter_upwards [a1, a3] with x k2 k3
    obtain ⟨c1, c2⟩ := k2 B C hr
    have k4 : mid A D x.1 = x.1.between B.entry B.exit := by rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
    refine propext ⟨fun h => ?_, fun h => ⟨k4 ▸ c1.2 h.2, c2.2 h.1.1⟩⟩
    have h' : B.confined (mid A D x.1) := k4 ▸ h.1
    exact ⟨⟨c2.1 h.2, (k3 B C hr h' h.2).2⟩, c1.1 h'⟩
  have hfun : (fun x : DirectedPair => (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit)) =
      fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) := by
    funext x; rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; rfl
  have mΦ : Measurable fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) :=
    (mm.comp measurable_fst).prodMk (mc.comp measurable_snd)
  rw [hfun]
  set Λ := (μ.restrict {x | inStubRibbons B C x}).map fun x : DirectedPair => (mid A D x.1, cutUp C.entry C.exit x.2) with hΛ
  have hΛ0 : Λ ≠ 0 := by
    obtain ⟨E, hE, hEs, h0⟩ := hpos
    rw [hΛ, Ne, Measure.map_eq_zero_iff mΦ.aemeasurable, Measure.restrict_eq_zero]
    exact (h0.trans_le (measure_mono hEs)).ne'
  -- given the first path
  have f0 := first_side h5 hp hd hk hM hr
  have f1 : Given μ Prod.fst (fun x => cutUp C.entry C.exit x.2) fun X => (M X).map (cutUp C.entry C.exit) :=
    N10_7.given_push107 hMg (g := fun q : Curve × Curve => cutUp C.entry C.exit q.2) (mc.comp measurable_snd)
  have f2 : Equivalent Λ (((μ.restrict {x | x.1 ∈ T₁}).map fun x : DirectedPair => mid A D x.1).prod ((C.reference p.q p.word).prod Z)) := by
    rw [hΛ, Measure.restrict_congr_set e1]
    exact null_law f1 measurable_fst (mc.comp measurable_snd) mm hT₁m hSm (f0.mono fun X h hX => (h hX.2).2)
  -- the two ends
  have hab : C.entry = a ∧ C.exit = b := by
    by_contra hne
    have : μ.map Prod.fst T₁ = 0 := measure_eq_zero_iff_ae_notMem.2 (f0.mono fun X h hX => hne (h hX.2).1)
    rw [Measure.map_apply measurable_fst hT₁m] at this
    refine hΛ0 ?_
    rw [hΛ, Measure.map_eq_zero_iff mΦ.aemeasurable, Measure.restrict_eq_zero, measure_congr e1]
    exact measure_mono_null (fun x hx => hx.1) this
  -- given the second path
  have g0 := second_side h7 hp hd hk hκ hκM hr hc
  have g1 := null_law hκ measurable_snd (mm.comp measurable_fst) mc (meas_held hr) hB g0
  have g2 : Equivalent Λ ((B.reference p.q .bare).prod
      ((μ.restrict {x | x.2 ∈ held B C}).map fun x : DirectedPair => cutUp C.entry C.exit x.2)) := by
    have e3 : Λ = ((μ.restrict {x | x.2 ∈ held B C ∧ mid A D x.1 ∈ core B}).map
        fun x : DirectedPair => (cutUp C.entry C.exit x.2, mid A D x.1)).map Prod.swap := by
      have mΨ : Measurable fun x : DirectedPair => (cutUp C.entry C.exit x.2, mid A D x.1) :=
        (mc.comp measurable_snd).prodMk (mm.comp measurable_fst)
      rw [hΛ, Measure.restrict_congr_set e2, Measure.map_map measurable_swap mΨ]
      rfl
    rw [e3, ← Measure.prod_swap]
    exact ⟨g1.1.map measurable_swap, g1.2.map measurable_swap⟩
  simp only [hab, and_self, ite_true]
  exact two_ways hΛ0 f2 g2

end IGBlueprint.Lib.N77_5Rlv
