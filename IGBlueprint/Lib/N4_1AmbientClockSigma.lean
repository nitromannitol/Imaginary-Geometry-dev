import IGBlueprint.Lib.N4_1AmbientClockStops

/-! The sigma algebra at a finite protected stop is identical in the
original and sampled capacity descriptions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {a s : ℝ≥0 → Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_clock_stop_sigma
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    (ambient_clock_stop_image ha ham hs hInv hτ).measurableSpace = hτ.measurableSpace := by
  let G := samplingFiltration ha ham
  let η (ω : Ω) := s (τ ω) ω
  let hη := ambient_clock_stop_image ha ham hs hInv hτ
  have he (u : ℝ≥0) (ω : Ω) : η ω ≤ u ↔ τ ω ≤ a u ω := by
    change s (τ ω) ω ≤ u ↔ _
    calc
      s (τ ω) ω ≤ u ↔ s (τ ω) ω ≤ s (a u ω) ω := by rw [hInv]
      _ ↔ τ ω ≤ a u ω := (hs ω).le_iff_le
  have he' (u : ℝ≥0) : {ω | (η ω : WithTop ℝ≥0) ≤ u} =
      {ω | (τ ω : WithTop ℝ≥0) ≤ (a u ω : WithTop ℝ≥0)} := by
    ext ω
    simpa only [mem_setOf_eq,WithTop.coe_le_coe] using he u ω
  ext1 A
  constructor
  · intro hA
    refine ⟨(iSup_le fun u => (ha u).measurableSpace_le') _ hA.1,fun t => ?_⟩
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_apply,if_pos (show (𝓝[>] t).NeBot from inferInstance)]
    apply MeasurableSpace.measurableSet_iInf.2
    intro v
    apply MeasurableSpace.measurableSet_iInf.2
    intro hv
    have hset : A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t} =
        ⋃ q : ℚ, (A ∩ {ω | η ω ≤ Real.toNNReal q}) ∩
          {ω | a (Real.toNNReal q) ω < v} ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      simp only [mem_inter_iff,mem_setOf_eq,mem_iUnion,WithTop.coe_le_coe]
      constructor
      · rintro ⟨hAω,hτt⟩
        have hh : η ω < s v ω := hs ω (hτt.trans_lt hv)
        obtain ⟨q,-,h1,h2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hh
        refine ⟨q,⟨⟨hAω,h1.le⟩,?_⟩,hτt⟩
        apply (hs ω).lt_iff_lt.1
        rwa [hInv]
      · rintro ⟨q,⟨⟨hAω,-⟩,-⟩,hτt⟩
        exact ⟨hAω,hτt⟩
    rw [hset]
    apply MeasurableSet.iUnion
    intro q
    let u := Real.toNNReal q
    have hAq : MeasurableSet[(ha u).measurableSpace] (A ∩ {ω | η ω ≤ u}) := by
      have hh := hA.2 u
      change MeasurableSet[(ha u).measurableSpace] (A ∩ {ω | (η ω : WithTop ℝ≥0) ≤ u}) at hh
      simpa only [WithTop.coe_le_coe] using hh
    have h1 : MeasurableSet[F v] ((A ∩ {ω | η ω ≤ u}) ∩ {ω | a u ω ≤ v}) := by
      simpa only [WithTop.coe_le_coe] using hAq.2 v
    have h2 : MeasurableSet[F v] {ω | a u ω < v} := by
      simpa only [WithTop.coe_lt_coe] using (ha u).measurableSet_lt v
    have heq : (A ∩ {ω | η ω ≤ u}) ∩ {ω | a u ω < v} =
        ((A ∩ {ω | η ω ≤ u}) ∩ {ω | a u ω ≤ v}) ∩ {ω | a u ω < v} := by
      ext ω
      simp only [mem_inter_iff,mem_setOf_eq]
      exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [heq]
    exact (h1.inter h2).inter (F.mono hv.le _ (hτ t))
  · intro hA
    have hcut (u : ℝ≥0) : MeasurableSet[G u] (A ∩ {ω | (η ω : WithTop ℝ≥0) ≤ u}) := by
      rw [he']
      exact ((hτ.min (ha u)).measurableSpace_mono (ha u) (fun ω => min_le_right _ _)) _
        (hτ.measurableSet_inter_le (ha u) A hA)
    refine ⟨?_,hcut⟩
    have hcover : A = ⋃ n : ℕ, A ∩ {ω | (η ω : WithTop ℝ≥0) ≤ (n:ℝ≥0)} := by
      ext ω
      simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq,WithTop.coe_le_coe]
      constructor
      · intro hw
        obtain ⟨n,hn⟩ := exists_nat_ge (η ω)
        exact ⟨n,hw,hn⟩
      · rintro ⟨n,hn,-⟩
        exact hn
    rw [hcover]
    exact MeasurableSet.iUnion fun n => le_iSup G (n:ℝ≥0) _ (hcut n)

end IGBlueprint.Lib.N4_1
