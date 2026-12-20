import IGBlueprint.Lib.N21_1PairEventPaste

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov

/-- Extend a closed radial segment on a positive-probability live event
known at its terminal stopping observation. The whole previous path
is preserved on every sample, and the new path is adapted to the
original filtration. -/
theorem exists_radial_restart_on_event {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) (a : CircleWord) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → RawState a} {X : Ω → Radial} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t)) (hXf : ∀ ω, (X ω).frozen a)
    (hX : ∀ᵐ ω ∂P, 0 < T ω ∧ RawThrough q μ a (B · ω) (z ω) (X ω) (T ω))
    {E : Set Ω} (hE : MeasurableSet[restartFiltration F T hT 0] E)
    (hEP : P E≠0) (hLive : ∀ ω∈E, ¬((X ω).atCut a (T ω)).killed) :
    ∃ Y : Ω → Radial, Measurable Y ∧ Adapted F (fun t ω => (Y ω).past t) ∧
      (∀ ω, (Y ω).frozen a ∧ (Y ω).life=⊤) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime (restartFiltration F T hT) (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        (∀ ω t ,t ≤ T ω → (Y ω).W t=(X ω).W t ∧ ∀ i,(Y ω).V i t=(X ω).V i t) ∧
        ∀ᵐ ω ∂P, ω∈E → 0 < τ ω ∧ τ ω ≤ 1 ∧
          RawPrefix q μ a (B · ω) (z ω) (Y ω) (T ω+τ ω) := by
  let G := restartFiltration F T hT
  let v (ω : Ω) := radialRawState a (X ω) (T ω)
  have hvm : Measurable[G 0] v := rawState_at_stop_measurable hT hXa hXf
  obtain ⟨N,hNm,hN0,hgood⟩ := exists_null_exception hX
  have hNae : ∀ᵐ ω ∂P, ω∉N := ae_iff.2 (by simpa using hN0)
  have hNE : ∃ ω, ω∈E ∧ ω∉N := by
    by_contra h
    have hs : E⊆N := fun ω hω => by
      by_contra hn
      exact h ⟨ω,hω,hn⟩
    exact hEP (measure_mono_null hs hN0)
  obtain ⟨ω₀,hω₀,hω₀N⟩ := hNE
  let A := E.diff N
  have hAm : MeasurableSet[G 0] A := hE.diff (null_restart hT hnull N hNm hN0)
  let s (ω : Ω) := if ω∈A then ω else ω₀
  have hsa (ω : Ω) : s ω∈A := by
    by_cases h : ω∈A
    · simpa only [s,h,ite_true] using h
    · simpa only [s,h,ite_false] using (show ω₀∈A from ⟨hω₀,hω₀N⟩)
  let v' (ω : Ω) := v (s ω)
  have hv'm : Measurable[G 0] v' := by
    have he : v' = fun ω => if ω∈A then v ω else v ω₀ := by
      funext ω
      by_cases h : ω∈A <;> simp [v',s,h]
    rw [he]
    exact Measurable.ite hAm hvm measurable_const
  have hOrderRange (ω : Ω) : Monotone (rawStateGap a (v' ω)) ∧
      ∀ i, rawStateGap a (v' ω) i∈Icc 0 (2*π) := by
    have ho := ((hgood (s ω) (hsa ω).2).2 (T (s ω)) le_rfl).1
    rw [ordered_cut_iff] at ho
    exact ho
  have hvLive (ω : Ω) : ¬(rawStateWord a (v' ω)).killed := by
    change ¬(rawStateWord a (radialRawState a (X (s ω)) (T (s ω)))).killed
    rw [rawStateWord_radialRawState]
    exact hLive (s ω) (hsa ω).1
  have hOpp (ω : Ω) : ¬((∃ i : a.Idx,rawStateGap a (v' ω) i=0) ∧
      (∃ i : a.Idx,rawStateGap a (v' ω) i=2*π)) :=
    (hgood (s ω) (hsa ω).2).2.no_opposite (hXf (s ω)) (hgood (s ω) (hsa ω).2).1
  have hB' := filteredBrownian_restart hB hBc hT
  have hB'c (ω : Ω) : Continuous (smShift B T · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨Z,hZm,hZa,hZf,τ,hτ,hZ⟩ := exists_radial_random_restart (μ := μ) hq a hB' hB'c
    (fun ω => by simp [smShift]) (null_restart hT hnull) hv'm
    (fun ω => (hOrderRange ω).1) (fun ω => (hOrderRange ω).2) hvLive hOpp
  have hZgood : ∀ᵐ ω ∂P, ω∈E → RawWindow q μ a (smShift B T · ω) (v ω) (Z ω) (τ ω) := by
    filter_upwards [hNae,hZ] with ω hω hz hωE
    have ha : ω∈A := ⟨hωE,hω⟩
    simpa only [v',s,ha,if_true] using hz
  obtain ⟨M,hMm,hM0,hgood'⟩ := exists_null_exception hZgood
  let E' := E.diff M
  have hE'm : MeasurableSet[G 0] E' := hE.diff (null_restart hT hnull M hMm hM0)
  let Z' (ω : Ω) := if ω∈E' then Z ω else rawStatePath a (v ω)
  have hZ'a : Adapted G (fun t ω => (Z' ω).past t) := adapted_patch_rawStatePath a hvm hE'm hZa
  have hZ'f (ω : Ω) : (Z' ω).frozen a := by
    by_cases h : ω∈E'
    · simpa only [Z',h,if_true] using hZf ω
    · simpa only [Z',h,if_false] using rawStatePath_frozen a (v ω)
  have hmatch (ω : Ω) : radialRawState a (Z' ω) 0=v ω := by
    by_cases h : ω∈E'
    · simp only [Z',h,if_true]
      exact (hgood' ω h.2 h.1).prefix.initial (by simp [smShift])
    · simp only [Z',h,if_false]
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        simp [radialRawState,rawStatePath,i.isLt]
  have hW (ω : Ω) : (Z' ω).W 0=(X ω).W (T ω) := congrArg Prod.fst (hmatch ω)
  have hV (ω : Ω) (i : ℕ) : (Z' ω).V i 0=(X ω).V i (T ω) := by
    by_cases hi : i<a.data.length
    · exact congrArg (fun p : RawState a => p.2 ⟨i,hi⟩) (hmatch ω)
    · rw [(hZ'f ω).2.2.1 i (not_lt.1 hi),(hXf ω).2.2.1 i (not_lt.1 hi)]
  let Y (ω : Ω) := pasteRadial (T ω) (X ω) (Z' ω)
  obtain ⟨hYm,hYa,hYf⟩ := adapted_pasteRadial_atStop hT hXa hZ'a hXf hZ'f hW hV
  refine ⟨Y,hYm,hYa,hYf,τ,hτ,fun ω t ht => pasteRadial_left (hW ω) (hV ω) t ht,?_⟩
  have hMae : ∀ᵐ ω ∂P, ω∉M := ae_iff.2 (by simpa using hM0)
  filter_upwards [hX,hMae] with ω hx hω hωE
  have hz := hgood' ω hω hωE
  refine ⟨hz.1,hz.2.1,?_⟩
  have he : Z' ω=Z ω := if_pos ⟨hωE,hω⟩
  change RawPrefix q μ a (B · ω) (z ω) (pasteRadial (T ω) (X ω) (Z' ω)) (T ω+τ ω)
  rw [he]
  exact rawPrefix_paste (hXf ω) (hZf ω) (hx.2.prefix_of_live (hLive ω hωE)) hz.prefix

end IGBlueprint.Lib.N21_1Pair
