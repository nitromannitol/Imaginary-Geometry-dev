import IGBlueprint.Lib.N23_1OneForceBank
import IGBlueprint.Lib.N23_1LocalRecords

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N61_1 IGBlueprint.Lib.StageLaw

/-- Mirror of the right one-force real-contact restriction. -/
theorem ae_left_bank_beyond_force {q ρ x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ≤ 0) :
    ∀ᵐ c ∂chordal q (.one .left x ρ),
      ∀ y ∈ c.realTrace, y = 0 ∨ y < x := by
  let w := Word.one .left x ρ
  have hw : w.legal := legal_one_of_side (by
    by_cases he : x = 0
    · exact mem_insert_iff.2 (Or.inl he)
    · exact mem_insert_iff.2 (Or.inr (by
        change 0 < (-1 : ℝ)*x
        linarith [lt_of_le_of_ne hx he]))) hρ
  have hswap : w.swap = Word.one .right (-x) ρ := rfl
  have h := ae_right_bank_beyond_force hq hρ (neg_nonneg.2 hx)
  rw [← hswap,N15_3.chordal_swap hq.1 hw.1] at h
  have h' := ae_of_ae_map (N1_1.measurable_cmap iso_mirror).aemeasurable h
  filter_upwards [h'] with c hc y hy
  have hm : -y ∈ (cmap iso_mirror c).realTrace :=
    N15_3.realTrace_cmap (I := {y}) (singleton_subset_iff.2 hy) (by simp)
  rcases hc (-y) hm with h0 | he
  · exact Or.inl (neg_eq_zero.1 h0)
  · exact Or.inr (neg_lt_neg_iff.1 he)

/-- For either side, every original real contact is either the seed or
strictly beyond the prescribed force on that side. -/
theorem ae_one_bank_beyond_force {q ρ x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (s : Side) (hx : x ∈ insert 0 s.ray) :
    ∀ᵐ c ∂chordal q (.one s x ρ), ∀ y ∈ c.realTrace, y = 0 ∨ s.sign*x < s.sign*y := by
  cases s
  · have hx' : x ≤ 0 := by
      rcases hx with rfl | h
      · exact le_rfl
      · change 0 < (-1 : ℝ)*x at h
        linarith
    exact (ae_left_bank_beyond_force hq hρ hx').mono fun c hc y hy =>
      (hc y hy).imp id (fun h => by change (-1 : ℝ)*x < (-1 : ℝ)*y; linarith)
  · have hx' : 0 ≤ x := by
      rcases hx with rfl | h
      · exact le_rfl
      · change 0 < (1 : ℝ)*x at h
        linarith
    exact (ae_right_bank_beyond_force hq hρ hx').mono fun c hc y hy =>
      (hc y hy).imp id (fun h => by change (1 : ℝ)*x < (1 : ℝ)*y; linarith)

/-- The canonical closed chord of any actual integrated legal
evolution has the literal chordal law. -/
theorem actual_chordal_law {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hk : 0 < k) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ) :
    P.map (fun ω => pathOf ((driveOf w W VL VR ζ ω).killed w)) = chordal k w := by
  obtain ⟨hEvo,-⟩ := evolves_driveOf hk hE
  rw [N6_1.chordal_eq_of_evolves hk hw hEvo,
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
      (N2_1.aemeasurable_killed hk hEvo)]
  rfl

/-- The actual completed local one-force trace has no original
real contact except the seed and contacts strictly beyond the force.
This conclusion is simultaneously valid at every time in the local
open lifetime. -/
theorem ae_local_one_beyond {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ x : ℝ} {s : Side}
    (hk : flowing k) (hρ : -2 < ρ) (hx : x ∈ insert 0 s.ray)
    (w : Word) (hw : w = Word.one s x ρ)
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord w.ρL w.ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ ω → (η t).im = 0 →
        η t = 0 ∨ s.sign*x < s.sign*(η t).re := by
  have hl : w.legal := hw.symm ▸ legal_one_of_side hx hρ
  obtain ⟨B',gW,gL,gR,ζ,hG,hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  let C := fun ω => pathOf ((driveOf w gW gL gR ζ ω).killed w)
  have hXm := measurable_driveOf hG.2.1 hG.2.2.1 hG.2.2.2.1
  have hCm : Measurable C := measurable_pathOf.comp
    (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω)
  have hC : P.map C = chordal k w := actual_chordal_law hk.1 hl.1 hG
  have hbank : ∀ᵐ ω ∂P, ∀ y ∈ (C ω).realTrace, y = 0 ∨ s.sign*x < s.sign*y := by
    apply ae_of_ae_map (p := fun c : Curve => ∀ y ∈ c.realTrace, y = 0 ∨ s.sign*x < s.sign*y) hCm.aemeasurable
    rw [hC,hw]
    exact ae_one_bank_beyond_force hk hρ s hx
  have hsubset := ae_trace_subset_actual_path hk.1 hl hG
  have hgen := IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk.1 hl.1
  filter_upwards [hEq,hbank,hsubset,hgen,hG.2.2.2.2] with ω he hbank hsub hgen hp
  intro η hη t ht him
  obtain ⟨-,η',hη',-⟩ := hgen
  have hle : τ ω ≤ ζ ω := he.2.1
  have hηg : IsGeneratingTrace (fun s => gW s ω) (τ ω) η :=
    Sec7.IsGeneratingTrace.congr_lt hη fun s hs => (he.2.2 s hs).1.symm
  have hη'g : IsGeneratingTrace (fun s => gW s ω) (τ ω) η' := hη'.mono_horizon hle
  have hc : ContinuousOn (fun s => gW s ω) {s | (s : ℝ≥0∞) < τ ω} :=
    hp.2.2.2.1.mono fun _ hs => lt_of_lt_of_le hs hle
  have heq := (hηg.trace_eq hc hp.1 ht).symm.trans (hη'g.trace_eq hc hp.1 ht)
  have hmem : pt (η t) ∈ (C ω).trace := by rw [heq]; exact hsub η' hη' t (ht.trans_le hle)
  have hreal : pt (η t) = realPt (η t).re := by congr 1; exact Complex.ext (by simp) (by simp [him])
  rw [hreal] at hmem
  rcases hbank (η t).re hmem with h0 | hgt
  · exact Or.inl (Complex.ext (by simpa using h0) (by simpa using him))
  · exact Or.inr hgt

end IGBlueprint.Lib.N23_1
