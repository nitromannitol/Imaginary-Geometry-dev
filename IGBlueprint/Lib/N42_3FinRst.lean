import IGBlueprint.Lib.N42_3FinRec
import IGBlueprint.Lib.N42_3FinCone
import IGBlueprint.Lib.N42_3FinTipM
import IGBlueprint.Lib.N42_3FinSim
import IGBlueprint.Lib.N42_3FinArc
import IGBlueprint.Lib.N47_2FinTipSch
import InteractingSLE.Spec.Supplement.CounterflowRange

/-!
# Node 42.3: the points of the counterflow in the chart of the first piece

`slit_points`: almost surely, if the first cut is available, every rational point of the chart counterflow in the open half-plane is
mapped by the chart of the first piece into the closure of the tips after programs which start with that piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw InteractingSLE.Supp8.GB6 InteractingSLE.Sec7.StripSysField
open IGBlueprint.Lib.N42_1Fin (turnW Reg)
open IGBlueprint.Lib.N40_1Fin (Fresh cut cs Al ct AV Rg ae_rg)
open IGBlueprint.Lib.N47_2FinTip
open QuantumZipper (chiC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {b : Steps} {φ : ℝ} {s : ℝ≥0}

/-- A point of the trace lies on the range. -/
theorem rng_pt {W : ℝ≥0 → ℝ} {Γ : ℝ≥0 → ℂ} (hΓ : IsGeneratingTrace W ⊤ Γ) (hW : Continuous W) (h0 : W 0 = 0) {u : ℝ≥0}
    (hu : Γ u ≠ 0) : pt (-(Γ u)⁻¹) ∈ Rng W := by
  refine ⟨_, Or.inl ?_, rfl⟩
  rw [Theorem14.CounterflowRange.tipSet_infinitySourceChart_top hΓ hW h0]
  exact ⟨u, hu, rfl⟩

section Fibre

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The returned field has a sorted boundary word. -/
theorem ret_word {X : Ω → HField} {v : Word} {ℓ : ℝ} (hX : HasData Q X (dat k v ℓ)) :
    ∃ c : Restart.BoundaryWord, c.IsSorted ∧
      IsGFFWithBoundaryData Q (fun ω => returnField (π * chiC k) (chiC k) (X ω)) c.fn c.jumps := by
  have hg : IsPiecewiseConstantBoundaryData (dat k v ℓ).value (dat k v ℓ).changes := N47_2FinTip.dat_valid k v ℓ
  have h2 := isGFFWithBoundaryData_returnField (π * chiC k) (chiC k)
    ⟨_, (PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hg).choose_spec.1⟩ hX
  obtain ⟨c, hc, hcJ, hcb⟩ := Supp8.HullDetGen.exists_sorted_fn_eq (isPiecewiseConstant_returnData (π * chiC k) (chiC k) hg)
  exact ⟨c, hc, isGFFWithBoundaryData_of_subset (by rw [hcJ]) (fun x hx => (hcb x hx).symm) h2⟩

/-- **The range of the chart counterflow is exhausted by the tips after the first piece.** -/
theorem fibre_range [StandardBorelSpace Ω] [IsProbabilityMeasure Q] (hk : flowing k) {X₁ : Ω → HField} {v : Word}
    (hv : v.ordered) (hX : HasData Q X₁ (dat k v φ)) (hr : lowerArcRoots k (dat k v φ).value (dat k v φ).changes = ∅)
    {c : Restart.BoundaryWord} {U : ℝ≥0 → Ω → ℝ}
    (hF : IsFlowLineDriver (16 / k) c.fn c.jumps 0 Q (fun ω => returnField (π * chiC k) (chiC k) (X₁ ω)) U fun _ => ⊤)
    {A : Set ℝ} (hA : A.Countable) (hAo : A ⊆ ordinaryAngles) (hAd : ordinaryAngles ⊆ closure A) :
    ∀ᵐ ω ∂Q, (Rng fun t => U t ω) ⊆ closure (insert (pt 0) (Tips k A ratT (root v φ (X₁ ω)))) := by
  have hcf : IsCenteredCounterflowDriver k Q X₁ U fun _ => ⊤ := by
    refine ⟨c.fn, c.jumps, _, c.isPiecewiseConstantBoundaryData, fun ω => ?_, hF⟩
    have h := Theorem14.GW2JointKernel.isChartTransport_infinitySourceChart_returnField (π * chiC k) (chiC k) (X₁ ω)
    rw [show π * chiC k - 2 * π * chiC k = -(π * chiC k) by ring, ← Sec4.chiC_sixteen_div hk.1] at h
    exact h
  exact (cone_step schedStep k v φ hk hv Q X₁ U _ hX hcf (ae_of_all _ fun _ => rfl)).2 hr A hA hAo hAd

end Fibre

/-- What the restart theorem gives, for one rational time. -/
theorem slit_point [StandardBorelSpace HField] [IsProbabilityMeasure b.law] (hk : flowing k) (hb : b.valid)
    {A : Set ℝ} (hA : A.Countable) (hAo : A ⊆ ordinaryAngles) (hAd : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A) (hs : s ∈ ratT)
    {X : HField → GB6Space} (hXm : Measurable X)
    (h1 : ∀ᵐ ω₀ ∂b.law, ob k b φ s ω₀ ∈ EvB k b φ → ∃ c : Restart.BoundaryWord, IsFlowLineDriver (16 / k) c.fn c.jumps 0
      (condExpKernel b.law (observed (ob k b φ s)) ω₀) (hc k b φ s) (fun t ω => gb6WC t (X ω)) fun _ => ⊤)
    (h2 : ∀ᵐ ω ∂b.law, ob k b φ s ω ∈ EvB k b φ → gb6TraceGood (X ω)) (u : ℝ≥0) :
    ∀ᵐ ω ∂b.law, ob k b φ s ω ∈ EvB k b φ → gb6Γ (X ω) u ∈ QuantumZipper.H →
      (cut (c0 k b ω) k (sw φ s)).chart (pt (-(gb6Γ (X ω) u)⁻¹)) ∈ closure (Tips₁ k A ratT φ (c0 k b ω)) := by
  have hBm : MeasurableSet (ob k b φ s ⁻¹' EvB k b φ) := measurable_ob measurableSet_EvB
  have hΓm : Measurable fun ω => gb6Γ (X ω) u := (measurable_gb6Γ u).comp hXm
  set B := ob k b φ s ⁻¹' EvB k b φ ∩ (fun ω => gb6Γ (X ω) u) ⁻¹' QuantumZipper.H with hBdef
  have hB : MeasurableSet B := hBm.inter (hΓm QuantumZipper.isOpen_H.measurableSet)
  have hc0 : ∀ ω, c0 k b ω = SwitchState.start k b 0 ω := fun ω => (start_root ω).symm
  -- the regularity of the programs
  have hrg : ∀ᵐ ω ∂b.law, ∀ l : List (ℝ × ℝ≥0), (∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT) → Rg k (c0 k b ω) (cs ((φ, s) :: l)) := by
    refine (ae_ball_iff (countable_lists hA ratT_countable)).2 fun l _ => ?_
    simp only [hc0]
    exact ae_rg hk hb 0 _ (valid_cs _)
  -- the random point is measurable
  have hY : AEMeasurable (fun ω => (cut (c0 k b ω) k (sw φ s)).chart (pt (-(gb6Γ (X ω) u)⁻¹))) (b.law.restrict B) := by
    have e1 : ∀ᵐ ω ∂b.law.restrict B, (c0 k b ω).available k (sw φ s) ∧ gb6Γ (X ω) u ∈ QuantumZipper.H ∧
        ContinuousOn (fun z => (cut (c0 k b ω) k (sw φ s)).chart (pt z)) IGBlueprint.H := by
      refine (ae_restrict_iff' hB).2 ?_
      filter_upwards [ob_key hk hb φ s, hrg] with ω a1 a2 a3
      have a4 := a1.1.1 a3.1
      exact ⟨a4, a3.2, chart_cont ((rep_root (wd0 k b) 0 ω).cut a4 (Rg.head (a2 [] (by simp)) a4.1).1)⟩
    have e2 : ∀ᵐ ω ∂b.law, ω ∈ B → ω ∈ AV k b 0 (cs [(φ, s)]) := by
      filter_upwards [(ae_restrict_iff' hB).1 e1] with ω a1 a2
      show Al k (SwitchState.start k b 0 ω) _
      rw [← hc0]
      exact ⟨(a1 a2).1, trivial⟩
    have e3 : ∀ z ∈ IGBlueprint.H, AEMeasurable (fun ω => (cut (c0 k b ω) k (sw φ s)).chart (pt z)) (b.law.restrict B) := fun z hz => by
      refine ((chart_aem hk hb 0 [(φ, s)] z hz).mono_measure (Measure.restrict_mono_ae e2)).congr (e1.mono fun ω h => ?_)
      have h' := h.1
      rw [hc0] at h'
      show _ = (cut (c0 k b ω) k (sw φ s)).chart (pt z)
      rw [hc0]
      exact congrArg (fun c : SwitchState => c.chart (pt z)) (ct_cs (l := []) (p := (φ, s)) h')
    exact N42_1Fin.aemeasurable_at (F := fun ω z => (cut (c0 k b ω) k (sw φ s)).chart (pt z)) QuantumZipper.isOpen_H.measurableSet
      (e1.mono fun ω h => h.2.2) e3 hΓm.aemeasurable.inv.neg (e1.mono fun ω h => negInv_mem_H h.2.1)
  have hN := null_tips hk hb hA ratT_countable φ hB.nullMeasurableSet hY
  have hN' : NullMeasurableSet {ω | ¬ (ob k b φ s ω ∈ EvB k b φ → gb6Γ (X ω) u ∈ QuantumZipper.H →
      (cut (c0 k b ω) k (sw φ s)).chart (pt (-(gb6Γ (X ω) u)⁻¹)) ∈ closure (Tips₁ k A ratT φ (c0 k b ω)))} b.law := by
    convert hN using 1
    ext ω
    simp only [hBdef, hc0, mem_ofPred_eq, mem_inter_iff, mem_preimage, Classical.not_imp, and_assoc]
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed (ob k b φ s)) hN' ?_
  have hobs : MeasurableSet[observed (ob k b φ s)] (ob k b φ s ⁻¹' EvB k b φ) := ⟨_, measurableSet_EvB, rfl⟩
  filter_upwards [h1, ob_law hk hb φ s, ob_key hk hb φ s, arcRoots_empty_ae hk hb 0 (hAo hφ),
    CondKernelAe.ae_ae_mem_iff (P := b.law) hobs hBm, ae_eq_fibre (P := b.law) (measurable_ob (k := k) (b := b) (φ := φ) (s := s)) measurable_wd1,
    CondKernelAe.ae_ae_condExpKernel (P := b.law) (m := observed (ob k b φ s)) hrg,
    CondKernelAe.ae_ae_condExpKernel (P := b.law) (m := observed (ob k b φ s)) h2,
    CondKernelAe.ae_ae_condExpKernel (P := b.law) (m := observed (ob k b φ s)) (ob_key hk hb φ s)]
    with ω₀ a1 a2 a3 a4 a5 a6 a7 a8 a9
  by_cases hω : ob k b φ s ω₀ ∈ EvB k b φ
  · obtain ⟨c, hF⟩ := a1 hω
    have b0 := a3.1.1 hω
    obtain ⟨-, -, b3, b4⟩ := a3.2 b0
    have b5 := a4 s (by rw [← hc0]; exact b0)
    rw [← hc0] at b5
    have b6 : lowerArcRoots k (dat k (wd1 k b φ (ob k b φ s ω₀)) φ).value (dat k (wd1 k b φ (ob k b φ s ω₀)) φ).changes = ∅ := by
      rw [← b3]; exact b5
    filter_upwards [fibre_range hk b4 (a2 hω) b6 hF hA hAo hAd, a5, a6, a7, a8, a9] with ω c1 c2 c3 c4 c5 c6 c7 c8
    have d0 := c6.1.1 c7
    obtain ⟨-, d1, d2', -⟩ := c6.2 d0
    obtain ⟨d3, -⟩ := isGeneratingTrace_gb6Γ (c5 c7)
    refine chart_closure hφ hs rfl d0 c4 ?_
    have d4 := c1 (rng_pt d3 (continuous_gb6WC _) (c5 c7).2 (u := u) fun h => by rw [h] at c8; exact absurd c8 (by simp [QuantumZipper.H]))
    rw [d1, ← c3, ← d2'] at d4
    exact d4
  · filter_upwards [a5] with ω c1 c2
    exact absurd (c1.1 c2) hω

end IGBlueprint.Lib.N42_3Fin
