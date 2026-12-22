import IGBlueprint.Lib.N42_3FinTwr
import IGBlueprint.Lib.N47_2FinTipFib
import InteractingSLE.Spec.Wire.T14Asm7
import InteractingSLE.Spec.Supplement.GB6LawFinal
import InteractingSLE.Spec.Supplement.BRLeafGB6

/-!
# Node 42.3: the counterflow after the first contact with a flow line, given a finer observation

`restart_good`: the restart theorem GB6 of the first paper, with the conditional law taken given an observation `d` which is finer
than the record of the flow line. Under almost every conditional law the field in the chart of the flow line drives the
chart counterflow, and almost surely the counterflow is the image of the chart counterflow until it meets the flow line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp8.GB6 LQGMetric
open InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)
open IGBlueprint (observed)

theorem h12' : Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
theorem h13' : Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13

theorem canon : CanonicalDriverCodeStatement :=
  canonicalDriverCodeStatement_of_param (Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12' h13') h13'

theorem sixteen : CompleteSixteenDivStatement := fun κ₁ hκ₁ _ nL nR xL xR ρL ρR hFw => by
  intro Ω₁ mΩ₁ P₁ _ 𝓕₁ W₁ VL₁ VR₁ B₁ ζ₁ hE₁
  exact (h13' (div_pos (by norm_num) hκ₁) hFw hE₁).mono fun _ hω => hω.2

theorem relDet : GB6RelDetStatement.{0} :=
  gb6RelDetStatement_of_hullDet (InteractingSLE.Supp8.GB6LMean.gb6HullDetStatement_of_thm12_thm13 h12' h13')

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The counterflow in the chart of a flow line, given a finer observation.** -/
theorem restart_good {κ θ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (hθ₁ : -(π / 2) ≤ θ) (hθ₂ : θ ≤ π / 2)
    {h : Ω → DistOn upperHalfPlaneOpens} {b : ℝ → ℝ} {J : Finset ℝ} {W Wα : ℝ≥0 → Ω → ℝ} {ζ ζα : Ω → ℝ≥0∞}
    {γ α : Ω → ℝ≥0 → ℂ} (hb : IsPiecewiseConstantBoundaryData b J) (hG : IsGFFWithBoundaryData P h b J)
    (hcf : IsCenteredCounterflowDriver κ P h W ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (hγ : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) ⊤ (γ ω) ∧ Tendsto (fun t => ‖γ ω t‖) atTop atTop)
    (hfl : IsFlowLineDriver κ b J θ P h Wα ζα)
    (hα : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => Wα t ω) (ζα ω) (α ω)) (s : ℝ≥0)
    {Hc : Ω → DistOn upperHalfPlaneOpens} (hHcm : Measurable Hc)
    (hHc : ∀ᵐ ω ∂P, (s : ℝ≥0∞) < ζα ω → α ω s ∈ QuantumZipper.H →
      IsChartTransport (ownComponentChart (fun r : ℝ => Wα r.toNNReal ω) s) (-1)
        (-(π * chiC κ)) (chiC (16 / κ)) (h ω) (Hc ω))
    {D : Type} [MeasurableSpace D] {d : Ω → D} (hd : Measurable d) {B' : Set D} (hB' : MeasurableSet B')
    (hB : ∀ᵐ ω ∂P, d ω ∈ B' ↔ (s : ℝ≥0∞) < ζα ω ∧ α ω s ∈ QuantumZipper.H)
    {ρ : D → RecData} (hρ : Measurable ρ) (hrd : ∀ᵐ ω ∂P, d ω ∈ B' → gb6Rec s Wα ζα ω = ρ (d ω))
    (h2 : ∀ᵐ ω₀ ∂P, d ω₀ ∈ B' → ∃ c : BoundaryWord, c.IsSorted ∧
      IsGFFWithBoundaryData (condExpKernel P (observed d) ω₀) Hc c.fn c.jumps) :
    ∃ X : Ω → GB6Space, Measurable X ∧
      (∀ᵐ ω₀ ∂P, d ω₀ ∈ B' → ∃ c : BoundaryWord, IsFlowLineDriver (16 / κ) c.fn c.jumps 0
        (condExpKernel P (observed d) ω₀) Hc (fun t ω => gb6WC t (X ω)) fun _ => ⊤) ∧
      ∀ᵐ ω ∂P, d ω ∈ B' → gb6TraceGood (X ω) ∧
        IsGB6ChartContinuation κ (h ω) (Hc ω) (fun t => sphereInv (γ ω t : OnePoint ℂ)) (fun t => Wα t ω) (α ω) s
          (gb6Γ (X ω)) := by
  obtain ⟨F, hF⟩ := canon (16 / κ) 0 (by positivity)
  obtain ⟨b', J', h', hb', hT, hcfl⟩ := hcf
  obtain ⟨hadmL, hadmR⟩ := Theorem14.GW0.counterflow_admissible
    (InteractingSLE.Theorem14.BR3Ref.gw0ForwardStatement_of_theorem13 h13') hκ hκ4 hcfl hζ
  obtain ⟨c, hcJ, hcb⟩ := BoundaryWord.exists_fn_eq hb
  have hcomp : ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ IsGeneratingTrace (fun t => W t ω) ⊤ (γ ω) ∧
      Tendsto (fun t => ‖γ ω t‖) atTop atTop := by filter_upwards [hζ, hγ] with ω a1 a2 using ⟨a1, a2⟩
  have hDω := relDet κ θ hκ hκ4 hθ₁ hθ₂ Ω mΩ P inferInstance h b J W Wα ζ ζα γ α b' J' h' hb hG hb' hT hcfl hadmL
    hadmR hcomp hfl hα s Hc hHcm hHc F hF c hcJ hcb
  have hG' : IsGFFWithBoundaryData P h' b' J' :=
    Theorem14.GW2aPiece.isGFFWithBoundaryData_of_isFlowLineDriver (by positivity) hb' hcfl
  have hflc : IsFlowLineDriver κ c.fn c.jumps θ P h Wα ζα :=
    (isFlowLineDriver_congr_of_eqOn hb c.isPiecewiseConstantBoundaryData J hcb).2 hfl
  have hrecm : Measurable (gb6Rec s Wα ζα) := (measurable_recOf_cfE hfl s).2
  have hRec := ae_gb6RecGood hfl hα s
  have hβm : Measurable (gb6WordOfRec κ θ c) := measurable_gb6WordOfRec κ θ c
  set r := gb6Rec s Wα ζα with hr
  -- the event of the record
  have hMB : r ⁻¹' gb6TS s =ᵐ[P] d ⁻¹' B' := by
    filter_upwards [hB, hRec] with ω a1 a2
    exact propext ((mem_gb6TS_iff a2).symm.trans a1.symm)
  have hword : ∀ r₀ ∈ gb6TS s, (gb6WordOfRec κ θ c r₀).IsSorted ∧ IsGB6AdmData κ (gb6WordOfRec κ θ c r₀) ∧
      IsGB6TailData κ (gb6WordOfRec κ θ c r₀) (jLOfRec r₀) (jROfRec r₀) := fun r₀ hr₀ =>
    gb6_word_of_mem hκ hκ4 hθ₁ hθ₂ c hr₀ (J'.image fun w => -w⁻¹)
      (gb6_admL hκ hb hG hb' hG' hT hadmR hcJ hcb) (gb6_admR hκ hb hG hb' hG' hT hadmL hcJ hcb)
  have hgff := fine_gff (P := P) hrecm hd (measurableSet_gb6TS s) hB' hMB hρ hrd hβm
    (ae_of_all _ fun ω hω => (hword _ hω).1) hHcm (gb6_condDet_r1 hκ hG hflc hα s hHcm hHc) h2
  -- the restart variable
  set X : Ω → GB6Space := fun ω => (Hc ω, F (gb6WordOfRec κ θ c (r ω), Hc ω), (jLOfRec (r ω), jROfRec (r ω))) with hXd
  have hXm : Measurable X := hHcm.prodMk ((hF.1.comp ((hβm.comp hrecm).prodMk hHcm)).prodMk
    ((measurable_jLOfRec.comp hrecm).prodMk (measurable_jROfRec.comp hrecm)))
  have hgoodc : ∀ᵐ ω ∂P, d ω ∈ B' → IsGoodDrvCode (F (gb6WordOfRec κ θ c (r ω), Hc ω)) := by
    filter_upwards [hRec, hDω, hB] with ω hg hDω' hω hωB
    obtain ⟨hs, hsH⟩ := hω.1 hωB
    have hβ : gb6WordOfRec κ θ c (r ω) = gb6Word κ θ c s (fun t => Wα t ω) := by
      rw [gb6Word, hr, (hg hs).2.1]
    rw [hβ]
    exact (hDω' hs hsH).1
  -- the conditional laws
  have hker : ∀ᵐ ω₀ ∂P, d ω₀ ∈ B' → (∃ c : BoundaryWord, IsFlowLineDriver (16 / κ) c.fn c.jumps 0
        (condExpKernel P (observed d) ω₀) Hc (fun t ω => gb6WC t (X ω)) fun _ => ⊤) ∧
      ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, IsGB6KernelGood (X ω) := by
    have hSB : MeasurableSpace.CountablySeparated RecData := inferInstance
    filter_upwards [hgff, N47_2FinTip.ae_eq_fibre (P := P) hd hρ, CondKernelAe.ae_ae_condExpKernel (m := observed d) hrd,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hgoodc, hMB.mem_iff, hrd,
      CondKernelAe.ae_ae_mem_iff (P := P) (m := observed d) (A := d ⁻¹' B') ⟨B', hB', rfl⟩ (hd hB')]
      with ω₀ a1 a2 a3 a4 a5 a6 a7 h0
    set Q := condExpKernel P (observed d) ω₀
    have hmem : r ω₀ ∈ gb6TS s := a5.2 h0
    obtain ⟨w1, w2, w3⟩ := hword _ hmem
    have hreq : ∀ᵐ ω ∂Q, r ω = r ω₀ := by
      filter_upwards [a2, a3, a7] with ω b1 b2 b3
      rw [b2 (b3.2 h0), b1, a6 h0]
    have hcodeg : ∀ᵐ ω ∂Q, IsGoodDrvCode (F (gb6WordOfRec κ θ c (r ω), Hc ω)) := by
      filter_upwards [a4, a7] with ω b1 b2 using b1 (b2.2 h0)
    have hg0 := a1 h0
    have : IsProbabilityMeasure (Q.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
    have hgX : IsGFFWithBoundaryData (Q.map X) gb6Field (gb6WordOfRec κ θ c (r ω₀)).fn
        (gb6WordOfRec κ θ c (r ω₀)).jumps := by
      refine gff_of_char measurable_gb6Field w1 fun q => ?_
      rw [integral_map hXm.aemeasurable]
      · exact Exist.StagedLaw.integral_cexp_eq_gaussCF w1 hg0 _
      · exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
          ((measurable_distOn_apply _).comp measurable_gb6Field)))).aestronglyMeasurable
    have hgoodX : ∀ᵐ x ∂Q.map X, IsGoodDrvCode (gb6Code x) :=
      (ae_map_iff hXm.aemeasurable (measurable_gb6Code measurableSet_isGoodDrvCode)).2 hcodeg
    have hmatchX : ∀ᵐ x ∂Q.map X, IsDriverCodeMatch (F (gb6WordOfRec κ θ c (r ω₀), gb6Field x))
        (fun t => gb6WCl t x) (gb6L x) := by
      have hE := (measurableSet_driverCodeMatch (G := fun p : BoundaryWord × GB6Space => F (p.1, gb6Field p.2))
        (hF.1.comp (measurable_fst.prodMk (measurable_gb6Field.comp measurable_snd))) measurable_gb6WCl
        measurable_gb6L).preimage (measurable_prodMk_left (x := gb6WordOfRec κ θ c (r ω₀)))
      refine (ae_map_iff hXm.aemeasurable hE).2 ?_
      filter_upwards [hreq, hcodeg] with ω b1 b2
      rw [← b1]
      exact isDriverCodeMatch_drvDec b2
    have htailX : ∀ᵐ x ∂Q.map X, IsGB6TailData κ (gb6WordOfRec κ θ c (r ω₀)) (gb6JL x) (gb6JR x) := by
      have hm : Measurable fun x : GB6Space => (gb6WordOfRec κ θ c (r ω₀), gb6JL x, gb6JR x) :=
        measurable_const.prodMk (measurable_gb6JL.prodMk measurable_gb6JR)
      refine (ae_map_iff hXm.aemeasurable (hm (measurableSet_isGB6TailData κ))).2 ?_
      filter_upwards [hreq] with ω b1
      show IsGB6TailData κ (gb6WordOfRec κ θ c (r ω₀)) (jLOfRec (r ω)) (jROfRec (r ω))
      rw [b1]
      exact w3
    have hflX := hF.2.1 _ w1 (Q.map X) gb6Field gb6WCl gb6L hgX measurable_gb6WCl measurable_gb6L continuousOn_gb6WCl
      hmatchX
    obtain ⟨-, hgk⟩ := gb6_kernel hκ hκ4 sixteen hF w1 w2 hgX hflX hgoodX hmatchX htailX
    have hgk' : ∀ᵐ ω ∂Q, IsGB6KernelGood (X ω) := ae_of_ae_map hXm.aemeasurable hgk
    refine ⟨⟨gb6WordOfRec κ θ c (r ω₀), ?_⟩, hgk'⟩
    refine hF.2.1 _ w1 Q Hc _ _ hg0 (fun t => (measurable_gb6WC t).comp hXm) measurable_const
      (fun ω => (continuous_gb6WC (X ω)).continuousOn) ?_
    filter_upwards [hgk', hcodeg, hreq] with ω b1 b2 b3
    rw [← b3]
    exact isDriverCodeMatch_drvDecTop (uc_of_good_top b2 b1.1) b1.1
  have hXgood : ∀ᵐ ω ∂P, d ω ∈ B' → IsGB6KernelGood (X ω) := by
    refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) ?_ ?_
    · have h3 : MeasurableSet (d ⁻¹' B' ∩ (X ⁻¹' {x | IsGB6KernelGood x})ᶜ) :=
        (hd hB').inter (hXm measurableSet_isGB6KernelGood).compl
      convert h3.nullMeasurableSet using 1
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, Classical.not_imp]
    · filter_upwards [hker, CondKernelAe.ae_ae_mem_iff (P := P) (m := observed d) (A := d ⁻¹' B') ⟨B', hB', rfl⟩ (hd hB')]
        with ω₀ a1 a2
      by_cases h0 : d ω₀ ∈ B'
      · filter_upwards [(a1 h0).2] with ω b1 _ using b1
      · filter_upwards [a2] with ω b1 b2 using absurd (b1.1 b2) h0
  refine ⟨X, hXm, hker.mono fun ω h h0 => (h h0).1, ?_⟩
  filter_upwards [hRec, hDω, hB, hXgood, hgoodc, hα, ae_driver_zero_continuousOn hfl, hcomp, ae_driver_zero_continuousOn hcfl,
    hHc] with ω hg hDω' hω hXω hcω' hαω hpα hcω hpc hHcω hωB
  obtain ⟨hs, hsH⟩ := hω.1 hωB
  obtain ⟨⟨-, -, hjL, hjR, -⟩, hrec, -⟩ := hg hs
  have hβ : gb6WordOfRec κ θ c (r ω) = gb6Word κ θ c s (fun t => Wα t ω) := by rw [gb6Word, hr, hrec]
  have hWc : Continuous fun t => W t ω := by
    have := hpc.2
    rw [hcω.1] at this
    simp only [ENNReal.coe_lt_top, ofPred_true] at this
    exact continuousOn_univ.1 this
  have hK' := (hDω' hs hsH).2
  rw [← hβ] at hK'
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := gb6_pathwise (x := X ω) gb6EndpointStatement hαω hpα.2 hpα.1 hs hsH hcω.2.1 hWc hpc.1 hcω.2.2
    (hHcω hs hsH) rfl (hXω hωB) (hcω' hωB) hjL hjR hK'
  exact ⟨(hXω hωB).2.2.1, isGB6ChartContinuation_of_relHulls p1 hαω hpα.2 hpα.1 hs hsH hcω.2.1 hWc hpc.1 p4 p2 p3 p5 p6⟩

end IGBlueprint.Lib.N42_3Fin
