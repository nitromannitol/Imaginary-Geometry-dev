import IGBlueprint.Lib.PrintedR4ARandomWord
import IGBlueprint.Lib.PrintedR4AEndGirsanov

/-!
# The solution from a random word, driven by a path with a drift of bounded energy

The solution from an `𝓕_τ`-measurable word, driven by a path which is a limit of Brownian paths
restarted at `τ` with bounded drifts of uniformly bounded energy, solves the equations of
`SLE_κ(ρ)` from that word and has a generating trace.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Girsanov InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly
  InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec7.RandRestart
open QuantumZipper.StrongMarkov

namespace IGBlueprint.PrintedIV

universe u

variable {nL nR : ℕ} {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- What membership in the two Borel sets says about the solution along one continuous path. -/
theorem solution_of_mem {s : MWord nL nR} {g : ℝ≥0 → ℝ} (hgc : Continuous g)
    (hs : GoodWord ρL ρR s) (hN : (s, g) ∈ NiceSolution a ρL ρR)
    (hTr : (s, g) ∈ TraceSolution a ρL ρR) :
    IsIntegratedSLEPath a s.1 s.2 ρL ρR (cw (maxCode a ρL ρR s (enc g)))
        (cvL (maxCode a ρL ρR s (enc g))) (cvR (maxCode a ρL ρR s (enc g))) g
        (lifeMax a ρL ρR s (enc g)) ∧
      0 < lifeMax a ρL ρR s (enc g) ∧
      TraceEvent (cw (maxCode a ρL ρR s (enc g))) (lifeMax a ρL ρR s (enc g)) ∧
      ∀ T : ℝ≥0, (T : ℝ≥0∞) = lifeMax a ρL ρR s (enc g) →
        ∃ w₀ : ℝ, Tendsto (cw (maxCode a ρL ρR s (enc g))) (𝓝[<] T) (𝓝 w₀) := by
  obtain ⟨h0, hbad, hconvfin⟩ := hN hs
  change 0 < cζ (maxCode a ρL ρR s (enc g)) at h0
  change ∀ N : ℕ, (maxCode a ρL ρR s (enc g)).2 ∉ BadSet ρL ρR N at hbad
  change cζ (maxCode a ρL ρR s (enc g)) < ⊤ → Conv (maxCode a ρL ρR s (enc g)) at hconvfin
  have hmem := maxCode_mem (a := a) (ρL := ρL) (ρR := ρR) hs.1 (uc_enc_of_continuous hgc)
  have htr := hTr hs
  change (cw (maxCode a ρL ρR s (enc g)), cζ (maxCode a ρL ρR s (enc g))) ∈ traceSet at htr
  set x := maxCode a ρL ρR s (enc g) with hx
  have hproj := hmem.2
  simp only [lProj, Prod.mk.injEq] at hproj
  obtain ⟨hw, hb, hz⟩ := hproj
  have hthr : ∀ (_ : 0 < cζ x) (_ : cζ x < ⊤) (_ : Conv x),
      ForceWord.ThresholdCondition ρL ρR (limW x) (limVL x) (limVR x) := by
    intro h1 h2 hc
    by_contra hthr
    obtain ⟨N, hN'⟩ := ENNReal.exists_nat_gt h2.ne
    exact hbad N ⟨h1, hN', hc, hthr⟩
  have key := isIntegratedSLEPath_of_lRel hmem.1 (fun h => absurd h h0.ne') hthr
  have hwL : wordL x = s.1 := congrArg Prod.fst hw
  have hwR : wordR x = s.2 := congrArg Prod.snd hw
  have hcb : cb x = g := by
    unfold cb
    rw [hb, dec_enc_of_continuous hgc]
  rw [hwL, hwR, hcb, hz] at key
  have hlim : ∀ T : ℝ≥0, (T : ℝ≥0∞) = lifeMax a ρL ρR s (enc g) →
      ∃ w₀ : ℝ, Tendsto (cw x) (𝓝[<] T) (𝓝 w₀) := fun T hT => by
    have hT'' : (T : ℝ≥0∞) = cζ x := hT.trans hz.symm
    have hfin' : cζ x < ⊤ := by rw [← hT'']; exact ENNReal.coe_lt_top
    exact ⟨limW x, (tendsto_of_conv hmem.1.1.continuousOn_stateAt hT'' (hconvfin hfin')).fst_nhds⟩
  refine ⟨key, hz ▸ h0, ?_, hlim⟩
  rw [hz] at htr
  obtain ⟨hw0, -, -, hwc, -⟩ := key
  refine (mem_traceSet_iff hwc hw0 fun h0' hfin => ?_).1 htr
  exact hlim _ (ENNReal.coe_toNNReal hfin.ne)

/-- **The solution from a random word, driven through a drift of bounded energy.** -/
theorem ae_solution_of_drift {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (ha : 0 < a) [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) {p : Ω → MWord nL nR}
    (hp : Measurable[hτ.measurableSpace] p) (hgood : ∀ᵐ ω ∂P, GoodWord ρL ρR (p ω))
    {θ : ℕ → ℝ≥0 → Ω → ℝ} (hθ : ∀ n, IsStronglyProgressive 𝓕 (θ n)) (C : ℕ → ℝ)
    (hθb : ∀ n t ω, |θ n t ω| ≤ C n) (hθreg : ∀ n, IsRiemannRegular P (θ n)) (T : ℕ → ℝ≥0)
    (hθT : ∀ n t ω, T n ≤ t → θ n t ω = 0) {C0 : ℝ} (hq : ∀ n ω, quadInt (θ n) (T n) ω ≤ C0)
    {X : Ω → ℝ≥0 → ℝ} (hXc : ∀ᵐ ω ∂P, Continuous (X ω))
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => smPath (girsanovProcess B (θ n)) τ ω t) atTop (𝓝 (X ω t))) :
    ∀ᵐ ω ∂P,
      IsIntegratedSLEPath a (p ω).1 (p ω).2 ρL ρR
          (cw (maxCode a ρL ρR (p ω) (enc (X ω)))) (cvL (maxCode a ρL ρR (p ω) (enc (X ω))))
          (cvR (maxCode a ρL ρR (p ω) (enc (X ω)))) (X ω) (lifeMax a ρL ρR (p ω) (enc (X ω))) ∧
        0 < lifeMax a ρL ρR (p ω) (enc (X ω)) ∧
        TraceEvent (cw (maxCode a ρL ρR (p ω) (enc (X ω))))
          (lifeMax a ρL ρR (p ω) (enc (X ω))) ∧
        ∀ T : ℝ≥0, (T : ℝ≥0∞) = lifeMax a ρL ρR (p ω) (enc (X ω)) →
          ∃ w₀ : ℝ, Tendsto (cw (maxCode a ρL ρR (p ω) (enc (X ω)))) (𝓝[<] T) (𝓝 w₀) := by
  have hdec : Measurable fun q : MWord nL nR × PCode => (q.1, fun t => dec q.2 t) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun t =>
      measurable_dec.comp (measurable_snd.prodMk measurable_const))
  have hG := ((measurableSet_niceSolution (nL := nL) (nR := nR) (a := a) (ρL := ρL)
    (ρR := ρR)).inter (measurableSet_traceSolution (a := a) (ρL := ρL) (ρR := ρR))).preimage hdec
  have h := EndGirsanov.ae_mem_of_drift hB hBc hτ hp hθ C hθb hθreg T hθT hq hconv hG (fun e => by
    filter_upwards [ae_niceSolution_word ha hB hBc e, ae_traceSolution_word ha hB hBc e]
      with ω h1 h2
    have he : (fun t => dec (enc (fun s => B s ω)) t) = fun t => B t ω :=
      dec_enc_of_continuous (hBc ω)
    simp only [mem_preimage, he]
    exact ⟨h1, h2⟩)
  filter_upwards [h, hgood, hXc] with ω hω hg hc
  have he : (fun t => dec (enc (X ω)) t) = X ω := dec_enc_of_continuous hc
  simp only [mem_preimage, he] at hω
  exact solution_of_mem hc hg hω.1 hω.2

end IGBlueprint.PrintedIV
