import IGBlueprint.Lib.N51_4FinDefs
import IGBlueprint.Lib.N57_2FinAer
import IGBlueprint.Lib.N51_1FinLst

/-!
# Node 51.4: the assembly

`statement_of`: 51.4 in the agreed wording from the four steps. The uniqueness of the banks and of the lift comes from `lift_ok`, `trace_eq` of 57.2,
the banks of the plain path from the first clause of 50.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The driver of the path to `u` starts at `2 arg u`. -/
theorem start_ae (h35 : Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (radialTarget K w u g).W 0 = 2 * u.arg := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, M, h⟩ := N51_1Fin.ctx hK hw hu
  obtain ⟨hm, hl⟩ := N51_1Fin.pr_law h35 hK hw hu
  have h1 : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (w.circular K u), r.W 0 = 2 * u.arg :=
    (N35_2Fin.ae_good hK0 h.eps h.cls).mono fun r hr => (show r.W 0 = (w.circular K u).w from congrArg CircleWord.w hr.2).trans
      (show 2 * (u - ((0:ℝ):ℂ)).arg = 2 * u.arg by rw [Complex.ofReal_zero, sub_zero])
  have h2 := N24_2Fin.ae_pair h.data.fst h1
  rw [← hl] at h2
  exact ae_of_ae_map hm h2

theorem cis_half_pi : cis (π/2) = Complex.I := by
  unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I

theorem statement_of (h1 : CutStep) (h2 : CondStep) (h3 : CritStep) (h4 : ChartStep) (h35 : Open35_3) (h50 : Used50_2) : Statement := by
  intro K w e u hK hw _ hu d c field Z
  obtain ⟨hF, hC⟩ := h1 h35 K w hK hw u hu
  have hv : cis (π/2) ∈ H := by rw [cis_half_pi]; exact N51_1Fin.I_mem
  have hcv : ∀ {a : OneCut}, a.gap = π → a.v = cis (π/2) := fun {a} h => by
    unfold OneCut.v fullTurn; rw [h]; congr 1; ring
  have hP := (h50 K _ hK hv).2.1
  have : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K .bare
  constructor
  · -- the law of the components
    have k1 : Conditional (Word.bare.field K) (geometricBanks K .bare (cis (π/2))) id fun z M =>
        ∃ D, coverGraphs K .bare (cis (π/2)) z D M ∧ ∀ B ∈ z.disks, criticalDisk K (D B) := by
      obtain ⟨κ, a1, a2⟩ := hP
      refine ⟨κ, a1, a2.mono fun z hz => ?_⟩
      obtain ⟨D, hD⟩ := hz
      exact ⟨D, hD, fun B hB => h3 K _ z B (D B) hK hv (hD.1.1 B hB).1⟩
    obtain ⟨κ, b1, b2⟩ := h2 (w.field K) (Word.bare.field K) (cp K w u) (cf K w u) _ _ hF k1
    -- the past as a triple
    let e : (((Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ)) × BankPair) → (Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ) × BankPair :=
      fun p => (p.1.1, p.1.2, p.2)
    let e' : ((Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ) × BankPair) → ((Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ)) × BankPair :=
      fun p => ((p.1, p.2.1), p.2.2)
    have he : Measurable e := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have he' : Measurable e' := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    have q1 : ∀ᵐ g ∂w.field K, (Fusion.code (d g),oneMark (Fusion.r (d g)) (c g).index (c g).t,Z g) =
        e (cp K w u g, geometricBanks K .bare (cis (π/2)) (cf K w u g)) := by
      filter_upwards [hC] with g hg
      show (Fusion.code (fusedAt K w g u), oneMark (Fusion.r (fusedAt K w g u)) (cc K w u g).index (cc K w u g).t,
        geometricBanks K .bare (cc K w u g).v (cf K w u g)) = _
      rw [hcv hg.2.1]
    have q2 := (he.comp_aemeasurable b1.1).congr (q1.mono fun _ h => h.symm)
    have q3 : ∀ᵐ g ∂w.field K, e' (Fusion.code (d g),oneMark (Fusion.r (d g)) (c g).index (c g).t,Z g) =
        (cp K w u g, geometricBanks K .bare (cis (π/2)) (cf K w u g)) := q1.mono fun g h => by rw [h]
    refine ⟨fun z => κ (e' z), N51_1Fin.given_code b1 q2 he he' q1 q3, ?_⟩
    let E : (((Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ)) × BankPair) ≃ᵐ
        (Curve × ℝ≥0 × Side × ℝ × SphereMap) × (ℝ≥0 → ℝ × ℝ) × BankPair := MeasurableEquiv.prodAssoc
    have hE : (w.field K).map (fun g => e (cp K w u g, geometricBanks K .bare (cis (π/2)) (cf K w u g))) =
        ((w.field K).map (fun g => (cp K w u g, geometricBanks K .bare (cis (π/2)) (cf K w u g)))).map E :=
      (AEMeasurable.map_map_of_aemeasurable he.aemeasurable b1.1).symm
    rw [Measure.map_congr q1, hE, E.measurableEmbedding.ae_map_iff]
    exact b2
  · have k1 := N57_2Fin.const_ae hF (N57_2Fin.plain_ae h35 h50 hK hv)
    filter_upwards [hC, k1, N49_3Fin.runStep (N51_1Fin.diskLaw h35) K w hK hw u hu, start_ae h35 hK hw hu] with g ⟨g1, g2, g3⟩ hr' hr h0
    have ev : (cc K w u g).v = cis (π/2) := hcv g2
    have hcu : N49_1Fin.Cu (cc K w u g) := ⟨by show _ ∈ _; rw [g2]; unfold fullTurn; constructor <;> linarith [Real.pi_pos], hu, hr.gen.cont, hr.gen.gen0 _⟩
    have hr' : N57_2Fin.Plain K (cc K w u g).v (cf K w u g) := by rw [ev]; exact hr'
    have hocc := hr'.occ
    have el : fullLift K .bare (cc K w u g).v (cf K w u g) = coverTrace (cc K w u g).v (radialTarget K .bare (cc K w u g).v (cf K w u g)).path := rfl
    obtain ⟨Φ, a1, a2, a3⟩ := h4 (cc K w u g) (radialTarget K .bare (cc K w u g).v (cf K w u g)) hcu hr.whole hr.gen h0 hr'.whole hr'.gen
      hr'.fine.start g3
    obtain ⟨ρ, hρ, a4⟩ := a3 _ (by rw [← el, hr'.lift]; exact hocc)
    exact ⟨g1, g2, hcu.f_centre, a2, ρ, hρ, Φ, a1, a4⟩

end IGBlueprint.Lib.N51_4Fin
