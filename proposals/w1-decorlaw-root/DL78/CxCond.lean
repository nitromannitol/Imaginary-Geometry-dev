import DL78.CxSame

/-! Part 1 of `cx_before`, proved from two parts: `cx_same` (the same path, `CxSame.lean`) and `chamber_markov` (the
Markov property at the local set, `CxMarkov.lean`). On success, given the data, the held crossing and the prefix, the
rest of the moving crossing has the law of the terminal flow line `F` conditioned to end on the receiver. The positivity
of the landing mass is part of the statement (`Given` asks for a probability). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The measure part: the two parts give the conditional law. -/
theorem cond_of_same (hp : p.good) (j : Bool) (σ : Measure OuterTrial) [IsFiniteMeasure σ]
    (hY : AEMeasurable (fun x => (cxW j x, cxPref p j x)) σ) (hR : AEMeasurable (cxRest p j) σ)
    (hb : CxSamePath p j σ) :
    Given σ (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => ((cxTerm p j z.1).2 (cxLands j z.1))⁻¹ • ((cxTerm p j z.1).2).restrict (cxLands j z.1)) := by
  obtain ⟨Ω, X, mΩ, mX, Q, hQ, Z, h, g, A, ψ, α, v, Γ, T, Λ, W, Pr, Fl, -, -, -, -, ⟨hZ, hh, hM⟩,
    ⟨hΓ, hK, hc, hΓe⟩, ⟨hTm, hΛ, hW, hPr, hFl, hlaw, hFle⟩, -, hid⟩ := hb
  have hq : 0 < p.q := hp.1.1
  have hG := chamber_markov Q p.q hq Z hZ h hh g A hM ψ α v Γ hΓ hK hc hΓe
  obtain ⟨-, hGm, hKm, hKp, hrect⟩ := hG
  set G : Ω → HField := fun ω => Γ (Z ω, h ω) with hGdef
  set K' := hKm.mk _ with hK'
  have hK'm : Measurable K' := hKm.measurable_mk
  have hK'e : (fun z => (v z).field p.q) =ᵐ[Q.map Z] K' := hKm.ae_eq_mk
  let κ : Kernel X HField :=
    ⟨fun z => if IsProbabilityMeasure (K' z) then K' z else Measure.dirac (Classical.ofNonempty), by
      refine Measurable.ite ?_ hK'm measurable_const
      have : {z | IsProbabilityMeasure (K' z)} = (fun z => K' z univ) ⁻¹' {1} := by
        ext z; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [this]
      exact (Measure.measurable_coe MeasurableSet.univ |>.comp hK'm) (measurableSet_singleton 1)⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (if _ then _ else _)
    split_ifs with h
    · exact h
    · infer_instance⟩
  have hκe : ∀ᵐ z ∂Q.map Z, κ z = (v z).field p.q := by
    filter_upwards [hKp, hK'e] with z a b
    have : IsProbabilityMeasure (K' z) := by rw [← b]; exact a
    show (if _ then _ else _) = _
    rw [if_pos this]
    exact b.symm
  have hκω : ∀ᵐ ω ∂Q, κ (Z ω) = (v (Z ω)).field p.q := ae_of_ae_map hZ.aemeasurable hκe
  have hjoint : (Q.map Z) ⊗ₘ κ = Q.map (fun ω => (Z ω, G ω)) := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.compProd_apply_prod hs ht,
      Measure.map_apply_of_aemeasurable (hZ.aemeasurable.prodMk hGm) (hs.prod ht)]
    have e1 : (fun ω => (Z ω, G ω)) ⁻¹' (s ×ˢ t) = {ω | Z ω ∈ s ∧ G ω ∈ t} := rfl
    rw [e1, hrect s t hs ht]
    have e3 : ∫⁻ z in s, κ z t ∂Q.map Z = ∫⁻ ω in Z ⁻¹' s, κ (Z ω) t ∂Q :=
      setLIntegral_map hs (κ.measurable_coe ht) hZ
    rw [e3]
    exact lintegral_congr_ae (ae_restrict_of_ae (hκω.mono fun ω hω => congrArg (fun ν : Measure HField => ν t) hω))
  set ρ := Q.map (fun ω => (W (Z ω), Pr (Z ω))) with hρ
  have hWP : Measurable fun ω => (W (Z ω), Pr (Z ω)) := (hW.comp hZ).prodMk (hPr.comp hZ)
  have hfst : ρ.map Prod.fst = Q.map (fun ω => W (Z ω)) := by
    rw [hρ, Measure.map_map measurable_fst hWP]; rfl
  have hid' : ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      σ {x | (cxW j x, cxPref p j x) ∈ E ∧ cxRest p j x ∈ B} = ∫⁻ y in E, Fl y.1 B ∂ρ := by
    intro E B hE hB
    rw [hid E B hE hB]
    set N : Set (X × HField) := {a | (W a.1, Pr a.1) ∈ E ∧ T a ∈ B ∧ (a.1, T a) ∈ Λ} with hN
    have hNm : MeasurableSet N :=
      (((hW.comp measurable_fst).prodMk (hPr.comp measurable_fst)) hE).inter
        ((hTm hB).inter ((measurable_fst.prodMk hTm) hΛ))
    have h1 : Q {ω | (W (Z ω), Pr (Z ω)) ∈ E ∧ T (Z ω, G ω) ∈ B ∧ (Z ω, T (Z ω, G ω)) ∈ Λ}
        = ((Q.map Z) ⊗ₘ κ) N := by
      rw [hjoint, Measure.map_apply_of_aemeasurable (hZ.aemeasurable.prodMk hGm) hNm]; rfl
    have h2 : ((Q.map Z) ⊗ₘ κ) N = ∫⁻ ω, κ (Z ω) (Prod.mk (Z ω) ⁻¹' N) ∂Q := by
      rw [Measure.compProd_apply hNm]
      exact lintegral_map (Kernel.measurable_kernel_prodMk_left hNm) hZ
    have h3 : ∀ᵐ ω ∂Q, κ (Z ω) (Prod.mk (Z ω) ⁻¹' N)
        = (((fun ω => (W (Z ω), Pr (Z ω))) ⁻¹' E).indicator fun ω => Fl (W (Z ω)) B) ω := by
      have hF : ∀ᵐ ω ∂Q, Fl (W (Z ω)) = ((cxTerm p j (W (Z ω))).2).restrict (cxLands j (W (Z ω))) :=
        ae_of_ae_map (hW.comp hZ).aemeasurable hFle
      filter_upwards [hκω, hlaw, hF] with ω a b c
      by_cases hm : (W (Z ω), Pr (Z ω)) ∈ E
      swap
      · have : Prod.mk (Z ω) ⁻¹' N = ∅ := by
          ext G'; exact ⟨fun hh => (hm hh.1).elim, fun hh => hh.elim⟩
        rw [this, measure_empty, indicator_of_notMem (show ω ∉ (fun ω => (W (Z ω), Pr (Z ω))) ⁻¹' E from hm)]
      rw [indicator_of_mem (show ω ∈ (fun ω => (W (Z ω), Pr (Z ω))) ⁻¹' E from hm)]
      have hTz : Measurable fun G' => T (Z ω, G') := hTm.comp measurable_prodMk_left
      have hcm : MeasurableSet (B ∩ {c | (Z ω, c) ∈ Λ}) := hB.inter (measurable_prodMk_left hΛ)
      have e1 : Prod.mk (Z ω) ⁻¹' N = (fun G' => T (Z ω, G')) ⁻¹' (B ∩ {c | (Z ω, c) ∈ Λ}) := by
        ext G'; exact ⟨fun hh => hh.2, fun hh => ⟨hm, hh⟩⟩
      rw [e1, a, ← Measure.map_apply hTz hcm, b.1, c, Measure.restrict_apply hB]
      exact measure_congr (ae_eq_set_inter (ae_eq_refl B) b.2)
    rw [h1, h2, lintegral_congr_ae h3, lintegral_indicator (hWP hE)]
    exact (setLIntegral_map hE ((Fl.measurable_coe hB).comp measurable_fst) hWP).symm
  set m : (AnnularCut × Curve) × Curve → ℝ≥0∞ := fun y => Fl y.1 univ with hmdef
  have hmm : Measurable m := (Fl.measurable_coe MeasurableSet.univ).comp measurable_fst
  have hσY : σ.map (fun x => (cxW j x, cxPref p j x)) = ρ.withDensity m := by
    ext E hE
    rw [withDensity_apply _ hE, Measure.map_apply_of_aemeasurable hY hE, ← hid' E univ hE MeasurableSet.univ]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx, mem_univ _⟩, fun hx => hx.1⟩
  have hFρ : ∀ᵐ y ∂ρ, Fl y.1 = ((cxTerm p j y.1).2).restrict (cxLands j y.1) := by
    rw [← hfst] at hFle
    exact ae_of_ae_map measurable_fst.aemeasurable hFle
  have hac : σ.map (fun x => (cxW j x, cxPref p j x)) ≪ ρ := hσY ▸ withDensity_absolutelyContinuous ρ m
  set K0 : (AnnularCut × Curve) × Curve → Measure Curve := fun y => (m y)⁻¹ • Fl y.1 with hK0
  have hK0m : Measurable K0 := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    exact hmm.inv.mul ((Fl.measurable_coe hB).comp measurable_fst)
  have hKe : (fun z : (AnnularCut × Curve) × Curve =>
      ((cxTerm p j z.1).2 (cxLands j z.1))⁻¹ • ((cxTerm p j z.1).2).restrict (cxLands j z.1))
      =ᵐ[σ.map (fun x => (cxW j x, cxPref p j x))] K0 := by
    filter_upwards [hac.ae_le hFρ] with y hy
    show _ = (Fl y.1 univ)⁻¹ • Fl y.1
    rw [hy, Measure.restrict_apply_univ]
  refine ⟨hY, hR, hK0m.aemeasurable.congr hKe.symm, ?_, ?_⟩
  · have hpos : ∀ᵐ y ∂σ.map (fun x => (cxW j x, cxPref p j x)), m y ≠ 0 := by
      rw [hσY]
      exact (ae_withDensity_iff hmm).2 (ae_of_all _ fun y hy => hy)
    filter_upwards [hpos, hKe] with y hy he
    rw [he]
    refine ⟨?_⟩
    show (m y)⁻¹ * m y = 1
    exact ENNReal.inv_mul_cancel hy (measure_ne_top _ _)
  · intro E B hE hB
    rw [hid' E B hE hB]
    have hBm : Measurable fun y => K0 y B := (Measure.measurable_coe hB).comp hK0m
    have e1 : ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' E,
        (((cxTerm p j (cxW j x)).2 (cxLands j (cxW j x)))⁻¹ •
          ((cxTerm p j (cxW j x)).2).restrict (cxLands j (cxW j x))) B ∂σ
        = ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' E, K0 (cxW j x, cxPref p j x) B ∂σ :=
      lintegral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map hY hKe).mono fun x hx =>
        congrArg (fun ν : Measure Curve => ν B) hx))
    have e2 : ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' E, K0 (cxW j x, cxPref p j x) B ∂σ
        = ∫⁻ y in E, K0 y B ∂σ.map (fun x => (cxW j x, cxPref p j x)) := by
      rw [Measure.restrict_map_of_aemeasurable hY hE, lintegral_map' hBm.aemeasurable hY.restrict]
    refine Eq.trans ?_ (e1.trans e2).symm
    rw [hσY, setLIntegral_withDensity_eq_setLIntegral_mul ρ hmm hBm hE]
    refine lintegral_congr fun y => ?_
    show Fl y.1 B = m y * ((m y)⁻¹ * Fl y.1 B)
    by_cases h0 : m y = 0
    · have : Fl y.1 B = 0 := le_antisymm (h0 ▸ measure_mono (subset_univ B)) zero_le'
      rw [this, mul_zero, mul_zero]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

theorem cx_cond (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    Given σ (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => (F z.1 (cxLands j z.1))⁻¹ • (F z.1).restrict (cxLands j z.1)) := by
  intro σ F
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  have mcr : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
  have mW : Measurable (cxW j) := by
    refine obsT.snd.fst.prodMk ?_
    cases j
    · exact mcr.fst
    · exact mcr.snd
  exact cond_of_same p hp j σ (mW.aemeasurable.prodMk hS.1) hS.2.1
    (cx_same p P L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS)

end IGBlueprint.E3
