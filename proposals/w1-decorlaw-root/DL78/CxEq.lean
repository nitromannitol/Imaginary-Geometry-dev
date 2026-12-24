import DL78.CxEqDef
import IGBlueprint.Lib.N78_Mxf
import IGBlueprint.Lib.N78_MokLnd

/-! Node 78.1: the equality forms give the `≤` forms `WorldStep`, `ReadStep`; with `StopStep` and `ChordStepB` they give
`cx_cond` and `cx_mass`. By w1. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

theorem measurable_cxW (j : Bool) : Measurable (cxW j) := by
  have ho : Measurable fun x : OuterTrial => (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) :=
    comap_measurable _
  refine ho.snd.fst.prodMk ?_
  cases j
  · exact ho.snd.snd.snd.fst.fst
  · exact ho.snd.snd.snd.fst.snd

theorem worldStep_of_eq (h : WorldStepEq) : WorldStep := by
  intro p P hp hP u hu δ hm hf ht e S D htr j G hG φ hφ
  have h1 := (h p P hp hP u hu δ hm hf ht e S D htr j G hG (fun t => φ t.1) (hφ.comp measurable_fst)).2
  rw [lintegral_map hφ (measurable_cxW j)]
  exact le_of_eq h1

theorem chordStepB_of (h : ChordStep) : ChordStepB := by
  intro p hp j σ zm zh hzm hzh Cn hCn S hS g hg E hE
  obtain ⟨hn, Λ, hΛ, hgv, hl⟩ := h p hp j σ zm zh hzm hzh Cn hCn S hS g hg E hE
  refine ⟨hn, Λ, hΛ, hgv, ?_⟩
  filter_upwards [hl] with f hf ha hgo he F v hv _
  exact hf ha hgo he F v hv

theorem readStep_of_eq (h : ReadStepEq) : ReadStepB := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G, hG, hr⟩ := h p P hp hP u hu δ hm hf ht e D j
  refine ⟨G, hG, ?_⟩
  filter_upwards [hr] with x hx hs
  intro zm zh σ ν X Cn hCn
  obtain ⟨κ, E, St, hκ, hE, hgood, hread⟩ := hx hs Cn hCn
  refine ⟨κ, E, St, hκ, hE, hgood, fun g hg => ?_⟩
  obtain ⟨Ln, V, Tr, hLn, -, hTr, hae⟩ := hread g hg
  refine ⟨Ln, hLn, ?_⟩
  filter_upwards [hae] with f hf' x' γ hW hT
  obtain ⟨a1, a2, a3, a4, -, F, v, a6, ao, a7⟩ := hf'.1 x' γ hW hT
  refine ⟨a1, a2, a3, a4, F, v, a6, ao, le_of_eq ?_⟩
  have a8 := congrArg (fun M : Measure Curve => M univ) a7
  simp only [Measure.restrict_apply_univ] at a8
  refine (((Measure.map_apply (show Measurable (fun c' => Tr _ (_, c')) from (hTr _).comp measurable_prodMk_left)
    MeasurableSet.univ).trans ?_).symm).trans a8.symm
  rw [preimage_univ, Measure.restrict_apply_univ]

/-- The joint law of `(R, C)` under `Given`, for every measurable function. -/
theorem lint_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω)
    [IsFiniteMeasure μ] (R : Ω → X) (C : Ω → Y) (Λ : Kernel X Y) [IsMarkovKernel Λ] (hg : Given μ R C ⇑Λ)
    (f : X × Y → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (R ω, C ω) ∂μ = ∫⁻ ω, ∫⁻ c, f (R ω, c) ∂Λ (R ω) ∂μ := by
  obtain ⟨hR, hC, -, -, hid⟩ := hg
  have hj : μ.map (fun ω => (R ω, C ω)) = (μ.map R) ⊗ₘ Λ := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have e1 : ∫⁻ a in s, Λ a t ∂(μ.map R) = ∫⁻ ω in R ⁻¹' s, Λ (R ω) t ∂μ := by
      rw [Measure.restrict_map_of_aemeasurable hR hs, lintegral_map' (Λ.measurable_coe ht).aemeasurable hR.restrict]
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply_of_aemeasurable (hR.prodMk hC) (hs.prod ht), e1]
    exact hid s t hs ht
  have h2 : Measurable fun a => ∫⁻ c, f (a, c) ∂Λ a := hf.lintegral_kernel_prod_right'
  rw [← lintegral_map' hf.aemeasurable (hR.prodMk hC), hj, Measure.lintegral_compProd hf,
    lintegral_map' h2.aemeasurable hR]

end IGBlueprint.Lib.N78_Mxf

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Muf (wOf)
attribute [-instance] IGBlueprint.curveTopology

/-- `cx_cond` and `cx_mass` from the two equality forms, `StopStep` and `ChordStepB`. -/
theorem cx_both_of (hW : WorldStepEq) (hSt : StopStep) (hCh : ChordStepB) (hRd : ReadStepEq) (p : PairParameters)
    (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D)))
    (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    Given σ (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => (F z.1 (cxLands j z.1))⁻¹ • (F z.1).restrict (cxLands j z.1)) ∧
      ∫⁻ w, (F w (cxLands j w))⁻¹ ∂σ.map (cxW j) ≠ ⊤ := by
  intro σ F
  subst hJ
  have hprob := hP.1
  have mW : Measurable (cxW j) := measurable_cxW j
  have hY : AEMeasurable (fun x => (cxW j x, cxPref p j x)) σ := mW.aemeasurable.prodMk hS.1
  have hR : AEMeasurable (cxRest p j) σ := hS.2.1
  have hcx : AEMeasurable (cxT p j) σ := mW.aemeasurable.prodMk (hS.1.prodMk hR)
  set ρs := σ.map (cxW j) with hρs
  have h3 : ∀ᵐ w ∂ρs, CutHeld p j w ∧ MeasurableSet (cxLands j w) := hH
  have hFm : AEMeasurable F ρs := hT.2.1
  have hT2 : ∀ᵐ w ∂ρs, TermDraw p j w (cxTerm p j w) ∧ IsProbabilityMeasure (F w) ∧
      ∀ᵐ b ∂F w, b.start = (cxTerm p j w).1 := hT.2.2
  -- the terminal law made a probability everywhere, and a measurable version of its restriction
  set F' : AnnularCut × Curve → Measure Curve := fun w =>
    if IsProbabilityMeasure (F w) then F w else Measure.dirac default with hF'def
  have hF'p : ∀ w, IsProbabilityMeasure (F' w) := by
    intro w
    simp only [hF'def]
    split_ifs with h
    · exact h
    · infer_instance
  have hF'eq : F' =ᵐ[ρs] F := by
    filter_upwards [hT2] with w hw
    exact ite_eq_left hw.2.1
  have hF'm : AEMeasurable F' ρs := hFm.congr hF'eq.symm
  have hr := IGBlueprint.E3.lands_measurable j F' hF'p ρs hF'm (h3.mono fun w h => h.1.1)
  set r := hr.mk _ with hrdef
  have hrm : Measurable r := hr.measurable_mk
  have hre : ∀ᵐ w ∂ρs, r w = (F w).restrict (cxLands j w) := by
    filter_upwards [hr.ae_eq_mk, hF'eq] with w a b
    rw [← b]
    exact a.symm
  -- the set of pairs with rays
  obtain ⟨G0, hG0, hread⟩ := hRd p J hp hP u hu δ hm hf ht e D j
  set G : Set (DirectedPair × (Ray × Ray)) := G0 ∩ {y | Succeeds e δ u D y.1 y.2 →
    TermDraw p j (wOf e δ u D j y.1 y.2) (cxTerm p j (wOf e δ u D j y.1 y.2))} with hGdef
  have hGc : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G := by
    filter_upwards [hG0 S, conull_of htr j (hT2.mono fun w hw => hw.1)] with ω a1 a2
    exact ⟨a1, a2⟩
  have hWS := fun Φ hΦ => hW p J hp hP u hu δ hm hf ht e S D htr j G hGc Φ hΦ
  -- the null set where the version differs
  have hbad : ρs {w | ¬ r w = (F w).restrict (cxLands j w)} = 0 := ae_iff.1 hre
  set N := toMeasurable ρs {w | ¬ r w = (F w).restrict (cxLands j w)} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ρs N = 0 := by rw [hNdef, measure_toMeasurable]; exact hbad
  have hNr : ∀ w, w ∉ N → r w = (F w).restrict (cxLands j w) := fun w hw => by
    by_contra h
    exact hw (subset_toMeasurable ρs _ h)
  set ΦN : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => N.indicator 1 t.1 with hΦN
  have hΦNm : Measurable ΦN := (measurable_one.indicator hNm).comp measurable_fst
  have hzero : ∀ᵐ x ∂J, worldT p e δ u D j G ΦN x = 0 := by
    obtain ⟨ha, he⟩ := hWS ΦN hΦNm
    refine (lintegral_eq_zero_iff' ha).1 (he.symm.trans ?_)
    have e1 : ∫⁻ y, ΦN (cxT p j y) ∂σ = ∫⁻ w, N.indicator 1 w ∂ρs :=
      (lintegral_map (measurable_one.indicator hNm) mW).symm
    rw [e1, lintegral_indicator_one hNm, hN0]
  -- the kernel
  set m : Set Curve → AnnularCut × Curve → ℝ≥0∞ := fun B w => (r w univ)⁻¹ * r w B with hmdef
  have hmm : ∀ B, MeasurableSet B → Measurable (m B) := fun B hB =>
    (((Measure.measurable_coe MeasurableSet.univ).comp hrm).inv).mul ((Measure.measurable_coe hB).comp hrm)
  set Z0 : Set (AnnularCut × Curve) := {w | r w univ = 0} with hZ0
  have hZ0m : MeasurableSet Z0 := ((Measure.measurable_coe MeasurableSet.univ).comp hrm) (measurableSet_singleton 0)
  set ΦZ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => Z0.indicator 1 t.1 with hΦZ
  have hΦZm : Measurable ΦZ := (measurable_one.indicator hZ0m).comp measurable_fst
  set ΦM : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => (r t.1 univ)⁻¹ with hΦM
  have hΦMm : Measurable ΦM := (((Measure.measurable_coe MeasurableSet.univ).comp hrm).comp measurable_fst).inv
  -- one pair: the two functions which have the same integral
  have key : ∀ᵐ x ∂J, ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      worldT p e δ u D j G (fun t => E.indicator 1 (t.1, t.2.1) * B.indicator 1 t.2.2) x =
        worldT p e δ u D j G (fun t => E.indicator 1 (t.1, t.2.1) * m B t.1) x ∧
      worldT p e δ u D j G ΦZ x = 0 ∧ worldT p e δ u D j G ΦM x ≤ 1 := by
    filter_upwards [hread, hzero] with x hx hx0 E0 B0 _ _
    by_cases hs : SameLens e j (pr x j)
    swap
    · refine ⟨?_, ?_, ?_⟩
      · simp only [worldT, ite_eq_right hs]
      · simp only [worldT, ite_eq_right hs]
      · simp only [worldT, ite_eq_right hs]
        exact zero_le
    simp only [worldT, ite_eq_left hs] at hx0 ⊢
    set zm := pointAtSeed (pr x j) (e.seed (!j)) with hzm
    set zh := pointAtSeed (pr x j) (e.seed j) with hzh
    set ν := (movingWord p j).field p.q with hν
    set X := graphPath p.q (movingWord p j) with hX
    have hpν : IsProbabilityMeasure ν := N7_1F.isProb_word _ _
    obtain ⟨Cn, hCn, hst⟩ := hSt p hp j (e.side j) zm zh (point_mem hs.1) (point_mem hs.2.1)
    obtain ⟨κ, Ed, St, hκ, hE, hgood, hread'⟩ := hx hs Cn hCn
    choose g hg using fun k => hst (St k) (hgood k)
    obtain ⟨Ln, V, Tr, hLn, hV, hTr, hae⟩ := hread' g hg
    choose hnull Λ hΛ hgiven hlaw using fun k =>
      hCh p hp j (e.side j) zm zh (point_mem hs.1) (point_mem hs.2.1) Cn hCn (St k) (hgood k) (g k) (hg k) Ed hE
    set K := three p j (e.side j) zm zh Cn with hKdef
    set Rk : ℕ → HField → Three × Curve := fun k h => record p j (e.side j) zm zh Cn (St k) h with hRk
    set Ck : ℕ → HField → Curve := fun k h => ((St k).rest (X h)).through (Ed (K h)) with hCk
    set A : ℕ → Set HField := fun k => {h | (St k).alive (Ed (K h)) (X h)} with hAdef
    have hRfst : ∀ k h, (Rk k h).1 = K h := fun k h => rfl
    have hKm : AEMeasurable K ν := by
      obtain ⟨-, L', hL', he, -⟩ := (hg 0).1
      exact measurable_fst.comp_aemeasurable (⟨L', hL', he.symm⟩ : AEMeasurable (Rk 0) ν)
    set f : ((AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) → ℕ → (Three × Curve) × Curve → ℝ≥0∞ := fun Φ k z =>
      ({z : (Three × Curve) × Curve | κ z.1.1 = k} ∩ Ln k).indicator (fun z => Φ ((V k z.1).1, (V k z.1).2, Tr k z)) z with hfdef
    have hfm : ∀ Φ, Measurable Φ → ∀ k, Measurable (f Φ k) := fun Φ hΦ k => by
      refine Measurable.indicator ?_ (((hκ.comp measurable_fst.fst) (measurableSet_singleton k)).inter (hLn k))
      exact hΦ.comp (((hV k).comp measurable_fst).fst.prodMk (((hV k).comp measurable_fst).snd.prodMk (hTr k)))
    -- the value of `worthT` on almost every field
    have hworth : ∀ Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞, ∀ᵐ h ∂ν,
        worthT p e δ u D j G Φ x h = ∑' k, (A k).indicator (fun h => f Φ k (Rk k h, Ck k h)) h := by
      intro Φ
      filter_upwards [hae] with h h1
      rw [tsum_eq_single (κ (K h))]
      swap
      · intro k hk
        refine indicator_apply_eq_zero.2 fun _ => indicator_of_notMem (fun hh => hk ?_) _
        exact hh.1.symm
      by_cases hsuc : h ∈ A (κ (K h)) ∧ (Rk (κ (K h)) h, Ck (κ (K h)) h) ∈ Ln (κ (K h))
      · rw [indicator_of_mem hsuc.1]
        have hmem : (Rk (κ (K h)) h, Ck (κ (K h)) h) ∈
            {z : (Three × Curve) × Curve | κ z.1.1 = κ (K h)} ∩ Ln (κ (K h)) := ⟨rfl, hsuc.2⟩
        simp only [hfdef]
        rw [indicator_of_mem hmem]
        have hval : ∀ x' γ, Witness p e δ u D j G x h x' γ → cxT p j (trialMap e δ u D x' γ 0) =
            ((V (κ (K h)) (Rk (κ (K h)) h)).1, (V (κ (K h)) (Rk (κ (K h)) h)).2,
              Tr (κ (K h)) (Rk (κ (K h)) h, Ck (κ (K h)) h)) := fun x' γ hw =>
          (h1.1 x' γ ⟨hw.1.1, hw.2⟩ (hw.1.2 hw.2.1)).2.2.2.2.1
        refine le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hw => le_of_eq (congrArg Φ (hval x' γ hw))) ?_
        obtain ⟨x', γ, hw, hTd⟩ := h1.2 hsuc.1 hsuc.2
        have hw' : Witness p e δ u D j G x h x' γ := ⟨⟨hw.1, fun _ => hTd⟩, hw.2⟩
        exact le_iSup_of_le x' (le_iSup_of_le γ (le_iSup_of_le hw' (le_of_eq (congrArg Φ (hval x' γ hw')).symm)))
      · have h0 : (A (κ (K h))).indicator (fun h' => f Φ (κ (K h)) (Rk (κ (K h)) h', Ck (κ (K h)) h')) h = 0 :=
          indicator_apply_eq_zero.2 fun ha => indicator_of_notMem (fun hh => hsuc ⟨ha, hh.2⟩) _
        rw [h0]
        refine le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hw => ?_) zero_le
        have := h1.1 x' γ ⟨hw.1.1, hw.2⟩ (hw.1.2 hw.2.1)
        exact absurd ⟨this.1, this.2.2.2.1⟩ hsuc
    set I : ((AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) → ℕ → Three × Curve → ℝ≥0∞ := fun Φ k a =>
      ∫⁻ c, f Φ k (a, c) ∂Λ k a with hIdef
    have hIm : ∀ Φ, Measurable Φ → ∀ k, Measurable (I Φ k) := fun Φ hΦ k => by
      have := hΛ k
      exact (hfm Φ hΦ k).lintegral_kernel_prod_right'
    have hterm : ∀ Φ, Measurable Φ → ∀ k, AEMeasurable ((A k).indicator fun h => f Φ k (Rk k h, Ck k h)) ν := by
      intro Φ hΦ k
      rw [aemeasurable_indicator_iff₀ (hnull k)]
      exact (hfm Φ hΦ k).comp_aemeasurable ((hgiven k).1.prodMk (hgiven k).2.1)
    have hint : ∀ Φ, Measurable Φ → ∫⁻ h, worthT p e δ u D j G Φ x h ∂ν = ∑' k, ∫⁻ h in A k, I Φ k (Rk k h) ∂ν := by
      intro Φ hΦ
      rw [lintegral_congr_ae (hworth Φ), lintegral_tsum (hterm Φ hΦ)]
      refine tsum_congr fun k => ?_
      have := hΛ k
      rw [lintegral_indicator₀ (hnull k)]
      exact lint_given (ν.restrict (A k)) (Rk k) (Ck k) (Λ k) (hgiven k) _ (hfm Φ hΦ k)
    -- the fibre of the landing event
    set Fb : ℕ → Three × Curve → Set Curve := fun k a => Prod.mk a ⁻¹' Ln k with hFb
    have hFbm : ∀ k a, MeasurableSet (Fb k a) := fun k a => measurable_prodMk_left (hLn k)
    have hIv : ∀ (Ψ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (k : ℕ) (a : Three × Curve), κ a.1 = k →
        I Ψ k a = ∫⁻ c in Fb k a, Ψ ((V k a).1, (V k a).2, Tr k (a, c)) ∂Λ k a := by
      intro Ψ k a ha
      simp only [hIdef]
      rw [← lintegral_indicator (hFbm k a)]
      refine lintegral_congr fun c => ?_
      simp only [hfdef]
      by_cases hc : (a, c) ∈ Ln k
      · have hmem : (a, c) ∈ {z : (Three × Curve) × Curve | κ z.1.1 = k} ∩ Ln k := ⟨ha, hc⟩
        rw [indicator_of_mem hmem, indicator_of_mem (show c ∈ Fb k a from hc)]
      · rw [indicator_of_notMem (show (a, c) ∉ {z : (Three × Curve) × Curve | κ z.1.1 = k} ∩ Ln k from fun hh => hc hh.2),
          indicator_of_notMem (show c ∉ Fb k a from hc)]
    have hIv0 : ∀ (Ψ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (k : ℕ) (a : Three × Curve), κ a.1 ≠ k → I Ψ k a = 0 := by
      intro Ψ k a ha
      simp only [hIdef]
      refine (lintegral_congr fun c => ?_).trans lintegral_zero
      exact indicator_of_notMem (show (a, c) ∉ {z : (Three × Curve) × Curve | κ z.1.1 = k} ∩ Ln k from fun hh => ha hh.1) _
    -- successful fields do not meet the null set
    have hNfib : ∀ k, ∀ᵐ h ∂ν.restrict (A k), κ (K h) = k → (V k (Rk k h)).1 ∈ N → Λ k (Rk k h) (Fb k (Rk k h)) = 0 := by
      intro k
      have h0 := hint ΦN hΦNm
      rw [hx0] at h0
      have h1 := ENNReal.tsum_eq_zero.1 h0.symm k
      have h2 := (lintegral_eq_zero_iff' (show AEMeasurable (fun h => I ΦN k (Rk k h)) (ν.restrict (A k)) from
        (hIm ΦN hΦNm k).comp_aemeasurable (hgiven k).1)).1 h1
      filter_upwards [h2] with h hh hk hn
      have h3 : I ΦN k (Rk k h) = 0 := hh
      rw [hIv ΦN k (Rk k h) hk] at h3
      simp only [hΦN, indicator_of_mem hn, Pi.one_apply, setLIntegral_one] at h3
      exact h3
    -- the identity on the records
    have hQ : ∀ (B : Set Curve), MeasurableSet B → ∀ k, ∀ᵐ h ∂ν.restrict (A k), κ (K h) = k →
        Λ k (Rk k h) (Fb k (Rk k h) ∩ (fun c => Tr k (Rk k h, c)) ⁻¹' B) =
          m B (V k (Rk k h)).1 * Λ k (Rk k h) (Fb k (Rk k h)) ∧
        (Λ k (Rk k h) (Fb k (Rk k h)) ≠ 0 → r (V k (Rk k h)).1 univ = Λ k (Rk k h) (Fb k (Rk k h))) := by
      intro B hB k
      have := hΛ k
      set Q : Three × Curve → Prop := fun a =>
        Λ k a (Fb k a ∩ (fun c => Tr k (a, c)) ⁻¹' B) = m B (V k a).1 * Λ k a (Fb k a) ∧
          (Λ k a (Fb k a) ≠ 0 → r (V k a).1 univ = Λ k a (Fb k a)) with hQdef
      have hLB : MeasurableSet (Ln k ∩ Tr k ⁻¹' B) := (hLn k).inter (hTr k hB)
      have m1 : Measurable fun a => Λ k a (Fb k a ∩ (fun c => Tr k (a, c)) ⁻¹' B) :=
        Kernel.measurable_kernel_prodMk_left hLB
      have m2 : Measurable fun a => Λ k a (Fb k a) := Kernel.measurable_kernel_prodMk_left (hLn k)
      have m3 : Measurable fun a => m B (V k a).1 := (hmm B hB).comp (hV k).fst
      have hQm : MeasurableSet {a | ¬ (κ a.1 = k → Q a)} := by
        have : {a : Three × Curve | ¬ (κ a.1 = k → Q a)} = {a | κ a.1 = k} ∩ {a | Q a}ᶜ := by
          ext a; simp
        rw [this]
        have m4 : Measurable fun a => r (V k a).1 univ :=
          ((Measure.measurable_coe MeasurableSet.univ).comp hrm).comp (hV k).fst
        have e2 : {a | Q a} = {a | Λ k a (Fb k a ∩ (fun c => Tr k (a, c)) ⁻¹' B) = m B (V k a).1 * Λ k a (Fb k a)} ∩
            ({a | Λ k a (Fb k a) = 0} ∪ {a | r (V k a).1 univ = Λ k a (Fb k a)}) := by
          ext a
          exact and_congr Iff.rfl or_iff_not_imp_left.symm
        refine ((hκ.comp measurable_fst) (measurableSet_singleton k)).inter (MeasurableSet.compl ?_)
        rw [e2]
        exact (measurableSet_eq_fun m1 (m3.mul m2)).inter ((m2 (measurableSet_singleton 0)).union (measurableSet_eq_fun m4 m2))
      set Bd := {a : Three × Curve | ¬ (κ a.1 = k → Q a)} with hBd
      -- no successful field has a bad record
      have hno : ∀ᵐ h ∂ν.restrict (A k), Rk k h ∈ Bd → (Rk k h, Ck k h) ∉ Ln k := by
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem₀ (hnull k), ae_restrict_of_ae (hlaw k), hNfib k] with h h1 ha h2 h3 hbd hln
        have hk : κ (K h) = k := by_contra fun hk => hbd fun hk' => (hk hk').elim
        refine hbd fun _ => ?_
        by_cases h0 : Λ k (Rk k h) (Fb k (Rk k h)) = 0
        · refine ⟨?_, fun hc => (hc h0).elim⟩
          rw [h0, mul_zero]
          exact measure_mono_null inter_subset_left h0
        have hn : (V k (Rk k h)).1 ∉ N := fun hn => h0 (h3 hk hn)
        subst hk
        obtain ⟨x', γ, hw, hTd⟩ := h1.2 ha hln
        obtain ⟨-, a2, a3, -, a5, Fm, v, a6, ao, a7⟩ := h1.1 x' γ hw hTd
        have hch : Λ (κ (K h)) (Rk (κ (K h)) h) = flowTo p.q (Ed (K h)) Fm v := h2 ha a2 a3 Fm v a6 ao
        have hw1 : cxW j (trialMap e δ u D x' γ 0) = (V (κ (K h)) (Rk (κ (K h)) h)).1 := congrArg Prod.fst a5
        have a8 : r (V (κ (K h)) (Rk (κ (K h)) h)).1 =
            ((Λ (κ (K h)) (Rk (κ (K h)) h)).restrict (Fb (κ (K h)) (Rk (κ (K h)) h))).map
              (fun c => Tr (κ (K h)) (Rk (κ (K h)) h, c)) := by
          rw [hNr _ hn, ← hw1, hch]
          exact a7
        have hTm : Measurable fun c => Tr (κ (K h)) (Rk (κ (K h)) h, c) := (hTr _).comp measurable_prodMk_left
        have u1 : r (V (κ (K h)) (Rk (κ (K h)) h)).1 univ =
            Λ (κ (K h)) (Rk (κ (K h)) h) (Fb (κ (K h)) (Rk (κ (K h)) h)) := by
          rw [a8, Measure.map_apply hTm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
        have u2 : r (V (κ (K h)) (Rk (κ (K h)) h)).1 B = Λ (κ (K h)) (Rk (κ (K h)) h)
            (Fb (κ (K h)) (Rk (κ (K h)) h) ∩ (fun c => Tr (κ (K h)) (Rk (κ (K h)) h, c)) ⁻¹' B) := by
          rw [a8, Measure.map_apply hTm hB, Measure.restrict_apply (hTm hB), inter_comm]
        refine ⟨?_, fun _ => u1⟩
        simp only [hmdef]
        rw [u1, u2, mul_comm (_⁻¹), mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), mul_one]
      -- so the bad records are null
      have h4 : ∫⁻ h, Bd.indicator 1 (Rk k h) * (Ln k).indicator 1 (Rk k h, Ck k h) ∂ν.restrict (A k) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hno] with h hh
        by_cases hb : Rk k h ∈ Bd
        · rw [indicator_of_notMem (hh hb), mul_zero]
        · rw [indicator_of_notMem hb, zero_mul]
      have h5 := lint_given (ν.restrict (A k)) (Rk k) (Ck k) (Λ k) (hgiven k)
        (fun z => Bd.indicator 1 z.1 * (Ln k).indicator 1 z)
        (((measurable_one.indicator hQm).comp measurable_fst).mul (measurable_one.indicator (hLn k)))
      rw [h4] at h5
      have h6 : ∀ a, ∫⁻ c, Bd.indicator 1 a * (Ln k).indicator 1 (a, c) ∂Λ k a = Bd.indicator 1 a * Λ k a (Fb k a) := by
        intro a
        have : (fun c => (Ln k).indicator (1 : (Three × Curve) × Curve → ℝ≥0∞) (a, c)) = (Fb k a).indicator 1 := rfl
        rw [lintegral_const_mul _ (this ▸ measurable_one.indicator (hFbm k a)), this, lintegral_indicator_one (hFbm k a)]
      simp only [h6] at h5
      have h7 := (lintegral_eq_zero_iff' (((measurable_one.indicator hQm).mul m2).comp_aemeasurable (hgiven k).1)).1 h5.symm
      filter_upwards [h7] with h hh hk
      by_contra hq
      have hb : Rk k h ∈ Bd := fun hi => hq (hi hk)
      have h8 : Bd.indicator 1 (Rk k h) * Λ k (Rk k h) (Fb k (Rk k h)) = 0 := hh
      rw [indicator_of_mem hb, Pi.one_apply, one_mul] at h8
      refine hq ⟨?_, fun hc => (hc h8).elim⟩
      rw [h8, mul_zero]
      exact measure_mono_null inter_subset_left h8
    refine ⟨?_, ?_, ?_⟩
    · set Φ1 : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => E0.indicator 1 (t.1, t.2.1) * B0.indicator 1 t.2.2
        with hΦ1
      set Φ2 : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => E0.indicator 1 (t.1, t.2.1) * m B0 t.1 with hΦ2
      rename_i hE0 hB0
      have hΦ1m : Measurable Φ1 := ((measurable_one.indicator hE0).comp (measurable_fst.prodMk measurable_snd.fst)).mul
        ((measurable_one.indicator hB0).comp measurable_snd.snd)
      have hΦ2m : Measurable Φ2 := ((measurable_one.indicator hE0).comp (measurable_fst.prodMk measurable_snd.fst)).mul
        ((hmm B0 hB0).comp measurable_fst)
      rw [hint Φ1 hΦ1m, hint Φ2 hΦ2m]
      refine tsum_congr fun k => lintegral_congr_ae ?_
      filter_upwards [hQ B0 hB0 k] with h hh
      by_cases hk : κ (K h) = k
      swap
      · rw [hIv0 Φ1 k (Rk k h) hk, hIv0 Φ2 k (Rk k h) hk]
      rw [hIv Φ1 k (Rk k h) hk, hIv Φ2 k (Rk k h) hk]
      have hTm : Measurable fun c => Tr k (Rk k h, c) := (hTr _).comp measurable_prodMk_left
      have v1 : ∫⁻ c in Fb k (Rk k h), Φ1 ((V k (Rk k h)).1, (V k (Rk k h)).2, Tr k (Rk k h, c)) ∂Λ k (Rk k h) =
          E0.indicator 1 (V k (Rk k h)) * Λ k (Rk k h) (Fb k (Rk k h) ∩ (fun c => Tr k (Rk k h, c)) ⁻¹' B0) := by
        have e1 : (fun c => B0.indicator (1 : Curve → ℝ≥0∞) (Tr k (Rk k h, c))) =
            ((fun c => Tr k (Rk k h, c)) ⁻¹' B0).indicator 1 := rfl
        have hm1 : Measurable fun c => B0.indicator (1 : Curve → ℝ≥0∞) (Tr k (Rk k h, c)) :=
          (measurable_one.indicator hB0).comp hTm
        show ∫⁻ c in Fb k (Rk k h), E0.indicator 1 (V k (Rk k h)) * B0.indicator 1 (Tr k (Rk k h, c)) ∂Λ k (Rk k h) = _
        rw [lintegral_const_mul _ hm1, e1, lintegral_indicator_one (hTm hB0), Measure.restrict_apply (hTm hB0), inter_comm]
      have v2 : ∫⁻ c in Fb k (Rk k h), Φ2 ((V k (Rk k h)).1, (V k (Rk k h)).2, Tr k (Rk k h, c)) ∂Λ k (Rk k h) =
          E0.indicator 1 (V k (Rk k h)) * (m B0 (V k (Rk k h)).1 * Λ k (Rk k h) (Fb k (Rk k h))) := by
        show ∫⁻ c in Fb k (Rk k h), E0.indicator 1 (V k (Rk k h)) * m B0 (V k (Rk k h)).1 ∂Λ k (Rk k h) = _
        rw [setLIntegral_const, mul_assoc]
      rw [v1, v2, (hh hk).1]
    · rw [hint ΦZ hΦZm]
      refine ENNReal.tsum_eq_zero.2 fun k => (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hQ univ MeasurableSet.univ k] with h hh
      by_cases hk : κ (K h) = k
      swap
      · exact hIv0 ΦZ k (Rk k h) hk
      rw [hIv ΦZ k (Rk k h) hk]
      show ∫⁻ c in Fb k (Rk k h), Z0.indicator 1 (V k (Rk k h)).1 ∂Λ k (Rk k h) = 0
      rw [setLIntegral_const]
      by_cases hz : (V k (Rk k h)).1 ∈ Z0
      swap
      · rw [indicator_of_notMem hz, zero_mul]
      have h1 := (hh hk).1
      rw [preimage_univ, inter_univ] at h1
      have h2 : m univ (V k (Rk k h)).1 = 0 := by
        have h3 : r (V k (Rk k h)).1 univ = 0 := hz
        simp only [hmdef, h3, mul_zero]
      rw [h2, zero_mul] at h1
      rw [h1, mul_zero]
    · rw [hint ΦM hΦMm]
      set Sk : ℕ → Set HField := fun k => {h | κ (K h) = k} with hSk
      have hSkm : ∀ k, NullMeasurableSet (Sk k) ν := fun k =>
        (hκ.comp_aemeasurable hKm).nullMeasurableSet_preimage (measurableSet_singleton k)
      have h1 : ∀ k, ∫⁻ h in A k, I ΦM k (Rk k h) ∂ν ≤ ν (Sk k) := by
        intro k
        rw [← lintegral_indicator_one₀ (hSkm k)]
        refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' Measure.restrict_le_self le_rfl)
        filter_upwards [hQ univ MeasurableSet.univ k] with h hh
        by_cases hk : κ (K h) = k
        swap
        · rw [hIv0 ΦM k (Rk k h) hk]
          exact zero_le
        rw [hIv ΦM k (Rk k h) hk, indicator_of_mem (show h ∈ Sk k from hk), Pi.one_apply]
        show ∫⁻ c in Fb k (Rk k h), (r (V k (Rk k h)).1 univ)⁻¹ ∂Λ k (Rk k h) ≤ 1
        rw [setLIntegral_const]
        by_cases h0 : Λ k (Rk k h) (Fb k (Rk k h)) = 0
        · rw [h0, mul_zero]
          exact zero_le
        rw [(hh hk).2 h0]
        exact ENNReal.inv_mul_le_one _
      refine (ENNReal.tsum_le_tsum h1).trans ?_
      have hd : Pairwise (Function.onFun (AEDisjoint ν) Sk) := fun a b hab =>
        (Set.disjoint_left.2 fun h (ha : κ (K h) = a) (hb : κ (K h) = b) => hab (ha.symm.trans hb)).aedisjoint
      rw [← measure_iUnion₀ hd hSkm]
      exact prob_le_one
  -- the identity and the probability
  have hac : ∀ᵐ x ∂σ, r (cxW j x) = (F (cxW j x)).restrict (cxLands j (cxW j x)) := ae_of_ae_map mW.aemeasurable hre
  have hz0 : σ (cxW j ⁻¹' Z0) = 0 := by
    have h1 := (hWS ΦZ hΦZm).2
    have h2 : ∫⁻ x, worldT p e δ u D j G ΦZ x ∂J = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [key] with x hx
      exact (hx univ univ MeasurableSet.univ MeasurableSet.univ).2.1
    rw [h2] at h1
    have e1 : ∫⁻ y, ΦZ (cxT p j y) ∂σ = σ (cxW j ⁻¹' Z0) := by
      have : (fun y => ΦZ (cxT p j y)) = (cxW j ⁻¹' Z0).indicator 1 := rfl
      rw [this, lintegral_indicator_one (mW hZ0m)]
    exact e1.symm.trans h1
  have hgood : ∀ᵐ x ∂σ, F (cxW j x) (cxLands j (cxW j x)) ≠ 0 ∧ F (cxW j x) (cxLands j (cxW j x)) ≠ ⊤ := by
    have h1 : ∀ᵐ x ∂σ, cxW j x ∉ Z0 := measure_eq_zero_iff_ae_notMem.1 hz0
    have h2 : ∀ᵐ x ∂σ, IsProbabilityMeasure (F (cxW j x)) := (ae_of_ae_map mW.aemeasurable hT2).mono fun x hx => hx.2.1
    filter_upwards [h1, h2, hac] with x a b c
    refine ⟨fun h0 => a ?_, measure_ne_top _ _⟩
    show r (cxW j x) univ = 0
    rw [c, Measure.restrict_apply_univ]
    exact h0
  set Kz : (AnnularCut × Curve) × Curve → Measure Curve := fun z => (r z.1 univ)⁻¹ • r z.1 with hKz
  have hKzm : Measurable Kz := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    exact (hmm B hB).comp measurable_fst
  have hKe : (fun z : (AnnularCut × Curve) × Curve => (F z.1 (cxLands j z.1))⁻¹ • (F z.1).restrict (cxLands j z.1))
      =ᵐ[σ.map (fun x => (cxW j x, cxPref p j x))] Kz := by
    have hfst : (σ.map (fun x => (cxW j x, cxPref p j x))).map Prod.fst = ρs := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hY]; rfl
    rw [← hfst] at hre
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hre] with z hz
    show _ = (r z.1 univ)⁻¹ • r z.1
    rw [hz, Measure.restrict_apply_univ]
  have hmass : ∫⁻ w, (F w (cxLands j w))⁻¹ ∂ρs ≠ ⊤ := by
    have h1 : ∫⁻ w, (F w (cxLands j w))⁻¹ ∂ρs = ∫⁻ y, ΦM (cxT p j y) ∂σ := by
      have e1 : ∫⁻ w, (F w (cxLands j w))⁻¹ ∂ρs = ∫⁻ w, (r w univ)⁻¹ ∂ρs :=
        lintegral_congr_ae (hre.mono fun w hw => by simp only [hw, Measure.restrict_apply_univ])
      rw [e1]
      exact lintegral_map ((Measure.measurable_coe MeasurableSet.univ).comp hrm).inv mW
    have h2 : ∫⁻ x, worldT p e δ u D j G ΦM x ∂J ≤ 1 := by
      refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
      filter_upwards [key] with x hx
      exact (hx univ univ MeasurableSet.univ MeasurableSet.univ).2.2
    rw [h1, (hWS ΦM hΦMm).2]
    exact (h2.trans_lt ENNReal.one_lt_top).ne
  refine ⟨⟨hY, hR, hKzm.aemeasurable.congr hKe.symm, ?_, ?_⟩, hmass⟩
  · have h1 : ∀ᵐ z ∂σ.map (fun x => (cxW j x, cxPref p j x)),
        IsProbabilityMeasure (Kz z) := by
      have hS2 : MeasurableSet {z | IsProbabilityMeasure (Kz z)} := by
        have : {z | IsProbabilityMeasure (Kz z)} = (fun z => Kz z univ) ⁻¹' {1} := by
          ext z; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
        rw [this]
        exact ((Measure.measurable_coe MeasurableSet.univ).comp hKzm) (measurableSet_singleton 1)
      rw [ae_map_iff hY hS2]
      filter_upwards [hgood, hac] with x a b
      refine ⟨?_⟩
      show (r (cxW j x) univ)⁻¹ * r (cxW j x) univ = 1
      rw [b, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel a.1 a.2
    filter_upwards [h1, hKe] with z a b
    rw [b]
    exact a
  · intro E B hE hB
    set Φ1 : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => E.indicator 1 (t.1, t.2.1) * B.indicator 1 t.2.2
      with hΦ1
    set Φ2 : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞ := fun t => E.indicator 1 (t.1, t.2.1) * m B t.1 with hΦ2
    have hΦ1m : Measurable Φ1 := ((measurable_one.indicator hE).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_one.indicator hB).comp measurable_snd.snd)
    have hΦ2m : Measurable Φ2 := ((measurable_one.indicator hE).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hmm B hB).comp measurable_fst)
    have heq : ∫⁻ y, Φ1 (cxT p j y) ∂σ = ∫⁻ y, Φ2 (cxT p j y) ∂σ := by
      rw [(hWS Φ1 hΦ1m).2, (hWS Φ2 hΦ2m).2]
      refine lintegral_congr_ae ?_
      filter_upwards [key] with x hx
      exact (hx E B hE hB).1
    have hPm : NullMeasurableSet ((fun x => (cxW j x, cxPref p j x)) ⁻¹' E) σ := hY.nullMeasurableSet_preimage hE
    have l1 : ∫⁻ y, Φ1 (cxT p j y) ∂σ = σ {ω | (cxW j ω, cxPref p j ω) ∈ E ∧ cxRest p j ω ∈ B} := by
      have hm' : NullMeasurableSet {ω | (cxW j ω, cxPref p j ω) ∈ E ∧ cxRest p j ω ∈ B} σ :=
        hPm.inter (hR.nullMeasurableSet_preimage hB)
      rw [← lintegral_indicator_one₀ hm']
      refine lintegral_congr fun y => ?_
      show E.indicator 1 (cxW j y, cxPref p j y) * B.indicator 1 (cxRest p j y) = _
      simp only [indicator_apply, Pi.one_apply, mem_setOf_eq]
      by_cases a : (cxW j y, cxPref p j y) ∈ E <;> by_cases b : cxRest p j y ∈ B <;> simp [a, b]
    have l2 : ∫⁻ y, Φ2 (cxT p j y) ∂σ = ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' E, m B (cxW j x) ∂σ := by
      rw [← lintegral_indicator₀ hPm]
      refine lintegral_congr fun y => ?_
      show E.indicator 1 (cxW j y, cxPref p j y) * m B (cxW j y) = _
      simp only [indicator_apply, Pi.one_apply, mem_preimage]
      by_cases a : (cxW j y, cxPref p j y) ∈ E <;> simp [a]
    rw [← l1, heq, l2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hY hKe] with x hx
    exact (congrArg (fun M : Measure Curve => M B) hx).symm

/-- **`cx_cond` from the two equality forms, `StopStep` and `ChordStepB`.** -/
theorem cx_cond_of (hW : WorldStepEq) (hSt : StopStep) (hCh : ChordStepB) (hRd : ReadStepEq) (p : PairParameters)
    (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D)))
    (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    Given σ (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => (F z.1 (cxLands j z.1))⁻¹ • (F z.1).restrict (cxLands j z.1)) :=
  (cx_both_of hW hSt hCh hRd p P hp hP u hu δ hm hf ht J hJ e S D htr j hH hT hS).1

/-- **`cx_mass` from the two equality forms, `StopStep` and `ChordStepB`.** -/
theorem cx_mass_eq (hW : WorldStepEq) (hSt : StopStep) (hCh : ChordStepB) (hRd : ReadStepEq) (p : PairParameters)
    (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D)))
    (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let ρs := (onSuccess (S.R δ u D)).map (cxW j)
    ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≠ ⊤ :=
  (cx_both_of hW hSt hCh hRd p P hp hP u hu δ hm hf ht J hJ e S D htr j hH hT hS).2

end IGBlueprint.E3
