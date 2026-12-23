import IGBlueprint.Lib.N77_0Scale
import IGBlueprint.Lib.N77_0Inj

/-! Node 77.0 from three statements on ordered pairs: the canonical pair resamples, dilations
preserve the hypotheses, and a common variable is constant. The conditional law of one curve given
the other is determined (`N77_0Inj`), and the two winding rates agree by scaling (`N77_0Scale`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N77_0

/-- Given one curve, the resampling properties determine the conditional law of the other. -/
def Rigid : Prop := ∀ (p : PairParameters), p.good → ∀ (A : Curve) (M₁ M₂ : Measure Curve),
  IsProbabilityMeasure M₁ → IsProbabilityMeasure M₂ →
    pairComponents p A M₁ → pairComponents p A M₂ → M₁ = M₂

theorem rigid : Rigid := by
  intro p _ A M₁ M₂ _ _ h₁ h₂
  exact rigid_law p A M₁ M₂ h₁ h₂

/-- The canonical pair has the two resampling properties and both winding rates `β`. -/
def Canon : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  fixedEnds p (β, β) (canonicalPair p β)

/-- Dilations preserve the hypotheses. -/
def Dil : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
  fixedEnds p j P → ∀ a > (0 : ℝ), fixedEnds p j (P.map (dil a))

/-- A bounded variable read from either curve is constant. -/
def Constant : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
  fixedEnds p j P → ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c

section Mix

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem prob_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, preimage_univ, measure_univ]⟩

theorem setLIntegral_mapa {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : β → ℝ≥0∞} {g : α → β} {s : Set β} (hs : MeasurableSet s)
    (hf : AEMeasurable f (μ.map g)) (hg : Measurable g) :
    ∫⁻ y in s, f y ∂μ.map g = ∫⁻ x in g ⁻¹' s, f (g x) ∂μ := by
  rw [lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk), setLIntegral_map hs hf.measurable_mk hg]
  exact lintegral_congr_ae (ae_restrict_of_ae (ae_of_ae_map hg.aemeasurable hf.ae_eq_mk.symm))

/-- A conditional law in the form of a composition with a Markov kernel. -/
theorem decomp (P : Measure (X × Y)) [IsProbabilityMeasure P] (R : X → Measure Y → Prop)
    (h : Conditional P Prod.fst Prod.snd R) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ P = (P.map Prod.fst).compProd κ ∧
      ∀ᵐ x ∂P.map Prod.fst, R x (κ x) := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hrect⟩, hR⟩ := h
  have : Nonempty (X × Y) := nonempty_of_isProbabilityMeasure P
  obtain ⟨⟨-, y0⟩⟩ := this
  set K' := hKm.mk K with hK'
  have hm : Measurable K' := hKm.measurable_mk
  have hs : MeasurableSet {x | K' x univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hm (measurableSet_singleton 1)
  classical
  let κ : Kernel X Y :=
    ⟨fun x => if K' x univ = 1 then K' x else Measure.dirac y0,
      Measurable.ite hs hm measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    change IsProbabilityMeasure (if K' x univ = 1 then K' x else Measure.dirac y0)
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance⟩
  have hae : ∀ᵐ x ∂P.map Prod.fst, κ x = K x := by
    filter_upwards [hKm.ae_eq_mk, hKp] with x h1 h2
    change (if K' x univ = 1 then K' x else Measure.dirac y0) = K x
    rw [hK', ← h1, if_pos measure_univ]
  refine ⟨κ, hκ, ?_, ?_⟩
  · have : IsProbabilityMeasure (P.map Prod.fst) :=
      prob_map _ measurable_fst.aemeasurable
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.compProd_apply_prod hs ht]
    have e : s ×ˢ t = {ω : X × Y | ω.1 ∈ s ∧ ω.2 ∈ t} := rfl
    rw [e, hrect s t hs ht, setLIntegral_map hs (κ.measurable_coe ht) measurable_fst]
    refine setLIntegral_congr_fun_ae (measurable_fst hs) ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with ω hω _
    rw [hω]
  · filter_upwards [hR, hae] with x h1 h2
    rwa [h2]

/-- A composition with a Markov kernel is a conditional law. -/
theorem conditional_of (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (R : X → Measure Y → Prop) (hR : ∀ᵐ x ∂μ, R x (κ x)) :
    Conditional (μ.compProd κ) Prod.fst Prod.snd R := by
  have hf : (μ.compProd κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  refine ⟨κ, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, κ.measurable.aemeasurable,
    ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩, by rwa [hf]⟩
  have e : {ω : X × Y | ω.1 ∈ A ∧ ω.2 ∈ B} = A ×ˢ B := rfl
  rw [e, Measure.compProd_apply_prod hA hB,
    ← setLIntegral_map (f := fun x => κ x B) hA (κ.measurable_coe hB) measurable_fst, hf]

theorem withDensity_left (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X → ℝ≥0∞) (hf : Measurable f) [SFinite (μ.withDensity f)] :
    (μ.withDensity f).compProd κ = (μ.compProd κ).withDensity (fun z => f z.1) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.compProd_apply hs, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ hf (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_indicator hs, Measure.lintegral_compProd]
  · refine lintegral_congr fun a => ?_
    have e : (fun b => s.indicator (fun z : X × Y => f z.1) (a, b)) =
        (Prod.mk a ⁻¹' s).indicator fun _ => f a := rfl
    rw [e, lintegral_indicator_const (measurable_prodMk_left hs)]
    rfl
  · exact (hf.comp measurable_fst).indicator hs

/-- The average of two laws with determined conditional laws has the same conditional law, and
each of the two has a density read from the first coordinate. -/
theorem mix (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R : X → Measure Y → Prop)
    (huniq : ∀ x (M₁ M₂ : Measure Y), IsProbabilityMeasure M₁ → IsProbabilityMeasure M₂ →
      R x M₁ → R x M₂ → M₁ = M₂)
    (hP : Conditional P Prod.fst Prod.snd R) (hQ : Conditional Q Prod.fst Prod.snd R) :
    Conditional ((2⁻¹ : ℝ≥0∞) • (P + Q)) Prod.fst Prod.snd R ∧
      ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ 2) ∧
        P = ((2⁻¹ : ℝ≥0∞) • (P + Q)).withDensity (fun z => f z.1) := by
  classical
  obtain ⟨κP, hκP, eP, rP⟩ := decomp P R hP
  obtain ⟨κQ, hκQ, eQ, rQ⟩ := decomp Q R hQ
  set μP := P.map Prod.fst with hμP
  set μQ := Q.map Prod.fst with hμQ
  have : IsProbabilityMeasure μP := prob_map _ measurable_fst.aemeasurable
  have : IsProbabilityMeasure μQ := prob_map _ measurable_fst.aemeasurable
  set μ := (2⁻¹ : ℝ≥0∞) • (μP + μQ) with hμ
  have hhalf : ∀ (ν₁ ν₂ : Measure X), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (ν₁ + ν₂)) := fun ν₁ ν₂ _ _ => ⟨by
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have : IsProbabilityMeasure μ := hhalf μP μQ inferInstance inferInstance
  have h2 : (2 : ℝ≥0∞) • μ = μP + μQ := by
    rw [hμ, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  have acP : μP ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h := congrArg (fun ν : Measure X => ν s) h2
    simp only [Measure.smul_apply, Measure.add_apply, hs, smul_zero] at h
    exact (add_eq_zero.1 h.symm).1
  have acQ : μQ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h := congrArg (fun ν : Measure X => ν s) h2
    simp only [Measure.smul_apply, Measure.add_apply, hs, smul_zero] at h
    exact (add_eq_zero.1 h.symm).2
  set fP := μP.rnDeriv μ with hfP
  set fQ := μQ.rnDeriv μ with hfQ
  have mP : Measurable fP := Measure.measurable_rnDeriv _ _
  have mQ : Measurable fQ := Measure.measurable_rnDeriv _ _
  have wP : μ.withDensity fP = μP := Measure.withDensity_rnDeriv_eq _ _ acP
  have wQ : μ.withDensity fQ = μQ := Measure.withDensity_rnDeriv_eq _ _ acQ
  have hsum : ∀ᵐ x ∂μ, fP x + fQ x = 2 := by
    have h : μ.withDensity (fP + fQ) = μ.withDensity (fun _ => 2) := by
      rw [withDensity_add_left mP, wP, wQ, withDensity_const, h2]
    exact (withDensity_eq_iff_of_sigmaFinite (mP.add mQ).aemeasurable aemeasurable_const).1 h
  have uP : ∀ᵐ x ∂μ, fP x ≠ 0 → R x (κP x) := by
    rw [← wP] at rP
    exact (ae_withDensity_iff mP).1 rP
  have uQ : ∀ᵐ x ∂μ, fQ x ≠ 0 → R x (κQ x) := by
    rw [← wQ] at rQ
    exact (ae_withDensity_iff mQ).1 rQ
  have hs : MeasurableSet {x | fP x ≠ 0} := (mP (measurableSet_singleton 0)).compl
  let κ : Kernel X Y := Kernel.piecewise hs κP κQ
  have hκ : ∀ x, κ x = if fP x ≠ 0 then κP x else κQ x := fun x => by
    simp only [κ, Kernel.piecewise_apply, mem_setOf_eq]
  have : IsMarkovKernel κ := by
    refine ⟨fun x => ?_⟩
    rw [hκ]
    split_ifs <;> infer_instance
  have aP : ∀ᵐ x ∂μP, κ x = κP x := by
    rw [← wP]
    exact (ae_withDensity_iff mP).2 (ae_of_all _ fun x hx => by rw [hκ, if_pos hx])
  have aQ : ∀ᵐ x ∂μQ, κ x = κQ x := by
    rw [← wQ]
    refine (ae_withDensity_iff mQ).2 ?_
    filter_upwards [uP, uQ] with x h1 h3 hq
    rw [hκ]
    split_ifs with hp
    · exact huniq x _ _ inferInstance inferInstance (h1 hp) (h3 hq)
    · rfl
  have dP : P = (μ.compProd κ).withDensity (fun z => fP z.1) := by
    have : IsFiniteMeasure (μ.withDensity fP) := by rw [wP]; infer_instance
    rw [← withDensity_left μ κ fP mP, wP]
    exact eP.trans (Measure.compProd_congr (by filter_upwards [aP] with x hx using hx.symm))
  have dQ : Q = (μ.compProd κ).withDensity (fun z => fQ z.1) := by
    have : IsFiniteMeasure (μ.withDensity fQ) := by rw [wQ]; infer_instance
    rw [← withDensity_left μ κ fQ mQ, wQ]
    exact eQ.trans (Measure.compProd_congr (by filter_upwards [aQ] with x hx using hx.symm))
  have hM : (2⁻¹ : ℝ≥0∞) • (P + Q) = μ.compProd κ := by
    have hfst : (μ.compProd κ).map Prod.fst = μ := Measure.fst_compProd μ κ
    have h1 : ∀ᵐ z ∂μ.compProd κ, fP z.1 + fQ z.1 = 2 := by
      refine ae_of_ae_map (p := fun x => fP x + fQ x = 2) measurable_fst.aemeasurable ?_
      rwa [hfst]
    have h3 : P + Q = (2 : ℝ≥0∞) • μ.compProd κ := by
      conv_lhs => rw [dP, dQ]
      have mP' : Measurable fun z : X × Y => fP z.1 := mP.comp measurable_fst
      rw [← withDensity_add_left mP', ← withDensity_const]
      exact withDensity_congr_ae h1
    rw [h3, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  have le2 : ∀ᵐ x ∂μ, fP x ≤ 2 := hsum.mono fun x hx => hx ▸ le_self_add
  have hRμ : ∀ᵐ x ∂μ, R x (κ x) := by
    filter_upwards [uP, uQ, hsum] with x h1 h3 h4
    rw [hκ]
    split_ifs with hp
    · exact h1 hp
    · refine h3 fun h0 => ?_
      rw [not_not.1 hp, h0, add_zero] at h4
      exact two_ne_zero h4.symm
  rw [hM]
  refine ⟨conditional_of μ κ R hRμ, fun x => min (fP x) 2, mP.min measurable_const,
    fun x => min_le_right _ _, dP.trans (withDensity_congr_ae ?_)⟩
  refine ae_of_ae_map (p := fun x => fP x = min (fP x) 2) measurable_fst.aemeasurable ?_
  have hfst : (μ.compProd κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  rw [hfst]
  exact le2.mono fun x hx => (min_eq_left hx).symm

end Mix

/-- Two laws with the same winding rates agree. -/
theorem unique (hR : Rigid) (hK : Constant) (p : PairParameters) (hp : p.good) (j : ℝ × ℝ)
    (P Q : Measure DirectedPair) (hP : fixedEnds p j P) (hQ : fixedEnds p j Q) : P = Q := by
  obtain ⟨⟨iP, cP, aP, bP⟩, wP⟩ := hP
  obtain ⟨⟨iQ, cQ, aQ, bQ⟩, wQ⟩ := hQ
  set M : Measure DirectedPair := (2⁻¹ : ℝ≥0∞) • (P + Q) with hM
  have iM : IsProbabilityMeasure M := ⟨by
    rw [hM, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hps : p.swap.good := by
    refine ⟨hp.1, ?_, ?_⟩
    · show 0 < p.r - p.d
      linarith [hp.2.2]
    · show p.r - p.d < p.r
      linarith [hp.2.1]
  have hae : ∀ {s : DirectedPair → Prop}, (∀ᵐ x ∂P, s x) → (∀ᵐ x ∂Q, s x) → ∀ᵐ x ∂M, s x :=
    fun h1 h2 => Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨h1, h2⟩) _
  obtain ⟨c1, f, mf, f2, dP⟩ := mix P Q _ (hR p hp) aP aQ
  -- the other direction, on the exchanged pairs
  have swapc : ∀ (N : Measure DirectedPair) [IsProbabilityMeasure N]
      (T : Curve → Measure Curve → Prop),
      Conditional N Prod.snd Prod.fst T ↔ Conditional (N.map Prod.swap) Prod.fst Prod.snd T := by
    intro N _ T
    have e1 : (N.map Prod.swap).map Prod.fst = N.map Prod.snd :=
      Measure.map_map measurable_fst measurable_swap
    have key : ∀ (K : Curve → Measure Curve), AEMeasurable K (N.map Prod.snd) →
        ∀ A B : Set Curve, MeasurableSet A → MeasurableSet B →
        (N.map Prod.swap) {ω | ω.1 ∈ A ∧ ω.2 ∈ B} = N {ω | ω.2 ∈ A ∧ ω.1 ∈ B} ∧
        ∫⁻ ω in Prod.fst ⁻¹' A, K ω.1 B ∂N.map Prod.swap =
          ∫⁻ ω in Prod.snd ⁻¹' A, K ω.2 B ∂N := by
      intro K hK A B hA hB
      refine ⟨Measure.map_apply measurable_swap ((measurable_fst hA).inter (measurable_snd hB)), ?_⟩
      have hg : AEMeasurable (fun x => K x B) (N.map Prod.snd) :=
        (Measure.measurable_coe hB).comp_aemeasurable hK
      have l : ∫⁻ ω in Prod.fst ⁻¹' A, K ω.1 B ∂N.map Prod.swap =
          ∫⁻ x in A, K x B ∂N.map Prod.snd := by
        rw [← e1, setLIntegral_mapa hA (by rwa [e1]) measurable_fst]
      have r : ∫⁻ ω in Prod.snd ⁻¹' A, K ω.2 B ∂N = ∫⁻ x in A, K x B ∂N.map Prod.snd :=
        (setLIntegral_mapa hA hg measurable_snd).symm
      rw [l, r]
    constructor
    · rintro ⟨K, ⟨-, -, h3, h4, h5⟩, h6⟩
      refine ⟨K, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rwa [e1],
        by rwa [e1], fun A B hA hB => ?_⟩, by rwa [e1]⟩
      rw [(key K h3 A B hA hB).1, (key K h3 A B hA hB).2]
      exact h5 A B hA hB
    · rintro ⟨K, ⟨-, -, h3, h4, h5⟩, h6⟩
      rw [e1] at h3 h4 h6
      refine ⟨K, ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, h3, h4,
        fun A B hA hB => ?_⟩, h6⟩
      rw [← (key K h3 A B hA hB).1, ← (key K h3 A B hA hB).2]
      exact h5 A B hA hB
  have : IsProbabilityMeasure (P.map Prod.swap) :=
    prob_map _ measurable_swap.aemeasurable
  have : IsProbabilityMeasure (Q.map Prod.swap) :=
    prob_map _ measurable_swap.aemeasurable
  obtain ⟨c2, g, mg, g2, dP'⟩ := mix (P.map Prod.swap) (Q.map Prod.swap) _ (hR p.swap hps)
    ((swapc P _).1 bP) ((swapc Q _).1 bQ)
  have eM : (2⁻¹ : ℝ≥0∞) • (P.map Prod.swap + Q.map Prod.swap) = M.map Prod.swap := by
    rw [hM, Measure.map_smul, Measure.map_add _ _ measurable_swap]
    exact measurable_swap.aemeasurable
  rw [eM] at c2 dP'
  have hfix : fixedEnds p j M :=
    ⟨⟨iM, hae cP cQ, c1, (swapc M _).2 c2⟩, hae wP wQ⟩
  have dPs : P = M.withDensity (fun z => g z.2) := by
    have h := congrArg (Measure.map Prod.swap) dP'
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at h
    refine h.trans (Measure.ext fun s hs => ?_)
    rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
      withDensity_apply _ hs, setLIntegral_map (f := fun z : DirectedPair => g z.1)
        (measurable_swap hs) (mg.comp measurable_fst) measurable_swap]
    rfl
  have hfg : (fun z : DirectedPair => f z.1) =ᵐ[M] fun z => g z.2 :=
    (withDensity_eq_iff_of_sigmaFinite (mf.comp measurable_fst).aemeasurable
      (mg.comp measurable_snd).aemeasurable).1 (dP.symm.trans dPs)
  have hfin : ∀ x, f x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.ofNat_ne_top (f2 x)
  have hcv : commonVariable M (fun z => (f z.1).toReal) := by
    refine ⟨⟨measurable_fst.aemeasurable, fun x => (f x).toReal, mf.ennreal_toReal,
      ae_of_all _ fun _ => rfl⟩,
      ⟨measurable_snd.aemeasurable, fun x => (g x).toReal, mg.ennreal_toReal,
        hfg.mono fun z hz => (congrArg ENNReal.toReal hz).symm⟩, 2, ae_of_all _ fun z => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by
      rw [ENNReal.ofReal_ofNat]; exact f2 _)
  obtain ⟨c, hc⟩ := hK p hp j M hfix _ hcv
  have hPc : P = ENNReal.ofReal c • M := by
    rw [← withDensity_const]
    refine dP.trans (withDensity_congr_ae (hc.mono fun z hz => ?_))
    show f z.1 = ENNReal.ofReal c
    rw [← hz, ENNReal.ofReal_toReal (hfin _)]
  have h1 : ENNReal.ofReal c = 1 := by
    have h := congrArg (fun ν : Measure DirectedPair => ν univ) hPc
    simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using h.symm
  have hPM : P = M := by rw [hPc, h1, one_smul]
  refine Measure.ext fun s _ => ?_
  have h := congrArg (fun ν : Measure DirectedPair => (2 : ℝ≥0∞) * ν s) hPM
  simp only [hM, Measure.smul_apply, Measure.add_apply, smul_eq_mul] at h
  rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
    two_mul] at h
  exact (ENNReal.add_right_inj (measure_ne_top P s)).1 h

/-- **Node 77.0**, from the three statements. -/
theorem n77_0_of (hC : Canon) (hD : Dil) (hK : Constant) (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β)) := by
  have hR : Rigid := rigid
  refine ⟨fun j P Q hP hQ => unique hR hK p hp j P Q hP hQ, fun j P hP => ?_, hC p hp⟩
  have hinv : ∀ a > (0 : ℝ), P.map (dil a) = P := fun a ha =>
    unique hR hK p hp j _ P (hD p hp j P hP a ha) hP
  have : IsProbabilityMeasure P := hP.1.1
  have hj : j.1 = j.2 := equal_values p j.1 j.2 P
    (by
      filter_upwards [hP.1.2.1, hP.2] with x h1 h2
      exact ⟨h1.1, h2.1⟩) hinv
  refine ⟨hj, ?_, hinv, hK p hp j P hP⟩
  have e : j = (j.1, j.1) := Prod.ext rfl hj.symm
  rw [e] at hP
  exact unique hR hK p hp _ P _ hP (hC p hp j.1)

end IGBlueprint.Lib.N77_0
