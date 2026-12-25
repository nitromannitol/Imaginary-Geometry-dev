import IGBlueprint.Lib.PrintedR4AGoSing
import IGBlueprint.Lib.PrintedR4APInt

/-!
# The characteristic function of the singular field at capped times

As `setIntegral_canonVal_of_stopped`, with the localising times capped at a fixed time: the drive is
then followed only up to a time before the line touches the real line again.
-/

set_option autoImplicit false

open scoped Classical NNReal ENNReal ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling InteractingSLE.StoppedPath
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets

/-- A state path stopped at a fixed time. -/
def capC {nL nR : ℕ} (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) : C(ℝ≥0, DState nL nR) :=
  f.comp ⟨fun t => min t r, continuous_id.min continuous_const⟩

theorem capC_apply {nL nR : ℕ} (f : C(ℝ≥0, DState nL nR)) (r t : ℝ≥0) :
    capC f r t = f (min t r) := rfl

theorem drvC_capC {nL nR : ℕ} {t r : ℝ≥0} (h : t ≤ r) (f : C(ℝ≥0, DState nL nR)) :
    drvC (capC f r) t = drvC f t := by
  funext s
  simp only [drvC, capC_apply, min_eq_left (zero_le : (0 : ℝ≥0) ≤ r),
    min_eq_left ((min_le_right s.toNNReal t).trans h)]

theorem measurable_capC {nL nR : ℕ} (r : ℝ≥0) :
    Measurable fun f : C(ℝ≥0, DState nL nR) => capC f r :=
  (ContinuousMap.continuous_precomp _).measurable

variable {nL nR : ℕ} {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {z : ℂ} {a : ℝ≥0} {u₀ : ℂ → ℝ}
  {Q : Measure (SkelObs (DState nL nR))}
  {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0}
  {μ : Measure (SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens)}

/-- **The same at the stopping times capped at a fixed time `r`.** -/
theorem setIntegral_canonVal_of_capped (hZ : ∀ n, Measurable (Z n))
    (hc : ∀ n, Measurable (c n)) (hQ : IsProbabilityMeasure Q)
    (hcons : ∀ᵐ y ∂Q, Consistent Z c y) (h0 : ∀ᵐ y ∂Q, ∀ J, (Z J y 0).1 = 0)
    (hlt : ∀ᵐ y ∂Q, ∀ n, (c n y : ℝ≥0∞) < limLife c y)
    (hform : ∀ᵐ y ∂Q, ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y →
      z ∈ H \ fwdHull (fun r : ℝ => (limPath Z r.toNNReal y).1) t)
    (hD : CfDrive Q (qG hZ hc) (fun t y => (limPath Z t y).1)
      (fun i t y => (limPath Z t y).2.1 i) (fun i t y => (limPath Z t y).2.2 i) (limLife c))
    (hstartL : ∀ᵐ y ∂Q, ∀ i, (limPath Z 0 y).2.1 i = vL₀ i)
    (hstartR : ∀ᵐ y ∂Q, ∀ i, (limPath Z 0 y).2.2 i = vR₀ i)
    (hgauge : (∑ i, |vL₀ i|) + ∑ i, |vR₀ i| ≤ (a : ℝ))
    (hC : ProductCoupling κ Q (qG hZ hc) (fun t y => (limPath Z t y).1)
      (fun i t y => (limPath Z t y).2.1 i) (fun i t y => (limPath Z t y).2.2 i) (limLife c)
      (qU κ α β ρL ρR z Z c) u₀ μ) (hκ : 0 < κ)
    (r : ℝ≥0) (n : ℕ) (φ : TestOn upperHalfPlaneOpens)
    (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))) (hG : MeasurableSet G)
    (hGsub : ∀ s ∈ G, Disjoint (tsupport φ) (fwdHull (drvC s.1 (s.2 n)) (s.2 n))) :
    ∫ p in (fun p => (capC (Z n p.1) r, fun k => min (c (min k n) p.1) r)) ⁻¹' G,
        Complex.exp (Complex.I * (p.2 φ : ℂ)) ∂μ
      = ∫ p in (fun p => (capC (Z n p.1) r, fun k => min (c (min k n) p.1) r)) ⁻¹' G,
          canonVal κ α β 1 ρL ρR z φ (capC (Z n p.1) r, min (c n p.1) r) ∂μ := by
  have hμ := hC.prob
  have hfst := hC.fst
  set W : ℝ≥0 → SkelObs (DState nL nR) → ℝ := fun t y => (limPath Z t y).1 with hW
  set 𝓠 := usualAugmentation (qG hZ hc) Q with h𝓠
  have hst : ∀ k, IsStoppingTime 𝓠 fun y => (c k y : WithTop ℝ≥0) := fun k t =>
    le_usualAugmentation (qG hZ hc) Q t _ (isST_c hZ hc k t)
  set τ0 : SkelObs (DState nL nR) → ℝ≥0 := fun y => min (c n y) r with hτ0
  have hst' : IsStoppingTime 𝓠 fun y => (τ0 y : WithTop ℝ≥0) := by
    have h := (hst n).min_const r
    simpa only [hτ0, WithTop.coe_min] using h
  have hτ0c : ∀ y, τ0 y ≤ c n y := fun y => min_le_left _ _
  have hτ0r : ∀ y, τ0 y ≤ r := fun y => min_le_right _ _
  have hE : ExitData Q (qG hZ hc) W (fun i t y => (limPath Z t y).2.1 i)
      (fun i t y => (limPath Z t y).2.2 i) (limLife c) vL₀ vR₀ a τ0 :=
    ⟨hst', hlt.mono fun y h => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hτ0c y)) (h n), hstartL,
      hstartR, hgauge⟩
  -- the stopped drive and the earlier times, known at the `n`-th time
  set gQ : SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun y =>
    (stPath hD hE τ0 y, fun k => Min.min (c (min k n) y) (τ0 y)) with hgQ
  have hgQm : Measurable[hst'.measurableSpace] gQ := by
    refine Measurable.prodMk (measurable_stPath hD hE hst') ?_
    refine @measurable_pi_lambda _ _ _ hst'.measurableSpace _ _ fun k => ?_
    have h1 := ((hst (min k n)).min hst').measurable
    have h2 : Measurable[hst'.measurableSpace]
        fun y => Min.min (c (min k n) y : WithTop ℝ≥0) (τ0 y : WithTop ℝ≥0) :=
      h1.mono (IsStoppingTime.measurableSpace_mono _ _ fun y => min_le_right _ _) le_rfl
    have h3 := WithTop.measurable_untopA.comp h2
    have e : (fun y => Min.min (c (min k n) y) (τ0 y))
        = WithTop.untopA ∘ fun y => Min.min (c (min k n) y : WithTop ℝ≥0) (τ0 y) := by
      funext y
      simp only [Function.comp, ← WithTop.coe_min]
      rfl
    rw [e]
    exact h3
  have hgae : ∀ᵐ y ∂Q, gQ y = (capC (Z n y) r, fun k => min (c (min k n) y) r) := by
    filter_upwards [hcons, hlt, goodSet_ae hD hE] with y hy hy2 hgood
    refine Prod.ext (ContinuousMap.ext fun u => ?_) (funext fun k => ?_)
    swap
    · show min (c (min k n) y) (min (c n y) r) = min (c (min k n) y) r
      rw [← min_assoc, min_eq_left (hy.1 (min_le_right k n))]
    have hstop : ∀ t, Z n y t = Z n y (min t (c n y)) := fun t => hy.2 n n le_rfl t
    have hK : ∀ t, capC (Z n y) r t = killedState W (fun i t y => (limPath Z t y).2.1 i)
        (fun i t y => (limPath Z t y).2.2 i) (limLife c) (min t (τ0 y)) y := by
      intro t
      have hle : min t (τ0 y) ≤ c n y := (min_le_right _ _).trans (hτ0c y)
      have hl : ((min t (τ0 y) : ℝ≥0) : ℝ≥0∞) < limLife c y :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) (hy2 n)
      have e : min (min t r) (c n y) = min t (τ0 y) := by
        rw [min_assoc, min_comm r]
      rw [capC_apply, hstop (min t r), e, killedState, ite_eq_left hl]
      simp only [hW, limPath_eq hy hle]
    have heq : ∀ v ≤ τ0 y, stPath hD hE τ0 y v = capC (Z n y) r v := fun v hv =>
      stPath_eq (Y := fun y => capC (Z n y) r) hD hE hgood hK le_rfl hv
    have hmin : stPath hD hE τ0 y u = stPath hD hE τ0 y (min u (τ0 y)) := by
      show stS _ _ _ _ _ (min u (τ0 y)) y = stS _ _ _ _ _ (min (min u (τ0 y)) (τ0 y)) y
      rw [min_assoc, min_self]
    show stPath hD hE τ0 y u = capC (Z n y) r u
    rw [hmin, heq _ (min_le_right _ _), capC_apply, capC_apply, hstop (min u r)]
    congr 1
    rw [min_eq_left ((min_le_right u (τ0 y)).trans (hτ0r y)), hτ0]
    show min u (min (c n y) r) = min (min u r) (c n y)
    rw [min_comm (c n y), ← min_assoc]
  -- on the product
  set τ : SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens → ℝ≥0 := fun p => τ0 p.1 with hτ
  have hτs : IsStoppingTime (usualAugmentation (filtrationFst (qG hZ hc) (DistOn
      upperHalfPlaneOpens)) μ) fun p => (τ p : WithTop ℝ≥0) := isStoppingTime_fst hfst hst'
  have hfstm : ∀ B, MeasurableSet[hst'.measurableSpace] B →
      MeasurableSet[hτs.measurableSpace] (Prod.fst ⁻¹' B) := by
    intro B hB
    rw [IsStoppingTime.measurableSet] at hB ⊢
    refine ⟨?_, fun t => measurableSet_usualAugmentation_fst hfst (hB.2 t)⟩
    have h1 : MeasurableSpace.comap (Prod.fst : SkelObs (DState nL nR) ×
        DistOn upperHalfPlaneOpens → _) (⨆ t, 𝓠 t)
        ≤ ⨆ t, usualAugmentation (filtrationFst (qG hZ hc) (DistOn upperHalfPlaneOpens)) μ t := by
      rw [MeasurableSpace.comap_iSup]
      refine iSup_mono fun t => ?_
      rintro _ ⟨A, hA, rfl⟩
      exact measurableSet_usualAugmentation_fst hfst hA
    exact h1 _ ⟨B, hB.1, rfl⟩
  set S : SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens →
      C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) :=
    fun p => (capC (Z n p.1) r, fun k => min (c (min k n) p.1) r) with hS
  have hSm : Measurable S :=
    ((measurable_capC r).comp ((hZ n).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun k => ((hc _).comp measurable_fst).min measurable_const)
  have hpull : ∀ {p : SkelObs (DState nL nR) → Prop}, (∀ᵐ y ∂Q, p y) → ∀ᵐ q ∂μ, p q.1 := by
    intro p h
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hSG : MeasurableSet[hτs.measurableSpace] (S ⁻¹' G) := by
    refine measurableSet_stopped_of_ae_eq (E' := Prod.fst ⁻¹' (gQ ⁻¹' G)) hτs (hSm hG)
      (hfstm _ (hgQm hG)) (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hpull hgae] with p hp
    show (capC (Z n p.1) r, fun k => min (c (min k n) p.1) r) ∈ G ↔ gQ p.1 ∈ G
    rw [hp]
  set Good : SkelObs (DState nL nR) → Prop := fun y => Consistent Z c y ∧ (∀ J, (Z J y 0).1 = 0) ∧
    (∀ m, (c m y : ℝ≥0∞) < limLife c y) ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y →
      z ∈ H \ fwdHull (fun r : ℝ => (limPath Z r.toNNReal y).1) t with hGood
  have hGood_ae : ∀ᵐ p ∂μ, Good p.1 := hpull (by
    filter_upwards [hcons, h0, hlt, hform] with y h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩)
  set N := toMeasurable μ {p : SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens | ¬ Good p.1}
    with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hGood_ae
  have hNm : MeasurableSet[hτs.measurableSpace] N :=
    measurableSet_of_zero hτs (measurableSet_usualAugmentation_of_null
      (measurableSet_toMeasurable _ _) hN0 0)
  set A := S ⁻¹' G ∩ Nᶜ with hA
  have hAm : MeasurableSet[hτs.measurableSpace] A :=
    MeasurableSet.inter (m := hτs.measurableSpace) hSG
      (MeasurableSet.compl (m := hτs.measurableSpace) hNm)
  have hgoodA : ∀ p ∈ A, Good p.1 ∧ z ∈ H \ fwdHull (drvC (Z n p.1) (τ p)) (τ p) ∧
      tsupport φ ⊆ H \ fwdHull (drvC (Z n p.1) (τ p)) (τ p) := by
    intro p hp
    have hg : Good p.1 := by
      by_contra h
      exact hp.2 (subset_toMeasurable μ _ h)
    obtain ⟨h1, h2, h3, h4⟩ := hg
    have hτc : τ p ≤ c n p.1 := hτ0c p.1
    have hτl : ((τ p : ℝ≥0) : ℝ≥0∞) < limLife c p.1 :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hτc) (h3 n)
    have hK := fwdHull_limPath_eq h1 h2 (J := n) (r := τ p) hτc hτl
    have hzK := h4 (τ p) hτl
    rw [hK] at hzK
    have hd : Disjoint (tsupport φ) (fwdHull (drvC (Z n p.1) (τ p)) (τ p)) := by
      have h := hGsub _ hp.1
      have e : (S p).2 n = τ p := by
        show min (c (min n n) p.1) r = min (c n p.1) r
        rw [min_self]
      rw [e] at h
      have e' : drvC (S p).1 (τ p) = drvC (Z n p.1) (τ p) := drvC_capC (hτ0r p.1) _
      rwa [e'] at h
    exact ⟨⟨h1, h2, h3, h4⟩, hzK, fun w hw => ⟨φ.tsupport_subset hw, disjoint_left.1 hd hw⟩⟩
  have hAsub : A ⊆ {p | Disjoint (tsupport φ)
      (fwdHull (fun r : ℝ => W r.toNNReal p.1) (τ p))} := by
    intro p hp
    obtain ⟨⟨h1, h2, h3, _⟩, _, hsub⟩ := hgoodA p hp
    have hK := fwdHull_limPath_eq h1 h2 (J := n) (r := τ p) (hτ0c p.1)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hτ0c p.1)) (h3 n))
    show Disjoint (tsupport φ) (fwdHull (fun s : ℝ => (limPath Z s.toNNReal p.1).1) (τ p))
    rw [hK]
    exact disjoint_left.2 fun w hw => (hsub hw).2
  have hAS : A =ᵐ[μ] S ⁻¹' G := by
    refine eventuallyEqSet_iff.2 ?_
    have : ∀ᵐ p ∂μ, p ∉ N := by
      rw [ae_iff]
      simpa using hN0
    filter_upwards [this] with p hp
    exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩
  obtain ⟨ι, hι, U, s, hs, hsafe, hexh, hsamp⟩ := hC.sampled
  have hfam := setIntegral_cexp_eq_cfAt_of_family_s hC.facts hκ Prod.snd
    (fun ψ => measurable_distOn_iff.1 measurable_snd ψ) U s hs hsafe hsamp hexh φ hτs
    (hpull (hlt.mono fun y h =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hτ0c y)) (h n))) hAm hAsub
  rw [← setIntegral_congr_set hAS, hfam, ← setIntegral_congr_set hAS]
  refine setIntegral_congr_fun (hτs.measurableSpace_le _ hAm) fun p hp => ?_
  obtain ⟨⟨h1, h2, _, _⟩, hzK, hsub⟩ := hgoodA p hp
  refine (cfAt_qU (κ := κ) (α := α) (β := β) (θ := 1) (ρL := ρL) (ρR := ρR) (z := z) h1 h2
    (J := n) (r := τ p) (hτ0c p.1) hzK hsub).trans ?_
  refine canonVal_congr (fun v hv => ?_) _
  rw [capC_apply, min_eq_left (hv.trans (hτ0r p.1))]

end IGBlueprint.PrintedIV.R4A
