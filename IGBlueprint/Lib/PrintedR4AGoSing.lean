import IGBlueprint.Lib.PrintedR4ACondLaw

/-!
# The singular field at the localising times

The joint law of the field and the drive stopped at the `n`-th localising time of the limit
drive. The localising times need not be stopping times of the driving filtration, but they are
stopping times of the filtration of the limit drive and its times, and the stopped drive together
with the earlier times is known there.
-/

set_option autoImplicit false

open scoped Classical NNReal ENNReal ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling InteractingSLE.StoppedPath
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets

variable {nL nR : ℕ} {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {z : ℂ} {a : ℝ≥0} {u₀ : ℂ → ℝ}
  {Q : Measure (SkelObs (DState nL nR))}
  {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0}
  {μ : Measure (SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens)}

/-- **The characteristic function of the singular field on events of the stopped drive.** -/
theorem setIntegral_canonVal_of_stopped (hZ : ∀ n, Measurable (Z n))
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
    (n : ℕ) (φ : TestOn upperHalfPlaneOpens)
    (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))) (hG : MeasurableSet G)
    (hGsub : ∀ s ∈ G, Disjoint (tsupport φ) (fwdHull (drvC s.1 (s.2 n)) (s.2 n))) :
    ∫ p in (fun p => (Z n p.1, fun k => c (min k n) p.1)) ⁻¹' G,
        Complex.exp (Complex.I * (p.2 φ : ℂ)) ∂μ
      = ∫ p in (fun p => (Z n p.1, fun k => c (min k n) p.1)) ⁻¹' G,
          canonVal κ α β 1 ρL ρR z φ (Z n p.1, c n p.1) ∂μ := by
  have hμ := hC.prob
  have hfst := hC.fst
  set W : ℝ≥0 → SkelObs (DState nL nR) → ℝ := fun t y => (limPath Z t y).1 with hW
  set 𝓠 := usualAugmentation (qG hZ hc) Q with h𝓠
  have hst : ∀ k, IsStoppingTime 𝓠 fun y => (c k y : WithTop ℝ≥0) := fun k t =>
    le_usualAugmentation (qG hZ hc) Q t _ (isST_c hZ hc k t)
  have hE : ExitData Q (qG hZ hc) W (fun i t y => (limPath Z t y).2.1 i)
      (fun i t y => (limPath Z t y).2.2 i) (limLife c) vL₀ vR₀ a (c n) :=
    ⟨hst n, hlt.mono fun y h => h n, hstartL, hstartR, hgauge⟩
  -- the stopped drive and the earlier times, known at the `n`-th time
  set gQ : SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun y =>
    (stPath hD hE (c n) y, fun k => Min.min (c (min k n) y) (c n y)) with hgQ
  have hgQm : Measurable[(hst n).measurableSpace] gQ := by
    refine Measurable.prodMk (measurable_stPath hD hE (hst n)) ?_
    refine @measurable_pi_lambda _ _ _ (hst n).measurableSpace _ _ fun k => ?_
    have h1 := ((hst (min k n)).min (hst n)).measurable
    have h2 : Measurable[(hst n).measurableSpace]
        fun y => Min.min (c (min k n) y : WithTop ℝ≥0) (c n y : WithTop ℝ≥0) :=
      h1.mono (IsStoppingTime.measurableSpace_mono _ _ fun y => min_le_right _ _) le_rfl
    have h3 := WithTop.measurable_untopA.comp h2
    have e : (fun y => Min.min (c (min k n) y) (c n y))
        = WithTop.untopA ∘ fun y => Min.min (c (min k n) y : WithTop ℝ≥0) (c n y) := by
      funext y
      simp only [Function.comp, ← WithTop.coe_min]
      rfl
    rw [e]
    exact h3
  have hgae : ∀ᵐ y ∂Q, gQ y = (Z n y, fun k => c (min k n) y) := by
    filter_upwards [hcons, hlt, goodSet_ae hD hE] with y hy hy2 hgood
    refine Prod.ext (ContinuousMap.ext fun u => ?_) (funext fun k => ?_)
    swap
    · exact min_eq_left (hy.1 (min_le_right k n))
    have hstop : ∀ t, Z n y t = Z n y (min t (c n y)) := fun t => hy.2 n n le_rfl t
    have hK : ∀ t, Z n y t = killedState W (fun i t y => (limPath Z t y).2.1 i)
        (fun i t y => (limPath Z t y).2.2 i) (limLife c) (min t (c n y)) y := by
      intro t
      have hle : min t (c n y) ≤ c n y := min_le_right _ _
      have hl : ((min t (c n y) : ℝ≥0) : ℝ≥0∞) < limLife c y :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) (hy2 n)
      rw [hstop t, killedState, ite_eq_left hl]
      simp only [hW, limPath_eq hy hle]
    have heq : ∀ v ≤ c n y, stPath hD hE (c n) y v = Z n y v := fun v hv =>
      stPath_eq (Y := Z n) hD hE hgood hK le_rfl hv
    have hmin : stPath hD hE (c n) y u = stPath hD hE (c n) y (min u (c n y)) := by
      show stS _ _ _ _ _ (min u (c n y)) y = stS _ _ _ _ _ (min (min u (c n y)) (c n y)) y
      rw [min_assoc, min_self]
    show stPath hD hE (c n) y u = Z n y u
    rw [hmin, heq _ (min_le_right _ _), ← hstop u]
  -- on the product
  set τ : SkelObs (DState nL nR) × DistOn upperHalfPlaneOpens → ℝ≥0 := fun p => c n p.1 with hτ
  have hτs : IsStoppingTime (usualAugmentation (filtrationFst (qG hZ hc) (DistOn
      upperHalfPlaneOpens)) μ) fun p => (τ p : WithTop ℝ≥0) := isStoppingTime_fst hfst (hst n)
  have hfstm : ∀ B, MeasurableSet[(hst n).measurableSpace] B →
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
      C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun p => (Z n p.1, fun k => c (min k n) p.1) with hS
  have hSm : Measurable S :=
    ((hZ n).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun k => (hc _).comp measurable_fst)
  have hpull : ∀ {p : SkelObs (DState nL nR) → Prop}, (∀ᵐ y ∂Q, p y) → ∀ᵐ q ∂μ, p q.1 := by
    intro p h
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hSG : MeasurableSet[hτs.measurableSpace] (S ⁻¹' G) := by
    refine measurableSet_stopped_of_ae_eq (E' := Prod.fst ⁻¹' (gQ ⁻¹' G)) hτs (hSm hG)
      (hfstm _ (hgQm hG)) (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hpull hgae] with p hp
    show (Z n p.1, fun k => c (min k n) p.1) ∈ G ↔ gQ p.1 ∈ G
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
    have hK := fwdHull_limPath_eq h1 h2 (J := n) (r := τ p) le_rfl (h3 n)
    have hzK := h4 (τ p) (h3 n)
    rw [hK] at hzK
    have hd : Disjoint (tsupport φ) (fwdHull (drvC (Z n p.1) (τ p)) (τ p)) := by
      have := hGsub _ hp.1
      simpa only [hS, min_self] using this
    exact ⟨⟨h1, h2, h3, h4⟩, hzK, fun w hw => ⟨φ.tsupport_subset hw, disjoint_left.1 hd hw⟩⟩
  have hAsub : A ⊆ {p | Disjoint (tsupport φ)
      (fwdHull (fun r : ℝ => W r.toNNReal p.1) (τ p))} := by
    intro p hp
    obtain ⟨⟨h1, h2, h3, _⟩, _, hsub⟩ := hgoodA p hp
    have hK := fwdHull_limPath_eq h1 h2 (J := n) (r := τ p) le_rfl (h3 n)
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
    (hpull (hlt.mono fun y h => h n)) hAm hAsub
  rw [← setIntegral_congr_set hAS, hfam, ← setIntegral_congr_set hAS]
  refine setIntegral_congr_fun (hτs.measurableSpace_le _ hAm) fun p hp => ?_
  obtain ⟨⟨h1, h2, _, _⟩, hzK, hsub⟩ := hgoodA p hp
  exact cfAt_qU (κ := κ) (α := α) (β := β) (θ := 1) (ρL := ρL) (ρR := ρR) (z := z) h1 h2
    (J := n) (r := τ p) le_rfl hzK hsub

end IGBlueprint.PrintedIV.R4A
