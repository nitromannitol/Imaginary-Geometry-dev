import IGBlueprint.Lib.PrintedR4AGoWindow
import IGBlueprint.Lib.N2_3Restrict

/-!
# The transfer for the field seen on a part of the half-plane

As `window_transfer`, but only the field on an open set `O` is compared, so the neighbourhoods of the
hull need to have small area only inside `O`. This allows hulls with pockets away from `O`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

/-- **The transfer for the field seen on an open set `O`.** The area of the neighbourhoods of the
hull is only asked inside `O`, on a set `D` of drive states. -/
theorem window_transfer_on {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} (hz : 0 < z.im)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {h : Ω → DistOn upperHalfPlaneOpens} {h' : Ω' → DistOn upperHalfPlaneOpens}
    (hhm : ∀ φ, Measurable fun o => h o φ) (hh'm : Measurable h')
    {O : TopologicalSpace.Opens ℂ} (hO : O ≤ upperHalfPlaneOpens)
    {D : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))} (hD : MeasurableSet D)
    {u0 q0 K : ℂ → ℝ} (hu0 : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (hq0 : ContinuousOn q0 H)
    (hX' : IsZBGFFProcess upperHalfPlaneOpens (fun φ p => h' p φ - ∫ y, q0 y * φ y) μ)
    (hmK : ContinuousOn (fun y => mirrorPart α β z y - K y) H)
    (n : ℕ) {Z : Ω' → C(ℝ≥0, DState nL nR)} {c : ℕ → Ω' → ℝ≥0}
    {Y : Ω → C(ℝ≥0, DState nL nR)} {σ : ℕ → Ω → ℝ≥0} (mZ : Measurable Z)
    (mc : ∀ k, Measurable (c k)) (mY : Measurable Y) (mσ : ∀ k, Measurable (σ k))
    (hac : μ.map (fun p => (Z p, fun k => c (min k n) p))
      ≪ P.map (fun o => (Y o, fun k => σ (min k n) o)))
    (hvol : ∀ᵐ o ∂P, (Y o, fun k => σ (min k n) o) ∈ D →
      ∀ V : Set ℂ, IsCompact V → V ⊆ (O : Set ℂ) → Tendsto (fun m : ℕ => (m + 1) * volume.real
      (V ∩ cthickening (5 * (2 ^ m)⁻¹) (fwdHull (drvC (Y o) (σ n o)) (σ n o)))) atTop (𝓝 0))
    (h0Z : ∀ᵐ p ∂μ, (Z p 0).1 = 0) (h0Y : ∀ᵐ o ∂P, (Y o 0).1 = 0)
    (hk1 : ∀ (φ : TestOn upperHalfPlaneOpens) (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
      MeasurableSet G → (∀ s ∈ G, Disjoint (tsupport φ) (stHull n s)) →
      ∫ p in (fun p => (Z p, fun k => c (min k n) p)) ⁻¹' G, cexp (I * (h' p φ : ℂ)) ∂μ
        = ∫ p in (fun p => (Z p, fun k => c (min k n) p)) ⁻¹' G,
            canonVal κ α β 1 ρL ρR z φ (Z p, c n p) ∂μ)
    {C : Set ℂ} (hC : IsClosed C)
    (hk2 : ∀ (φ : TestOn upperHalfPlaneOpens) (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
      MeasurableSet G →
      (∀ s ∈ G, Disjoint (tsupport φ) (stHull n s) ∧ stHull n s ⊆ C ∧ z ∈ H \ stHull n s) →
      ∫ o in (fun o => (Y o, fun k => σ (min k n) o)) ⁻¹' G,
          cexp (I * ((h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y : ℝ) : ℂ)) ∂Q
        = ∫ o in (fun o => (Y o, fun k => σ (min k n) o)) ⁻¹' G,
            canonVal κ α β 1 ρL ρR z φ (Y o, σ n o) ∂Q)
    {A : Set (DistOn O × (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)))}
    (hA : MeasurableSet A)
    (hQA : ∀ᵐ o ∂Q, (Y o, fun k => σ (min k n) o) ∈ D →
      stHull n (Y o, fun k => σ (min k n) o) ⊆ C →
      z ∉ stHull n (Y o, fun k => σ (min k n) o) →
      (restrictField O (h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y)),
        (Y o, fun k => σ (min k n) o)) ∈ A) :
    ∀ᵐ p ∂μ, (Z p, fun k => c (min k n) p) ∈ D →
      stHull n (Z p, fun k => c (min k n) p) ⊆ C →
      z ∉ stHull n (Z p, fun k => c (min k n) p) → (restrictField O (h' p), (Z p, fun k => c (min k n) p)) ∈ A := by
  set S1 : Ω' → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun p => (Z p, fun k => c (min k n) p) with hS1d
  set S2 : Ω → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun o => (Y o, fun k => σ (min k n) o) with hS2d
  have hS1 : Measurable S1 := mZ.prodMk (measurable_pi_iff.2 fun k => mc _)
  have hS2 : Measurable S2 := mY.prodMk (measurable_pi_iff.2 fun k => mσ _)
  have e1n : ∀ p, (S1 p).2 n = c n p := fun p => by simp [hS1d]
  have e2n : ∀ o, (S2 o).2 n = σ n o := fun o => by simp [hS2d]
  set E : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) :=
    {s | (s.1 0).1 = 0 ∧ stHull n s ⊆ C ∧ z ∉ stHull n s ∧ s ∈ D} with hEd
  have hzm : MeasurableSet
      {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | z ∉ stHull n s} := by
    have := measurableSet_disjoint_stHull (nL := nL) (nR := nR) (K := {z}) isCompact_singleton n
    simpa only [Set.disjoint_singleton_left] using this
  have hEm : MeasurableSet E := by
    refine MeasurableSet.inter ?_ ((measurableSet_stHull_subset hC n).inter (hzm.inter hD))
    exact measurableSet_eq_fun (measurable_fst.comp
      ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_fst))
      measurable_const
  suffices hmain : ∀ᵐ p ∂μ, S1 p ∈ E → (restrictField O (h' p), S1 p) ∈ A by
    filter_upwards [hmain, h0Z] with p hp h0 hd h1 h2 using hp ⟨h0, h1, h2, hd⟩
  by_cases hμE : μ (S1 ⁻¹' E) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμE] with p hp h using absurd h hp
  have hPE : P (S2 ⁻¹' E) ≠ 0 := by
    intro h0
    refine hμE ?_
    have h1 : P.map S2 E = 0 := by rw [Measure.map_apply hS2 hEm]; exact h0
    have h2 := hac h1
    rwa [Measure.map_apply hS1 hEm] at h2
  have hQE : Q (S2 ⁻¹' E) ≠ 0 := fun h0 => hPE (hPQ h0)
  set μ1 := μ[|S1 ⁻¹' E] with hμ1
  set μ2 := Q[|S2 ⁻¹' E] with hμ2
  have : IsProbabilityMeasure μ1 := cond_isProbabilityMeasure hμE
  have : IsProbabilityMeasure μ2 := cond_isProbabilityMeasure hQE
  have hμ1ac : μ1 ≪ μ := cond_absolutelyContinuous
  have hμ2ac : μ2 ≪ Q := cond_absolutelyContinuous
  set h2 : Ω → DistOn upperHalfPlaneOpens := fun o =>
    h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y) with hh2d
  have h2app : ∀ o (φ : TestOn upperHalfPlaneOpens),
      h2 o φ = h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y := by
    intro o φ
    change h o φ + smoothDist upperHalfPlaneOpens _ φ = _
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply (B := upperHalfPlaneOpens) hmK]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))
  set ex : TestOn O → TestOn upperHalfPlaneOpens := fun ψ => asTest upperHalfPlaneOpens ψ with hex
  have hexv : ∀ ψ : TestOn O, ⇑(ex ψ) = ⇑ψ := by
    intro ψ
    funext y
    simp only [hex, IGBlueprint.Lib.N2_3R.asTest_eq hO]
    simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, hO]
  have hres : ∀ (T : DistOn upperHalfPlaneOpens) (ψ : TestOn O),
      restrictField O T ψ = T (ex ψ) := fun T ψ =>
    IGBlueprint.Lib.N2_3R.restrictField_apply hO T ψ
  set Kv : TestOn O → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) → ℂ := fun ψ s =>
    if ‖canonVal κ α β 1 ρL ρR z (ex ψ) (s.1, s.2 n)‖ ≤ 1
    then canonVal κ α β 1 ρL ρR z (ex ψ) (s.1, s.2 n) else 0 with hKv
  have hcm : ∀ ψ : TestOn O,
      Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
        canonVal κ α β 1 ρL ρR z (ex ψ) (s.1, s.2 n) := fun ψ =>
    measurable_canonVal measurable_fst ((measurable_pi_apply n).comp measurable_snd)
      (ex ψ).continuous.measurable
  have hzH : z ∈ H := hz
  have hbound : ∀ (ψ : TestOn O) s, s ∈ E → Disjoint (tsupport ψ) (stHull n s) →
      Kv ψ s = canonVal κ α β 1 ρL ρR z (ex ψ) (s.1, s.2 n) := by
    intro ψ s hs hd
    refine if_pos (norm_canonVal_le hs.1 ⟨hzH, hs.2.2.1⟩ fun y hy => ?_)
    rw [hexv] at hy
    exact ⟨hO (ψ.tsupport_subset hy), Set.disjoint_left.1 hd hy⟩
  have key : μ1.map (fun p => (restrictField O (h' p), S1 p))
      ≪ μ2.map (fun o => (restrictField O (h2 o), S2 o)) := by
    refine map_pair_absolutelyContinuous_of_kernel (U := O)
      (h1 := fun p => restrictField O (h' p)) (h2 := fun o => restrictField O (h2 o))
      (S1 := S1) (S2 := S2) (Good := fun ψ s => Disjoint (tsupport ψ) (stHull n s)) (K := Kv)
      (fun ψ => by simp only [hres]; exact (measurable_distOn_iff.1 hh'm) (ex ψ))
      (fun ψ => by simp only [hres, h2app]; exact (hhm (ex ψ)).add_const _) hS1 hS2 ?_
      (fun ψ => Measurable.ite (measurableSet_le (hcm ψ).norm measurable_const) (hcm ψ)
        measurable_const)
      (fun ψ s => ?_) (fun ψ G hG hGood => ?_) (fun ψ G hG hGood => ?_) (fun φ => ?_)
    · refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
      rw [Measure.map_apply hS2 hB, hμ2, cond_apply (hS2 hEm), mul_eq_zero] at h0
      have h1 : Q (S2 ⁻¹' E ∩ S2 ⁻¹' B) = 0 :=
        h0.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      have h3 : P.map S2 (E ∩ B) = 0 := by
        rw [Measure.map_apply hS2 (hEm.inter hB)]
        exact hPQ h1
      have h4 := hac h3
      rw [Measure.map_apply hS1 (hEm.inter hB)] at h4
      rw [Measure.map_apply hS1 hB, hμ1, cond_apply (hS1 hEm), ← preimage_inter, h4, mul_zero]
    · simp only [hKv]
      split_ifs with h1
      · exact h1
      · simp
    · refine setIntegral_cond_preimage_congr hS1 hG ?_
      simp only [hres]
      rw [hk1 (ex ψ) (G ∩ E) (hG.inter hEm) fun s hs => by rw [hexv]; exact hGood s hs.1]
      refine setIntegral_congr_fun (hS1 (hG.inter hEm)) fun p hp => ?_
      rw [hbound ψ (S1 p) hp.2 (hGood _ hp.1), e1n]
    · refine setIntegral_cond_preimage_congr hS2 hG ?_
      simp only [hres, h2app]
      rw [hk2 (ex ψ) (G ∩ E) (hG.inter hEm) fun s hs =>
        ⟨by rw [hexv]; exact hGood s hs.1, hs.2.2.1, hzH, hs.2.2.2.1⟩]
      refine setIntegral_congr_fun (hS2 (hG.inter hEm)) fun o ho => ?_
      rw [hbound ψ (S2 o) ho.2 (hGood _ ho.1), e2n]
    · have hsupp : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
      obtain ⟨δ, hδ, hδO⟩ :=
        hsupp.exists_cthickening_subset_open O.isOpen (φ.tsupport_subset)
      set V := cthickening δ (tsupport φ) with hVd
      have hV : IsCompact V := hsupp.cthickening
      obtain ⟨R, hR⟩ := hsupp.isBounded.exists_norm_le
      obtain ⟨N, hN⟩ := exists_nat_ge R
      have hN' : ∀ x ∈ tsupport φ, ‖x‖ ≤ N := fun x hx => (hR x hx).trans hN
      set φ' := ex φ with hφ'
      have hφv : (⇑φ' : ℂ → ℝ) = ⇑φ := hexv φ
      have hcut : ∀ (m : ℕ) (F : Finset (ℤ × ℤ)), ex (cutOn φ m F) = cutOn φ' m F := by
        intro m F
        refine DFunLike.coe_injective ?_
        rw [hexv]
        funext y
        simp [cutOn_apply, hφv]
      refine ⟨fun m s => cutOn φ m (goodCells (stHull n) φ m N s), fun m => ?_, fun m ψ => ?_,
        fun m s => disjoint_tsupport_cutOn_good (stHull n) φ m N s, ?_, ?_⟩
      · exact (countable_range fun F : Finset (ℤ × ℤ) => cutOn φ m F).mono
          (range_subset_iff.2 fun s => mem_range_self _)
      · have e : (fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
              cutOn φ m (goodCells (stHull n) φ m N s)) ⁻¹' {ψ}
            = ⋃ F ∈ {F : Finset (ℤ × ℤ) | cutOn φ m F = ψ},
                {s | goodCells (stHull n) φ m N s = F} := by
          ext s
          simp
        rw [e]
        exact MeasurableSet.biUnion (to_countable _) fun F _ =>
          by
          have := measurableSet_goodCells_stHull (nL := nL) (nR := nR) n φ' m N F
          simpa only [hφv] using this
      · have hT := measurableSet_thin_stHull (nL := nL) (nR := nR) hV.measurableSet n
        have h1 : ∀ᵐ s ∂P.map S2, s ∈ {s | s ∈ D → Tendsto (fun m : ℕ => (m + 1) * volume.real
            (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)} := by
          have hT' : MeasurableSet {s | s ∈ D → Tendsto (fun m : ℕ => (m + 1) * volume.real
              (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)} := by
            have e : {s | s ∈ D → Tendsto (fun m : ℕ => (m + 1) * volume.real
                (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)}
              = Dᶜ ∪ {s | Tendsto (fun m : ℕ => (m + 1) * volume.real
                (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n s))) atTop (𝓝 0)} := by
              ext s
              simp only [mem_setOf_eq, mem_union, mem_compl_iff]
              exact imp_iff_not_or
            rw [e]
            exact hD.compl.union hT
          refine (ae_map_iff hS2.aemeasurable hT').2 ?_
          filter_upwards [hvol] with o ho
          intro hd
          have := ho hd V hV hδO
          simpa only [stHull, e2n] using this
        have h3 := ae_of_ae_map hS1.aemeasurable (hac.ae_le h1)
        have h4 : ∀ᵐ p ∂μ1, p ∈ S1 ⁻¹' E := ae_cond_mem (hS1 hEm)
        have h5 : ∀ᵐ p ∂μ1, Tendsto (fun m : ℕ => (m + 1) * volume.real
              (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n (S1 p)))) atTop (𝓝 0) →
            Tendsto (fun m => h' p (cutOn φ' m (goodCells (stHull n) φ' m N (S1 p)))) atTop
              (𝓝 (h' p φ')) := by
          refine hμ1ac.ae_le ?_
          have hN'' : ∀ x ∈ tsupport φ', ‖x‖ ≤ N := by rw [hφv]; exact hN'
          filter_upwards [ae_tendsto_apply_cutOn hq0 hX' φ' hN'' hV hδ (by rw [hφv])] with p hc
          intro hthin
          exact hc (stHull n (S1 p)) hthin
        have h6 : ∀ᵐ p ∂μ1, S1 p ∈ D → Tendsto (fun m : ℕ => (m + 1) * volume.real
            (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n (S1 p)))) atTop (𝓝 0) := hμ1ac.ae_le h3
        filter_upwards [h4, h5, h6] with p hp hc hth
        simp only [hres, hcut]
        have := hc (hth hp.2.2.2)
        simpa only [hφv] using this
      · have hu : ContinuousOn (fun y => u0 y + (mirrorPart α β z y - K y)) H := hu0.add hmK
        have hX2 : IsZBGFFProcess upperHalfPlaneOpens
            (fun ψ o => h2 o ψ - ∫ y, (u0 y + (mirrorPart α β z y - K y)) * ψ y) P := by
          convert hX using 1
          funext ψ o
          have i1 : Integrable fun x => u0 x * ψ x := by
            simpa only [mul_comm] using
              SupercriticalConformalCovariance.GM24.integrable_test_mul
                (B := upperHalfPlaneOpens) hu0 ψ
          have i2 : Integrable fun x => (mirrorPart α β z x - K x) * ψ x := by
            simpa only [mul_comm] using
              SupercriticalConformalCovariance.GM24.integrable_test_mul
                (B := upperHalfPlaneOpens) hmK ψ
          have e : ∫ y, (u0 y + (mirrorPart α β z y - K y)) * ψ y
              = (∫ y, u0 y * ψ y) + ∫ y, (mirrorPart α β z y - K y) * ψ y := by
            rw [← integral_add i1 i2]
            exact integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)
          rw [h2app, e]
          ring
        have h4 : ∀ᵐ o ∂μ2, o ∈ S2 ⁻¹' E := ae_cond_mem (hS2 hEm)
        have h5 : ∀ᵐ o ∂μ2, (V ∩ V = V) ∧ (Tendsto (fun m : ℕ => (m + 1) * volume.real
              (V ∩ cthickening (5 * (2 ^ m)⁻¹) (stHull n (S2 o)))) atTop (𝓝 0) →
            Tendsto (fun m => h2 o (cutOn φ' m (goodCells (stHull n) φ' m N (S2 o)))) atTop
              (𝓝 (h2 o φ'))) := by
          refine (hμ2ac.trans hQP).ae_le ?_
          have hN'' : ∀ x ∈ tsupport φ', ‖x‖ ≤ N := by rw [hφv]; exact hN'
          filter_upwards [ae_tendsto_apply_cutOn hu hX2 φ' hN'' hV hδ (by rw [hφv])] with o hc
          exact ⟨inter_self _, fun hthin => hc (stHull n (S2 o)) hthin⟩
        have h6 : ∀ᵐ o ∂μ2, S2 o ∈ D →
            ∀ V : Set ℂ, IsCompact V → V ⊆ (O : Set ℂ) → Tendsto (fun m : ℕ => (m + 1) * volume.real
              (V ∩ cthickening (5 * (2 ^ m)⁻¹) (fwdHull (drvC (Y o) (σ n o)) (σ n o)))) atTop
              (𝓝 0) := by
          refine (hμ2ac.trans hQP).ae_le ?_
          filter_upwards [hvol] with o ho using by simpa only [hS2d] using ho
        filter_upwards [h4, h5, h6] with o hp hc hth
        simp only [hres, hcut]
        have h7 := hth hp.2.2.2 V hV hδO
        have := hc.2 (by simpa only [stHull, e2n] using h7)
        simpa only [hφv] using this
  have h2ac : ∀ᵐ o ∂μ2, (restrictField O (h2 o), S2 o) ∈ A := by
    have h3 : ∀ᵐ o ∂μ2, o ∈ S2 ⁻¹' E := ae_cond_mem (hS2 hEm)
    filter_upwards [h3, hμ2ac.ae_le hQA] with o ho h4 using h4 ho.2.2.2 ho.2.1 ho.2.2.1
  have hm2 : Measurable fun o => (restrictField O (h2 o), S2 o) :=
    (measurable_distOn_iff.2 fun ψ => by
      simp only [hres, h2app]; exact (hhm _).add_const _).prodMk hS2
  have hm1 : Measurable fun p => (restrictField O (h' p), S1 p) :=
    ((IGBlueprint.Lib.N2_3R.measurable_restrictField hO).comp hh'm).prodMk hS1
  have h5 : ∀ᵐ x ∂μ2.map (fun o => (restrictField O (h2 o), S2 o)), x ∈ A :=
    (ae_map_iff hm2.aemeasurable hA).2 h2ac
  have h6 : ∀ᵐ p ∂μ1, (restrictField O (h' p), S1 p) ∈ A :=
    ae_of_ae_map hm1.aemeasurable (key.ae_le h5)
  rw [hμ1, ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_restrict_iff' (hS1 hEm)] at h6
  exact h6

end IGBlueprint.PrintedIV.R4A
