import IGBlueprint.Lib.N44_2FinGlo
import IGBlueprint.Lib.N29_8FinCoup

/-!
# Node 44.2, step `EdgeStep`: characters and projections in the capacity clock

`Law.law_st`, `Law.prj_st`: the characters of the field and the projection identities at every stopping time of the clock.
`Law.dyadic`: the characters at dyadic capacities are the characters of the coupling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Restart.DomainMarkov
open InteractingSLE.LocalSets (lapTest)
open LQGMetric.MarkovZB (zsSub)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open IGBlueprint.Lib.N29_8Fin (chr chr_right surv_right comp_right chr_le norm_cis cis_eq bR trip_meas chr_cf mean_uniq)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {q b : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ}

/-- **The projection identities at the observed times.** -/
def Prj (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (f : Ω → HField) : Prop :=
  ∀ i (V : Window) (_ : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest) D, MeasurableSet[𝒢 i] D →
    (∀ ω ∈ D, ω ∈ B i ∧ (V : Set ℂ) ⊆ (X ω).exterior (τ i ω)) →
    ∫ ω in D, cis (f ω (lapTest V g + Ξ)) ∂P = projFactor V g Ξ * ∫ ω in D, cis (f ω Ξ) ∂P

theorem lab_null (h : Lab P 𝒢 B τ X) : nullAugmented (labF h) P = labF h := by
  refine le_antisymm (fun u => ?_) (le_nullAugmented _ P)
  rw [nullAugmented_apply]
  exact sup_le le_rfl (MeasurableSpace.generateFrom_le fun s hs => h.seen_null hs.1 hs.2 (h.const u))

theorem cisf_ae [IsProbabilityMeasure P] (h : Law P 𝒢 B τ X q w b f W) (φ : HTest) : AEStronglyMeasurable (fun ω => cis (f ω φ)) P := by
  have := cis_meas (h.two φ).1 (P := P) 1
  simpa using this

section
variable (h : Law P 𝒢 B τ X q w b f W) (hw : w.legal) (hG : Glob P (labF h.lab) X q w b G Wb) (hWc : ∀ ω ∈ G, Continuous (Wb ω))
  (hWe : ∀ ω ∈ G, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω)
include h hG hWc

include hw hWe in
/-- **The characters at a stopping time of the clock.** -/
theorem Law.law_st [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (hF : F = labF h.lab) {T : Ω → ℝ≥0} (hT : ST F T) {S : Set Ω}
    (hS : MeasurableSet[hT.measurableSpace] S) (φ : HTest) (hs : ∀ ω ∈ S, ω ∈ G ∧ (X ω).survives φ (T ω)) :
    ∫ ω in S, cis (f ω φ) ∂P = ∫ ω in S, chr (X ω) q w b (Wb ω) φ (T ω) ∂P := by
  subst hF
  have hchr : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → (X ω).survives φ (τ i ω) →
      condExp (𝒢 i) P (fun ω => cis (f ω φ)) ω = chr (X ω) q w b (Wb ω) φ (τ i ω) := fun i => by
    filter_upwards [h.law i φ, hG.core.ae] with ω h1 hω h2 h3
    rw [h1 h2 h3]; unfold chr Fm; rw [hWe ω hω i h2]
  have hA := fun i => h.lab.surv i φ.hasCompactSupport.isCompact
  refine h.lab.pass (stp_st h.lab hT) (lab_st h.lab hT hS) (A := fun ω t => (X ω).survives φ t) (R := fun ω => chr (X ω) q w b (Wb ω) φ)
    (K := 1) hA (cisf_ae h φ) (fun ω => (norm_cis _).le) (fun i => ?_) (fun ω s hs => chr_le (h.lab.val ω) _ hs)
    (fun ω hω => surv_right (hG.drv (hs ω hω).1 hWc _) (hs ω hω).2) (fun ω hω => chr_right (hG.drv (hs ω hω).1 hWc _) hw (hs ω hω).2) fun i D hD hDs => ?_
  · refine ⟨_, (stronglyMeasurable_condExp (m := 𝒢 i) (μ := P) (f := fun ω => cis (f ω φ))).mono (h.lab.le i), ?_⟩
    exact (ae_restrict_iff' (h.lab.le i _ (hA i))).2 ((hchr i).mono fun ω h1 h2 => (h1 h2.1 h2.2).symm)
  · rw [← setIntegral_condExp (h.lab.le i) (Integrable.of_bound (cisf_ae h φ) 1 (ae_of_all _ fun ω => (norm_cis _).le)) hD]
    exact setIntegral_congr_ae (h.lab.le i _ hD) ((hchr i).mono fun ω h1 h2 => h1 (hDs h2).1 (hDs h2).2)

/-- **The projection identity at a stopping time of the clock.** -/
theorem Law.prj_st [IsProbabilityMeasure P] (hp : Prj P 𝒢 B τ X f) {F : Filtration ℝ≥0 mΩ} (hF : F = labF h.lab) {T : Ω → ℝ≥0} (hT : ST F T)
    {S : Set Ω} (hS : MeasurableSet[hT.measurableSpace] S) {V : Window} {K : Set ℂ} (hK : IsCompact K) (hVK : (V : Set ℂ) ⊆ K) (hKH : K ⊆ H)
    (g : zsSub (V : Set ℂ)) (Ξ : HTest) (hs : ∀ ω ∈ S, ω ∈ G ∧ K ⊆ (X ω).exterior (T ω)) :
    ∫ ω in S, cis (f ω (lapTest V g + Ξ)) ∂P = projFactor V g Ξ * ∫ ω in S, cis (f ω Ξ) ∂P := by
  subst hF
  set c := projFactor V g Ξ with hc
  have hY : ∀ φ : HTest, Integrable (fun ω => cis (f ω φ)) P := fun φ =>
    Integrable.of_bound (cisf_ae h φ) 1 (ae_of_all _ fun ω => (norm_cis _).le)
  set Y : Ω → ℂ := fun ω => cis (f ω (lapTest V g + Ξ)) - c * cis (f ω Ξ) with hYd
  have hYi : Integrable Y P := (hY _).sub ((hY _).const_mul c)
  have key : ∫ ω in S, Y ω ∂P = ∫ ω in S, (0 : ℂ) ∂P := by
    refine h.lab.pass (stp_st h.lab hT) (lab_st h.lab hT hS) (A := fun ω s => K ⊆ (X ω).exterior s)
      (R := fun _ _ => 0) (K := 1 + ‖c‖) (fun t => h.lab.surv t hK) hYi.aestronglyMeasurable (fun ω => ?_)
      (fun t => aestronglyMeasurable_const) (fun ω s _ => by rw [norm_zero]; positivity) (fun ω hω => ?_)
      (fun ω _ => tendsto_const_nhds) fun t D hD hDs => ?_
    · refine (norm_sub_le _ _).trans (add_le_add (norm_cis _).le ?_)
      rw [norm_mul, norm_cis, mul_one]
    · exact comp_right (hG.drv (hs ω hω).1 hWc _) hK (hs ω hω).2
    · rw [integral_zero, hYd]
      rw [integral_sub (hY _).integrableOn ((hY _).const_mul c).integrableOn, integral_const_mul, sub_eq_zero]
      exact hp t V (hVK.trans hKH) g Ξ D hD fun ω hω => ⟨(hDs hω).1, hVK.trans (hDs hω).2⟩
  rw [integral_zero, hYd] at key
  rwa [integral_sub (hY _).integrableOn ((hY _).const_mul c).integrableOn, integral_const_mul, sub_eq_zero] at key

omit hWc in
/-- Null events are known in the clock filtration. -/
theorem null_Fc (hF : (labF h.lab).IsRightContinuous) (c : ℝ≥0) {s : Set Ω} (hs : MeasurableSet s)
    (h0 : P s = 0) : MeasurableSet[hG.Fc hF c] s := by
  have hn : ∀ s, MeasurableSet s → P s = 0 → ∀ u, MeasurableSet[labF h.lab u] s := fun s hs h0 u => h.lab.seen_null hs h0 (h.lab.const u)
  refine ((hG.core.Rh_st hF hG.ends c).measurableSet s).2 ⟨?_, fun t => ?_⟩
  · exact le_iSup (fun t => (nullAugmented (labF h.lab) P t)) 0 _ (le_nullAugmented (labF h.lab) P 0 _ (hn _ hs h0 0))
  have h1 := hG.core.Rh_st hF hG.ends c t
  refine le_nullAugmented (labF h.lab) P t _ (hn _ (hs.inter ((nullAugmented (labF h.lab) P).le t _ h1)) (measure_mono_null inter_subset_left h0) t)

/-- **The driving events are known in the clock filtration.** -/
theorem kill_le [IsProbabilityMeasure P] (hF : (labF h.lab).IsRightContinuous) (hw : w.legal)
    (hX : IsMeasurableKilledDriving (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) fun _ => ⊤) (c : ℝ≥0) :
    killedDrivingFiltration hX c ≤ hG.Fc hF c := by
  have hWa := hG.Qa hWc hw hF
  have hWcc := hG.Qc hWc hw
  have hL := stronglyAdapted_geomL hWa hWcc w.xL
  have hR := stronglyAdapted_geomR hWa hWcc w.xR
  refine MeasurableSpace.generateFrom_le ?_
  rintro E ⟨r, hr, A, hA, rfl⟩
  have h1 : Measurable[hG.Fc hF c] fun ω => (Qp X G Wb r ω, (fun i => geomL (Qp X G Wb) w.xL i r ω), fun i => geomR (Qp X G Wb) w.xR i r ω) := by
    refine Measurable.mono ?_ ((hG.Fc hF).mono hr) le_rfl
    exact trip_meas (hG.Fc hF r) (hWa r).measurable (fun i => (hL i r).measurable) fun i => (hR i r).measurable
  have h2 := h1 hA
  convert h2 using 1
  ext ω
  simp only [mem_ofPred_eq, ENNReal.coe_lt_top, true_and, mem_preimage]

/-- Avoiding the hull at capacity `c` is survival at the clock reading of `c`. -/
theorem ext_Rh {ω : Ω} (hω : ω ∈ G) (c : ℝ≥0) : (X ω).exterior (Rh X G ∅ c ω) = H \ fwdHull (fun s : ℝ => Qp X G Wb s.toNNReal ω) c := by
  have h1 := (hG.drv hω hWc (Rh X G ∅ c ω)).hullE _ le_rfl
  rw [hG.cap_Rh hω] at h1
  rw [ext_eq (h.lab.val ω)]
  show QuantumZipper.H \ Kf _ _ = _
  rw [h1]; rfl

end

section
variable (h : Law P 𝒢 B τ X q w (bR q w) f W) (hw : w.legal) (hG : Glob P (labF h.lab) X q w (bR q w) G Wb) (hWc : ∀ ω ∈ G, Continuous (Wb ω))
  (hWe : ∀ ω ∈ G, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω)
include h hG hWc hw

/-- The character of the force mean at capacity `c`. -/
theorem ch_cf {ω : Ω} (hω : ω ∈ G) (c : ℝ≥0) {ψ : HTest}
    (hd : Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => Qp X G Wb s.toNNReal ω) c)) {u : Ω → ℝ≥0 → ℂ → ℝ}
    (hu : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData q w.ρL w.ρR (fun i => geomL (Qp X G Wb) w.xL i s ω - Qp X G Wb s ω)
        (fun i => geomR (Qp X G Wb) w.xR i s ω - Qp X G Wb s ω))
      (forceJumpSet (fun i => geomL (Qp X G Wb) w.xL i s ω - Qp X G Wb s ω)
        (fun i => geomR (Qp X G Wb) w.xR i s ω - Qp X G Wb s ω)) (u ω s)) :
    chr (X ω) q w (bR q w) (Wb ω) ψ (Rh X G ∅ c ω) = cfAt q (Qp X G Wb) u ψ 1 (fun _ => c) ω := by
  set T := Rh X G ∅ c ω with hT
  have hcap : (X ω).cap T = c := hG.cap_Rh hω c
  have hQ : Qp X G Wb c ω = Wb ω T := by
    have := hG.Qp_cap hω (hG.flatW) T
    rwa [hcap] at this
  have hd1 := hG.drv hω hWc T
  have hs : (X ω).survives ψ T := by
    show tsupport ψ ⊆ (X ω).exterior T
    rw [hT, ext_Rh h hG hWc hω c]
    exact fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have hQc := hG.Qc hWc hw
  have hL : ∀ i, geomL (Qp X G Wb) w.xL i c ω = VV (X ω) w T (.inl i) := fun i => by
    rw [← hG.geomL_eq hw hWc hω, hcap]
  have hR : ∀ i, geomR (Qp X G Wb) w.xR i c ω = VV (X ω) w T (.inr i) := fun i => by
    rw [← hG.geomR_eq hw hWc hω, hcap]
  have hLW : ∀ i, geomL (Qp X G Wb) w.xL i c ω ≤ Wb ω T := fun i => by
    have h := InteractingSLE.MartChar.RealFlow.le_rightImg (Bessel.continuous_realPath (fun ω => (hQc ω).neg) ω) (-w.xL i) c.coe_nonneg
    rw [MartChar.realPath_coe] at h
    simp only [geomL]; rw [← hQ]
    simp only [Pi.neg_apply] at h
    linarith
  have hRW : ∀ i, Wb ω T ≤ geomR (Qp X G Wb) w.xR i c ω := fun i => by
    have h := InteractingSLE.MartChar.RealFlow.le_rightImg (Bessel.continuous_realPath hQc ω) (w.xR i) c.coe_nonneg
    rw [MartChar.realPath_coe] at h
    rw [← hQ]; exact h
  have hu' := hu ω c
  rw [hQ] at hu'
  have h2 := chr_cf (v := fun t => Qp X G Wb t ω) (q := q) (w := w) (ψ := ψ) hd1 hs hL hR hLW hRW hu'
  rw [hcap] at h2
  rw [h2]
  rfl

include hWe in
/-- **The dyadic characters.** -/
theorem dyadic [IsProbabilityMeasure P] {u : Ω → ℝ≥0 → ℂ → ℝ}
    (hu : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData q w.ρL w.ρR (fun i => geomL (Qp X G Wb) w.xL i s ω - Qp X G Wb s ω)
        (fun i => geomR (Qp X G Wb) w.xR i s ω - Qp X G Wb s ω))
      (forceJumpSet (fun i => geomL (Qp X G Wb) w.xL i s ω - Qp X G Wb s ω)
        (fun i => geomR (Qp X G Wb) w.xR i s ω - Qp X G Wb s ω)) (u ω s))
    (hX : IsMeasurableKilledDriving (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) fun _ => ⊤) :
    IsDyadicSampled q (Qp X G Wb) u P hX f := by
  intro ψ n k A hA hAs
  set c := dyT n k with hc
  have hF := lab_rc h.lab
  have hle : nullAugmented (killedDrivingFiltration hX) P c ≤ hG.Fc hF c := by
    rw [nullAugmented_apply]
    exact sup_le (kill_le h hG hWc hF hw hX c) (MeasurableSpace.generateFrom_le fun s hs => null_Fc h hG hF c hs.1 hs.2)
  have hA' : MeasurableSet[hG.Fc hF c] (A ∩ G) := (hle _ hA).inter (hG.GmF hF c)
  have hAm : MeasurableSet A := (nullAugmented (killedDrivingFiltration hX) P).le c _ hA
  have hGm : MeasurableSet G := (hG.Fc hF).le c _ (hG.GmF hF c)
  have hae : (A ∩ G : Set Ω) =ᵐ[P] A := by
    filter_upwards [hG.core.ae] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  have h1 := h.law_st hw hG hWc hWe (lab_null h.lab) (hG.core.Rh_st hF hG.ends c) hA' ψ fun ω hω => ⟨hω.2, by
    show tsupport ψ ⊆ (X ω).exterior _
    rw [ext_Rh h hG hWc hω.2 c]
    exact fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 (hAs hω.1).2 hz⟩⟩
  simp only [cis_eq]
  rw [h1]
  exact setIntegral_congr_fun (hAm.inter hGm) fun ω hω => ch_cf h hw hG hWc hω.2 c (hAs hω.1).2 hu

end

end IGBlueprint.Lib.N44_2Fin
