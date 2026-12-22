import IGBlueprint.Lib.N29_8FinSamp

/-!
# Node 29.8: the capacity clock of the observed path and the dyadic characters

`Fib.glob`: the observed path in its capacity clock. `Glob.dyadic`: the characters of the field at dyadic
capacities are the frozen characters of the coupling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Restart.DomainMarkov
open QuantumZipper (fwdHull fwdMap logDerivFwd)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}
  {μ : ℂ → ℝ} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ}

theorem memLp_gff [IsProbabilityMeasure P] (hh : GFF P f μ) (φ : HTest) : MemLp (fun ω => f ω φ) 2 P := by
  have h1 := (hh.2.2.gaussian.hasGaussianLaw_eval φ).memLp_two
  have h2 := h1.add (memLp_const (∫ z, μ z * φ z))
  convert h2 using 1
  funext ω; simp

section
variable (h : Fib P J I Z f q w (bR q w) W M) (hw : w.legal) (hq : 0 < q)
include h hw hq

/-- **The global capacity clock** of the observed path. -/
theorem Fib.glob [IsProbabilityMeasure P] (hh : GFF P f μ) :
    ∃ G Wb, Glob P (obsF h.obs) (pth I Z) q w (bR q w) G Wb ∧ ∀ ω ∈ G, Wb ω = W ω := by
  have hL := memLp_gff hh
  obtain ⟨G, Wb, e, hc, hf, hR⟩ := exists_core (p := 0) (n := fun _ _ => 0) (S := fun _ => univ) (W := W)
    (Mf := Mm I Z q w (bR q w) W) (b := bR q w) (F := obsF h.obs) (P := P) (X := pth I Z)
    (ae_of_all _ h.val) (fun t => obs_adapted h.obs t) hw hq
    (ae_of_all _ fun ω => ⟨dense_univ, mem_univ _, fun t _ =>
      ⟨driven_mem (h.val ω) (pth_inj h.obs ω) (h.drv ω) t, fun φ _ => by simp [Mm]⟩⟩)
    hh (h.meanProc hw hL) (Or.inl ⟨rfl, ae_of_all _ fun _ _ _ => rfl⟩)
    (Or.inr ⟨rfl, h.extCov hw hL, ae_of_all _ fun ω => ⟨pth_inj h.obs ω, h.drv ω, rfl⟩⟩)
  obtain ⟨G', hs, hG, -⟩ := exists_glob hc hf hR hw hq (obs_rc h.obs) (Or.inl ⟨rfl, ae_of_all _ fun _ _ _ => rfl⟩)
  exact ⟨G', Wb, hG, fun ω hω => funext fun t => (hR ω (hs hω)).eq t (mem_univ t)⟩

omit hq in
theorem Fib.law_atN [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (hF : F = obsF h.obs) {T : Ω → ℝ≥0}
    (hT : ST F T) {S : Set Ω} (hS : MeasurableSet[hT.measurableSpace] S) (φ : HTest)
    (hs : ∀ ω ∈ S, (pth I Z ω).survives φ (T ω)) :
    ∫ ω in S, cis (f ω φ) ∂P = ∫ ω in S, Ch I Z q w (bR q w) W φ ω (T ω) ∂P := by
  subst hF; exact h.law_at hw hT hS φ hs

omit hq hw in
theorem Fib.proj_atN [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (hF : F = obsF h.obs) {T : Ω → ℝ≥0}
    (hT : ST F T) {S : Set Ω} (hS : MeasurableSet[hT.measurableSpace] S)
    {V : Window} {K : Set ℂ} (hK : IsCompact K) (hVK : (V : Set ℂ) ⊆ K) (hKH : K ⊆ H)
    (g : LQGMetric.MarkovZB.zsSub (V : Set ℂ)) (Ξ : HTest) (hs : ∀ ω ∈ S, K ⊆ (pth I Z ω).exterior (T ω)) :
    ∫ ω in S, cis (f ω (LocalSets.lapTest V g + Ξ)) ∂P = projFactor V g Ξ * ∫ ω in S, cis (f ω Ξ) ∂P := by
  subst hF; exact h.proj_at hT hS hK hVK hKH g Ξ hs

end

/-- Null events are known in the clock filtration. -/
theorem null_Fc {F : Filtration ℝ≥0 mΩ} (hG : Glob P F (pth I Z) q w (bR q w) G Wb) (hF : F.IsRightContinuous)
    (hn : ∀ s, MeasurableSet s → P s = 0 → ∀ u, MeasurableSet[F u] s) (c : ℝ≥0) {s : Set Ω} (hs : MeasurableSet s)
    (h0 : P s = 0) : MeasurableSet[hG.Fc hF c] s := by
  refine ((hG.core.Rh_st hF hG.ends c).measurableSet s).2 ⟨?_, fun t => ?_⟩
  · exact le_iSup (fun t => (nullAugmented F P t)) 0 _ (le_nullAugmented F P 0 _ (hn _ hs h0 0))
  have h1 := hG.core.Rh_st hF hG.ends c t
  refine le_nullAugmented F P t _ (hn _ (hs.inter ((nullAugmented F P).le t _ h1)) (measure_mono_null inter_subset_left h0) t)

theorem trip_meas {Y : Type} (m : MeasurableSpace Y) {nL nR : ℕ} {a : Y → ℝ} {b : Fin nL → Y → ℝ} {c : Fin nR → Y → ℝ}
    (ha : Measurable a) (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i)) :
    Measurable fun y => (a y, (fun i => b i y), fun i => c i y) :=
  ha.prodMk ((Measurable.of_eval hb).prodMk (Measurable.of_eval hc))

variable {F : Filtration ℝ≥0 mΩ}

/-- **The driving events are known in the clock filtration.** -/
theorem kill_le [IsProbabilityMeasure P] (hG : Glob P F (pth I Z) q w (bR q w) G Wb) (hF : F.IsRightContinuous)
    (hw : w.legal) (hWc : ∀ ω ∈ G, Continuous (Wb ω))
    (hX : IsMeasurableKilledDriving (Qp (pth I Z) G Wb) (geomL (Qp (pth I Z) G Wb) w.xL)
      (geomR (Qp (pth I Z) G Wb) w.xR) fun _ => ⊤) (c : ℝ≥0) :
    killedDrivingFiltration hX c ≤ hG.Fc hF c := by
  have hWa := hG.Qa hWc hw hF
  have hWcc := hG.Qc hWc hw
  have hL := stronglyAdapted_geomL hWa hWcc w.xL
  have hR := stronglyAdapted_geomR hWa hWcc w.xR
  refine MeasurableSpace.generateFrom_le ?_
  rintro E ⟨r, hr, A, hA, rfl⟩
  have h1 : Measurable[hG.Fc hF c] fun ω => (Qp (pth I Z) G Wb r ω, (fun i => geomL (Qp (pth I Z) G Wb) w.xL i r ω),
      fun i => geomR (Qp (pth I Z) G Wb) w.xR i r ω) := by
    refine Measurable.mono ?_ ((hG.Fc hF).mono hr) le_rfl
    exact trip_meas (hG.Fc hF r) (hWa r).measurable (fun i => (hL i r).measurable) fun i => (hR i r).measurable
  have h2 := h1 hA
  convert h2 using 1
  ext ω
  simp only [mem_ofPred_eq, ENNReal.coe_lt_top, true_and, mem_preimage]

section
variable (h : Fib P J I Z f q w (bR q w) W M) (hw : w.legal)
  (hG : Glob P (obsF h.obs) (pth I Z) q w (bR q w) G Wb) (hWe : ∀ ω ∈ G, Wb ω = W ω)
include h hWe

omit hG in
theorem wb_cont : ∀ ω ∈ G, Continuous (Wb ω) := fun ω hω => by
  rw [hWe ω hω]; exact driven_cont (h.val ω) (h.drv ω)

include hG

/-- Avoiding the hull at capacity `c` is survival at the clock reading of `c`. -/
theorem ext_Rh {ω : Ω} (hω : ω ∈ G) (c : ℝ≥0) : (pth I Z ω).exterior (Rh (pth I Z) G ∅ c ω) =
    H \ fwdHull (fun s : ℝ => Qp (pth I Z) G Wb s.toNNReal ω) c := by
  have h1 := (hG.drv hω (wb_cont h hWe) (Rh (pth I Z) G ∅ c ω)).hullE _ le_rfl
  rw [hG.cap_Rh hω] at h1
  rw [ext_eq (h.val ω)]
  show QuantumZipper.H \ Kf _ _ = _
  rw [h1]; rfl

include hw in
/-- The character of the force mean at capacity `c`. -/
theorem ch_cf {ω : Ω} (hω : ω ∈ G) (c : ℝ≥0) {ψ : HTest}
    (hd : Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => Qp (pth I Z) G Wb s.toNNReal ω) c)) {u : Ω → ℝ≥0 → ℂ → ℝ}
    (hu : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData q w.ρL w.ρR (fun i => geomL (Qp (pth I Z) G Wb) w.xL i s ω - Qp (pth I Z) G Wb s ω)
        (fun i => geomR (Qp (pth I Z) G Wb) w.xR i s ω - Qp (pth I Z) G Wb s ω))
      (forceJumpSet (fun i => geomL (Qp (pth I Z) G Wb) w.xL i s ω - Qp (pth I Z) G Wb s ω)
        (fun i => geomR (Qp (pth I Z) G Wb) w.xR i s ω - Qp (pth I Z) G Wb s ω)) (u ω s)) :
    Ch I Z q w (bR q w) W ψ ω (Rh (pth I Z) G ∅ c ω) = cfAt q (Qp (pth I Z) G Wb) u ψ 1 (fun _ => c) ω := by
  set T := Rh (pth I Z) G ∅ c ω with hT
  have hWc := wb_cont h hWe
  have hcap : (pth I Z ω).cap T = c := hG.cap_Rh hω c
  have hQ : Qp (pth I Z) G Wb c ω = Wb ω T := by
    have := hG.Qp_cap hω (hG.flatW) T
    rwa [hcap] at this
  have hd1 := hG.drv hω hWc T
  have hs : (pth I Z ω).survives ψ T := by
    show tsupport ψ ⊆ (pth I Z ω).exterior T
    rw [hT, ext_Rh h hG hWe hω c]
    exact fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have hQc := hG.Qc hWc hw
  have hL : ∀ i, geomL (Qp (pth I Z) G Wb) w.xL i c ω = VV (pth I Z ω) w T (.inl i) := fun i => by
    rw [← hG.geomL_eq hw hWc hω, hcap]
  have hR : ∀ i, geomR (Qp (pth I Z) G Wb) w.xR i c ω = VV (pth I Z ω) w T (.inr i) := fun i => by
    rw [← hG.geomR_eq hw hWc hω, hcap]
  have hLW : ∀ i, geomL (Qp (pth I Z) G Wb) w.xL i c ω ≤ Wb ω T := fun i => by
    have h := InteractingSLE.MartChar.RealFlow.le_rightImg (Bessel.continuous_realPath (fun ω => (hQc ω).neg) ω) (-w.xL i) c.coe_nonneg
    rw [MartChar.realPath_coe] at h
    simp only [geomL]; rw [← hQ]
    simp only [Pi.neg_apply] at h
    linarith
  have hRW : ∀ i, Wb ω T ≤ geomR (Qp (pth I Z) G Wb) w.xR i c ω := fun i => by
    have h := InteractingSLE.MartChar.RealFlow.le_rightImg (Bessel.continuous_realPath hQc ω) (w.xR i) c.coe_nonneg
    rw [MartChar.realPath_coe] at h
    rw [← hQ]; exact h
  have hu' := hu ω c
  rw [hQ] at hu'
  have h2 := chr_cf (v := fun t => Qp (pth I Z) G Wb t ω) (q := q) (w := w) (ψ := ψ) hd1 hs hL hR hLW hRW hu'
  rw [hcap] at h2
  unfold Ch
  rw [← hWe ω hω, h2]
  rfl

include hw in
/-- **The dyadic characters.** -/
theorem dyadic [IsProbabilityMeasure P] {u : Ω → ℝ≥0 → ℂ → ℝ}
    (hu : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData q w.ρL w.ρR (fun i => geomL (Qp (pth I Z) G Wb) w.xL i s ω - Qp (pth I Z) G Wb s ω)
        (fun i => geomR (Qp (pth I Z) G Wb) w.xR i s ω - Qp (pth I Z) G Wb s ω))
      (forceJumpSet (fun i => geomL (Qp (pth I Z) G Wb) w.xL i s ω - Qp (pth I Z) G Wb s ω)
        (fun i => geomR (Qp (pth I Z) G Wb) w.xR i s ω - Qp (pth I Z) G Wb s ω)) (u ω s))
    (hX : IsMeasurableKilledDriving (Qp (pth I Z) G Wb) (geomL (Qp (pth I Z) G Wb) w.xL)
      (geomR (Qp (pth I Z) G Wb) w.xR) fun _ => ⊤) :
    IsDyadicSampled q (Qp (pth I Z) G Wb) u P hX f := by
  intro ψ n k A hA hAs
  set c := dyT n k with hc
  have hF := obs_rc h.obs
  have hWc := wb_cont h hWe
  have hle : nullAugmented (killedDrivingFiltration hX) P c ≤ hG.Fc hF c := by
    rw [nullAugmented_apply]
    exact sup_le (kill_le hG hF hw hWc hX c) (MeasurableSpace.generateFrom_le fun s hs =>
      null_Fc hG hF (fun s hs h0 u => obs_null h.obs hs h0 u) c hs.1 hs.2)
  have hA' : MeasurableSet[hG.Fc hF c] (A ∩ G) := (hle _ hA).inter (hG.GmF hF c)
  have hAm : MeasurableSet A := (nullAugmented (killedDrivingFiltration hX) P).le c _ hA
  have hGm : MeasurableSet G := (hG.Fc hF).le c _ (hG.GmF hF c)
  have hae : (A ∩ G : Set Ω) =ᵐ[P] A := by
    filter_upwards [hG.core.ae] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  have h1 := h.law_atN hw (null_eq h.obs) (hG.core.Rh_st hF hG.ends c) hA' ψ fun ω hω => by
    show tsupport ψ ⊆ (pth I Z ω).exterior _
    rw [ext_Rh h hG hWe hω.2 c]
    exact fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 (hAs hω.1).2 hz⟩
  simp only [cis_eq]
  rw [h1]
  refine setIntegral_congr_fun (hAm.inter hGm) fun ω hω => ?_
  exact ch_cf h hw hG hWe hω.2 c (hAs hω.1).2 hu

end

end IGBlueprint.Lib.N29_8Fin
