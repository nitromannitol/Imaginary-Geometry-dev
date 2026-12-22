import IGBlueprint.Lib.N34_2_ScalarChart
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N1_1Cond

/-! Card 16 of node 34.2: the conditional law of one pairing of the current field at a
selected later visit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N34_2

open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem SelectedScalar (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ) (t : ℝ≥0) (n i : ℕ)
    (hi : i ≤ n) :
    let E := {x | x ∈ d.active j ∧ x ∈ d.active i ∧ d.s j x + t < d.s i x ∧
        ∀ l ≤ n, x ∈ d.active l → d.s j x + t < d.s l x →
          d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
    let Q := P.restrict E
    let u := fun x => (d.s i x - d.s j x).toNNReal
    let A := fun x => (d.tail j x).dom (u x)
    ∀ φ : DiskTest, ∀ᵐ x ∂Q, tsupport φ ⊆ A x →
      condExp (readSigma Q (d.Z i)) Q (fun y => cis (d.chart j y φ)) x =
        charGaussian (against ((d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b
          (p.C+p.P) (u x)) φ) (greenCov (A x) φ φ) := by
  intro E Q u A φ
  let mΩ : MeasurableSpace Ω := by assumption
  obtain ⟨hPprob, hlawfin⟩ := SurveyProbability hp P d hd
  have : IsProbabilityMeasure P := hPprob
  have : IsFiniteMeasure Q := by
    change IsFiniteMeasure (P.restrict E)
    infer_instance
  have : ∀ k, IsFiniteMeasure (d.law P k) := hlawfin
  have hEi : E ⊆ d.active i := fun x hx => hx.2.1
  have hEj : E ⊆ d.active j := fun x hx => hx.1
  have hQi : Q ≪ d.law P i :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hEi le_rfl)
  have hQj : Q ≪ d.law P j :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hEj le_rfl)
  have hQeq : (d.law P i).restrict E = Q := by
    change (P.restrict (d.active i)).restrict E = P.restrict E
    exact Measure.restrict_restrict_of_subset hEi
  obtain ⟨hKn, -, g, hg, hge⟩ := Winner P d hd j t n i hi
  change Known (d.law P i) (observed (d.Z i)) E at hKn
  change ∀ᵐ x ∂Q, g (d.Z i x) = _ at hge
  have hvj := hd.2.2 j
  have hvi := hd.2.2 i
  obtain ⟨-, -, -, -, ⟨-, fi, hfi, hfie⟩, -, -, hpin⟩ := hvi
  obtain ⟨-, -, -, -, ⟨-, fj, hfj, hfje⟩, -, -, -⟩ := hvj
  -- measurable versions on law i
  have hZi : AEMeasurable (d.Z i) (d.law P i) := (hd.2.2 i).2.1
  set Z' := hZi.mk (d.Z i) with hZ'def
  have hZ'm : Measurable Z' := hZi.measurable_mk
  have hZ'ν : d.Z i =ᵐ[d.law P i] Z' := hZi.ae_eq_mk
  have hZ'e : d.Z i =ᵐ[Q] Z' := hQi.ae_le hZ'ν
  have hGiv := (ht i).2
  have hXa : AEMeasurable (d.chart i) (d.law P i) := hGiv.2.1
  set Xi := hXa.mk (d.chart i) with hXidef
  have hXim : Measurable Xi := hXa.measurable_mk
  have hXie : d.chart i =ᵐ[d.law P i] Xi := hXa.ae_eq_mk
  obtain ⟨κ, hκ, hκK, hκlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hGiv
  have hlaw : (d.law P i).map (fun x => (Z' x, Xi x)) = ((d.law P i).map Z') ⊗ₘ κ := by
    have h1 : (d.law P i).map (fun x => (Z' x, Xi x)) =
        (d.law P i).map (fun x => (d.Z i x, d.chart i x)) := by
      refine Measure.map_congr ?_
      filter_upwards [hZ'ν, hXie] with x hx hx'
      rw [hx, hx']
    rw [h1, ← Measure.map_congr hZ'ν]
    exact hκlaw
  set G := readSigma Q (d.Z i) with hGdef
  letI : MeasurableSpace Ω := mΩ
  have hGle : G ≤ mΩ := readSigma_le Q (d.Z i)
  have hZ'G : Measurable[G] Z' := measurable_readSigma_version Q hZ'm hZ'e
  have hrect : ∀ S, MeasurableSet[G] S → ∀ B, MeasurableSet B →
      Q (S ∩ Xi ⁻¹' B) = ∫⁻ x in S, κ (Z' x) B ∂Q := by
    obtain ⟨B, hB, hBE⟩ := hKn
    obtain ⟨T, hT, rfl⟩ := hB
    obtain ⟨Tk, hTk, hTe⟩ : ∃ Tk, MeasurableSet Tk ∧ E =ᵐ[d.law P i] Z' ⁻¹' Tk := by
      refine ⟨T, hT, ?_⟩
      filter_upwards [hBE, hZ'ν] with x hx hz
      refine propext ?_
      show x ∈ E ↔ x ∈ Z' ⁻¹' T
      rw [hx, mem_preimage, mem_preimage, hz]
    have h := rect_readSigma (d.law P i) (d.Z i) Z' hZ'm Xi hXim κ hlaw E Tk hTk hTe
      (by rw [hQeq]; exact hZ'e)
    rw [hQeq] at h
    exact h
  have hgG : Measurable[G] fun x => g (Z' x) := hg.comp hZ'G
  set sj : Ω → ℝ := fun x => (g (Z' x)).2.2.2.1 with hsj
  set si : Ω → ℝ := fun x => (g (Z' x)).2.2.2.2 with hsi
  set Δ : Ω → ℤ := fun x => (g (Z' x)).2.2.1 with hΔ
  have hsjG : Measurable[G] sj := hgG.snd.snd.snd.fst
  have hsiG : Measurable[G] si := hgG.snd.snd.snd.snd
  have hΔG : Measurable[G] Δ := hgG.snd.snd.fst
  set Vj : Ω → Window := fun x => (fj (g (Z' x)).1).2.2.1 (⌈sj x⌉₊ : ℝ) with hVj
  set Vi : Ω → Window := fun x => (fi (Z' x)).2.2.1 (⌈si x⌉₊ : ℝ) with hVi
  have hVjG : Measurable[G] Vj :=
    @measurable_apply_nat Ω Window G _ _ ((hfj.comp hgG.fst).snd.snd.fst) _
      (Nat.measurable_ceil.comp hsjG)
  have hViG : Measurable[G] Vi :=
    @measurable_apply_nat Ω Window G _ _ ((hfi.comp hZ'G).snd.snd.fst) _
      (Nat.measurable_ceil.comp hsiG)
  -- the good set
  have hEae : ∀ᵐ x ∂Q, x ∈ E := by
    refine ae_restrict_mem₀ ?_
    obtain ⟨B, hB, hBE⟩ := hKn
    obtain ⟨T, hT, rfl⟩ := hB
    have h1 : NullMeasurableSet (d.Z i ⁻¹' T) (d.law P i) := hZi.nullMeasurableSet_preimage hT
    have h2 : NullMeasurableSet E (d.law P i) := h1.congr (Filter.EventuallyEq.symm
      (by filter_upwards [hBE] with x hx using propext hx))
    obtain ⟨B', hBm, hBe⟩ := h2
    have hact : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
    have h3 : E =ᵐ[P] (B' ∩ d.active i : Set Ω) := by
      have h4 := (ae_restrict_iff'₀ hact).1 (show ∀ᵐ x ∂P.restrict (d.active i), (x ∈ E) = (x ∈ B')
        from hBe)
      filter_upwards [h4] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨(hx (hEi h)) ▸ h, hEi h⟩
      · exact (hx h.2).symm ▸ h.1
    exact (hBm.nullMeasurableSet.inter hact).congr h3.symm
  have hchain : ∀ᵐ x ∂Q, (d.e x).chain := by
    refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le ?_
    exact hd.2.1.mono fun x hx => hx.1
  set good : Ω → Prop := fun x => x ∈ E ∧ (d.e x).chain ∧ sj x = d.s j x ∧ si x = d.s i x ∧
    Δ x = d.turn i x - d.turn j x ∧ Vj x = (d.e x).U (d.s j x) ∧
    Vi x = (d.e x).U (d.s i x) ∧ Xi x = d.chart i x ∧ Z' x = d.Z i x ∧
    d.pin i x - d.pin j x = d.turn i x - d.turn j x ∧
    κ (Z' x) = gffLaw dWin ((Z' x).2.2.harmonic p.q (p.C+p.P)) with hgooddef
  have hgoodae : ∀ᵐ x ∂Q, good x := by
    have hrj := hQj.ae_le hfje
    have hri := hQi.ae_le hfie
    have hpin' : ∀ᵐ x ∂Q, x ∈ d.active j → d.pin j x - d.pin i x = d.turn j x - d.turn i x :=
      hQi.ae_le (hpin.mono fun x hx h => hx j h)
    have hκ' : ∀ᵐ x ∂Q, κ (Z' x) = gffLaw dWin ((Z' x).2.2.harmonic p.q (p.C+p.P)) := by
      rw [Measure.map_congr hZ'ν] at hκK
      exact hQi.ae_le (ae_of_ae_map hZ'm.aemeasurable hκK)
    filter_upwards [hEae, hchain, hge, hZ'e, hrj, hri, hQi.ae_le hXie, hpin', hκ']
      with x hE hc hgx hZx hrjx hrix hXx hpx hκx
    have hgx' : g (Z' x) = (d.Z j x, (d.tail j x).past t, d.turn i x - d.turn j x, d.s j x,
        d.s i x) := by rw [← hZx]; exact hgx
    have h1 : sj x = d.s j x := by rw [hsj]; simp only [hgx']
    have h2 : si x = d.s i x := by rw [hsi]; simp only [hgx']
    have h3 : Δ x = d.turn i x - d.turn j x := by rw [hΔ]; simp only [hgx']
    have hU : ∀ (k : ℕ),
        ((d.e x).record (d.time k x)).2.2.1 (⌈d.s k x⌉₊ : ℝ) = (d.e x).U (d.s k x) := by
      intro k
      show (d.e x).U (min ((d.e x).A (d.time k x)) (⌈d.s k x⌉₊ : ℝ)) = _
      rw [show (d.e x).A (d.time k x) = d.s k x from rfl, min_eq_left (Nat.le_ceil _)]
    have h4 : Vj x = (d.e x).U (d.s j x) := by
      rw [hVj]
      simp only [h1]
      rw [hgx']
      simp only
      rw [hrjx]
      exact hU j
    have h5 : Vi x = (d.e x).U (d.s i x) := by
      rw [hVi]
      simp only [h2]
      rw [← hZx, hrix]
      exact hU i
    refine ⟨hE, hc, h1, h2, h3, h4, h5, hXx.symm, hZx.symm, ?_, hκx⟩
    have := hpx hE.1
    omega
  set N' := toMeasurable Q {x | ¬ good x} with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : Q N' = 0 := by
    rw [hN', measure_toMeasurable]
    exact ae_iff.1 hgoodae
  set S0 := N'ᶜ with hS0def
  have hS0G : MeasurableSet[G] S0 :=
    (measurableSet_readSigma_of_null Q (d.Z i) N' hN'm hN'0).compl
  have hS0good : ∀ x ∈ S0, good x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hS0ae : ∀ᵐ x ∂Q, x ∈ S0 := measure_eq_zero_iff_ae_notMem.1 hN'0
  -- disk charts
  obtain ⟨Fj, vj, Uj, hUj, hFj, hFj0, hFjd, hFjm, hlrj, hldj, hFje⟩ :=
    @chart_family Ω G Vj hVjG S0 hS0G (fun x => d.e x) (fun x => d.s j x) (fun x hx => by
      have h := hS0good x hx
      exact ⟨h.2.1, h.2.2.2.2.2.1⟩)
  obtain ⟨Fi, vi, Ui, hUi, hFi, hFi0, hFid, hFim, hlri, hldi, hFie⟩ :=
    @chart_family Ω G Vi hViG S0 hS0G (fun x => d.e x) (fun x => d.s i x) (fun x hx => by
      have h := hS0good x hx
      exact ⟨h.2.1, h.2.2.2.2.2.2.1⟩)
  have hFjc : ∀ x, ContinuousOn (Fj x) D := fun x => (hFj x).1.continuousOn
  have hFic : ∀ x, ContinuousOn (Fi x) D := fun x => (hFi x).1.continuousOn
  have hFjo : ∀ x, IsOpen (Fj x '' D) := fun x => by
    rw [(hFj x).2.image_eq]; exact (Uj x).isOpen
  have hFio : ∀ x, IsOpen (Fi x '' D) := fun x => by
    rw [(hFi x).2.image_eq]; exact (Ui x).isOpen
  have hdlj : ∀ x, DiskLogs (Fj x) (vj x) := fun x =>
    diskLogs (hFj x).1 (hFj x).2.injOn (hFj0 x) (hFjd x)
  have hdli : ∀ x, DiskLogs (Fi x) (vi x) := fun x =>
    diskLogs (hFi x).1 (hFi x).2.injOn (hFi0 x) (hFid x)
  set gdj : Ω → ℂ → ℝ := fun x z => p.a * (logRatio D (Fj x) (vj x) z).im
    + p.b * (logRatio D (Fj x) (vj x) z).re - p.σ * (logDeriv D (Fj x) (vj x) z).im with hgdj
  set gdi : Ω → ℂ → ℝ := fun x z => p.a * (logRatio D (Fi x) (vi x) z).im
    + p.b * (logRatio D (Fi x) (vi x) z).re - p.σ * (logDeriv D (Fi x) (vi x) z).im with hgdi
  have hgdc : ∀ (F : ℂ → ℂ) (v : ℝ), DiskLogs F v → ContinuousOn (fun z =>
      p.a * (logRatio D F v z).im + p.b * (logRatio D F v z).re
        - p.σ * (logDeriv D F v z).im) D := by
    intro F v h
    have h1 := h.ratio_diff.continuousOn
    have h2 := h.deriv_diff.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hgdjm : ∀ z ∈ D, Measurable[G] fun x => gdj x z := by
    intro z hz
    have h1 := hlrj z hz
    have h2 := hldj z hz
    exact ((measurable_const.mul (Complex.measurable_im.comp h1)).add
      (measurable_const.mul (Complex.measurable_re.comp h1))).sub
      (measurable_const.mul (Complex.measurable_im.comp h2))
  have hgdim : ∀ z ∈ D, Measurable[G] fun x => gdi x z := by
    intro z hz
    have h1 := hlri z hz
    have h2 := hldi z hz
    exact ((measurable_const.mul (Complex.measurable_im.comp h1)).add
      (measurable_const.mul (Complex.measurable_re.comp h1))).sub
      (measurable_const.mul (Complex.measurable_im.comp h2))
  -- the transported test function
  choose ψj hψj hψjs hψjm hψjf using fun x => transport_one (hFj x) φ
  set χ : Ω → ℂ → ℝ := fun x => D.indicator fun y => ‖deriv (Fi x) y‖ ^ 2 * ψj x (Fi x y)
    with hχdef
  have hψjm' : ∀ z, Measurable[G] fun x => ψj x z := by
    intro z
    have e : (fun x => ψj x z) = fun x => pushDensity (Fj x) φ z := by
      funext x; rw [hψj x]
    rw [e]
    exact @measurable_push_chart Ω G Uj hUj Fj hFj hFjm φ φ.continuous z
  have hχm : ∀ z, Measurable[G] fun x => χ x z := by
    intro z
    by_cases hz : z ∈ D
    · have e : (fun x => χ x z) = fun x =>
          ‖Complex.exp (logDeriv D (Fi x) (vi x) z)‖ ^ 2 * ψj x (Fi x z) := by
        funext x
        rw [hχdef]
        simp only [indicator_of_mem hz]
        rw [(hdli x).deriv_exp z hz]
      rw [e]
      exact @measurable_exp_mul_family Ω G _ _ (hldi z hz) (hFim z hz) (fun x w => ψj x w)
        (fun x => (ψj x).continuous) hψjm'
    · have e : (fun x => χ x z) = fun _ => (0:ℝ) := by
        funext x
        rw [hχdef]
        exact indicator_of_notMem hz _
      rw [e]
      exact measurable_const
  set Km : ℕ → TopologicalSpace.Compacts ℂ := fun m =>
    ⟨closedBall (0:ℂ) (1 - 1/((m:ℝ)+2)), isCompact_closedBall _ _⟩ with hKm
  have hKmD : ∀ m, (Km m : Set ℂ) ⊆ D := by
    intro m
    have h : (0:ℝ) < 1/((m:ℝ)+2) := by positivity
    exact closedBall_subset_ball (by linarith)
  have hKmW : ∀ m, (Km m : Set ℂ) ⊆ (dWin : Set ℂ) := by
    intro m
    show (Km m : Set ℂ) ⊆ points dWin
    rw [points_dWin]
    exact hKmD m
  have hφD : tsupport (φ : ℂ → ℝ) ⊆ D := by
    have h : tsupport (φ : ℂ → ℝ) ⊆ points dWin := φ.tsupport_subset
    rwa [points_dWin] at h
  set M : ℕ → Set Ω := fun m => S0 ∩ {x | Fj x '' tsupport (φ : ℂ → ℝ) ⊆ Fi x '' (Km m : Set ℂ)}
    with hMdef
  have hMG : ∀ m, MeasurableSet[G] (M m) := fun m =>
    hS0G.inter (@measurableSet_image_subset_image Ω G Fj Fi _ _ hφD (Km m).isCompact (hKmD m)
      hFjc hFic hFjm hFim)
  -- the transition map on the good set
  have htrans : ∀ x ∈ S0, EqOn (Fi x) (Fj x ∘ (d.tail j x).inv (u x)) D ∧
      (d.s j x : ℝ) + u x = d.s i x ∧ Continuous (d.tail j x).W := by
    intro x hx
    have h := hS0good x hx
    have hlt : d.s j x + t < d.s i x := h.1.2.2.1
    have hu : (d.s j x : ℝ) + u x = d.s i x := by
      show d.s j x + ((d.s i x - d.s j x).toNNReal : ℝ) = d.s i x
      have h0 : (0:ℝ) ≤ t := t.coe_nonneg
      rw [Real.coe_toNNReal _ (by linarith)]
      ring
    have hT := Tail (d.e x) h.2.1 (d.s j x) (d.turn j x) (u x) p
    refine ⟨fun z hz => ?_, hu, hT.1.1⟩
    have hC := (Compose (d.e x) h.2.1 (d.s j x) (u x) (d.turn j x)).1 z hz
    rw [hu] at hC
    have hR : (d.tail j x).inv (u x) z ∈ D := by
      have hWc : ContinuousOn (fun r : ℝ => (d.tail j x).W r.toNNReal) (Icc 0 (u x : ℝ)) :=
        (hT.1.1.comp continuous_real_toNNReal).continuousOn
      exact IGBlueprint.Lib.RadSew.radialDomain_subset_D ((RadGen.bijOn_radialInv hWc).mapsTo hz)
    show Fi x z = Fj x ((d.tail j x).inv (u x) z)
    rw [← (hFie x hx).2 hz, ← (hFje x hx).2 hR]
    exact hC
  -- the conformal picture at a good point of a cell
  have hcell : ∀ m, ∀ x ∈ M m, ∃ (hA : IsOpen (A x))
      (hgc : IsConformalBijection ((d.tail j x).g (u x))
        (⟨A x, hA⟩ : TopologicalSpace.Opens ℂ) (⟨D, RadGen.isOpen_D⟩ : TopologicalSpace.Opens ℂ))
      (a : TestOn ⟨A x, hA⟩), tsupport (φ : ℂ → ℝ) ⊆ A x ∧ (a : ℂ → ℝ) = φ ∧
        χ x = (confPushTest hgc a : ℂ → ℝ) ∧ tsupport (χ x) ⊆ (Km m : Set ℂ) := by
    intro m x hx
    obtain ⟨hxS0, hsub⟩ := hx
    obtain ⟨hFeq, -, hWc0⟩ := htrans x hxS0
    have hWc : ContinuousOn (fun r : ℝ => (d.tail j x).W r.toNNReal) (Icc 0 (u x : ℝ)) :=
      (hWc0.comp continuous_real_toNNReal).continuousOn
    set R := (d.tail j x).inv (u x) with hRdef
    have hbij : BijOn R D (A x) := RadGen.bijOn_radialInv hWc
    have hinv : InvOn ((d.tail j x).g (u x)) R D (A x) := RadGen.invOn_radial hWc
    have hA : IsOpen (A x) := RadGen.isOpen_radialDomain hWc
    have hAD : A x ⊆ D := fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
    have hRm : MapsTo R D D := fun z hz => hAD (hbij.mapsTo hz)
    have hRd : DifferentiableOn ℂ R D := radialInv_differentiableOn hWc
    have hgc : IsConformalBijection ((d.tail j x).g (u x))
        (⟨A x, hA⟩ : TopologicalSpace.Opens ℂ) (⟨D, RadGen.isOpen_D⟩ : TopologicalSpace.Opens ℂ) :=
      IGBlueprint.Lib.N21_1Pair.radialMap_conformal hWc
    have hsubA : tsupport (φ : ℂ → ℝ) ⊆ A x := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := hsub (mem_image_of_mem (Fj x) hz)
      have h1 : Fj x (R y) = Fj x z := by rw [← hyz]; exact (hFeq (hKmD m hy)).symm
      have h2 : R y = z := (hFj x).2.injOn (hRm (hKmD m hy)) (hφD hz) h1
      exact h2 ▸ hbij.mapsTo (hKmD m hy)
    let a : TestOn ⟨A x, hA⟩ := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsubA⟩
    have hχa : χ x = (confPushTest hgc a : ℂ → ℝ) := by
      have h1 : χ x = D.indicator fun y => ‖deriv R y‖ ^ 2 * φ (R y) := by
        rw [hχdef]
        simp only [hψj x]
        exact pull_push_eq (hFj x).1 (hFj x).2.injOn (hFjo x) hRd hRm hFeq φ
      rw [h1]
      change _ = D.indicator fun y =>
        ‖deriv (Function.invFunOn ((d.tail j x).g (u x)) (A x)) y‖ ^ 2 *
          φ (Function.invFunOn ((d.tail j x).g (u x)) (A x) y)
      have hI : EqOn (Function.invFunOn ((d.tail j x).g (u x)) (A x)) R D := by
        intro y hy
        have hex : ∃ a ∈ A x, (d.tail j x).g (u x) a = y := ⟨R y, hbij.mapsTo hy, hinv.1 hy⟩
        refine hgc.2.injOn (Function.invFunOn_mem hex) (hbij.mapsTo hy) ?_
        change (d.tail j x).g (u x) (Function.invFunOn ((d.tail j x).g (u x)) (A x) y) =
          (d.tail j x).g (u x) (R y)
        rw [Function.invFunOn_eq hex, hinv.1 hy]
      funext y
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, indicator_of_mem hy, hI hy]
        have h2 : Function.invFunOn ((d.tail j x).g (u x)) (A x) =ᶠ[𝓝 y] R :=
          Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hy) fun z hz => hI hz
        rw [h2.deriv_eq]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    refine ⟨hA, hgc, a, hsubA, rfl, hχa, ?_⟩
    refine closure_minimal (fun z hz => ?_) (Km m).isCompact.isClosed
    have hzD : z ∈ D := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have h1 : ψj x (Fi x z) ≠ 0 := by
      intro h
      apply hz
      rw [hχdef]
      simp only [indicator_of_mem hzD, h, mul_zero]
    obtain ⟨w, hw, hwz⟩ := hψjs x (subset_tsupport _ h1)
    obtain ⟨y, hy, hyw⟩ := hsub (mem_image_of_mem (Fj x) hw)
    have h2 : y = z := (hFi x).2.injOn (hKmD m hy) hzD (hyw.trans hwz)
    exact h2 ▸ hy
  set χ' : ℕ → Ω → ℂ → ℝ := fun m x z => if x ∈ M m then χ x z else 0 with hχ'
  have hχ'm : ∀ m z, Measurable[G] fun x => χ' m x z := fun m z =>
    Measurable.ite (hMG m) (hχm z) measurable_const
  choose T hTm hT using fun m => @N4_6TestCode.exists_supported_test_code Ω G (Km m) (χ' m)
    (hχ'm m)
  have hTχ : ∀ m, ∀ x ∈ M m, (T m x : ℂ → ℝ) = χ x := by
    intro m x hx
    obtain ⟨hA, hgc, a, -, -, hχa, hsupp⟩ := hcell m x hx
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (χ x) := by
      rw [hχa]; exact (confPushTest hgc a).contDiff
    let f : 𝓓^{⊤}_{Km m}(ℂ,ℝ) := ⟨χ x, hsm, fun z hz => by
      by_contra h
      exact hz (hsupp (subset_tsupport _ h))⟩
    have h := hT m x f (fun z => by
      show χ' m x z = χ x z
      rw [hχ']
      exact if_pos hx)
    rw [h]
    rfl
  set τ : ℕ → Ω → Test dWin := fun m x => TestFunction.ofSupportedIn (hKmW m) (T m x) with hτ
  have hτχ : ∀ m, ∀ x ∈ M m, (τ m x : ℂ → ℝ) = χ x := fun m x hx => hTχ m x hx
  -- the drift of the pairing
  set hf : ℕ → Ω → ℂ → ℝ := fun m x z => gdi x z * χ' m x z with hhf
  set c : ℕ → Ω → ℝ := fun m x => (Δ x : ℝ) * p.r * mass φ + (∫ z, gdj x z * φ z)
    - ∫ z, hf m x z with hc
  have hcm : ∀ m, Measurable[G] (c m) := by
    intro m
    have h1 : Measurable[G] fun x => ∫ z, gdj x z * φ z := by
      refine measurable_integral_family G (fun x => ?_) (fun z => ?_)
      · exact continuous_mul_of_tsupport RadGen.isOpen_D (hgdc _ _ (hdlj x)) φ.continuous hφD
      · by_cases hz : z ∈ D
        · exact (hgdjm z hz).mul_const _
        · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφD h)
          simp only [h0, mul_zero]
          exact measurable_const
    have h2 : Measurable[G] fun x => ∫ z, hf m x z := by
      refine measurable_integral_family G (fun x => ?_) (fun z => ?_)
      · by_cases hx : x ∈ M m
        · have e : hf m x = fun z => gdi x z * χ x z := by
            funext z
            rw [hhf, hχ']
            simp only [if_pos hx]
          rw [e]
          obtain ⟨hA, hgc, a, -, -, hχa, hsupp⟩ := hcell m x hx
          exact continuous_mul_of_tsupport RadGen.isOpen_D (hgdc _ _ (hdli x))
            (by rw [hχa]; exact (confPushTest hgc a).continuous) (hsupp.trans (hKmD m))
        · have e : hf m x = fun _ => (0:ℝ) := by
            funext z
            rw [hhf, hχ']
            simp only [if_neg hx, mul_zero]
          rw [e]
          exact continuous_const
      · by_cases hz : z ∈ D
        · exact (hgdim z hz).mul (hχ'm m z)
        · have e : (fun x => hf m x z) = fun _ => (0:ℝ) := by
            funext x
            have h0 : χ x z = 0 := indicator_of_notMem hz _
            rw [hhf, hχ']
            simp only [h0, ite_self, mul_zero]
          rw [e]
          exact measurable_const
    have h3 : Measurable[G] fun x => (Δ x : ℝ) :=
      (measurable_of_countable (fun k : ℤ => (k:ℝ))).comp hΔG
    exact ((h3.mul_const _).mul_const _ |>.add h1).sub h2
  -- the pathwise identity
  have hpt : ∀ m, ∀ x ∈ M m, d.chart j x φ = Xi x (τ m x) + c m x := by
    intro m x hx
    obtain ⟨hA, hgc, a, hsubA, -, hχa, hsupp⟩ := hcell m x hx
    have hxS0 : x ∈ S0 := hx.1
    have h := hS0good x hxS0
    obtain ⟨-, hc0, -, -, hΔx, -, -, hXx, -, hpx, -⟩ := h
    have hchartF : ∀ (s : ℝ) (F : ℂ → ℂ) (v : ℝ) (hv : v = -s) (hdl : DiskLogs F v)
        (hE : EqOn (localCoord ((d.e x).f s)) F D) (H : PlaneField),
        Inward.diskField (d.e x) p s H = pullAdd dWin F
          (fun z => p.a * (logRatio D F v z).im + p.b * (logRatio D F v z).re
            - p.σ * (logDeriv D F v z).im) (-H) := by
      intro s F v hv hdl hE H
      unfold Inward.diskField
      refine N4_6FieldRead.pullAdd_congr_on _ (by rwa [points_dWin]) ?_
      intro z hz
      rw [points_dWin] at hz
      have hc2 := chain_chart _ hc0 s
      have hdl2 := diskLogs hc2.1 hc2.2.1 hc2.2.2.1 (v := -s) hc2.2.2.2
      obtain ⟨hl, hdd⟩ := diskLogs_congr hdl2 hdl hE hv.symm z hz
      simp only [hl, hdd]
    have h1 : d.chart j x φ = (-(d.field j x)) (ψj x) + ∫ z, gdj x z * φ z := by
      have e : d.chart j x = pullAdd dWin (Fj x) (gdj x) (-(d.field j x)) :=
        hchartF (d.s j x) (Fj x) (vj x) (hFje x hxS0).1 (hdlj x) (hFje x hxS0).2 _
      rw [e]
      exact hψjf x (gdj x) (hgdc _ _ (hdlj x)) _
    obtain ⟨ψ', hψ', -, -, hψf⟩ := transport_one (hFi x) (τ m x)
    have hψψ : ψ' = ψj x := by
      have h2 : (ψ' : ℂ → ℝ) = ψj x := by
        rw [hψ', hτχ m x hx]
        refine pushDensity_pullback (hFi x).1 (hFi x).2.injOn (hFio x) (ψj x) fun z hz => ?_
        obtain ⟨w, hw, rfl⟩ := hψjs x (subset_tsupport _ hz)
        obtain ⟨y, hy, hyw⟩ := hx.2 (mem_image_of_mem (Fj x) hw)
        exact ⟨y, hKmD m hy, hyw⟩
      exact DFunLike.ext _ _ (congrFun h2)
    have h3 : d.chart i x (τ m x) = (-(d.field i x)) (ψj x) + ∫ z, gdi x z * τ m x z := by
      have e : d.chart i x = pullAdd dWin (Fi x) (gdi x) (-(d.field i x)) :=
        hchartF (d.s i x) (Fi x) (vi x) (hFie x hxS0).1 (hdli x) (hFie x hxS0).2 _
      rw [e, ← hψψ]
      exact hψf (gdi x) (hgdc _ _ (hdli x)) _
    have h4 : (-(d.field j x)) (ψj x) =
        (-(d.field i x)) (ψj x) + (Δ x : ℝ) * p.r * mass φ := by
      have h5 : (d.pin j x : ℝ) = d.pin i x - Δ x := by
        exact_mod_cast (show d.pin j x = d.pin i x - Δ x by omega)
      rw [neg_apply, neg_apply, ← hψjm x]
      unfold InwardSurvey.field
      rw [N21_2.shift_apply, N21_2.shift_apply, h5]
      ring
    have h6 : (∫ z, gdi x z * τ m x z) = ∫ z, hf m x z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show gdi x z * τ m x z = gdi x z * χ' m x z
      rw [hτχ m x hx, hχ']
      simp only [if_pos hx]
    rw [hXx, h3, h1, h4, h6, hc]
    ring
  -- the conditional characteristic function on a cell
  have happ : ∀ ψ : Test dWin, Measurable fun h : Fld dWin => h ψ := fun ψ =>
    (measurable_pi_apply ψ).comp (comap_measurable (fun (h : Fld dWin) χ => h χ))
  have hmeas : AEStronglyMeasurable (fun y => cis (d.chart j y φ)) Q := by
    have h1 : AEMeasurable (d.chart j) (d.law P j) := (ht j).2.2.1
    exact (continuous_cis.measurable.comp_aemeasurable
      ((happ φ).comp_aemeasurable (h1.mono_ac hQj))).aestronglyMeasurable
  have hcis1 : ∀ r : ℝ, ‖cis r‖ = 1 := fun r => Complex.norm_exp_ofReal_mul_I r
  have hint : Integrable (fun y => cis (d.chart j y φ)) Q :=
    Integrable.of_bound hmeas 1 (ae_of_all _ fun y => (hcis1 _).le)
  have key : ∀ m, ∀ᵐ x ∂Q, x ∈ M m →
      condExp G Q (fun y => cis (d.chart j y φ)) x =
        charGaussian (against ((d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b
          (p.C+p.P) (u x)) φ) (greenCov (A x) φ φ) := by
    intro m
    set F : Ω × Fld dWin → ℂ := fun z => cis (z.2 (τ m z.1)) with hFdef
    have hFm : StronglyMeasurable[@Prod.instMeasurableSpace Ω (Fld dWin) G _] F := by
      have h1 : Measurable[@Prod.instMeasurableSpace Ω (Fld dWin) G _]
          fun z : Ω × Fld dWin => z.2 (τ m z.1) :=
        (measurable_testPairing (hKmW m)).comp
          (((hTm m).comp measurable_fst).prodMk measurable_snd)
      exact (continuous_cis.measurable.comp h1).stronglyMeasurable
    set κG : @Kernel Ω (Fld dWin) G _ := Kernel.comap (mγ := G) κ Z' hZ'G with hκG
    have hκGm : @IsMarkovKernel Ω (Fld dWin) G _ κG := by
      rw [hκG]; infer_instance
    have hce := @condExp_of_rect Ω (Fld dWin) G mΩ _ hGle Q _ Xi hXim κG hκGm hrect F hFm
      (fun z => (hcis1 _).le)
    set f : Ω → ℂ := (M m).indicator fun x => cis (c m x) with hfdef
    set g2 : Ω → ℂ := fun x => F (x, Xi x) with hg2
    have hfm : StronglyMeasurable[G] f :=
      (continuous_cis.measurable.comp (hcm m)).stronglyMeasurable.indicator (hMG m)
    have hg2m : Measurable g2 := by
      have h1 : Measurable fun x : Ω => (x, Xi x) := measurable_id.prodMk hXim
      have h2 : Measurable[@Prod.instMeasurableSpace Ω (Fld dWin) mΩ _] F :=
        hFm.measurable.mono (sup_le_sup (MeasurableSpace.comap_mono hGle) le_rfl) le_rfl
      exact h2.comp h1
    have hg2i : Integrable g2 Q :=
      Integrable.of_bound hg2m.aestronglyMeasurable 1 (ae_of_all _ fun y => (hcis1 _).le)
    have heq : (M m).indicator (fun y => cis (d.chart j y φ)) =ᵐ[Q] f * g2 := by
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ M m
      · simp only [Pi.mul_apply, hfdef, hg2, hFdef, indicator_of_mem hy]
        rw [hpt m y hy]
        unfold cis
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp only [Pi.mul_apply, hfdef, indicator_of_notMem hy, zero_mul]
    have hfg : Integrable (f * g2) Q := (hint.indicator (hGle _ (hMG m))).congr heq
    have h1 := condExp_indicator (m := G) hint (hMG m)
    have h2 := condExp_congr_ae (m := G) heq
    have h3 : condExp G Q (f * g2) =ᵐ[Q] f * condExp G Q g2 :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hfm.aestronglyMeasurable hfg hg2i
    filter_upwards [h1, h2, h3, hce, hS0ae] with x h1 h2 h3 h4 hxS hx
    have h5 : condExp G Q (fun y => cis (d.chart j y φ)) x = f x * condExp G Q g2 x := by
      rw [indicator_of_mem hx] at h1
      rw [← h1, h2, h3, Pi.mul_apply]
    have hfx : f x = cis (c m x) := indicator_of_mem hx _
    rw [h5, hfx, h4]
    obtain ⟨hA, hgc, a, hsubA, haφ, hχa, hsupp⟩ := hcell m x hx
    have h := hS0good x hxS
    obtain ⟨-, hc0, -, -, hΔx, -, -, -, hZx, -, hκx⟩ := h
    have hword : (Z' x).2.2 = (d.e x).word p (d.s i x) (d.turn i x) := by
      rw [hZx]; rfl
    have hκx' : κG x = gffLaw dWin (((d.e x).word p (d.s i x) (d.turn i x)).harmonic p.q
        (p.C+p.P)) := by
      show κ (Z' x) = _
      rw [hκx, hword]
    set mi := ((d.e x).word p (d.s i x) (d.turn i x)).harmonic p.q (p.C+p.P) with hmi
    have h6 : (∫ b, F (x, b) ∂κG x) =
        charGaussian (∫ z, mi z * τ m x z) (greenCov D (τ m x) (τ m x)) := by
      rw [hκx']
      exact integral_cis_gffLaw
        (IGBlueprint.Lib.N21_1Pair.locallyIntegrable_diskHarmonic _ _ _) (τ m x)
    rw [h6]
    have hcg : ∀ (r m0 v : ℝ), cis r * charGaussian m0 v = charGaussian (m0 + r) v := by
      intro r m0 v
      unfold cis charGaussian
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcg]
    have hcov : greenCov D (τ m x) (τ m x) = greenCov (A x) φ φ := by
      rw [hτχ m x hx, hχa, ← haφ]
      exact zeroGFFTestCov_conformal hgc a a
    rw [hcov]
    congr 1
    -- the mean
    obtain ⟨hFeq, hu, hWc0⟩ := htrans x hxS
    have hWc : ContinuousOn (fun r : ℝ => (d.tail j x).W r.toNNReal) (Icc 0 (u x : ℝ)) :=
      (hWc0.comp continuous_real_toNNReal).continuousOn
    set R := (d.tail j x).inv (u x) with hRdef
    set gg := (d.tail j x).g (u x) with hggdef
    have hbij : BijOn R D (A x) := RadGen.bijOn_radialInv hWc
    have hinv : InvOn gg R D (A x) := RadGen.invOn_radial hWc
    have hAD : A x ⊆ D := fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
    have hRm : MapsTo R D D := fun z hz => hAD (hbij.mapsTo hz)
    have hRd : DifferentiableOn ℂ R D := radialInv_differentiableOn hWc
    have hR0 : R 0 = 0 := radialInv_zero hWc
    have hRder : deriv R 0 = (Real.exp (-(u x : ℝ)) : ℂ) := by
      change deriv (radialInv (d.tail j x).W (u x)) 0 = _
      rw [(radialInv_hasDerivAt_zero hWc).deriv, Complex.ofReal_exp]
      push_cast
      rfl
    have hRl : DiskLogs R (-(u x : ℝ)) := diskLogs hRd (hbij.injOn) hR0 hRder
    have hmic : ContinuousOn mi D :=
      (IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _).continuousOn
    have hχc : Continuous (χ x) := by rw [hχa]; exact (confPushTest hgc a).continuous
    have hχD : tsupport (χ x) ⊆ D := hsupp.trans (hKmD m)
    have hχcs : HasCompactSupport (χ x) := by
      rw [hχa]; exact (confPushTest hgc a).hasCompactSupport
    have hint1 : Integrable (fun z => mi z * χ x z) :=
      (continuous_mul_of_tsupport RadGen.isOpen_D hmic hχc hχD).integrable_of_hasCompactSupport
        hχcs.mul_left
    have hint2 : Integrable (fun z => gdi x z * χ x z) :=
      (continuous_mul_of_tsupport RadGen.isOpen_D (hgdc _ _ (hdli x)) hχc
        hχD).integrable_of_hasCompactSupport hχcs.mul_left
    have hgA : ContinuousOn gg (A x) := hgc.1.continuousOn
    have hgm : MapsTo gg (A x) D := hgc.2.mapsTo
    have hcomp : ContinuousOn (fun z => mi (gg z) - gdi x (gg z)) (A x) :=
      (hmic.sub (hgdc _ _ (hdli x))).comp hgA hgm
    have hint3 : Integrable (fun z => (mi (gg z) - gdi x (gg z)) * φ z) :=
      (continuous_mul_of_tsupport hA hcomp φ.continuous
        hsubA).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hint4 : Integrable (fun z => gdj x z * φ z) :=
      (continuous_mul_of_tsupport RadGen.isOpen_D (hgdc _ _ (hdlj x)) φ.continuous
        hφD).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hint5 : Integrable (fun z => (Δ x : ℝ) * p.r * φ z) :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    have hchg : (∫ z, mi z * χ x z) - (∫ z, gdi x z * χ x z) =
        ∫ z, (mi (gg z) - gdi x (gg z)) * φ z := by
      rw [← integral_sub hint1 hint2]
      have h7 := integral_mul_confPushTest hgc a (fun y => mi y - gdi x y)
      rw [← hχa, haφ] at h7
      rw [← h7]
      exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)
    have hτi : (∫ z, mi z * τ m x z) = ∫ z, mi z * χ x z := by rw [hτχ m x hx]
    have hhfi : (∫ z, hf m x z) = ∫ z, gdi x z * χ x z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show gdi x z * χ' m x z = _
      rw [hχ']
      simp only [if_pos hx]
    have hmass : (Δ x : ℝ) * p.r * mass φ = ∫ z, (Δ x : ℝ) * p.r * φ z := by
      rw [integral_const_mul]
      rfl
    have hsum : (∫ z, mi z * τ m x z) + c m x =
        ∫ z, ((mi (gg z) - gdi x (gg z)) * φ z + (Δ x : ℝ) * p.r * φ z + gdj x z * φ z) := by
      have h7 : (∫ z, ((mi (gg z) - gdi x (gg z)) * φ z + (Δ x : ℝ) * p.r * φ z
            + gdj x z * φ z)) =
          (∫ z, (mi (gg z) - gdi x (gg z)) * φ z) + (∫ z, (Δ x : ℝ) * p.r * φ z)
            + ∫ z, gdj x z * φ z := by
        rw [integral_add (hint3.fun_add hint5) hint4, integral_add hint3 hint5]
      rw [h7, ← hchg, ← hmass, hτi, hc]
      simp only [hhfi]
      ring
    rw [hsum]
    unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (mi (gg z) - gdi x (gg z)) * φ z + (Δ x : ℝ) * p.r * φ z + gdj x z * φ z =
      (d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b (p.C+p.P) (u x) z * φ z
    by_cases h0 : φ z = 0
    · simp only [h0, mul_zero, add_zero]
    have hzA : z ∈ A x := hsubA (subset_tsupport _ h0)
    rw [← add_mul, ← add_mul]
    congr 1
    set y := gg z with hydef
    have hy : y ∈ D := hgm hzA
    have hRy : R y = z := hinv.2 hzA
    have hFL := forward_logs hWc z hzA
    change logRatio (A x) gg (u x) z = -logRatio D R (-(u x : ℝ)) y ∧
      logDeriv (A x) gg (u x) z = -logDeriv D R (-(u x : ℝ)) y at hFL
    have habc : vj x + -(u x : ℝ) = vi x := by
      rw [(hFje x hxS).1, (hFie x hxS).1, ← hu]
      ring
    have hC := diskLogs_comp (hdlj x) hRl (hdli x) (hFj x).1 hRd hbij.injOn hRm hR0 hFeq habc
      y hy
    rw [hRy] at hC
    have hw : (d.Z j x).2.2 = (d.e x).word p (d.s j x) (d.turn j x) := rfl
    have hT := (Tail (d.e x) hc0 (d.s j x) (d.turn j x) (u x) p).2.2.1
    change (d.tail j x).atCut ((d.e x).word p (d.s j x) (d.turn j x)) (u x) =
      (d.e x).word p (d.s j x + u x) (d.turn j x) at hT
    rw [hu] at hT
    have hPh := (Phase hp.1 (d.e x) (d.s i x) (d.turn i x) (d.turn j x) (p.C+p.P)).2 y
    have hstr := (Reciprocal hp (d.e x) hc0 (d.s j x) (d.turn j x)).2.2.1
    have hsm : (d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b (p.C+p.P) (u x) z =
        ((d.e x).word p (d.s i x) (d.turn j x)).harmonic p.q (p.C+p.P) y
          + p.a * (logRatio (A x) gg (u x) z).im - p.σ * (logDeriv (A x) gg (u x) z).im
          + p.b * (logRatio (A x) gg (u x) z).re := by
      rw [hw]
      unfold Radial.survivorMean
      rw [hT, hstr]
      rfl
    have hΔr : (Δ x : ℝ) = ((d.turn i x - d.turn j x : ℤ) : ℝ) := by rw [hΔx]
    have hmiy : mi y = ((d.e x).word p (d.s i x) (d.turn j x)).harmonic p.q (p.C+p.P) y
        - (Δ x : ℝ) * p.r := by
      rw [hmi, hΔr]
      exact hPh
    rw [hsm, hmiy, hFL.1, hFL.2, hgdj, hgdi]
    simp only
    rw [← hC.1, ← hC.2]
    simp only [Complex.add_im, Complex.add_re, Complex.neg_im, Complex.neg_re]
    ring
  filter_upwards [ae_all_iff.2 key, hS0ae] with x hx hxS hsub
  obtain ⟨hFeq, -, hWc0⟩ := htrans x hxS
  have hWc : ContinuousOn (fun r : ℝ => (d.tail j x).W r.toNNReal) (Icc 0 (u x : ℝ)) :=
    (hWc0.comp continuous_real_toNNReal).continuousOn
  set R := (d.tail j x).inv (u x) with hRdef
  set gg := (d.tail j x).g (u x) with hggdef
  have hbij : BijOn R D (A x) := RadGen.bijOn_radialInv hWc
  have hinv : InvOn gg R D (A x) := RadGen.invOn_radial hWc
  have hAD : A x ⊆ D := fun _ h => IGBlueprint.Lib.RadSew.radialDomain_subset_D h
  have hgm : MapsTo gg (A x) D := (IGBlueprint.Lib.N21_1Pair.radialMap_conformal hWc).2.mapsTo
  have hgA : ContinuousOn gg (A x) :=
    (IGBlueprint.Lib.N21_1Pair.radialMap_conformal hWc).1.continuousOn
  have hcpt : IsCompact (gg '' tsupport (φ : ℂ → ℝ)) :=
    φ.hasCompactSupport.image_of_continuousOn (hgA.mono hsub)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, gg '' tsupport (φ : ℂ → ℝ) ⊆ (Km m : Set ℂ) := by
    have h1 : gg '' tsupport (φ : ℂ → ℝ) ⊆ ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact hgm (hsub hz)
    obtain ⟨r, hr1, h2⟩ := exists_lt_subset_ball hcpt.isClosed h1
    have hr2 : gg '' tsupport (φ : ℂ → ℝ) ⊆ closedBall 0 r := h2.trans ball_subset_closedBall
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr1)
    refine ⟨m, hr2.trans (closedBall_subset_closedBall ?_)⟩
    have h1 : 1/((m:ℝ)+2) ≤ 1/((m:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine hx m ⟨hxS, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzA : z ∈ A x := hsub hz
  refine ⟨gg z, hm (mem_image_of_mem gg hz), ?_⟩
  have h1 := hFeq (hgm hzA)
  rw [Function.comp_apply] at h1
  rw [h1]
  exact congrArg (Fj x) (hinv.2 hzA)

end IGBlueprint.Lib.N34_2
