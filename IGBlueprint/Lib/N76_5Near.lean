import IGBlueprint.Lib.N76_5SeamLimit
import IGBlueprint.Lib.N76_5NearMaps
import IGBlueprint.Lib.N76_5NearSeam

/-! Lemma 76.5, the field bound around the mark. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ContDiff
open IGBlueprint IGBlueprint.N765 IGBlueprint.Lib.N76_5Seam

namespace IGBlueprint.N765

/-! ### The assembly -/

theorem continuous_smoothedAxis_joint {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun p : C(ℝ, ℝ) × ℝ => smoothedAxis φ p.1 p.2 := by
  unfold smoothedAxis
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : C(ℝ, ℝ) × ℝ) v => φ v * p.1 (p.2 + v)) ?_ 0 1
  exact (hφ.comp continuous_snd).mul ((continuous_fst.comp continuous_fst).eval
    ((continuous_snd.comp continuous_fst).add continuous_snd))

theorem prob_of_thinCone {γ W : ℝ} {P : Measure (C(ℝ, ℝ) × PlaneField)} (hP : thinCone γ W P) :
    IsProbabilityMeasure P := by
  obtain ⟨B, X, -, hB, hX, -, -, hfst, -, -⟩ := hP
  haveI : IsProbabilityMeasure B := hB.isGaussianProcess.isProbabilityMeasure
  haveI : IsProbabilityMeasure X := hX.1
  refine ⟨?_⟩
  have h := congrArg (fun μ => μ univ) hfst
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact h.trans measure_univ

set_option maxHeartbeats 800000 in
theorem nearFieldBound : NearFieldBound := by
  intro γ W P D q K hS hloops hIS hpre φ hφ ε hε
  obtain ⟨hφd, hφ0, -, hφs, hint⟩ := hφ
  by_contra hne
  push Not at hne
  haveI : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  haveI : IsProbabilityMeasure P := prob_of_thinCone hS.hP
  set J := (zipperOrientedLaw γ W).prod P with hJ
  set B := J.map D with hB
  haveI hBp : IsProbabilityMeasure B := hS.hLaw.1
  haveI hJp : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hS.hD).1 hBp
  obtain ⟨hmix, hsq⟩ := mixing_prob hS.hq
  haveI := hmix
  -- the diagonal bridges
  have hK : ∀ p ∈ square, ∃ R A, bridgeBeads γ p.1 p.2 B q R ∧ K p = R.map A ∧
      ∀ᵐ X ∂ R, diagonalWeld γ p.2 X p.1 (A X) := fun p hp => hS.hK p.1 p.2 hp.1 hp.2
  choose! R A hRb hKR hAd using hK
  obtain ⟨G, hGae, hG⟩ := hIS γ W hS.hγ hS.hW P hS.hP D hS.hD hS.hWeld hS.hField hS.hLaw
  have hHH : ∀ p, ∃ H : Set BeadSequence, p ∈ square → (∀ᵐ D' ∂(R p), D' ∈ H) ∧
      ∀ D' ∈ H, ∀ E, weldsWith γ p.2 D' p.1 (A p D') E → ∃ h : PlaneField,
        NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h) ∧
        (∀ n, (D' n).1 ∈ Ioo 0 p.1 → (E n).pullsField γ (A p D') h) ∧
        ∀ x ∈ G, ∀ s ∈ Ioo 0 p.1, bridgeConfiguration s (D x) = bridgeConfiguration s D' →
        ∀ (m n : ℕ) (x₀ yL yR : ℝ), (D' m).1 < s → (D x n).1 = (D' m).1 →
          OverlapAt γ D' m x₀ yL yR →
          let U' := connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0)
          let U := connectedComponentIn (overlapLoop (D x n).2 yL yR)ᶜ (pt 0)
          ∃ f : SphereMap, IsUniformization f U' U ∧ f (pt 0) = pt 0 ∧
            (∀ k i, (D' k).1 = (D x i).1 → (D' k).1 ≤ (D' m).1 → ∀ z ∈ closure stripArea,
              (E k).strip (pt z) ∈ closure U' →
                f ((E k).strip (pt z)) = (D x i).2.strip (pt z)) ∧
            FieldAgrees γ 1 f U' h x.2.2 := by
    intro p
    by_cases hp : p ∈ square
    · obtain ⟨H, hH⟩ := hG p.1 p.2 hp.1 hp.2 q hS.hq (R p) (hRb p hp) (A p) (hAd p hp)
      exact ⟨H, fun _ => hH⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose H hH using hHH
  -- the cone sample
  set D' := hS.hD.mk D with hD'
  have hD'm : Measurable D' := hS.hD.measurable_mk
  have htimes : ∀ᵐ x ∂J, Function.Injective (fun n => (D x n).1) ∧ ∀ n, 0 < (D x n).1 := by
    obtain ⟨-, N, -, h, -⟩ := hS.hLaw
    exact ae_of_ae_map hS.hD h
  have hrad : ∀ᵐ om ∂J, ∀ y : ℚ, om.2.2 (radT hφd hφs y)
      = smoothedAxis φ om.2.1 y + quantumQ γ * (y + ∫ v, v * φ v) := by
    have h0 : ∀ᵐ a ∂P, ∀ y : ℚ, a.2 (radT hφd hφs y)
        = smoothedAxis φ a.1 y + quantumQ γ * (y + ∫ v, v * φ v) :=
      ae_all_iff.2 fun y => ae_radial_reading hφd hφs hS.hP hint y
    exact Measure.quasiMeasurePreserving_snd.ae h0
  set Fact : Curve × C(ℝ, ℝ) × PlaneField → Prop := fun om =>
    om ∈ G ∧ D om = D' om ∧ weldedSeam γ (D om) om.1 ∧ (∀ n, ((D om n).2).geometry om.1) ∧
      (Function.Injective (fun n => (D om n).1) ∧ ∀ n, 0 < (D om n).1) ∧
      ∀ y : ℚ, om.2.2 (radT hφd hφs y)
        = smoothedAxis φ om.2.1 y + quantumQ γ * (y + ∫ v, v * φ v) with hFact
  have hFact_ae : ∀ᵐ om ∂J, Fact om := by
    filter_upwards [hGae, hS.hD.ae_eq_mk, hS.hWeld, hS.hField, htimes, hrad]
      with om h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, fun n => (h4 n).1.1, h5, h6⟩
  set N0 : Set (Curve × C(ℝ, ℝ) × PlaneField) := toMeasurable J {om | ¬ Fact om} with hN0
  have hN00 : J N0 = 0 := by
    rw [hN0, measure_toMeasurable]
    exact ae_iff.1 hFact_ae
  set GS : Set MarkedConeSample := {x | x.1 ∉ N0 ∧ x.2 ∈ Icc (1:ℝ) 2} with hGS
  have hGSm : MeasurableSet GS :=
    ((measurableSet_toMeasurable _ _).compl.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  have hGSf : ∀ x ∈ GS, Fact x.1 := fun x hx => by
    by_contra h
    exact hx.1 (subset_toMeasurable _ _ h)
  set U1 : Measure ℝ := normalize (volume.restrict (Icc (1:ℝ) 2)) with hU1
  have hU1v : (volume.restrict (Icc (1:ℝ) 2)) = U1 := by
    have h : (volume.restrict (Icc (1:ℝ) 2)) univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    rw [hU1, normalize, h, inv_one, one_smul]
  haveI : IsProbabilityMeasure U1 := ⟨by
    rw [← hU1v, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  have hmk : marked γ W P = J.prod U1 := rfl
  haveI : IsProbabilityMeasure (marked γ W P) := by rw [hmk]; infer_instance
  have hGSae : ∀ᵐ x ∂marked γ W P, x ∈ GS := by
    rw [hmk]
    have h1 : ∀ᵐ om ∂J, om ∉ N0 := measure_eq_zero_iff_ae_notMem.1 hN00
    have h2 : ∀ᵐ l ∂U1, l ∈ Icc (1:ℝ) 2 := by
      rw [← hU1v]
      exact ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae h2)
  have hac : ∀ r, conditioned γ W P D r ≪ marked γ W P := fun r => by
    have h1 : conditioned γ W P D r ≪ (marked γ W P).restrict (event γ r D) :=
      Measure.smul_absolutelyContinuous
    exact h1.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hcond : ∀ r, IsFiniteMeasure (conditioned γ W P D r) ∧
      (conditioned γ W P D r ≠ 0 → IsProbabilityMeasure (conditioned γ W P D r)) := by
    intro r
    set m := (marked γ W P).restrict (event γ r D) with hm
    have e : conditioned γ W P D r = (m univ)⁻¹ • m := rfl
    by_cases h0 : m univ = 0
    · have : m = 0 := Measure.measure_univ_eq_zero.1 h0
      have e0 : conditioned γ W P D r = 0 := by rw [e, this, smul_zero]
      rw [e0]
      exact ⟨inferInstance, fun h => absurd rfl h⟩
    · have hp : IsProbabilityMeasure (conditioned γ W P D r) := ⟨by
        rw [e, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      exact ⟨inferInstance, fun _ => hp⟩
  -- the mark, measurably
  set mm' : MarkedConeSample → ℝ := fun x =>
    -Real.log ‖value (x.1.1.run (markSum γ (x.2/2) (D' x.1)))‖ with hmm'
  have hmm'm : Measurable mm' := by
    have h1 : Measurable fun x : MarkedConeSample => markSum γ (x.2/2) (D' x.1) :=
      measurable_markSum γ (hD'm.comp measurable_fst) (measurable_snd.div_const 2)
    have hA : Measurable fun x : MarkedConeSample => x.1.1 := measurable_fst.comp measurable_fst
    have h2 : Measurable fun x : MarkedConeSample =>
        x.1.1.run (markSum γ (x.2/2) (D' x.1)) := by
      have e : (fun x : MarkedConeSample => x.1.1.run (markSum γ (x.2/2) (D' x.1))) =
          fun x => x.1.1.rep (projIcc 0 1 zero_le_one (markSum γ (x.2/2) (D' x.1))) := by
        funext x
        exact IGBlueprint.Lib.N17_2Window.run_eq _ _
      rw [e]
      have h3 : Measurable fun x : MarkedConeSample => x.1.1.rep :=
        IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
      have h4 : Measurable fun x : MarkedConeSample =>
          projIcc (0:ℝ) 1 zero_le_one (markSum γ (x.2/2) (D' x.1)) :=
        continuous_projIcc.measurable.comp h1
      exact measurable_eval_raw h3 h4
    exact (Real.measurable_log.comp (measurable_value_sph.comp h2).norm).neg
  -- the bad set
  set S : Set (MarkedConeSample × ℕ) := {x | ∃ y : ℚ,
    (y:ℝ) ∈ Icc (mm' x.1 - 1) (mm' x.1 + 1) ∧ (x.2:ℝ)+1 < |smoothedAxis φ x.1.1.2.1 y|} with hSd
  have hSm : MeasurableSet S := by
    have e : S = ⋃ y : ℚ, ({x | mm' x.1 - 1 ≤ (y:ℝ)} ∩ {x | (y:ℝ) ≤ mm' x.1 + 1}) ∩
        {x | (x.2:ℝ)+1 < |smoothedAxis φ x.1.1.2.1 y|} := by
      ext x
      simp only [hSd, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_Icc]
    rw [e]
    refine MeasurableSet.iUnion fun y => ?_
    have h1 : Measurable fun x : MarkedConeSample × ℕ => mm' x.1 := hmm'm.comp measurable_fst
    have h2 : Measurable fun x : MarkedConeSample × ℕ => (x.2:ℝ)+1 :=
      ((measurable_from_top (f := fun n : ℕ => (n:ℝ))).comp measurable_snd).add_const 1
    have h3 : Measurable fun x : MarkedConeSample × ℕ => |smoothedAxis φ x.1.1.2.1 y| := by
      have hc : Continuous fun a : C(ℝ, ℝ) => smoothedAxis φ a y :=
        (continuous_smoothedAxis_joint hφd.continuous).comp
          (continuous_id.prodMk continuous_const)
      have ha : Measurable fun x : MarkedConeSample × ℕ => x.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      exact continuous_abs.measurable.comp (hc.measurable.comp ha)
    exact ((measurableSet_le (h1.sub_const 1) measurable_const).inter
      (measurableSet_le measurable_const (h1.add_const 1))).inter (measurableSet_lt h2 h3)
  -- the choice of radii
  set κc : ℕ → ℝ := fun j => 1 - 1/((j:ℝ)+2) with hκc
  have hκI : ∀ j, κc j ∈ Ioo (0:ℝ) 1 := by
    intro j
    have h2 : (2:ℝ) ≤ (j:ℝ)+2 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    have h3 : 1/((j:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le two_pos h2
    have h4 : (0:ℝ) < 1/((j:ℝ)+2) := by positivity
    constructor <;> simp only [hκc] <;> linarith
  have hκt : Tendsto κc atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun j => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have := h1.const_sub 1
    rwa [sub_zero] at this
  have hev : ∀ j, ∀ᶠ r in atTop,
      AEMeasurable (markedPrefix γ r (κc j) D) (conditioned γ W P D r) ∧
      tv ((conditioned γ W P D r).map (markedPrefix γ r (κc j) D))
        (Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q)) < (1/2 : ℝ)^(j+1) := by
    intro j
    obtain ⟨h1, -, h3⟩ := hpre (κc j) (hκI j)
    exact h1.and (h3.eventually_lt_const (by positivity))
  have hchoose : ∀ j : ℕ, ∃ r : ℝ,
      ENNReal.ofReal ε < conditioned γ W P D r {x | ¬ nearBound γ ((j:ℝ)+1) φ (D x.1) x} ∧
      AEMeasurable (markedPrefix γ r (κc j) D) (conditioned γ W P D r) ∧
      tv ((conditioned γ W P D r).map (markedPrefix γ r (κc j) D))
        (Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q)) < (1/2 : ℝ)^(j+1) := fun j =>
    ((hne ((j:ℝ)+1) (by positivity)).and_eventually (hev j)).exists
  choose rr hbig hP using hchoose
  -- the diagonal prefixes
  set ν : ℕ → Measure ((ℝ × ℝ) × Measure BeadPt) := fun j =>
    Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q) with hν
  have hdm : ∀ j, AEMeasurable (diagonalPrefix γ (κc j) B q) (mixing q) := fun j =>
    (hpre (κc j) (hκI j)).2.1
  have hdiag : ∀ j, ∀ p ∈ square, diagonalPrefix γ (κc j) B q p =
      (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) := by
    intro j p hp
    have hp1 : (0:ℝ) < p.1 := lt_of_lt_of_le one_pos hp.1.1
    have ht : κc j * p.1 ∈ Ioo 0 p.1 :=
      ⟨mul_pos (hκI j).1 hp1, by
        have := mul_lt_mul_of_pos_right (hκI j).2 hp1
        rwa [one_mul] at this⟩
    have h1 := (hRb p hp).2.2 _ ht
    have h2 : (weight B (prefixDensity γ q p.1 (κc j * p.1) (p.2, p.2))).map
        (bridgeConfiguration (κc j * p.1)) =
        (R p).map (bridgeConfiguration (κc j * p.1)) := h1.symm
    unfold diagonalPrefix
    rw [h2, Measure.map_map measurable_prodMk_left (measurable_bridge _)]
    rfl
  have hdp : ∀ j p, p ∈ square → IsProbabilityMeasure (diagonalPrefix γ (κc j) B q p) := by
    intro j p hp
    haveI := (hRb p hp).1
    rw [hdiag j p hp]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_prodMk_left.comp (measurable_bridge _)).aemeasurable).2 inferInstance
  have hνp : ∀ j, IsProbabilityMeasure (ν j) := by
    intro j
    constructor
    show (Measure.bind (mixing q) (diagonalPrefix γ (κc j) B q)) univ = 1
    rw [Measure.bind_apply MeasurableSet.univ (hdm j)]
    rw [lintegral_congr_ae (g := fun _ => 1)
      (hsq.mono fun p hp => (hdp j p hp).measure_univ)]
    simp
  -- the conditioned laws
  set μ : ℕ → Measure MarkedConeSample := fun j => conditioned γ W P D (rr j) with hμ
  set Φ : (ℝ × ℝ) × Measure BeadPt → (ℝ × ℝ) × (ℕ × Option ℚ → ℝ≥0∞) :=
    Prod.map id (code γ) with hΦ
  have hΦm : Measurable Φ := measurable_id.prodMap (measurable_code γ)
  have htv : ∀ j, (∀ A0, MeasurableSet A0 →
      |((μ j).map (markedPrefix γ (rr j) (κc j) D)).real A0 - (ν j).real A0| ≤ (1/2 : ℝ)^(j+1)) ∧
      IsProbabilityMeasure (μ j) := by
    intro j
    haveI := (hcond (rr j)).1
    haveI := hνp j
    haveI : IsFiniteMeasure (μ j) := (hcond (rr j)).1
    obtain ⟨h1, h2⟩ := of_tv_lt (hP j).2
    refine ⟨h1, (hcond (rr j)).2 fun h0 => ?_⟩
    have h3 : (1/2 : ℝ)^(j+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
    refine h2 h3 ?_
    show (conditioned γ W P D (rr j)).map _ = 0
    rw [h0, Measure.map_zero]
  haveI : ∀ j, IsProbabilityMeasure (μ j) := fun j => (htv j).2
  have hcX : ∀ j, AEMeasurable (fun x => Φ (markedPrefix γ (rr j) (κc j) D x)) (μ j) := fun j =>
    hΦm.comp_aemeasurable (hP j).1
  set cX : ℕ → MarkedConeSample → (ℝ × ℝ) × (ℕ × Option ℚ → ℝ≥0∞) := fun j => (hcX j).mk _
    with hcXdef
  set cD : ℕ → ℝ × ℝ → BeadSequence → (ℕ × Option ℚ → ℝ≥0∞) := fun j p E =>
    code γ (bridgeConfiguration (κc j * p.1) E) with hcD
  have hcDm : ∀ j p, Measurable (cD j p) := fun j p =>
    (measurable_code γ).comp (measurable_bridge _)
  -- the kernels
  set dp : ℕ → ℝ × ℝ → Measure ((ℝ × ℝ) × Measure BeadPt) := fun j => (hdm j).mk _ with hdpdef
  have hdpm : ∀ j, Measurable (dp j) := fun j => (hdm j).measurable_mk
  set mm : ℕ → ℝ × ℝ → Measure (ℕ × Option ℚ → ℝ≥0∞) := fun j p =>
    ((dp j p).map Prod.snd).map (code γ) with hmm
  have hmmm : ∀ j, Measurable (mm j) := fun j =>
    (Measure.measurable_map _ (measurable_code γ)).comp
      ((Measure.measurable_map _ measurable_snd).comp (hdpm j))
  have hker : ∀ j, ∃ κ : Kernel (ℝ × ℝ) (ℕ × Option ℚ → ℝ≥0∞), IsMarkovKernel κ ∧
      ∀ᵐ p ∂mixing q, κ p = (R p).map (cD j p) := by
    intro j
    set T0 : Set (ℝ × ℝ) := {p | mm j p univ = 1} with hT0
    have hT0m : MeasurableSet T0 :=
      measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (hmmm j))
        measurable_const
    set k : ℝ × ℝ → Measure (ℕ × Option ℚ → ℝ≥0∞) := fun p =>
      if p ∈ T0 then mm j p else Measure.dirac (fun _ => 0) with hk
    have hkm : Measurable k := Measurable.ite hT0m (hmmm j) measurable_const
    refine ⟨⟨k, hkm⟩, ⟨fun p => ?_⟩, ?_⟩
    · show IsProbabilityMeasure (k p)
      simp only [hk]
      split_ifs with h
      · exact ⟨h⟩
      · infer_instance
    · filter_upwards [hsq, (hdm j).ae_eq_mk] with p hp he
      haveI := (hRb p hp).1
      have e1 : mm j p = (R p).map (cD j p) := by
        have e2 : dp j p = (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) :=
          he.symm.trans (hdiag j p hp)
        have e3 : (dp j p).map Prod.snd = (R p).map (bridgeConfiguration (κc j * p.1)) := by
          have hg : Measurable fun E => (p, bridgeConfiguration (κc j * p.1) E) :=
            measurable_prodMk_left.comp (measurable_bridge _)
          rw [e2, Measure.map_map measurable_snd hg]
          rfl
        simp only [hmm]
        rw [e3, Measure.map_map (measurable_code γ) (measurable_bridge _)]
        rfl
      have h1 : p ∈ T0 := by
        show mm j p univ = 1
        rw [e1, Measure.map_apply (hcDm j p) MeasurableSet.univ, preimage_univ, measure_univ]
      show k p = _
      simp only [hk, if_pos h1, e1]
  choose κk hκm hκ using hker
  haveI := hκm
  have hcomp : ∀ j, mixing q ⊗ₘ κk j = (ν j).map Φ := by
    intro j
    ext A0 hA0
    have hbd : ν j = Measure.bind (mixing q) (dp j) :=
      Measure.bind_congr_right (hdm j).ae_eq_mk
    rw [Measure.compProd_apply hA0, Measure.map_apply hΦm hA0, hbd,
      Measure.bind_apply (hΦm hA0) (hdpm j).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hsq, (hdm j).ae_eq_mk, hκ j] with p hp he hk
    have e2 : dp j p = (R p).map (fun E => (p, bridgeConfiguration (κc j * p.1) E)) :=
      he.symm.trans (hdiag j p hp)
    rw [hk, e2, Measure.map_apply (hcDm j p) (measurable_prodMk_left hA0),
      Measure.map_apply (f := fun E => (p, bridgeConfiguration (κc j * p.1) E))
        (measurable_prodMk_left.comp (measurable_bridge _)) (hΦm hA0)]
    rfl
  have hτ : ∀ j A0, MeasurableSet A0 →
      |((μ j).map (cX j)).real A0 - (mixing q ⊗ₘ κk j).real A0| ≤ (1/2 : ℝ)^(j+1) := by
    intro j A0 hA0
    have e1 : (μ j).map (cX j) = ((μ j).map (markedPrefix γ (rr j) (κc j) D)).map Φ := by
      rw [AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable (hP j).1]
      exact Measure.map_congr (hcX j).ae_eq_mk.symm
    rw [e1, hcomp j]
    simp only [measureReal_def, Measure.map_apply hΦm hA0]
    exact (htv j).1 _ (hΦm hA0)
  have hτs : Summable fun j : ℕ => (1/2 : ℝ)^(j+1) := by
    have := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
    simpa [pow_succ'] using this
  -- good samples, with the index carried along
  set Bd : ℕ → Set MarkedConeSample := fun j =>
    toMeasurable (μ j) {x | ¬ Φ (markedPrefix γ (rr j) (κc j) D x) = cX j x} with hBd
  have hBd0 : ∀ j, μ j (Bd j) = 0 := fun j => by
    simp only [hBd, measure_toMeasurable]
    exact ae_iff.1 (hcX j).ae_eq_mk
  set Good : ℕ → Set MarkedConeSample := fun j => GS \ Bd j with hGood
  have hGoodm : ∀ j, MeasurableSet (Good j) := fun j =>
    hGSm.diff (measurableSet_toMeasurable _ _)
  have hGoodae : ∀ j, ∀ᵐ x ∂μ j, x ∈ Good j := fun j => by
    have h1 : ∀ᵐ x ∂μ j, x ∈ GS := (hac (rr j)).ae_le hGSae
    exact h1.and (measure_eq_zero_iff_ae_notMem.1 (hBd0 j))
  have hpair : ∀ j : ℕ, Measurable fun x : MarkedConeSample => (x, j) := fun j =>
    measurable_prodMk_right
  set μ' : ℕ → Measure (MarkedConeSample × ℕ) := fun j => (μ j).map (fun x => (x, j)) with hμ'
  haveI : ∀ j, IsProbabilityMeasure (μ' j) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hpair j).aemeasurable).2 inferInstance
  have hlim : Tendsto (fun j => ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂μ' j) atTop
      (𝓝 (∫ p, ∫ _ : BeadSequence, (0:ℝ) ∂(R p) ∂mixing q)) := by
    refine tendsto_of_prefix (mixing q) R (hsq.mono fun p hp => (hRb p hp).1) μ'
      (fun j x => cX j x.1) (fun j => (hcX j).measurable_mk.comp measurable_fst)
      cD hcDm κk hκ (fun j => (1/2 : ℝ)^(j+1)) hτs ?_
      (S.indicator fun _ => (1:ℝ)) (measurable_const.indicator hSm) 1 ?_
      (fun j => {x | x.2 = j ∧ x.1 ∈ Good j}) ?_ ?_ (fun _ _ => 0) (fun _ => measurable_const) ?_
    · intro j A0 hA0
      have e : (μ' j).map (fun x => cX j x.1) = (μ j).map (cX j) := by
        rw [hμ']
        exact Measure.map_map ((hcX j).measurable_mk.comp measurable_fst) (hpair j)
      rw [e]
      exact hτ j A0 hA0
    · intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, abs_one]
      · rw [indicator_of_notMem hx, abs_zero]
        exact zero_le_one
    · exact fun j => (measurableSet_eq_fun measurable_snd measurable_const).inter
        (measurable_fst (hGoodm j))
    · intro j
      refine (ae_map_iff (hpair j).aemeasurable ((measurableSet_eq_fun measurable_snd
        measurable_const).inter (measurable_fst (hGoodm j)))).2 ?_
      exact (hGoodae j).mono fun x hx => ⟨rfl, hx⟩
    filter_upwards [hsq] with p hp
    haveI := (hRb p hp).1
    have hp1 : (0:ℝ) < p.1 := lt_of_lt_of_le one_pos hp.1.1
    have hp2 : (0:ℝ) < p.2 := lt_of_lt_of_le one_pos hp.2.1
    have hlo := hloops γ W p.1 p.2 hS.hγ hS.hW hp.1 hp.2 B q hS.hLaw hS.hq (R p) (hRb p hp)
      (A p) (hAd p hp)
    filter_upwards [(hRb p hp).2.1, hAd p hp, (hH p hp).1, hlo] with E hE hEd hEH hEl
    intro x hx
    obtain ⟨j0, hj0⟩ := eventually_atTop.1 hx
    rw [← tendsto_add_atTop_iff_nat j0]
    set y : ℕ → MarkedConeSample := fun j => (x (j+j0)).1 with hy
    set sj : ℕ → ℝ := fun j => κc (j+j0) * p.1 with hsj
    have hxj : ∀ j, (x (j+j0)).2 = j+j0 ∧ y j ∈ Good (j+j0) := fun j =>
      (hj0 (j+j0) (Nat.le_add_left _ _)).1
    have hy1 : ∀ j, y j ∈ GS := fun j => (hxj j).2.1
    have hy2 : ∀ j, Φ (markedPrefix γ (rr (j+j0)) (κc (j+j0)) D (y j)) = (p, cD (j+j0) p E) := by
      intro j
      have h2 : cX (j+j0) (y j) = (p, cD (j+j0) p E) := (hj0 (j+j0) (Nat.le_add_left _ _)).2
      have h3 : Φ (markedPrefix γ (rr (j+j0)) (κc (j+j0)) D (y j)) = cX (j+j0) (y j) := by
        by_contra h
        exact (hxj j).2.2 (subset_toMeasurable _ _ h)
      rw [h3]
      exact h2
    have hbt : ∀ j, beadTime γ (rr (j+j0)) (D (y j).1) (y j).2 = p.1 ∧ (y j).2 = p.2 := by
      intro j
      have h := congrArg Prod.fst (hy2 j)
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨hmass, hinj⟩ := hE
    obtain ⟨hAp, Eb, hEb⟩ := hEd
    have hsI : ∀ j, sj j ∈ Ioo 0 p.1 := fun j =>
      ⟨mul_pos (hκI _).1 hp1, by
        have := mul_lt_mul_of_pos_right (hκI (j+j0)).2 hp1
        rwa [one_mul] at this⟩
    have hbr : ∀ j, bridgeConfiguration (sj j) (D (y j).1) = bridgeConfiguration (sj j) E := by
      intro j
      obtain ⟨-, -, hw, hgeo, ht, -⟩ := hGSf (y j) (hy1 j)
      have hc : code γ (bridgeConfiguration (sj j) (D (y j).1)) =
          code γ (bridgeConfiguration (sj j) E) := by
        have h := congrArg Prod.snd (hy2 j)
        have h' : code γ (bridgeConfiguration
            (κc (j+j0) * beadTime γ (rr (j+j0)) (D (y j).1) (y j).2) (D (y j).1)) =
            cD (j+j0) p E := h
        rw [(hbt j).1] at h'
        exact h'
      have hm : ∀ s : Side, sideMass γ E s (Ioo 0 (sj j)) ≠ ⊤ := fun s => by
        refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_le_of_eq ?_ (hmass s))
        exact sideMass_mono γ E s (Ioo_subset_Ioo_right (hsI j).2.le)
      have hs2 : sj j ≤ 2 := (hsI j).2.le.trans hp.1.2
      refine eq_of_code hc (bridge_piece_ne_top γ _ E (hm .left) (hm .right))
        (bridge_compl_piece γ _ hs2 E fun n hn => ?_)
        (bridge_compl_piece γ _ hs2 _ fun n _ => cone_len_ne_zero hw hgeo ht n)
      exact diag_len_ne_zero hEb hinj ⟨hn.1, hn.2.trans (hsI j).2⟩
    have hfin : sideMass γ E .left (Ioo 0 p.1) = ENNReal.ofReal p.2 := hmass .left
    obtain ⟨nk, x0, yL, yR, hnk, hmono, htend, hov, hloop⟩ := hEl Eb hEb
    have hsT : Tendsto sj atTop (𝓝 p.1) := by
      have := (hκt.comp (tendsto_add_atTop_nat j0)).mul_const p.1
      rwa [one_mul] at this
    obtain ⟨h, hNS, -, hh⟩ := (hH p hp).2 E hEH Eb hEb
    have hagree : ∀ j m n x₀ yL' yR', (E m).1 < sj j → (D (y j).1 n).1 = (E m).1 →
        OverlapAt γ E m x₀ yL' yR' →
        let U' := connectedComponentIn (overlapLoop (Eb m) yL' yR')ᶜ (pt 0)
        let U := connectedComponentIn (overlapLoop (D (y j).1 n).2 yL' yR')ᶜ (pt 0)
        ∃ g : SphereMap, IsUniformization g U' U ∧ g (pt 0) = pt 0 ∧
          FieldAgrees γ 1 g U' h (y j).1.2.2 ∧
          ∀ k i, (E k).1 = (D (y j).1 i).1 → (E k).1 ≤ (E m).1 → ∀ z ∈ closure stripArea,
            (Eb k).strip (pt z) ∈ closure U' →
              g ((Eb k).strip (pt z)) = (D (y j).1 i).2.strip (pt z) := by
      intro j m n x₀ yL' yR' hm hn ho
      obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
        hh (y j).1 (hGSf (y j) (hy1 j)).1 (sj j) (hsI j) (hbr j) m n x₀ yL' yR' hm hn ho
      exact ⟨g, hg1, hg2, hg4, hg3⟩
    obtain ⟨R0, C, -, -, hbound⟩ := smoothedAxis_bound_of_univalent hφd hφs hφ0 hint
      (quantumQ γ) h hNS 1 one_ne_zero
    obtain ⟨m, x₀, y₀, hUo, hKU, hmaps⟩ := seam_maps γ p.1 p.2 hp2 E Eb (A p E) hEb hAp hinj
      hfin nk x0 yL yR hnk hmono htend hov hloop (fun j => (y j).1.1) (fun j => D (y j).1)
      (fun j => (hGSf (y j) (hy1 j)).2.2.1) (fun j => (hGSf (y j) (hy1 j)).2.2.2.1)
      (fun j => (hGSf (y j) (hy1 j)).2.2.2.2.1) sj (fun j => (hsI j).2) hsT hbr
      (fun j U' g => FieldAgrees γ 1 g U' h (y j).1.2.2) hagree R0
    refine tendsto_const_nhds.congr' ?_
    have hCj : ∀ᶠ j : ℕ in atTop, C ≤ (j:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop C
    filter_upwards [hmaps, hCj] with j hj hC
    obtain ⟨f, V0, -, hFA, hFd, hFi, hF0, hmark⟩ := hj
    refine (indicator_of_notMem (fun hmem => ?_) _).symm
    obtain ⟨t, ht, hbad⟩ := hmem
    set U' := connectedComponentIn (overlapLoop (Eb m) x₀ y₀)ᶜ (pt 0) with hU'
    set Vw : Window := win {z : ℂ | pt z ∈ U' ∧ z ≠ 0} with hVw
    have hVo : IsOpen {z : ℂ | pt z ∈ U' ∧ z ≠ 0} :=
      (hUo.preimage OnePoint.continuous_coe).inter isOpen_ne
    have hVp : points Vw = {z : ℂ | pt z ∈ U' ∧ z ≠ 0} := hVo.interior_eq
    have hsub : ball (0:ℂ) R0 ⊆ {z : ℂ | pt z ∈ U'} := fun z hz =>
      hKU ⟨z, ball_subset_closedBall hz, rfl⟩
    have hsubV : points Vw ⊆ {z : ℂ | pt z ∈ U'} := by
      rw [hVp]
      exact fun z hz => hz.1
    have hdrift : (fun z => quantumQ γ*Real.log ‖deriv (localCoord f) z‖ - 2/γ*Real.log 1)
        = fun z => quantumQ γ * Real.log ‖deriv (localCoord f) z‖ := by
      funext z
      rw [Real.log_one, mul_zero, sub_zero]
    unfold FieldAgrees at hFA
    rw [hdrift] at hFA
    have hb := hbound (localCoord f) Vw (y j).1.2.2 (y j).1.2.1 ∅ finite_empty
      (empty_disjoint _) (by rw [hVp]; exact fun z hz => hz.2)
      (by rw [hVp]; exact fun z hz => ⟨hsub hz.1, hz.2⟩)
      (hFd.mono hsub) (hFi.mono hsub)
      (by rw [sdiff_empty]; exact hFd.mono hsubV) (by rw [sdiff_empty]; exact hFi.mono hsubV)
      hF0 hFA (hGSf (y j) (hy1 j)).2.2.2.2.2
    have hm' : mm' (y j) = -Real.log ‖localCoord f 1‖ := by
      obtain ⟨-, hDD, hw, hgeo, htm, -⟩ := hGSf (y j) (hy1 j)
      have hl : 0 < (y j).2/2 := by rw [(hbt j).2]; linarith
      have e : markSum γ ((y j).2/2) (D' (y j).1) = markClock γ (D (y j).1) ((y j).2/2) := by
        rw [← hDD]
        exact markSum_eq hl ⟨hw, hgeo⟩ htm
      show -Real.log ‖value ((y j).1.1.run (markSum γ ((y j).2/2) (D' (y j).1)))‖ = _
      rw [e, (hbt j).2, hmark]
    have ht' : (t:ℝ) ∈ Icc (mm' (y j) - 1) (mm' (y j) + 1) := ht
    rw [hm'] at ht'
    have h1 := hb t ht'
    have h2 : ((x (j+j0)).2 : ℝ) + 1 < |smoothedAxis φ (y j).1.2.1 t| := hbad
    rw [(hxj j).1, Nat.cast_add] at h2
    have h3 := Nat.cast_nonneg (α := ℝ) j0
    linarith
  -- the contradiction
  have hge : ∀ j, ε ≤ ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂μ' j := by
    intro j
    rw [integral_indicator_const (1:ℝ) hSm, smul_eq_mul, mul_one, measureReal_def]
    have h1 : ENNReal.ofReal ε ≤ μ' j S := by
      show ENNReal.ofReal ε ≤ (μ j).map (fun x => (x, j)) S
      rw [Measure.map_apply (hpair j) hSm]
      refine (hbig j).le.trans (measure_mono_ae ?_)
      have h2 : ∀ᵐ x ∂μ j, x ∈ GS := (hac (rr j)).ae_le hGSae
      filter_upwards [h2] with x hx hb
      change ¬ nearBound γ ((j:ℝ)+1) φ (D x.1) x at hb
      show (x, j) ∈ S
      obtain ⟨-, hDD, hw, hgeo, htm, -⟩ := hGSf x hx
      have hl : 0 < x.2/2 := by have := hx.2.1; linarith
      have e : markSum γ (x.2/2) (D' x.1) = markClock γ (D x.1) (x.2/2) := by
        rw [← hDD]
        exact markSum_eq hl ⟨hw, hgeo⟩ htm
      have em : -Real.log ‖value (x.1.1.run (markClock γ (D x.1) (x.2/2)))‖ = mm' x := by
        simp only [hmm', e]
      unfold nearBound at hb
      simp only [em, not_forall, not_le, exists_prop] at hb
      obtain ⟨z, hz, hzb⟩ := hb
      have hcont : Continuous fun t => |smoothedAxis φ x.1.2.1 t| :=
        ((continuous_smoothedAxis_joint hφd.continuous).comp
          (continuous_const.prodMk continuous_id)).abs
      have hopen : IsOpen {t : ℝ | (j:ℝ)+1 < |smoothedAxis φ x.1.2.1 t|} :=
        isOpen_lt continuous_const hcont
      have hne' : ({t : ℝ | (j:ℝ)+1 < |smoothedAxis φ x.1.2.1 t|} ∩
          Ioo (mm' x - 1) (mm' x + 1)).Nonempty := by
        have hzc : z ∈ closure (Ioo (mm' x - 1) (mm' x + 1)) := by
          rw [closure_Ioo (by linarith : mm' x - 1 ≠ mm' x + 1)]
          exact hz
        exact (_root_.mem_closure_iff.1 hzc) _ hopen hzb
      obtain ⟨t, ht1, ht2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
        (hopen.inter isOpen_Ioo) hne'
      exact ⟨t, Ioo_subset_Icc_self ht2, ht1⟩
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_ofReal hε.1.le] at h3
  have h0 := ge_of_tendsto' hlim hge
  simp only [integral_zero] at h0
  exact absurd hε.1 (not_lt.2 h0)

end IGBlueprint.N765
