import IGBlueprint.Lib.N11_1FinCur
import IGBlueprint.Lib.N11_1FinLev
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N7_1Norm

/-! # Node 11.1: words with the same heights have the same coupling -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinWord

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N11_1FinCur IGBlueprint.Lib.N11_1FinLev
open IGBlueprint.Lib.N2_2Integrand (filt meanD integrand goodSet drvW drvζ)
open IGBlueprint.Lib.N2_2Adapt (testPk pkW)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N4_1Diff (Ev ilimF ilimF_spec)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

theorem mean_congr {k : ℝ} {w w' : Word} (hh : w.heights k = w'.heights k) :
    EqOn (w.mean k) (w'.mean k) QuantumZipper.H := by
  have h1 := N4_1.mean_spec' k w
  have h2 := N4_1.mean_spec' k w'
  rw [← hh] at h2
  exact Impl.eqOn_of_isBoundedHarmonicExtension (S := w.marks ∪ w'.marks)
    ((N4_1.marks_finite w).union (N4_1.marks_finite w'))
    ⟨h2.1, h2.2.1, fun x hx => h2.2.2 x fun h => hx (Or.inr h)⟩
    ⟨h1.1, h1.2.1, fun x hx => h1.2.2 x fun h => hx (Or.inl h)⟩

theorem meanD_congr {k : ℝ} {w w' : Word} (hh : w.heights k = w'.heights k) (φ : HTest) :
    meanD w k φ = meanD w' k φ := by
  rw [N2_2Integrand.meanD_apply, N2_2Integrand.meanD_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show w.mean k z * φ z = w'.mean k z * φ z
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · rw [mean_congr hh (φ.tsupport_subset hz)]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w w' : Word} {P : Measure Ω}
  {F F' : Filtration ℝ≥0 mΩ} {X X' : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem poisson_congr {a b : Drive} {u : ℝ≥0} (hl : b.life = a.life)
    (hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → b.W t = a.W t) (z : ℂ) :
    chordPoisson a u z = chordPoisson b u z := by
  by_cases hu : (u : ℝ≥0∞) < a.life
  · obtain ⟨v, huv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hu
    have huv' : (u : ℝ) < v := by exact_mod_cast huv
    have hd' : EqOn a.realDriver b.realDriver (Icc 0 (v : ℝ)) := fun s hs =>
      (hW _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hv)).symm
    have hd : EqOn a.realDriver b.realDriver (Icc 0 (u : ℝ)) :=
      hd'.mono (Icc_subset_Icc_right huv'.le)
    have h1 : a.centered u z = b.centered u z := Ito.fwdMap_congr_of_eqOn hd
    have h2 : a.hull u = b.hull u := by
      show QuantumZipper.fwdHull a.realDriver u = QuantumZipper.fwdHull b.realDriver u
      exact N2_2Green.fwdHull_congr u.2 huv' hd'
    unfold chordPoisson
    rw [h1, h2, hl]
  · unfold chordPoisson
    rw [ite_eq_right fun h => hu h.1, ite_eq_right fun h => hu (hl ▸ h.1)]

theorem pkW_max (X : Ω → Stage) (G : Set Ω) (u : ℝ) (z : ℂ) (ω : Ω) :
    pkW (drvW X) (drvζ X) G u (z, ω) = pkW (drvW X) (drvζ X) G (max u 0) (z, ω) := by
  have h : ENNReal.ofReal (max u 0) = ENNReal.ofReal u := by
    rcases le_total u 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  unfold pkW
  simp only [max_eq_left (le_max_right u 0)]
  have e : (ω ∈ G ∧ ENNReal.ofReal u < drvζ X ω ∧ z ∈ QuantumZipper.H) ↔
      (ω ∈ G ∧ ENNReal.ofReal (max u 0) < drvζ X ω ∧ z ∈ QuantumZipper.H) := by rw [h]
  by_cases h1 : ω ∈ G ∧ ENNReal.ofReal u < drvζ X ω ∧ z ∈ QuantumZipper.H
  · exact (ite_eq_left h1).trans (ite_eq_left (e.1 h1)).symm
  · exact (ite_eq_right h1).trans (ite_eq_right fun h2 => h1 (e.2 h2)).symm

theorem integrand_congr (hE : Ev k w P F X β) (hE' : Ev k w' P F' X' β)
    (hl : ∀ ω, (X' ω).life = (X ω).life)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X' ω).W t = (X ω).W t) (φ : HTest) :
    ∀ᵐ ω ∂P, integrand P X φ ω = integrand P X' φ ω := by
  have h1 := (N4_1Diff.goodSet_spec hE).2.1
  have h2 := (N4_1Diff.goodSet_spec hE').2.1
  filter_upwards [hW, (mem_ae_iff.2 h1 : goodSet P X ∈ ae P),
    (mem_ae_iff.2 h2 : goodSet P X' ∈ ae P)] with ω h3 h4 h5
  funext u
  show -testPk (drvW X) (drvζ X) (goodSet P X) φ ω u =
    -testPk (drvW X') (drvζ X') (goodSet P X') φ ω u
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) =
    φ z * pkW (drvW X') (drvζ X') (goodSet P X') u (z, ω)
  congr 1
  rw [pkW_max, pkW_max X']
  have h6 := N2_2Integrand.chordPoisson_eq_pkW X (goodSet P X) h4 (le_max_right u 0) z
  have h7 := N2_2Integrand.chordPoisson_eq_pkW X' (goodSet P X') h5 (le_max_right u 0) z
  have h8 := poisson_congr (a := (X ω).toDrive) (b := (X' ω).toDrive) (u := (max u 0).toNNReal)
    (hl ω) h3 z
  rw [h6, h7] at h8
  exact neg_injective h8

theorem ilimF_congr (hE : Ev k w P F X β) (hE' : Ev k w' P F' X' β)
    (hl : ∀ ω, (X' ω).life = (X ω).life)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X' ω).W t = (X ω).W t)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F' P) τ)
    (φ : HTest) : ilimF hE hτ φ =ᵐ[P] ilimF hE' hτ' φ := by
  refine tendstoInMeasure_ae_unique (ilimF_spec hE hτ φ).2.2 ?_
  refine (ilimF_spec hE' hτ' φ).2.2.congr' (Eventually.of_forall fun n => ?_)
    (ae_eq_refl _)
  filter_upwards [integrand_congr hE hE' hl hW φ] with ω h
  have e : ∀ i, coef (integrand P X' φ) n i ω = coef (integrand P X φ) n i ω := fun i => by
    unfold coef
    rw [show integrand P X' φ ω = integrand P X φ ω from h.symm]
  unfold predSum elemSum
  simp only [e]

/-! ### Finite stops before the lifetime -/

theorem stop_life (hE : Ev k w P F X β) (n : ℕ) :
    IsStoppingTime (filt F P)
      fun ω => (((min (X ω).life (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have h1 : IsStoppingTime (filt F P) fun ω => (X ω).life := by
    intro t
    have h2 := N4_1Diff.adaptedBefore_drv hE t univ MeasurableSet.univ
    have e : {ω | (X ω).life ≤ (t : ℝ≥0∞)} = {ω | (t : ℝ≥0∞) < drvζ X ω ∧ drvW X t ω ∈ univ}ᶜ := by
      ext ω
      simp [drvζ]
    exact e ▸ h2.compl
  have h2 := h1.min_const (n : ℝ≥0)
  have e : (fun ω => (((min (X ω).life (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞)) =
      fun ω => min (X ω).life ((n : ℝ≥0) : ℝ≥0∞) := by
    funext ω
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)),
      ENNReal.coe_natCast]
  rw [e]
  exact h2

/-- The path cut at a stop is known at the stop. -/
theorem measurable_cut (hE : Ev k w P F X β) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, (X ω).generated) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) :
    ∃ c : Ω → Curve, Measurable[hσ.measurableSpace] c ∧
      ∀ ω, (X ω).generated → c ω = (cutSt (X ω) (σ ω)).path := by
  refine ⟨fun ω => Curve.ofRaw (PathMeasurable.raw
    (N4_1Cut.stopSt (N4_1Cut.stopF (fun t => N4_1Hit.etaC X t ω) (σ ω)) (σ ω))), ?_, ?_⟩
  · exact (CurveBorel.continuous_ofRaw.measurable.comp PathMeasurable.measurable_raw).comp
      (measurable_stopped_stage hE hXm hreg hσ)
  · intro ω h
    have hη : Continuous (X ω).η := N4_3Start.eta_continuous h
    have e : (fun t => N4_1Hit.etaC X t ω) = (X ω).η := funext fun t => N4_1Hit.etaC_eq hη t
    show Curve.ofRaw (PathMeasurable.raw
      (N4_1Cut.stopSt (N4_1Cut.stopF (fun t => N4_1Hit.etaC X t ω) (σ ω)) (σ ω))) = _
    rw [e]
    exact (N4_1Cut.path_stopSt hη (σ ω)).symm

/-- **The law of the path and the field from the characters at the finite stops.** -/
theorem law_eq (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered) (hG : Good k w P F X β)
    (hG' : Good k w' P F' X' β) (hf : filt F' P = filt F P) (hη : ∀ ω, (X' ω).η = (X ω).η)
    (hl : ∀ ω, (X' ω).life = (X ω).life)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X' ω).W t = (X ω).W t)
    (hh : w.heights k = w'.heights k) : paired k w = paired k w' := by
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hE := ev_of_good hG
  have hE' := ev_of_good hG'
  have hreg : ∀ᵐ ω ∂P, (X ω).generated := hG.reg.mono fun _ h => h.2
  have hreg' : ∀ᵐ ω ∂P, (X' ω).generated := hG'.reg.mono fun _ h => h.2
  obtain ⟨ρ, hρp, hρ1, hρl, hρ⟩ := exists_kernel hk hw hG
  obtain ⟨ρ', hρp', hρ1', hρl', hρ'⟩ := exists_kernel hk hw' hG'
  set σ : ℕ → Ω → ℝ≥0 := fun n ω => (min (X ω).life (n : ℝ≥0∞)).toNNReal with hσdef
  have hσ : ∀ n, IsStoppingTime (filt F P) fun ω => ((σ n ω : ℝ≥0) : ℝ≥0∞) := stop_life hE
  have hσ' : ∀ n, IsStoppingTime (filt F' P) fun ω => ((σ n ω : ℝ≥0) : ℝ≥0∞) := fun n => by
    rw [hf]; exact hσ n
  have hsl : ∀ n ω, ((σ n ω : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life := fun n ω => by
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))]
    exact min_le_left _ _
  have hms : ∀ n, (hσ' n).measurableSpace = (hσ n).measurableSpace := by
    intro n
    have : ∀ (F₁ F₂ : Filtration ℝ≥0 mΩ) (_ : F₁ = F₂) (h₁ : IsStoppingTime F₁
        fun ω => ((σ n ω : ℝ≥0) : ℝ≥0∞)) (h₂ : IsStoppingTime F₂ fun ω => ((σ n ω : ℝ≥0) : ℝ≥0∞)),
        h₁.measurableSpace = h₂.measurableSpace := by
      intro F₁ F₂ h h₁ h₂
      subst h
      rfl
    exact this _ _ hf _ _
  have hmono : ∀ {i n : ℕ}, i ≤ n → (hσ i).measurableSpace ≤ (hσ n).measurableSpace :=
    fun {i n} hin => IsStoppingTime.measurableSpace_mono _ _ fun ω => by
      refine ENNReal.coe_le_coe.2 (ENNReal.toNNReal_mono
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
        (min_le_min_left _ (by exact_mod_cast hin)))
  choose c hcm hc using fun n => measurable_cut hE hG.meas hreg (hσ n)
  have hle : ∀ n, (hσ n).measurableSpace ≤ mΩ := fun n => N2_2Integrand.stop_le (hσ n)
  have hcs : Measurable fun ω => fun n => c n ω :=
    measurable_pi_iff.2 fun n => (hcm n).mono (hle n) le_rfl
  have hpm : Measurable fun p : Ω × HField => ((fun n => c n p.1), p.2) :=
    (hcs.comp measurable_fst).prodMk measurable_snd
  -- the joint laws of the cut paths and the field
  have hjoint : ρ.map (fun p => ((fun n => c n p.1), p.2)) =
      ρ'.map (fun p => ((fun n => c n p.1), p.2)) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hpm.aemeasurable).2 hρp
    have := (Measure.isProbabilityMeasure_map_iff (μ := ρ') hpm.aemeasurable).2 hρp'
    refine ext_seq fun n S hS φ => ?_
    have hS0 := cyl_le n S hS
    have hA : MeasurableSet[(hσ n).measurableSpace] ((fun ω => fun n => c n ω) ⁻¹' S) := by
      obtain ⟨S', hS', rfl⟩ := hS
      letI := (hσ n).measurableSpace
      have : Measurable fun ω => fun i : Fin n => c i ω :=
        measurable_pi_iff.2 fun i => (hcm i).mono (hmono i.2.le) le_rfl
      exact this hS'
    have hu : Measurable fun x : (ℕ → Curve) × HField => cexp (I * ((x.2 φ : ℝ) : ℂ)) :=
      (measurable_cexp_test φ).comp measurable_snd
    rw [setIntegral_map (measurable_fst hS0) hu.aestronglyMeasurable hpm.aemeasurable,
      setIntegral_map (measurable_fst hS0) hu.aestronglyMeasurable hpm.aemeasurable]
    obtain ⟨m, hm⟩ := exists_meanAt hE (hσ n) φ
    have hm' : MeanAt hE' (σ n) (hσ' n) φ m := by
      refine ⟨by rw [hms n]; exact hm.meas, ?_⟩
      filter_upwards [hm.eq, ilimF_congr hE hE' hl hW (hσ n) (hσ' n) φ] with ω h1 h2
      rw [h1, h2, meanD_congr hh]
    refine (hρ (σ n) (hσ n) (Eventually.of_forall (hsl n)) φ m hm _ hA).trans
      (Eq.trans ?_ (hρ' (σ n) (hσ' n) (Eventually.of_forall fun ω => (hsl n ω).trans_eq
        (hl ω).symm) φ m hm' _ (by rw [hms n]; exact hA)).symm)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show charGaussian (m ω) (offCov (X ω) (σ n ω) φ) = charGaussian (m ω) (offCov (X' ω) (σ n ω) φ)
    unfold offCov Stage.track
    rw [hη ω]
  -- the full path
  have hlim : ∀ᵐ ω ∂P, limUnder atTop (fun n => c n ω) = (X ω).path := by
    filter_upwards [hreg] with ω h
    have h1 := tendsto_cutE h le_rfl
    rw [cutE_life h] at h1
    refine Tendsto.limUnder_eq (h1.congr fun n => ?_)
    exact (hc n ω h).symm
  have hpath : ∀ᵐ ω ∂P, (X' ω).path = (X ω).path := by
    filter_upwards with ω
    unfold Stage.path
    congr 1
    funext u
    unfold Stage.fromTime Stage.endPoint
    rw [hη ω, hl ω]
  have hL : Measurable fun x : (ℕ → Curve) × HField => (limUnder atTop x.1, x.2) :=
    (measurable_limU.comp measurable_fst).prodMk measurable_snd
  have key : ∀ {ρ₀ : Measure (Ω × HField)} {v : Word} {Z : Ω → Stage}, v.ordered → Measurable Z →
      ρ₀.map Prod.fst = P → ρ₀.map (fun p => (Z p.1, p.2)) = coupled k v →
      (∀ᵐ ω ∂P, (Z ω).generated) → (∀ᵐ ω ∂P, (Z ω).path = (X ω).path) →
      paired k v = (ρ₀.map (fun p => ((fun n => c n p.1), p.2))).map
        fun x => (limUnder atTop x.1, x.2) := by
    intro ρ₀ v Z hv hZ h1 h2 h3 h4
    have hZm : Measurable fun p : Ω × HField => (Z p.1, p.2) :=
      (hZ.comp measurable_fst).prodMk measurable_snd
    rw [N4_6.paired_eq_map_raw hk hv, ← h2, Measure.map_map N4_6.measurable_rawPair hZm,
      Measure.map_map hL hpm]
    refine Measure.map_congr ?_
    rw [← h1] at h3 h4 hlim
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h3,
      ae_of_ae_map measurable_fst.aemeasurable h4,
      ae_of_ae_map measurable_fst.aemeasurable hlim] with p h5 h6 h7
    show (Curve.ofRaw (PathMeasurable.raw (Z p.1)), p.2) = (limUnder atTop (fun n => c n p.1), p.2)
    rw [h7, ← h6, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h5)]
  rw [key hw hG.meas hρ1 hρl hreg (Eventually.of_forall fun _ => rfl),
    key hw' hG'.meas hρ1' hρl' hreg' hpath, hjoint]

end IGBlueprint.Lib.N11_1FinWord
