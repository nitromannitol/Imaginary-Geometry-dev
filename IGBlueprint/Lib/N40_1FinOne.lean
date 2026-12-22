import IGBlueprint.Lib.N40_1FinHist
import IGBlueprint.Lib.N4_1Kernel
import IGBlueprint.Lib.N4_1AdaptStop

/-!
# Node 40.1: the character of the field on an event of the history at a fixed time

`Lam q w t E φ` is the integral of `e^{i h(φ)}` over the event that the coupled stage of `w` is alive
at `t` with history in `E`. Read on any good evolution of `w` it is the integral over the event of
the Gaussian character with mean `m - J` and variance the Green form off the trace, where `J` is the
limit of the predictable sums (`lam_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N4_1Hit
open IGBlueprint.Lib.N2_2Integrand (vcov filt refμ meanD refμ_map_fst meanD_apply)
open IGBlueprint.Lib.N4_1Diff (Ev)
open InteractingSLE.Coupling (filtrationFst)

/-- The tested law on an event of the history. -/
def Lam (q : ℝ) (w : Word) (t : ℝ≥0) (E : Set Hst) (φ : HTest) : ℂ :=
  ∫ p in {p : Stage × HField | p.1 ∈ Alv t E}, cexp (I * ((p.2 φ : ℝ) : ℂ)) ∂(coupled q w)

/-- The time `t` or the lifetime. -/
def stopL {Ω : Type} (t : ℝ≥0) (X : Ω → Stage) (ω : Ω) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (X ω).life).toNNReal

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem coe_stopL (t : ℝ≥0) (X : Ω → Stage) (ω : Ω) :
    ((stopL t X ω : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) (X ω).life :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

omit mΩ in
theorem stopL_le (t : ℝ≥0) (X : Ω → Stage) (ω : Ω) : ((stopL t X ω : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life := by
  rw [coe_stopL]; exact min_le_right _ _

omit mΩ in
theorem stopL_of_lt {t : ℝ≥0} {X : Ω → Stage} {ω : Ω} (h : (t : ℝ≥0∞) < (X ω).life) :
    stopL t X ω = t := by
  rw [stopL, min_eq_left h.le, ENNReal.toNNReal_coe]

theorem isStoppingTime_stopL (hC : Ev q w P F X β) (t : ℝ≥0) :
    IsStoppingTime (filt F P) fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞) := by
  have h2 := InteractingSLE.Ito.isStoppingTime_lifetime (N4_1Diff.adaptedBefore_drv hC)
  have h1 : IsStoppingTime (filt F P) fun _ : Ω => ((t : ℝ≥0) : WithTop ℝ≥0) :=
    isStoppingTime_const _ t
  have h := h1.min h2
  have e : (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) = fun ω => min (t : ℝ≥0∞) (X ω).life :=
    funext fun ω => coe_stopL t X ω
  rw [e]
  exact h

theorem measurableSet_alive (hC : Ev q w P F X β) (t : ℝ≥0) :
    MeasurableSet[filt F P t] {ω | (t : ℝ≥0∞) < (X ω).life} := by
  have h := N4_1Diff.adaptedBefore_drv hC t univ MeasurableSet.univ
  have e : {ω | (t : ℝ≥0∞) < (X ω).life} = {ω | (t : ℝ≥0∞) < N2_2Integrand.drvζ X ω ∧
      N2_2Integrand.drvW X t ω ∈ univ} := by ext ω; exact (and_iff_left (mem_univ _)).symm
  rw [e]
  exact h

/-- An event known at `t` on which the stage is alive is known at the stop. -/
theorem measurableSet_stop_of_alive (hC : Ev q w P F X β) {t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[filt F P t] A) (hAl : A ⊆ {ω | (t : ℝ≥0∞) < (X ω).life}) :
    MeasurableSet[(isStoppingTime_stopL hC t).measurableSpace] A := by
  refine ((isStoppingTime_stopL hC t).measurableSet _).2 ⟨?_, fun s => ?_⟩
  · exact (le_iSup (fun i => filt F P i) t) _ hA
  · by_cases hs : t ≤ s
    · have e : A ∩ {ω | ((stopL t X ω : ℝ≥0) : WithTop ℝ≥0) ≤ s} = A := by
        refine inter_eq_left.2 fun ω hω => ?_
        rw [mem_ofPred_eq, stopL_of_lt (hAl hω)]
        exact WithTop.coe_le_coe.2 hs
      have h : MeasurableSet[filt F P s] (A ∩ {ω | ((stopL t X ω : ℝ≥0) : WithTop ℝ≥0) ≤ s}) := by
        rw [e]
        exact (filt F P).mono hs _ hA
      exact h
    · have e : A ∩ {ω | ((stopL t X ω : ℝ≥0) : WithTop ℝ≥0) ≤ s} = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hω
        rw [stopL_of_lt (hAl hω)]
        exact fun h => hs (WithTop.coe_le_coe.1 h)
      have h : MeasurableSet[filt F P s] (A ∩ {ω | ((stopL t X ω : ℝ≥0) : WithTop ℝ≥0) ≤ s}) := by
        rw [e]
        exact @MeasurableSet.empty _ (filt F P s)
      exact h

/-- The history event, up to a null set, as an event known at the stop. -/
theorem exists_event (hC : Ev q w P F X β) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, (X ω).generated) (t : ℝ≥0) {E : Set Hst} (hE : MeasurableSet E) :
    ∃ A : Set Ω, MeasurableSet[(isStoppingTime_stopL hC t).measurableSpace] A ∧
      A ⊆ {ω | (t : ℝ≥0∞) < (X ω).life} ∧ ∀ᵐ ω ∂P, ω ∈ A ↔ X ω ∈ Alv t E := by
  classical
  have r : RecordedDrive w X := N4_1Adapt.recorded_of_ev hC
  have hR : Regular X P := by
    filter_upwards [hC.2.1.1.2.2.2.2, hreg] with ω hp hg
    exact ⟨hp.2.2.2.1, hp.1, hg⟩
  have hle := InteractingSLE.Ito.drivingFiltration_le_usualAugmentation hC.2.1.1 r
  set G : Ω → Hst := fun ω => (fun s => if ((min t s : ℝ≥0) : ℝ≥0∞) < (X ω).life then
    (X ω).W (min t s) else 0, fun s => etaC X (min t s) ω) with hGdef
  have hGm : Measurable[filt F P t] G := by
    refine @Measurable.prodMk _ (filt F P t) _ _ _ _ _ _ ?_ ?_
    · refine @Measurable.of_eval _ _ _ (filt F P t) _ _ fun s => ?_
      refine (?_ : Measurable[filt F P (min t s)] _).mono ((filt F P).mono (min_le_left _ _)) le_rfl
      intro B hB
      have h1 := N4_1Diff.adaptedBefore_drv hC (min t s) B hB
      have h2 := (measurableSet_alive hC (min t s)).compl
      have e : (fun ω => if ((min t s : ℝ≥0) : ℝ≥0∞) < (X ω).life then (X ω).W (min t s) else 0) ⁻¹' B
          = {ω | ((min t s : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧ (X ω).W (min t s) ∈ B} ∪
            ({ω | ((min t s : ℝ≥0) : ℝ≥0∞) < (X ω).life}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
        ext ω
        by_cases h : ((min t s : ℝ≥0) : ℝ≥0∞) < (X ω).life
        · simp only [mem_preimage, ↓reduceIte, mem_union, mem_ofPred_eq, h, true_and, mem_inter_iff,
            mem_compl_iff, not_true_eq_false, false_and, or_false]
        · simp only [mem_preimage, ↓reduceIte, mem_union, mem_ofPred_eq, h, false_and, mem_inter_iff,
            mem_compl_iff, not_false_eq_true, true_and, false_or]
      rw [e]
      exact MeasurableSet.union h1 (h2.inter (MeasurableSet.const _))
    · refine @Measurable.of_eval _ _ _ (filt F P t) _ _ fun s => ?_
      exact ((adapted_etaC r hXm hR (min t s)).mono (hle _) le_rfl).mono
        ((filt F P).mono (min_le_left _ _)) le_rfl
  refine ⟨{ω | (t : ℝ≥0∞) < (X ω).life} ∩ G ⁻¹' E, ?_, inter_subset_left, ?_⟩
  · exact measurableSet_stop_of_alive hC ((measurableSet_alive hC t).inter (hGm hE)) inter_subset_left
  · filter_upwards [hreg] with ω hω
    have hη := N4_3Start.eta_continuous hω
    refine and_congr_right fun hl => ?_
    have : G ω = hist t (X ω) := by
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
      · exact ite_eq_left (lt_of_le_of_lt (by exact_mod_cast min_le_left _ _) hl)
      · exact etaC_eq hη _
    show G ω ∈ E ↔ _
    rw [this]

/-- **The character on a history event, read on a good evolution.** -/
theorem lam_eq (hq : 0 < q) (hw : w.ordered) (hG : Good q w P F X β) (t : ℝ≥0) {E : Set Hst}
    (hE : MeasurableSet E) (φ : HTest) : ∃ J V : Ω → ℝ, Measurable J ∧ Measurable V ∧
      (∀ ω, 0 ≤ V ω) ∧ (∀ᵐ ω ∂P, X ω ∈ Alv t E →
        V ω = greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)) φ φ) ∧
      TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) β
        (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞))) atTop J ∧
      Lam q w t E φ = ∫ ω in {ω | X ω ∈ Alv t E}, charGaussian (meanD w q φ - J ω)
        (V ω) ∂P := by
  have hEv := ev_of_good hG
  have hσ := isStoppingTime_stopL hEv t
  have hσl : ∀ᵐ ω ∂P, (stopL t X ω : ℝ≥0∞) ≤ (X ω).life := ae_of_all _ (stopL_le t X)
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hreg : ∀ᵐ ω ∂P, (X ω).generated := hG.reg.mono fun _ h => h.2
  obtain ⟨μ, hμp, hμ, hC⟩ := exists_coupling hq hG
  have hle : hσ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hσ
  set ρ : Measure ((Ω × HField) × HField) := refμ hC with hρ
  have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hρ1 : ρ.map Prod.fst = μ := refμ_map_fst hC
  set f : (Ω × HField) × HField → Ω := fun x => x.1.1 with hfdef
  have hf : Measurable f := measurable_fst.comp measurable_fst
  have hfP : ρ.map f = P := by
    rw [← hμ, ← hρ1, Measure.map_map measurable_fst measurable_fst]
    rfl
  have hlift : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ x ∂ρ, p (f x) := fun {p} h => by
    rw [← hfP] at h
    exact ae_of_ae_map hf.aemeasurable h
  have hS : SignedCoupling q w ρ (InteractingSLE.Coupling.filtrationFst
      (InteractingSLE.Coupling.filtrationFst F HField) HField) (fun x => X (f x))
      (fun t x => β t (f x)) fun x => x.2 :=
    ⟨hρp, N2_2Integrand.isOptionalHullCoupling_ref hC hq, hlift hEv.2.2⟩
  have hXf : Measurable fun x => (X (f x), x.2) := (hG.meas.comp hf).prodMk measurable_snd
  have hlaw : ρ.map (fun x => (X (f x), x.2)) = coupled q w :=
    coupled_unique hq hw _ ⟨⟨_, inferInstance, ρ⟩, fun x => X (f x), fun x => x.2,
      ⟨hG.meas.comp hf, ⟨_, _, hS⟩, hlift hG.reg⟩, hXf.aemeasurable, rfl⟩
  obtain ⟨J, hJ, hJI⟩ := aesm_ilimF_ev hEv hσ φ
  have hJm : Measurable J := hJ.measurable.mono hle le_rfl
  obtain ⟨A, hA, hAl, hAe⟩ := exists_event hEv hG.meas hreg t hE
  have h1 := setIntegral_ref hEv hσ hμ hC hq hreg hσl hJm hJI hA
  have hEm := measurableSet_Alv t hE
  have hV : Measurable (vcov P X (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) φ φ) :=
    (measurable_vcov_ev hEv hσ φ φ).mono hle le_rfl
  have hk : Measurable fun ω => charGaussian (meanD w q φ - J ω)
      (vcov P X (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) φ φ ω) :=
    N4_1Kernel.continuous_charGaussian.measurable.comp ((hJm.const_sub _).prodMk hV)
  refine ⟨J, _, hJm, hV, vcov_nonneg_ev hEv _ φ, ?_,
    (tendsto_predictableSum_ev hEv hσ φ).congr_right hJI, ?_⟩
  · filter_upwards [vcov_eq_greenCov_of_le hEv hq hreg hσl] with ω h3 h2
    rw [h3 φ, stopL_of_lt h2.1]
  calc Lam q w t E φ
      = ∫ x in (fun x => (X (f x), x.2)) ⁻¹' {p : Stage × HField | p.1 ∈ Alv t E},
          cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂ρ := by
        rw [Lam, ← hlaw]
        exact setIntegral_map (measurable_fst hEm)
          ((N4_1Kernel.measurable_cexp_test φ).comp measurable_snd).aestronglyMeasurable
          hXf.aemeasurable
    _ = ∫ x in f ⁻¹' A, cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂ρ := by
        refine setIntegral_congr_set ?_
        filter_upwards [hlift hAe] with x hx
        exact propext hx.symm
    _ = _ := h1
    _ = ∫ ω in A, charGaussian (meanD w q φ - J ω)
          (vcov P X (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) φ φ ω) ∂P := by
        have h2 := setIntegral_map (μ := ρ) (g := f) (hle _ hA) hk.aestronglyMeasurable
          hf.aemeasurable
        rw [hfP] at h2
        exact h2.symm
    _ = ∫ ω in {ω | X ω ∈ Alv t E}, charGaussian (meanD w q φ - J ω)
          (vcov P X (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) φ φ ω) ∂P := by
        refine setIntegral_congr_set ?_
        filter_upwards [hAe] with ω hω using propext hω

end

end IGBlueprint.Lib.N40_1Fin
