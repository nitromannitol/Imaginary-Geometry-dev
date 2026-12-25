import MoT.S07N4
import MoT.S03F1
import MoT.Sk11Def

/-!
# 11.S1: the stopped driver of the chord and the reverse driver read backwards

* `stage_facts`: regularity of almost every chord `SLE_k(w-2;0)`; `lastVisit_eq`: the two words for the last visit agree;
* `exists_known`: the reverse driver read backwards from `T`, with `T`, is known from the filtration;
* `slit_field_law_aux`: 11.S1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S11S1

open Anc Sk07 Sk11

/-! ## The chord -/

/-- Almost every chord `SLE_k(w-2;0)` has a continuous driver from `0`, with its force point on the left. -/
theorem stage_facts {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent (w - 2) 0), Continuous a.W ∧ a.W 0 = 0 ∧ ∀ t, a.V .left 0 t ≤ a.W t := by
  have hγ0 := hγ.1
  have hk : ordinary (γ ^ 2) := ⟨by positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hw0 : 0 < w := lt_trans (by positivity) hw
  have hword : OneForce .left (w - 2) (.adjacent (w - 2) 0) := by
    simpa [Side.select] using OneForce.adjacent (s := .left) (ρ := w - 2)
  have hleg := S07N4.legal_oneForce (by linarith) hword
  have hready := Lib.N5_2.ready_of_legal hleg
  have hfacts := Lib.N7_2Fin.ae_facts hk hready
  obtain ⟨e, X, ⟨hXm, ⟨F, B₀, hP₀, hE⟩, -⟩, -, hmap⟩ := Lib.N2_6.isStageLaw_stageLaw hk.1 hready.1
  rw [← hmap] at hfacts ⊢
  have hF : ∀ᵐ ω ∂e.law, ∀ n, (X ω).V .left 0 (TopologicalSpace.denseSeq ℝ≥0 n) ≤ (X ω).W (TopologicalSpace.denseSeq ℝ≥0 n) := by
    filter_upwards [ae_of_ae_map hXm.aemeasurable hfacts, hE.2.2.2.2] with ω h1 h2 n
    have := (S07N4.fwd_of_path hγ0 hword (h1.2.2.2.2.2 hleg) h1.1 h2).side (TopologicalSpace.denseSeq ℝ≥0 n)
    simp only [Side.sign] at this
    linarith
  have hS : MeasurableSet {a : Stage | ∀ n, a.V .left 0 (TopologicalSpace.denseSeq ℝ≥0 n) ≤ a.W (TopologicalSpace.denseSeq ℝ≥0 n)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (Lib.StageMarkov.stV _ _ _) (Lib.StageMarkov.stW _)
  filter_upwards [hfacts, (ae_map_iff hXm.aemeasurable hS).2 hF] with a h1 h2
  refine ⟨h1.1.1, h1.2.2.2.1, fun t => ?_⟩
  have hcl : IsClosed {t | a.V .left 0 t ≤ a.W t} := isClosed_le (h1.1.2.1 _ _) h1.1.1
  exact hcl.closure_subset_iff.2 (range_subset_iff.2 h2) (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)

/-- The time of §11.2 is that of 7.4 with the side `left` and `z₀ = 1`. -/
theorem lastVisit_eq {a : Stage} (hV : ∀ t, a.V .left 0 t ≤ a.W t) : lastVisit a = lastAt .left 1 a := by
  unfold lastVisit lastAt
  congr 1; ext t
  simp only [mem_ofPred_eq, abs_of_nonpos (sub_nonpos.2 (hV t)), neg_sub]

/-- From the data of 7.4 to those of §11: the driver, and the time. -/
def fstData (q : ℝ≥0 × (ℝ≥0 → ℝ × ℝ)) : (ℝ≥0 → ℝ) × ℝ≥0 := (fun t => (q.2 t).1, q.1)

theorem measurable_fstData : Measurable fstData :=
  (measurable_pi_iff.2 fun t => measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)).prodMk measurable_fst

/-- The first coordinate of `revPath` is `S07A.revDrive`. -/
theorem fstData_rev (U V : ℝ≥0 → ℝ) (T : ℝ≥0) :
    fstData (T, revPath U V T) = (fun v : ℝ≥0 => S07A.revDrive (fun t => U t.toNNReal) 0 T v, T) := by
  refine Prod.ext (funext fun t => ?_) rfl
  have h : T - min t T = (0 + ((T : ℝ) - 0 - min (max (t : ℝ) 0) ((T : ℝ) - 0))).toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (min_le_right _ _), Real.coe_toNNReal _ (by simp), NNReal.coe_min, max_eq_left t.coe_nonneg]
    ring_nf
  simp only [fstData, revPath, S07A.revDrive, QuantumZipper.B2.vrev, h]
  simp

/-! ## The reverse driver is known from the filtration -/

/-- A process of the filtration, almost surely continuous up to `T`, read backwards from `T`, has a version which is measurable for the
whole filtration. (Null sets belong to the filtration.) -/
theorem exists_known {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hnull : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A) {U : ℝ≥0 → Ω → ℝ} (hU : ∀ t, Measurable[𝓕 t] (U t)) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ => U t.toNNReal ω) (Icc 0 (T ω))) :
    ∃ D : Ω → (ℝ≥0 → ℝ) × ℝ≥0, Measurable[⨆ t, 𝓕 t] D ∧
      D =ᵐ[P] fun ω => (fun t => U (T ω - min t (T ω)) ω - U (T ω) ω, T ω) := by
  have hle : (⨆ t, 𝓕 t) ≤ mΩ := iSup_le 𝓕.le
  have hTm : Measurable[⨆ t, 𝓕 t] T := by
    let _ : MeasurableSpace Ω := ⨆ t, 𝓕 t
    refine measurable_of_Iic fun c => ?_
    have h1 := le_iSup (fun t => 𝓕 t) c _ (hT c)
    simp only [WithTop.coe_le_coe] at h1
    exact h1
  have hae : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ ω ∂P.trim hle, p ω := fun {p} hp => by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
    have hN' : MeasurableSet[⨆ t, 𝓕 t] N := le_iSup (fun t => 𝓕 t) 0 _ (hnull N hNm hN0)
    exact ae_iff.2 (measure_mono_null hN (by rw [trim_measurableSet_eq hle hN', hN0]))
  let F : Ω → HalfPath := fun ω => Lev.toC fun t => U (min t (T ω)) ω
  have hcont : ∀ᵐ ω ∂P, Continuous fun t => U (min t (T ω)) ω := by
    filter_upwards [hc] with ω h
    have h1 : Continuous fun t : ℝ≥0 => U (((min t (T ω) : ℝ≥0) : ℝ).toNNReal) ω :=
      h.comp_continuous (f := fun t : ℝ≥0 => ((min t (T ω) : ℝ≥0) : ℝ)) (by fun_prop) fun t =>
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    simpa only [Real.toNNReal_coe] using h1
  have hF : AEMeasurable[⨆ t, 𝓕 t] F (P.trim hle) :=
    @S04B4.aemeasurable_toC Ω (⨆ t, 𝓕 t) (P.trim hle) (fun t ω => U (min t (T ω)) ω)
      (fun t => @S07N4.aemeasurable_stop Ω (⨆ t, 𝓕 t) (P.trim hle) U (fun t => (hU t).mono (le_iSup (fun t => 𝓕 t) t) le_rfl) T hTm (hae hc) t)
      (hae hcont)
  let G : HalfPath × ℝ≥0 → (ℝ≥0 → ℝ) × ℝ≥0 := fun q => (fun t => q.1 (q.2 - min t q.2) - q.1 q.2, q.2)
  have hG : Measurable G := by
    refine (measurable_pi_iff.2 fun t => ?_).prodMk measurable_snd
    exact (S07N4.continuous_evalP.measurable.comp (measurable_fst.prodMk (measurable_snd.sub (measurable_const.min measurable_snd)))).sub
      (S07N4.continuous_evalP.measurable.comp (measurable_fst.prodMk measurable_snd))
  have hF' : F =ᵐ[P] hF.mk F := ae_eq_of_ae_eq_trim hF.ae_eq_mk
  refine ⟨fun ω => G (hF.mk F ω, T ω), hG.comp (Measurable.prodMk hF.measurable_mk hTm), ?_⟩
  filter_upwards [hF', hcont] with ω h1 h2
  rw [← h1]
  refine Prod.ext (funext fun t => ?_) rfl
  simp only [G, F, S04L2.toC_apply h2, min_self, min_eq_left (tsub_le_self : T ω - min t (T ω) ≤ T ω)]

/-! ## 11.S1 -/

open scoped Classical in
theorem slit_field_law_aux : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w),
    AEMeasurable stoppedDrive (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) ∧
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0)
      (G : Ω → HField), Anc7.Driver γ (γ ^ 2 + 2 - w) P 𝓕 B U V T ∧ (∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = -1) ∧
      (∀ᵐ ω ∂P, 0 < T ω ∧ V (T ω) ω = U (T ω) ω ∧ ∀ t < T ω, V t ω < U t ω) ∧
      Measurable G ∧ S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) P G ∧
      Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P ∧
      HasLawOn P (fun ω => ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G ω))
        (((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map stoppedDrive).prod
          (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))) := by
  intro γ w hγ hw
  have hflat := S03F1.isGaussField_pin .half S03F1.semi_pin.1
  have hν : IsProbabilityMeasure (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) := (S03F1.isGauss_id.2 hflat).prob
  obtain ⟨Ω, mΩ, P, 𝓕, B, U, V, T, y, hP, hK, hy, hi⟩ :=
    S07N4.exists_killed hγ hw one_pos .left (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))
  obtain ⟨G, hGm, hyG⟩ := hy.1
  have hGl : P.map G = gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi) := by
    rw [← hy.2]; exact (Measure.map_congr hyG).symm
  have hword : OneForce .left (w - 2) (.adjacent (w - 2) 0) := by
    simpa [Side.select] using OneForce.adjacent (s := .left) (ρ := w - 2)
  have hid := (S07N4.reversed_driver hγ hw one_pos hword hK).comp measurable_fstData
  have hst : fstData ∘ (fun a : Stage => (lastAt .left 1 a, fwdPath .left a (lastAt .left 1 a))) =ᵐ[stageLaw (γ ^ 2) (.adjacent (w - 2) 0)]
      stoppedDrive := by
    filter_upwards [stage_facts hγ hw] with a ha
    simp only [Function.comp_apply, fstData, fwdPath, stoppedDrive, lastVisit_eq ha.2.2]
  have hstm : AEMeasurable stoppedDrive (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) := hid.aemeasurable_snd.congr hst
  have hiG : Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P := by
    refine (Indep_iff _ _ _).2 fun t₁ t₂ h₁ h₂ => ?_
    obtain ⟨A, hA, rfl⟩ := h₂
    have e1 : P (G ⁻¹' A) = P (y ⁻¹' A) := measure_congr (by
      filter_upwards [hyG] with ω h; exact propext (by simp only [mem_preimage, h]))
    have e2 : P (t₁ ∩ G ⁻¹' A) = P (t₁ ∩ y ⁻¹' A) := measure_congr (by
      filter_upwards [hyG] with ω h; exact propext (by simp only [mem_inter_iff, mem_preimage, h]))
    rw [e1, e2]
    exact (Indep_iff _ _ _).1 hi.symm t₁ _ h₁ ⟨A, hA, rfl⟩
  obtain ⟨D, hDm, hDe⟩ := exists_known hK.driver.filt.null hK.driver.adaptedU hK.driver.stop (hK.driver.marked.mono fun ω h => h.contU)
  have hle : (⨆ t, 𝓕 t) ≤ mΩ := iSup_le 𝓕.le
  have hrev : (fstData ∘ fun ω => (T ω, revPath (U · ω) (V · ω) (T ω))) =
      fun ω => (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω) := funext fun ω => fstData_rev _ _ _
  rw [hrev] at hid
  have hD : HasLawOn P (fun ω => (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω))
      ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map stoppedDrive) :=
    ⟨hid.aemeasurable_fst, by rw [hid.map_eq]; exact Measure.map_congr hst⟩
  have hind : IndepFun (fun ω => (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω)) G P := by
    have h1 : IndepFun D G P := indep_of_indep_of_le_left hiG hDm.comap_le
    refine h1.congr (hDe.trans (Eventually.of_forall fun ω => ?_)) (ae_eq_refl _)
    exact fstData_rev (U · ω) (V · ω) (T ω)
  refine ⟨hstm, Ω, mΩ, P, 𝓕, B, U, V, T, G, hK.driver, ?_, ?_, hGm, ?_, hiG, hD.1.prodMk hGm.aemeasurable, ?_⟩
  · filter_upwards [hK.startU, hK.startV] with ω h1 h2
    exact ⟨h1, by rw [h2]; simp [Side.sign]⟩
  · filter_upwards [hK.startU, hK.startV, hK.hit, hK.driver.marked] with ω h1 h2 h3 h4
    have h2' : V 0 ω = -1 := by rw [h2]; simp [Side.sign]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (T ω) := ⟨le_rfl, (T ω).2⟩
    refine ⟨pos_iff_ne_zero.2 fun e => ?_, h3.1, fun t ht => lt_of_le_of_ne ?_ (h3.2 t ht)⟩
    · have := h3.1; rw [e, h1, h2'] at this; norm_num at this
    · rcases h4.side with h | h
      · have := h 0 h0
        simp only [Anc7.line, Real.toNNReal_zero, h1, h2'] at this
        norm_num at this
      · have := h t ⟨t.2, NNReal.coe_le_coe.2 ht.le⟩
        simp only [Anc7.line, Real.toNNReal_coe] at this
        linarith
  · exact (S03F1.isGauss_iff_law hGm.aemeasurable).2 (by rw [hGl]; exact hflat)
  · rw [(indepFun_iff_map_prod_eq_prod_map_map hD.1 hGm.aemeasurable).1 hind, hGl, hD.2]

end MoT.S11S1
