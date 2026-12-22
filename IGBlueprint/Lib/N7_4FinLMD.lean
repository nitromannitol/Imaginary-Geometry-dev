import IGBlueprint.Lib.N7_4FinLMC
import IGBlueprint.Lib.N7_4FinY

/-!
# Node 7.4: the pair law for two lines from one point

`fst_exists`: the law of the first line and of the second line in its pocket. `zero_law`: this law is the pair
law, given that the two orders agree on the cut lines (`Agr`) and given the two restarts (`YCut`, `MCut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (WK WK_eq Cls realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word}

/-- The root of the second line in the pocket of a good first line. -/
theorem zero_root (hk : ordinary k) (h : St k s w 0) {c : Curve} (hL : Line c) (hg : c ∈ Gd s) :
    (pk s c).chart (realPt 0) = realPt 0 ∧ (wdOf k (hin k s w c) 0).ready ∧ Cls k s (wdOf k (hin k s w c) 0) := by
  have h1 : (pk s c).chart (realPt 0) = realPt 0 := by
    rw [realPt_zero]
    exact (side1_pk hL hg).ends.1
  have h2 : 0 ≤ s.sign * 0 := (mul_zero _).ge
  exact ⟨h1, (inner_ready hk h.low hL hg h1 h2).2 (N8_1Fin.cum_of_ready h.out s),
    (inner_gen hk h.low hL hg h1 h2).1⟩

/-- The law of the second line, given the first one. -/
def inK (k : ℝ) (s : Side) (w : Word) : Kernel Curve Curve where
  toFun c := (WK k (iw k s w 0 c)).map fun h => (two k s w 0 (c, h)).2
  measurable' := by
    have hf : Measurable fun p : Curve × HField => (two k s w 0 p).2 := measurable_snd.comp measurable_two
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : ∀ c : Curve, ((WK k (iw k s w 0 c)).map fun h => (two k s w 0 (c, h)).2) B =
        ((WK k).comap (iw k s w 0) (measurable_iw 0)) c (Prod.mk c ⁻¹' ((fun p => (two k s w 0 p).2) ⁻¹' B)) :=
      fun c => Measure.map_apply (hf.comp measurable_prodMk_left) hB
    simp only [h1]
    exact Kernel.measurable_kernel_prodMk_left (hf hB)

instance : IsMarkovKernel (inK k s w) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    ((measurable_snd.comp measurable_two).comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

/-- **The law of the first line and of the second line in its pocket.** -/
theorem fst_exists (hk : ordinary k) (h : St k s w 0) :
    ∃ J : Measure (Curve × Curve), IsFiniteMeasure J ∧ FstLaw k s w 0 J := by
  have hp := prob_chordal hk h.rdy
  have hG := measurableSet_gd s
  refine ⟨(chordal k w).restrict (Gd s) ⊗ₘ inK k s w, inferInstance,
    fun c => if c ∈ Gd s then inK k s w c else 0, fun Ψ hΨ => ?_, ?_⟩
  · rw [lint_comp hΨ, ← lintegral_indicator hG]
    refine lintegral_congr fun c => ?_
    beta_reduce
    by_cases hc : c ∈ Gd s
    · rw [indicator_of_mem hc, ite_eq_left hc]
    · rw [indicator_of_notMem hc, ite_eq_right hc, lintegral_zero_measure]
  · filter_upwards [ae_line' hk h.rdy] with c hL
    refine ⟨fun hc => ite_eq_right hc, fun hc => ?_⟩
    obtain ⟨hx, hr, hC⟩ := zero_root hk h hL hc
    refine ⟨0, (mul_zero _).ge, hx, (ite_eq_left hc).trans ?_⟩
    have hiw := iw_eq hk.1 hL hc hx (w := w)
    have hf := fibre_facts hk hL hc hx hr hC
    have hE := pkc_emb hL hc hx
    show (WK k (iw k s w 0 c)).map (fun h => (two k s w 0 (c, h)).2) = _
    rw [← hiw] at hr ⊢
    set v := iw k s w 0 c
    have hLv := ae_line' hk hr
    have hgm := meas_graph hk.1 hr.1
    have hcl : IsCompact (closure half) := isClosed_closure.isCompact
    have h8 : AEMeasurable (fun A : Curve => A.map (pkc s 0 c)) (chordal k v) :=
      N17_2Chart.aemeasurable_map hcl hE.cont (by filter_upwards [hLv] with A hA using hA.sub)
    have h7 : (chordal k v).map (fun A => A.map ((pk s c).chart ∘ aff 1 0)) =
        (chordal k v).map fun A => A.map (pkc s 0 c) :=
      Measure.map_congr (by
        filter_upwards [hLv] with A hA using (N17_2Chart.map_congr hA.sub (pkc_eq hL hc hx)).symm)
    rw [h7, WK_eq hk hr.1]
    rw [← chordal_map hk.1 hr.1] at h8 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable h8 hgm.aemeasurable]
    exact Measure.map_congr (hf.mono fun g hg => congrArg Prod.snd hg.2.1)

/-- **The pair law at `e = 0`.** -/
theorem zero_law (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (hm : MCut k) (h : St k s w 0)
    (hA : ∀ J J₂, IsFiniteMeasure J → FstLaw k s w 0 J → ExtF k s w 0 J₂ → Agr k s w J J₂) :
    ∃ J, PairLaw k s w 0 J := by
  obtain ⟨J, hfin, hJ⟩ := fst_exists hk h
  obtain ⟨J₂, hJ₂⟩ := ext_kernelF hk (mul_zero _).ge h
  refine ⟨J, hfin, hJ, J₂, hJ₂.1, hJ₂.2.1, fun Ψ hΨ => ?_, hJ₂.2.2.mono fun Y hY => ?_⟩
  · simp only [aff_zero', N1_1.map_id]
    exact lim_ae hk h41 hy hm h hJ₂ (hA J J₂ hfin hJ hJ₂) hΨ
  · obtain ⟨a, h1, h2, -, h3, h4⟩ := hY
    by_cases hF : N7_3Fin.Fit s (oword k s w 0) a
    · obtain ⟨o, h5⟩ := h4 hF
      exact .inr ⟨a, o, h1, h2, hF, h5⟩
    · exact .inl (h3 hF)

end IGBlueprint.Lib.N7_4Fin
