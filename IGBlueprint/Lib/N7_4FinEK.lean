import IGBlueprint.Lib.N7_4FinBA
import IGBlueprint.Lib.N7_4FinEKA
import IGBlueprint.Lib.N7_4FinEKB

/-!
# Node 7.4: the law of the first line beyond the second, as a measurable kernel

`ext_kernel`: a measurable function of the second line, which is zero when the second line does not fit and is
otherwise the law of the first line in the region beyond the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit WK WK_eq smp measurable_smp pth measurable_pth pth_eq fitSet)
open IGBlueprint.Lib.N8_1Fin (rdr Reg bk imgB measurable_imgB)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {v : Word} {e : ℝ} {a : Stage}

/-- The line of a word, sampled from the field. -/
def lnq (k : ℝ) (W : Stage → Word) (q : Stage × HField) : Curve := pth (smp k (W q.1, q.2))

theorem measurable_lnq {W : Stage → Word} (hW : Measurable W) : Measurable (lnq k W) :=
  measurable_pth.comp ((measurable_smp k).comp ((hW.comp measurable_fst).prodMk measurable_snd))

/-- The law of the image of the good lines of the word `W a` under the chart of the region. -/
def extM (k : ℝ) (s : Side) (e : ℝ) (W : Stage → Word) (a : Stage) : Measure Curve :=
  ((WK k (W a)).restrict {h | lnq k W (a, h) ∈ Gd s}).map fun h => imgB (bk (cht s e a), lnq k W (a, h))

theorem measurable_extq {W : Stage → Word} (hW : Measurable W) :
    Measurable fun q : Stage × HField => imgB (bk (cht s e q.1), lnq k W q) :=
  measurable_imgB.comp ((measurable_chB.comp measurable_fst).prodMk (measurable_lnq hW))

/-- A kernel restricted to a measurable set and mapped by a measurable function. -/
theorem measurable_push {κ : Kernel Stage HField} [IsMarkovKernel κ] {f g : Stage × HField → Curve}
    (hf : Measurable f) (hg : Measurable g) {G : Set Curve} (hG : MeasurableSet G) :
    (Measurable fun a => ((κ a).restrict {h | g (a, h) ∈ G}).map fun h => f (a, h)) ∧
      ∀ a, ((κ a).restrict {h | g (a, h) ∈ G}).map (fun h => f (a, h)) univ ≤ 1 := by
  have h2 : ∀ a, Measurable fun h => f (a, h) := fun a => hf.comp measurable_prodMk_left
  constructor
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : (fun a => ((κ a).restrict {h | g (a, h) ∈ G}).map (fun h => f (a, h)) B) =
        fun a => κ a (Prod.mk a ⁻¹' (f ⁻¹' B ∩ g ⁻¹' G)) := funext fun a => by
      rw [Measure.map_apply (h2 a) hB, Measure.restrict_apply (h2 a hB)]
      rfl
    rw [h1]
    exact Kernel.measurable_kernel_prodMk_left ((hf hB).inter (hg hG))
  · intro a
    rw [Measure.map_apply (h2 a) MeasurableSet.univ]
    exact (Measure.restrict_apply_le _ _).trans prob_le_one

theorem extM_push {W : Stage → Word} (hW : Measurable W) :
    Measurable (extM k s e W) ∧ ∀ a, extM k s e W a univ ≤ 1 :=
  measurable_push (κ := (WK k).comap W hW) (measurable_extq hW) (measurable_lnq hW) (measurableSet_gd s)

/-- The line of a ready word, read by the sampler. -/
theorem ae_lnq (hk : ordinary k) {W : Stage → Word} (hr : (W a).ready) :
    ∀ᵐ h ∂(W a).field k, lnq k W (a, h) = graphPath k (W a) h ∧ Line (graphPath k (W a) h) := by
  set u := W a with hu
  have h1 := N8_1Fin.sampler_paired N42_1Fin.sampler hk hr
  have h2 : ∀ᵐ c ∂chordal k u, (rdr k u c).path = c ∧ rdr k u c ∈ Reg := by
    have h3 := N8_1Fin.ae_reg hk hr
    rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h3
    filter_upwards [(N8_1Fin.rdr_spec hk hr).2.2.1, ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h3]
      with c h4 h5 using ⟨h4.1, h5⟩
  rw [← chordal_map hk.1 hr.1] at h2
  rw [← graph_pair hk.1 hr.1] at h1
  have hgm := meas_graph hk.1 hr.1
  filter_upwards [ae_of_ae_map (hgm.prodMk measurable_id).aemeasurable h1,
    ae_of_ae_map hgm.aemeasurable h2, ae_line hk hr] with h h3 h4 h5
  refine ⟨?_, h5⟩
  have h6 : smp k (u, h) = rdr k u (graphPath k u h) := (ite_eq_left hr).trans h3
  show pth (smp k (u, h)) = _
  rw [h6, pth_eq h4.2, h4.1]

/-- **The law of the first line in the region**, read by the sampler. -/
theorem extM_eq (hk : ordinary k) {W : Stage → Word} (hR : a ∈ Reg) (hF : Fit s v a) (hE : Emb (rch s a))
    (hE' : ∀ o, Emb (phi s e a o)) {o : ℝ} (ho : rch s a (realPt o) = realPt (-e)) (hr : (W a).ready) :
    extM k s e W a = ((chordal k (W a)).restrict (Gd s)).map fun m => m.map (phi s e a o) := by
  have hG := measurableSet_gd s
  have hgm := meas_graph hk.1 hr.1
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have hφm : AEMeasurable (fun m : Curve => m.map (phi s e a o)) (chordal k (W a)) :=
    N17_2Chart.aemeasurable_map hcl (hE' o).cont
      (by filter_upwards [ae_line' hk hr] with A hA using hA.sub)
  have hae := ae_lnq (a := a) hk hr
  have hset : {h | lnq k W (a, h) ∈ Gd s} =ᵐ[(W a).field k] graphPath k (W a) ⁻¹' Gd s := by
    filter_upwards [hae] with h hh
    refine propext ?_
    show lnq k W (a, h) ∈ Gd s ↔ graphPath k (W a) h ∈ Gd s
    rw [hh.1]
  have hb : bk (cht s e a) = bk (phi s e a o) := N8_1Fin.bk_congr (cht_eq hR hF hE ho)
  have hφ' : AEMeasurable (fun m : Curve => m.map (phi s e a o))
      (((W a).field k).restrict (graphPath k (W a) ⁻¹' Gd s) |>.map (graphPath k (W a))) := by
    rw [← Measure.restrict_map hgm hG, chordal_map hk.1 hr.1]
    exact hφm.mono_measure Measure.restrict_le_self
  unfold extM
  rw [WK_eq hk hr.1, Measure.restrict_congr_set hset, ← chordal_map hk.1 hr.1, Measure.restrict_map hgm hG,
    AEMeasurable.map_map_of_aemeasurable hφ' hgm.aemeasurable]
  refine Measure.map_congr (ae_restrict_of_ae ?_)
  filter_upwards [hae] with h hh
  rw [hh.1, hb]
  exact imgB_bk (hE' o).cont hh.2.sub

set_option linter.unusedVariables false in
/-- **The law of the first line beyond the second one is a measurable function of the second one.** -/
theorem ext_kernel {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} {e : ℝ} (hw : w.ready) (hcan : N7_4Fin.can k w = w)
    (he : 0 ≤ s.sign * e) (ho : (oword k s w e).ready) (hlow : Low k s w e) :
    ∃ J₂ : Curve → Measure Curve, Measurable J₂ ∧ (∀ Y, J₂ Y univ ≤ 1) ∧
      ∀ᵐ Y ∂chordal k (oword k s w e), ∃ a, a.path = Y ∧ a ∈ N8_1Fin.Reg ∧
        (¬ N7_3Fin.Fit s (oword k s w e) a → J₂ Y = 0) ∧
        (N7_3Fin.Fit s (oword k s w e) a → ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
          (wdOf k (hout k s (oword k s w e) a) o).ready ∧
          J₂ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
            fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o)) := by
  set v := oword k s w e with hv
  obtain ⟨W, hWm, hW⟩ := exists_owd hk.1 s v e
  obtain ⟨hGm, hGl, hGp, -⟩ := N8_1Fin.rdr_spec hk ho
  have hfm : MeasurableSet {Y : Curve | (v, rdr k v Y) ∈ fitSet s} :=
    (measurable_const.prodMk hGm) (N7_3Fin.measurableSet_fitSet s)
  refine ⟨fun Y => if (v, rdr k v Y) ∈ fitSet s then extM k s e W (rdr k v Y) else 0,
    Measurable.ite hfm ((extM_push hWm).1.comp hGm) measurable_const, fun Y => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact (extM_push hWm).2 _
    · simp
  have hreg := N8_1Fin.ae_reg hk ho
  rw [← hGl] at hreg
  filter_upwards [hGp, ae_of_ae_map hGm.aemeasurable hreg] with Y h1 hR
  refine ⟨rdr k v Y, h1.1, hR, fun hF => ite_eq_right fun h => hF h.2, fun hF => ?_⟩
  obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
  obtain ⟨o, h2, h3, h4⟩ := exists_low_root hk.1 hw hcan he hB
  have h5 := hW _ o hR hF hB.data.emb h3
  refine ⟨o, h2, h3, h4, (ite_eq_left (show (v, rdr k v Y) ∈ fitSet s from ⟨hR, hF⟩)).trans ?_⟩
  rw [extM_eq hk hR hF hB.data.emb (emb_phi hB) h3 (by rw [h5]; exact h4), h5]
  rfl

end IGBlueprint.Lib.N7_4Fin
