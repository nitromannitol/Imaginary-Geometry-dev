import IGBlueprint.Lib.N21_2OldCompare
import IGBlueprint.Lib.N21_2WeakOrder
import IGBlueprint.Lib.N21_2OldPerturb
import IGBlueprint.Lib.N21_2OldOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

theorem old_cut_weak_order {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (hX : Continuous e.X) (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s)
    {g : ℝ→ℝ} (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    (g s+e.U s≤e.cut s → ∀ u∈Icc s t,g u+e.U u≤e.cut u) ∧
    (e.cut s≤g s+e.U s → ∀ u∈Icc s t,e.cut u≤g u+e.U u) := by
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have hcc : Continuous e.cut := continuous_const.sub hX
  have hc := (hgc.add hU.continuousOn).sub hcc.continuousOn
  have hcon := old_cut_contract hst hU h hg
  exact ⟨fun hs u hu=>sub_nonpos.mp (nonpos_of_abs_antitone hst hc hcon (sub_nonpos.mpr hs) u hu),
    fun hs u hu=>sub_nonneg.mp (nonneg_of_abs_antitone hst hc hcon (sub_nonneg.mpr hs) u hu)⟩

theorem old_cut_strict_order {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (hX : Continuous e.X) (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s)
    {g : ℝ→ℝ} (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    (g s+e.U s<e.cut s → ∀ u∈Icc s t,g u+e.U u<e.cut u) ∧
    (e.cut s<g s+e.U s → ∀ u∈Icc s t,e.cut u<g u+e.U u) := by
  obtain ⟨δ,hδ,hδπ,hband⟩ := oldPoint_band hst hU hg
  have H (v : ℝ) (hv : |v-(g s+e.U s)|<δ/2) :
      ∃ f : ℝ→ℝ,f s+e.U s=v ∧ ∀ u∈Icc s t,f u+e.U u∈Ioo 0 fullTurn ∧
        HasDerivWithinAt f (Real.cot ((f u+e.U u)/2)) (Icc s t) u := by
    obtain ⟨f,hf,hfp⟩ := oldPoint_perturb hst hU hδ hδπ (fun u hu=>⟨hband u hu,(hg u hu).2⟩) v hv
    exact ⟨f,hf,fun u hu=>⟨(hfp u hu).1,(hfp u hu).2.1⟩⟩
  constructor
  · intro hs u hu
    let ε := min (δ/4) ((e.cut s-(g s+e.U s))/2)
    have hε : 0<ε := lt_min (by linarith) (by linarith)
    have hε' : ε<δ/2 := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨f,hf,hfp⟩ := H (g s+e.U s+ε) (by rw [add_sub_cancel_left,abs_of_pos hε];exact hε')
    have hfs : f s+e.U s≤e.cut s := by rw [hf]; linarith [min_le_right (δ/4) ((e.cut s-(g s+e.U s))/2)]
    have hm := oldPoint_strict_order hst hU hg hfp (show g s<f s by linarith) u hu
    exact (show g u+e.U u<f u+e.U u by linarith).trans_le ((old_cut_weak_order hst hU hX h hfp).1 hfs u hu)
  · intro hs u hu
    let ε := min (δ/4) ((g s+e.U s-e.cut s)/2)
    have hε : 0<ε := lt_min (by linarith) (by linarith)
    have hε' : ε<δ/2 := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨f,hf,hfp⟩ := H (g s+e.U s-ε) (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hε];exact hε')
    have hfs : e.cut s≤f s+e.U s := by rw [hf]; linarith [min_le_right (δ/4) ((g s+e.U s-e.cut s)/2)]
    have hm := oldPoint_strict_order hst hU hfp hg (show f s<g s by linarith) u hu
    exact ((old_cut_weak_order hst hU hX h hfp).2 hfs u hu).trans_lt (show f u+e.U u<g u+e.U u by linarith)

end IGBlueprint.Lib.N21_2
