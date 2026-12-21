import IGBlueprint.Lib.N21_2CutOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- If the cut has a separated upper surviving image, another such image
can be started uniformly farther below. A surviving reference image
bounds the other endpoint, and contraction supplies the lower bound. -/
theorem cut_closure_upper {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (hX : Continuous e.X) (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s)
    (hcut : ∀ u∈Icc s t,e.cut u∈Icc 0 fullTurn)
    {g₀ : ℝ→ℝ} (hg₀ : ∀ u∈Icc s t,g₀ u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g₀ (Real.cot ((g₀ u+e.U u)/2)) (Icc s t) u)
    (hstart : e.cut t<g₀ t+e.U t)
    {ε : ℝ} (hε : 0<ε)
    (hsep : ∀ x y,e.oldPoint s t x y → ε≤|y-e.cut t|) : False := by
  obtain ⟨a,ha,haπ,hband⟩ := oldPoint_band hst hU hg₀
  let δ := min ε a
  have hδ : 0<δ := lt_min hε ha
  have hδπ : δ<π := (min_le_right _ _).trans_lt haπ
  let S : Set ℝ := {x | x≤g₀ s+e.U s ∧ ∃ g : ℝ→ℝ,
    g s+e.U s=x ∧ e.cut t<g t+e.U t ∧
    ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u}
  have hS : S.Nonempty := ⟨_,le_rfl,g₀,rfl,hstart,hg₀⟩
  have hSb : BddBelow S := ⟨0,fun x hx=>by
    obtain ⟨_,g,hg,_,hprop⟩ := hx
    rw [← hg]
    exact (hprop s ⟨le_rfl,hst⟩).1.1.le⟩
  obtain ⟨x,hx,hxi⟩ := exists_lt_of_csInf_lt hS (show sInf S<sInf S+δ/4 by linarith)
  obtain ⟨hx0,g,hg0,hgt,hg⟩ := hx
  have hgap : ε≤g t+e.U t-e.cut t := by
    simpa only [abs_of_pos (sub_pos.mpr hgt)] using hsep x (g t+e.U t) ⟨g,hg0,rfl,hg⟩
  have hs : e.cut s≤g s+e.U s := by
    by_contra! hh
    exact (not_lt_of_ge ((old_cut_weak_order hst hU hX h hg).1 hh.le t ⟨hst,le_rfl⟩)) hgt
  have hweak := (old_cut_weak_order hst hU hX h hg).2 hs
  have hcon := old_cut_contract hst hU h hg
  have hbandg (u : ℝ) (hu : u∈Icc s t) : g u+e.U u∈Icc δ (fullTurn-δ) := by
    have hc := hcon hu ⟨hst,le_rfl⟩ hu.2
    change |g t+e.U t-e.cut t|≤|g u+e.U u-e.cut u| at hc
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le),abs_of_nonneg (sub_nonneg.mpr (hweak u hu))] at hc
    have hupper := oldPoint_weak_order hst hU hg hg₀ (show g s≤g₀ s by linarith) u hu
    exact ⟨by have := (hcut u hu).1; linarith [min_le_left ε a],by
      have := (hband u hu).2
      linarith [min_le_right ε a]⟩
  have hsmall : |x-δ/4-(g s+e.U s)|<δ/2 := by
    rw [hg0]
    have he : x-δ/4-x=-(δ/4) := by ring
    rw [he,abs_neg,abs_of_pos (by positivity : 0<δ/4)]
    linarith
  obtain ⟨f,hf0,hf⟩ := oldPoint_perturb hst hU hδ hδπ (fun u hu=>⟨hbandg u hu,(hg u hu).2⟩) (x-δ/4) hsmall
  have hft : e.cut t<f t+e.U t := by
    have hh := (hf t ⟨hst,le_rfl⟩).2.2
    have hh' := abs_le.mp (hh.trans (le_of_lt hsmall))
    linarith [min_le_left ε a,hh'.1]
  have hn : x-δ/4∈S := ⟨by linarith, f,hf0,hft,fun u hu=>⟨(hf u hu).1,(hf u hu).2.1⟩⟩
  have hl := csInf_le hSb hn
  linarith

/-- The lower-side proof is the same compactness argument, with the
surviving reference image controlling the lower endpoint. -/
theorem cut_closure_lower {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (hX : Continuous e.X) (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s)
    (hcut : ∀ u∈Icc s t,e.cut u∈Icc 0 fullTurn)
    {g₀ : ℝ→ℝ} (hg₀ : ∀ u∈Icc s t,g₀ u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g₀ (Real.cot ((g₀ u+e.U u)/2)) (Icc s t) u)
    (hstart : g₀ t+e.U t<e.cut t)
    {ε : ℝ} (hε : 0<ε)
    (hsep : ∀ x y,e.oldPoint s t x y → ε≤|y-e.cut t|) : False := by
  obtain ⟨a,ha,haπ,hband⟩ := oldPoint_band hst hU hg₀
  let δ := min ε a
  have hδ : 0<δ := lt_min hε ha
  have hδπ : δ<π := (min_le_right _ _).trans_lt haπ
  let S : Set ℝ := {x | g₀ s+e.U s≤x ∧ ∃ g : ℝ→ℝ,
    g s+e.U s=x ∧ g t+e.U t<e.cut t ∧
    ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u}
  have hS : S.Nonempty := ⟨_,le_rfl,g₀,rfl,hstart,hg₀⟩
  have hSb : BddAbove S := ⟨fullTurn,fun x hx=>by
    obtain ⟨_,g,hg,_,hprop⟩ := hx
    rw [← hg]
    exact (hprop s ⟨le_rfl,hst⟩).1.2.le⟩
  obtain ⟨x,hx,hxi⟩ := exists_lt_of_lt_csSup hS (show sSup S-δ/4<sSup S by linarith)
  obtain ⟨hx0,g,hg0,hgt,hg⟩ := hx
  have hgap : ε≤e.cut t-(g t+e.U t) := by
    have hh := hsep x (g t+e.U t) ⟨g,hg0,rfl,hg⟩
    rw [abs_of_neg (sub_neg.mpr hgt)] at hh
    linarith
  have hs : g s+e.U s≤e.cut s := by
    by_contra! hh
    exact (not_lt_of_ge ((old_cut_weak_order hst hU hX h hg).2 hh.le t ⟨hst,le_rfl⟩)) hgt
  have hweak := (old_cut_weak_order hst hU hX h hg).1 hs
  have hcon := old_cut_contract hst hU h hg
  have hbandg (u : ℝ) (hu : u∈Icc s t) : g u+e.U u∈Icc δ (fullTurn-δ) := by
    have hc := hcon hu ⟨hst,le_rfl⟩ hu.2
    change |g t+e.U t-e.cut t|≤|g u+e.U u-e.cut u| at hc
    rw [abs_of_nonpos (sub_nonpos.mpr hgt.le),abs_of_nonpos (sub_nonpos.mpr (hweak u hu))] at hc
    have hlower := oldPoint_weak_order hst hU hg₀ hg (show g₀ s≤g s by linarith) u hu
    exact ⟨by have := (hband u hu).1; linarith [min_le_right ε a],by
      have := (hcut u hu).2
      linarith [min_le_left ε a]⟩
  have hsmall : |x+δ/4-(g s+e.U s)|<δ/2 := by rw [hg0,add_sub_cancel_left,abs_of_pos (by positivity : 0<δ/4)];linarith
  obtain ⟨f,hf0,hf⟩ := oldPoint_perturb hst hU hδ hδπ (fun u hu=>⟨hbandg u hu,(hg u hu).2⟩) (x+δ/4) hsmall
  have hft : f t+e.U t<e.cut t := by
    have hh := (hf t ⟨hst,le_rfl⟩).2.2
    have hh' := abs_le.mp (hh.trans (le_of_lt hsmall))
    linarith [min_le_left ε a,hh'.2]
  have hn : x+δ/4∈S := ⟨by linarith, f,hf0,hft,fun u hu=>⟨(hf u hu).1,(hf u hu).2.1⟩⟩
  have hl := le_csSup hSb hn
  linarith

end IGBlueprint.Lib.N21_2

namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The separator lies in the closure of the surviving old image
interval whenever that interval is nonempty. -/
theorem cut_mem_closure_old {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (hX : Continuous e.X) (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s)
    (hcut : ∀ u∈Icc s t,e.cut u∈Icc 0 fullTurn)
    (hS : ({y | ∃ x,e.oldPoint s t x y}:Set ℝ).Nonempty) :
    e.cut t∈closure {y | ∃ x,e.oldPoint s t x y} := by
  by_contra hnot
  rw [Metric.mem_closure_iff] at hnot
  push Not at hnot
  obtain ⟨ε,hε,hsep⟩ := hnot
  have hsep' (x y : ℝ) (hxy : e.oldPoint s t x y) : ε≤|y-e.cut t| := by
    have hh := hsep y ⟨x,hxy⟩
    rw [Real.dist_eq,abs_sub_comm] at hh
    exact hh
  obtain ⟨y,x,g,hg0,hg1,hg⟩ := hS
  have hh := hsep' x y ⟨g,hg0,hg1,hg⟩
  rw [← hg1] at hh
  rcases lt_trichotomy (g t+e.U t) (e.cut t) with hl|he|hu
  · exact cut_closure_lower hst hU hX h hcut hg hl hε hsep'
  · rw [he,sub_self,abs_zero] at hh
    linarith
  · exact cut_closure_upper hst hU hX h hcut hg hu hε hsep'

end IGBlueprint.Lib.N21_2
