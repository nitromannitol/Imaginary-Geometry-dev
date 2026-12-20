import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GW2RjSched

/-! Tip identity for an actual restarted generating stage, before an arbitrary
finite or infinite lifetime, and its extension to the stopped terminal tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PathTip

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Zip
open QuantumZipper.RS (shiftDrive)

/-- The shifted trace maps to the original trace through the selected zipping
chart at each strictly pre-lifetime future time. -/
theorem tip_eq_before {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (hl : b.life = a.life - t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.life) :
    a.zipChart t (pt (b.η s)) = pt (a.η (t+s)) := by
  have hts : ((t+s : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [hl] at hs
    rw [ENNReal.coe_add,add_comm]
    exact lt_tsub_iff_right.1 hs
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := exists_global_prefix ha hWa ha0 hts
  have htr : (t : ℝ) < r := lt_of_le_of_lt (by exact_mod_cast (le_add_of_nonneg_right s.coe_nonneg : t ≤ t+s)) hr
  have hn : ∀ u : ℝ≥0, u ≤ s → b.W u = shiftDrive V t u := by
    intro u hu
    have htu : ((t+u : ℝ≥0) : ℝ) ≤ r := (NNReal.coe_le_coe.2 (by gcongr : t+u ≤ t+s)).trans hr.le
    have h1 := hVE (show (t : ℝ)+u ∈ Icc 0 r from ⟨by positivity,by simpa only [NNReal.coe_add] using htu⟩)
    have h2 := hVE (show (t : ℝ) ∈ Icc 0 r from ⟨t.coe_nonneg,htr.le⟩)
    have h1' : V ((t : ℝ)+u) = a.W (t+u) := by
      simpa only [Drive.realDriver,← NNReal.coe_add,Real.toNNReal_coe] using h1
    have h2' : V t = a.W t := by simpa only [Drive.realDriver,Real.toNNReal_coe] using h2
    rw [shiftDrive,h1',h2']
    exact hshift u ((ENNReal.coe_le_coe.2 hu).trans_lt hs)
  have htip := Theorem14.GW2Rj.traceAt_eq_shiftTip hV hV0 hγ t.coe_nonneg hn (le_rfl : s ≤ s)
  rw [LP.traceAt_eq_of_isGeneratingTrace hb.1 hWb.continuousOn hb0 hs] at htip
  have hη := (hγ.isLoewnerTrace_shift_and_extendFrom hV hV0 t.coe_nonneg).2 s s.coe_nonneg
  have he : γ ((t : ℝ)+s) = a.η (t+s) := by
    have hh := hγE (show (t : ℝ)+s ∈ Icc 0 r from ⟨by positivity,by simpa only [NNReal.coe_add] using hr.le⟩)
    simpa only [← NNReal.coe_add,Real.toNNReal_coe] using hh
  have hbh : b.η s ∈ QuantumZipper.Hbar := hb.2.1 s hs.le
  have hpt : pt (b.η s) ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe
    ⟨b.η s,by change b.η s ∈ closure QuantumZipper.H; rwa [InteractingSLE.closure_H],rfl⟩
  rw [(zipChart_of_global ht hγ hV hV0 htr hVE).2 hpt,uzChart_coe_of_mem hbh,htip,hη,he]

/-- The trace of a generated stage, including its frozen terminal value, lies in the
closed half-plane. -/
theorem eta_mem_Hbar {b : Stage} (hb : b.generated) (s : ℝ≥0) : b.η s ∈ QuantumZipper.Hbar := by
  by_cases hs : (s : ℝ≥0∞) ≤ b.life
  · exact hb.2.1 s hs
  · have hfin : b.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_not_ge hs)
    rw [hb.2.2.1 s (le_of_not_ge hs)]
    exact hb.2.1 _ (by rw [ENNReal.coe_toNNReal hfin])

/-- The tip identity extends by continuity at a finite killing time. After that
time both stages are frozen, so it holds at every nonnegative time. -/
theorem tip_eq_all {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hl : b.life = a.life - t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t)
    (s : ℝ≥0) : a.zipChart t (pt (b.η s)) = pt (a.η (t+s)) := by
  by_cases hs : (s : ℝ≥0∞) < b.life
  · exact tip_eq_before ha hb hWa hWb ha0 hb0 ht hl hshift hs
  · have hfin : b.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_not_gt hs)
    have hafin : a.life ≠ ⊤ := fun h => hfin (by rw [hl,h,ENNReal.top_sub_coe])
    have hbl : 0 < b.life := by rw [hl]; exact tsub_pos_of_lt htL
    have hbl' : 0 < b.life.toNNReal := by
      exact ENNReal.coe_pos.1 (by rw [ENNReal.coe_toNNReal hfin]; exact hbl)
    have hsum : (t : ℝ≥0∞) + b.life = a.life := by
      rw [hl,add_comm,tsub_add_cancel_of_le htL.le]
    have hsum' : t + b.life.toNNReal = a.life.toNNReal := by
      apply ENNReal.coe_injective
      rw [ENNReal.coe_add,ENNReal.coe_toNNReal hfin,ENNReal.coe_toNNReal hafin,hsum]
    obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,-⟩ := exists_global_prefix ha hWa ha0 htL
    have hZ := (zipChart_of_global ht hγ hV hV0 hr hVE).1
    have hpt (u : ℝ≥0) : pt (b.η u) ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨b.η u,by change b.η u ∈ closure QuantumZipper.H; rw [InteractingSLE.closure_H]; exact eta_mem_Hbar hb u,rfl⟩
    have h1 : Continuous (fun u : ℝ≥0 => a.zipChart t (pt (b.η u))) :=
      hZ.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hb)) hpt
    have h2 : Continuous (fun u : ℝ≥0 => pt (a.η (t+u))) :=
      OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated ha).comp (continuous_const.add continuous_id))
    have he : EqOn (fun u : ℝ≥0 => a.zipChart t (pt (b.η u))) (fun u : ℝ≥0 => pt (a.η (t+u))) (Iio b.life.toNNReal) := by
      intro u hu
      apply tip_eq_before ha hb hWa hWb ha0 hb0 ht hl hshift
      rw [← ENNReal.coe_toNNReal hfin,ENNReal.coe_lt_coe]
      exact hu
    have hcl := he.closure h1 h2
    rw [closure_Iio' (show (Iio b.life.toNNReal).Nonempty from ⟨0,hbl'⟩)] at hcl
    have hlast := hcl (show b.life.toNNReal ∈ Iic b.life.toNNReal from mem_Iic.2 le_rfl)
    have hbs : b.life ≤ (s : ℝ≥0∞) := le_of_not_gt hs
    have has : a.life ≤ ((t+s : ℝ≥0) : ℝ≥0∞) := by rw [← hsum,ENNReal.coe_add]; gcongr
    rw [hb.2.2.1 s hbs,ha.2.2.1 (t+s) has,← hsum']
    exact hlast

end IGBlueprint.Lib.N4_6PathTip
