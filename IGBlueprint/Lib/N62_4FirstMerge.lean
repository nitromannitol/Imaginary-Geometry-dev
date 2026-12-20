import IGBlueprint.Lib.N62_4FiniteProbe
import IGBlueprint.Lib.N62_4MergeWitness
import IGBlueprint.Lib.N62_4ProbeConfined
import IGBlueprint.Lib.N5_2ClockRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2

/-- The canonical holder clock of a contact on the opposite pocket bank
lies strictly within the pocket arc. -/
theorem contact_clock_in_pocket {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) (hi : Function.Injective η)
    {p : Pocket} (hp : p.ofChord (completedTrace η ⊤)) {s : ℝ≥0}
    (hbank : pt (η s)∈bank p.chart p.side.opp) :
    (capacityClock η ⊤ s:ℝ)∈Ioo p.first p.last := by
  have hL := clock_pos hr
  have hrun := capacityClock_run hr hL (t := s) le_top
  have hclock : (capacityClock η ⊤ s:ℝ)<1 := (capacityClock_lt_one hr (hi.injOn) ENNReal.zero_lt_top le_top).2 ENNReal.coe_lt_top
  have hsimple := ct_simple hr hi.injOn hL
  rw [hp.2.2.2.2.2.2.2.1] at hbank
  rw [Pocket.arc,N4_5B.openTrace_part hsimple hp.1 hp.2.1 hp.2.2.1] at hbank
  obtain ⟨u,hu,he⟩ := hbank
  have hu' : p.first+(p.last-p.first)*u∈Ioo p.first p.last := by
    constructor
    · nlinarith [mul_pos (sub_pos.2 hp.2.1) hu.1]
    · nlinarith [mul_pos (sub_pos.2 hp.2.1) (sub_pos.2 hu.2)]
  have hEq : p.first+(p.last-p.first)*u=capacityClock η ⊤ s :=
    hsimple ⟨hp.1.trans hu'.1.le,hu'.2.le.trans hp.2.2.1⟩ (capacityClock η ⊤ s).2 (he.trans hrun.symm)
  exact hEq ▸ hu'

/-- The chronological first contact, after the finite-death exclusion, gives
a common full tail and confinement of the physical probe up to contact. -/
theorem first_merge_far {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : Regular η₁ ⊤) (h₂ : Regular η₂ ⊤)
    (h0₁ : η₁ 0∉H) (h0₂ : η₂ 0∉H) (hi₁ : Function.Injective η₁) (hi₂ : Function.Injective η₂)
    {s₀ t₀ : ℝ≥0} (hfc : IsFirstContact η₁ ⊤ η₂ ⊤ s₀ t₀) (hH : η₁ s₀∈H)
    (hag : AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ⊤ t₀) {p : Pocket}
    (hp : p.ofChord (completedTrace η₁ ⊤)) (hbank : pt (η₁ s₀)∈bank p.chart p.side.opp)
    (hd : (completedTrace η₂ ⊤).trace⊆closure half) (hbase : (completedTrace η₂ ⊤).start∈p.base)
    {K : Set Sph} (hPocket : closure (onSphere p.dom)⊆K)
    (hTail : (completedTrace η₁ ⊤).run '' Icc p.first 1⊆K) :
    let c := completedTrace η₁ ⊤
    let d := completedTrace η₂ ⊤
    d.Simple ∧ d.finish=pole ∧ d.trace⊆K ∧ mergesAfter 0 c d := by
  let c := completedTrace η₁ ⊤
  let d := completedTrace η₂ ⊤
  have hsc := ct_simple h₁ hi₁.injOn (clock_pos h₁)
  have hsd := ct_simple h₂ hi₂.injOn (clock_pos h₂)
  have hcf : c.finish=pole := ct_run_one h₁
  have hdf : d.finish=pole := ct_run_one h₂
  obtain ⟨-, -,hst,hmin⟩ := hfc
  have hH₂ : η₂ t₀∈H := hst ▸ hH
  obtain ⟨s,hs,hrun₁,_,hpart₁⟩ := side h₁ h0₁ hH
  obtain ⟨t,ht,hrun₂,hbefore₂,hpart₂⟩ := side h₂ h0₂ hH₂
  have hs' : (s:ℝ)=capacityClock η₁ ⊤ s₀ := hsc ⟨hs.1.le,hs.2.le⟩ (capacityClock η₁ ⊤ s₀).2
    (hrun₁.trans (capacityClock_run h₁ (clock_pos h₁) le_top).symm)
  have hsp : p.first<s := hs'.symm ▸ (contact_clock_in_pocket h₁ hi₁ hp hbank).1
  have htail : c.part s 1=d.part t 1 := by
    rw [hpart₁,hpart₂]
    obtain ⟨a,b,ha₀,-,hb₀,-,hend,e,he⟩ := hag
    have hboth : a=⊤ ∧ b=⊤ := by
      rcases hend with ha|hb
      · exact ⟨ha,top_of_iso e ha hb₀⟩
      · exact ⟨top_of_iso e.symm hb ha₀,hb⟩
    obtain ⟨rfl,rfl⟩ := hboth
    exact tails_eq h₁ e he
  have hbefore : ∀ r∈Ico 0 t,d.run r∉c.trace := by
    intro r hr hmem
    obtain ⟨τ,hτ,heτ⟩ := hbefore₂ r hr
    rw [heτ] at hmem
    obtain ⟨σ,hσ,heσ⟩ := capacity_of_finiteTrace h₁ hmem
    exact hτ.not_ge (hmin σ τ hσ le_top heσ).2
  have hpre : d.run '' Icc 0 t⊆K := (prefix_in_pocket hp hd hbase ⟨ht.1,ht.2.le⟩ hbefore).trans hPocket
  have hpost : d.run '' Icc t 1⊆K := by
    rw [←N15_1.trace_part d ht.1.le ht.2.le le_rfl,←htail,N15_1.trace_part c hs.1.le hs.2.le le_rfl]
    exact (image_mono (Icc_subset_Icc_left hsp.le)).trans hTail
  refine ⟨hsd,hdf,?_,mergesAfter_of_tail hsc hsd hcf hdf hs ht htail zero_lt_one⟩
  rintro _ ⟨r,hr,rfl⟩
  rcases le_or_gt r t with h|h
  · exact hpre ⟨r,⟨hr.1,h⟩,rfl⟩
  · exact hpost ⟨r,⟨h.le,hr.2⟩,rfl⟩

end IGBlueprint.Lib.N62_4
