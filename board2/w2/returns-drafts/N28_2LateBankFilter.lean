import IGBlueprint.Arrivals
import IGBlueprint.Lib.N28_2MappedTrialLanding

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The frozen late filter is the directed tail filter on the
actual live initial interval. This statement applies with either
finite or infinite normalized terminal clock. -/
theorem eventually_late_iff {I : Set ℝ} (hI : I.Nonempty) {P : ℝ→Prop} :
    (∀ᶠ t in late I,P t) ↔ ∃ s∈I,∀ t∈I,s<t→P t := by
  letI : Nonempty I := hI.to_subtype
  let S (s : I) := I∩Ioi (s:ℝ)
  have hDir : Directed (·≥·) S := by
    intro s t
    rcases le_total (s:ℝ) t with h|h
    · exact ⟨t,inter_subset_inter_left _ (Ioi_subset_Ioi h),subset_rfl⟩
    · exact ⟨s,subset_rfl,inter_subset_inter_left _ (Ioi_subset_Ioi h)⟩
  have he : late I=⨅ s : I,𝓟 (S s) := by
    rw [late,iInf_subtype'] <;> rfl
  rw [he,(hasBasis_iInf_principal hDir).eventually_iff]
  constructor
  · rintro ⟨s,_,hs⟩
    exact ⟨s,s.2,fun t ht hst=>hs ⟨ht,hst⟩⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨⟨s,hs⟩,trivial,fun t ht=>h t ht.1 ht.2⟩

/-- A live interval with later clocks after every live clock has a
nontrivial late filter. -/
theorem late_neBot {I : Set ℝ} (hI : I.Nonempty)
    (hNext : ∀ s∈I,∃ t∈I,s<t) : NeBot (late I) := by
  apply Filter.neBot_iff.2
  intro h
  have he : ∀ᶠ t in late I,False := by rw [h];simp
  obtain ⟨s,hs,hS⟩ := (eventually_late_iff hI).1 he
  obtain ⟨t,ht,hst⟩ := hNext s hs
  exact hS t ht hst

/-- A monotone normalized-to-physical clock which is cofinal below
the live landing clock tends to that clock from the left along
the actual reference late filter. -/
theorem late_clock_tendsto {I : Set ℝ} (hI : I.Nonempty) {r : ℝ→ℝ} {T : ℝ}
    (hr : MonotoneOn r I) (hBelow : ∀ s∈I,r s<T)
    (hCof : ∀ u<T,∃ s∈I,u<r s) :
    Tendsto r (late I) (𝓝[<] T) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨Metric.tendsto_nhds.2 (fun ε hε=>?_),?_⟩
  · obtain ⟨s,hs,hsr⟩ := hCof (T-ε) (sub_lt_self _ hε)
    apply (eventually_late_iff hI).2
    refine ⟨s,hs,fun t ht hst=>?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 (hBelow t ht))]
    linarith [hr hs ht hst.le]
  · obtain ⟨s,hs⟩ := hI
    exact (eventually_late_iff hI).2 ⟨s,hs,fun t ht _=>hBelow t ht⟩

/-- Every actual maximal ray's live interval has a nontrivial late
filter, since its compact-exit clock is strictly increasing. -/
theorem live_late_neBot {U : Window} {b : Ray}
    (hE : Exhausts U (exhauster U)) (hb : Ray.consistent (exhauster U) b)
    (hg : ∀ n,(b n).geometricTo (Ray.endTime U b n)) :
    NeBot (late {t|Ray.live U b t}) := by
  apply late_neBot ⟨Ray.endTime U b 0,⟨0,le_rfl⟩⟩
  rintro t ⟨n,hn⟩
  exact ⟨Ray.endTime U b (n+1),⟨n+1,le_rfl⟩,
    hn.trans_lt (exitTime_strict_next hE hb hg n)⟩

end IGBlueprint.Lib.N28_2
