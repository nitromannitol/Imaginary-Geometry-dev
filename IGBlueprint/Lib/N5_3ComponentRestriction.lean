import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N4_6FieldCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Function
open scoped ContDiff
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- A test supported in a disjoint open union splits into a finite sum of
tests supported in its relatively closed open components. -/
theorem field_eq_of_component_restrict {ι : Type} {W : Window} {U : ι → Window}
    (hU : ∀ i, U i ≤ W) (hcover : points W = ⋃ i, points (U i))
    (hd : Pairwise fun i j => Disjoint (points (U i)) (points (U j)))
    (hclosed : ∀ i, closure (points (U i)) ∩ points W ⊆ points (U i))
    {T S : Fld W} (h : ∀ i, restrictField (U i) T = restrictField (U i) S) : T = S := by
  classical
  apply N25_2.fld_ext
  intro φ
  let K := tsupport φ
  have hKW : K ⊆ points W := φ.tsupport_subset
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover (fun i => points (U i))
    (fun i => (U i).isOpen) (hKW.trans hcover.le)
  let g (i : ι) := (points (U i)).indicator (fun z : ℂ => φ z)
  have hsupp (i : ι) : tsupport (g i) ⊆ K ∩ closure (points (U i)) := by
    have hsub : support (g i) ⊆ support φ ∩ points (U i) := by
      intro z hz
      have hz' : z ∈ points (U i) := by
        by_contra hn
        exact (mem_support.1 hz) (indicator_of_notMem hn _)
      exact ⟨mem_support.2 (by simpa [g,hz'] using mem_support.1 hz),hz'⟩
    intro z hz
    exact ⟨closure_mono (hsub.trans inter_subset_left) hz,
      closure_mono (hsub.trans inter_subset_right) hz⟩
  have hsupp' (i : ι) : tsupport (g i) ⊆ points (U i) := by
    intro z hz
    exact hclosed i ⟨(hsupp i hz).2,hKW (hsupp i hz).1⟩
  have hdiff (i : ι) : ContDiff ℝ ∞ (g i) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ points (U i)
    · exact (φ.contDiff.contDiffAt).congr_of_eventuallyEq
        (Filter.mem_of_superset ((U i).isOpen.mem_nhds hz) (fun x hx => indicator_of_mem hx _))
    · by_cases hzW : z ∈ points W
      · have hzcl : z ∉ closure (points (U i)) := fun h => hz (hclosed i ⟨h,hzW⟩)
        refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hzcl)
          (fun x hx => indicator_of_notMem (fun h => hx (subset_closure h)) _)
      · have hzK : z ∉ K := fun h => hzW (hKW h)
        have hzero := notMem_tsupport_iff_eventuallyEq.1 hzK
        refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hzero] with x hx
        by_cases hxi : x ∈ points (U i)
        · simpa [g,hxi] using hx
        · simp [g,hxi]
  have hcompact (i : ι) : HasCompactSupport (g i) :=
    (hK.of_isClosed_subset isClosed_closure (fun z hz => (hsupp i hz).1))
  let ψ (i : ι) : Test (U i) := ⟨g i,hdiff i,hcompact i,hsupp' i⟩
  have hsum : φ = ∑ i ∈ I, asTest W (ψ i) := by
    ext z
    simp only [ContinuousLinearMap.sum_apply]
    have hterm (i : ι) : asTest W (ψ i) z = g i z := N4_7.asTest_apply (hU i) (ψ i) z
    simp_rw [hterm]
    by_cases hz : φ z = 0
    · rw [hz]
      exact (Finset.sum_eq_zero fun i _ => by by_cases hi : z ∈ points (U i) <;> simp [g,hi,hz]).symm
    · have hzK : z ∈ K := subset_closure (mem_support.2 hz)
      obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 (hI hzK)
      rw [Finset.sum_eq_single i]
      · exact (indicator_of_mem hzi _).symm
      · intro j hj hji
        exact indicator_of_notMem (fun hzj => disjoint_left.1 (hd hji) hzj hzi) _
      · exact fun h => (h hi).elim
  rw [hsum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←N4_7.restrictField_apply (hU i),h i,N4_7.restrictField_apply (hU i)]

/-- Equality of the entire collection of component restriction laws
identifies the field law on their disjoint open union. -/
theorem law_eq_of_component_restrict {ι : Type} [Countable ι] {W : Window} {U : ι → Window}
    (hU : ∀ i, U i ≤ W) (hcover : points W = ⋃ i, points (U i))
    (hd : Pairwise fun i j => Disjoint (points (U i)) (points (U j)))
    (hclosed : ∀ i, closure (points (U i)) ∩ points W ⊆ points (U i))
    {μ ν : Measure (Fld W)}
    (h : μ.map (fun T i => restrictField (U i) T) = ν.map (fun T i => restrictField (U i) T)) :
    μ = ν := by
  let F := fun T : Fld W => fun i => restrictField (U i) T
  have hF : Measurable F := measurable_pi_iff.2 fun i => N25_2.measurable_restrictField (hU i)
  have hFi : Function.Injective F := fun T S he => field_eq_of_component_restrict hU hcover hd hclosed (congrFun he)
  exact (hF.measurableEmbedding hFi).map_injective h

end IGBlueprint.Lib.N5_3
