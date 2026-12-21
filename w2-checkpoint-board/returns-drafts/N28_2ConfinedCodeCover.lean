import IGBlueprint.Lib.N28_2LocalStopCode
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N21_3Adm

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N30_1PrefixParts

/-- Every compact prefix of a confined maximal ray is covered by
some compact exit from the centered local trial region. In particular
confinement to radius two gives a local code using radius three. -/
theorem confined_range_code_cover {U C : Window} {a : Ray} {z : ℂ} {B : Set ℂ}
    (hU : Exhausts (around U z) (exhauster (around U z)))
    (hC : Exhausts C (exhauster C))
    (hCpoints : points C={w | w+z∈B}∩points (around U z))
    (hc : Ray.consistent (exhauster (around U z)) a)
    (hg : ∀ n,(a n).geometricTo (Ray.endTime (around U z) a n))
    (hcont : ∀ n,Continuous (a n).η)
    (hRange : Ray.rangeAt U z a⊆B) :
    ∀ n,∃ j,(a n).trace (Ray.endTime (around U z) a n)⊆points (exhauster C j) := by
  intro n
  let T := Ray.endTime (around U z) a n
  let K := (a n).trace T
  have hK : IsCompact K := by
    have h := N21_3.isCompact_closure_trace ⟨hcont n,(hg n).1⟩ T
    rwa [(N21_3.isClosed_trace (a n) T (hg n).1 (hg n).2.2.1).closure_eq] at h
  have hKphys : (fun w : ℂ=>w+z) '' K⊆B := by
    let p₀ := prefixRaw (a n).η 0 T (hg n).2.2.1 (hg n).1
    let p := prefixRaw (fun t=>(a n).η t+z) z T ((hg n).2.2.1.add continuousOn_const) (by simpa using (hg n).1.add_const z)
    have hraw : (a n).prefixTo T=Curve.ofRaw p₀ := by
      apply N17_2Chart.ofFun_eq
      intro u
      change pt (prefixParam (a n).η 0 T u)=_
      unfold prefixParam
      by_cases h : (u:ℝ)≤0 <;> simp [h]
    have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
    have hMap : ((a n).prefixTo T).map (translate z)=Curve.ofRaw p := by
      rw [hraw,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _) htr.continuousOn]
      congr 1
      ext u
      change translate z (pt (prefixParam (a n).η 0 T u))=pt (prefixParam (fun t=>(a n).η t+z) z T u)
      by_cases h : (u:ℝ)≤0 <;> simp [prefixParam,h,translate,atInfinity,pt]
    have hTrace : (((a n).prefixTo T).map (translate z)).finiteTrace=
        insert z ((fun t=>(a n).η t+z) '' Iic T) := by
      unfold Curve.finiteTrace
      rw [hMap,N15_3G1Cut.trace_ofRaw,range_prefixRaw]
      exact OnePoint.coe_injective.preimage_image _
    rintro _ ⟨w,hw,rfl⟩
    apply hRange
    apply mem_iUnion.2
    refine ⟨n,?_⟩
    change w+z∈(((a n).prefixTo T).map (translate z)).finiteTrace
    rw [hTrace]
    rcases hw with rfl|⟨u,hu,rfl⟩
    · exact Or.inl (zero_add z)
    · exact Or.inr ⟨u,hu,rfl⟩
  have hKC : K⊆points C := by
    intro w hw
    rw [hCpoints]
    refine ⟨hKphys ⟨w,hw,rfl⟩,?_⟩
    have hO := (hU.1 n).1
    rcases hw with rfl|⟨u,hu,rfl⟩
    · exact hO.2.2.2 (subset_closure hO.1)
    · rcases hu.lt_or_eq with hlt|rfl
      · exact hO.2.2.2 (subset_closure ((hc n).1.2.1 u hlt))
      · have hcl : (a n).η T∈closure (points (exhauster (around U z) n)) := by
          apply mem_closure_of_tendsto (((hg n).2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self)
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hc n).1.2.1 t ht
        exact hO.2.2.2 hcl
  have hMono : Monotone (fun i=>points (exhauster C i)) := monotone_nat_of_le_succ
    (fun i=>subset_closure.trans (hC.1 i).2.2)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i=>points (exhauster C i))
    (fun i=>(exhauster C i).isOpen) (hC.2.symm ▸ hKC)
  refine ⟨s.sup id,?_⟩
  intro w hw
  obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.1 (hs hw)
  exact hMono (Finset.le_sup (f:=id) hi) hwi

end IGBlueprint.Lib.N28_2
