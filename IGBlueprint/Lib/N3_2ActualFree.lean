import IGBlueprint.Lib.N3_2ActualOrder
import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N15_1Arcs
import IGBlueprint.Lib.N5_2G
import InteractingSLE.Spec.Supplement.SB4SewSides

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N6_6Region

/-- The abstract complete proper chord and the actual flow completion
are the same oriented curve. -/
theorem completedTrace_eq_properChord {γ : ℝ≥0→ℂ} (hg : IsProperCurve γ) :
    completedTrace γ ⊤=N15_1.chordOf hg := by
  rw [N5_2.completedTrace_eq]
  apply N17_2Chart.ofFun_eq
  intro u
  change N15_1.chordF γ (u:ℝ)=N5_2.ctFun γ ⊤ (u:ℝ)
  rcases u.2.2.lt_or_eq with hu|hu
  · rw [N5_2.ctFun_lt hu]
    simp [N15_1.chordF,hu]
  · rw [hu,N5_2.ctFun_one]
    simp [N15_1.chordF]

/-- The free-side pocket contains every interior point that can reach the
free real ray in the complement of the actual holder. -/
theorem free_right_contains_side {γ : ℝ≥0→ℂ} (hg : IsProperCurve γ)
    {c : Curve} (hc : c.finiteTrace=range γ)
    (ha : Disjoint c.realTrace Side.right.ray) {p : Pocket}
    (hp : p.ofChord c) (hs : p.side=Side.right) :
    pt '' rightSideOf (range γ)⊆onSphere p.dom := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hzH,x,hx,hxn,hxC⟩ := hz
  let D := connectedComponentIn (QuantumZipper.H \ range γ) z
  have hsub : pt '' D⊆half \ c.trace := by
    rintro _ ⟨w,hw,rfl⟩
    have hw' := connectedComponentIn_subset (QuantumZipper.H \ range γ) z hw
    exact ⟨N4_5.pt_mem_half hw'.1,fun h=>hw'.2 (show w∈range γ from hc ▸ (show w∈c.finiteTrace from h))⟩
  have hReal : realPt x∉c.trace := fun h=>hxn (show (x:ℂ)∈range γ from hc ▸ (show (x:ℂ)∈c.finiteTrace from h))
  have hbase : realPt x∈p.base := whole_base hp (by rwa [hs]) x (by simpa [hs,Side.ray,Side.sign] using hx)
  obtain ⟨U,hU,hxU,hUsub⟩ := half_near (dom_region hp).1 (dom_closed hp) hReal
    (base_closure hp hbase) ((dom_in hp).trans sdiff_subset)
  have hcl : realPt x∈closure (pt '' D) := mem_closure_image OnePoint.continuous_coe.continuousAt hxC
  obtain ⟨y,hyU,hyD⟩ := mem_closure_iff.1 hcl U hU hxU
  have hconn := (isPreconnected_connectedComponentIn (F:=QuantumZipper.H \ range γ) (x:=z)).image pt
    OnePoint.continuous_coe.continuousOn
  have hD := hconn.subset_of_closure_inter_subset (dom_region hp).1
    ⟨y,hyD,hUsub ⟨hyU,(hsub hyD).1⟩⟩
    ((inter_subset_inter_right _ hsub).trans (dom_closed hp))
  exact hD ⟨z,mem_connectedComponentIn hzH,rfl⟩

/-- If the holder has a free right shore, its whole actual right-hand
curve is pasted on its single right pocket. Real contacts of the holder
on the opposite shore are allowed. -/
theorem actual_free_right_pasted {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0=0) (hR0 : R 0=0)
    (hord : range R⊆closedRightSide L)
    (ha : Disjoint (completedTrace L ⊤).realTrace Side.right.ray)
    (hb : Disjoint (completedTrace R ⊤).realTrace Side.right.ray)
    {p : Pocket} (hp : p.ofChord (completedTrace L ⊤)) (hs : p.side=Side.right) :
    Pasted (completedTrace L ⊤) (completedTrace R ⊤) .right := by
  let c := completedTrace L ⊤
  let y := completedTrace R ⊤
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]
    rw [completedTrace_eq_properChord hL]
    exact ⟨N15_1.chordOf_simple hL,N15_1.chordOf_halfChord hL hL0⟩
  have hy : y.Simple ∧ halfChord y := by
    dsimp [y]
    rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR,N15_1.chordOf_halfChord hR hR0⟩
  have hcF : c.finiteTrace=range L := by
    dsimp [c]
    rw [completedTrace_eq_properChord hL,N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace=range R := by
    dsimp [y]
    rw [completedTrace_eq_properChord hR,N15_1.chordOf_finiteTrace]
  have htimes := N14_1.first_last hc.1 hc.2.1 hc.2.2.1 hp (by rwa [hs])
  have hcSub : c.trace⊆closure (onSphere p.dom) := by
    rw [N7_1C.trace_eq_range]
    rintro _ ⟨u,rfl⟩
    rw [←N1_2.run_eq_rep c u]
    apply (run_mem hp hc.1 u.2).2
    simpa [htimes.1,htimes.2] using u.2
  have hsub : y.trace⊆closure (onSphere p.dom) := by
    intro z hz
    by_cases hzP : z=pole
    · rw [hzP]
      exact hcSub (by rw [←hc.2.2.1]; exact N9_8.run_mem_trace _ _)
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hzP
    have hw : w∈range R := hyF ▸ (show w∈y.finiteTrace from hz)
    have horder := hord hw
    obtain ⟨t,rfl⟩ := hw
    by_cases hcur : R t∈range L
    · exact hcSub (show R t∈c.finiteTrace from hcF.symm ▸ hcur)
    have hH : R t∈QuantumZipper.H := by
      by_contra hn
      have him : (R t).im=0 := le_antisymm (le_of_not_gt hn) (hR.2.2.1 t)
      have hre : ((R t).re:ℂ)=R t := by apply Complex.ext <;> simp [him]
      have hneg : (R t).re<0 := by
        rcases lt_trichotomy (R t).re 0 with h|h|h
        · exact h
        · exact (hcur ⟨0,by rw [hL0,←hre,h,Complex.ofReal_zero]⟩).elim
        · exact (Set.disjoint_left.1 hb (show (R t).re∈y.realTrace from by
            change pt (((R t).re:ℝ):ℂ)∈y.trace
            rw [hre]
            exact hz)
            (by simpa [Side.ray,Side.sign] using h)).elim
      have hleft := Theorem14.SB.ofReal_mem_leftSide' hL hL0 hneg (by rwa [hre])
      rw [hre] at hleft
      exact Theorem14.SB.notMem_closedRightSide_of_mem_leftSide hL hL0 hleft horder
    have hright : R t∈rightSide L := by
      rcases horder with h|h
      · exact h
      · rcases h with h|h
        · exact (hcur h).elim
        · rw [hL0] at h
          exact (not_lt_of_ge h.2 (show 0<(R t).im from hH)).elim
    have hmem : R t∈rightSideOf (range L) :=
      Theorem14.SB.rightSide_inter_H_subset_rightSideOf hL hL0 ⟨hright,hH⟩
    exact subset_closure (free_right_contains_side hL hcF ha hp hs ⟨R t,hmem,rfl⟩)
  refine ⟨hy.2,hy.1,?_,?_,?_,?_⟩
  · rintro _ ⟨h,x,hx,rfl⟩
    exact (Set.disjoint_left.1 ha h hx).elim
  · intro q hq ht
    obtain ⟨he,hb⟩ := free_between ha hc.1 hc.2 hq ht hy.1 hy.2
    refine ⟨he,?_⟩
    rw [hb,←free_domain ha hp hs hq ht]
    exact hsub
  · intro q r hq ht hr hu h
    have hq' := N14_1.first_last hc.1 hc.2.1 hc.2.2.1 hq (by rwa [ht])
    have hr' := N14_1.first_last hc.1 hc.2.1 hc.2.2.1 hr (by rwa [hu])
    exact False.elim (by linarith [hq'.2,hr'.1])
  · intro z hz
    apply subset_closure
    exact mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨⟨hp,hs⟩,by
      rw [(free_between ha hc.1 hc.2 hp hs hy.1 hy.2).2]
      exact hz⟩⟩

end IGBlueprint.Lib.N3_2
