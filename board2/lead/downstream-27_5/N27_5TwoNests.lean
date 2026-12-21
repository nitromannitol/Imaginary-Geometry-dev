import IGBlueprint.Lib.N27_5OpeningAccess
import IGBlueprint.Lib.N27_5CorridorShape
import IGBlueprint.Lib.N4_6IndexedCover
import IGBlueprint.Lib.N6_4CapBank

/-! The existing countable rational flared nests can surround both
compact continuations in the common half-plane with small real base
intervals. One countable connected buffered corridor contains the
entire outer nests, including their nonreal edges. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N27_5TwoNests
open N4_6ReceiverIndex N4_6IndexedCover N27_5CorridorShape

/-- The plane read of the entire closed cap is compact. Its real
points belong to the actual flat interval. -/
def closedCap (C : Cap) : Set ℂ := {z | pt z∈closure (onSphere C.inside)}

theorem closedCap_compact {C : Cap} (hC : C.valid) : IsCompact (closedCap C) := by
  have hK : IsCompact (closure (onSphere C.inside)) := isClosed_closure.isCompact
  have hc : ContinuousOn value (closure (onSphere C.inside)) := by
    intro y hy
    obtain ⟨z,rfl,_⟩ := N6_4CapBank.cap_closure_pt hC hy
    exact (SphereRiemann.continuousAt_value z).continuousWithinAt
  have he : value '' closure (onSphere C.inside)=closedCap C := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨w,rfl,_⟩ := N6_4CapBank.cap_closure_pt hC hy
      simpa [closedCap,N21_3.value_pt] using hy
    · intro hz
      exact ⟨pt z,hz,N21_3.value_pt z⟩
  rw [←he]
  exact hK.image_of_continuousOn hc

theorem closedCap_Hbar {C : Cap} (hC : C.valid) : closedCap C⊆Hbar := by
  intro z hz
  obtain ⟨w,hw,hSide⟩ := N6_4CapBank.cap_closure_pt hC hz
  have he := OnePoint.coe_injective hw
  rcases hSide with h|h
  · exact he.symm ▸ h.le
  · exact he.symm ▸ h.1.ge

theorem closedCap_real {C : Cap} (hC : C.valid) {z : ℂ} (hz : z∈closedCap C) (hReal : z.im=0) :
    z.re∈C.flat := by
  obtain ⟨w,hw,hSide⟩ := N6_4CapBank.cap_closure_pt hC hz
  have he := OnePoint.coe_injective hw
  rw [←he,hReal] at hSide
  exact hSide.resolve_left (lt_irrefl _) |>.2

/-- The compact set may meet the real line along the two small
closed base intervals. The same countable corridor construction
covers it with room on the entire nonreal portion. -/
theorem exists_shape_with_real_room {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆Hbar)
    {ε : ℝ} (hε : 0<ε) (hε₂ : ε<1/2)
    (hBase : ∀ z∈K,z.im=0→|z.re|≤ε/4∨|z.re-1|≤ε/4) :
    ∃ (r d : ℚ) (N : ℕ),ε/4<(r:ℝ) ∧ (r:ℝ)<ε ∧ 0<(d:ℝ) ∧ (d:ℝ)<(r:ℝ)/2 ∧
      2≤(N:ℝ) ∧ K∩H⊆shape r d N := by
  obtain ⟨r,hr,hre⟩ := exists_rat_btwn (show ε/4<ε by linarith)
  have hr0 : 0<(r:ℝ) := by linarith
  let L := K∩(ball (0:ℂ) (r:ℝ)∪ball 1 (r:ℝ))ᶜ
  have hL : IsCompact L := hK.inter_right (isOpen_ball.union isOpen_ball).isClosed_compl
  have hLH : L⊆H := by
    intro z hz
    change 0<z.im
    have hZ : 0≤z.im := hKH hz.1
    rcases hZ.lt_or_eq with h|h
    · exact h
    · have hReal : (z.re:ℂ)=z := Complex.ext (by simp) (by simpa using h)
      rcases hBase z hz.1 h.symm with h0|h1
      · exfalso
        apply hz.2
        left
        rw [←hReal,mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
        exact h0.trans_lt hr
      · exfalso
        apply hz.2
        right
        rw [←hReal,mem_ball,dist_eq_norm,←ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs]
        exact h1.trans_lt hr
  obtain ⟨μ,hμ,hμL⟩ : ∃ μ>0,∀ z∈L,μ≤z.im := by
    by_cases hne : L.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hL.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im,hLH hz,fun w hw=>hmin hw⟩
    · exact ⟨1,one_pos,fun w hw=>(hne ⟨w,hw⟩).elim⟩
  obtain ⟨d,hd,hdμ⟩ := exists_rat_btwn (lt_min (half_pos hr0) hμ)
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 M)
  refine ⟨r,d,N,hr,hre,hd,hdμ.trans_le (min_le_left _ _),(le_max_left _ _).trans hN.le,?_⟩
  rintro z ⟨hz,hzH⟩
  by_cases h0 : z∈ball (0:ℂ) (r:ℝ)
  · exact Or.inl (Or.inl ⟨h0,hzH⟩)
  by_cases h1 : z∈ball (1:ℂ) (r:ℝ)
  · exact Or.inr ⟨h1,hzH⟩
  have hzL : z∈L := ⟨hz,fun h=>h.elim h0 h1⟩
  refine Or.inl (Or.inr ⟨?_,?_⟩)
  · rw [mem_ball_zero_iff]
    exact (hM (mem_image_of_mem _ hz)).trans_lt ((le_max_right _ _).trans_lt hN)
  · exact (hdμ.trans_le (min_le_right _ _)).trans_le (hμL z hzL)

/-- Choose both fixed rational flared comparison nests and a common
corridor observation containing both full outer closures on their
nonreal portions. The two paths are shifted to their own starts. -/
theorem exists_two_nests {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hKH : K⊆H∪{(0:ℂ)}) (hLH : L⊆H∪{(0:ℂ)})
    {ε : ℝ} (hε : 0<ε) (hε₂ : ε<1/2) :
    ∃ (i j : FlaredIndex) (r d : ℚ) (N : ℕ),
      (nest i).outer.flat⊆Ioo (-ε/4) (ε/4) ∧ (nest j).outer.flat⊆Ioo (-ε/4) (ε/4) ∧
      (∀ z∈K,pt z∈closure (onSphere (nest i).inner.inside) ∧ pt z∉(nest i).inner.edge.trace) ∧
      (∀ z∈L,pt z∈closure (onSphere (nest j).inner.inside) ∧ pt z∉(nest j).inner.edge.trace) ∧
      ε/4<(r:ℝ) ∧ (r:ℝ)<ε ∧ 0<(d:ℝ) ∧ (d:ℝ)<(r:ℝ)/2 ∧ 2≤(N:ℝ) ∧
      closedCap (nest i).outer∩H⊆shape r d N ∧
      ((fun z : ℂ=>z+1) '' closedCap (nest j).outer)∩H⊆shape r d N := by
  have hHalf : ∀ {P : Set ℂ},P⊆H∪{(0:ℂ)}→P⊆Hbar := by
    intro P hP z hz
    rcases hP hz with hzH|hz0
    · exact hzH.le
    · rw [mem_singleton_iff] at hz0
      simp [hz0,Hbar]
  have hReal : ∀ {P : Set ℂ},P⊆H∪{(0:ℂ)}→∀ z∈P,z.im=0→z.re∈Ioo (-ε/4) (ε/4) := by
    intro P hP z hz h0
    rcases hP hz with hzH|hz0
    · exact (hzH.ne' h0).elim
    · rw [mem_singleton_iff] at hz0
      rw [hz0,zero_re]
      exact ⟨by linarith,by linarith⟩
  obtain ⟨i,hi,hKi⟩ := exists_indexed_cover hK (hHalf hKH)
    (show -ε/4<0 by linarith) (show 0<ε/4 by positivity) (hReal hKH)
  obtain ⟨j,hj,hLj⟩ := exists_indexed_cover hL (hHalf hLH)
    (show -ε/4<0 by linarith) (show 0<ε/4 by positivity) (hReal hLH)
  let A := closedCap (nest i).outer
  let B := closedCap (nest j).outer
  let C := A∪(fun z : ℂ=>z+1) '' B
  have hiV := (nest_valid i).2.2.1
  have hjV := (nest_valid j).2.2.1
  have hC : IsCompact C := (closedCap_compact hiV).union ((closedCap_compact hjV).image (continuous_id.add_const _))
  have hCH : C⊆Hbar := by
    rintro z (hz|⟨w,hw,rfl⟩)
    · exact closedCap_Hbar hiV hz
    · have h := closedCap_Hbar hjV hw
      change 0≤(w+1).im
      simpa using h
  have hBase : ∀ z∈C,z.im=0→|z.re|≤ε/4∨|z.re-1|≤ε/4 := by
    rintro z (hz|⟨w,hw,rfl⟩) h0
    · left
      have h := hi (closedCap_real hiV hz h0)
      exact abs_le.2 ⟨by linarith [h.1],h.2.le⟩
    · right
      have hw0 : w.im=0 := by simpa using h0
      have h := hj (closedCap_real hjV hw hw0)
      simp only [add_re,one_re,add_sub_cancel_right]
      exact abs_le.2 ⟨by linarith [h.1],h.2.le⟩
  obtain ⟨r,d,N,hr,hre,hd,hdR,hN,hCover⟩ := exists_shape_with_real_room hC hCH hε hε₂ hBase
  exact ⟨i,j,r,d,N,hi,hj,hKi,hLj,hr,hre,hd,hdR,hN,
    (inter_subset_inter_left _ subset_union_left).trans hCover,
    (inter_subset_inter_left _ subset_union_right).trans hCover⟩

end IGBlueprint.Lib.N27_5TwoNests

#print axioms IGBlueprint.Lib.N27_5TwoNests.closedCap_compact
#print axioms IGBlueprint.Lib.N27_5TwoNests.closedCap_real
#print axioms IGBlueprint.Lib.N27_5TwoNests.exists_shape_with_real_room
#print axioms IGBlueprint.Lib.N27_5TwoNests.exists_two_nests
