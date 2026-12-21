import IGBlueprint.Lib.N28_1BankSew

/-! Separate the two actual lifted slit pieces in a short window and
read the increasing untouched real interval between their attachments. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankTraversal
open N23_1 N28_1BankSew N28_1BankSegment

def leftPiece (U : Angle) (τ t : ℝ≥0) (f : ℝ) : Set ℂ :=
  radialCoverTip U '' Icc τ t ∪ Complex.ofReal '' Icc (U 0) f

def rightPiece (U : Angle) (t : ℝ≥0) : Set ℂ :=
  (fun r=>radialCoverTip U r+(2*π:ℝ)) '' Icc 0 t

/-- The route returned by the short-window lifted frontier crosses the
remaining real segment exactly once and in increasing order. The two
slits are separated by the small-cap bound; their real parts meet the
segment only at its two joins. -/
theorem traversal_of_cover {U : Angle} {t τ : ℝ≥0} {a f f' : ℝ}
    (hU : Continuous U) (hg : ∀ r≤t,diskGenerated U r)
    (hτ : τ≤t) (hL : ContinuousOn (radialCoverTip U) (Icc 0 t))
    (hcap : ∀ r≤t,|(radialCoverTip U r).re-U 0|<π/4)
    (hleft : U 0≤f) (hfa : f≤a) (ha : a<U 0+2*π)
    (hf' : f'∈Ioo (U t) (U t+2*π))
    (hlast : a=if τ=0 then f else (radialCoverTip U τ).re)
    (hTail : ∀ r∈Ioc τ t,0<(radialCoverTip U r).im)
    (hEnd : 0<(radialCoverTip U t).im)
    (hreal : ∀ r≤t,(radialCoverTip U r).im=0→U 0≤(radialCoverTip U r).re)
    (hForce : radialCoverInv U t f'=(a:ℂ))
    (hInj : InjOn (fun θ : ℝ=>radialCoverInv U t θ) (Icc (U t) (U t+2*π)))
    (hCover : MapsTo (fun θ : ℝ=>radialCoverInv U t θ) (Icc (U t) (U t+2*π))
      (leftPiece U τ t f ∪ Complex.ofReal '' Icc a (U 0+2*π) ∪ rightPiece U t)) :
    MapsTo (fun θ : ℝ=>radialCoverInv U t θ) (Icc (U t) (U t+2*π))
      (localStrands U t ∪ Complex.ofReal '' Icc (U 0) f ∪ Complex.ofReal '' Icc a (U 0+2*π)) ∧
    ∃ q∈Ioo f' (U t+2*π),radialCoverInv U t q=((U 0+2*π:ℝ):ℂ) ∧
      MapsTo (fun θ : ℝ=>radialCoverInv U t θ) (Icc f' q) (Complex.ofReal '' Icc a (U 0+2*π)) ∧
      StrictMonoOn (fun θ : ℝ=>(radialCoverInv U t θ).re) (Icc f' q) ∧
      (fun θ : ℝ=>(radialCoverInv U t θ).re) '' Icc f' q=Icc a (U 0+2*π) := by
  let L := radialCoverTip U
  let A := leftPiece U τ t f
  let B := Complex.ofReal '' Icc a (U 0+2*π)
  let C := rightPiece U t
  let G : ℝ→ℂ := fun θ=>radialCoverInv U t θ
  have hA : IsClosed A := ((isCompact_Icc.image_of_continuousOn
    (hL.mono (Icc_subset_Icc_left (zero_le τ)))).isClosed).union
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hC : IsClosed C := (isCompact_Icc.image_of_continuousOn
    (hL.add continuousOn_const)).isClosed
  have hCread (z : ℂ) (hz : z∈C) : ∃ r∈Icc 0 t,z=L r+(2*π:ℝ) := by
    obtain ⟨r,hr,rfl⟩ := hz
    exact ⟨r,hr,rfl⟩
  have hAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro z hz hzC
    obtain ⟨r,hr,hrz⟩ := hCread z hzC
    rcases hz with ⟨v,hv,he⟩|⟨v,hv,he⟩
    · have he' : (L v).re=(L r).re+2*π := by rw [he,hrz];simp
      linarith [(abs_lt.1 (hcap v hv.2)).2,(abs_lt.1 (hcap r hr.2)).1,Real.pi_pos]
    · have him : (L r).im=0 := by
        have h := congrArg Complex.im (hrz.symm.trans he.symm)
        simpa using h
      have he' : v=(L r).re+2*π := by rw [←Complex.ofReal_re v,he,hrz];simp
      linarith [hreal r hr.2 him,hv.2,hfa,ha]
  have hAB : A∩B⊆{(a:ℂ)} := by
    intro z hz
    obtain ⟨u,hu,huEq⟩ := hz.2
    change z=(a:ℂ)
    rcases hz.1 with ⟨r,hr,he⟩|⟨v,hv,he⟩
    · have him : (L r).im=0 := by rw [he,←huEq];simp
      have hrτ : r=τ := le_antisymm (by
        by_contra! hn
        exact (hTail r ⟨hn,hr.2⟩).ne' him) hr.1
      subst r
      by_cases hzτ : τ=0
      · have h0 := radialCoverTip_zero hU (hg 0 zero_le)
        have hu0 : u=U 0 := Complex.ofReal_injective (by rw [huEq,←he,hzτ,h0])
        have hua : u=a := by
          rw [hlast,if_pos hzτ]
          linarith [hu.1,hleft,hfa,show a=f by simp [hlast,hzτ]]
        rw [←huEq,hua]
      · have hua : u=a := by
          rw [hlast,if_neg hzτ,←Complex.ofReal_re u,huEq,←he]
        rw [←huEq,hua]
    · have huv : u=v := Complex.ofReal_injective (huEq.trans he.symm)
      have hua : u=a := by linarith [hu.1,hv.2,hfa]
      rw [←huEq,hua]
  have hBC : B∩C⊆{((U 0+2*π:ℝ):ℂ)} := by
    intro z hz
    obtain ⟨u,hu,huEq⟩ := hz.1
    obtain ⟨r,hr,hrz⟩ := hCread z hz.2
    have him : (L r).im=0 := by
      have h := congrArg Complex.im (hrz.symm.trans huEq.symm)
      simpa using h
    have he' : u=(L r).re+2*π := by rw [←Complex.ofReal_re u,huEq,hrz];simp
    have huEnd : u=U 0+2*π := by linarith [hreal r hr.2 him,hu.2]
    change z=((U 0+2*π:ℝ):ℂ)
    rw [←huEq,huEnd]
  have hleftSep : A∩(B∪C)⊆{(a:ℂ)} := fun z hz=>
    hz.2.elim (fun h=>hAB ⟨hz.1,h⟩) (fun h=>(Set.disjoint_left.1 hAC hz.1 h).elim)
  have hrightSep : (A∪B)∩C⊆{((U 0+2*π:ℝ):ℂ)} := fun z hz=>
    hz.1.elim (fun h=>(Set.disjoint_left.1 hAC h hz.2).elim) (fun h=>hBC ⟨h,hz.2⟩)
  have hGend : G (U t+2*π)=L t+(2*π:ℝ) := by
    simpa [G,L,radialCoverTip] using
      (radialCoverInv_spec hU (hg t le_rfl)).2.2.2.2.2.2 (U t:ℂ) (1:ℤ)
  have hGendC : G (U t+2*π)∈C := ⟨t,⟨zero_le _,le_rfl⟩,hGend.symm⟩
  have hGendne : G (U t+2*π)≠((U 0+2*π:ℝ):ℂ) := by
    rw [hGend]
    intro h
    have he := congrArg Complex.im h
    simp at he
    exact hEnd.ne' he
  have hGc : ContinuousOn G (Icc f' (U t+2*π)) :=
    (radialCoverInv_spec hU (hg t le_rfl)).1.comp Complex.continuous_ofReal.continuousOn (by simp [MapsTo])
  have hsub : Icc f' (U t+2*π)⊆Icc (U t) (U t+2*π) := Icc_subset_Icc_left hf'.1.le
  refine ⟨?_,real_segment_after_force hf'.2 ha hGc (hInj.mono hsub) hA hC
    (hCover.mono_left hsub) hleftSep hrightSep hForce hGendC hGendne⟩
  intro θ hθ
  rcases hCover hθ with ((⟨r,hr,he⟩|hReal)|hB)|hC
  · exact Or.inl (Or.inl ⟨r,hr.2,by rw [←he];exact radialCoverTip_exp hU (hg r hr.2)⟩)
  · exact Or.inl (Or.inr hReal)
  · exact Or.inr hB
  · obtain ⟨r,hr,he⟩ := hC
    apply Or.inl;apply Or.inl
    refine ⟨r,hr.2,?_⟩
    rw [←he,show (2*π:ℝ)=(2*π*(1:ℤ):ℝ) by norm_num,cover_exp_add_deck]
    exact radialCoverTip_exp hU (hg r hr.2)

end IGBlueprint.Lib.N28_1BankTraversal

#print axioms IGBlueprint.Lib.N28_1BankTraversal.leftPiece
#print axioms IGBlueprint.Lib.N28_1BankTraversal.rightPiece
#print axioms IGBlueprint.Lib.N28_1BankTraversal.traversal_of_cover
