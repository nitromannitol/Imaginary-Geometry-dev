import IGBlueprint.Lib.N28_2HalfArgumentBoundary
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_2Bank

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On one actual upper-half-plane bank chart, the conformal
divided-difference lift and the physical flattening have a single
common branch. Evaluating on the outgoing real arm fixes the
incoming half-plane branch, including the literal half-turn for
the reversed bank orientation. -/
theorem wall_sector_turn {r : ℝ} (hr : 0<r) {f : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hc : ContinuousOn f (closure (halfDisk r)))
    (hi : InjOn f (closure (halfDisk r))) (hL : PairLift (closure (halfDisk r)) f L)
    {F : Flattening} (hF : PairLift univ F.F F.L) (h0 : F.F (f 0)=0)
    (e : Side)
    (hSide : ∀ z∈halfDisk r,0< -e.sign*(F.F (f z)).im)
    (hClosedSide : ∀ z∈closure (halfDisk r),0≤ -e.sign*(F.F (f z)).im)
    {w : ℝ} (hw : (w:ℂ)∈closure (halfDisk r)) (hwDir : w∈e.opp.ray)
    (hwEast : 0<(F.F (f w)).re) (hwReal : (F.F (f w)).im=0) :
    ∀ z∈halfDisk r,
      (-(z:ℂ)).arg+L z 0+F.L (f z) (f 0)-Flattening.halfArg e (-F.F (f z))=
        L 0 w+F.L (f 0) (f w)-e.select 0 π := by
  let K := closure (halfDisk r)
  let S := K\{0}
  let G := fun z=>F.F (f z)
  let H := fun z=>L z 0+F.L (f z) (f 0)
  have hK0 : (0:ℂ)∈K := by
    change (0:ℂ)∈closure (halfDisk r)
    exact N27_2.mem_sector (z:=0) (by simpa using hr)
  have hsub : halfDisk r⊆S := fun z hz=>⟨subset_closure hz,by
    intro he;rw [he] at hz;exact (lt_irrefl 0) (by simpa [halfDisk,IGBlueprint.H,QuantumZipper.H] using hz.1)⟩
  have hGc : ContinuousOn G S := F.F.continuous.comp_continuousOn (hc.mono diff_subset)
  have hGn (z : ℂ) (hz : z∈S) : G z≠0 := by
    intro he
    have hf := F.F.injective (he.trans h0.symm)
    exact hz.2 (hi hz.1 hK0 hf)
  have hC : ContinuousOn H S := by
    have hLeft := hL.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz=>⟨hz.1,hK0,hz.2⟩)
    have hRight := hF.1.comp ((hc.mono diff_subset).prodMk continuousOn_const)
      (fun z hz=>⟨mem_univ _,mem_univ _,hi.ne hz.1 hK0 hz.2⟩)
    exact hLeft.add hRight
  have hArg (z : ℂ) (hz : z∈S) : ArgOf (H z) (G z/z) := by
    have h := N27_2.pair_comp hL hi hF hK0 hz.1 (fun he=>hz.2 he.symm)
    simpa only [H,G,h0,zero_sub,neg_div_neg_eq] using h
  have hw0 : (w:ℂ)≠0 := by
    intro he
    have h := hwDir
    rw [Complex.ofReal_eq_zero.1 he] at h
    simp [Side.ray] at h
  have hSw : (w:ℂ)∈S := ⟨hw,hw0⟩
  let Q := fun z=>Flattening.halfArg Side.left (-z)+H z-Flattening.halfArg e (-G z)
  have hIm (z : ℂ) (hz : z∈S) : 0≤z.im := by
    have h := closure_mono (show halfDisk r⊆IGBlueprint.H from inter_subset_left) hz.1
    change z∈closure {z : ℂ|0<z.im} at h
    rwa [Complex.closure_setOfPred_lt_im] at h
  have hQc : ContinuousOn Q S := by
    have h₁ := (continuousOn_halfArg Side.left).comp continuous_neg.continuousOn
      (fun z hz=>⟨by simp [Side.sign];exact hIm z hz,neg_ne_zero.2 hz.2⟩)
    have h₂ := (continuousOn_halfArg e).comp hGc.neg
      (fun z hz=>⟨by simpa [Complex.neg_im,mul_neg,neg_mul] using hClosedSide z hz.1,neg_ne_zero.2 (hGn z hz)⟩)
    exact (h₁.add hC).sub h₂
  have hInt (z : ℂ) (hz : z∈halfDisk r) : ∃ n : ℤ,Q z=n*fullTurn := by
    have hzPos : 0<z.im := hz.1
    have hGim : (G z).im≠0 := by
      intro he
      have h := hSide z hz
      change 0< -e.sign*(G z).im at h
      rw [he,mul_zero] at h
      exact (lt_irrefl 0) h
    have ha := N4_2.argOf_arg (neg_ne_zero.2 (hsub hz).2)
    have h := N27_2.arg_mul ha (hArg z (hsub hz))
    have he : (-z)*(G z/z)=-G z := by field_simp [(hsub hz).2];ring
    rw [he] at h
    have hb := N4_2.argOf_arg (neg_ne_zero.2 (hGn z (hsub hz)))
    have hq := ArcTurn.argOf_sub h hb
    simpa only [Q,N27_2.halfArg_eq Side.left (neg_ne_zero.2 hzPos.ne'),
      N27_2.halfArg_eq e (neg_ne_zero.2 hGim)] using hq
  have hPre : IsPreconnected (halfDisk r) :=
    ((Complex.convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  intro z hz
  have hConst : ∀ u∈halfDisk r,Q u=Q z := fun u hu=>
    N29_1.connected_turn_constant hPre (hQc.mono hsub) hInt hu hz
  have hLim := ((hQc w hSw).mono hsub).mem_closure_image hw
  have hSub : Q '' halfDisk r⊆{Q z} := by
    rintro _ ⟨u,hu,rfl⟩
    exact hConst u hu
  have hQw : Q w=Q z := by
    have h := closure_mono hSub hLim
    simpa using h
  have hSym : H w=L 0 w+F.L (f 0) (f w) := by
    rw [H,(hL.2 _ hw _ hK0 hw0).2,(hF.2 _ (mem_univ _) _ (mem_univ _) (hi.ne hw hK0 hw0)).2]
  have hGreal : G w=((G w).re:ℂ) := Complex.ext rfl (by simp [G,hwReal])
  have hGarg : Flattening.halfArg e (-G w)=e.select (-π) π := by
    rw [hGreal,←Complex.ofReal_neg]
    exact halfArg_negative_real e (neg_neg_of_pos hwEast)
  have hwArg : Flattening.halfArg Side.left (-(w:ℂ))=e.select (-π) 0 := by
    cases e
    · have h : 0<w := by simpa [Side.opp,Side.ray,Side.sign] using hwDir
      simpa [Side.select,Complex.ofReal_neg] using halfArg_negative_real Side.left (neg_neg_of_pos h)
    · have h : w<0 := by simpa [Side.opp,Side.ray,Side.sign] using hwDir
      simpa [Side.select,Complex.ofReal_neg] using halfArg_positive_real Side.left (neg_pos.2 h)
  have hwQ : Q w=H w-e.select 0 π := by
    change Flattening.halfArg Side.left (-(w:ℂ))+H w-Flattening.halfArg e (-G w)=_
    rw [hwArg,hGarg]
    cases e <;> simp [Side.select] <;> ring
  have hOut : Q z=L 0 w+F.L (f 0) (f w)-e.select 0 π := by
    rw [←hQw,hwQ,hSym]
  simpa only [Q,H,G,N27_2.halfArg_eq Side.left (by simpa [Complex.neg_im] using hz.1.ne')] using hOut

end IGBlueprint.Lib.N28_2
