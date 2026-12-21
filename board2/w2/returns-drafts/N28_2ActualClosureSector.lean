import IGBlueprint.Lib.N28_2ClosureSectorPhases

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5AccessSecantLimit

/-- The analytic old-circle sector has a literal real divided-
difference lift expressed by the calibrated exterior-log pair
argument and the small exponential chord argument. -/
theorem actual_closure_sector {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s)
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z) :
    let G := extendFrom RightHalf (Psi a s)
    let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
    let P := G∘W
    let F := Complex.exp∘P
    let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
    ∃ r>0,r<1 ∧
      ContinuousOn F (closure (halfDisk r)) ∧ InjOn F (closure (halfDisk r)) ∧
      DifferentiableOn ℂ F (halfDisk r) ∧
      PairLift (closure (halfDisk r)) F
        (fun z w=>-(Real.pi/2)+B (W z,W w)+expTurn (P z) (P w)) ∧
      ∀ z∈closure (halfDisk r),pt (F z)=a.inv s (pt (Complex.exp (-W z))) := by
  let G := extendFrom RightHalf (Psi a s)
  let W := fun z : ℂ=>-((a.w s:ℂ)+z)*Complex.I
  let P := G∘W
  let F := Complex.exp∘P
  let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
  obtain ⟨ε,hε,hEc,hEs,hEa⟩ := expTurn_small_symmetric
  obtain ⟨r,hr,hr1,hPc,_,hFc,hFd,hFi,hRead,hClose⟩ := closure_sector_geometry hg hc (half_pos hε)
  let K := closure (halfDisk r)
  let S : Set (ℂ×ℂ) := {p|p.1∈K ∧ p.2∈K ∧ p.1≠p.2}
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  obtain ⟨hGc,hG,_,_⟩ := closure_exterior_extended hg hc
  obtain ⟨hBc,hBa⟩ := closure_exterior_extended_pair hf hGc hG hL hLc hDiag
  have hK : K⊆{z : ℂ|0≤z.im} :=
    closure_minimal (fun _ hz=>hz.1.le) (isClosed_le continuous_const Complex.continuous_im)
  have hWc : Continuous W := (continuous_const.add continuous_id).neg.mul continuous_const
  have hW (z : ℂ) (hz : z∈K) : W z∈closure RightHalf := by
    have he : (W z).re=z.im := by simp [W,Complex.mul_re]
    rcases (hK hz).eq_or_lt with h|h
    · exact right_boundary_mem_closure (he.trans h.symm)
    · exact subset_closure (show 0<(W z).re by rwa [he])
  have hPne {z w : ℂ} (hz : z∈K) (hw : w∈K) (hne : z≠w) : P z≠P w :=
    fun he=>hne (hFi hz hw (congrArg Complex.exp he))
  have hWne {z w : ℂ} (hz : z∈K) (hw : w∈K) (hne : z≠w) : W z≠W w :=
    fun he=>hPne hz hw hne (congrArg G he)
  have hSmall {z w : ℂ} (hz : z∈K) (hw : w∈K) : ‖P w-P z‖<ε := by
    calc
      ‖P w-P z‖ = ‖(P w-P 0)-(P z-P 0)‖ := by congr 1;ring
      _ ≤ ‖P w-P 0‖+‖P z-P 0‖ := norm_sub_le _ _
      _ < ε := by linarith [hClose _ hz,hClose _ hw]
  have hBM (p : ℂ×ℂ) (hp : p∈S) :
      (W p.1,W p.2)∈{q : ℂ×ℂ|q.1∈closure RightHalf ∧ q.2∈closure RightHalf ∧ q.1≠q.2 ∧ G q.1≠G q.2} :=
    ⟨hW _ hp.1,hW _ hp.2.1,hWne hp.1 hp.2.1 hp.2.2,hPne hp.1 hp.2.1 hp.2.2⟩
  let T := fun z w=>-(Real.pi/2)+B (W z,W w)+expTurn (P z) (P w)
  have hTc : ContinuousOn (Function.uncurry T) S := by
    refine (continuousOn_const.add (hBc.comp
      ((hWc.comp continuous_fst).prodMk (hWc.comp continuous_snd)).continuousOn hBM)).add
      (hEc.comp ?_ (fun p hp=>hSmall hp.1 hp.2.1))
    exact (hPc.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hPc.comp continuous_snd.continuousOn (fun p hp=>hp.2.1))
  refine ⟨r,hr,hr1,hFc,hFi,hFd,⟨hTc,?_⟩,hRead⟩
  intro z hz w hw hne
  have hp : (z,w)∈S := ⟨hz,hw,hne⟩
  obtain ⟨hBArg,hBS⟩ := hBa _ (hBM _ hp)
  have hEArg := hEa _ _ (hSmall hz hw) (hPne hz hw hne)
  have hES := hEs _ _ (hSmall hz hw)
  have hI : ArgOf (-(Real.pi/2)) (-Complex.I) := by
    rw [←Complex.arg_neg_I]
    exact N4_2.argOf_arg (neg_ne_zero.2 Complex.I_ne_zero)
  have hArg := argOf_product (argOf_product hI hBArg) hEArg
  have hDiff : W w-W z=-(w-z)*Complex.I := by simp [W];ring
  have hId : -Complex.I*((P w-P z)/(W w-W z))*((F w-F z)/(P w-P z))=(F w-F z)/(w-z) := by
    rw [hDiff]
    field_simp [(hPne hz hw hne).symm,sub_ne_zero.2 hne.symm,Complex.I_ne_zero]
    ring
  change ArgOf (T z w) (-Complex.I*((P w-P z)/(W w-W z))*((F w-F z)/(P w-P z))) at hArg
  rw [hId] at hArg
  exact ⟨hArg,by simp only [T];rw [hBS,hES]⟩

end IGBlueprint.Lib.N28_2
