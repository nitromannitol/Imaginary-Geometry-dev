import IGBlueprint.Lib.N28_2SectorOrientation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- On an actual real diameter segment mapped monotonically to the
real line, all ordered real chord phases agree on the real branch.
In particular the two consecutive equal-length chords at the
center have the same phase. -/
theorem sector_diameter_phase {K : Set ℂ} {G : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hL : PairLift K G L) {q δ : ℝ} (hδ : 0<δ)
    (hK : ∀ t∈Icc (q-δ) (q+δ),(t:ℂ)∈K)
    {g : ℝ→ℝ} (hG : ∀ t∈Icc (q-δ) (q+δ),G t=(g t:ℂ))
    (hMono : StrictMonoOn g (Icc (q-δ) (q+δ)) ∨
      StrictAntiOn g (Icc (q-δ) (q+δ))) :
    L (q:ℂ) ((q-δ:ℝ):ℂ)=L (q:ℂ) ((q+δ:ℝ):ℂ) := by
  classical
  let I := Icc (0:ℝ) 1
  let x := fun t : ℝ=>q-δ+δ*t
  let y := fun t : ℝ=>q+δ*t
  let C := fun t=>L (x t:ℂ) (y t:ℂ)
  have hX (t : ℝ) (ht : t∈I) : x t∈Icc (q-δ) (q+δ) := by
    dsimp [x]
    constructor <;> nlinarith [ht.1,ht.2]
  have hY (t : ℝ) (ht : t∈I) : y t∈Icc (q-δ) (q+δ) := by
    dsimp [y]
    constructor <;> nlinarith [ht.1,ht.2]
  have hlt (t : ℝ) : x t<y t := by dsimp [x,y];linarith
  have hC : ContinuousOn C I := hL.1.comp
    ((Complex.continuous_ofReal.comp (by dsimp [x];fun_prop : Continuous x)).prodMk
      (Complex.continuous_ofReal.comp (by dsimp [y];fun_prop : Continuous y))).continuousOn
      (fun t ht=>⟨hK _ (hX t ht),hK _ (hY t ht),fun he=>(hlt t).ne (Complex.ofReal_injective he)⟩)
  have hArg (t : ℝ) (ht : t∈I) : ArgOf (C t) (((g (y t)-g (x t))/(y t-x t):ℝ):ℂ) := by
    have h := (hL.2 _ (hK _ (hX t ht)) _ (hK _ (hY t ht)) (fun he=>(hlt t).ne (Complex.ofReal_injective he))).1
    rw [hG _ (hX t ht),hG _ (hY t ht),←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_div] at h
    exact h
  have hB (t : ℝ) (ht : t∈I) :
      ArgOf (if StrictMonoOn g (Icc (q-δ) (q+δ)) then 0 else Real.pi)
        (((g (y t)-g (x t))/(y t-x t):ℝ):ℂ) := by
    split_ifs with h
    · exact N4_5X.argOf_pos (div_pos (sub_pos.2 (h (hX t ht) (hY t ht) (hlt t))) (sub_pos.2 (hlt t)))
    · have ha := hMono.resolve_left h
      have hn : (g (y t)-g (x t))/(y t-x t)<0 :=
        div_neg_of_neg_of_pos (sub_neg.2 (ha (hX t ht) (hY t ht) (hlt t))) (sub_pos.2 (hlt t))
      simpa [Complex.arg_ofReal_of_neg hn] using N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hn.ne)
  have hEq := arg_lifts_sub_const isPreconnected_Icc hC continuousOn_const
    (fun t ht=>⟨hArg t ht,hB t ht⟩)
    (show (0:ℝ)∈I from ⟨le_rfl,zero_le_one⟩) (show (1:ℝ)∈I from ⟨zero_le_one,le_rfl⟩)
  have hEnds : C 0=C 1 := by linarith
  have hXs : x 0=q-δ := by simp [x]
  have hYs : y 0=q := by simp [y]
  have hXe : x 1=q := by simp [x]
  have hYe : y 1=q+δ := by simp [y]
  change L (x 0:ℂ) (y 0:ℂ)=L (x 1:ℂ) (y 1:ℂ) at hEnds
  rw [hXs,hYs,hXe,hYe] at hEnds
  rw [←(hL.2 _ (hK _ ⟨le_rfl,by linarith⟩) _ (hK _ ⟨by linarith,by linarith⟩)
    (fun he=>by have h:=Complex.ofReal_injective he;linarith)).2]
  exact hEnds

end IGBlueprint.Lib.N28_2
