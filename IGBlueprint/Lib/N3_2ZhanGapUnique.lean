import IGBlueprint.Lib.N3_2ZhanFiniteSolution
import IGBlueprint.Lib.N3_2ZhanVectorStable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- The actual positive two-gap equation is pathwise unique, because both
positive separated solutions fit in a common compact Lipschitz clip on
each finite horizon. -/
theorem intermediate_positive_unique {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {T : ℝ≥0} {B : ℝ → ℝ} (hB : Continuous B) {X D U V : ℝ → ℝ}
    (hX : ContinuousOn X (Icc (0:ℝ) T)) (hD : ContinuousOn D (Icc (0:ℝ) T))
    (hU : ContinuousOn U (Icc (0:ℝ) T)) (hV : ContinuousOn V (Icc (0:ℝ) T))
    (hp : ∀ t∈Icc (0:ℝ) T,0<X t ∧ 0<D t ∧ 0<U t ∧ 0<V t)
    (hx : X 0=U 0) (hd : D 0=V 0)
    (hXe : ∀ t∈Icc (0:ℝ) T,X t=X 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (X s+D s))
    (hDe : ∀ t∈Icc (0:ℝ) T,D t=D 0+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s)))
    (hUe : ∀ t∈Icc (0:ℝ) T,U t=U 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/U s-intermediateJ k ρ (U s) (U s+V s))
    (hVe : ∀ t∈Icc (0:ℝ) T,V t=V 0+∫ s in (0:ℝ)..t,-2*V s/(U s*(U s+V s))) :
    EqOn X U (Icc (0:ℝ) T) ∧ EqOn D V (Icc (0:ℝ) T) := by
  let A := fun t=>min (min (X t) (D t)) (min (U t) (V t))
  let H := fun t=>max (max (X t) (D t)) (max (U t) (V t))
  have hAc : ContinuousOn A (Icc (0:ℝ) T) := by
    dsimp [A]
    exact ((continuous_min.comp_continuousOn (hX.prodMk hD)).prodMk (continuous_min.comp_continuousOn (hU.prodMk hV))) |> continuous_min.comp_continuousOn
  have hHc : ContinuousOn H (Icc (0:ℝ) T) := by
    dsimp [H]
    exact ((continuous_max.comp_continuousOn (hX.prodMk hD)).prodMk (continuous_max.comp_continuousOn (hU.prodMk hV))) |> continuous_max.comp_continuousOn
  obtain ⟨a,ha,ham⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,T.2⟩ hAc
  obtain ⟨b,hb,hbm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,T.2⟩ hHc
  let ε := A a
  let M := H b
  have hε : 0<ε := by
    obtain ⟨h1,h2,h3,h4⟩ := hp a ha
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hab (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      (ε≤X t ∧ ε≤D t ∧ ε≤U t ∧ ε≤V t) ∧ (X t≤M ∧ D t≤M ∧ U t≤M ∧ V t≤M) := by
    have h1 : ε≤A t := ham ht
    have h2 : H t≤M := hbm ht
    exact ⟨by simpa [A,le_min_iff,and_assoc] using h1,by simpa [H,max_le_iff,and_assoc] using h2⟩
  have hεM : ε≤M := (hab 0 ⟨le_rfl,T.2⟩).1.1.trans (hab 0 ⟨le_rfl,T.2⟩).2.1
  obtain ⟨⟨K,hK⟩,⟨N,hN⟩⟩ := intermediateClippedDrift_lipschitz_bounded hk hk4 hρ hε hεM hεM
  let F := intermediateGapDrift k ρ ∘ intermediateClip ε M M
  let w := fun t=>(-Real.sqrt k*B t,(0:ℝ))
  have hw : Continuous w := (continuous_const.mul hB).prodMk continuous_const
  have hsolve (x d : ℝ → ℝ) (hxc : ContinuousOn x (Icc (0:ℝ) T)) (hdc : ContinuousOn d (Icc (0:ℝ) T))
      (hbd : ∀ t∈Icc (0:ℝ) T,ε≤x t ∧ x t≤M ∧ ε≤d t ∧ d t≤M)
      (hxe : ∀ t∈Icc (0:ℝ) T,x t=x 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/x s-intermediateJ k ρ (x s) (x s+d s))
      (hde : ∀ t∈Icc (0:ℝ) T,d t=d 0+∫ s in (0:ℝ)..t,-2*d s/(x s*(x s+d s))) :
      EqOn (vectorLipSol (f:=F) hK hN T (x 0,d 0) w) (fun t=>(x t,d t)) (Icc (0:ℝ) T) := by
    apply vectorLipSol_eqOn hK hN _ hw (hxc.prodMk hdc)
    intro t ht
    have hi : IntervalIntegrable (fun s=>F (x s,d s)) volume 0 t :=
      (hK.continuous.comp_continuousOn ((hxc.prodMk hdc).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hclip (s : ℝ) (hs : s∈uIcc 0 t) : intermediateClip ε M M (x s,d s)=(x s,d s) := by
      rw [uIcc_of_le ht.1] at hs
      obtain ⟨h1,h2,h3,h4⟩ := hbd s ⟨hs.1,hs.2.trans ht.2⟩
      exact Prod.ext (by simp [intermediateClip,h1,h2]) (by simp [intermediateClip,h3,h4])
    apply Prod.ext
    · change x t=x 0+-Real.sqrt k*B t+(∫ s in (0:ℝ)..t,F (x s,d s)).1
      rw [hxe t ht,show x 0+-Real.sqrt k*B t=x 0-Real.sqrt k*B t by ring]
      have he := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
      change (∫ s in (0:ℝ)..t,(F (x s,d s)).1)=(∫ s in (0:ℝ)..t,F (x s,d s)).1 at he
      rw [←he]
      congr 1
      exact intervalIntegral.integral_congr (fun s hs=>by simp [F,hclip s hs,intermediateGapDrift])
    · change d t=d 0+0+(∫ s in (0:ℝ)..t,F (x s,d s)).2
      rw [hde t ht,add_zero]
      have he := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
      change (∫ s in (0:ℝ)..t,(F (x s,d s)).2)=(∫ s in (0:ℝ)..t,F (x s,d s)).2 at he
      rw [←he]
      congr 1
      exact intervalIntegral.integral_congr (fun s hs=>by simp [F,hclip s hs,intermediateGapDrift])
  have h1 := hsolve X D hX hD (fun t ht=>⟨(hab t ht).1.1,(hab t ht).2.1,(hab t ht).1.2.1,(hab t ht).2.2.1⟩) hXe hDe
  have h2 := hsolve U V hU hV (fun t ht=>⟨(hab t ht).1.2.2.1,(hab t ht).2.2.2.1,(hab t ht).1.2.2.2,(hab t ht).2.2.2.2⟩) hUe hVe
  rw [←hx,←hd] at h2
  have he := h1.symm.trans h2
  exact ⟨fun t ht=>congrArg Prod.fst (he ht),fun t ht=>congrArg Prod.snd (he ht)⟩

end IGBlueprint.Lib.N3_2
