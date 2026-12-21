import IGBlueprint.Lib.N4_1PassiveChart
import IGBlueprint.Lib.N4_1LocalTube

/-! The actual passive Möbius maps send a fixed convex neighborhood
of a real collar into the chosen target chart for a short closed
original-time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_local_tube {a T : ℝ} {w vk : ℝ≥0 → ℝ} (hsep : IsSep w vk T)
    {t L R : ℝ} (ht : t ∈ Icc 0 T) (hR : R < vk t.toNNReal)
    {O' : Set ℂ} (hO' : IsOpen O') (hmap : MapsTo (mobC a w vk t) (Complex.ofReal '' Icc L R) O') :
    ∃ ε > 0, ∃ η > 0,
      let J := Icc (0 : ℝ) T ∩ closedBall t ε
      let O := thickening η (Complex.ofReal '' Icc L R)
      IsOpen O ∧ Convex ℝ O ∧ (Complex.ofReal '' Icc L R) ⊆ O ∧
        (∀ s ∈ J, ∀ z ∈ O, z ≠ (vk s.toNNReal : ℂ)) ∧
        ∀ s ∈ J, MapsTo (mobC a w vk s) O O' := by
  let K := Complex.ofReal '' Icc L R
  let b := (R+vk t.toNNReal)/2
  have hbR : R < b := by dsimp [b]; linarith
  have hbV : b < vk t.toNNReal := by dsimp [b]; linarith
  let P := {z : ℂ | z.re < b}
  have hP : IsOpen P := isOpen_lt continuous_re continuous_const
  have hKP : K ⊆ P := by rintro _ ⟨x,hx,rfl⟩; change (x : ℂ).re < b; simpa only [ofReal_re] using hx.2.trans_lt hbR
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hv := (hsep.cont_vk t ht)
  obtain ⟨ε₀,hε₀,hnear⟩ := Metric.continuousWithinAt_iff.1 hv (vk t.toNNReal-b) (sub_pos.2 hbV)
  let J₀ := Icc (0 : ℝ) T ∩ ball t ε₀
  have ht₀ : t ∈ J₀ := ⟨ht,mem_ball_self hε₀⟩
  have hgap : ∀ s ∈ J₀, b < vk s.toNNReal := by
    intro s hs
    have h := hnear hs.1 hs.2
    rw [Real.dist_eq,abs_lt] at h
    linarith [h.1]
  have hn : ∀ s ∈ J₀, ∀ z ∈ P, z ≠ (vk s.toNNReal : ℂ) := by
    intro s hs z hz he
    have h := hgap s hs
    change z.re < b at hz
    rw [he,ofReal_re] at hz
    linarith
  have hMc : ContinuousOn (fun p : ℝ × ℂ => mobC a w vk p.1 p.2) (J₀ ×ˢ P) :=
    continuousOn_mobC_family (a := a) (J := J₀) (O := P) hsep inter_subset_left hn
  obtain ⟨η,hη,hηP,hηmap⟩ := mapsTo_local_tube (α := ℂ) (β := ℂ) (J := J₀) (O := P) (K := K) (U := O')
    (f := fun p : ℝ × ℂ => mobC a w vk p.1 p.2) hP hKc hKP hMc hO' ht₀ hmap
  let ε := min ε₀ η / 2
  have hε : 0 < ε := by positivity
  have hJ₀ : Icc (0 : ℝ) T ∩ closedBall t ε ⊆ J₀ := by
    rintro s ⟨hs,hsb⟩
    refine ⟨hs,?_⟩
    exact lt_of_le_of_lt hsb (show ε < ε₀ from (half_lt_self (lt_min hε₀ hη)).trans_le (min_le_left _ _))
  have hJη : Icc (0 : ℝ) T ∩ closedBall t ε ⊆ J₀ ∩ ball t η := by
    intro s hs
    exact ⟨hJ₀ hs,lt_of_le_of_lt hs.2 ((half_lt_self (lt_min hε₀ hη)).trans_le (min_le_right _ _))⟩
  have hKconv : Convex ℝ K := by
    change Convex ℝ (Complex.ofRealCLM.toLinearMap '' Icc L R)
    exact (convex_Icc L R).linear_image Complex.ofRealCLM.toLinearMap
  refine ⟨ε,hε,η,hη,isOpen_thickening,hKconv.thickening η,self_subset_thickening hη K,?_,?_⟩
  · intro s hs z hz
    exact hn s (hJ₀ hs) z (hηP hz)
  · intro s hs z hz
    have hp : (s,z) ∈ (J₀ ∩ ball t η) ×ˢ thickening η K := ⟨hJη hs,hz⟩
    exact hηmap hp

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_local_tube
