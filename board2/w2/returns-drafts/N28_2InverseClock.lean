import IGBlueprint.Lib.N28_2OneSidedClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A local continuous strictly increasing correspondence has an
inverse on a closed interval whose image contains a neighborhood of
the matched time. -/
theorem local_inverse_clock {R : ℝ → ℝ} {s : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hRm : StrictMonoOn R J) (hRc : ContinuousOn R J) :
    ∃ K : Set ℝ, K ∈ 𝓝 (R s) ∧ ∃ S : ℝ → ℝ,
      S (R s) = s ∧ MapsTo S K J ∧ StrictMonoOn S K ∧ ContinuousOn S K ∧
      ∀ y ∈ K, R (S y) = y := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hJ
  let a := s-δ/2
  let b := s+δ/2
  let I := Icc a b
  have hab : a < b := by dsimp [a,b]; linarith
  have hsI : s ∈ I := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  have hIJ : I ⊆ J := by
    intro x hx
    apply hball
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [I,a,b] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have haI : a ∈ I := ⟨le_rfl,hab.le⟩
  have hbI : b ∈ I := ⟨hab.le,le_rfl⟩
  have hmono := hRm.mono hIJ
  have hInj := hmono.injOn
  have hRcont := hRc.mono hIJ
  let S := Function.invFunOn R I
  let K := Icc (R a) (R b)
  have hK : K ∈ 𝓝 (R s) := Icc_mem_nhds
    (hmono haI hsI (by dsimp [a]; linarith))
    (hmono hsI hbI (by dsimp [b]; linarith))
  have hsur : K ⊆ R '' I := intermediate_value_Icc hab.le hRcont
  have hR (y : ℝ) (hy : y ∈ K) : S y ∈ I ∧ R (S y) = y := by
    obtain ⟨x,hx,rfl⟩ := hsur hy
    change S (R x) ∈ I ∧ R (S (R x)) = R x
    rw [show S (R x) = x from hInj.leftInvOn_invFunOn hx]
    exact ⟨hx,rfl⟩
  have hScott : ContinuousOn S (R '' I) := by
    refine continuousOn_iff_isClosed.2 fun A hA => ⟨R '' (I ∩ A),
      ((isCompact_Icc.inter_right hA).image_of_continuousOn (hRcont.mono inter_subset_left)).isClosed,?_⟩
    ext y
    simp only [mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      rw [show S (R x) = x from hInj.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x,⟨hx,hy⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,⟨hx,hxA⟩,rfl⟩,_⟩
      exact ⟨by rw [show S (R x) = x from hInj.leftInvOn_invFunOn hx]; exact hxA,x,hx,rfl⟩
  refine ⟨K,hK,S,hInj.leftInvOn_invFunOn hsI,fun y hy => hIJ (hR y hy).1,?_,hScott.mono hsur,
    fun y hy => (hR y hy).2⟩
  intro x hx y hy hxy
  apply lt_of_not_ge
  intro h
  have hle := hmono.monotoneOn (hR y hy).1 (hR x hx).1 h
  rw [(hR y hy).2,(hR x hx).2] at hle
  exact hxy.not_ge hle

end IGBlueprint.Lib.N28_2
