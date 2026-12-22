import IGBlueprint.Lib.N25_6TargetBranch
import IGBlueprint.Lib.N4_1ReflectionOrientation
import InteractingSLE.Spec.Sec6.Aux36FaceArm

/-! The bounded face of the mapped outer crosscut is the image of
the original cap intersected with the surviving domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

theorem post_cap_face {C : Set ℂ} (hC : IsOpen C) (hCb : IsBounded C)
    {k F : ℂ→ℂ} {E : Set ℂ} (hF : ContinuousOn F H)
    (hFD : MapsTo F H (H\E)) (hkF : ∀ w∈H,k (F w)=w)
    (hFk : ∀ z∈H\E,F (k z)=z) (hkH : MapsTo k (H\E) H)
    {K : ℝ} (hK : ∀ w∈H,‖F w-w‖≤K)
    {γ : ℝ→ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) {l r : ℝ} (hlr : l<r)
    (hγ0 : γ 0=(l:ℂ)) (hγ1 : γ 1=(r:ℂ))
    (hγH : ∀ t∈Ioo 0 1,γ t∈H)
    (hEdge : γ '' Ioo (0:ℝ) 1 = k '' (frontier C∩(H\E)))
    (hMeet : (C∩(H\E)).Nonempty) :
    let J := γ '' Icc 0 1 ∪ ofReal '' Icc l r
    let U := Sec6.innerSide J
    LQGMetric.JordanMap.IsJordanCurve J ∧ IsOpen U ∧ IsConnected U ∧ IsBounded U ∧
      U⊆H ∧ frontier U=J ∧
      (∀ w∈H,F w∈C ↔ w∈U) := by
  intro J U
  have hReal : ∀ z∈γ '' Icc (0:ℝ) 1,z.im=0→z=(l:ℂ)∨z=(r:ℂ) := by
    rintro z ⟨t,ht,rfl⟩ hz
    rcases ht.1.eq_or_lt with he|he
    · exact Or.inl (by rw [←he,hγ0])
    rcases ht.2.eq_or_lt with he'|he'
    · exact Or.inr (by rw [he',hγ1])
    · exact absurd hz (ne_of_gt (hγH t ⟨he,he'⟩))
  have hJordan : LQGMetric.JordanMap.IsJordanCurve J := by
    dsimp [J]
    rw [←Sec6.image_segPath_ofReal hlr.le]
    exact Sec7.isJordanCurve_image_union hγ (Sec6.continuous_segPath _ _).continuousOn hγi
      (Sec6.injOn_segPath (ofReal_injective.ne hlr.ne))
      (by rw [hγ0,Sec6.segPath_zero]) (by rw [hγ1,Sec6.segPath_one]) (by
        rw [Sec6.image_segPath_ofReal hlr.le]
        rintro z ⟨hz,⟨x,hx,rfl⟩⟩
        rcases hReal _ hz (ofReal_im x) with h|h
        · exact Or.inl (h.trans hγ0.symm)
        · exact Or.inr (h.trans hγ1.symm))
  have hJH : J⊆Hbar := by
    rintro z (⟨t,ht,rfl⟩|⟨x,hx,rfl⟩)
    · rcases ht.1.eq_or_lt with he|he
      · rw [←he,hγ0];exact ofReal_mem_Hbar _
      rcases ht.2.eq_or_lt with he'|he'
      · rw [he',hγ1];exact ofReal_mem_Hbar _
      · exact le_of_lt (show 0<(γ t).im from hγH t ⟨he,he'⟩)
    · exact ofReal_mem_Hbar _
  have hJR : ∀ x : ℝ,(x:ℂ)∈J↔x∈Icc l r := by
    intro x
    constructor
    · rintro (h|⟨y,hy,he⟩)
      · rcases hReal _ h (ofReal_im x) with he|he
        · rw [ofReal_injective he];exact left_mem_Icc.2 hlr.le
        · rw [ofReal_injective he];exact right_mem_Icc.2 hlr.le
      · exact (ofReal_injective he) ▸ hy
    · exact fun h=>Or.inr ⟨x,h,rfl⟩
  have hJC : ∀ w∈J,w∈H→F w∉C := by
    intro w hw hwH
    have hwArc : w∈γ '' Ioo (0:ℝ) 1 := by
      rcases hw with ⟨t,ht,rfl⟩|⟨x,hx,rfl⟩
      · refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
        · intro he;rw [←he,hγ0] at hwH;exact absurd (show 0<((l:ℂ)).im from hwH) (by simp)
        · intro he;rw [he,hγ1] at hwH;exact absurd (show 0<((r:ℂ)).im from hwH) (by simp)
      · exact absurd (show 0<((x:ℂ)).im from hwH) (by simp)
    rw [hEdge] at hwArc
    obtain ⟨z,⟨hzfr,hzD⟩,rfl⟩ := hwArc
    rw [hFk z hzD]
    exact (hC.frontier_eq ▸ hzfr).2
  have hfr : ∀ w∈H,F w∈frontier C→w∈J := by
    intro w hw hwfr
    have he : w∈γ '' Ioo (0:ℝ) 1 := by
      rw [hEdge]
      exact ⟨F w,⟨hwfr,hFD hw⟩,hkF w hw⟩
    exact Or.inl (image_mono Ioo_subset_Icc_self he)
  have hCF : ∃ p∈H,F p∈C := by
    obtain ⟨z,hzC,hzD⟩ := hMeet
    exact ⟨k z,hkH hzD,by rw [hFk z hzD];exact hzC⟩
  obtain ⟨⟨x,hx,hUeq⟩,hb,hfrU,-,ho,-,-,hp,-⟩ := Sec6.jordan_sides hJordan hJH
  have hUn : U.Nonempty := ⟨x,(Set.ext_iff.1 hUeq x).2 (mem_connectedComponentIn hx)⟩
  exact ⟨hJordan,ho,⟨hUn,hp⟩,hb,Sec6.innerSide_subset_H hJordan hJH,hfrU,
    fun w hw=>Sec6.mem_innerSide_iff hJordan hJH hJR hC hCb hF hK hJC hfr hCF hw⟩

end IGBlueprint.Lib.N25_6
