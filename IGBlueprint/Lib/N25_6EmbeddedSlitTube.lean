import IGBlueprint.Lib.N25_6FiniteCollar
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N25_6JordanEnds

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA N5_4
open InteractingSLE.WangWu (jordanIn)
open InteractingSLE.Foundations.ThetaCurve
open scoped Classical

/-- The finite crosscut with two distinct real endpoint collars can be
enclosed in one embedded Jordan disk in the original slit domain. Its
closed boundary meets the original boundary only in the protected
endpoint collars, and the whole open crosscut is included. -/
theorem embedded_slit_tube {U : Set ℂ} {f K₀ K₁ : ℂ→ℂ} {w : ℝ→ℂ}
    {a b r₀ r₁ : ℝ} (ha : 0<r₀) (hb : 0<r₁) (hab : a≠b)
    (hsep : Disjoint (ball (a:ℂ) r₀) (ball (b:ℂ) r₁))
    (hkd : Disjoint (K₀ '' ball (a:ℂ) r₀) (K₁ '' ball (b:ℂ) r₁))
    (hf : SupercriticalConformalCovariance.IsConformalBijection f H U)
    (hK₀ : DifferentiableOn ℂ K₀ (ball (a:ℂ) r₀))
    (hK₁ : DifferentiableOn ℂ K₁ (ball (b:ℂ) r₁))
    (hKi₀ : InjOn K₀ (ball (a:ℂ) r₀)) (hKi₁ : InjOn K₁ (ball (b:ℂ) r₁))
    (he₀ : EqOn K₀ f (ball (a:ℂ) r₀∩H))
    (he₁ : EqOn K₁ f (ball (b:ℂ) r₁∩H))
    (hbd₀ : ∀ z∈ball (a:ℂ) r₀,z.im=0→K₀ z∉U)
    (hbd₁ : ∀ z∈ball (b:ℂ) r₁,z.im=0→K₁ z∉U)
    (hw : IsArcFrom w (a:ℂ) (b:ℂ)) (hwH : arcInt w⊆H) :
    ∃ v : ℂ→ℂ,ContinuousOn v (closedBall 0 1)∧InjOn v (closedBall 0 1)∧
      v (-1)=K₀ a∧v 1=K₁ b∧IsOpen (v '' ball 0 1)∧
      v '' ball 0 1⊆U∧f '' arcInt w⊆v '' ball 0 1∧
      v '' closedBall 0 1⊆U∪(K₀ '' ball (a:ℂ) r₀)∪(K₁ '' ball (b:ℂ) r₁)∧
      v '' ball 0 1=jordanIn (v '' sphere 0 1)∧
      (∃ d>0,K₀ '' (ball (a:ℂ) d∩H)⊆v '' ball 0 1)∧
      (∃ d>0,K₁ '' (ball (b:ℂ) d∩H)⊆v '' ball 0 1) := by
  let B₀:=ball (a:ℂ) r₀
  let B₁:=ball (b:ℂ) r₁
  let O:=H∪B₀∪B₁
  have hO : IsOpen O := (isOpen_H.union isOpen_ball).union isOpen_ball
  have haB : (a:ℂ)∈B₀:=mem_ball_self ha
  have hbB : (b:ℂ)∈B₁:=mem_ball_self hb
  have hwO : arc w⊆O := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases ht₀ : t=0
    · subst t;rw [hw.2.2.1];exact Or.inl (Or.inr haB)
    by_cases ht₁ : t=1
    · subst t;rw [hw.2.2.2];exact Or.inr hbB
    exact Or.inl (Or.inl (hwH ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),
      lt_of_le_of_ne ht.2 ht₁⟩,rfl⟩))
  obtain ⟨g,hgc,hgi,hg₀,hg₁,hgO,hgo,hgH,hgReal,hgCol,hgj,hgArc⟩ :=
    exists_crosscut_corridor_with_arc hw hab hwH hO hwO isOpen_ball isOpen_ball haB hbB
  let k (z : ℂ) := if z∈B₀ then K₀ z else if z∈B₁ then K₁ z else f z
  have hk₀ : EqOn k K₀ B₀ := fun z hz=>by simp [k,hz]
  have hk₁ : EqOn k K₁ B₁ := fun z hz=>by
    have hn : z∉B₀:=fun h=>Set.disjoint_left.1 hsep h hz
    simp [k,hn,hz]
  have hkH : EqOn k f H := by
    intro z hz
    by_cases h₀ : z∈B₀
    · rw [hk₀ h₀];exact he₀ ⟨h₀,hz⟩
    by_cases h₁ : z∈B₁
    · rw [hk₁ h₁];exact he₁ ⟨h₁,hz⟩
    simp [k,h₀,h₁]
  have hkD : DifferentiableOn ℂ k O :=
    ((hf.1.congr hkH).union_of_isOpen (hK₀.congr hk₀) isOpen_H isOpen_ball).union_of_isOpen
      (hK₁.congr hk₁) (isOpen_H.union isOpen_ball) isOpen_ball
  have hgBar : g '' closedBall 0 1⊆Hbar := by
    have hcl : g '' closedBall 0 1⊆closure (g '' ball 0 1) := by
      rw [←closure_ball (0:ℂ) one_ne_zero]
      exact (by rw [closure_ball (0:ℂ) one_ne_zero];exact hgc :
        ContinuousOn g (closure (ball 0 1))).image_closure
    exact hcl.trans (by rw [←InteractingSLE.closure_H];exact closure_mono hgH)
  have hkMap : MapsTo k O (U∪K₀ '' B₀∪K₁ '' B₁) := by
    intro z hz
    rcases hz with (hz|hz)|hz
    · rw [hkH hz];exact Or.inl (Or.inl (hf.2.mapsTo hz))
    · rw [hk₀ hz];exact Or.inl (Or.inr ⟨z,hz,rfl⟩)
    · rw [hk₁ hz];exact Or.inr ⟨z,hz,rfl⟩
  have hkCases (z : ℂ) (hz : z∈O∩Hbar) :
      (z∈H ∧ k z∈U) ∨ (z∈B₀∧z.im=0∧k z∉U) ∨ (z∈B₁∧z.im=0∧k z∉U) := by
    by_cases h : z∈H
    · exact Or.inl ⟨h,by rw [hkH h];exact hf.2.mapsTo h⟩
    have hr : z.im=0 := le_antisymm (le_of_not_gt h) hz.2
    rcases hz.1 with (h'|h')|h'
    · exact (h h').elim
    · exact Or.inr (Or.inl ⟨h',hr,by rw [hk₀ h'];exact hbd₀ z h' hr⟩)
    · exact Or.inr (Or.inr ⟨h',hr,by rw [hk₁ h'];exact hbd₁ z h' hr⟩)
  have hkInj : InjOn k (O∩Hbar) := by
    intro z hz y hy he
    rcases hkCases z hz with ⟨hzH,hzU⟩|⟨hzB,_,hzU⟩|⟨hzB,_,hzU⟩ <;>
      rcases hkCases y hy with ⟨hyH,hyU⟩|⟨hyB,_,hyU⟩|⟨hyB,_,hyU⟩
    · exact hf.2.injOn hzH hyH (by rwa [hkH hzH,hkH hyH] at he)
    · exact (hyU (he ▸ hzU)).elim
    · exact (hyU (he ▸ hzU)).elim
    · exact (hzU (he.symm ▸ hyU)).elim
    · exact hKi₀ hzB hyB (by rwa [hk₀ hzB,hk₀ hyB] at he)
    · exact (Set.disjoint_left.1 hkd ⟨z,hzB,(hk₀ hzB).symm⟩
        ⟨y,hyB,(hk₁ hyB).symm.trans he.symm⟩).elim
    · exact (hzU (he.symm ▸ hyU)).elim
    · exact (Set.disjoint_left.1 hkd ⟨y,hyB,(hk₀ hyB).symm⟩
        ⟨z,hzB,(hk₁ hzB).symm.trans he⟩).elim
    · exact hKi₁ hzB hyB (by rwa [hk₁ hzB,hk₁ hyB] at he)
  let v:=k∘g
  have hvc : ContinuousOn v (closedBall 0 1) :=
    hkD.continuousOn.comp hgc (fun z hz=>hgO ⟨z,hz,rfl⟩)
  have hvi : InjOn v (closedBall 0 1) := hkInj.comp hgi
    (fun z hz=>⟨hgO ⟨z,hz,rfl⟩,hgBar ⟨z,hz,rfl⟩⟩)
  have hvimg : v '' ball 0 1=f '' (g '' ball 0 1) := by
    rw [show v=k∘g from rfl,image_comp]
    exact (hkH.mono hgH).image_eq
  have hvo : IsOpen (v '' ball 0 1) := by
    rw [hvimg]
    exact SmallGammaGeodesics.CC.isOpen_image_conf hgo (hf.1.mono hgH) (hf.2.injOn.mono hgH)
  have hvSub : v '' ball 0 1⊆U := by
    rw [hvimg]; rintro _ ⟨z,hz,rfl⟩; exact hf.2.mapsTo (hgH hz)
  refine ⟨v,hvc,hvi,by simp [v,hg₀,hk₀ haB],by simp [v,hg₁,hk₁ hbB],
    hvo,hvSub,by rw [hvimg]; exact image_mono hgArc,?_,
    N30_1DiskEmbedding.image_disk_eq_jordanIn hvc hvi hvo,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩;exact hkMap (hgO ⟨z,hz,rfl⟩)
  · obtain ⟨d,hd,hsub⟩:=hgCol a (by simp)
    refine ⟨min d r₀,lt_min hd ha,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [he₀ ⟨ball_subset_ball (min_le_right d r₀) hz.1,hz.2⟩,hvimg]
    exact ⟨z,hsub ⟨ball_subset_ball (min_le_left d r₀) hz.1,hz.2⟩,rfl⟩
  · obtain ⟨d,hd,hsub⟩:=hgCol b (by simp)
    refine ⟨min d r₁,lt_min hd hb,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [he₁ ⟨ball_subset_ball (min_le_right d r₁) hz.1,hz.2⟩,hvimg]
    exact ⟨z,hsub ⟨ball_subset_ball (min_le_left d r₁) hz.1,hz.2⟩,rfl⟩

end IGBlueprint.Lib.N25_6
