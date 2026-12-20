import IGBlueprint.Geometry
import InteractingSLE.Foundations.Topology.ThetaCurve

set_option autoImplicit false
noncomputable section
open Set Metric Topology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu
namespace IGBlueprint.Lib.N59_2

/-- The two faces of a disk crosscut have closures meeting only on the crosscut. A
connected continuation avoiding the crosscut therefore stays in the closure of
the face incident on its designated endpoint. -/
theorem disk_crosscut_closed_faces_of_open_faces {a b : ℂ} {u v w : ℝ → ℂ}
    (ha : a∈sphere (0:ℂ) 1) (hb : b∈sphere (0:ℂ) 1)
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (hw : IsArcFrom w a b)
    (huv : arc u∩arc v⊆{a,b}) (hcov : arc u∪arc v=sphere 0 1) (hin : arcInt w⊆ball 0 1)
    (hE : ball 0 1\arc w=jordanIn (arc u∪arc w)∪jordanIn (arc v∪arc w))
    (hdis : Disjoint (jordanIn (arc u∪arc w)) (jordanIn (arc v∪arc w)))
    (hU : ∀ z∈jordanIn (arc u∪arc w),connectedComponentIn (ball 0 1\arc w) z=jordanIn (arc u∪arc w))
    (hV : ∀ z∈jordanIn (arc v∪arc w),connectedComponentIn (ball 0 1\arc w) z=jordanIn (arc v∪arc w))
    (hcomp : ∀ A, IsComp (ball 0 1\arc w) A → A=jordanIn (arc u∪arc w) ∨ A=jordanIn (arc v∪arc w)) :
    ∃ U V : Set ℂ, IsComp (ball 0 1\arc w) U ∧ IsComp (ball 0 1\arc w) V ∧
      closure U=U∪(arc u∪arc w) ∧ closure V=V∪(arc v∪arc w) ∧
      closure U ∪ closure V=closedBall 0 1 ∧ closure U∩closure V⊆arc w ∧
      (∀ A, IsComp (ball 0 1\arc w) A → A=U ∨ A=V) ∧
      ∀ S : Set ℂ, IsPreconnected S → S⊆closedBall 0 1\arc w → S⊆closure U ∨ S⊆closure V := by
  let U := jordanIn (arc u∪arc w)
  let V := jordanIn (arc v∪arc w)
  have huS : arc u⊆sphere (0:ℂ) 1 := by rw [←hcov]; exact subset_union_left
  have hvS : arc v⊆sphere (0:ℂ) 1 := by rw [←hcov]; exact subset_union_right
  have huw : arc u∩arc w⊆{a,b} := by
    rintro z ⟨huz,hwz⟩
    rcases hw.mem_arc hwz with h|rfl|rfl
    · exact (Set.disjoint_left.1 sphere_disjoint_ball (huS huz) (hin h)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hvw : arc v∩arc w⊆{a,b} := by
    rintro z ⟨hvz,hwz⟩
    rcases hw.mem_arc hwz with h|rfl|rfl
    · exact (Set.disjoint_left.1 sphere_disjoint_ball (hvS hvz) (hin h)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hJu := isJordanCurve_arc_union hu hw huw
  have hJv := isJordanCurve_arc_union hv hw hvw
  have hUC : closure U=U∪(arc u∪arc w) := closure_jordanIn hJu
  have hVC : closure V=V∪(arc v∪arc w) := closure_jordanIn hJv
  have hUb : U⊆ball 0 1 := fun z hz => (show z∈ball 0 1\arc w by rw [hE]; exact Or.inl hz).1
  have hVb : V⊆ball 0 1 := fun z hz => (show z∈ball 0 1\arc w by rw [hE]; exact Or.inr hz).1
  have hwC : arc w⊆closedBall (0:ℂ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,hw.2.2.1]; exact sphere_subset_closedBall ha
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,hw.2.2.2]; exact sphere_subset_closedBall hb
    exact ball_subset_closedBall (hin ⟨t,⟨ht0,ht1⟩,rfl⟩)
  have habw : ({a,b}:Set ℂ)⊆arc w := by
    intro z hz
    rcases hz with h|h
    · subst z; exact ⟨0,by simp,hw.2.2.1⟩
    · obtain rfl := h; exact ⟨1,by simp,hw.2.2.2⟩
  have hcl : closure U∪closure V=closedBall 0 1 := by
    rw [hUC,hVC]
    ext z
    constructor
    · rintro ((h|h|h)|(h|h|h))
      · exact ball_subset_closedBall (hUb h)
      · exact sphere_subset_closedBall (huS h)
      · exact hwC h
      · exact ball_subset_closedBall (hVb h)
      · exact sphere_subset_closedBall (hvS h)
      · exact hwC h
    · intro hz
      by_cases hzw : z∈arc w
      · exact Or.inl (Or.inr (Or.inr hzw))
      by_cases hzB : z∈ball (0:ℂ) 1
      · have he : z∈U∪V := by rw [←hE]; exact ⟨hzB,hzw⟩
        exact he.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
      · have hs : z∈sphere (0:ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff] at hzB; exact le_antisymm hz (le_of_not_gt hzB)
        rw [←hcov] at hs
        exact hs.elim (fun h => Or.inl (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inl h)))
  have hclI : closure U∩closure V⊆arc w := by
    rw [hUC,hVC]
    intro z hz
    rcases hz.1 with h|h|h <;> rcases hz.2 with k|k|k
    all_goals first | exact h | exact k | exact (Set.disjoint_left.1 hdis h k).elim | exact habw (huv ⟨h,k⟩) | exact (Set.disjoint_left.1 sphere_disjoint_ball (hvS k) (hUb h)).elim | exact (Set.disjoint_left.1 sphere_disjoint_ball (huS h) (hVb k)).elim
  obtain ⟨p,hp⟩ := (JordanSides hJu).2.2.2.1
  obtain ⟨q,hq⟩ := (JordanSides hJv).2.2.2.1
  refine ⟨U,V,⟨p,by rw [hE]; exact Or.inl hp,(hU p hp).symm⟩,⟨q,by rw [hE]; exact Or.inr hq,(hV q hq).symm⟩,hUC,hVC,hcl,hclI,hcomp,?_⟩
  intro S hS hsub
  by_cases hsu : S⊆closure U
  · exact Or.inl hsu
  right
  by_contra hnv
  obtain ⟨s,hs,hsu⟩ := not_subset.1 hsu
  obtain ⟨t,ht,htv⟩ := not_subset.1 hnv
  have hcovS : S⊆closure U∪closure V := by rw [hcl]; exact hsub.trans diff_subset
  obtain ⟨p,hp,hpu,hpv⟩ := isPreconnected_closed_iff.1 hS (closure U) (closure V) isClosed_closure isClosed_closure hcovS
    ⟨t,ht,(hcovS ht).resolve_right htv⟩ ⟨s,hs,(hcovS hs).resolve_left hsu⟩
  exact (hsub hp).2 (hclI ⟨hpu,hpv⟩)

end IGBlueprint.Lib.N59_2
