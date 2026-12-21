import IGBlueprint.Lib.N27_5AttachedPolygon

/-! Separate entry neighborhoods for the new ordinary helpers. Their
entire premerger history lies in the corresponding neighborhood,
which is disjoint from the other path's compact postentry piece. -/

set_option autoImplicit false
noncomputable section
open Set Topology Filter Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5EntryClearance

/-- Two distinct boundary entrances, followed by paths in the open
component, miss the opposite full compact postentry arc. -/
theorem entry_not_other {D : Set ℂ} (hD : IsOpen D)
    {a b : ℝ→ℂ} {u v A B : ℝ}
    (ha : a u∈frontier D) (hb : b v∈frontier D) (hNe : a u≠b v)
    (haAfter : ∀ t∈Ioc u A,a t∈D) (hbAfter : ∀ t∈Ioc v B,b t∈D) :
    a u∉b '' Icc v B ∧ b v∉a '' Icc u A := by
  have haD : a u∉D := by
    have h := ha.2
    rwa [hD.interior_eq] at h
  have hbD : b v∉D := by
    have h := hb.2
    rwa [hD.interior_eq] at h
  constructor
  · rintro ⟨t,ht,he⟩
    rcases ht.1.eq_or_lt with h|h
    · rw [←h] at he
      exact hNe he.symm
    · exact haD (he ▸ hbAfter t ⟨h,ht.2⟩)
  · rintro ⟨t,ht,he⟩
    rcases ht.1.eq_or_lt with h|h
    · rw [←h] at he
      exact hNe he
    · exact hbD (he ▸ haAfter t ⟨h,ht.2⟩)

/-- Closed entry balls may be chosen disjoint from each other and
from the opposite compact curve, with their centers in a given
ambient observation region. -/
theorem exists_entry_balls {K L O : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hO : IsOpen O) {x y : ℂ} (hx : x∈O) (hy : y∈O)
    (hxy : x≠y) (hxL : x∉L) (hyK : y∉K) :
    ∃ ε>0,∃ δ>0,
      closedBall x ε⊆O\L ∧ closedBall y δ⊆O\K ∧
      Disjoint (closedBall x ε) (closedBall y δ) := by
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.1 (hO.sdiff hL.isClosed) x ⟨hx,hxL⟩
  obtain ⟨s,hs,hsO⟩ := Metric.isOpen_iff.1 (hO.sdiff hK.isClosed) y ⟨hy,hyK⟩
  let ε := min (r/2) (dist x y/3)
  let δ := min (s/2) (dist x y/3)
  have hd : 0<dist x y := dist_pos.2 hxy
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  refine ⟨ε,hε,δ,hδ,?_,?_,?_⟩
  · exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hrO
  · exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hsO
  · apply Set.disjoint_left.2
    intro z hz hz'
    have h := dist_triangle x z y
    have h₁ : dist x z≤ε := by rwa [dist_comm,←mem_closedBall]
    have h₂ : dist z y≤δ := hz'
    dsimp [ε,δ] at h₁ h₂
    linarith [min_le_right (r/2) (dist x y/3),min_le_right (s/2) (dist x y/3)]

/-- The whole compact postentry pieces provide the closed clearance
sets used when recruiting a new helper just before each entrance. -/
theorem exists_postentry_neighborhoods {D O : Set ℂ} (hD : IsOpen D) (hO : IsOpen O)
    {a b : ℝ→ℂ} {u v A B : ℝ}
    (hac : ContinuousOn a (Icc u A)) (hbc : ContinuousOn b (Icc v B))
    (ha : a u∈frontier D) (hb : b v∈frontier D) (hNe : a u≠b v)
    (haO : a u∈O) (hbO : b v∈O)
    (haAfter : ∀ t∈Ioc u A,a t∈D) (hbAfter : ∀ t∈Ioc v B,b t∈D) :
    ∃ ε>0,∃ δ>0,
      closedBall (a u) ε⊆O\(b '' Icc v B) ∧
      closedBall (b v) δ⊆O\(a '' Icc u A) ∧
      Disjoint (closedBall (a u) ε) (closedBall (b v) δ) := by
  obtain ⟨hx,hy⟩ := entry_not_other hD ha hb hNe haAfter hbAfter
  exact exists_entry_balls (isCompact_Icc.image_of_continuousOn hac)
    (isCompact_Icc.image_of_continuousOn hbc) hO haO hbO hNe hx hy

end IGBlueprint.Lib.N27_5EntryClearance

#print axioms IGBlueprint.Lib.N27_5EntryClearance.entry_not_other
#print axioms IGBlueprint.Lib.N27_5EntryClearance.exists_postentry_neighborhoods
