import IGBlueprint.Lib.N17_3FinCarry
import IGBlueprint.Lib.N15_8FinSpan
import IGBlueprint.Lib.N17_1FinFrame

/-!
# Node 17.3: the gaps between two reflected walls

`gap_star`: the reversed reflections of two walls have the reflected gaps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)

theorem ind_pt : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing

theorem inj_pt : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective

/-- Components in the plane and on the sphere. -/
theorem pt_comp {F : Set ℂ} {z : ℂ} (hz : z ∈ F) :
    pt '' connectedComponentIn F z = connectedComponentIn (pt '' F) (pt z) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _ ind_pt.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
  · set S := connectedComponentIn (pt '' F) (pt z)
    have hS : S ⊆ pt '' F := connectedComponentIn_subset _ _
    have e : pt '' (pt ⁻¹' S) = S := image_preimage_eq_of_subset (hS.trans (image_subset_range _ _))
    have h1 : IsPreconnected (pt ⁻¹' S) := by
      rw [← ind_pt.isPreconnected_image, e]; exact isPreconnected_connectedComponentIn
    rw [← e]
    refine image_mono (h1.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hz)) ?_)
    intro w hw
    obtain ⟨w', hw', he⟩ := hS hw
    exact inj_pt he ▸ hw'

theorem homeo_comp (T : Sph ≃ₜ Sph) {F : Set Sph} {z : Sph} (hz : z ∈ F) :
    T '' connectedComponentIn F z = connectedComponentIn (T '' F) (T z) := T.image_connectedComponentIn hz

theorem pt_diff (A : Set Sph) : pt '' (QuantumZipper.H \ pt ⁻¹' A) = half \ A := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨z, ⟨hz, h⟩, rfl⟩

/-- The points of the half-plane whose component off `A` has a point of `J` on its boundary. -/
def onSide (J : Set ℝ) (A : Set Sph) : Set Sph :=
  {q | q ∈ half \ A ∧ ∃ x ∈ J, realPt x ∉ A ∧ realPt x ∈ closure (connectedComponentIn (half \ A) q)}

theorem side_iff {A : Set Sph} {z : ℂ} (hz : z ∈ QuantumZipper.H \ pt ⁻¹' A) (x : ℝ) :
    (x : ℂ) ∈ closure (connectedComponentIn (QuantumZipper.H \ pt ⁻¹' A) z) ↔
      realPt x ∈ closure (connectedComponentIn (half \ A) (pt z)) := by
  rw [ind_pt.closure_eq_preimage_closure_image, pt_comp hz, pt_diff]; rfl

theorem right_iff {A : Set Sph} {z : ℂ} : z ∈ InteractingSLE.rightSideOf (pt ⁻¹' A) ↔ pt z ∈ onSide (Ioi 0) A := by
  constructor
  · rintro ⟨h1, x, h2, h3, h4⟩
    exact ⟨pt_diff A ▸ mem_image_of_mem _ h1, x, h2, h3, (side_iff h1 x).1 h4⟩
  · rintro ⟨h1, x, h2, h3, h4⟩
    have h1' : z ∈ QuantumZipper.H \ pt ⁻¹' A := by
      rw [← pt_diff] at h1; exact inj_pt.mem_set_image.1 h1
    exact ⟨h1', x, h2, h3, (side_iff h1' x).2 h4⟩

theorem left_iff {A : Set Sph} {z : ℂ} : z ∈ InteractingSLE.leftSideOf (pt ⁻¹' A) ↔ pt z ∈ onSide (Iio 0) A := by
  constructor
  · rintro ⟨h1, x, h2, h3, h4⟩
    exact ⟨pt_diff A ▸ mem_image_of_mem _ h1, x, h2, h3, (side_iff h1 x).1 h4⟩
  · rintro ⟨h1, x, h2, h3, h4⟩
    have h1' : z ∈ QuantumZipper.H \ pt ⁻¹' A := by
      rw [← pt_diff] at h1; exact inj_pt.mem_set_image.1 h1
    exact ⟨h1', x, h2, h3, (side_iff h1' x).2 h4⟩

/-- **The components between two walls, on the sphere.** -/
theorem between_iff {L R : Curve} {U : Region} :
    (∃ V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace, U = pt '' V) ↔
      ∃ q ∈ half \ (R.trace ∪ L.trace), q ∉ onSide (Ioi 0) R.trace ∧ q ∉ onSide (Iio 0) L.trace ∧
        U = connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by
  have e : QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) =
      QuantumZipper.H \ pt ⁻¹' (R.trace ∪ L.trace) := rfl
  constructor
  · rintro ⟨V, ⟨z, h1, h2, h3, rfl⟩, rfl⟩
    refine ⟨pt z, pt_diff _ ▸ mem_image_of_mem _ (e ▸ h1), fun h => h2 (right_iff.2 h), fun h => h3 (left_iff.2 h), ?_⟩
    rw [e, pt_comp (e ▸ h1), pt_diff]
  · rintro ⟨q, h1, h2, h3, rfl⟩
    rw [← pt_diff] at h1
    obtain ⟨z, hz, rfl⟩ := h1
    refine ⟨_, ⟨z, e ▸ hz, fun h => h2 (right_iff.1 h), fun h => h3 (left_iff.1 h), rfl⟩, ?_⟩
    rw [e, pt_comp hz, pt_diff]

theorem anti_image_half : antiH '' half = half := by
  refine Subset.antisymm ?_ fun z hz => ⟨antiExchange z, N3_2.anti_half hz, N3_2.anti_invol z⟩
  rintro _ ⟨z, hz, rfl⟩; exact N3_2.anti_half hz

theorem anti_diff (A : Set Sph) : antiH '' (half \ A) = half \ antiH '' A := by
  rw [image_sdiff antiH.injective, anti_image_half]

theorem side_anti {J : Set ℝ} (hJ : ∀ x ∈ J, x ≠ 0 ∧ x⁻¹ ∈ J) {A : Set Sph} {q : Sph}
    (h : antiExchange q ∈ onSide J (antiH '' A)) : q ∈ onSide J A := by
  obtain ⟨h1, x, h2, h3, h4⟩ := h
  have hq : q ∈ half \ A := by
    rw [← anti_diff] at h1; exact antiH.injective.mem_set_image.1 h1
  obtain ⟨hx, hx'⟩ := hJ x h2
  have e : antiH (realPt x⁻¹) = realPt x := by
    show antiExchange _ = _
    rw [N3_2.anti_real (inv_ne_zero hx), inv_inv]
  refine ⟨hq, x⁻¹, hx', fun h => h3 ⟨_, h, e⟩, ?_⟩
  have h5 : connectedComponentIn (half \ antiH '' A) (antiExchange q) = antiH '' connectedComponentIn (half \ A) q := by
    rw [homeo_comp antiH hq, anti_diff]; rfl
  rw [h5, ← antiH.image_closure] at h4
  rw [← e] at h4
  exact antiH.injective.mem_set_image.1 h4

theorem pos_inv : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 ∧ x⁻¹ ∈ Ioi (0 : ℝ) := fun _ hx => ⟨ne_of_gt hx, inv_pos.2 (mem_Ioi.1 hx)⟩
theorem neg_inv : ∀ x ∈ Iio (0 : ℝ), x ≠ 0 ∧ x⁻¹ ∈ Iio (0 : ℝ) := fun _ hx => ⟨ne_of_lt hx, inv_lt_zero.2 (mem_Iio.1 hx)⟩

theorem star_star (c : Curve) : starPath (starPath c) = c := by
  have h := turn_moved true true c antiH antiH
  have e : antiH.trans antiH = Homeomorph.refl _ := Homeomorph.ext N3_2.anti_invol
  rw [e] at h
  exact h.trans (N1_1.map_id c)

/-- The reflected chamber. -/
def mate (C : Chamber) : Chamber := (turnC true C).image antiH

theorem mate_mate (C : Chamber) : mate (mate C) = C := by
  show (turnC true ((turnC true C).image antiH)).image antiH = C
  rw [turnC_image, turnC_turnC, image_image']
  have e : (antiH ∘ antiH : SphereMap) = id := funext N3_2.anti_invol
  rw [e]
  show (⟨id '' C.U, _, _⟩ : Chamber) = C
  rw [image_id]; rfl

theorem mate_inj : Function.Injective mate := Function.LeftInverse.injective mate_mate

theorem marked_ne {C : Chamber} (h : C.marked) : C.enter ≠ C.leave := fun e => by
  have hs := chart_spec h
  rw [← hs.1.2.1, ← hs.1.2.2] at e
  exact absurd (hs.2 N17_2Chart.pt_zero_mem N17_2Chart.pole_mem e) (OnePoint.coe_ne_infty _)

/-- An arc of a wall and of its reflection. -/
theorem star_arc {L : Curve} (hL : L.Simple) (hL' : halfChord L) {a b : Sph} (h : L.precedes a b) (hab : a ≠ b) :
    (starPath L).precedes (antiExchange b) (antiExchange a) ∧
      ((starPath L).between (antiExchange b) (antiExchange a)).trace = antiExchange '' (L.between a b).trace ∧
      ((starPath L).between (antiExchange b) (antiExchange a)).openTrace =
        antiExchange '' (L.between a b).openTrace :=
  N15_8Fin.arc_move (K := univ) N3_2.continuous_antiExchange.continuousOn N3_2.anti_invol.injective.injOn hL
    (N3_2.star_simple hL) (subset_univ _) (N3_2.trace_star L)
    (by rw [(N3_2.star_half hL').1, hL'.2.1, N3_2.anti_pole]) h hab

/-- The order of a reflected wall. -/
theorem star_order {L : Curve} (hL : L.Simple) (hL' : halfChord L) {a b : Sph} :
    (starPath L).precedes (antiExchange b) (antiExchange a) ↔ L.precedes a b := by
  have h1 : ∀ {L : Curve}, L.Simple → halfChord L → ∀ {a b : Sph}, L.precedes a b →
      (starPath L).precedes (antiExchange b) (antiExchange a) := by
    intro L hL hL' a b h
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨N3_2.star_trace_iff.2 h.1, N3_2.star_trace_iff.2 h.1, le_rfl⟩
    · exact (star_arc hL hL' h hab).1
  refine ⟨fun h => ?_, h1 hL hL'⟩
  have h2 := h1 (N3_2.star_simple hL) (N3_2.star_half hL') h
  rwa [N3_2.anti_invol, N3_2.anti_invol, star_star] at h2

/-- **The gaps of the reflected walls.** -/
theorem gap_star {L R : Curve} (hL : L.Simple) (hR : R.Simple) (hL' : halfChord L) (hR' : halfChord R) {C : Chamber}
    (h : C.gap L R) : (mate C).gap (starPath L) (starPath R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hU : C.U ⊆ half := by
    obtain ⟨V, ⟨z, -, -, -, rfl⟩, e⟩ := h2
    rw [e]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, (connectedComponentIn_subset _ _ hw).1, rfl⟩
  have hne := (marked_ne h1).symm
  obtain ⟨l1, l2, l3⟩ := star_arc hL hL' h3 hne
  obtain ⟨r1, r2, r3⟩ := star_arc hR hR' h4 hne
  refine ⟨⟨_, strip_anti hU (chart_spec h1)⟩, ?_, l1, r1, ?_, ?_⟩
  · obtain ⟨q, q1, q2, q3, q4⟩ := between_iff.1 h2
    refine between_iff.2 ⟨antiExchange q, ?_, ?_, ?_, ?_⟩
    · rw [N3_2.trace_star, N3_2.trace_star, ← image_union]
      exact (anti_diff _).subset (mem_image_of_mem antiH q1)
    · rw [N3_2.trace_star]; exact fun h => q2 (side_anti pos_inv h)
    · rw [N3_2.trace_star]; exact fun h => q3 (side_anti neg_inv h)
    · show antiH '' C.U = _
      rw [q4, homeo_comp antiH q1, anti_diff, N3_2.trace_star, N3_2.trace_star, ← image_union]; rfl
  · show frontier (antiH '' C.U) = _
    rw [← antiH.image_frontier, h5, image_union]
    exact congrArg₂ _ l2.symm r2.symm
  · show Disjoint ((starPath L).between (antiExchange C.enter) (antiExchange C.leave)).openTrace
      ((starPath R).between (antiExchange C.enter) (antiExchange C.leave)).openTrace
    rw [l3, r3]
    exact (disjoint_image_iff N3_2.anti_invol.injective).2 h6

theorem gaps_star {L R : Curve} (hL : L.Simple) (hR : R.Simple) (hL' : halfChord L) (hR' : halfChord R) :
    {C : Chamber | C.gap (starPath L) (starPath R)} = mate '' {C | C.gap L R} := by
  refine Subset.antisymm (fun C hC => ⟨mate C, ?_, mate_mate C⟩) ?_
  · have := gap_star (N3_2.star_simple hL) (N3_2.star_simple hR) (N3_2.star_half hL') (N3_2.star_half hR') hC
    rwa [star_star, star_star] at this
  · rintro _ ⟨C, hC, rfl⟩; exact gap_star hL hR hL' hR' hC

end IGBlueprint.Lib.N17_3Fin
