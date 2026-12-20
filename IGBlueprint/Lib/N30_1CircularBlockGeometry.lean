import IGBlueprint.Lib.N30_1ExteriorCutGeometry

/-! A finite network of simple blocks in a circular domain admits the
one-circle disk argument block by block. Each selected block can meet
only one circle, and its other compact blocks have positive clearance
outside finite pairwise contact sets. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1CircularBlockGeometry

/-- In a circular domain, finitely many simple blocks which each meet
at most one boundary circle and have finite pairwise intersections
have a finite set of bad bank values in every complementary face. -/
theorem exists_regular_circular_banks {l n : ℕ} (a : Fin l → ℂ) (R : Fin l → ℝ)
    (hR : ∀ j, 0 < R j ∧ closedBall (a j) (R j) ⊆ D)
    (w : Fin n → ℝ → ℂ) (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1))
    (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hwO : ∀ i, arc (w i) ⊆ closure (D \ ⋃ j, closedBall (a j) (R j)))
    (hblock : ∀ i, (∀ j, Disjoint (arc (w i)) (sphere (a j) (R j))) ∨
      ∃ j, Disjoint (arc (w i)) (sphere (0 : ℂ) 1) ∧
        ∀ k, k ≠ j → Disjoint (arc (w i)) (sphere (a k) (R k)))
    (hpair : ∀ i j, i ≠ j → (arc (w i) ∩ arc (w j)).Finite)
    {A : Set ℂ} (hA : IsComp ((D \ ⋃ j, closedBall (a j) (R j)) \ ⋃ i, arc (w i)) A) :
    ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ (⋃ i, arc (w i)), p ∉ E →
        ∀ {P : Set ℂ} {f : ℂ → ℂ} {x : ℂ},
          circularDomain P → x ∈ frontier P → ContinuousOn f P →
          ContinuousWithinAt f P x → MapsTo f P A → f x = p →
          ∃ i, ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
            MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt (w i)) ∧
            G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[P] x, f z ∈ G '' (H ∩ D) := by
  let Hs := ⋃ j, closedBall (a j) (R j)
  let O := D \ Hs
  let K := ⋃ i, arc (w i)
  have hHsc : IsClosed Hs := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hClosedO : closure O ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hOutside (j : Fin l) : closure O ⊆ (ball (a j) (R j))ᶜ :=
    closure_minimal (fun z hz h => hz.2 (mem_iUnion.2 ⟨j,ball_subset_closedBall h⟩))
      isOpen_ball.isClosed_compl
  have hSphere (j : Fin l) {p : ℂ} (hp : p ∈ closure O) (hj : p ∈ closedBall (a j) (R j)) :
      p ∈ sphere (a j) (R j) := mem_sphere.2
    (le_antisymm (mem_closedBall.1 hj) (le_of_not_gt (fun h => hOutside j hp (mem_ball.2 h))))
  have hBn (i : Fin n) : ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ frontier A ∩ arc (w i), p ∉ E → (∀ k, k ≠ i → p ∉ arc (w k)) →
        ∀ {P : Set ℂ} {f : ℂ → ℂ} {x : ℂ},
          circularDomain P → x ∈ frontier P → ContinuousOn f P →
          ContinuousWithinAt f P x → MapsTo f P A → f x = p →
          ∃ G : ℂ ≃ₜ ℂ, G 0 = p ∧
            MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt (w i)) ∧
            G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[P] x, f z ∈ G '' (H ∩ D) := by
    let Kother := ⋃ k ∈ {k : Fin n | k ≠ i}, arc (w k)
    have hKother : IsClosed Kother := (Set.toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_Icc.image_of_continuousOn (hwc k)).isClosed
    have hKsplit : K = arc (w i) ∪ Kother := by
      ext z
      constructor
      · rintro hz
        obtain ⟨k,hk⟩ := mem_iUnion.1 hz
        by_cases he : k = i
        · exact Or.inl (he ▸ hk)
        · exact Or.inr (mem_iUnion₂.2 ⟨k,he,hk⟩)
      · rintro (hz | hz)
        · exact mem_iUnion.2 ⟨i,hz⟩
        · obtain ⟨k,-,hk⟩ := mem_iUnion₂.1 hz
          exact mem_iUnion.2 ⟨k,hk⟩
    rcases hblock i with houter | ⟨j,hinner,hother⟩
    · let T := Hs ∪ Kother
      have hT : IsClosed T := hHsc.union hKother
      have he : O \ K = (D \ arc (w i)) \ T := by
        change (D \ Hs) \ K = _
        rw [hKsplit]
        ext z
        dsimp [T]
        simp only [Set.mem_sdiff,mem_union]
        tauto
      have hA' : IsComp ((D \ arc (w i)) \ T) A := he ▸ hA
      obtain ⟨E,hE,hbank⟩ := N30_1DiskCutGeometry.exists_regular_banks_after_closed_cut
        (hwc i) (hwi i) ((hwO i).trans hClosedO) hT hA'
      refine ⟨E,hE,fun p hp hpE hpOther => hbank p hp hpE ?_⟩
      rintro (h | h)
      · obtain ⟨j,hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (houter j) hp.2 (hSphere j (hwO i hp.2) hj)
      · obtain ⟨k,hki,hk⟩ := mem_iUnion₂.1 h
        exact hpOther k hki hk
    · let Hother := ⋃ k ∈ {k : Fin l | k ≠ j}, closedBall (a k) (R k)
      have hHother : IsClosed Hother := (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall
      have hHsplit : Hs = closedBall (a j) (R j) ∪ Hother := by
        ext z
        constructor
        · rintro hz
          obtain ⟨k,hk⟩ := mem_iUnion.1 hz
          by_cases he : k = j
          · exact Or.inl (he ▸ hk)
          · exact Or.inr (mem_iUnion₂.2 ⟨k,he,hk⟩)
        · rintro (hz | hz)
          · exact mem_iUnion.2 ⟨j,hz⟩
          · obtain ⟨k,-,hk⟩ := mem_iUnion₂.1 hz
            exact mem_iUnion.2 ⟨k,hk⟩
      let T := Dᶜ ∪ Hother ∪ Kother
      have hT : IsClosed T := (isOpen_ball.isClosed_compl.union hHother).union hKother
      have he : O \ K = (((closedBall (a j) (R j))ᶜ \ arc (w i)) \ T) := by
        change (D \ Hs) \ K = _
        rw [hKsplit,hHsplit]
        ext z
        dsimp [T]
        simp only [Set.mem_sdiff,mem_union,mem_compl_iff]
        tauto
      have hA' : IsComp (((closedBall (a j) (R j))ᶜ \ arc (w i)) \ T) A := he ▸ hA
      obtain ⟨E,hE,hbank⟩ := N30_1ExteriorCutGeometry.exists_regular_exterior_banks
        (hwc i) (hwi i) (hR j).1 ((hwO i).trans (hOutside j)) hT hA'
      refine ⟨E,hE,fun p hp hpE hpOther => hbank p hp hpE ?_⟩
      rintro ((h | h) | h)
      · have hpS : p ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 (hClosedO (hwO i hp.2)))
            (le_of_not_gt (fun h' => h (mem_ball_zero_iff.2 h'))))
        exact disjoint_left.1 hinner hp.2 hpS
      · obtain ⟨k,hkj,hk⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hother k hkj) hp.2 (hSphere k (hwO i hp.2) hk)
      · obtain ⟨k,hki,hk⟩ := mem_iUnion₂.1 h
        exact hpOther k hki hk
  choose E hE hbank using hBn
  let Bad := (⋃ i, E i) ∪ ⋃ i, ⋃ j ∈ {j : Fin n | j ≠ i}, arc (w i) ∩ arc (w j)
  have hBad : Bad.Finite := (Set.finite_iUnion hE).union
    (Set.finite_iUnion fun i => (Set.toFinite {j : Fin n | j ≠ i}).biUnion fun j hj => hpair i j (Ne.symm hj))
  refine ⟨Bad,hBad,fun p hp hpBad P f x hP hx hf hfx hfA hxp => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.1 hp.2
  have hpE : p ∉ E i := fun h => hpBad (Or.inl (mem_iUnion.2 ⟨i,h⟩))
  have hpOther : ∀ k, k ≠ i → p ∉ arc (w k) := fun k hk he =>
    hpBad (Or.inr (mem_iUnion.2 ⟨i,mem_iUnion₂.2 ⟨k,hk,hi,he⟩⟩))
  exact ⟨i,hbank i p ⟨hp.1,hi⟩ hpE hpOther hP hx hf hfx hfA hxp⟩

end IGBlueprint.Lib.N30_1CircularBlockGeometry
