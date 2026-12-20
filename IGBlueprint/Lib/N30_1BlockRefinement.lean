import IGBlueprint.Lib.N30_1ArcBlocks
import IGBlueprint.Lib.N30_1RecordedBlocks
import IGBlueprint.Lib.N30_1Arc

/-! Refine a compact real interval into finitely many nondegenerate
blocks, each meeting at most one prescribed disjoint closed set.
The closed intervals cover the original interval, and distinct blocks
intersect only in finitely many endpoints. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open scoped unitInterval
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1BlockRefinement

/-- A compact traversal on a real interval has a finite nondegenerate
subdivision subordinate to a disjoint family of closed sets. -/
theorem exists_refinement {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (K : ι → Set X) (hK : ∀ i, IsClosed (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j))
    {a b : ℝ} (hab : a < b) {q : ℝ → X} (hqc : ContinuousOn q (Icc a b)) :
    ∃ B : Set (ℝ × ℝ), B.Finite ∧
      (∀ p ∈ B, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
        ∀ x y, x ∈ Icc p.1 p.2 → y ∈ Icc p.1 p.2 →
          ∀ i j, q x ∈ K i → q y ∈ K j → i = j) ∧
      (∀ p ∈ B, ∀ r ∈ B, p ≠ r → (Icc p.1 p.2 ∩ Icc r.1 r.2).Finite) ∧
      Icc a b = ⋃ p ∈ B, Icc p.1 p.2 := by
  let s (t : unitInterval) : ℝ := a+(b-a)*(t : ℝ)
  have hsm (t : unitInterval) : s t ∈ Icc a b := N30_1Arc.mem_Icc_affine hab t.2
  have hs0 : s 0 = a := by simp [s]
  have hs1 : s 1 = b := by simp [s] <;> ring
  have hss : StrictMono s := fun t v h => by
    dsimp [s]
    linarith [mul_lt_mul_of_pos_left (show (t : ℝ) < (v : ℝ) from h) (sub_pos.2 hab)]
  have hsc : Continuous s := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hsr : range s = Icc a b := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨t,ht⟩
      exact ht ▸ hsm t
    · rintro z hz
      have hba : 0 < b-a := sub_pos.2 hab
      let t : unitInterval := ⟨(z-a)/(b-a),div_nonneg (sub_nonneg.2 hz.1) hba.le,
        (div_le_one hba).2 (sub_le_sub_right hz.2 a)⟩
      refine ⟨t,?_⟩
      change a+(b-a)*((z-a)/(b-a)) = z
      rw [mul_div_cancel₀ _ hba.ne',add_sub_cancel]
  have hsI (t v : unitInterval) : s '' Icc t v = Icc (s t) (s v) := by
    refine subset_antisymm (image_subset_iff.2 fun _ h => ⟨hss.monotone h.1,hss.monotone h.2⟩) ?_
    intro z hz
    obtain ⟨u,rfl⟩ := hsr.symm ▸ (show z ∈ Icc a b from
      ⟨(hsm t).1.trans hz.1,hz.2.trans (hsm v).2⟩)
    exact ⟨u,⟨hss.le_iff_le.1 hz.1,hss.le_iff_le.1 hz.2⟩,rfl⟩
  have hq' : Continuous (q ∘ s) := continuousOn_univ.1
    (hqc.comp hsc.continuousOn (fun t _ => hsm t))
  obtain ⟨t,h0,hmono,⟨m,hm⟩,hblock⟩ := N30_1ArcBlocks.exists_blocks_meeting_at_most_one K hK hdis hq'
  let J := {j : ℕ | j < m ∧ t j < t (j+1)}
  have hJ : J.Finite := (finite_lt_nat m).subset fun j hj => hj.1
  let bnds (j : J) : ℝ × ℝ := (s (t j),s (t (j+1)))
  letI := hJ.fintype
  let B := range bnds
  refine ⟨B,finite_range _,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    refine ⟨(hsm (t j)).1,hss j.2.2,(hsm (t (j+1))).2,?_⟩
    intro x y hx hy i k hxi hyk
    change x ∈ Icc (s (t j)) (s (t (j+1))) at hx
    change y ∈ Icc (s (t j)) (s (t (j+1))) at hy
    rw [← hsI] at hx hy
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨u,hu,rfl⟩ := hy
    exact hblock j v u hv hu i k hxi hyk
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hne
    have hjk : j.val ≠ k.val := fun h => hne (congrArg bnds (Subtype.ext h))
    rcases lt_or_gt_of_ne hjk with h | h
    · have hsep : s (t (j+1)) ≤ s (t k) := hss.monotone (hmono (Nat.succ_le_of_lt h))
      refine (finite_singleton (s (t (j+1)))).subset ?_
      rintro z ⟨hzj,hzk⟩
      exact le_antisymm hzj.2 (hsep.trans hzk.1)
    · have hsep : s (t (k+1)) ≤ s (t j) := hss.monotone (hmono (Nat.succ_le_of_lt h))
      refine (finite_singleton (s (t (k+1)))).subset ?_
      rintro z ⟨hzj,hzk⟩
      exact le_antisymm hzk.2 (hsep.trans hzj.1)
  · refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨v,rfl⟩ := hsr.symm ▸ hz
      obtain ⟨j,hjm,hj,hv⟩ := N30_1RecordedBlocks.exists_nontrivial_block h0 (hm m le_rfl) hmono v
      let k : J := ⟨j,hjm,hj⟩
      exact mem_iUnion₂.2 ⟨bnds k,mem_range_self k,hss.monotone hv.1,hss.monotone hv.2⟩
    · rintro z hz
      obtain ⟨_,⟨j,rfl⟩,hzj⟩ := mem_iUnion₂.1 hz
      exact ⟨(hsm (t j)).1.trans hzj.1,hzj.2.trans (hsm (t (j+1))).2⟩

/-- The outer circle and all inner circles of a circular domain make
a disjoint family of closed sets. -/
theorem circular_boundary_pairwise {l : ℕ} (a : Fin l → ℂ) (R : Fin l → ℝ)
    (hR : ∀ j, closedBall (a j) (R j) ⊆ D)
    (hdis : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (R i)) (closedBall (a j) (R j))) :
    let C : Option (Fin l) → Set ℂ := fun j => j.elim (sphere 0 1) (fun i => sphere (a i) (R i))
    (∀ i, IsClosed (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) := by
  let C : Option (Fin l) → Set ℂ := fun j => j.elim (sphere 0 1) (fun i => sphere (a i) (R i))
  have hOuter (j : Fin l) : Disjoint (sphere (0 : ℂ) 1) (sphere (a j) (R j)) :=
    disjoint_left.2 fun _ hx hy =>
      (mem_ball_zero_iff.1 (hR j (sphere_subset_closedBall hy))).ne (mem_sphere_zero_iff_norm.1 hx)
  refine ⟨fun i => by cases i <;> exact isClosed_sphere,?_⟩
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact hOuter j
  | some i =>
    cases j with
    | none => exact (hOuter i).symm
    | some j =>
      exact disjoint_left.2 fun z hz hw => disjoint_left.1
        (hdis i j (fun h => hij (congrArg Option.some h))) (sphere_subset_closedBall hz) (sphere_subset_closedBall hw)

end IGBlueprint.Lib.N30_1BlockRefinement
