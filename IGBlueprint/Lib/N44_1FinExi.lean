import IGBlueprint.Lib.N44_1FinLeg
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 44.1: the filling, from the steps

`common`: two dense lists of seeds are parts of one. `exists_fill`: one measurable function of the field passes almost surely through
every given dense list in the order of the arms. `highOrder_of`: it satisfies the clauses of `highOrder`, and it is the only one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- All steps. -/
structure All : Prop where
  fill : FillStep
  sub : SubStep
  code : CodeStep
  grow : GrowStep
  agree : AgreeStep
  turn : TurnStep
  back : BackStep
  pocket : PocketStep
  null : NullStep
  ray : RayStep
  order : OrderStep

/-! ### Lists of seeds -/

/-- An injective enumeration of a countable dense subset of the half-plane. -/
theorem enum {A : Set ℂ} (hA : A.Countable) (hH : A ⊆ H) (hd : H ⊆ closure A) : ∃ e, inHalf e ∧ range e = A := by
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at hd
    have h1 : (H : Set ℂ).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) + Complex.I) (fun a b hab => ?_) fun n => ?_
      · have : (a : ℂ) = b := add_right_cancel hab
        exact_mod_cast this
      · show 0 < ((n : ℂ) + Complex.I).im; simp
    exact h1 (hf.subset hd)
  have := hA.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨⟨hr.symm ▸ hH, hr.symm ▸ hd⟩, Subtype.val_injective.comp e.injective⟩, hr⟩

theorem lift_list {e z : SeedList} (h : range z ⊆ range e) : ∃ σ : ℕ → ℕ, z = e ∘ σ := by
  choose σ hσ using fun i => h ⟨i, rfl⟩
  exact ⟨σ, funext fun i => (hσ i).symm⟩

/-- **Two dense lists are parts of one.** -/
theorem common {z z' : SeedList} (hz : inHalf z) (hz' : inHalf z') :
    ∃ e, inHalf e ∧ ∃ σ τ : ℕ → ℕ, z = e ∘ σ ∧ z' = e ∘ τ := by
  obtain ⟨e, he, hr⟩ := enum ((countable_range z).union (countable_range z')) (union_subset hz.1.1 hz'.1.1)
    (hz.1.2.trans (closure_mono subset_union_left))
  obtain ⟨σ, hσ⟩ := lift_list (e := e) (z := z) (hr ▸ subset_union_left)
  obtain ⟨τ, hτ⟩ := lift_list (e := e) (z := z') (hr ▸ subset_union_right)
  exact ⟨e, he, σ, τ, hσ, hτ⟩

/-- A dense list through a given point. -/
theorem list_through {v : ℂ} (hv : v ∈ H) : ∃ z, inHalf z ∧ ∃ m, z m = v := by
  obtain ⟨d, hd, -⟩ := N43_2Fin.exists_list Subset.rfl subset_closure
  obtain ⟨e, he, hr⟩ := enum ((countable_range d).insert v) (insert_subset hv hd.1) (hd.2.trans (closure_mono (subset_insert _ _)))
  have : v ∈ range e := hr ▸ mem_insert _ _
  obtain ⟨m, hm⟩ := this
  exact ⟨e, he, m, hm⟩

/-! ### Measurability -/

theorem aem_decide {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Set Ω} [DecidablePred (· ∈ S)]
    (h : NullMeasurableSet S P) : AEMeasurable (fun x => decide (x ∈ S)) P := by
  classical
  obtain ⟨T, hT, hST⟩ := h
  refine ⟨fun x => decide (x ∈ T), measurable_to_bool ?_, ?_⟩
  · have : (fun x => decide (x ∈ T)) ⁻¹' {true} = T := by ext y; simp
    rw [this]; exact hT
  · filter_upwards [hST] with x hx
    exact decide_eq_decide.2 (iff_of_eq hx)

theorem measurable_path : Measurable MatchedArm.path := by
  have h : Measurable fun a : MatchedArm => (a.incoming, a.gap, a.restart, a.path, a.finalGap) := comap_measurable _
  exact (((h.snd).snd).snd).fst

variable {K : ℝ} {w : Word}

theorem prob (K : ℝ) (w : Word) : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w

theorem std (K : ℝ) (w : Word) : StdAe (w.field K) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact N26_1Fin.stdAe_std _

theorem aem_leg (h43 : N43_3Fin.Statement flip) (hK : 8 ≤ K) (hw : w.twoEnded K) {v : ℂ} (hv : v ∈ H) (s : Side) :
    AEMeasurable (leg K w s v) (w.field K) := by
  obtain ⟨f, p, q, hf⟩ := N43_4Fin.exists_strip
  obtain ⟨-, a, ha, hae⟩ := (h43 K w _ p q f v ∅ hK hw hv N43_4Fin.bounded_disc hf).2.2.1
  have h1 : AEMeasurable (N43_3Fin.matchingPair flip K w v) (w.field K) := ⟨a, ha, hae.mono fun _ h => h.symm⟩
  cases s
  · exact (measurable_path.comp measurable_fst).comp_aemeasurable h1
  · exact (measurable_path.comp measurable_snd).comp_aemeasurable h1

open scoped Classical in
theorem aem_order (S : All) (h43 : N43_3Fin.Statement flip) (hK : 8 ≤ K) (hw : w.twoEnded K) {z : SeedList} (hz : inHalf z) :
    AEMeasurable (fun g => orderCode (before z (legs K w z g))) (w.field K) := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => ?_
  refine aem_decide (S := {g | pt (z i) ∈ opening (leg K w .left (z j) g) (leg K w .right (z j) g)}) ?_
  refine S.order _ _ _ (aem_leg h43 hK hw (hzH j) _) (aem_leg h43 hK hw (hzH j) _) ?_ _ (hzH i)
  filter_upwards [ae_shape h43 hK hw (hzH j) ∅] with g hg
  have key : ∀ s : Side, (leg K w s (z j) g).trace ⊆ closure half := fun s => by
    obtain ⟨-, a2, a3, a4, -⟩ := hg s
    have hsh : ∀ s : Side, s.physicalRay ⊆ closure half := fun s => by
      rintro _ ⟨x, -, rfl⟩; exact frontier_subset_closure (N17_2Far.pt_real_mem x)
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, show (leg K w s (z j) g).run 0 = pt (z j) from a2]; exact subset_closure ⟨_, hzH j, rfl⟩
    · rcases ht.2.eq_or_lt with h' | h'
      · rw [h']; exact hsh s a3
      · rcases a4 ⟨t, ⟨h, h'⟩, rfl⟩ with h2 | h2
        · exact subset_closure h2
        · exact hsh _ h2
  exact ⟨key _, key _⟩

/-! ### The filling -/

/-- The curve `G g` passes through every given dense list in the order of the arms. -/
def Good (K : ℝ) (w : Word) (G : HGraph) : Prop :=
  ∀ z, inHalf z → ∀ᵐ g ∂w.field K, Legs z (legs K w z g) ∧ Fills z (legs K w z g) (G g)

/-- **One measurable curve for all lists.** -/
theorem exists_fill (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K)
    (hw : w.twoEnded K) : ∃ G : HGraph, Measurable G ∧ Good K w G := by
  obtain ⟨z₀, hz₀, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  obtain ⟨Θ, hΘ, hc⟩ := S.code z₀ hz₀
  have hG₀ := hΘ.comp_aemeasurable (aem_order S h43 hK hw hz₀)
  refine ⟨hG₀.mk _, hG₀.measurable_mk, fun z hz => ?_⟩
  obtain ⟨e, he, σ, τ, hσ, hτ⟩ := common hz₀ hz
  filter_upwards [ae_legs S.pocket h43 h44 hK hw he, ae_legs S.pocket h43 h44 hK hw hz, hG₀.ae_eq_mk] with g h1 h2 h3
  refine ⟨h2, ?_⟩
  obtain ⟨c, h4⟩ := S.fill _ _ h1
  have h5 := S.sub _ _ _ h1 h4 σ (hσ ▸ hz₀)
  have h6 := S.sub _ _ _ h1 h4 τ (hτ ▸ hz)
  have h7 : hG₀.mk _ g = c := by
    rw [← h3]
    have h8 := hc c h5.cross (hσ ▸ h5.visits)
    rw [← h8]
    show Θ _ = Θ _
    congr 1
    subst hσ
    exact congrArg orderCode h5.order.symm
  rw [h7]
  subst hτ
  exact h6

/-- Two curves through the same seeds in the same order are equal. -/
theorem same_curve (S : All) {z : SeedList} (hz : inHalf z) {c d : Curve} (hc : Crosses c) (hd : Crosses d) (h1 : c.denseVisits z)
    (h2 : d.denseVisits z) (h : c.visitOrder z = d.visitOrder z) : c = d := by
  obtain ⟨Θ, -, hΘ⟩ := S.code z hz
  rw [← hΘ c hc h1, ← hΘ d hd h2, h]

theorem highOrder_of (S : All) (h43 : N43_3Fin.Statement flip) (hK : 8 ≤ K) (hw : w.twoEnded K) {G : HGraph} (hG : Measurable G)
    (hg : Good K w G) : highOrder flip K w G := by
  have := prob K w
  obtain ⟨z₀, hz₀, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have hzH : ∀ i, z₀ i ∈ H := fun i => hz₀.1.1 ⟨i, rfl⟩
  refine ⟨hG, ?_, (hg z₀ hz₀).mono fun g h => h.2.cross, fun v hv => ?_, fun z hz => ?_⟩
  · obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
    obtain ⟨D, hD, hDi⟩ := S.ray (dual K) (Side.θ .left) (w.unsigned K) z₀ hk.1 hk2 (N43_3Fin.steps_valid K w) hz₀
    have h1 := ae_all_iff.2 fun i => ae_stem h43 hK hw (hzH i)
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have hne : Nonempty HField := ⟨0⟩
    refine N32_3Fin.recovers_std (std K w) hG.aemeasurable aemeasurable_id
      (D := {g | (Legs z₀ (legs K w z₀ g) ∧ Fills z₀ (legs K w z₀ g) (G g)) ∧ -g ∈ D ∧
        ∀ i, ∀ s : Side, Stem (first K w s (z₀ i) g) (leg K w s (z₀ i) g)})
      ((hg z₀ hz₀).and ((ae_signed hD).and h1)) fun g ⟨⟨a1, a2⟩, a3, a4⟩ g' ⟨⟨b1, b2⟩, b3, b4⟩ he => ?_
    have e1 : legs K w z₀ g = legs K w z₀ g' := S.back _ _ _ (G g) a1 b1 a2 (he ▸ b2)
    have e2 := hDi _ a3 _ b3 fun i => by
      have e3 : leg K w .left (z₀ i) g = leg K w .left (z₀ i) g' := congrFun (congrFun e1 .left) i
      exact (a4 i .left).unique (e3 ▸ b4 i .left)
    exact neg_injective e2
  · obtain ⟨z, hz, m, rfl⟩ := list_through hv
    exact (hg z hz).mono fun g h => h.2.past m
  · exact (hg z hz).mono fun g h => ⟨h.2.dense, h.2.visits, h.2.order⟩

theorem highOrder_unique (S : All) {G G' : HGraph} (h : highOrder flip K w G) (h' : highOrder flip K w G') : G =ᵐ[w.field K] G' := by
  obtain ⟨z₀, hz₀, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  filter_upwards [h.2.2.1, h'.2.2.1, h.2.2.2.2 z₀ hz₀, h'.2.2.2.2 z₀ hz₀] with g a1 a2 a3 a4
  exact same_curve S hz₀ a1 a2 a3.2.1 a4.2.1 (a3.2.2.trans a4.2.2.symm)

/-- **The first three clauses of the node.** -/
theorem highFill_spec (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K) :
    highOrder flip K w (highFill flip K w) ∧ Good K w (highFill flip K w) := by
  obtain ⟨G, hG, hg⟩ := exists_fill S h43 h44 hK hw
  have h1 := highOrder_of S h43 hK hw hG hg
  have h2 : highOrder flip K w (highFill flip K w) := Classical.epsilon_spec ⟨G, h1⟩
  refine ⟨h2, fun z hz => ?_⟩
  filter_upwards [hg z hz, highOrder_unique S h1 h2] with g a1 a2
  exact ⟨a1.1, a2 ▸ a1.2⟩

end IGBlueprint.Lib.N44_1Fin
