import IGBlueprint.Lib.N69_3FinChd
import IGBlueprint.Lib.N69_3FinNeb
import IGBlueprint.Lib.N69_3FinEnd

/-!
# Node 69.3: `CopyStep`

**`copyStep : Open42_2 → Alphabet A → CopyStep A`**: every program runs in every copy from the source to the closing, on the chord, off the near bank, and holds
the first pending angle at the end. The only input is 42.2 (first visit of a stopped tip), for the clause `chord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (Open42_2)
open IGBlueprint.Lib.N69_2Fin (gap_ne)

variable {K : ℝ} {w : Word} {u : ℂ} {A : Set ℝ} {q : HitProgram}

theorem progs_countable (hA : A.Countable) : (Progs A).Countable := by
  have : Countable A := hA.to_subtype
  let F : List (A × HitName) × Option A → HitProgram := fun x => ⟨x.1.map fun y => ((y.1 : ℝ), y.2), x.2.map Subtype.val⟩
  refine Countable.union ((countable_range F).mono fun p hp => ?_) (countable_range _)
  obtain ⟨⟨-, h2⟩, h3⟩ := hp
  obtain ⟨ts, l⟩ := p
  obtain ⟨θ, rfl⟩ := Option.isSome_iff_exists.1 h3
  have h4 : ∀ t ∈ ts, t.1 ∈ A := fun t ht => h2 _ (List.mem_append_left _ (List.mem_map_of_mem ht))
  have h5 : θ ∈ A := h2 θ (List.mem_append_right _ (by simp))
  refine ⟨(ts.attach.map fun t => (⟨t.1.1, h4 t.1 t.2⟩, t.1.2), some ⟨θ, h5⟩), ?_⟩
  show (⟨List.map _ (List.map _ ts.attach), _⟩ : HitProgram) = _
  rw [List.map_map]
  congr 1
  exact (List.attach_map_subtype_val ts)

theorem progs_able (hA : Alphabet A) (hq : q ∈ Progs A) : Able q := by
  rcases hq with ⟨⟨h1, h2⟩, -⟩ | ⟨s, rfl⟩
  · exact Or.inl ⟨h1, fun θ h => hA.strict (h2 θ h)⟩
  · exact Or.inr ⟨s, rfl⟩

theorem progs_last (hq : q ∈ Progs A) : q.last.isSome := by
  rcases hq with ⟨-, h⟩ | ⟨s, rfl⟩
  exacts [h, rfl]

theorem near_result {a : Arrival} {i : ℕ} (hK : 4 < K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : a.b.valid)
    (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (h0 : 0 < i) (hi : i ≤ a.index.natAbs) {V : BoundaryPlan} (hv : V.valid)
    (hV : ∀ j ∈ V, |j.θ| ≤ π / 2) {h : HField} (hP : N42_1Fin.Path (dual K) (dat K a i) V h) :
    ∀ y ∈ uIcc a.seam (srcV a i), ∀ z ∈ (Outward.result (dual K) (dat K a i) V h).state.past.trace, Rm a i z = realPt y → y = srcV a i := by
  rw [N42_1Fin.result_eq (N47_2Fin.dual_flowing hK) hv.2.2 hP]
  exact copy_near hK hk hθ hb hz h0 hi hV hP _

/-- **CopyStep.** -/
theorem copyStep (h42 : Open42_2) (hA : Alphabet A) : CopyStep A := by
  intro D K w u hK hw hu hD
  have hK4 : 4 < K := hK.1
  have hk := N56_9Fin.flowing_dual hK4
  have h1 := (ae_ball_iff (progs_countable hA.count)).2 fun q hq => copy_path hK hw hu D (progs_able hA hq)
  have h2 := (ae_ball_iff (progs_countable hA.count)).2 fun q hq => copy_chord h42 hK hw hu D (progs_able hA hq)
  filter_upwards [h1, h2, end_off hK hu hD] with g a1 a2 a3 l hS i hi q hq
  have hP := a1 q hq hS.hit i hi
  have hz := hS.slit
  have hab := progs_able hA hq
  have hg := gap_ne (i := i) hz.mid
  have hF := toD_cont (i := i) hu hz hg
  have hv : (pln D u (low K w u g) i q).valid := planOf_valid' (D := D) (hF.mono subset_closure) hab
  have hc : (pln D u (low K w u g) i q).complete := by
    have := N47_3Fin.planOf_complete (D := D) (F := toD u (low K w u g) i) (progs_last hq) []
    rwa [after_nil] at this
  obtain ⟨b1, b2, b3, b4, -, b6, -⟩ := N42_1Fin.works_of hk (dat_valid K _ i) hv hP
  have hfin : (way D K u (low K w u g) i q).finish = pole := b6 hc
  have hst : (way D K u (low K w u g) i q).start = pt 0 := b2
  have hdone : (rn D K u (low K w u g) i q).state.done = true := by
    rcases b1 with h | h
    · exact h
    · exact N42_1Fin.complete_done hc _ h
  refine ⟨hP, hdone, b4 ⟨_, N7_3Fin.start_mem _, _, N7_3Fin.finish_mem _, ?_⟩, hst, hfin, b3, a2 q hq hS.hit hz i hi, fun h0 => ?_, ?_⟩
  · show (way D K u (low K w u g) i q).start ≠ (way D K u (low K w u g) i q).finish
    rw [hfin, hst]; exact OnePoint.coe_ne_infty _
  · exact near_result hK4 rfl (by show Side.right.θ + π - π = _; ring) (N47_2Fin.outerSteps_valid K w) hz h0 hi hv (planOf_angles' hab) hP
  · refine hold_result hk hF hab (fun j => ?_) hP hdone
    unfold HitProgram.aim
    split
    · exact notMem_empty _
    · exact a3 hS.hit hz i _

end IGBlueprint.Lib.N69_3Fin
