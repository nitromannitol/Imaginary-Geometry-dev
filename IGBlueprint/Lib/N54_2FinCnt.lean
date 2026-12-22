import IGBlueprint.Lib.N54_2FinLin
import IGBlueprint.Lib.N38_6FinDC

/-!
# Node 54.2: the number of visits

`count_step`: the step 3. The visits of a point are the lifted line at translates of one point by different numbers of
turns, and the translates between two of them pass through the same point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N38_6Fin (VisP le_visits_plane)

/-- Among `m + 2` different integers two have a distance of at least `m + 1`. -/
theorem far_apart {m : ℕ} (k : Fin (m + 2) → ℤ) (hk : Function.Injective k) : ∃ i i', (m : ℤ) < k i - k i' := by
  by_contra! h
  obtain ⟨i₀, -, h0⟩ := Finset.exists_min_image Finset.univ k ⟨0, Finset.mem_univ _⟩
  have h1 : Finset.univ.image k ⊆ Finset.Icc (k i₀) (k i₀ + m) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_Icc.2 ⟨h0 i (Finset.mem_univ _), by have := h i i₀; omega⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h2
  omega

/-- Different times, in their order. -/
theorem sort_times {n : ℕ} {P : ℝ → Prop} (u : Fin n → ℝ) (hu : Function.Injective u) (hP : ∀ i, P (u i)) :
    ∃ t : Fin n → ℝ, StrictMono t ∧ ∀ i, P (t i) := by
  have hc : (Finset.univ.image u).card = n := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  refine ⟨(Finset.univ.image u).orderEmbOfFin hc, OrderEmbedding.strictMono _, fun i => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hc i)
  rw [← hj]; exact hP j

/-- **Step 3.** -/
theorem count_step : Count := by
  intro e hn hf hb m hup hF
  have hg := hf.gen
  have hl := hn.top
  have hupper : ∀ z : ℂ, z ≠ 0 → e.path.visits (pt z) ≤ ((m + 1 : ℕ) : ℕ∞) := fun z hz => by
    by_contra h
    have h1 : ((m + 2 : ℕ) : ℕ∞) ≤ e.path.visits (pt z) := by exact_mod_cast Order.add_one_le_of_lt (not_le.1 h)
    obtain ⟨t, htm, ht⟩ := (le_visits_plane hg hl hz (m + 2)).1 h1
    have h2 : ∀ i, ∃ k : ℤ, e.tipLog (t i) = deck k (e.tipLog (t 0)) := fun i =>
      exp_eq_deck (by rw [hf.exp, hf.exp, ht, ht])
    choose k hk using h2
    have hinj : Function.Injective k := fun i i' h3 => htm.injective (hf.line.inj (by rw [hk i, hk i', h3]))
    obtain ⟨i, i', h4⟩ := far_apart k hinj
    have h5 : Folds e (k i - k i') := ⟨t i, t i', by
      rw [Function.comp_apply, hk i, hk i', deck_two]; congr 1; ring⟩
    exact absurd (hup _ h5) (not_le.2 h4)
  obtain ⟨s, t, hst⟩ := hF
  set z := e.η s with hz
  have hz0 : z ≠ 0 := hf.ne s
  have hlow : ((m + 1 : ℕ) : ℕ∞) ≤ e.path.visits (pt z) := by
    refine (le_visits_plane hg hl hz0 (m + 1)).2 ?_
    have h1 : ∀ i : Fin (m + 1), ∃ u, deck (i.val : ℤ) (e.tipLog u) = e.tipLog s := fun i => by
      have h2 : Below e.tipLog (deck (i.val : ℤ) ∘ e.tipLog) := by
        have := below_deck hf.line hb (show (0 : ℤ) ≤ i.val by omega); rwa [deck_zero_fun] at this
      exact middle_real hf.line (N29_2.properLine_deck hf.line _) (N29_2.properLine_deck hf.line m) h2
        (below_deck hf.line hb (show (i.val : ℤ) ≤ m by omega)) hst
    choose u hu using h1
    refine sort_times (P := fun x => e.η x = z) u (fun i i' h2 => ?_) fun i => ?_
    · by_contra h3
      refine deck_ne (m := (i.val : ℤ)) (n := (i'.val : ℤ)) (fun h4 => h3 (Fin.ext (by exact_mod_cast h4))) (e.tipLog (u i)) ?_
      rw [hu i, h2, hu i']
    · have h2 := congrArg Complex.exp (hu i)
      rwa [N29_5Fin.exp_deck, hf.exp, hf.exp] at h2
  refine ⟨fun x hx => ?_, pt z, ?_, le_antisymm (hupper z hz0) hlow⟩
  · induction x using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hx
    | coe w => exact hupper w fun h => hx (Or.inl (by rw [h]; rfl))
  · rintro (h | h)
    · exact hz0 (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h

end IGBlueprint.Lib.N54_2Fin
