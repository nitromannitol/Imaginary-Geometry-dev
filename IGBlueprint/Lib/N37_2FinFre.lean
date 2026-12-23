import IGBlueprint.Lib.N37_2FinTip
import IGBlueprint.Lib.N27_5FinHRJoint

/-!
# Node 37.2: a free tip has its mark off the tip, and lies off the closure of the first ray

`ae_mark`: a point of the second ray which was not visited before is a tip with its mark at a positive distance on both sides.
`free_data`: what is used of a free tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin N30_4FinCur

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

/-- **A new point has its mark off the tip.** -/
theorem ae_mark (hd : d.valid P m) : ∀ᵐ x ∂P, ∀ k, ∀ σ ≤ Ray.endTime U (d.second x) k,
    (∀ u < σ, (d.second x k).η u ≠ (d.second x k).η σ) → (d.second x k).X σ ∈ Ioo 0 (2 * π) := by
  have hs : RaySample (.proper U m) p P 0 (d.θ 1) d.h d.second := (samples_sv hd).2.2.2.2.2.2.1 1
  have hD : N27_3K1.Dom U m := ⟨hd.2.2.1.1, hd.2.2.1.2.1, hd.2.2.1.2.2.2.1, hd.2.2.1.2.2.2.2⟩
  have hp := hd.1
  refine ae_all_iff.2 fun k => ?_
  have h1 := N30_2FinB1.stage_law hp hD hs k
  have h2 := N30_2FinB1.laws hp hD hs.1 (d.θ 1 * p.σ)
  have h3 := IGBlueprint.Lib.N27_5FinHR.ae_new_all' hp hd.2.1.2 h2.data (h2.ex.1 k).1
  rw [← h1.2] at h3
  have h4 := ae_of_ae_map h1.1 h3
  rw [N25_6Fin.around_zero] at h4
  exact h4.mono fun x hx σ hσ hn => (hx σ hσ hn).X

theorem point_eq {γ : Ray} (hγ : Rg p U γ) {k : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime U γ k) :
    Ray.atPoint U 0 γ t = (γ k).η t := by
  unfold Ray.atPoint
  rw [N25_6Fin.around_zero, N30_4FinCur.clock_eq hγ ht, add_zero]
  show (γ k).η (min t t) = _
  rw [min_self]

/-- **What is used of a free tip.** -/
theorem free_data (hd : d.valid P m) (hs : d.stop P S) : ∀ᵐ x ∂P, ∀ t, S x = .cut t → d.free x t →
    ∃ k, t < Ray.endTime U (d.second x) k ∧ (d.second x k).X t ∈ Ioo 0 (2 * π) ∧ (d.second x k).η t ∈ points U ∧
      (d.second x k).η t ∉ closure (Ray.rangeAt U 0 (d.first x)) ∧ (rn d m S).current x 1 t ∧
      (rn d m S).position x 1 t ∉ closure ((rn d m S).others x 1) := by
  filter_upwards [ae_mark hd, (ae_rg hd).2, ae_compl hd hs] with x h1 h2 ⟨H, _, _⟩ t ht hf
  obtain ⟨⟨k, hk⟩, hf⟩ := hf
  have hγ : Rg p U (d.second x) := h2 1
  have hlt : t < Ray.endTime U (d.second x) (k + 1) := hk.trans_lt (N30_4FinCut.endTime_lt hγ k)
  have hv : ∀ u ≤ t, Ray.atPoint U 0 (d.second x) u = (d.second x (k + 1)).η u := fun u hu => point_eq hγ (hu.trans hlt.le)
  rw [mem_insert_iff, mem_union, not_or, not_or] at hf
  obtain ⟨-, hf1, hf2⟩ := hf
  have hη : (d.second x (k + 1)).η t ∈ points U :=
    (hγ.ex.1 (k + 1)).1.2.2.2 (subset_closure ((hγ.adm (k + 1)).leaves.2 t hlt))
  have hoth : (rn d m S).others x 1 = Ray.rangeAt U 0 (d.first x) := by
    ext w
    unfold SurveyRun.others
    simp only [mem_iUnion, Fin.exists_fin_two]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd rfl h
    · exact fun h => Or.inl ⟨by show (0 : Fin 2) ≠ 1; decide, h⟩
  have hoff : (d.second x (k + 1)).η t ∉ closure (Ray.rangeAt U 0 (d.first x)) := fun h => by
    rw [hv t le_rfl, ← hoth] at hf2
    obtain ⟨ε, hε, h3⟩ := H.off (i := 1) hη hf2
    rw [← hoth] at h
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h ε hε
    exact h3 y (by rwa [dist_comm, dist_eq_norm] at hyd) hy
  refine ⟨k + 1, hlt, h1 (k + 1) t hlt.le fun u hu h => hf1 ⟨u, hu, ?_⟩, hη, hoff, ⟨fun j hj => ?_, 1, rfl, ht⟩, ?_⟩
  · show Ray.atPoint U 0 (d.second x) u = Ray.atPoint U 0 (d.second x) t
    rw [hv u hu.le, hv t le_rfl, h]
  · fin_cases j
    · exact absurd hj (by show (0 : Fin 2) ≠ 1; decide)
    · exact Or.inr ⟨t, le_rfl, ht⟩
  · rw [hoth]
    have : (rn d m S).position x 1 t = (d.second x (k + 1)).η t := hv t le_rfl
    rw [this]; exact hoff

end IGBlueprint.Lib.N37_2Fin
