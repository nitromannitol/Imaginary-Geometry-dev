import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N9_4FinTrn

/-!
# Node 9.4: the finite tilt and the criterion of ordinary conditioning

`mass_zero`: a negative end excludes avoidance (node 6.2 at the bottom, `tops` at the top).
`crit`, `tilt`: the criterion and the finite tilt for every two-wall profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem list_bound (l : Marks) : ∃ R : ℝ, 0 ≤ R ∧ ∀ m ∈ l, |m.1| ≤ R := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨R, h0, h⟩ := ih
    refine ⟨max R |a.1|, h0.trans (le_max_left _ _), fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_max_right _ _
    · exact (h m hm).trans (le_max_left _ _)

/-- The total weight of a required side. -/
theorem tot_word (hp : p.valid) {s : Side} (h : p.required s) (f : ℝ → ℝ) :
    tot (p.wordFor k f) s = avoid k + f (p.wall s).top := by
  obtain ⟨R₁, h1, h2⟩ := list_bound ((p.wordFor k f).atSide s)
  obtain ⟨R₂, -, h4⟩ := list_bound (p.wall s).steps
  have e := cum_word hp h k f (h1.trans (le_max_left R₁ R₂))
  rw [N14_1.cum_list'] at e
  have e1 : (((p.wordFor k f).atSide s).map fun m => if |m.1| ≤ max R₁ R₂ then m.2 else 0).sum =
      tot (p.wordFor k f) s :=
    sum_congr' fun m hm => ite_eq_left ((h2 m hm).trans (le_max_left _ _))
  rw [← e1, e]
  congr 2
  show (p.wall s).bottom + _ = (p.wall s).bottom + _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ite_eq_left ?_
  exact (le_abs_self _).trans ((h4 _ (List.get_mem _ i)).trans (le_max_right _ _))

/-- The lowest weight of a required side. -/
theorem bot_word (hp : p.valid) {s : Side} (h : p.required s) (f : ℝ → ℝ) :
    (p.wordFor k f).cum s 0 = avoid k + f (p.wall s).bottom := by
  rw [cum_word hp h k f le_rfl, N8_1Fin.val_zero (hp.1 s)]

/-- **A negative end excludes avoidance.** -/
theorem mass_zero (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (he : ¬ p.endsOK) :
    p.mass k = 0 := by
  have hq : ∀ s, p.required s := fun s => .inl h1
  have ho : (p.actual k).ordered := by
    unfold Profile.actual; rw [wordFor_eq hp]; exact Shp.ordered _ _
  have key : ∀ᵐ c ∂chordal k (p.actual k), ¬ p.avoids c := by
    by_cases hb : ∃ s, (p.wall s).bottom < 0
    · obtain ⟨s, hs⟩ := hb
      have h2 : (p.actual k).cum s 0 < avoid k := by
        show (p.wordFor k id).cum s 0 < _
        rw [bot_word hp (hq s)]
        simp only [id_eq]
        linarith
      exact (bottoms hk ho h2).mono fun c hc h => hc ⟨h.1, h.2 s (hq s)⟩
    · push Not at hb
      have hw : (p.actual k).ready := by
        rw [N42_1Fin.ready_iff]
        refine ⟨ho, fun s => ?_⟩
        show -2 < (p.wordFor k id).cum s 0
        rw [bot_word hp (hq s)]
        have := hb s
        simp only [id_eq]
        unfold avoid
        linarith [hk.1]
      refine (tops hk hw fun ⟨h2, h3⟩ => he fun s _ => ⟨hb s, ?_⟩).mono fun c hc h =>
        hc ⟨h.1, fun s => h.2 s (hq s)⟩
      have h4 : avoid k ≤ tot (p.wordFor k id) s := by cases s <;> assumption
      rw [tot_word hp (hq s)] at h4
      simp only [id_eq] at h4
      linarith
  show (chordal k (p.actual k)).restrict {c | p.avoids c} univ = 0
  rw [Measure.restrict_apply_univ]
  have h5 := ae_iff.1 key
  simpa using h5

/-- **The criterion.** -/
theorem crit (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : p.ordinaryCriterion k :=
  crit_of h74 hk hp h1 (mass_zero hk hp h1)

/-- **The finite tilt.** -/
theorem tilt (hk : ordinary k) (hp : p.valid) (hf : p.weighted k univ < ⊤) : p.finiteTilt k := by
  obtain ⟨h1, h2, h3, h4, -⟩ := Q_facts hk hp hf
  exact ⟨⟨h3, (part_mid hk hp).mono fun c hc => hc.2.le, h4, rfl⟩, h1⟩

end IGBlueprint.Lib.N9_4Fin
