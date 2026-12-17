import IGBlueprint.Lib.N29_2CanonicalDrift
import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- A measurable canonical-section log-line reader, proper whenever the normalized observed
ray has a proper log tip. Correctness on an actual aligned sample uses only that sample's
alignment, without requiring alignment existence elsewhere. -/
theorem exists_canonical_line_reader_with_index {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : Measurable F) :
    ∃ (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ), Measurable J ∧
      (∀ h, (F h).generated → (∀ t, (F h).η t ≠ 0) → L h = deck (J h) ∘ (F h).tipLog) ∧
      (∀ t, Measurable fun h => L h t) ∧
      (∀ h, (F h).generated → (∀ t, (F h).η t ≠ 0) → ProperLine (F h).tipLog → ProperLine (L h)) ∧
      ∀ H, let h := reduceField p.r H
        let e := F h
        let m := ⌊H (unitTest ⊤) / p.r⌋
        e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
          deck i ∘ e.tipLog = deck m ∘ L h := by
  obtain ⟨J, hJ, heJ⟩ := exists_measurable_alignedIndex hp
  choose M hM heM using exists_measurable_tipLog_at
  let j := fun h : WPField p.r => J (F h, h.rep)
  have hj : Measurable j := hJ.comp (hF.prodMk (N21_2.measurable_rep (N21_2.seed_r_pos hp)))
  let L := fun h : WPField p.r => fun t => deck (j h) (M t (F h))
  refine ⟨j, L, hj, ?_, fun t => ?_, fun h hg hne hprop => ?_, ?_⟩
  · intro h hg hne
    funext t
    exact congrArg (deck (j h)) (heM t _ hg (hne t))
  · have hj' : Measurable fun h => ((j h : ℤ) : ℂ) := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp hj
    unfold L deck
    exact ((hM t).comp hF).add ((hj'.const_mul _).mul_const _)
  · have he : L h = deck (j h) ∘ (F h).tipLog := by
      funext t
      exact congrArg (deck (j h)) (heM t _ hg (hne t))
    rw [he]
    exact properLine_deck hprop _
  · intro H h e m hg hne i hi
    have hchart := (N24_5Ray.atTip_of_generated hg 0).1
    have hrep : h.rep = shift H (((-m : ℤ) : ℝ) * p.r) := N21_2.rep_reduce (N21_2.seed_r_pos hp) H
    have ha : (e.addIndex (i - m)).aligned p h.rep := by
      rw [hrep, sub_eq_add_neg]
      exact aligned_add_int hchart hi (-m)
    have hindex : j h = i - m := heJ e h.rep hg _ ha
    funext t
    change deck i (e.tipLog t) = deck m (deck (j h) (M t e))
    rw [hindex, heM t e hg (hne t), deck_deck]
    congr 2
    omega

/-- The canonical line reader without exposing its selected integer function. -/
theorem exists_canonical_line_reader {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : Measurable F) :
    ∃ L : WPField p.r → ℝ → ℂ, (∀ t, Measurable fun h => L h t) ∧
      (∀ h, (F h).generated → (∀ t, (F h).η t ≠ 0) → ProperLine (F h).tipLog → ProperLine (L h)) ∧
      ∀ H, let h := reduceField p.r H
        let e := F h
        let m := ⌊H (unitTest ⊤) / p.r⌋
        e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
          deck i ∘ e.tipLog = deck m ∘ L h := by
  obtain ⟨J, L, hJ, heq, hm, hprop, hread⟩ := exists_canonical_line_reader_with_index hp hF
  exact ⟨L, hm, hprop, hread⟩

end IGBlueprint.Lib.N29_2
