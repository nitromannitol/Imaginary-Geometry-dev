import IGBlueprint.Lib.N35_1Growth

/-! Node 35.1: the step about the visit order follows from three facts about one view.
The order of visits is read from the extra rays, a visited label escapes, and visits are
dense in time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

/-- The relation `lt` orders the escaping labels, a label is visited once, and a visit comes
after exactly the visits of the smaller labels, also when the other label is never visited. -/
def Order351 (a : ℂ) (R : ℝ) (w : ℕ → ℂ) (Y : ℕ → OpenPath)
    (lt : ℕ → ℕ → Prop) (X : Ray) :=
  (∀ i, Outer351 a R Y i → ¬lt i i) ∧
  (∀ i j, Outer351 a R Y i → Outer351 a R Y j → i ≠ j → (lt i j ↔ ¬lt j i)) ∧
  (∀ i s t, At351 a R w X i s → At351 a R w X i t → s = t) ∧
  (∀ i j t, Outer351 a R Y i → i ≠ j → At351 a R w X j t →
    (lt i j ↔ ∃ s, s < t ∧ At351 a R w X i s))

theorem read_of_order {Y : ℕ → OpenPath} {lt : ℕ → ℕ → Prop} {X : Ray}
    (hc : Ray.consistent (exhauster dWin) X)
    (ha : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster dWin n)))
    (ho : Order351 a R w Y lt X)
    (hs : ∀ i t, At351 a R w X i t → Outer351 a R Y i)
    (hd : ∀ s t, s < t → Ray.live dWin X t → ∃ i u, s < u ∧ u < t ∧ At351 a R w X i u) :
    Read351 a R w Y lt X := by
  obtain ⟨hirr, htot, huniq, hord⟩ := ho
  have hnorm : ∀ i t, At351 a R w X i t → ‖push351 a R (w i)‖ = ‖Ray.atPoint dWin 0 X t‖ :=
    fun i t h => by rw [h.2]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j s t hi hj => ?_, hd, hc, ha⟩
  · rintro ⟨t, ht⟩
    have hOi := hs i t ht
    obtain ⟨n, hn⟩ := ht.1
    obtain ⟨b, hb, hbound⟩ := atPoint_bound hc ha n
    refine ⟨hOi, b, hb, fun j hj hji => ?_⟩
    by_cases h : j = i
    · subst h
      rw [hnorm _ _ ht]
      exact hbound t hn
    · have hlt : lt j i := hji.resolve_left h
      obtain ⟨s, hst, hsj⟩ := (hord j i t hj h ht).1 hlt
      rw [hnorm _ _ hsj]
      exact hbound s (hst.le.trans hn)
  · rintro ⟨hOi, b, hb, hbound⟩
    by_contra hnot
    obtain ⟨n, u₀, hu₀, hfar⟩ := atPoint_near hc ha hb
    obtain ⟨j, u, h1, h2, hj⟩ := hd u₀ _ hu₀ ⟨n, le_rfl⟩
    have hOj := hs j u hj
    have hne : j ≠ i := fun h => hnot ⟨u, h ▸ hj⟩
    have hnlt : ¬lt i j := fun h => by
      obtain ⟨s, -, hsi⟩ := (hord i j u hOi hne.symm hj).1 h
      exact hnot ⟨s, hsi⟩
    have hji : lt j i := (htot j i hOj hOi hne).2 hnlt
    have hle := hbound j hOj (Or.inr hji)
    rw [hnorm _ _ hj] at hle
    exact absurd (hfar u h1 h2.le) (not_lt.2 hle)
  · have hOi := hs i s hi
    by_cases h : i = j
    · subst h
      have hst := huniq i s t hi hj
      exact ⟨fun hlt => absurd hlt (by rw [hst]; exact lt_irrefl t),
        fun hlt => absurd hlt (hirr i hOi)⟩
    · rw [hord i j t hOi h hj]
      refine ⟨fun hst => ⟨s, hst, hi⟩, fun ⟨s', hs't, hs'⟩ => ?_⟩
      rwa [huniq i s s' hi hs']

/-- The step about the visit order, from the three facts about one view. The order is one
function of the extra rays, so it serves both views. -/
theorem rotations_of_steps (d : Pair351 P m θ z w A B)
    (ho : ∃ F : (ℕ → OpenPath) → ℕ → ℕ → Prop, ∀ C : View351 a R Ω, Law351 P m θ z w C →
      ∀ᵐ x ∂P, Order351 a R w (C.sample.additional w x)
        (F (C.sample.additional w x)) (C.growth x))
    (hs : ∀ C : View351 a R Ω, Law351 P m θ z w C → ∀ᵐ x ∂P, ∀ i t,
      At351 a R w (C.growth x) i t → Outer351 a R (C.sample.additional w x) i)
    (hd : ∀ C : View351 a R Ω, Law351 P m θ z w C → ∀ᵐ x ∂P, ∀ s t, s < t →
      Ray.live dWin (C.growth x) t →
        ∃ i u, s < u ∧ u < t ∧ At351 a R w (C.growth x) i u) :
    ∀ᵐ x ∂P, ∃ lt : ℕ → ℕ → Prop,
      Read351 a R w (A.sample.additional w x) lt (A.growth x) ∧
      Read351 a R w (A.sample.additional w x) lt (B.growth x) := by
  obtain ⟨F, hF⟩ := ho
  filter_upwards [hF A d.l, hF B d.r, hs A d.l, hs B d.r, hd A d.l, hd B d.r,
    growth_regular d.l.2.1, growth_regular d.r.2.1, d.extra]
    with x oA oB sA sB dA dB gA gB hY
  refine ⟨F (A.sample.additional w x),
    read_of_order gA.1 gA.2 oA sA dA, read_of_order gB.1 gB.2 ?_ ?_ dB⟩
  · rw [hY]; exact oB
  · rw [hY]; exact sB

end IGBlueprint.Lib.N35_1
