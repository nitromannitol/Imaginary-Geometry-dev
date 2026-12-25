import IGBlueprint.Lib.RingStrandsDef

/-!
# Crossings of a ring by one path which is locally a segment of counted lines

If the crossings of a ring by the strands of a family of lines are bounded in number, then so are the crossing
time intervals of a path which pairwise share no directed arc and on which the path is, near each time, a
segment of those lines. This is a statement about paths in the plane only.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co Fol)

namespace IGBlueprint.PrintedIV.R4A

private def onto (s t x : ℝ) : ℝ := s + (t - s) * x

private lemma cont_onto (s t : ℝ) : Continuous (onto s t) := by
  unfold onto; fun_prop

private lemma strictMono_onto {s t : ℝ} (h : s < t) : StrictMono (onto s t) := fun x y hxy => by
  unfold onto
  have := mul_lt_mul_of_pos_left hxy (sub_pos.2 h)
  linarith

private lemma onto_inv {s t : ℝ} (h : s < t) (q : ℝ) : onto s t ((q - s) / (t - s)) = q := by
  unfold onto
  rw [mul_div_cancel₀ _ (sub_pos.2 h).ne']; ring

private lemma onto_mem {s t x : ℝ} (h : s < t) (hx : x ∈ Ioo (0 : ℝ) 1) : onto s t x ∈ Ioo s t := by
  have h0 := strictMono_onto h hx.1
  have h1 := strictMono_onto h hx.2
  have e0 : onto s t 0 = s := by simp [onto]
  have e1 : onto s t 1 = t := by simp [onto]
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨h0, h1⟩

theorem crossings_of_segments {U : Window} {z : ℕ → ℂ} {X : ℕ → ℝ → ℂ} {c : ℂ} {r₁ r₂ : ℝ}
    (hR : IGBlueprint.Lib.RingStrands.RingBound U z X c r₁ r₂) {α : ℝ → ℂ} (hα : ContinuousOn α (Ici 0)) :
    ∃ N : ℕ, ∀ (n : ℕ) (s t : Fin n → ℝ),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ ‖α (s i) - c‖ = r₁ ∧ ‖α (t i) - c‖ = r₂ ∧
        (∀ q ∈ Ioo (s i) (t i), r₁ < ‖α q - c‖ ∧ ‖α q - c‖ < r₂) ∧
        ∀ q ∈ Ioo (s i) (t i), IGBlueprint.Lib.RingStrands.Segm U z X α q) →
      (∀ i i', i ≠ i' → ∀ p ∈ Ioo (s i) (t i), ∀ q ∈ Ioo (s i') (t i'), ¬ Co α α p q) →
      n ≤ N := by
  obtain ⟨N, hN⟩ := hR
  refine ⟨N, fun n s t h hns => hN n (fun i x => α (onto (s i) (t i) x)) (fun i => ?_) ?_⟩
  · obtain ⟨hs0, hst, h1, h2, hmid, hseg⟩ := h i
    have e0 : onto (s i) (t i) 0 = s i := by simp [onto]
    have e1 : onto (s i) (t i) 1 = t i := by simp [onto]
    refine ⟨?_, Or.inl ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · refine hα.comp (cont_onto _ _).continuousOn fun x hx => ?_
      have := (strictMono_onto hst).monotone hx.1
      rw [e0] at this
      exact hs0.trans this
    · simp only [e0, dist_eq_norm, h1]
    · simp only [e1, dist_eq_norm, h2]
    · simpa only [dist_eq_norm] using hmid _ (onto_mem hst hx)
    · obtain ⟨a, b, ha, hb, o, ρ, hgood, j, hj, T, hexit, τ, hfol, hτ⟩ := hseg _ (onto_mem hst hx)
      have hm := strictMono_onto hst
      have hmaps : MapsTo (onto (s i) (t i)) (Icc ((a - s i) / (t i - s i)) ((b - s i) / (t i - s i)))
          (Icc a b) := fun y hy => by
        have l := hm.monotone hy.1
        have u := hm.monotone hy.2
        rw [onto_inv hst] at l u
        exact ⟨l, u⟩
      refine ⟨(a - s i) / (t i - s i), (b - s i) / (t i - s i), ?_, ?_, o, ρ, hgood, j, hj, T, hexit,
        fun y => τ (onto (s i) (t i) y), ⟨?_, ?_, fun y hy => ?_⟩, fun y hy => hτ _ (hmaps hy)⟩
      · apply hm.lt_iff_lt.1; rw [onto_inv hst]; exact ha
      · apply hm.lt_iff_lt.1; rw [onto_inv hst]; exact hb
      · exact hfol.cont.comp (cont_onto _ _).continuousOn hmaps
      · exact fun y hy w hw hyw => hfol.mono (hmaps hy) (hmaps hw) (hm hyw)
      · exact hfol.pos _ (hmaps hy)
  · rintro i i' hne ⟨p, hp, q, hq, u, hu, τ, hτp, hfol⟩
    have hst := (h i).2.1
    have hst' := (h i').2.1
    have hm := strictMono_onto hst
    have hm' := strictMono_onto hst'
    refine hns i i' hne _ (onto_mem hst hp) _ (onto_mem hst' hq)
      ⟨onto (s i) (t i) u, hm hu,
        fun r => onto (s i') (t i') (τ ((r - s i) / (t i - s i))), ?_, ?_⟩
    · have : (onto (s i) (t i) p - s i) / (t i - s i) = p := by
        unfold onto
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hst).ne']
      simp only [this, hτp]
    have hinv : MapsTo (fun r => (r - s i) / (t i - s i)) (Icc (onto (s i) (t i) p) (onto (s i) (t i) u))
        (Icc p u) := fun r hr => by
      constructor
      · apply hm.le_iff_le.1; rw [onto_inv hst]; exact hr.1
      · apply hm.le_iff_le.1; rw [onto_inv hst]; exact hr.2
    have hcinv : Continuous fun r : ℝ => (r - s i) / (t i - s i) := by fun_prop
    refine ⟨(cont_onto _ _).comp_continuousOn (hfol.cont.comp hcinv.continuousOn hinv), ?_, fun r hr => ?_⟩
    · intro y hy w hw hyw
      exact hm' (hfol.mono (hinv hy) (hinv hw) (div_lt_div_of_pos_right (by linarith) (sub_pos.2 hst)))
    · have := hfol.pos _ (hinv hr)
      simpa only [onto_inv hst] using this

end IGBlueprint.PrintedIV.R4A
