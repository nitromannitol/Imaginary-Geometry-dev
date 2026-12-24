import IGBlueprint.Lib.N14_1FinTrcSrgTim
import IGBlueprint.Lib.N14_1FinTrcRfi

/-!
# The forward comparison: surgery on a chord

**`surg : Surg`**: the right test is the test at both ends, each end can be read after the cut at the other one, and the record is
the cut at both ends in any order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm)

attribute [-instance] curveTopology

local notation "I" => unitInterval
local notation "ot" => N14_1FinTrcInn.oth

theorem end_cases (e e' : End) : e' = e ∨ e' = ot e := by
  cases e <;> cases e' <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **Surgery on a chord.** -/
theorem surg : Surg := by
  intro a θ ha h0 h1
  refine ⟨⌈a⌉₊ + 1, fun n hn y ys yf e => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hna : a + 1 ≤ n := by
    have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith [Nat.le_ceil a]
  have hG : ∀ _ : End, (rayBox θ).valid := fun _ => rayBox_valid h0 h1
  have hA : ∀ _ : End, ∀ p ∈ (rayBox θ).area, ¬ high n p := fun _ => area_low h0 h1 hn1
  have hU1 : ∀ _ : End, ∀ p ∈ rext a θ, low 1 p := fun _ p hp => by
    have := rext_low ha h1 (n := 1) le_rfl p hp; simpa using this
  have hU : ∀ _ : End, ∀ p ∈ rext a θ, low n p := fun _ => rext_low ha h1 hn1
  have hW : ∀ p, high (2 * n - 1) p → p ∈ rrec a θ := fun p hp => Or.inl (high_mono (by linarith) hp)
  have times : (∀ e, Pass (rayBox θ) (rext a θ) (cen n e y)) → ∃ S T, Times n (fun _ => rayBox θ) y S T := fun h =>
    exists_times' (G := fun _ => rayBox θ) (U := fun _ => rext a θ) hG hA hU ⟨ys, yf⟩ h
  rw [oth_eq]
  have both : y ∈ RightE a θ n e → cut n (rayBox θ) e y ∈ RightE a θ n (ot e) → ∀ e, Pass (rayBox θ) (rext a θ) (cen n e y) := by
    intro h2 h3 e'
    rcases end_cases e e' with rfl | rfl
    · exact h2.1
    · exact pass_of_cut (G := fun _ => rayBox θ) (U := fun _ => rext a θ) hG hA hU h2.1 h3.1
  refine ⟨⟨fun h => ?_, fun ⟨h2, h3⟩ => ?_⟩, fun h2 h3 => ?_⟩
  · have hp := fun e => (h e).1
    obtain ⟨S, T, t⟩ := times hp
    have ra := fun e => record_all (U := fun _ => rext a θ) hG t hU1 hW hp e (h e).2
    refine ⟨⟨hp e, ra e⟩, ?_, ?_⟩
    · have q := t.cr (ot e)
      have h4 := hp (ot e)
      rw [N14_1FinTrcInn.cen_eq] at h4
      rw [cen_cut' (hG e) (t.cr e)]
      refine (pass_grow (hG e) (pic_ct _ _ _) q (by linarith [t.ord' e]) (t.mS' e).2 fun r hr hb => ?_).2 h4
      have := far_high (t.cr e) (out_low (hG e) (t.cr e) (hU e) (hp e)) r hr
      rw [show 2 * (n : ℝ) - n = n by ring] at this
      exact hA e _ hb this
    · have h5 := (h (ot e)).2
      have h6 := rec_mid hG t (ot e)
      rw [oth_oth] at h6
      exact ((rec_cut hG t e).trans h6.symm).subset.trans h5
  · have hp := both h2 h3
    obtain ⟨S, T, t⟩ := times hp
    intro e'
    refine ⟨hp e', ?_⟩
    rcases end_cases e e' with rfl | rfl
    · refine ((rec_mid hG t e').subset.trans ?_).trans h2.2
      rw [rec_all hG t e']
      exact image_mono (Icc_subset_Icc_right (t.mS' _).2)
    · have h6 := rec_mid hG t (ot e)
      rw [oth_oth] at h6
      exact (h6.trans (rec_cut hG t e).symm).subset.trans h3.2
  · obtain ⟨S, T, t⟩ := times (both h2 h3)
    exact (cut_cut hG t e).symm

end IGBlueprint.Lib.N14_1FinTrc
