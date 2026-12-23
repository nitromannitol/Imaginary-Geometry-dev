import IGBlueprint.Lib.N44_3FinDefs
import IGBlueprint.Lib.N44_1FinFilArc
import IGBlueprint.Lib.N44_1FinStem
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6

/-!
# Node 44.3, BandStep and CrossStep

`bandStep`: by 43.3 a first landing on the wrong shore needs a cumulative below `0` or above `K/2 - 4`. In the band there is none, so the
arm is its first arc. `crossStep`: two simple arcs which meet only at the seed, run to different shores and stay inside before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_3Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N44_1Fin (leg first ae_signed)

/-- **BandStep.** -/
theorem bandStep : BandStep := by
  intro h43 K w v hK hw hn hv
  have hw2 : w.twoEnded K := ⟨hw.1, fun e r hr => (hw.2 e r hr).trans_lt (by unfold crit avoid; linarith)⟩
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
  obtain ⟨f, p, q, hf⟩ := N43_4Fin.exists_strip
  have h1 : ∀ s : Side, _ := fun s => ae_signed (K := K) (w := w)
    (N43_4Fin.rayStep (dual K) s.θ (w.unsigned K) v hk.1 hk2 (N43_3Fin.steps_valid K w) hv)
  filter_upwards [h1 .left, h1 .right, (h43 K w _ p q f v ∅ hK hw2 hv N43_4Fin.bounded_disc hf).2.2.2.2] with g hl hr hg s
  have h2 : (first K w s v g).openTrace ⊆ half := by cases s; exacts [hl.2.2.1, hr.2.2.1]
  obtain ⟨⟨⟨-, -, -, h3⟩, -⟩, -⟩ := hg s
  have hs : (atLabel K w v g).land s ∈ s.ray := by
    rcases h3 with h | ⟨-, h | h, -⟩
    · exact h
    · exact absurd h (not_lt.2 (hn s.opp _ (abs_nonneg _)))
    · exact absurd h (not_lt.2 (hw.2 s.opp _ (abs_nonneg _)))
  have e : leg K w s v g = first K w s v g := by
    unfold leg N43_3Fin.arm
    simp only [hs, ite_true]
    rfl
  rw [e]; exact h2

/-- **CrossStep.** -/
theorem crossStep : CrossStep := by
  intro z a m L hin
  have hs : ∀ s, (a s m).start = pt (z m) := fun s => L.start s m
  have hj : (a .left m).rev.finish = (a .right m).start := by rw [N31_6.finish_rev, hs, hs]
  have e0 : ((a .left m).rev.join (a .right m)).start = (a .left m).finish := by rw [N31_6.start_join hj, N31_6.start_rev]
  have e1 : ((a .left m).rev.join (a .right m)).finish = (a .right m).finish := N31_6.finish_join hj
  have hsim : ((a .left m).rev.join (a .right m)).Simple := by
    refine N7_3Fin.simple_join hj (N14_1.simple_rev (L.simple .left m)) (L.simple .right m) fun p hp hp' => ?_
    rw [N14_1.trace_rev_eq] at hp
    have h : p ∈ (a .left m).trace ∩ (a Side.left.opp m).trace := ⟨hp, hp'⟩
    rw [L.cross .left m m, ite_eq_left rfl] at h
    rw [hs]; exact h
  have key : ∀ s, ∀ p ∈ (a s m).trace, p ∈ half ∨ p = (a s m).finish := by
    rintro s _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · left; rw [← h, show (a s m).run 0 = pt (z m) from hs s]; exact L.seed_half m
    · rcases ht.2.eq_or_lt with h' | h'
      · right; rw [h']; rfl
      · left; exact hin s ⟨t, ⟨h, h'⟩, rfl⟩
  have hfr : ∀ s, (a s m).finish ∈ frontier half := fun s => by
    obtain ⟨x, -, h⟩ := L.finish s m
    rw [← h]; exact N17_2Far.pt_real_mem x
  refine ⟨hsim, ?_, e0 ▸ hfr .left, e1 ▸ hfr .right⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have h1 : ((a .left m).rev.join (a .right m)).run t ∈ ((a .left m).rev.join (a .right m)).trace := ⟨t, ht', rfl⟩
  rw [N7_3Fin.trace_join hj, N14_1.trace_rev_eq] at h1
  rcases h1 with h1 | h1
  · rcases key _ _ h1 with h | h
    · exact h
    · rw [← e0] at h
      exact absurd (hsim ht' ⟨le_rfl, zero_le_one⟩ h) ht.1.ne'
  · rcases key _ _ h1 with h | h
    · exact h
    · rw [← e1] at h
      exact absurd (hsim ht' ⟨zero_le_one, le_rfl⟩ h) ht.2.ne

end IGBlueprint.Lib.N44_3Fin
