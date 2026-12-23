import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N53_2FinCrv

/-!
# Node 53.2: the projection of the past

`exp_trace`, `exp_mem`, `exp_zero`, `exp_nontrivial`: the trace of `R.map expPacked` for a curve `R` in the packed plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk pk_mem)
open IGBlueprint.Lib.N34_5FinPrj (expPacked_pk)
open IGBlueprint.Lib.N42_4Fin (expPacked_neg expPacked_one)

variable {R : Curve}

theorem exp_cont : ContinuousOn expPacked Pts := by
  have h1 : Pts = (fun w : ℂ => pt w) '' {w | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1} := by
    ext x
    constructor
    · rintro (rfl | rfl | ⟨z, rfl⟩)
      · exact ⟨-1, .inr (.inr rfl), rfl⟩
      · exact ⟨1, .inr (.inl rfl), rfl⟩
      · exact ⟨_, .inl (pk_mem z), rfl⟩
    · rintro ⟨w, hw | rfl | rfl, rfl⟩
      · obtain ⟨z, rfl⟩ := (N29_5Fin.range_pk ▸ hw : w ∈ range pk)
        exact .inr (.inr ⟨z, rfl⟩)
      · exact .inr (.inl rfl)
      · exact .inl rfl
  rw [h1]
  exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 N42_4Fin.expPacked_cont

theorem exp_trace (h : R.trace ⊆ Pts) : (R.map expPacked).trace = expPacked '' R.trace := trace_map_on (exp_cont.mono h)

theorem exp_mem (h : R.trace ⊆ Pts) (z : ℂ) : pt (Complex.exp z) ∈ (R.map expPacked).trace ↔ ∃ n : ℤ, pt (pk (deck n z)) ∈ R.trace := by
  rw [exp_trace h]
  constructor
  · rintro ⟨x, hx, e⟩
    rcases h hx with rfl | rfl | ⟨w, rfl⟩
    · rw [expPacked_neg] at e
      exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero z)
    · rw [expPacked_one] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
    · rw [expPacked_pk] at e
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
      refine ⟨n, ?_⟩
      rw [show deck n z = w by rw [hn]; show z + fullTurn * (n : ℂ) * Complex.I = _; push_cast [fullTurn]; ring]
      exact hx
  · rintro ⟨n, hn⟩
    exact ⟨_, hn, by rw [expPacked_pk, N29_5Fin.exp_deck]⟩

theorem exp_zero (h : R.trace ⊆ Pts) (h0 : pt (-1) ∉ R.trace) : pt 0 ∉ (R.map expPacked).trace := by
  rw [exp_trace h]
  rintro ⟨x, hx, e⟩
  rcases h hx with rfl | rfl | ⟨w, rfl⟩
  · exact h0 hx
  · rw [expPacked_one] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · rw [expPacked_pk] at e
    exact Complex.exp_ne_zero w (OnePoint.coe_injective e)

theorem exp_nontrivial (h : R.trace ⊆ Pts) (h1 : pt 1 ∈ R.trace) {z : ℂ} (hz : pt (pk z) ∈ R.trace) : (R.map expPacked).trace.Nontrivial := by
  rw [exp_trace h]
  refine ⟨_, ⟨_, h1, rfl⟩, _, ⟨_, hz, rfl⟩, ?_⟩
  rw [expPacked_one, expPacked_pk]
  exact (OnePoint.coe_ne_infty _).symm

end IGBlueprint.Lib.N53_2Fin
