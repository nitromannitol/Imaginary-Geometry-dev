import IGBlueprint.Lib.N69_3FinJft
import IGBlueprint.Lib.N69_3FinDat
import IGBlueprint.Lib.N69_3FinRoZ

/-!
# Node 69.3, `JunctStep`: the weights of the two strands

**`end_tot`**: the totals of a stage of the copy `i`. **`start_cum`**: the weights at the root of the first stage of the copy `i+1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path)
open IGBlueprint.Lib.N69_2Fin (ofV stp stp_valid gap_ne)

variable {K : ℝ} {a : Arrival} {i n : ℕ} {ψ : ℝ} {u : BoundaryPlan} {h : HField}

variable (hK : 4 < K) (hk : a.k = dual K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ)
include hK hk hz hb hx hθ

/-- **The totals of a stage of the copy `i`.** -/
theorem end_tot (hi : i ≠ a.index.natAbs) (hP : Path (dual K) (dat K a i) u h) (hd : (Outward.atStage (dual K) (dat K a i) u h n).state.done = false) (ψ : ℝ) :
    ((Outward.atStage (dual K) (dat K a i) u h n).state.turn (dual K) ψ).total (jS a) = jG a i ψ ∧
      ((Outward.atStage (dual K) (dat K a i) u h n).state.turn (dual K) ψ).total (jS a).opp = jB a i ψ / lam a.k - 2 := by
  have hfl := N47_2Fin.dual_flowing hK
  obtain ⟨f, θ, hv⟩ := view_run hP n
  have hfit := ((hP.st n).live hd).1
  have hC := farC_of hfit.geo (fun z hz => (hv.eq z hz).symm) hv.plate hv.tame
  obtain ⟨S, hS, hdat⟩ := dat_value hK (stp_valid hz hb (gap_ne (i := i) hz.mid))
  have key : ∀ (s : Side) (v : ℝ), (∀ᶠ t in atTop, (stp a i).reading a.k ψ s (s.sign * t) = v) →
      ((Outward.atStage (dual K) (dat K a i) u h n).state.turn (dual K) ψ).total s = v := fun s v h1 => by
    refine far_weight hfl.1 hfit hC ?_
    filter_upwards [h1, fin_far hS s] with t h2 h3
    rw [← h2, hk]
    unfold Steps.reading
    rw [hdat _ h3]
  exact ⟨key _ _ (end_out hz hb hx hθ hi ψ), key _ _ (end_in hz hb hx hθ (hk ▸ hfl) hi ψ)⟩

/-- **The weights at the root of the copy `i+1`.** -/
theorem start_cum (i : ℕ) (ψ : ℝ) (h : HField) :
    ((Outward.initial (dual K) (dat K a (i+1)) h).state.turn (dual K) ψ).cum (jS a) 0 = jG a i ψ ∧
      ((Outward.initial (dual K) (dat K a (i+1)) h).state.turn (dual K) ψ).cum (jS a).opp 0 = jB a i ψ / lam a.k := by
  have hfl := N47_2Fin.dual_flowing hK
  obtain ⟨S, hS, hdat⟩ := dat_value hK (stp_valid hz hb (gap_ne (i := i+1) hz.mid))
  have key : ∀ (s : Side) (v : ℝ), (∀ᶠ t in 𝓝[>] (0:ℝ), (stp a (i+1)).reading a.k ψ s (s.sign * t) = v) →
      ((Outward.initial (dual K) (dat K a (i+1)) h).state.turn (dual K) ψ).cum s 0 = v := fun s v h1 => by
    have hs := sg_sq s
    have h2 := cum_root hfl (dat_valid K a (i+1)) ψ s
    unfold N59_1Fin.Near at h2
    have h3 : Tendsto (fun t : ℝ => s.sign * t) (𝓝[>] 0) (𝓝[{x : ℝ | 0 < s.sign * (x - 0)}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h7 : Tendsto (fun t : ℝ => s.sign * t) (𝓝 0) (𝓝 (s.sign * 0)) := (by fun_prop : Continuous fun t : ℝ => s.sign * t).tendsto 0
        rw [mul_zero] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 < s.sign * (s.sign * t - 0)
        rw [sub_zero, ← mul_assoc, hs, one_mul]; exact ht
    have h4 : ∀ᶠ t in 𝓝[>] (0:ℝ), s.sign * t ∉ S := by
      have h5 : ((fun t => s.sign * t) ⁻¹' S).Finite := hS.preimage fun x _ y _ e => by
        have := congrArg (fun t => s.sign * t) e
        simpa only [← mul_assoc, hs, one_mul] using this
      have h6 : (((fun t => s.sign * t) ⁻¹' S) \ {0})ᶜ ∈ 𝓝 (0:ℝ) := (h5.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds h6, self_mem_nhdsWithin] with t h7 h8 h9
      exact h7 ⟨h9, (show (0:ℝ) < t from h8).ne'⟩
    obtain ⟨t, e1, e2, e3⟩ := (h1.and ((h3.eventually h2).and h4)).exists
    refine e2.symm.trans ?_
    rw [← e1, hk]
    unfold Steps.reading
    rw [hdat _ e3]
  exact ⟨key _ _ (start_out hz hb hx hθ i ψ), key _ _ (start_in hz hb hx hθ (hk ▸ hfl) i ψ)⟩

end IGBlueprint.Lib.N69_3Fin
