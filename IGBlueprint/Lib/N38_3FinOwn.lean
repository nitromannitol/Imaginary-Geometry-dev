import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.N38_3FinFul
import IGBlueprint.Lib.N38_3FinOwnB

/-!
# Node 38.3: the points hit on the side of the force

The points `Hs w` hit to the right of `0`, read from the flow, are the positive real points of the trace
(`hs_eq`). So the upper bound for the dimension is Theorem 1.6 of Miller–Wu, and the lower bound is `ae_dim_small_of_bessel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

/-- **The points hit are the positive real points of the trace.** -/
theorem hs_eq {a : Stage} (ha : a ∈ StrongMarkov.GoodSt) :
    Hs (fun s => a.W s.toNNReal) = a.path.realTrace ∩ Ioi 0 := by
  obtain ⟨hg, hl, hW', hW0⟩ := ha
  have hW : Continuous a.W := hW'.1
  have hDc : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  ext c
  constructor
  · rintro ⟨hc0, hc⟩
    refine ⟨?_, hc0⟩
    have hcl : IsClosed a.path.realTrace := N4_5D.isClosed_realTrace
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro e he
    obtain ⟨s, h1, h2⟩ := hc (c + e / 2) (by linarith)
    obtain ⟨b, hb, hb1, hb2⟩ := hit_of_swallow hg hl hW hW0 hc0 h1 h2
    refine ⟨b, hb, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hb1)]
    linarith
  · rintro ⟨hc, hc0⟩
    have hc0' : (0 : ℝ) < c := hc0
    refine ⟨hc0', fun y hcy => ?_⟩
    have hy0 : a.W 0 < y := by linarith
    have hηc : Continuous a.η := by
      have := hg.1.2.1
      rw [hl] at this
      exact continuousOn_univ.1 (by simpa using this)
    obtain ⟨t', -, ht'⟩ := N5_1.hit_time hg hc
    set S : Set ℝ≥0 := {t | a.η t = (c : ℂ)}
    have hSc : IsClosed S := isClosed_eq hηc continuous_const
    have hSm : sInf S ∈ S := hSc.csInf_mem ⟨t', ht'⟩ (OrderBot.bddBelow S)
    set t := sInf S
    have hSm' : a.η t = (c : ℂ) := hSm
    have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h => ?_
      rw [h, hg.1.1] at hSm'
      have : (0 : ℝ) = c := by exact_mod_cast hSm'
      linarith
    refine ⟨t, ?_, Restart.FCPlumb.not_alive_of_closed_real_visit hg.1 hW hW0 ht0 htl.le hSm'⟩
    by_contra hy
    obtain ⟨s, hs, b, hb, hη⟩ := N6_1.exists_visit_of_not_exposed hg hW hW0 htl
      (hc0'.trans hcy) (fun h => hy ((N2_6.exposed_iff_alive a.toDrive hW hy0 t).1 h))
    have hgt := hg.1
    rw [hl] at hgt
    refine Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 hgt hη
      (Or.inr ⟨hc0', hcy.trans_le hb⟩) (fun u hu he => ?_) t hSm
    have h1 : t ≤ u := csInf_le (OrderBot.bddBelow S) he
    have h3 : s = t := le_antisymm hs (h1.trans hu)
    rw [h3, hSm'] at hη
    have : c = b := by exact_mod_cast hη
    linarith

/-- **The points hit on the side of the force.** -/
theorem ownStep : OwnStep := by
  intro κ σ hκ hσ hc ha ν hν
  have hprob := ExtYuOne.bm_prob hν
  have hc' : κ / 2 - 4 < σ := hc
  have ha' : σ < κ / 2 - 2 := ha
  have hd : dd κ σ = ENNReal.ofReal (1 - al κ σ) := by unfold dd forcedDim al; congr 1
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage hκ hσ hν
  have hup := ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1)
    (boundary_intersection_dimH κ hκ σ hσ hc' ha')
  have hsw := ae_right hκ hσ ha hν
  have hlow := ae_dim_small_of_bessel (W := fun t f => cD κ σ f t) (U := fun t f => cT κ σ f t) hκ hσ
    (by linarith) (by linarith) hν (ae_BesG hκ hσ hν) (ae_of_all _ fun _ _ => rfl)
    (hsw.mono fun _ h => h.1) (hsw.mono fun _ h => h.2)
  filter_upwards [hae, hup, hlow] with f h1 h2 h3
  have e : Hs (cDr κ σ f) = (Y f).path.realTrace ∩ Ioi 0 := by
    rw [← hs_eq h1.1, h1.2]; rfl
  refine ⟨?_, fun r hr => ?_⟩
  · rw [e, h2]; exact le_rfl
  · rw [e, hd]
    refine (h3 (Y f).path.realTrace (fun a b _ => isCompact_realTrace _ a b) (fun x y hx _ ⟨s, h4, h5⟩ => ?_) r hr).trans
      (dimH_mono fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
    rw [← h1.2] at h4 h5
    exact hit_of_swallow h1.1.1 h1.1.2.1 h1.1.2.2.1.1 h1.1.2.2.2 hx h4 h5

end IGBlueprint.Lib.N38_3Fin
