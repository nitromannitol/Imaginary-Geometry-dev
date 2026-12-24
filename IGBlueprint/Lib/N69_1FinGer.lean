import IGBlueprint.Lib.N69_1FinBnk
import IGBlueprint.Lib.N69_1FinTyp
import IGBlueprint.Lib.N69_1FinLiv
import IGBlueprint.Lib.N60_4FinLap
import IGBlueprint.Lib.N48_4FinOcc
import IGBlueprint.Lib.N47_3FinCon

/-!
# Node 69.1: the path of an intermediate angle from the target starts through the gaps

`start_of`: the image of the beginning of a line is the beginning of a ray. `early`: an early contact. `germStep_of`: `GermStep`, from the parts
`N56_9Fin.Used66_3` of 66.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd pos)
open IGBlueprint.Lib.N43_1Fin (Trk ex ex_coe continuous_ex)
open IGBlueprint.Lib.N64_3Fin (Good)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N48_4Fin (sgn law_signed)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {k α K θ : ℝ} {b : Steps} {u : ℂ} {h : HField} {ϑ : ℝ → ℂ}

/-- **The image of the beginning of a line in the cover is the beginning of the ray in the disk.** -/
theorem start_of (hu : u ∈ H) (hG : Good k α b (ctr u) h) {e : PlaneRay} (hg : Goes k α b (ctr u) h e) (hL : ProperLine ϑ)
    (he : ∀ r, Complex.exp (ϑ r) = e.η r) : ∃ R₀, ∀ R < R₀, (∀ r ≤ R, ϑ r ∈ Om u) →
      ∃ t ∈ Ioo (0 : ℝ) 1, (crvB u ϑ R).map (coverDisk u) = ((halfPath k α b (ctr u) h).map (roundOut u)).part 0 t := by
  obtain ⟨E₀, y, y1, y2⟩ := hg
  refine ⟨E₀, fun R hR hO => ?_⟩
  set P := halfPath k α b (ctr u) h with hP
  have hpc : P.trace ⊆ closure half := N64_3Fin.stem_closed (ctr_mem hu) hG
  obtain ⟨-, c0, c1, -⟩ := N65_4Fin.stem_clock hG
  set y' := y.mono hR.le with hy'
  have hpre : y'.crv.Prefix P := N69_4Fin.pre_trans (y.pre hR.le) y2
  have hrc := N47_3Fin.roundOut_cont hu
  -- the values
  have hv : ∀ s ∈ Icc (0:ℝ) 1, coverOut u (crvF u ϑ R s) = ex y'.raw s := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, crvF_zero, y'.at_zero, N69_4Fin.cov_ctr hu]
    · obtain ⟨r, hr, e1⟩ := N43_1Fin.Trk.exists_ti (T := R) hs h0
      have e2 : R + Real.log s = r := by rw [← e1]; unfold N43_1Fin.Trk.ti; rw [Real.log_exp]; ring
      rw [crvF_pos h0, e2, ← e1, y'.at_ti hr]
      show coverOut u (pt (Mm u (ϑ r))) = _
      rw [over_mm hu (hO r hr), he, add_comm]; rfl
  have hin : ∀ s ∈ Icc (0:ℝ) 1, ex y'.raw s ∈ half := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, y'.at_zero]; exact ⟨_, ctr_mem hu, rfl⟩
    · obtain ⟨r, hr, e1⟩ := N43_1Fin.Trk.exists_ti (T := R) hs h0
      rw [← e1, y'.at_ti hr]; exact ⟨_, y1 r (hr.trans_lt hR), rfl⟩
  have hcF := crvF_cont hu hL hO
  have hcl : ∀ s ∈ Icc (0:ℝ) 1, crvF u ϑ R s ∈ closure half := fun s hs => by
    have h1 : crvF u ϑ R s ∈ (crvB u ϑ R).trace := by
      unfold crvB; rw [N5_2.trace_ofFun hcF]; exact ⟨s, hs, rfl⟩
    rw [crvB_trace hu hL hO] at h1
    rcases h1 with h1 | ⟨r, hr, h1⟩
    · rw [mem_singleton_iff.1 h1]; exact N6_6.pt_zero_mem_closure_half
    · rw [← h1]; exact subset_closure ⟨_, (lg_mm hu (hO r hr)).1, rfl⟩
  have hd : ∀ s ∈ Icc (0:ℝ) 1, coverDisk u (crvF u ϑ R s) = roundOut u (ex y'.raw s) := fun s hs => by
    rw [← hv s hs]; exact (N47_4Fin.out_back hu (N68_1Fin.dcl u (hcl s hs))).symm
  have hrr : ContinuousOn (fun s => roundOut u (ex y'.raw s)) (Icc 0 1) :=
    hrc.comp (continuous_ex _).continuousOn fun s hs => subset_closure (hin s hs)
  have hcrv : y'.crv = Curve.ofFun (ex y'.raw) := (N17_2Chart.ofFun_eq fun s => (ex_coe _ s).symm).symm
  have hmap : (crvB u ϑ R).map (coverDisk u) = y'.crv.map (roundOut u) := by
    unfold crvB
    rw [N62_7Fin.map_ofFun hcF (hrr.congr hd), hcrv, N62_7Fin.map_ofFun (continuous_ex _).continuousOn hrr]
    exact N5_2.ofFun_congr hd
  obtain ⟨t, ht, e1⟩ := N60_4Fin.prefix_map hpre (hrc.mono hpc)
  have hends := N11_3Fin.ends_ofFun (continuous_ex y'.raw).continuousOn
  rw [← hcrv] at hends
  have hyc : y'.crv.trace ⊆ closure half := by
    rw [hcrv, N5_2.trace_ofFun (continuous_ex _).continuousOn]; rintro _ ⟨s, hs, rfl⟩; exact subset_closure (hin s hs)
  have hf : (y'.crv.map (roundOut u)).finish = roundOut u (pt (pos e (ctr u) R)) := by
    rw [N6_4Fin.finish_map_on hyc hrc, hends.2]
    have := y'.at_ti (t := R) le_rfl
    rw [show N43_1Fin.Trk.ti R R = 1 by simp [N43_1Fin.Trk.ti]] at this
    rw [this]
  have hst : (y'.crv.map (roundOut u)).start = roundOut u (pt (ctr u)) := by
    rw [N6_4Fin.start_map_on hyc hrc, hends.1, y'.at_zero]
  have hRH : pt (pos e (ctr u) R) ∈ half := ⟨_, y1 R hR, rfl⟩
  refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2.lt_of_ne fun h0 => ?_⟩, hmap.trans e1.symm⟩
  · rw [← h0] at e1
    have h2 : (y'.crv.map (roundOut u)).finish = (y'.crv.map (roundOut u)).start := by
      rw [← e1, N1_1J.part_finish]
      exact (N1_1J.part_start _ _ _).symm
    rw [hf, hst] at h2
    have h3 := N47_3Fin.roundOut_inj hu (subset_closure hRH) (subset_closure ⟨_, ctr_mem hu, rfl⟩) h2
    have h4 : e.η R + ctr u = ctr u := OnePoint.coe_injective h3
    exact Complex.exp_ne_zero (ϑ R) (by rw [he]; simpa using h4)
  · rw [h0, N1_1.part_zero_one] at e1
    have h2 : roundOut u (P.run 1) = roundOut u (pt (pos e (ctr u) R)) := by
      rw [← hf, ← e1, N6_4Fin.finish_map_on hpc hrc]; rfl
    have h3 := N47_3Fin.roundOut_inj hu (hpc ⟨1, mem1, rfl⟩) (subset_closure hRH) h2
    rw [N1_1.isOpen_half.frontier_eq] at c1
    exact c1.2 (h3 ▸ hRH)

end IGBlueprint.Lib.N69_1Fin
