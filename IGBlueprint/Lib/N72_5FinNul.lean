import IGBlueprint.Lib.N72_5FinTal
import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_3FinNulRim

/-!
# Node 72.5: `NullStep`

At the full fusion every point of the circle which the domain sees is a point of the lap, so a visited point; and the visited points of the circle are
null seen from the domain (`acc_ae`, as in `N72_3Fin.rimStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N61_2Fin (Bad)

variable {p : ConeProfile} {r : Radial}

/-- The lifted path at the collision has a band. -/
theorem band_of (h : Good p r) (hd : DenseB p r) : ∃ W : BankPair, W.encloses (old p r) := by
  obtain ⟨χ, hχ⟩ := exists_clk h
  obtain ⟨Z, hZ⟩ := N60_4Fin.limitStep 5 _ narrow5 (fresh_of h hd hχ)
  exact ⟨_, (N60_4Fin.modelStep 5 (old p r) narrow5 h.old_lift.sub h.old_lift.zero).2 Z hZ⟩

/-- Bands at a dense set of times, from the step of the walks. -/
theorem denseB_ae (h42 : N72_2Fin.Open42_2L) (hp : Fit p) : ∀ᵐ r ∂rad p, DenseB p r := by
  refine to_path hp ?_
  filter_upwards [walkStep h42 p hp (fun _ _ => univ) (fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _)] with x hx s t hst ht
  obtain ⟨v, hv, X, W, h1, h2⟩ := hx s t hst ht
  exact ⟨v, hv, X, W, h1, h2.1⟩

/-- **The visited points of the circle are null, seen from the domain.** (ADAPTED COPY of the first part of `N72_3Fin.rimStep`.) -/
theorem acc_ae (hp : Fit p) : ∀ᵐ r ∂rad p, circleNull (N61_2Fin.Acc Complex.I r (T p r)) := by
  filter_upwards [ae_pth hp, ae_all_iff.2 fun q : ℚ => bad_null hp (N72_3Fin.rn q)] with r hP hb
  set T₀ := T p r
  have hdom : ∀ t, ((cH t r).atPoint Complex.I) = toH Complex.I '' r.dom t := N51_1Fin.cell_eq hP.tame hP.gen hP.whole I_H
  have hsing : ∀ s : Sph, volume {x : ℝ | realPt x = s} = 0 := fun s =>
    Set.Subsingleton.measure_zero (fun x hx y hy => Complex.ofReal_injective (OnePoint.coe_injective (hx.trans hy.symm))) _
  refine N61_2Fin.acc_null hP.whole I_H T₀ ?_
  have h0 : volume (⋃ q : ℚ, ({x : ℝ | N72_3Fin.rn q < T₀ ∧ (x, cH (N72_3Fin.rn q) r) ∈ Bad Complex.I} ∪ {x : ℝ | realPt x = (cH (N72_3Fin.rn q) r).finish})) = 0 := by
    refine measure_iUnion_null fun q => measure_union_null ?_ (hsing _)
    by_cases h : N72_3Fin.rn q < T₀
    · exact measure_mono_null (fun x hx => hx.2) (hb q h)
    · exact measure_mono_null (fun x hx => h hx.1) measure_empty
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 (hsing (toH Complex.I (r.tip T₀))))
  obtain ⟨h1, h2⟩ := hx
  rw [N61_2Fin.half_trace hP.whole I_H] at h2
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h2
  rcases hs.2.eq_or_lt with h3 | h3
  · exact Or.inr (by rw [mem_ofPred_eq, ← he, h3])
  obtain ⟨q, hq1, hq2⟩ := rn_btwn h3
  refine Or.inl (mem_iUnion.2 ⟨q, ?_⟩)
  by_cases hf : realPt x = (cH (N72_3Fin.rn q) r).finish
  · exact Or.inr hf
  refine Or.inl ⟨hq2, ?_, ?_, hf⟩
  · show realPt x ∈ closure ((cH (N72_3Fin.rn q) r).atPoint Complex.I)
    rw [hdom]; exact closure_mono (image_mono (dom_anti hP.tame hq2.le)) h1
  · show realPt x ∈ (cH (N72_3Fin.rn q) r).trace
    unfold cH
    rw [N61_2Fin.half_trace hP.whole I_H]; exact ⟨_, ⟨s, ⟨zero_le, hq1.le⟩, rfl⟩, he⟩

/-- At the full fusion the circle goes to the past. -/
theorem circle_past (h : Good p r) (hd : DenseB p r) (a : ℝ) : chartAt r (T p r) (cpt a) ∈ (r.arc (T p r)).trace := by
  obtain ⟨W, hW⟩ := band_of h hd
  obtain ⟨E, R, hE⟩ := N72_3Fin.lapStep p r W h hW
  have h1 : cpt a ∈ frontier disc := by
    rw [frontier_disc_eq]; exact ⟨cis a, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I a), rfl⟩
  rw [← raw_lap] at h1
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h1
  have h2 : coneProjection (E (realPt y)) = chartAt r (T p r) (cpt a) := by
    rw [← e]; exact hE.cover (N9_8.realPt_mem_closure_half y)
  have h3 : E (realPt y) ∈ (old p r).trace := by
    obtain ⟨-, -, -, -, -, -, h4, -⟩ := hW.1
    exact (h4 .right).1 (hE.lap_on hy)
  have hl := h.old_lift
  have h5 : ContinuousOn coneProjection (old p r).trace := fun z hz => by
    rw [cone_eq]; exact (N60_4Fin.cover_cont 1 fun e => hl.zero (e ▸ hz)).continuousWithinAt
  rw [← h2, ← hl.map, (N7_4Fin.map_facts' h5).2.2]
  exact mem_image_of_mem _ h3

/-- **`NullStep`**, open in 42.2 only. -/
theorem nullStep (h42 : N72_2Fin.Open42_2L) : NullStep := by
  intro p hp
  filter_upwards [ae_pth hp, acc_ae hp, denseB_ae h42 hp, ae_good used72 hp] with r hP hA hd hg hf
  have h := hg hf
  have hpre : volume ((fun a : ℝ => r.W (T p r) + a) ⁻¹' {θ : ℝ | cpt θ ∈ N61_2Fin.Acc Complex.I r (T p r)}) = 0 := by
    rw [measure_preimage_add]; exact hA
  refine measure_mono_null (fun a ha => ?_) hpre
  have h1 : chartAt r (T p r) (cpt a) = pt (r.inv (T p r) (cis (r.W (T p r) + a))) := by
    show pt (r.inv _ (cis _ * cis a)) = _
    rw [← N36_2Fin.Rad.cis_add]
  have h2 := circle_past h hd a
  have h3 := ha.2
  rw [h1] at h2 h3
  rw [frontier_disc_eq] at h3
  obtain ⟨z, hz, e⟩ := h3
  have e' := OnePoint.coe_injective e
  refine ⟨_, rfl, Or.inr ⟨?_, ?_⟩⟩
  · exact toH_circle (by rw [← e']; exact mem_sphere_zero_iff_norm.1 hz)
  · rw [N61_2Fin.half_trace hP.whole I_H]
    rw [hP.whole.arc_trace] at h2
    obtain ⟨w, hw, e2⟩ := h2
    exact ⟨w, hw, congrArg _ (OnePoint.coe_injective e2)⟩

end IGBlueprint.Lib.N72_5Fin
