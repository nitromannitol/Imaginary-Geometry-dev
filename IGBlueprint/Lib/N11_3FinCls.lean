import IGBlueprint.Lib.N11_3FinOrd
import IGBlueprint.Lib.N11_1RepConvWord

/-! # Node 11.3: matching banks near the gates give close initial laws in the gates

`cls_van`: the means of the two words are close in the gates, by `N11_1FinRail.mn_close`. The common part is the component
of the band which contains the gate. Its accesses match by the definition of `agrees` and are ordered by `order`. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Metric Function
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc
open IGBlueprint.Lib.N11_1FinDec (Van)

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_1RepNear

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

theorem real_cl (x : ℝ) : realPt x ∈ closure half \ half := by
  constructor
  · have h1 : (x : ℂ) ∈ closure H := by
      have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; simp
    exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ h1)
  · rintro ⟨w, hw, e⟩
    have e' := pt_inj (show pt w = pt _ from e)
    have h3 : (0 : ℝ) < w.im := hw
    rw [e'] at h3
    simp at h3

/-- The open band around the gate in the common domain. -/
def Vb (P P' : Partition n) (i : Fin n) (R : ℝ) : Set ℂ :=
  {z ∈ Dc P P' | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}

theorem Vb_open (h : Pr P P' N B δ) (i : Fin n) : IsOpen (Vb P P' i R) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => inter_mem (h.duo.op.mem_nhds hz.1) ?_
  have h0 : z ≠ 0 := fun e => by
    have h1 : (0 : ℝ) < z.im := dm_H h.v.1 hz.1.1
    rw [e] at h1; exact lt_irrefl _ h1
  have hc : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖|) z :=
    (((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  exact hc.eventually (gt_mem_nhds hz.2)

/-- In the band the two domains are equal. -/
theorem band_dm (h : Pr P P' N B δ) (ha : P.d.region ∩ P.nearby R = P'.d.region ∩ P.nearby R) (i : Fin n) {z : ℂ}
    (hz : z ≠ 0) (hl : |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R) : z ∈ dm P.d ↔ z ∈ dm P'.d := by
  have h1 := interior_subset (band_int h.v i hz hl)
  have key : ∀ {d d' : ChordData}, d.good → d'.good → d.region ∩ P.nearby R = d'.region ∩ P.nearby R → z ∈ dm d →
      z ∈ dm d' := fun {d d'} hd hd' e hz => by
    have h2 : pt z ∈ d'.region := (e.subset ⟨pt_dm hd ▸ mem_image_of_mem _ hz, h1⟩).1
    rw [← pt_dm hd'] at h2
    obtain ⟨w, hw, e⟩ := h2
    rwa [← pt_inj e]
  exact ⟨key h.v.1 h.v'.1 ha, key h.v'.1 h.v.1 ha.symm⟩

theorem small_near (x : ℝ) {S : Set Sph} {f : SphereMap} (hf : ContinuousWithinAt f (closure half) (realPt x))
    (hS : S ∈ 𝓝 (f (realPt x))) : ∃ r > 0, ∀ z ∈ ball (x : ℂ) r ∩ H, f (pt z) ∈ S := by
  have h1 : Tendsto (fun z => f (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (f (realPt x))) :=
    hf.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (mem_image_of_mem _ hz)⟩)
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually hS)
  exact ⟨r, hr, h2⟩

end IGBlueprint.Lib.N11_3Fin
