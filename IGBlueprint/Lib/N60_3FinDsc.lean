import IGBlueprint.Lib.N60_3FinArm
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N36_2FinTarEnd

/-!
# Node 60.3: the chart of the cell in the disc

`dsc d z` is the value of `Φ (pt z)` in the disc of the radial path. `dsc_facts`: it is an embedding of the half-plane, continuous on its
closure and at infinity, and misses the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (dth_roundIn roundIn_dth continuousOn_roundIn roundIn_self roundIn_pt)
open IGBlueprint.Lib.N33_1Fin (hd)

/-- The chart in disc coordinates. -/
def dsc (d : Fusion) (z : ℂ) : ℂ := value (roundIn d.u (Fusion.chart d (pt z)))

/-- The end of the path in the disc. -/
def dend (d : Fusion) : ℂ := (Fusion.r d).tip (Fusion.time d)

theorem pt_clH {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half := by
  have : (pt z : Sph) ∈ closure (pt '' H) := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  exact this

structure DscFacts (d : Fusion) : Prop where
  back : ∀ z ∈ closure H, diskToHalf d.u (pt (dsc d z)) = Fusion.chart d (pt z)
  cont : ContinuousOn (dsc d) (closure H)
  inj : InjOn (dsc d) H
  hol : DifferentiableOn ℂ (dsc d) H
  opn : IsOpen (dsc d '' H)
  lim : Tendsto (dsc d) (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 (dend d))
  zero : (0 : ℂ) ∈ dsc d '' H
  real : ∀ y : ℝ, dsc d y ∉ dsc d '' H
  path : ∀ t ≤ Fusion.time d, (Fusion.r d).tip t ∉ dsc d '' H
  fin : diskToHalf d.u (pt (dend d)) = (Fusion.past d).finish

theorem cell_half (d : Fusion) : Fusion.cell d ⊆ half \ (Fusion.past d).trace := connectedComponentIn_subset _ _

theorem past_trace {d : Fusion} (hF : Fused d) :
    (Fusion.past d).trace = diskToHalf d.u '' (pt '' (Fusion.r d).trace (Fusion.time d)) := by
  rw [← hF.whole.arc_trace]; exact N6_3Fin.map_trace_of (N59_2Fin.continuous_diskToHalf d.u hF.pos) _

theorem past_fin {d : Fusion} (hF : Fused d) : diskToHalf d.u (pt (dend d)) = (Fusion.past d).finish := by
  have h := N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf d.u hF.pos) ((Fusion.r d).arc (Fusion.time d))
  rw [hF.whole.arc_finish] at h; exact h.symm

theorem chart_maps {d : Fusion} (hF : Fused d) {y : Sph} (hy : y ∈ closure half) : Fusion.chart d y ∈ closure half := by
  have h1 : Fusion.chart d y ∈ closure (Fusion.cell d) := by rw [N77_3Fin.closure_eq hF.marked.2.1]; exact mem_image_of_mem _ hy
  exact closure_mono ((cell_half d).trans sdiff_subset) h1

theorem dsc_facts {d : Fusion} (hF : Fused d) : DscFacts d := by
  have hu := hF.pos
  have hext := hF.marked.2.1
  have hUh := cell_half d
  have hpt : ∀ z ∈ closure H, pt (dsc d z) = roundIn d.u (Fusion.chart d (pt z)) := fun z hz => by
    have h := (dth_roundIn hu (chart_maps hF (pt_clH hz))).1
    rw [N47_2Fin.cdisc_eq] at h
    obtain ⟨w, -, hw⟩ := h
    show pt (value _) = _
    rw [← hw]; rfl
  have hback : ∀ z ∈ closure H, diskToHalf d.u (pt (dsc d z)) = Fusion.chart d (pt z) := fun z hz => by
    rw [hpt z hz]; exact (dth_roundIn hu (chart_maps hF (pt_clH hz))).2
  have hcell : ∀ z ∈ H, Fusion.chart d (pt z) ∈ Fusion.cell d := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hcm : ContinuousOn (fun y => roundIn d.u (Fusion.chart d y)) (closure half) :=
    (continuousOn_roundIn hu).comp hext.2 fun y hy => chart_maps hF hy
  have hemb := OnePoint.isOpenEmbedding_coe (X := ℂ)
  have hcont : ContinuousOn (dsc d) (closure H) := by
    refine hemb.isInducing.continuousOn_iff.2 ?_
    exact (hcm.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_clH hz).congr fun z hz => hpt z hz
  have hi : InjOn (dsc d) H := fun z hz z' hz' e => by
    have h1 := hback z (subset_closure hz)
    rw [e, hback z' (subset_closure hz')] at h1
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨z', hz', rfl⟩ ⟨z, hz, rfl⟩ h1).symm
  have hol : DifferentiableOn ℂ (dsc d) H := by
    have h1 : ∀ z ∈ H, pt (localCoord (Fusion.chart d) z) = Fusion.chart d (pt z) ∧ localCoord (Fusion.chart d) z ∈ H := fun z hz =>
      N60_1Fin.half_im (hUh (hcell z hz)).1
    have h2 : DifferentiableOn ℂ (localCoord (Fusion.chart d)) H := fun z hz =>
      (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h => by
        rw [← (h1 z hz).1] at h; exact OnePoint.coe_ne_infty _ h).differentiableWithinAt
    have h3 : DifferentiableOn ℂ (fun z => hd d.u (localCoord (Fusion.chart d) z)) H := by
      refine DifferentiableOn.div (h2.sub_const _) (h2.sub_const _) fun z hz h => ?_
      have h4 : (localCoord (Fusion.chart d) z).im = (star d.u).im := by rw [sub_eq_zero.1 h]
      have h5 : 0 < (localCoord (Fusion.chart d) z).im := (h1 z hz).2
      have h6 : 0 < d.u.im := hu
      rw [h4] at h5; simp at h5; linarith
    refine h3.congr fun z hz => ?_
    show value (roundIn d.u (Fusion.chart d (pt z))) = _
    rw [← (h1 z hz).1, roundIn_pt hu (le_of_lt (h1 z hz).2)]; rfl
  have himg : ∀ w : ℂ, w ∈ dsc d '' H → diskToHalf d.u (pt w) ∈ Fusion.cell d := by
    rintro _ ⟨z, hz, rfl⟩; rw [hback z (subset_closure hz)]; exact hcell z hz
  have hpath : ∀ t ≤ Fusion.time d, (Fusion.r d).tip t ∉ dsc d '' H := fun t ht h =>
    (hUh (himg _ h)).2 (by
      rw [past_trace hF]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨t, ⟨zero_le, ht⟩, rfl⟩))
  refine ⟨hback, hcont, hi, hol, QuantumZipper.CA.isOpen_image_of_injOn' N1_1.isOpen_H hol hi, ?_, ?_, ?_, hpath, past_fin hF⟩
  · refine hemb.isInducing.tendsto_nhds_iff.2 ?_
    have h1 : roundIn d.u (Fusion.chart d pole) = pt (dend d) := by
      rw [hF.marked.2.2.1, ← past_fin hF]
      exact roundIn_dth hu (N47_2Fin.mem_cdisc.2 (hF.disc _))
    have h2 : Tendsto (fun z : ℂ => (pt z : Sph)) (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · refine Tendsto.mono_left ?_ inf_le_left
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      · exact eventually_inf_principal.2 (Eventually.of_forall fun z hz => pt_clH hz)
    have h3 := (hcm pole N1_1.pole_mem_closure_half).tendsto.comp h2
    rw [h1] at h3
    refine h3.congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
    exact (hpt z hz).symm
  · refine ⟨Complex.I, by show 0 < Complex.I.im; simp, ?_⟩
    show value (roundIn d.u (Fusion.chart d (pt Complex.I))) = 0
    rw [hF.marked.2.2.2.1, roundIn_self hu]; rfl
  · intro y h
    have h1 := himg _ h
    rw [hback y (by rw [show closure H = QuantumZipper.Hbar from closure_H]; show 0 ≤ (y : ℂ).im; simp)] at h1
    exact (N4_5B.realPt_mem_frontier y).2 (N49_2Fin.half_of_img hext (hUh.trans sdiff_subset) (N9_8.realPt_mem_closure_half y) h1)

end IGBlueprint.Lib.N60_3Fin
