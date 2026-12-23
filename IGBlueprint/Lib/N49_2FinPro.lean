import IGBlueprint.Lib.N49_2FinPrj
import IGBlueprint.Lib.N49_2FinGlu

/-!
# Node 49.2: the past of a union of blocks, seen in one block

`Bl`: the curve `G` contains the curve `B` in the chart `f`. `Bl.past`, `Bl.sv`: the past and the survivors of `G` in the block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (crd_of crd_eq openH pt_inj mem_chalf)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_1Fin (Ur Cr)
open IGBlueprint.Lib.N36_2Fin (Past Sv sv_empty exists_cell isClosed_past)

local notation "I" => unitInterval

/-- Components under a map with a continuous inverse. -/
theorem img_cc {f g : Sph → Sph} {S : Set Sph} {x : Sph} (hf : ContinuousOn f S) (hg : ContinuousOn g (f '' S))
    (hgf : ∀ y ∈ S, g (f y) = y) (hx : x ∈ S) : f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (image_mono (connectedComponentIn_subset _ _))
  · have h1 : connectedComponentIn (f '' S) (f x) ⊆ f '' S := connectedComponentIn_subset _ _
    have h2 : g '' connectedComponentIn (f '' S) (f x) ⊆ connectedComponentIn S x := by
      refine (isPreconnected_connectedComponentIn.image g (hg.mono h1)).subset_connectedComponentIn
        ⟨f x, mem_connectedComponentIn (mem_image_of_mem f hx), hgf x hx⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h1 hy
      rwa [hgf z hz]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := h1 hy
    exact ⟨z, by have := h2 ⟨_, hy, rfl⟩; rwa [hgf z hz] at this, rfl⟩

variable {f : SphereMap} {U : Region} {G B : Curve} {ι : I → I}

/-- The inverse of a chart. -/
theorem chart_inv (hf : Extended f half U) (hU : U ⊆ half) : ∃ g : Sph → Sph, ContinuousOn g (f '' half) ∧ ∀ y ∈ half, g (f y) = y := by
  have h := crd_of hf hU
  set e := QuantumZipper.CA.univalentOPH openH h.diff h.inj
  have hs := QuantumZipper.CA.differentiableOn_univalentOPH_symm openH h.diff h.inj
  have hv : ContinuousOn value (f '' half) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [(crd_eq hf hU hz).1]
    exact (N1_1.continuousAt_value _).continuousWithinAt
  refine ⟨fun y => pt (e.symm (value y)), ?_, ?_⟩
  · refine OnePoint.continuous_coe.comp_continuousOn (hs.continuousOn.comp hv ?_)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [(crd_eq hf hU hz).1]
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    show pt (e.symm (value (f (pt z)))) = pt z
    rw [(crd_eq hf hU hz).1]
    exact congrArg pt (QuantumZipper.CA.univalentOPH_symm_apply_apply openH h.diff h.inj hz)

/-- The curve `G` contains the curve `B` in the chart `f`. -/
structure Bl (f : SphereMap) (U : Region) (G B : Curve) (ι : I → I) : Prop where
  ext : Extended f half U
  sub : U ⊆ half
  tr : B.trace = closure half
  mono : StrictMono ι
  run : ∀ t, G.run (ι t) = f (B.run t)
  mem : ∀ t : I, G.run t ∈ U → ∃ s, ι s = t

namespace Bl

variable (h : Bl f U G B ι)
include h

theorem img : f '' half = U := h.ext.1.2.2.1.image_eq

theorem inj {x y : Sph} (hx : x ∈ half) (hy : y ∈ closure half) (e : f x = f y) : x = y :=
  h.ext.1.2.2.1.injOn hx (half_of_img h.ext h.sub hy (e ▸ h.ext.1.2.2.1.mapsTo hx)) e

theorem run_mem (t : I) : B.run t ∈ closure half := h.tr ▸ ⟨t, t.2, rfl⟩

/-- The past of `G` in the block. -/
theorem past (s : I) : U ∩ Past G (ι s) = f '' (half ∩ Past B s) := by
  apply Subset.antisymm
  · rintro _ ⟨hU, t, ht, rfl⟩
    obtain ⟨t', e⟩ := h.mem ⟨t, ht.1, ht.2.trans (ι s).2.2⟩ hU
    have e' : ((ι t' : I) : ℝ) = t := by rw [e]
    have h1 : G.run t = f (B.run t') := by rw [← e', h.run]
    have h2 : t' ≤ s := by
      rw [← h.mono.le_iff_le, ← Subtype.coe_le_coe, e']; exact ht.2
    exact ⟨B.run t', ⟨half_of_img h.ext h.sub (h.run_mem t') (h1 ▸ hU), t', ⟨t'.2.1, h2⟩, rfl⟩, h1.symm⟩
  · rintro _ ⟨x, ⟨hx, t, ht, rfl⟩, rfl⟩
    have h2 : (⟨t, ht.1, ht.2.trans s.2.2⟩ : I) ≤ s := ht.2
    exact ⟨h.ext.1.2.2.1.mapsTo hx, _, ⟨(ι ⟨t, ht.1, ht.2.trans s.2.2⟩).2.1, h.mono.monotone h2⟩, h.run ⟨t, ht.1, ht.2.trans s.2.2⟩⟩

theorem past_img (s : I) : f '' Past B s ⊆ Past G (ι s) := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have h2 : (⟨t, ht.1, ht.2.trans s.2.2⟩ : I) ≤ s := ht.2
  exact ⟨_, ⟨(ι ⟨t, ht.1, ht.2.trans s.2.2⟩).2.1, h.mono.monotone h2⟩, h.run ⟨t, ht.1, ht.2.trans s.2.2⟩⟩

theorem mem_past {s : I} {x : Sph} (hx : x ∈ half) : f x ∈ Past G (ι s) ↔ x ∈ Past B s := by
  refine ⟨fun h1 => ?_, fun h1 => h.past_img s ⟨x, h1, rfl⟩⟩
  have h2 : f x ∈ f '' (half ∩ Past B s) := h.past s ▸ ⟨h.ext.1.2.2.1.mapsTo hx, h1⟩
  obtain ⟨y, hy, e⟩ := h2
  rw [h.ext.1.2.2.1.injOn hx hy.1 e.symm]; exact hy.2

/-- **The survivor of `G` in the block.** -/
theorem sv {s : I} {v : ℂ} (hv : v ∈ H) (hs : pt v ∉ Past B s) (hU : ∀ S : Set Sph, IsPreconnected S → f (pt v) ∈ S → S ⊆ half \ Past G (ι s) → S ⊆ U) :
    Sv (Past G (ι s)) (f (pt v)) = f '' Sv (Past B s) (pt v) := by
  have hv' : pt v ∈ half := ⟨v, hv, rfl⟩
  have hsv : ∀ {A : Curve} {t : ℝ} {x : Sph}, x ∈ half → x ∉ Past A t → Sv (Past A t) x = connectedComponentIn (half \ Past A t) x := fun {A t x} hx hn => by
    have h1 := exists_cell (isClosed_past A t) (subset_closure hx) hn
    obtain ⟨N, n1, n2, n3⟩ := h1.near
    exact h1.comp_eq (n3 ⟨n2, hx⟩)
  have hfv : f (pt v) ∈ U := h.ext.1.2.2.1.mapsTo hv'
  have hn : f (pt v) ∉ Past G (ι s) := fun h1 => hs ((h.mem_past hv').1 h1)
  rw [hsv hv' hs, hsv (h.sub hfv) hn]
  obtain ⟨g, g1, g2⟩ := chart_inv h.ext h.sub
  have h0 : f '' (half \ Past B s) = U \ Past G (ι s) := by
    rw [h.ext.1.2.2.1.injOn.image_sdiff, h.img, ← h.past s]
    ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  rw [img_cc (h.ext.1.2.2.2.1.mono sdiff_subset) (g1.mono (image_mono sdiff_subset)) (fun y hy => g2 y hy.1) ⟨hv', hs⟩, h0]
  have h1 : f (pt v) ∈ half \ Past G (ι s) := ⟨h.sub hfv, hn⟩
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h1) fun x hx =>
      ⟨hU _ isPreconnected_connectedComponentIn (mem_connectedComponentIn h1) (connectedComponentIn_subset _ _) hx, (connectedComponentIn_subset _ _ hx).2⟩
  · exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left h.sub)

end Bl

/-! ### Small times -/

variable {q v : ℂ} {r r' : Radial} {T : ℝ≥0}

/-- **A domain at a small time contains all points which are not near the start.** -/
theorem dom_small (h : Whole r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ t in 𝓝 (0:ℝ≥0), ∀ z ∈ D, 2 * δ < ‖z - r.tip 0‖ → z ∈ r.dom t := by
  have h1 : ‖r.tip 0‖ = 1 := by
    have : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (h.gen 0)
    rw [this, norm_cis]
  have h2 : {t | ‖r.tip t - r.tip 0‖ < δ} ∈ 𝓝 (0:ℝ≥0) := by
    have := h.tip_cont.continuousAt (x := 0) (Metric.ball_mem_nhds _ hδ)
    simpa only [mem_map, mem_preimage, Metric.mem_ball, dist_eq_norm, preimage] using this
  obtain ⟨t₀, ht₀, h3⟩ := (NNReal.nhds_zero_basis.mem_iff).1 h2
  filter_upwards [Iio_mem_nhds ht₀] with t ht z hz hzd
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have e : r.dom t = connectedComponentIn (D \ r.trace t) 0 := (h.gen t).2.2.2.2.2
  rw [e]
  have hsub : segment ℝ 0 z ⊆ D \ r.trace t := by
    intro x hx
    obtain ⟨a, ⟨a0, a1⟩, rfl⟩ := (segment_eq_image' ℝ (0:ℂ) z).subset hx
    have hx' : (0:ℂ) + a • (z - 0) = (a:ℂ) * z := by rw [zero_add, sub_zero, Complex.real_smul]
    show (0:ℂ) + a • (z - 0) ∈ _
    rw [hx']
    have hn : ‖(a:ℂ) * z‖ = a * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0]
    refine ⟨mem_ball_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg z]), ?_⟩
    rintro ⟨s, hs, e⟩
    have h4 : ‖r.tip s - r.tip 0‖ < δ := h3 (hs.2.trans_lt ht)
    have e' : r.tip s = (a:ℂ) * z := e
    rw [e'] at h4
    have h5 : 1 - δ < a * ‖z‖ := by
      have := norm_sub_norm_le (r.tip 0) ((a:ℂ) * z)
      rw [norm_sub_rev, h1, hn] at this; linarith
    have h6 : ‖z - (a:ℂ) * z‖ ≤ δ := by
      rw [show z - (a:ℂ) * z = ((1 - a : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg z]
    have h7 := norm_sub_le_norm_sub_add_norm_sub z ((a:ℂ) * z) (r.tip 0)
    linarith
  exact (convex_segment (0:ℂ) z).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ 0 z) hsub (right_mem_segment ℝ 0 z)

theorem Ur_exhaust (h : Whole r) (hq : q ∈ H) {y : Sph} (hy : y ∈ half) : ∀ᶠ t in 𝓝 (0:ℝ≥0), y ∈ Ur q r t := by
  obtain ⟨z, hz, rfl⟩ := (N49_1Fin.toHalf_D hq).symm.subset hy
  have h1 : ‖r.tip 0‖ = 1 := by
    have : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (h.gen 0)
    rw [this, norm_cis]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  filter_upwards [dom_small h (δ := (1 - ‖z‖)/3) (by linarith) (by linarith [norm_nonneg z])] with t ht
  refine ⟨pt z, ⟨z, ht z hz ?_, rfl⟩, rfl⟩
  have := norm_sub_norm_le (r.tip 0) z
  rw [norm_sub_rev, h1] at this; linarith

end IGBlueprint.Lib.N49_2Fin
