import IGBlueprint.Lib.N11_4RgaKey
import IGBlueprint.Lib.S2_N11_4Access

/-!
# Node 11.4, the uniform gate: the theorem for charts with `Facts`

`scaled`: after the dilation by the size of `T` the two sets of a chart are `Apart`. `uniform_gate`: one `δ` and one `H`
for all charts with `Facts`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG
open IGBlueprint.Lib.N11_4Fre (seg)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)

variable {S O5 B O : Set Sph} {P : ℂ} {σ : ℝ} {d : ChordData} {ℓ : Side → ℝ} {z : ℂ}

/-- The component of `0` over `S`. -/
def Tset (d : ChordData) (S : Set Sph) : Set Sph := connectedComponentIn (closure half ∩ d.f ⁻¹' S) (pt 0)

/-- The component of `∞` over `O5`. -/
def Wset (d : ChordData) (O5 : Set Sph) : Set Sph := connectedComponentIn (closure half ∩ d.f ⁻¹' O5) pole

theorem comp_closed {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F) :
    IsClosed (connectedComponentIn F x) := by
  refine isClosed_of_closure_subset ?_
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) (closure_minimal (connectedComponentIn_subset _ _) hF)

theorem over_closed (hd : d.good) (hS : IsClosed S) : IsClosed (closure half ∩ d.f ⁻¹' S) :=
  hd.2.1.2.preimage_isClosed_of_isClosed isClosed_closure hS

/-- **The two sets of a chart, after a dilation.** -/
theorem scaled (hS : IsClosed S) (hSO : Disjoint S O5) {u₁ u₂ : ℂ → ℝ} {E₁ E₂ c₀ c₁ b₀ b₁ : ℝ}
    (h1 : Tfn u₁ E₁) (hc : (c₀ - c₁) ^ 2 = 1) (h1S : ∀ p ∈ S, ext u₁ p = c₀) (h1O : ∀ p ∈ O5, ext u₁ p = c₁)
    (h2 : Tfn u₂ E₂) (hb : (b₀ - b₁) ^ 2 = 1) (h2B : ∀ p ∈ B, ext u₂ p = b₀) (h2O : ∀ p, p ∉ O → ext u₂ p = b₁)
    (F : Facts S O5 B O P σ d ℓ z) : ∃ (l : ℝ) (hl : 0 < l),
      Apart (relC E₁) {v : ℂ | pt (l * v) ∈ Tset d S} (dilationHomeo hl.ne' ⁻¹' Wset d O5) ∧
      relC E₂ * (relC E₁ * l) ≤ z.im ∧ ‖z‖ ≤ l := by
  have hzp := zp_of_good F.good
  obtain ⟨Y, hY1, hY2, hY3, hY4, hY5⟩ := F.joinS
  have hYT : Y ⊆ Tset d S := hY1.subset_connectedComponentIn hY3 fun p hp => ⟨hY2 hp, hY5 ⟨p, hp, rfl⟩⟩
  have h0F : pt 0 ∈ closure half ∩ d.f ⁻¹' S := ⟨hY2 hY3, hY5 ⟨_, hY3, rfl⟩⟩
  have hpO : d.f pole ∈ O5 := F.rest _ N17_2Chart.pole_mem N17_2Comp.pole_not_mem_half (pole_notMem_seg ℓ)
  have hpF : pole ∈ closure half ∩ d.f ⁻¹' O5 := ⟨N17_2Chart.pole_mem, hpO⟩
  have hTF : Tset d S ⊆ closure half ∩ d.f ⁻¹' S := connectedComponentIn_subset _ _
  have hWF : Wset d O5 ⊆ closure half ∩ d.f ⁻¹' O5 := connectedComponentIn_subset _ _
  have hTp : pole ∉ Tset d S := fun h => disjoint_left.1 hSO (hTF h).2 hpO
  have hTcl : IsClosed (Tset d S) := comp_closed (over_closed F.good hS) h0F
  have hTr : Tset d S ⊆ range (fun w : ℂ => (w : Sph)) := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp hTp
    | coe w => exact ⟨w, rfl⟩
  have hTC : IsCompact (pt ⁻¹' Tset d S) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff hTr).2 hTcl.isCompact
  have hTpre : IsPreconnected (pt ⁻¹' Tset d S) :=
    isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe hTr
  have hzT : z ∈ pt ⁻¹' Tset d S := hYT hY4
  obtain ⟨m, hm, hmax⟩ := hTC.exists_isMaxOn ⟨z, hzT⟩ continuous_norm.continuousOn
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun e => by have := F.im; rw [e] at this; simp at this
  have hzm : ‖z‖ ≤ ‖m‖ := hmax hzT
  have hl : 0 < ‖m‖ := hz0.trans_le hzm
  have hlc : ((‖m‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hTu : ∀ p ∈ Tset d S, ext u₁ (d.f p) = c₀ := fun p hp => h1S _ (hTF hp).2
  have hWu : ∀ p ∈ Wset d O5, ext u₁ (d.f p) = c₁ := fun p hp => h1O _ (hWF hp).2
  have hTW : ∀ t w : ℂ, pt t ∈ Tset d S → pt w ∈ Wset d O5 → relC E₁ * ‖m‖ ≤ ‖t - w‖ := fun t w ht hw =>
    rel_dist hzp h1 hc isPreconnected_connectedComponentIn (fun p hp => (hTF hp).1) (mem_connectedComponentIn h0F) hTu
      isPreconnected_connectedComponentIn (fun p hp => (hWF hp).1) (mem_connectedComponentIn hpF) hWu hm hl ht hw
  have hrW : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → u ∈ Wset d O5 := fun u hu k1 k2 =>
    rest_sub (F := closure half ∩ d.f ⁻¹' O5) (fun v hv k3 k4 => ⟨hv, F.rest v hv k3 k4⟩) hu k1 k2
  refine ⟨‖m‖, hl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hzm⟩
  · have e : {v : ℂ | pt (‖m‖ * v) ∈ Tset d S} = (fun w : ℂ => ((‖m‖ : ℝ) : ℂ)⁻¹ * w) '' (pt ⁻¹' Tset d S) := by
      ext v
      constructor
      · exact fun hv => ⟨‖m‖ * v, hv, inv_mul_cancel_left₀ hlc v⟩
      · rintro ⟨w, hw, rfl⟩
        show pt (‖m‖ * ((‖m‖ : ℂ)⁻¹ * w)) ∈ Tset d S
        rw [mul_inv_cancel_left₀ hlc]
        exact hw
    rw [e]
    exact hTpre.image _ (continuous_const.mul continuous_id).continuousOn
  · show pt (‖m‖ * 0) ∈ Tset d S
    rw [mul_zero]
    exact mem_connectedComponentIn h0F
  · intro v hv
    have h3 := im_cl (hTF hv).1
    rw [im_ofReal_mul] at h3
    exact nonneg_of_mul_nonneg_right h3 hl
  · intro v hv
    have h3 : ‖(‖m‖ : ℂ) * v‖ ≤ ‖m‖ := hmax hv
    rw [norm_mul, norm_real, norm_norm] at h3
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hl
  · exact (dilationHomeo hl.ne').isPreconnected_preimage.2 isPreconnected_connectedComponentIn
  · exact mem_connectedComponentIn hpF
  · intro q hq
    have h3 := (hWF hq).1
    induction q using OnePoint.rec with
    | infty => exact N17_2Chart.pole_mem
    | coe v =>
      have h4 := im_cl (z := ‖m‖ * v) h3
      rw [im_ofReal_mul] at h4
      exact mem_cl (nonneg_of_mul_nonneg_right h4 hl)
  · refine ⟨(‖m‖ : ℂ)⁻¹ * (ℓ .right : ℝ), ?_⟩
    show pt (‖m‖ * ((‖m‖ : ℂ)⁻¹ * (ℓ .right : ℝ))) ∈ Wset d O5
    rw [mul_inv_cancel_left₀ hlc]
    refine hrW _ (realPt_cl _) (realPt_not_half _) ?_
    rintro ⟨x, hx, e⟩
    exact hx.2.ne (ofReal_injective (OnePoint.coe_injective e))
  · intro v hv w hw
    have h3 := hTW (‖m‖ * v) (‖m‖ * w) hv hw
    rw [← mul_sub, norm_mul, norm_real, norm_norm, mul_comm (relC E₁)] at h3
    exact le_of_mul_le_mul_left h3 hl
  · obtain ⟨Y', g1, g2, g3, g4, g5⟩ := F.joinB
    refine rel_height hzp h2 hb g1 g2 g3 (fun p hp => h2B _ (g5 ⟨p, hp, rfl⟩)) F.im g4 (mul_pos (relC_pos _) hl) fun x hx => ?_
    refine h2O _ (F.line _ ?_)
    by_contra k
    have h3 := hTW z x hzT (hrW _ (realPt_cl x) (realPt_not_half x) k)
    rw [norm_sub_rev] at h3
    exact absurd hx (not_lt.2 h3)

end IGBlueprint.Lib.N11_4Rga
