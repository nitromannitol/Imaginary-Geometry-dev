import IGBlueprint.Lib.N63_7FinInv
import IGBlueprint.Lib.N49_2FinSml
import IGBlueprint.Lib.N57_2FinAer

/-!
# Node 63.7: the charts of the early cuts

`adm_ev`: the past of an early cut is away from each half-disk. `base_ev`: then the inverse chart takes the diameter to the side `s` of zero, and the
angle of its derivative vanishes there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N49_2Fin (FineR ix lvl ul smallStep)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (neg_inv_mem neg_inv_inv arg_neg_inv ul_arg)

variable {s : Side} {v : ℂ} {r : Radial} {T : ℕ → ℝ≥0}

theorem ball_closed (ρ : ℝ) : IsClosed (pt '' closedBall (0:ℂ) ρ) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem far_nhds (ρ : ℝ) : (pt '' closedBall (0:ℂ) ρ)ᶜ ∈ 𝓝 pole :=
  (ball_closed ρ).isOpen_compl.mem_nhds fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem far_nhds' (ρ : ℝ) : {x | exchange x ∉ pt '' closedBall (0:ℂ) ρ} ∈ 𝓝 (pt 0) :=
  N17_2Rev.continuous_exchange.continuousAt.preimage_mem_nhds (by rw [N33_1Fin.exchange_zero]; exact far_nhds ρ)

/-- **The past of an early cut is far away.** -/
theorem adm_ev (hv : v ∈ H) (h : FineR s v r) (hA : AllGen r.W) (hT : Tendsto T atTop (𝓝 0)) (hs : ∀ᶠ n in atTop, (⟨v, r, ix s, T n⟩ : OneCut).separated)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, Adm ⟨v, r, ix s, T n⟩ ρ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  have h1 := (smallStep s v r hv h T hT).1 _ (far_nhds' ρ)
  have h2 : ∀ᶠ n in atTop, (⟨v, r, ix s, T n⟩ : OneCut).f pole ∈ {x | exchange x ∉ pt '' closedBall (0:ℂ) ρ} := by
    have h3 := ((smallStep s v r hv h (fun n => T (n + N)) ((tendsto_add_atTop_iff_nat N).2 hT)).2 fun n => hN _ (Nat.le_add_left _ _)).2
    have h4 := (tendsto_add_atTop_iff_nat (f := fun n => (⟨v, r, ix s, T n⟩ : OneCut).f pole) N).1 h3
    exact h4.eventually (far_nhds' ρ)
  have h3 : ∀ᶠ n in atTop, ∀ t ≤ T n, toOut v (pt (r.tip t)) ∉ pt '' closedBall (0:ℂ) ρ := by
    have c1 : Tendsto (fun t : ℝ≥0 => toOut v (pt (r.tip t))) (𝓝 0) (𝓝 pole) := by
      have c2 : Continuous fun t : ℝ≥0 => toOut v (pt (r.tip t)) :=
        N17_2Rev.continuous_exchange.comp ((N59_2Fin.continuous_diskToHalf v hv).comp (OnePoint.continuous_coe.comp hA.tip0))
      have e : toOut v (pt (r.tip 0)) = pole := by
        have ht0 : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (hA.gen0 0)
        show exchange (diskToHalf v (pt (r.tip 0))) = _
        rw [ht0, h.start, N49_2Fin.dth_start hv, N33_1Fin.exchange_zero]
      rw [← e]; exact c2.tendsto 0
    have c3 := c1.eventually (far_nhds ρ)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 c3
    filter_upwards [hT.eventually (gt_mem_nhds (show (0:ℝ≥0) < ⟨δ, hδ.le⟩ from hδ))] with n hn t ht
    refine hb ?_
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 ht) hn
  filter_upwards [hs, h1, h2, h3] with n a1 a2 a3 a4
  have hin : ∀ {z : ℂ}, ‖z‖ < ρ → pt z ∈ pt '' closedBall (0:ℂ) ρ := fun hz => ⟨_, mem_closedBall_zero_iff.2 hz.le, rfl⟩
  refine ⟨hρ, h.cu hv a1, hA, h.start, fun z hz hr => ?_, fun z hr => ?_, fun z hr e => ?_⟩
  · by_contra hn
    have := a2 ⟨N17_2Raw.mapsTo_exchange_half ⟨z, hz, rfl⟩, hn⟩
    exact this (by rw [N3_2.exchange_exchange]; exact hin hr)
  · rintro ⟨t, ht, e⟩
    exact a4 t ht (e ▸ hin hr)
  · refine a3 ?_
    have : exchange ((⟨v, r, ix s, T n⟩ : OneCut).f pole) = pt z := by
      rw [← e]; show _ = exchange (OneCut.f _ (exchange (pt 0))); rw [N33_1Fin.exchange_zero]
    rw [this]; exact hin hr

/-- What is used of the chart of an early cut. -/
structure Chd (s : Side) (c : OneCut) (ρ : ℝ) : Prop extends Adm c ρ where
  side : ∀ x ∈ hd0 ρ, x.im = 0 → 0 < s.sign * (Gi c x).re
  arg0 : ∀ x ∈ hd0 ρ, x.im = 0 → Tendsto (fun z => -ta c (Gi c z)) (𝓝[halfDisk ρ] x) (𝓝 0)
  centre : Gi c (-(c.u)⁻¹) = -(c.v)⁻¹

/-- **The charts of the early cuts.** -/
theorem base_ev (hv : v ∈ H) (h : FineR s v r) (hA : AllGen r.W) (hT : Tendsto T atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, (⟨v, r, ix s, T n⟩ : OneCut).gap = lvl s n) {ρ : ℝ} (hρ : Kd * ‖v⁻¹‖ < ρ) (hρ' : ‖v⁻¹‖ < ρ / 2) :
    ∀ᶠ n in atTop, Chd s ⟨v, r, ix s, T n⟩ ρ := by
  have hρ0 : 0 < ρ := by linarith [norm_nonneg v⁻¹]
  have hs' : ∀ᶠ n in atTop, (⟨v, r, ix s, T n⟩ : OneCut).separated := hs.mono fun n hn => by
    unfold OneCut.separated; rw [hn]; exact N49_2Fin.lvl_mem s n
  have hW : ∀ᶠ n in atTop, |r.W (T n) - r.W 0| < 1 := by
    have := ((h.cW.tendsto 0).comp hT).eventually (Metric.ball_mem_nhds _ one_pos)
    exact this.mono fun n hn => by rwa [Real.dist_eq] at hn
  filter_upwards [hs, hs', adm_ev hv h hA hT hs' hρ0, hW, eventually_ge_atTop 2] with n a0 a1 a2 a3 a4
  set c : OneCut := ⟨v, r, ix s, T n⟩ with hcd
  have hp : -(v)⁻¹ ∈ halfDisk ρ := ⟨neg_inv_mem hv, mem_ball_zero_iff.2 (by rw [norm_neg]; linarith)⟩
  have hvm := neg_inv_mem a2.cu.v_mem
  have hcen : Gi c (-(c.u)⁻¹) = -(c.v)⁻¹ := by
    have h1 := a2.Gi_uniq (mem_half hp) (subset_closure (show pt (-(c.v)⁻¹) ∈ half from ⟨_, hvm, rfl⟩)) (by rw [Fo_pt a2.cu hvm, fo_centre a2.cu])
    exact (OnePoint.coe_injective h1).symm
  have ev : c.v = ul s n := by unfold OneCut.v ul; rw [a0]
  have harg : (Gi c (-v⁻¹)).arg = lvl s n / 2 := by
    show (Gi c (-(c.u)⁻¹)).arg = _
    rw [hcen, ev, arg_neg_inv (N49_2Fin.ul_mem s n)]
    linarith [ul_arg s n]
  have hta : |(fun z => -ta c (Gi c z)) (-v⁻¹)| < 1 := by
    show |-ta c (Gi c (-(c.u)⁻¹))| < 1
    rw [hcen, ta_centre a2.cu, abs_neg]
    show |r.W (T n) - 2 * v.arg| < 1
    rw [← h.start]; exact a3
  have hsm : ((n:ℝ)+1)⁻¹ ≤ 1/3 := by
    rw [inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (2:ℝ) ≤ n := by exact_mod_cast a4
    linarith
  have hsm' : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  refine ⟨a2, fun x hx hx0 => ?_, fun x hx hx0 => ?_, hcen⟩
  · obtain ⟨h1, h2⟩ := a2.hch.sign_base hp (by rwa [norm_neg]) (by rwa [norm_neg]) hx hx0
    rw [harg] at h1 h2
    cases s
    · have := h2 (by show _ < (2*π - ((n:ℝ)+1)⁻¹)/2; linarith)
      show 0 < (-1:ℝ) * _; linarith
    · have := h1 (by show ((n:ℝ)+1)⁻¹/2 < 1; linarith)
      show 0 < (1:ℝ) * _; linarith
  · exact a2.hch.arg_base a2.Gi_lift hp (by rwa [norm_neg]) (by rwa [norm_neg]) hta hx hx0

end IGBlueprint.Lib.N63_7Fin
