import IGBlueprint.Lib.N47_2FinLawUni

/-!
# Node 47.2, step `LawStep`: the secants of the map of a hull up to the boundary

`Wide G l L`: the lift `L` of the secants of the map `G` for all pairs of points of the closed half-plane with different images, with the
values `l` on the diagonal, and with limit zero at infinity. `exists_wide`: a map which is near the identity at infinity has one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

/-- The pairs of points with different images. -/
def Dif (G : ℂ → ℂ) : Set (ℂ × ℂ) := {p | (p.1 ∈ closure H ∧ p.2 ∈ closure H) ∧ p.1 ≠ p.2 ∧ G p.1 ≠ G p.2}

structure Wide (G : ℂ → ℂ) (l : ℂ → ℝ) (L : ℂ → ℂ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry L) (Dif G)
  arg : ∀ z w, (z, w) ∈ Dif G → ArgOf (L z w) ((G w - G z) / (w - z)) ∧ L z w = L w z
  diag : ∀ z ∈ H, Tendsto (fun w => L z w) (𝓝[≠] z) (𝓝 (l z))
  far : ∀ z ∈ closure H, Tendsto (fun w => L z w) (cobounded ℂ ⊓ 𝓟 (closure H)) (𝓝 0)

variable {G : ℂ → ℂ} {l : ℂ → ℝ} {S : ℂ × ℂ → ℝ}

/-- The part of the closed half-plane far away is connected. -/
theorem outer_conn {M : ℝ} (hM : 0 ≤ M) : IsPreconnected {w : ℂ | w ∈ closure H ∧ M < ‖w‖} := by
  have h1 : {w : ℂ | w ∈ closure H ∧ M < ‖w‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi M ×ˢ Icc 0 π) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖w‖, w.arg), ⟨h2, Complex.arg_nonneg_iff.2 (cl_iff.1 h1), Complex.arg_le_pi _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 : 0 ≤ r := hM.trans (le_of_lt hr)
      refine ⟨cl_iff.2 ?_, ?_⟩
      · show 0 ≤ ((r : ℂ) * Complex.exp (θ * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_nonneg hr0 (Real.sin_nonneg_of_mem_Icc hθ)
      · show M < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact hr
  rw [h1]
  exact ((convex_Ioi M).isPreconnected.prod (convex_Icc _ _).isPreconnected).image _ (by fun_prop)

theorem Far.near_cl (h : Far G l) (hc : ContinuousOn G (closure H)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closure H, ‖G z - z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.near
  refine ⟨C, (norm_nonneg _).trans (hC _ (mem_mulI one_pos)), fun z hz => ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h1 : Tendsto (fun w => ‖G w - w‖) (𝓝[H] z) (𝓝 ‖G z - z‖) :=
    (((hc z hz).mono_left (nhdsWithin_mono _ subset_closure)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with w hw using hC w hw)

theorem quot_near {C : ℝ} (hC : ∀ z ∈ closure H, ‖G z - z‖ ≤ C) {z w : ℂ} (hz : z ∈ closure H) (hw : w ∈ closure H) (hzw : z ≠ w) :
    ‖(G w - G z) / (w - z) - 1‖ ≤ 2 * C / ‖w - z‖ := by
  have h0 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have e : (G w - G z) / (w - z) - 1 = ((G w - w) - (G z - z)) / (w - z) := by field_simp; ring
  rw [e, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith [hC w hw, hC z hz])

theorem quot_lim {C : ℝ} (hC : ∀ z ∈ closure H, ‖G z - z‖ ≤ C) {z : ℂ} (hz : z ∈ closure H) :
    Tendsto (fun w => (G w - G z) / (w - z)) (cobounded ℂ ⊓ 𝓟 (closure H)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun w : ℂ => ‖w - z‖) (cobounded ℂ) atTop := tendsto_atTop_mono (fun w => norm_sub_norm_le w z)
    (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_norm_cobounded_atTop)
  refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) ?_ (((tendsto_const_nhds (x := 2 * C)).div_atTop h1).mono_left inf_le_left)
  have h2 : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (closure H), 0 < ‖w - z‖ := (h1.eventually (eventually_gt_atTop 0)).filter_mono inf_le_left
  filter_upwards [h2, mem_inf_of_right (mem_principal_self _)] with w h3 h4
  exact quot_near hC hz h4 fun e => by rw [e, sub_self, norm_zero] at h3; exact lt_irrefl _ h3

/-- **The lift of the secants up to the boundary.** -/
theorem exists_wide (h : Far G l) (hc : ContinuousOn G (closure H)) : ∃ L, Wide G l L := by
  obtain ⟨S, hS⟩ := exists_sec h.hol h.inj h.lift
  set E : Set (ℂ × ℂ) := {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2} with hE
  have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hET : E ⊆ Dif G := fun p hp => ⟨⟨subset_closure hp.1, subset_closure hp.2.1⟩, hp.2.2, fun e => hp.2.2 (h.inj hp.1 hp.2.1 e)⟩
  have hTE : Dif G ⊆ closure E := by
    intro p hp
    have h1 : p ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact hp.1
    rw [_root_.mem_closure_iff] at h1 ⊢
    intro o hoo hpo
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := h1 _ (hoo.inter hopen) ⟨hpo, hp.2.1⟩
    exact ⟨q, hq1, hq3.1, hq3.2, hq2⟩
  have hqc : ContinuousOn (fun p : ℂ × ℂ => (G p.2 - G p.1) / (p.2 - p.1)) (Dif G) :=
    ((hc.comp continuous_snd.continuousOn fun p hp => hp.1.2).sub (hc.comp continuous_fst.continuousOn fun p hp => hp.1.1)).div
      (continuous_snd.sub continuous_fst).continuousOn fun p hp => sub_ne_zero.2 hp.2.1.symm
  have hdc := N29_5Fin.continuousOn_dslope isOpen_H h.hol
  have hd0 : ∀ p ∈ H ×ˢ H, dslope G p.1 p.2 ≠ 0 := fun p hp => (hS.arg p.1 hp.1 p.2 hp.2).1
  obtain ⟨m, hmc, hme, hmS⟩ := N29_5Fin.extend_log (S := E) (T := Dif G)
    (ℓ := fun p => ((Real.log ‖dslope G p.1 p.2‖ : ℝ) : ℂ) + (S p : ℂ) * Complex.I) hET hTE hqc
    (fun p hp => div_ne_zero (sub_ne_zero.2 hp.2.2.symm) (sub_ne_zero.2 hp.2.1.symm))
    (by
      refine ContinuousOn.mono (s := H ×ˢ H) ?_ fun p hp => ⟨hp.1, hp.2.1⟩
      exact (Complex.continuous_ofReal.comp_continuousOn (hdc.norm.log fun p hp => norm_ne_zero_iff.2 (hd0 p hp))).add
        ((Complex.continuous_ofReal.comp_continuousOn hS.cont).mul continuousOn_const))
    (fun p hp => by
      have h1 := hS.arg p.1 hp.1 p.2 hp.2.1
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h1.1)]
      refine h1.2.symm.trans ?_
      rw [dslope_of_ne _ hp.2.2.symm, slope_def_field])
    (by
      intro b hb U hU
      have hU' : U ∩ {p : ℂ × ℂ | p.1 ≠ p.2} ∈ 𝓝 b := inter_mem hU (hopen.mem_nhds hb.2.1)
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
      refine ⟨ball b ε, ball_mem_nhds b hε, hεU.trans inter_subset_left, ?_⟩
      have e : ball b ε ∩ E = ball b ε ∩ H ×ˢ H := by
        ext p
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, (hεU h.1).2⟩⟩
      rw [e]
      exact ((convex_ball b ε).inter (convex_H.prod convex_H)).isPreconnected)
  have hLS : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → (m (z, w)).im = S (z, w) := fun z hz w hw hzw => by
    rw [hmS (show (z, w) ∈ E from ⟨hz, hw, hzw⟩)]; simp
  have hcont : ContinuousOn (Function.uncurry fun z w => (m (z, w)).im) (Dif G) := Complex.continuous_im.comp_continuousOn hmc
  have hsw : MapsTo Prod.swap (Dif G) (Dif G) := fun p hp => ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2.symm⟩
  have hsym : EqOn (Function.uncurry fun z w => (m (z, w)).im) ((Function.uncurry fun z w => (m (z, w)).im) ∘ Prod.swap) (Dif G) := by
    refine EqOn.of_subset_closure (fun p hp => ?_) hcont (hcont.comp continuous_swap.continuousOn hsw) hET hTE
    show (m (p.1, p.2)).im = (m (p.2, p.1)).im
    rw [hLS _ hp.1 _ hp.2.1 hp.2.2, hLS _ hp.2.1 _ hp.1 hp.2.2.symm]
    exact (hS.pair.2 _ hp.1 _ hp.2.1 hp.2.2).2
  have harg : ∀ z w, (z, w) ∈ Dif G → ArgOf ((m (z, w)).im) ((G w - G z) / (w - z)) := fun z w hp => by
    have h1 := hme _ hp
    simp only at h1
    rw [← h1]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  refine ⟨fun z w => (m (z, w)).im, hcont, fun z w hp => ⟨harg z w hp, hsym hp⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousAt (fun w => S (z, w)) z := ContinuousAt.comp (g := S) (f := fun w : ℂ => (z, w))
      ((hS.cont (z, z) ⟨hz, hz⟩).continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)) (by fun_prop)
    have h2 := h1.tendsto
    rw [hS.diag z hz] at h2
    refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz)] with w h3 h4
    exact (hLS z hz w h4 fun e => h3 e.symm).symm
  · obtain ⟨C, hC0, hC⟩ := h.near_cl hc
    set M : ℝ := 2 * C + ‖z‖ + 1 with hM
    set Y : Set ℂ := {w : ℂ | w ∈ closure H ∧ M < ‖w‖} with hY
    have hsep : ∀ w ∈ Y, 2 * C < ‖w - z‖ := fun w hw => by
      have := norm_sub_norm_le w z
      linarith [hw.2]
    have hne : ∀ w ∈ Y, z ≠ w := fun w hw e => by
      have := hsep w hw
      rw [e, sub_self, norm_zero] at this; linarith
    have hre : ∀ w ∈ Y, 0 < ((G w - G z) / (w - z)).re := fun w hw => by
      have h1 := (quot_near hC hz hw.1 (hne w hw)).trans_lt ((div_lt_one (lt_of_le_of_lt (by positivity) (hsep w hw))).2 (hsep w hw))
      have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith
    have hYT : ∀ w ∈ Y, (z, w) ∈ Dif G := fun w hw => ⟨⟨hz, hw.1⟩, hne w hw, fun e => by
      have := hre w hw
      rw [show G w = G z from e.symm, sub_self, zero_div] at this
      simp at this⟩
    have hprc : ContinuousOn (fun w : ℂ => (z, w)) Y := (continuous_const.prodMk continuous_id).continuousOn
    obtain ⟨R, h1, h2⟩ := ((h.small hS).and (eventually_gt_atTop M)).exists
    have hR0 : 0 < R := lt_trans (by positivity) h2
    have hRY : (R : ℂ) * Complex.I ∈ Y := ⟨subset_closure (mem_mulI hR0), by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact h2⟩
    have hbase : |(m (z, (R : ℂ) * Complex.I)).im| ≤ π / 2 := by
      have := mem_closure_iff_nhdsWithin_neBot.1 hz
      have h3 : Tendsto (fun v => (m (v, (R : ℂ) * Complex.I)).im) (𝓝[H \ {(R : ℂ) * Complex.I}] z) (𝓝 (m (z, (R : ℂ) * Complex.I)).im) := by
        refine Tendsto.comp (g := Function.uncurry fun z w => (m (z, w)).im) (f := fun v : ℂ => (v, (R : ℂ) * Complex.I))
          (hcont _ (hYT _ hRY)).tendsto (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((continuous_id.prodMk continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv using hET ⟨hv.1, mem_mulI hR0, hv.2⟩
      have h4 : (𝓝[H \ {(R : ℂ) * Complex.I}] z).NeBot := by
        have h5 : 𝓝[H \ {(R : ℂ) * Complex.I}] z = 𝓝[H] z := by
          refine nhdsWithin_eq_nhdsWithin (s := {(R : ℂ) * Complex.I}ᶜ) (hne _ hRY) isOpen_compl_singleton ?_
          ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_compl_iff]; tauto
        rw [h5]; infer_instance
      refine le_of_tendsto h3.abs ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      show |(m (v, _)).im| ≤ _
      rw [hLS v hv.1 _ (mem_mulI hR0) hv.2]
      exact (h1 v hv.1).le
    have h3 := near (S := Y) (D := fun w => (m (z, w)).im) (q := fun w => (G w - G z) / (w - z)) (x₀ := (R : ℂ) * Complex.I)
      (outer_conn (by positivity)) (hcont.comp hprc hYT) (hqc.comp hprc hYT) (fun w hw => harg z w (hYT w hw)) hre hRY
      (hbase.trans_lt (by linarith [Real.pi_pos]))
    have h4 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp (quot_lim hC hz)
    rw [Complex.arg_one] at h4
    refine h4.congr' ?_
    have h5 : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (closure H), M < ‖w‖ :=
      (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop M)).filter_mono inf_le_left
    filter_upwards [h5, mem_inf_of_right (mem_principal_self _)] with w h6 h7
    exact (h3 w ⟨h7, h6⟩).symm

end IGBlueprint.Lib.N47_2FinLaw
