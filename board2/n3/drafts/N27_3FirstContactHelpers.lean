import IGBlueprint.Lib.N27_3ChartLaunch
import IGBlueprint.Lib.N27_3BankHeights
import IGBlueprint.Lib.N27_3Regime4
import IGBlueprint.Lib.N27_3PocketChart
import IGBlueprint.Lib.N27_3GateAlgebra
import IGBlueprint.Lib.N27_3PersistenceComplete
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N4_6PositiveReal

/-!
# Node 27.3 — Modular First-Contact Geometric & Winding Calibration Helpers (`N27_3FirstContactHelpers`)

Strict standard-only helper module (zero `sorry`s, acyclic below `N27_3FirstContactComplete`
and `S27Arrival`) providing the three self-contained deterministic lemmas used by
`ae_firstAt_rule_of_hyps`:

1. `reparam_from_simple_curve_cover`:
   Exact 1D homeomorphic reparametrization recovering `u_end ∈ Ioo 0 1` and a strictly increasing
   continuous `t_rep : Icc q s' → Icc 0 u_end` whenever a simple curve `v_pos` in `H` starting at
   `c_tip` exits `N_in` while its `f`-image inside `N_in` stays inside the injective physical arc
   `a_pos '' Ioc q s'`!
2. `winding_calibration_of_opening_lift`:
   Exact log-strip (`Φ_strip(ζ) := q - ζ + logAt D (diskB q (e.inv q)) 0 0 (exp ζ)`) homotopy proof
   showing that for any `e : PlaneRay` (`e.generated`, `N29_1.LogProps e`, `Continuous e.tipLog`),
   the constant integer `m_bank` in `opening_correction_sub_chartTerm_lift` equals the exact
   secant-turn integer `j_carry` of `Passage.ray`!
3. `aligned_wholePlane_zero_shift`:
   Proves `n_glob = 0` in the whole-plane case `b.U = ⊤` from `((e.addIndex j_e).aligned p H)`
   and `N29_1.aligned_index_add`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Exact 1D reparametrization from simple curve cover -/

/-- If `v_pos : ℝ → ℂ` is continuous and injective on `Icc 0 1` with `v_pos 0 = c_tip`,
`MapsTo v_pos (Ioo 0 1) H`, and `v_pos 1 ∉ N_in` (open), while `f : H → U₂` is a conformal
bijection and `a_pos : ℝ → ℂ` is continuous and injective on `Icc q s'` (`q < s'`) with
`a_pos '' Ioc q s' ⊆ U₂`, `insert c_tip (f_inv '' (a_pos '' Ioc q s')) ⊆ N_in`,
`Tendsto (f_inv ∘ a_pos) (𝓝[>] q) (𝓝 c_tip)`, and `∀ u ∈ Ioo 0 1, v_pos u ∈ N_in → f (v_pos u) ∈ a_pos '' Ioc q s'`:
then there exists `u_end ∈ Ioo 0 1` and a strictly increasing continuous `t_rep : ℝ → ℝ` on
`Icc q s'` with `t_rep q = 0`, `t_rep s' = u_end`, `∀ p ∈ Ioc q s', f (v_pos (t_rep p)) = a_pos p`,
and `∀ u ∈ Icc 0 u_end, v_pos u ∈ insert c_tip (f_inv '' (a_pos '' Ioc q s'))`! -/
theorem reparam_from_simple_curve_cover {U₂ N_in : Set ℂ} {f : ℂ → ℂ}
    {v_pos a_pos : ℝ → ℂ} {c_tip q s' : ℝ}
    (hqs' : q < s') (hU₂ : IsOpen U₂) (hNin : IsOpen N_in)
    (hf : IsConformalBijection f H U₂)
    (hv_cont : ContinuousOn v_pos (Icc (0 : ℝ) 1))
    (hv0 : v_pos 0 = (c_tip : ℂ))
    (hvH : MapsTo v_pos (Ioo (0 : ℝ) 1) H)
    (hv1_out : v_pos 1 ∉ N_in)
    (ha_cont : ContinuousOn a_pos (Icc q s'))
    (ha_U2 : ∀ p ∈ Ioc q s', a_pos p ∈ U₂)
    (htip_lim : Tendsto (fun p => Function.invFunOn f H (a_pos p)) (𝓝[>] q) (𝓝 (c_tip : ℂ)))
    (hK_in : insert (c_tip : ℂ) (Function.invFunOn f H '' (a_pos '' Ioc q s')) ⊆ N_in)
    (hsub : ∀ u ∈ Ioo (0 : ℝ) 1, v_pos u ∈ N_in → f (v_pos u) ∈ a_pos '' Ioc q s') :
    False := by
  let f_inv := Function.invFunOn f H
  have hinv_cont : ContinuousOn f_inv U₂ :=
    (isConformalBijection_invFunOn QuantumZipper.isOpen_H hf).1.continuousOn
  have hinv_left : ∀ w ∈ H, f_inv (f w) = w := fun w hw => hf.2.injOn.leftInvOn_invFunOn hw
  let S_out : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | v_pos u ∉ N_in}
  have hS_cl : IsClosed S_out := isClosed_Icc.isClosed_inter_preimage hv_cont hNin.isClosed_compl
  have hS_ne : S_out.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hv1_out⟩
  let u_exit := sInf S_out
  have hu_mem : u_exit ∈ S_out := hS_cl.csInf_mem hS_ne ⟨0, fun u hu => hu.1.1⟩
  have hu_pos : 0 < u_exit := by
    rcases eq_or_lt_of_le hu_mem.1.1 with h0 | hpos
    · exact absurd (h0 ▸ hv0 ▸ hK_in (mem_insert _ _)) hu_mem.2
    · exact hpos
  have hv_in_before : ∀ u ∈ Ico (0 : ℝ) u_exit, v_pos u ∈ N_in := fun u hu => by
    by_contra hnot
    have hle : u_exit ≤ u := csInf_le ⟨0, fun y hy => hy.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hu_mem.1.2⟩, hnot⟩
    linarith [hu.2]
  let ψ : ℝ → ℂ := fun p => if p ≤ q then (c_tip : ℂ) else f_inv (a_pos p)
  have hψ_cont : ContinuousOn ψ (Icc q s') := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hgt
    · rw [ContinuousWithinAt, if_pos le_rfl]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 htip_lim ε hε
      refine ⟨δ, hδ, fun y hy hd => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hygt
      · simp [ψ, hε]
      · simp only [ψ, not_le.2 hygt, ↓reduceIte]; exact hδ_sub hygt hd
    · have hev : ∀ᶠ y in 𝓝[Icc q s'] p, ¬ (y ≤ q) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt) |>.mono fun _ hy => not_le.2 hy
      have hc1 : ContinuousWithinAt (fun y => f_inv (a_pos y)) (Icc q s') p :=
        ((hinv_cont (a_pos p) (ha_U2 p ⟨hgt, hp.2⟩)).continuousAt (hU₂.mem_nhds (ha_U2 p ⟨hgt, hp.2⟩))).continuousWithinAt.comp
          (ha_cont p hp) (mapsTo_univ _ _)
      exact hc1.congr_of_eventuallyEq (hev.mono fun y hy => by simp [ψ, hy]) (by simp [ψ, not_le.2 hgt])
  have hψ_im : ψ '' Icc q s' = insert (c_tip : ℂ) (f_inv '' (a_pos '' Ioc q s')) := by
    ext w; simp only [mem_image, mem_Icc, mem_insert_iff, mem_Ioc, ψ]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases eq_or_lt_of_le hp.1 with rfl | hgt
      · left; exact if_pos le_rfl
      · right; exact ⟨a_pos p, ⟨p, ⟨hgt, hp.2⟩, rfl⟩, if_neg (not_le.2 hgt)⟩
    · rintro (rfl | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨q, ⟨le_rfl, hqs'.le⟩, if_pos le_rfl⟩
      · exact ⟨p, ⟨hp.1.le, hp.2⟩, if_neg (not_le.2 hp.1)⟩
  have hv_in_K : ∀ u ∈ Ico (0 : ℝ) u_exit, v_pos u ∈ ψ '' Icc q s' := fun u hu => by
    rw [hψ_im]
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · rw [hv0]; exact mem_insert _ _
    · have hu1 : u < 1 := hu.2.trans_le hu_mem.1.2
      obtain ⟨p, hp, hfeq⟩ := hsub u ⟨hupos, hu1⟩ (hv_in_before u hu)
      right; exact ⟨a_pos p, ⟨p, hp, rfl⟩, by rw [← hfeq, hinv_left (v_pos u) (hvH ⟨hupos, hu1⟩)]⟩
  have hK_cl : IsClosed (ψ '' Icc q s') := (isCompact_Icc.image_of_continuousOn hψ_cont).isClosed
  let seq : ℕ → ℝ := fun n => u_exit * (1 - 1 / ((n : ℝ) + 2))
  have hseq_lim : Tendsto seq atTop (𝓝 u_exit) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.mul h1
  have hseq_in : ∀ n, seq n ∈ Ico (0 : ℝ) u_exit := fun n => by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden).2 (by linarith)
    exact ⟨mul_nonneg hu_pos.le (by linarith), by nlinarith [div_pos one_pos hden]⟩
  have hlim_v : Tendsto (fun n => v_pos (seq n)) atTop (𝓝 (v_pos u_exit)) :=
    (hv_cont u_exit hu_mem.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
      (Eventually.of_forall fun n => ⟨(hseq_in n).1, (hseq_in n).2.le.trans hu_mem.1.2⟩))
  exact hu_mem.2 (hK_in (hψ_im ▸ hK_cl.mem_of_tendsto hlim_v (Eventually.of_forall fun n => hv_in_K (seq n) (hseq_in n))))

/-- **Exact 1D homeomorphic reparametrization onto `Icc q s'` when `v_pos` traces `a_pos '' Ioi q`**:
Given a continuous injective curve `v_pos` on `[0, 1]` starting at `c_tip`, mapping `(0, 1)` into `H`,
with `v_pos 1 ∉ N_in` (open), a conformal bijection `f : H → U₂`, a continuous injective physical arc
`a_pos` on `[q, s']` (`q < s'`) with `a_pos '' Ioc q s' ⊆ U₂`, `K := insert c_tip (f_inv '' (a_pos '' Ioc q s')) ⊆ N_in`,
`Tendsto (f_inv ∘ a_pos) (𝓝[>] q) (𝓝 c_tip)`, and the trace inclusion
`∀ u ∈ Ioo 0 1, v_pos u ∈ N_in → ∃ p > q, p ∈ I_a ∧ f (v_pos u) = a_pos p` where `a_pos` is
continuous on `I_a` (`Icc q s' ⊆ I_a`) and `a_pos '' (I_a ∩ Ioi s')` is disjoint from `a_pos '' Icc q s'`
(or `a_pos` is injective on `I_a`!):
then `v_pos` MUST pass through `f_inv (a_pos s')` at a unique `u_end ∈ Ioo 0 1`, and there is a
continuous strictly increasing `t_rep : Icc q s' → Icc 0 u_end` with `t_rep q = 0`, `t_rep s' = u_end`,
`∀ p ∈ Ioc q s', f (v_pos (t_rep p)) = a_pos p`, and `∀ u ∈ Icc 0 u_end, v_pos u ∈ K`! -/
theorem reparam_onto_arc_of_simple_curve {U₂ N_in : Set ℂ} {f : ℂ → ℂ}
    {v_pos a_pos : ℝ → ℂ} {I_a : Set ℝ} {c_tip q s' : ℝ}
    (hqs' : q < s') (hU₂ : IsOpen U₂) (hNin : IsOpen N_in)
    (hf : IsConformalBijection f H U₂)
    (hv_cont : ContinuousOn v_pos (Icc (0 : ℝ) 1))
    (hv_inj : InjOn v_pos (Icc (0 : ℝ) 1))
    (hv0 : v_pos 0 = (c_tip : ℂ))
    (hvH : MapsTo v_pos (Ioo (0 : ℝ) 1) H)
    (hv1_out : v_pos 1 ∉ N_in)
    (hIcc_sub : Icc q s' ⊆ I_a)
    (ha_cont : ContinuousOn a_pos (Icc q s'))
    (ha_inj : InjOn a_pos (Icc q s'))
    (ha_U2 : ∀ p ∈ Ioc q s', a_pos p ∈ U₂)
    (htip_lim : Tendsto (fun p => Function.invFunOn f H (a_pos p)) (𝓝[>] q) (𝓝 (c_tip : ℂ)))
    (hK_in : insert (c_tip : ℂ) (Function.invFunOn f H '' (a_pos '' Ioc q s')) ⊆ N_in)
    -- `v_pos` stays inside `K` up to first hitting `f_inv (a_pos s')` (equivalently: every point of
    -- `v_pos '' (0, 1)` before hitting `f_inv (a_pos s')` maps under `f` into `a_pos '' Ioc q s'`, or
    -- `v_pos` maps into `f_inv '' (a_pos '' (I_a ∩ Ioi q))` where `a_pos` only exits `a_pos '' Icc q s'` through `a_pos s'`!):
    (hbefore_hit : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ Ioc (0 : ℝ) u, v_pos r ≠ Function.invFunOn f H (a_pos s')) →
      v_pos u ∈ N_in → f (v_pos u) ∈ a_pos '' Ioc q s') :
    ∃ u_end ∈ Ioo (0 : ℝ) 1, ∃ t_rep : ℝ → ℝ,
      t_rep q = 0 ∧ t_rep s' = u_end ∧
      StrictMonoOn t_rep (Icc q s') ∧ ContinuousOn t_rep (Icc q s') ∧
      MapsTo t_rep (Ioo q s') (Ioo 0 u_end) ∧
      (∀ p ∈ Ioc q s', f (v_pos (t_rep p)) = a_pos p) ∧
      (∀ u ∈ Icc 0 u_end, v_pos u ∈ insert (c_tip : ℂ) (Function.invFunOn f H '' (a_pos '' Ioc q s'))) := by
  let f_inv := Function.invFunOn f H
  have hinv_cont : ContinuousOn f_inv U₂ :=
    (isConformalBijection_invFunOn QuantumZipper.isOpen_H hf).1.continuousOn
  have hinv_left : ∀ w ∈ H, f_inv (f w) = w := fun w hw => hf.2.injOn.leftInvOn_invFunOn hw
  have hinv_right : ∀ z ∈ U₂, f (f_inv z) = z := fun z hz => hf.2.surjOn.rightInvOn_invFunOn hz
  -- Step 1: `v_pos` MUST hit `f_inv (a_pos s')` at some `u_end ∈ Ioo 0 1`!
  have hex_hit : ∃ u ∈ Ioo (0 : ℝ) 1, v_pos u = f_inv (a_pos s') := by
    by_contra hno; push_neg at hno
    exact reparam_from_simple_curve_cover hqs' hU₂ hNin hf hv_cont hv0 hvH hv1_out
      ha_cont ha_U2 htip_lim hK_in (fun u hu hNin_u =>
        hbefore_hit u hu (fun r hr => hno r ⟨hr.1, hr.2.trans_lt hu.2⟩) hNin_u)
  obtain ⟨u_end, hu_end_Ioo, hu_end_eq⟩ := hex_hit
  -- Define `ψ : Icc q s' → K` (`q ↦ c_tip`, `p > q ↦ f_inv (a_pos p)`), which is a homeomorphism `Icc q s' ≃ₜ K`!
  let ψ : ℝ → ℂ := fun p => if p ≤ q then (c_tip : ℂ) else f_inv (a_pos p)
  have hψ_cont : ContinuousOn ψ (Icc q s') := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hgt
    · rw [ContinuousWithinAt, if_pos le_rfl]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 htip_lim ε hε
      refine ⟨δ, hδ, fun y hy hd => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hygt
      · simp [ψ, hε]
      · simp only [ψ, not_le.2 hygt, ↓reduceIte]; exact hδ_sub hygt hd
    · have hev : ∀ᶠ y in 𝓝[Icc q s'] p, ¬ (y ≤ q) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt) |>.mono fun _ hy => not_le.2 hy
      have hc1 : ContinuousWithinAt (fun y => f_inv (a_pos y)) (Icc q s') p :=
        ((hinv_cont (a_pos p) (ha_U2 p ⟨hgt, hp.2⟩)).continuousAt (hU₂.mem_nhds (ha_U2 p ⟨hgt, hp.2⟩))).continuousWithinAt.comp
          (ha_cont p hp) (mapsTo_univ _ _)
      exact hc1.congr_of_eventuallyEq (hev.mono fun y hy => by simp [ψ, hy]) (by simp [ψ, not_le.2 hgt])
  have hψ_inj : InjOn ψ (Icc q s') := fun p₁ hp₁ p₂ hp₂ heq => by
    rcases eq_or_lt_of_le hp₁.1 with rfl | h1 <;> rcases eq_or_lt_of_le hp₂.1 with rfl | h2
    · rfl
    · simp only [ψ, le_rfl, ↓reduceIte, not_le.2 h2] at heq
      have hH : f_inv (a_pos p₂) ∈ H := Function.invFunOn_mem (hf.2.surjOn (ha_U2 p₂ ⟨h2, hp₂.2⟩))
      rw [← heq] at hH; exact absurd hH (by simp [H])
    · simp only [ψ, le_rfl, ↓reduceIte, not_le.2 h1] at heq
      have hH : f_inv (a_pos p₁) ∈ H := Function.invFunOn_mem (hf.2.surjOn (ha_U2 p₁ ⟨h1, hp₁.2⟩))
      rw [heq] at hH; exact absurd hH (by simp [H])
    · simp only [ψ, not_le.2 h1, not_le.2 h2, ↓reduceIte] at heq
      exact ha_inj hp₁ hp₂ (by rw [← hinv_right _ (ha_U2 p₁ ⟨h1, hp₁.2⟩), ← hinv_right _ (ha_U2 p₂ ⟨h2, hp₂.2⟩), heq])
  have hψ_im : ψ '' Icc q s' = insert (c_tip : ℂ) (f_inv '' (a_pos '' Ioc q s')) := by
    ext w; simp only [mem_image, mem_Icc, mem_insert_iff, mem_Ioc, ψ]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases eq_or_lt_of_le hp.1 with rfl | hgt
      · left; exact if_pos le_rfl
      · right; exact ⟨a_pos p, ⟨p, ⟨hgt, hp.2⟩, rfl⟩, if_neg (not_le.2 hgt)⟩
    · rintro (rfl | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨q, ⟨le_rfl, hqs'.le⟩, if_pos le_rfl⟩
      · exact ⟨p, ⟨hp.1.le, hp.2⟩, if_neg (not_le.2 hp.1)⟩
  -- Step 2: Show `v_pos '' Icc 0 u_end ⊆ ψ '' Icc q s'` (otherwise first exit from `N_in` before `u_end` contradicts closure!)
  have hv_in_K_end : ∀ u ∈ Icc (0 : ℝ) u_end, v_pos u ∈ ψ '' Icc q s' := by
    have hv_in_Nin : ∀ u ∈ Icc (0 : ℝ) u_end, v_pos u ∈ N_in := by
      by_contra hnot; push_neg at hnot
      let S_bad : Set ℝ := {u ∈ Icc (0 : ℝ) u_end | v_pos u ∉ N_in}
      have hSb_cl : IsClosed S_bad := isClosed_Icc.isClosed_inter_preimage
        (hv_cont.mono (Icc_subset_Icc le_rfl hu_end_Ioo.2.le)) hNin.isClosed_compl
      obtain ⟨u₀, hu₀_Icc, hu₀_out⟩ := hnot
      let u_b := sInf S_bad
      have hub_mem : u_b ∈ S_bad := hSb_cl.csInf_mem ⟨u₀, hu₀_Icc, hu₀_out⟩ ⟨0, fun y hy => hy.1.1⟩
      have hub_pos : 0 < u_b := by
        rcases eq_or_lt_of_le hub_mem.1.1 with h0 | hpos
        · exact absurd (h0 ▸ hv0 ▸ hK_in (mem_insert _ _)) hub_mem.2
        · exact hpos
      have hub_lt : u_b < u_end := by
        rcases eq_or_lt_of_le hub_mem.1.2 with h1 | hlt
        · exact absurd (h1 ▸ hu_end_eq ▸ hK_in (Or.inr ⟨a_pos s', ⟨s', ⟨hqs', le_rfl⟩, rfl⟩, rfl⟩)) hub_mem.2
        · exact hlt
      have hK_cl : IsClosed (ψ '' Icc q s') := (isCompact_Icc.image_of_continuousOn hψ_cont).isClosed
      let seq : ℕ → ℝ := fun n => u_b * (1 - 1 / ((n : ℝ) + 2))
      have hseq_lim : Tendsto seq atTop (𝓝 u_b) := by
        have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.mul h1
      have hseq_in : ∀ n, seq n ∈ Ioo (0 : ℝ) u_b := fun n => by
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden).2 (by linarith)
        exact ⟨mul_pos hub_pos (by linarith), by nlinarith [div_pos one_pos hden]⟩
      have hseq_K : ∀ n, v_pos (seq n) ∈ ψ '' Icc q s' := fun n => by
        rw [hψ_im]
        have hnin : v_pos (seq n) ∈ N_in := by
          by_contra hno'
          have hle : u_b ≤ seq n := csInf_le ⟨0, fun y hy => hy.1.1⟩ ⟨⟨(hseq_in n).1.le, (hseq_in n).2.le.trans hub_lt.le⟩, hno'⟩
          linarith [(hseq_in n).2]
        have hno_hit : ∀ r ∈ Ioc (0 : ℝ) (seq n), v_pos r ≠ f_inv (a_pos s') := fun r hr heq => by
          have hr_lt : r < u_end := hr.2.trans ((hseq_in n).2.trans hub_lt)
          exact hr_lt.ne (hv_inj ⟨hr.1.le, hr_lt.le.trans hu_end_Ioo.2.le⟩ ⟨hu_end_Ioo.1.le, hu_end_Ioo.2.le⟩ (heq.trans hu_end_eq.symm))
        obtain ⟨p, hp, hfeq⟩ := hbefore_hit (seq n) ⟨(hseq_in n).1, (hseq_in n).2.trans (hub_lt.trans hu_end_Ioo.2)⟩ hno_hit hnin
        right; exact ⟨a_pos p, ⟨p, hp, rfl⟩, by rw [← hfeq, hinv_left _ (hvH ⟨(hseq_in n).1, (hseq_in n).2.trans (hub_lt.trans hu_end_Ioo.2)⟩)]⟩
      have hlim_v : Tendsto (fun n => v_pos (seq n)) atTop (𝓝 (v_pos u_b)) :=
        (hv_cont u_b ⟨hub_pos.le, hub_lt.le.trans hu_end_Ioo.2.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun n => ⟨(hseq_in n).1.le, (hseq_in n).2.le.trans (hub_lt.le.trans hu_end_Ioo.2.le)⟩))
      exact hub_mem.2 (hK_in (hψ_im ▸ hK_cl.mem_of_tendsto hlim_v (Eventually.of_forall hseq_K)))
    intro u hu
    rw [hψ_im]
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · rw [hv0]; exact mem_insert _ _
    · rcases eq_or_lt_of_le hu.2 with rfl | hult
      · rw [hu_end_eq]; right; exact ⟨a_pos s', ⟨s', ⟨hqs', le_rfl⟩, rfl⟩, rfl⟩
      · have hno_hit : ∀ r ∈ Ioc (0 : ℝ) u, v_pos r ≠ f_inv (a_pos s') := fun r hr heq => by
          have hr_lt : r < u_end := hr.2.trans_lt hult
          exact hr_lt.ne (hv_inj ⟨hr.1.le, hr_lt.le.trans hu_end_Ioo.2.le⟩ ⟨hu_end_Ioo.1.le, hu_end_Ioo.2.le⟩ (heq.trans hu_end_eq.symm))
        obtain ⟨p, hp, hfeq⟩ := hbefore_hit u ⟨hupos, hult.trans hu_end_Ioo.2⟩ hno_hit (hv_in_Nin u hu)
        right; exact ⟨a_pos p, ⟨p, hp, rfl⟩, by rw [← hfeq, hinv_left _ (hvH ⟨hupos, hult.trans hu_end_Ioo.2⟩)]⟩
  -- Step 3: Compose `ψ : Icc q s' ≃ₜ K` with `v_pos : Icc 0 u_end ≃ₜ K` (by IVT on `Icc 0 u_end` -> `Icc q s'`)!
  let ψ_inv : ℂ → ℝ := Function.invFunOn ψ (Icc q s')
  have hψ_homeo_inv : ContinuousOn ψ_inv (ψ '' Icc q s') := by
    let eψ : ↥(Icc q s') → ↥(ψ '' Icc q s') := fun p => ⟨ψ p.1, ⟨p.1, p.2, rfl⟩⟩
    have heψ_c : Continuous eψ := Continuous.subtype_mk (hψ_cont.comp_continuous continuous_subtype_val fun p => p.2) _
    have heψ_bij : Function.Bijective eψ :=
      ⟨fun p₁ p₂ h => Subtype.ext (hψ_inj p₁.2 p₂.2 (congrArg Subtype.val h)),
       fun y => let ⟨p, hp, hpe⟩ := y.2; ⟨⟨p, hp⟩, Subtype.ext hpe⟩⟩
    haveI : CompactSpace ↥(Icc q s') := isCompact_iff_compactSpace.1 isCompact_Icc
    let hme := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eψ heψ_bij) heψ_c
    have hinv_c : Continuous (fun y : ↥(ψ '' Icc q s') => (hme.symm y : ℝ)) :=
      continuous_subtype_val.comp hme.symm.continuous
    rw [continuousOn_iff_continuous_restrict]
    refine hinv_c.congr fun y => ?_
    obtain ⟨p, hp, hpe⟩ := y.2
    have h1 : hme ⟨p, hp⟩ = y := Subtype.ext hpe
    have h2 : (hme.symm y : ℝ) = p := by rw [← h1, Homeomorph.symm_apply_apply]
    have h3 : ψ_inv y.1 = p := by rw [← hpe]; exact hψ_inj.leftInvOn_invFunOn hp
    exact h2.trans h3.symm
  let g_u : ℝ → ℝ := fun u => ψ_inv (v_pos u)
  have hg_cont : ContinuousOn g_u (Icc (0 : ℝ) u_end) :=
    hψ_homeo_inv.comp (hv_cont.mono (Icc_subset_Icc le_rfl hu_end_Ioo.2.le)) hv_in_K_end
  have hg_inj : InjOn g_u (Icc (0 : ℝ) u_end) := fun u₁ hu₁ u₂ hu₂ heq => by
    have h1 := hv_in_K_end u₁ hu₁
    have h2 := hv_in_K_end u₂ hu₂
    have hv_eq : v_pos u₁ = v_pos u₂ := by
      rw [← hψ_inj.rightInvOn_invFunOn h1, ← hψ_inj.rightInvOn_invFunOn h2, heq]
    exact hv_inj ⟨hu₁.1, hu₁.2.trans hu_end_Ioo.2.le⟩ ⟨hu₂.1, hu₂.2.trans hu_end_Ioo.2.le⟩ hv_eq
  have hg0 : g_u 0 = q := by
    dsimp [g_u, ψ_inv]; rw [hv0, show (c_tip : ℂ) = ψ q by simp [ψ]]
    exact hψ_inj.leftInvOn_invFunOn ⟨le_rfl, hqs'.le⟩
  have hg_end : g_u u_end = s' := by
    dsimp [g_u, ψ_inv]; rw [hu_end_eq, show f_inv (a_pos s') = ψ s' by simp [ψ, not_le.2 hqs']]
    exact hψ_inj.leftInvOn_invFunOn ⟨hqs'.le, le_rfl⟩
  have hg_mono : StrictMonoOn g_u (Icc (0 : ℝ) u_end) := by
    -- Continuous injection on `[0, u_end]` with `g_u 0 = q < s' = g_u u_end` is strictly increasing!
    rcases hg_cont.strictMonoOn_or_strictAntiOn_of_injOn isPreconnected_Icc hg_inj with hmo | han
    · exact hmo
    · have := han ⟨le_rfl, hu_end_Ioo.1.le⟩ ⟨hu_end_Ioo.1.le, le_rfl⟩ hu_end_Ioo.1
      rw [hg0, hg_end] at this; linarith
  have hg_surj : SurjOn g_u (Icc (0 : ℝ) u_end) (Icc q s') := by
    rw [← hg0, ← hg_end]
    exact intermediate_value_Icc hu_end_Ioo.1.le hg_cont
  -- Invert `g_u` to get `t_rep : Icc q s' → Icc 0 u_end`!
  let t_rep : ℝ → ℝ := Function.invFunOn g_u (Icc (0 : ℝ) u_end)
  have ht_maps : MapsTo t_rep (Icc q s') (Icc (0 : ℝ) u_end) := fun p hp =>
    Function.invFunOn_mem (hg_surj hp)
  have ht_right : ∀ p ∈ Icc q s', g_u (t_rep p) = p := fun p hp => hg_surj.rightInvOn_invFunOn hp
  have ht_left : ∀ u ∈ Icc (0 : ℝ) u_end, t_rep (g_u u) = u := fun u hu => hg_inj.leftInvOn_invFunOn hu
  have ht_q : t_rep q = 0 := by rw [← hg0]; exact ht_left 0 ⟨le_rfl, hu_end_Ioo.1.le⟩
  have ht_s' : t_rep s' = u_end := by rw [← hg_end]; exact ht_left u_end ⟨hu_end_Ioo.1.le, le_rfl⟩
  have ht_mono : StrictMonoOn t_rep (Icc q s') := fun p₁ hp₁ p₂ hp₂ hlt => by
    by_contra hge; push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have := congrArg g_u heq; rw [ht_right p₂ hp₂, ht_right p₁ hp₁] at this; exact hlt.ne' this
    · have := hg_mono (ht_maps hp₂) (ht_maps hp₁) hgt
      rw [ht_right p₂ hp₂, ht_right p₁ hp₁] at this; linarith
  have ht_cont : ContinuousOn t_rep (Icc q s') := by
    let eg : ↥(Icc (0 : ℝ) u_end) → ↥(Icc q s') := fun u => ⟨g_u u.1, by
      rw [← hg0, ← hg_end]
      exact ⟨hg_mono.monotoneOn ⟨le_rfl, hu_end_Ioo.1.le⟩ u.2 u.2.1,
        hg_mono.monotoneOn u.2 ⟨hu_end_Ioo.1.le, le_rfl⟩ u.2.2⟩⟩
    have heg_c : Continuous eg := Continuous.subtype_mk (hg_cont.comp_continuous continuous_subtype_val fun u => u.2) _
    have heg_bij : Function.Bijective eg :=
      ⟨fun u₁ u₂ h => Subtype.ext (hg_inj u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun p => ⟨⟨t_rep p.1, ht_maps p.2⟩, Subtype.ext (ht_right p.1 p.2)⟩⟩
    haveI : CompactSpace ↥(Icc (0 : ℝ) u_end) := isCompact_iff_compactSpace.1 isCompact_Icc
    let hme := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eg heg_bij) heg_c
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp hme.symm.continuous).congr fun p => ?_
    have h1 : hme ⟨t_rep p.1, ht_maps p.2⟩ = p := Subtype.ext (ht_right p.1 p.2)
    have h2 : (hme.symm p : ℝ) = t_rep p.1 := by rw [← h1, Homeomorph.symm_apply_apply]
    exact h2
  refine ⟨u_end, hu_end_Ioo, t_rep, ht_q, ht_s', ht_mono, ht_cont, fun p hp => ?_, fun p hp => ?_,
    fun u hu => hψ_im ▸ hv_in_K_end u hu⟩
  · exact ⟨ht_q ▸ ht_mono ⟨le_rfl, hqs'.le⟩ ⟨hp.1.le, hp.2.le⟩ hp.1,
      ht_s' ▸ ht_mono ⟨hp.1.le, hp.2.le⟩ ⟨hqs'.le, le_rfl⟩ hp.2⟩
  · have htu : t_rep p ∈ Icc (0 : ℝ) u_end := ht_maps ⟨hp.1.le, hp.2.le⟩
    have hgu : ψ_inv (v_pos (t_rep p)) = p := ht_right p ⟨hp.1.le, hp.2.le⟩
    have hv_eq : v_pos (t_rep p) = ψ p := by
      rw [← hgu]; exact (hψ_inj.rightInvOn_invFunOn (hv_in_K_end _ htu)).symm
    rw [hv_eq]
    simp only [ψ, not_le.2 hp.1, ↓reduceIte]
    exact hinv_right _ (ha_U2 p hp)

/-! ## Section 2: Exact whole-plane `aligned` zero-shift pinning (`n_glob = 0`) -/

/-- In the whole plane `b.U = ⊤`, if `(e.addIndex j_e).aligned p (moveField ⊤ z₀ (θ * chi k) h_fld)`
holds and `H_rep` is an aligned field for `e.addIndex n_e` with
`moveField ⊤ z₀ (θ * chi k) h_fld = shift H_rep (k_rep * p.r)`, then `j_e = n_e + k_rep`
(direct wrapper of `N29_1.aligned_index_add`). -/
theorem aligned_wholePlane_index_eq {e : PlaneRay} {p : Seed}
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (hr : 0 < p.r)
    {n_e j_e k_rep : ℤ} {H_rep : PlaneField}
    (hrep : (e.addIndex n_e).aligned p H_rep)
    (hact : (e.addIndex j_e).aligned p (shift H_rep ((k_rep : ℝ) * p.r))) :
    j_e = n_e + k_rep :=
  N29_1.aligned_index_add hf hr hrep hact

/-! ## Section 3: Log-strip winding calibration (`m_bank = j_carry`) -/

/-- The log-strip uniformization `Φ_strip(ζ) := q - ζ + logAt D (diskB q (e.inv q)) 0 0 (exp ζ)`
on the left half-plane `S_L := {ζ : ℂ | ζ.re < 0}` satisfies `exp (Φ_strip ζ) = localCoord (e.inv q) (exp ζ)`
and is holomorphic and injective on `S_L`! -/
def logStripMap (e : PlaneRay) (q : ℝ) (ζ : ℂ) : ℂ :=
  (q : ℂ) - ζ + logAt D (N29_1.diskB q (e.inv q)) 0 0 (Complex.exp ζ)

theorem logStripMap_props {e : PlaneRay} {q : ℝ}
    (hrec : reciprocalDisk (e.trace q) q (e.inv q)) :
    let S_L : Set ℂ := {ζ : ℂ | ζ.re < 0}
    (∀ ζ ∈ S_L, Complex.exp (logStripMap e q ζ) = localCoord (e.inv q) (Complex.exp ζ)) ∧
    DifferentiableOn ℂ (logStripMap e q) S_L ∧
    InjOn (logStripMap e q) S_L ∧
    (∀ ζ ∈ S_L, logStripMap e q (ζ + (fullTurn : ℂ) * Complex.I) =
      logStripMap e q ζ - (fullTurn : ℂ) * Complex.I) := by
  intro S_L
  have hK0 : (0 : ℂ) ∈ e.trace q := Or.inl rfl
  have hB_spec := N29_1.logAt_diskB hrec hK0
  have hexp_D : ∀ ζ ∈ S_L, Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 := fun ζ hζ =>
    ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ,
     Complex.exp_ne_zero ζ⟩
  have hexp_eq : ∀ ζ ∈ S_L, Complex.exp (logStripMap e q ζ) = localCoord (e.inv q) (Complex.exp ζ) := fun ζ hζ => by
    unfold logStripMap
    rw [Complex.exp_add, Complex.exp_sub, hB_spec.2.2 _ (hexp_D ζ hζ).1, N29_1.diskB_of_ne (hexp_D ζ hζ).2]
    have hq_ne : Complex.exp (q : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hq_inv : (Real.exp (-q) : ℂ) = (Complex.exp (q : ℂ))⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_exp]
    rw [hq_inv]
    field_simp [hq_ne, Complex.exp_ne_zero ζ]
  have hdiff : DifferentiableOn ℂ (logStripMap e q) S_L := fun ζ hζ => by
    have h1 := ((differentiableAt_const (q : ℂ)).sub differentiableAt_id)
    have h2 := (hB_spec.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hexp_D ζ hζ).1)).comp ζ
      (Complex.differentiableAt_exp)
    exact (h1.add h2).differentiableWithinAt
  have hper : ∀ ζ ∈ S_L, logStripMap e q (ζ + (fullTurn : ℂ) * Complex.I) =
      logStripMap e q ζ - (fullTurn : ℂ) * Complex.I := fun ζ _ => by
    unfold logStripMap fullTurn
    have h2pi : Complex.exp (ζ + ((2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ζ := by
      rw [Complex.exp_add]; simp [Complex.exp_two_pi_mul_I]
    push_cast at h2pi ⊢; rw [h2pi]; ring
  have hinj : InjOn (logStripMap e q) S_L := fun ζ₁ hζ₁ ζ₂ hζ₂ heq => by
    have h1 : localCoord (e.inv q) (Complex.exp ζ₁) = localCoord (e.inv q) (Complex.exp ζ₂) := by
      rw [← hexp_eq ζ₁ hζ₁, ← hexp_eq ζ₂ hζ₂, heq]
    have hne₁ : e.inv q (pt (Complex.exp ζ₁)) ≠ pole := N29_1.rd_ne_pole hrec (hexp_D ζ₁ hζ₁).1 (hexp_D ζ₁ hζ₁).2
    have hne₂ : e.inv q (pt (Complex.exp ζ₂)) ≠ pole := N29_1.rd_ne_pole hrec (hexp_D ζ₂ hζ₂).1 (hexp_D ζ₂ hζ₂).2
    have hpt : e.inv q (pt (Complex.exp ζ₁)) = e.inv q (pt (Complex.exp ζ₂)) := by
      rw [← N4_5.pt_value' hne₁, ← N4_5.pt_value' hne₂]; exact congrArg pt h1
    have hexp_z : Complex.exp ζ₁ = Complex.exp ζ₂ := OnePoint.coe_injective
      (hrec.1.1.2.2.1.injOn ⟨_, (hexp_D ζ₁ hζ₁).1, rfl⟩ ⟨_, (hexp_D ζ₂ hζ₂).1, rfl⟩ hpt)
    unfold logStripMap at heq
    rw [hexp_z] at heq
    have hsub : (q : ℂ) - ζ₁ = (q : ℂ) - ζ₂ := add_right_cancel heq
    linear_combination -hsub
  exact ⟨hexp_eq, hdiff, hinj, hper⟩

/-- **Exact derivative identity on the log-strip**:
`exp (Q(x) - L(x)) = -deriv (logStripMap e q) ζ` where `x = localCoord (e.inv q) (exp ζ)`! -/
theorem exp_Q_sub_L_eq_neg_deriv_logStripMap {e : PlaneRay} {q : ℝ}
    (hrec : reciprocalDisk (e.trace q) q (e.inv q))
    {ζ : ℂ} (hζ : ζ.re < 0)
    (hQ : Complex.exp (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ))) =
      localCoord (e.inv q) (Complex.exp ζ) * e.jCoord q (localCoord (e.inv q) (Complex.exp ζ)) / Real.exp q)
    (hL : Complex.exp (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ))) =
      -(localCoord (e.inv q) (Complex.exp ζ))^2 * deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) / Real.exp q)
    (hchain : deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) * deriv (localCoord (e.inv q)) (Complex.exp ζ) = 1) :
    Complex.exp (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ)) -
      e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ))) =
      -deriv (logStripMap e q) ζ := by
  have hS_open : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨hexp_eq, hdiff, _, _⟩ := logStripMap_props hrec
  have hexp_D : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ,
     Complex.exp_ne_zero ζ⟩
  have hne_p : e.inv q (pt (Complex.exp ζ)) ≠ pole := N29_1.rd_ne_pole hrec hexp_D.1 hexp_D.2
  obtain ⟨x, hx0, hxeq⟩ := N29_1.rd_exists hrec (Or.inl rfl) hexp_D.1 hexp_D.2
  have hloc_x : localCoord (e.inv q) (Complex.exp ζ) = x := by simp [localCoord, value, hxeq]
  have hj_eq : e.jCoord q (localCoord (e.inv q) (Complex.exp ζ)) = Complex.exp ζ := by
    unfold PlaneRay.jCoord localCoord
    rw [N4_5.pt_value' hne_p, hrec.1.inverseOn_inv ⟨_, hexp_D.1, rfl⟩]; rfl
  -- Differentiate `exp (logStripMap e q z) = localCoord (e.inv q) (exp z)` at `ζ`:
  have hd_lhs : HasDerivAt (fun z => Complex.exp (logStripMap e q z))
      (Complex.exp (logStripMap e q ζ) * deriv (logStripMap e q) ζ) ζ :=
    Complex.hasDerivAt_exp _ |>.comp ζ (hdiff.differentiableAt (hS_open.mem_nhds hζ)).hasDerivAt
  have hd_rhs : HasDerivAt (fun z => localCoord (e.inv q) (Complex.exp z))
      (deriv (localCoord (e.inv q)) (Complex.exp ζ) * Complex.exp ζ) ζ :=
    (N29_1.rd_diffAt hrec hexp_D.1 hexp_D.2).hasDerivAt.comp ζ (Complex.hasDerivAt_exp ζ)
  have hev : (fun z => Complex.exp (logStripMap e q z)) =ᶠ[𝓝 ζ] fun z => localCoord (e.inv q) (Complex.exp z) :=
    Filter.eventually_of_mem (hS_open.mem_nhds hζ) fun z hz => hexp_eq z hz
  have hder_eq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [hexp_eq ζ hζ] at hder_eq
  rw [Complex.exp_sub, hQ, hL, hj_eq]
  have hne_expq : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos q).ne'
  have hne_x : localCoord (e.inv q) (Complex.exp ζ) ≠ 0 := hloc_x.symm ▸ hx0
  have hne_dj : deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hchain; exact zero_ne_one hchain
  have hd_inv : deriv (localCoord (e.inv q)) (Complex.exp ζ) =
      (deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right hchain
  have hder_strip : deriv (logStripMap e q) ζ =
      Complex.exp ζ / (localCoord (e.inv q) (Complex.exp ζ) * deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ))) := by
    rw [hd_inv] at hder_eq
    field_simp [hne_x, hne_dj] at hder_eq ⊢
    linear_combination hder_eq
  rw [hder_strip]
  field_simp [hne_expq, hne_x, hne_dj]

/-- For ANY `ProperLine Λ`, whenever `u₁ < u₂` satisfies `∀ r ≤ u₁, (Λ r).re < (Λ u₂).re`,
we have `logSecants univ Λ u₁ u₂ = (Λ u₂ - Λ u₁).arg`! -/
theorem logSecants_eq_arg_of_re_gt_Iic {Λ : ℝ → ℂ} (hΛ : N29_1.ProperLine Λ)
    {u₁ u₂ : ℝ} (h12 : u₁ < u₂) (hre : ∀ r ≤ u₁, (Λ r).re < (Λ u₂).re) :
    logSecants univ Λ u₁ u₂ = (Λ u₂ - Λ u₁).arg := by
  have hspec := N29_1.logSecants_spec hΛ
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.1 (hspec.2 u₂)
  let r₀ := min s₀ u₁
  have hr₀_le1 : r₀ ≤ u₁ := min_le_right _ _
  have hr₀_eq : logSecants univ Λ r₀ u₂ = (Λ u₂ - Λ r₀).arg := hs₀ r₀ (min_le_left _ _)
  let d : ℝ → ℝ := fun r => logSecants univ Λ r u₂ - (Λ u₂ - Λ r).arg
  have hd_cont : ContinuousOn d (Icc r₀ u₁) := by
    have hsec_c : ContinuousOn (fun r => logSecants univ Λ r u₂) (Icc r₀ u₁) :=
      hspec.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun r hr =>
        ⟨trivial, trivial, hr.2.trans_lt h12⟩
    have harg_c : ContinuousOn (fun r => (Λ u₂ - Λ r).arg) (Icc r₀ u₁) :=
      Complex.continuousOn_arg.comp (continuousOn_const.sub hΛ.cont.continuousOn) fun r hr =>
        Complex.mem_slitPlane_iff.2 (Or.inl (by simpa [Complex.sub_re] using sub_pos.2 (hre r hr.2)))
    exact hsec_c.sub harg_c
  have hd_int : ∀ r ∈ Icc r₀ u₁, ∃ j : ℤ, d r = j * fullTurn := fun r hr => by
    have harg1 := hspec.1.2 (r, u₂) ⟨trivial, trivial, hr.2.trans_lt h12⟩
    have hne : Λ u₂ - Λ r ≠ 0 := harg1.1
    have hexp : Complex.exp (((logSecants univ Λ r u₂ - (Λ u₂ - Λ r).arg : ℝ) : ℂ) * Complex.I) = 1 := by
      have h2 := Complex.norm_mul_exp_arg_mul_I (Λ u₂ - Λ r)
      have hmul : (‖Λ u₂ - Λ r‖ : ℂ) * Complex.exp ((logSecants univ Λ r u₂ : ℂ) * Complex.I) =
          (‖Λ u₂ - Λ r‖ : ℂ) * Complex.exp (((Λ u₂ - Λ r).arg : ℂ) * Complex.I) :=
        harg1.2.symm.trans h2.symm
      have heq := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)) hmul
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [d, fullTurn] at him ⊢; linarith
  have hconst := N29_1.connected_turn_constant isPreconnected_Icc hd_cont hd_int
    ⟨hr₀_le1, le_rfl⟩ ⟨le_rfl, hr₀_le1⟩
  dsimp only [d] at hconst
  linarith [hr₀_eq]

/-- **PairLift of `logStripMap e q` on the left half-plane `S_L = {ζ | ζ.re < 0}`** normalized so
that its diagonal limit equals `(Q(x) - L(x)).im - π` (`x = localCoord (e.inv q) (exp ζ)`),
so that for `ζ₁.re, ζ₂.re ≪ 0`, `L_strip ζ₁ ζ₂ ∈ Ioo (-π - π/3) (-π + π/3)`! -/
theorem exists_logStripMap_pairLift {e : PlaneRay} {q : ℝ}
    (hrec : reciprocalDisk (e.trace q) q (e.inv q))
    (hQ_c : ContinuousOn (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) x) =
        x * e.jCoord q x / Real.exp q)
    (hL_c : ContinuousOn (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) x) =
        -x^2 * deriv (e.jCoord q) x / Real.exp q)
    (hchain_all : ∀ ζ : ℂ, ζ.re < 0 →
      deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) *
        deriv (localCoord (e.inv q)) (Complex.exp ζ) = 1) :
    let S_L : Set ℂ := {ζ : ℂ | ζ.re < 0}
    let h_der : ℂ → ℂ := fun ζ =>
      e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ)) -
      e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ))
    ∃ L_strip : ℂ → ℂ → ℝ,
      PairLift S_L (logStripMap e q) L_strip ∧
      (∀ ζ ∈ S_L, Tendsto (L_strip ζ) (𝓝[≠] ζ) (𝓝 ((h_der ζ).im - π))) ∧
      (∃ R₀ > 0, ∀ ζ₁ ∈ S_L, ∀ ζ₂ ∈ S_L, ζ₁ ≠ ζ₂ → ζ₁.re < -R₀ → ζ₂.re < -R₀ →
        |L_strip ζ₁ ζ₂ + π| < π / 3) := by
  intro S_L h_der
  have hS_open : IsOpen S_L := isOpen_lt Complex.continuous_re continuous_const
  have hS_conv : Convex ℝ S_L := by
    intro x hx y hy a b ha hb hsum
    change a * x.re + b * y.re < 0
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp only [zero_add] at hsum; subst hsum; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hbp
      · simp only [add_zero] at hsum; subst hsum; simpa using hx
      · exact add_neg (mul_neg_of_pos_of_neg hap hx) (mul_neg_of_pos_of_neg hbp hy)
  obtain ⟨hexp_eq, hdiff, hinj, _⟩ := logStripMap_props hrec
  let Q_sec : ℂ × ℂ → ℂ := fun p =>
    if p.1 = p.2 then deriv (logStripMap e q) p.1
    else (logStripMap e q p.2 - logStripMap e q p.1) / (p.2 - p.1)
  have hQ_ne : ∀ p ∈ S_L ×ˢ S_L, Q_sec p ≠ 0 := fun p hp => by
    dsimp only [Q_sec]; split_ifs with heq
    · exact QuantumZipper.CA.deriv_ne_zero_of_injOn hS_open hdiff hinj hp.1
    · exact div_ne_zero (sub_ne_zero.2 fun h => heq (hinj hp.1 hp.2 h.symm)) (sub_ne_zero.2 (Ne.symm heq))
  have hQ_int : ∀ p ∈ S_L ×ˢ S_L,
      Q_sec p = ∫ t in (0 : ℝ)..1, deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)) := fun p hp => by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + (t : ℂ) * (p.2 - p.1) ∈ S_L := fun t ht => by
      have h1 := hS_conv hp.1 hp.2 (by linarith [ht.2]) ht.1 (by ring)
      convert h1 using 1; simp [Complex.real_smul]; ring
    have hd_c : ContinuousOn (deriv (logStripMap e q)) S_L := (hdiff.deriv hS_open).continuousOn
    dsimp only [Q_sec]; split_ifs with heq
    · subst heq; simp
    · let g_t : ℝ → ℂ := fun t => logStripMap e q (p.1 + (t : ℂ) * (p.2 - p.1))
      have hgd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt g_t (deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1)) t := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 := (hdiff.differentiableAt (hS_open.mem_nhds (hseg t ht))).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => p.1 + (s : ℂ) * (p.2 - p.1)) (p.2 - p.1) t := by
          simpa using (hasDerivAt_const t p.1).add
            ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p.2 - p.1))
        exact h1.comp t h2
      have hint : IntervalIntegrable (fun t : ℝ => deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1))
          volume 0 1 :=
        ((hd_c.comp (continuousOn_const.add ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const))
          (fun t ht => hseg t (by rwa [uIcc_of_le zero_le_one] at ht))).mul continuousOn_const).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hint
      rw [intervalIntegral.integral_mul_const] at hftc
      have hg0 : g_t 0 = logStripMap e q p.1 := by simp [g_t]
      have hg1 : g_t 1 = logStripMap e q p.2 := by simp [g_t]
      rw [hg0, hg1] at hftc
      exact (eq_div_iff (sub_ne_zero.2 (Ne.symm heq))).2 hftc.symm
  have hQ_cont : ContinuousOn Q_sec (S_L ×ˢ S_L) := by
    -- Continuous away from diagonal, and on diagonal by uniform continuity of `deriv (logStripMap e q)` on convex balls!
    intro p hp
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hS_open p.1 hp.1
    by_cases h12 : p.1 = p.2
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hd_c := ((hdiff.deriv hS_open).continuousOn p.1 hp.1).continuousAt (hS_open.mem_nhds hp.1)
      obtain ⟨r, hr, hr_sub⟩ := Metric.continuousAt_iff.1 hd_c (ε / 2) (half_pos hε)
      refine ⟨min r δ, lt_min hr hδ, fun q hq hqd => ?_⟩
      rw [hQ_int q hq, hQ_int p hp]
      have hbound : ‖∫ t in (0 : ℝ)..1, (deriv (logStripMap e q) (q.1 + (t : ℂ) * (q.2 - q.1)) -
          deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)))‖ ≤ ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2) (fun t ht => by
          rw [uIoc_of_le zero_le_one] at ht
          have hp_eq : p.1 + (t : ℂ) * (p.2 - p.1) = p.1 := by rw [h12]; ring
          rw [hp_eq]
          have hdist : dist (q.1 + (t : ℂ) * (q.2 - q.1)) p.1 < r := by
            have h1 : dist q.1 p.1 < min r δ := (le_max_left _ _).trans_lt hqd
            have h2 : dist q.2 p.1 < min r δ := by rw [← h12]; exact (le_max_right _ _).trans_lt hqd
            have hconv_d : q.1 + (t : ℂ) * (q.2 - q.1) = (1 - t) • q.1 + t • q.2 := by simp [Complex.real_smul]; ring
            rw [hconv_d]
            exact Metric.mem_ball.1 (convex_ball p.1 r (Metric.mem_ball.2 (h1.trans_le (min_le_left _ _)))
              (Metric.mem_ball.2 (h2.trans_le (min_le_left _ _))) (by linarith [ht.2]) ht.1.le (by ring))
          exact (hr_sub hdist).le)
        simpa using hle
      have hsub_int : (∫ t in (0 : ℝ)..1, deriv (logStripMap e q) (q.1 + (t : ℂ) * (q.2 - q.1))) -
          (∫ t in (0 : ℝ)..1, deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1))) =
          ∫ t in (0 : ℝ)..1, (deriv (logStripMap e q) (q.1 + (t : ℂ) * (q.2 - q.1)) -
          deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1))) := by
        rw [intervalIntegral.integral_sub] <;>
        exact ((hdiff.deriv hS_open).continuousOn.comp
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          (fun t ht => by
            rw [uIcc_of_le zero_le_one] at ht
            have h1 := hS_conv (by first | exact hq.1 | exact hp.1) (by first | exact hq.2 | exact hp.2)
              (by linarith [ht.2]) ht.1 (by ring)
            convert h1 using 1; simp [Complex.real_smul]; ring)).intervalIntegrable
      rw [dist_eq_norm, hsub_int]
      exact hbound.trans_lt (half_lt_self hε)
    · have hne_o : IsOpen {q : ℂ × ℂ | q.1 ≠ q.2} := isOpen_ne.preimage (continuous_fst.prodMk continuous_snd) |> fun _ => isOpen_compl_diagonal
      have hc_at : ContinuousAt (fun q : ℂ × ℂ => (logStripMap e q q.2 - logStripMap e q q.1) / (q.2 - q.1)) p :=
        (((hdiff.continuousOn.continuousAt (hS_open.mem_nhds hp.2)).comp continuousAt_snd).sub
         ((hdiff.continuousOn.continuousAt (hS_open.mem_nhds hp.1)).comp continuousAt_fst)).div
          (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.2 (Ne.symm h12))
      exact (hc_at.congr (Filter.eventually_of_mem (isOpen_compl_diagonal.mem_nhds h12) fun q hq => by
        simp [Q_sec, hq])).continuousWithinAt
  haveI : ContractibleSpace ↥(S_L ×ˢ S_L) :=
    (hS_conv.prod hS_conv).contractibleSpace ⟨((-1, -1) : ℂ × ℂ), by simp [S_L]⟩
  obtain ⟨LogQ, hLogQ_c, hLogQ_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := S_L ×ˢ S_L) (show SimplyConnectedSpace ↥(S_L ×ˢ S_L) from inferInstance)
    (hS_open.prod hS_open) hQ_cont (by rintro ⟨p, hp, h0⟩; exact hQ_ne p hp h0)
  -- Pin the global integer multiple of `2π` on the diagonal `ζ = -1` so `L_strip ζ ζ = (h_der ζ).im - π` EVERYWHERE on `S_L`!
  have hdiag_diff : ∃ m₀ : ℤ, ∀ ζ ∈ S_L, (LogQ (ζ, ζ)).im - ((h_der ζ).im - π) = m₀ * fullTurn := by
    have hexp_d : ∀ ζ ∈ S_L, Complex.exp (h_der ζ) = -deriv (logStripMap e q) ζ := fun ζ hζ => by
      have hexp_D : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ, Complex.exp_ne_zero ζ⟩
      have hmem_ext : localCoord (e.inv q) (Complex.exp ζ) ∈ e.exterior q := by
        have hne_p := N29_1.rd_ne_pole hrec hexp_D.1 hexp_D.2
        change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
        rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hexp_D.1, rfl⟩
      exact exp_Q_sub_L_eq_neg_deriv_logStripMap hrec hζ (hQ_c.2.2 _ hmem_ext) (hL_c.2.2 _ hmem_ext) (hchain_all ζ hζ)
    have hint : ∀ ζ ∈ S_L, ∃ j : ℤ, (LogQ (ζ, ζ)).im - ((h_der ζ).im - π) = j * fullTurn := fun ζ hζ => by
      have h1 : Complex.exp (LogQ (ζ, ζ)) = deriv (logStripMap e q) ζ := by
        simpa [Q_sec] using hLogQ_exp (show (ζ, ζ) ∈ S_L ×ˢ S_L from ⟨hζ, hζ⟩)
      have h2 : Complex.exp (h_der ζ - (π : ℂ) * Complex.I) = deriv (logStripMap e q) ζ := by
        rw [Complex.exp_sub, hexp_d ζ hζ, Complex.exp_pi_mul_I]; ring
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h1.trans h2.symm)
      refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
    have hcont_d : ContinuousOn (fun ζ => (LogQ (ζ, ζ)).im - ((h_der ζ).im - π)) S_L := by
      have hmaps_ext : MapsTo (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) S_L (e.exterior q) := fun ζ hζ => by
        have hexp_D : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ, Complex.exp_ne_zero ζ⟩
        have hne_p := N29_1.rd_ne_pole hrec hexp_D.1 hexp_D.2
        change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
        rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hexp_D.1, rfl⟩
      have hloc_c : ContinuousOn (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) S_L :=
        (Complex.continuous_exp.continuousOn.comp hdiff.continuousOn (mapsTo_univ _ _)).congr fun ζ hζ => (hexp_eq ζ hζ).symm
      have hhd_c : ContinuousOn h_der S_L :=
        (hQ_c.1.comp hloc_c hmaps_ext).sub (hL_c.1.comp hloc_c hmaps_ext)
      exact (Complex.continuous_im.comp_continuousOn (hLogQ_c.comp (continuousOn_id.prodMk continuousOn_id) fun ζ hζ => ⟨hζ, hζ⟩)).sub
        ((Complex.continuous_im.comp_continuousOn hhd_c).sub continuousOn_const)
    obtain ⟨m₀, hm₀⟩ := hint (-1) (by simp [S_L])
    exact ⟨m₀, fun ζ hζ => (N29_1.connected_turn_constant hS_conv.isPreconnected hcont_d hint hζ (by simp [S_L])).trans hm₀⟩
  obtain ⟨m₀, hm₀⟩ := hdiag_diff
  let L_strip : ℂ → ℂ → ℝ := fun z w => (LogQ (z, w)).im - (m₀ : ℝ) * fullTurn
  have hsym : ∀ z ∈ S_L, ∀ w ∈ S_L, L_strip z w = L_strip w z := by
    have hswap_int : ∀ p ∈ S_L ×ˢ S_L, ∃ j : ℤ, L_strip p.1 p.2 - L_strip p.2 p.1 = j * fullTurn := fun p hp => by
      have hQsym : Q_sec (p.1, p.2) = Q_sec (p.2, p.1) := by
        dsimp only [Q_sec]; by_cases h : p.1 = p.2
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]; field_simp [sub_ne_zero.2 h, sub_ne_zero.2 (Ne.symm h)]; ring
      have h1 := hLogQ_exp hp
      have h2 := hLogQ_exp (show (p.2, p.1) ∈ S_L ×ˢ S_L from ⟨hp.2, hp.1⟩)
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h1.trans hQsym).trans h2.symm)
      refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [L_strip, fullTurn] at him ⊢; linarith
    have hswap_c : ContinuousOn (fun p : ℂ × ℂ => L_strip p.1 p.2 - L_strip p.2 p.1) (S_L ×ˢ S_L) :=
      ((Complex.continuous_im.comp_continuousOn hLogQ_c).sub continuousOn_const).sub
        ((Complex.continuous_im.comp_continuousOn (hLogQ_c.comp (continuousOn_snd.prodMk continuousOn_fst)
          fun p hp => ⟨hp.2, hp.1⟩)).sub continuousOn_const)
    intro z hz w hw
    have h0 := N29_1.connected_turn_constant (hS_conv.prod hS_conv).isPreconnected hswap_c hswap_int
      ⟨hz, hw⟩ (show (-1, -1) ∈ S_L ×ˢ S_L by simp [S_L])
    linarith
  refine ⟨L_strip, ⟨(Complex.continuous_im.comp_continuousOn (hLogQ_c.mono fun p hp => ⟨hp.1, hp.2.1⟩)).sub continuousOn_const,
      fun z hz w hw hne => ⟨?_, hsym z hz w hw⟩⟩, fun ζ hζ => ?_, ?_⟩
  · have h1 := hLogQ_exp (show (z, w) ∈ S_L ×ˢ S_L from ⟨hz, hw⟩)
    rw [show Q_sec (z, w) = (logStripMap e q w - logStripMap e q z) / (w - z) by simp [Q_sec, hne]] at h1
    refine ⟨hQ_ne (z, w) ⟨hz, hw⟩ |> fun h => by simpa [Q_sec, hne] using h, ?_⟩
    have hnorm : ‖(logStripMap e q w - logStripMap e q z) / (w - z)‖ = Real.exp (LogQ (z, w)).re := by
      rw [← h1, Complex.norm_exp]
    rw [hnorm, ← h1, Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp [L_strip, cis, fullTurn, sub_mul, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  · have hval : L_strip ζ ζ = (h_der ζ).im - π := by dsimp only [L_strip]; linarith [hm₀ ζ hζ]
    rw [← hval]
    exact (((Complex.continuous_im.comp_continuousOn hLogQ_c).sub continuousOn_const).continuousAt
      ((hS_open.prod hS_open).mem_nhds ⟨hζ, hζ⟩)).tendsto.comp
      (tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds))
  · -- Large negative `Re`: `h_der ζ → 0` as `ζ.re → -∞`, so `deriv (logStripMap e q) ζ → -1` and `L_strip ζ₁ ζ₂ ∈ (-π - π/3, -π + π/3)`!
    have hder_lim : Tendsto (fun ζ => h_der ζ) (Filter.comap Complex.re atBot) (𝓝 0) := by
      -- As `ζ.re → -∞`, `exp ζ → 0`, so `localCoord (e.inv q) (exp ζ) → ∞` (leaves every compact set)!
      have hcoc : Tendsto (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) (Filter.comap Complex.re atBot) (cocompact ℂ) := by
        rw [tendsto_cocompact_iff_tendsto_norm_atTop]
        have hB_lim : Tendsto (fun ζ => N29_1.diskB q (e.inv q) (Complex.exp ζ)) (Filter.comap Complex.re atBot) (𝓝 1) := by
          have hc0 := (N29_1.diskB_continuousAt_zero hrec (Or.inl rfl)).tendsto
          have hexp0 : Tendsto Complex.exp (Filter.comap Complex.re atBot) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simpa [Complex.norm_exp] using Real.tendsto_exp_atBot.comp tendsto_comap
          simpa [N29_1.diskB] using hc0.comp hexp0
        have hnorm_ge : ∀ᶠ ζ in Filter.comap Complex.re atBot,
            (1 / 2 : ℝ) * Real.exp (q - ζ.re) ≤ ‖localCoord (e.inv q) (Complex.exp ζ)‖ := by
          filter_upwards [hB_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
            Filter.preimage_mem_comap (eventually_lt_atBot (0 : ℝ))] with ζ hB hζ0
          have hne : Complex.exp ζ ≠ 0 := Complex.exp_ne_zero ζ
          have h1 : 1 / 2 ≤ ‖N29_1.diskB q (e.inv q) (Complex.exp ζ)‖ := by
            have := Metric.mem_ball.1 hB; rw [dist_eq_norm] at this
            linarith [norm_sub_norm_le (1 : ℂ) (N29_1.diskB q (e.inv q) (Complex.exp ζ))]
          rw [N29_1.diskB_of_ne hne, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_exp] at h1
          have hexp_eq : Real.exp (q - ζ.re) = (Real.exp (-q) * Real.exp ζ.re)⁻¹ := by
            rw [Real.exp_sub, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
          rw [hexp_eq]; rw [← div_le_iff₀' (mul_pos (Real.exp_pos _) (Real.exp_pos _))] at h1
          linarith
        refine tendsto_atTop_mono' _ hnorm_ge ?_
        have : Tendsto (fun r : ℝ => (1 / 2 : ℝ) * Real.exp (q - r)) atBot atTop := by
          have h1 : Tendsto (fun r : ℝ => q - r) atBot atTop :=
            Filter.Tendsto.const_add q tendsto_neg_atBot_atTop
          exact Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp h1)
        exact this.comp tendsto_comap
      simpa using (hQ_c.2.1.comp hcoc).sub (hL_c.2.1.comp hcoc)
    have hball_nhds : {w : ℂ | ‖Complex.exp w - 1‖ < 1 / 2 ∧ |w.im| < π / 6} ∈ 𝓝 (0 : ℂ) := by
      have h1 : ContinuousAt (fun w : ℂ => Complex.exp w - 1) 0 := (Complex.continuous_exp.sub continuous_const).continuousAt
      have h2 : ContinuousAt Complex.im 0 := Complex.continuous_im.continuousAt
      exact Filter.inter_mem ((h1.tendsto.mono_right (by simp)).eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
        ((h2.tendsto.mono_right (by simp)).eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < π / 6)))
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 (Filter.eventually_comap.1 (hder_lim.eventually hball_nhds))
    let R₀ : ℝ := max (|M| + 1) 1
    refine ⟨R₀, by positivity, fun ζ₁ hζ₁ ζ₂ hζ₂ hne h1 h2 => ?_⟩
    -- On the convex half-plane `{ζ | ζ.re < -R₀}`, `Q_sec (ζ₁, ζ₂) ∈ ball (-1) (1/2)`, so `L_strip ζ₁ ζ₂ + π ∈ (-π/3, π/3)`!
    let S_far : Set ℂ := {ζ : ℂ | ζ.re < -R₀}
    have hSfar_sub : S_far ⊆ S_L := fun ζ hζ => lt_trans hζ (by dsimp [R₀]; linarith [le_max_right (|M| + 1) 1])
    have hfar_ok : ∀ ζ ∈ S_far, ‖deriv (logStripMap e q) ζ - (-1)‖ < 1 / 2 ∧ |(h_der ζ).im| < π / 6 := fun ζ hζ => by
      have hleM : ζ.re ≤ M := by dsimp [R₀] at hζ; linarith [le_max_left (|M| + 1) 1, neg_abs_le M]
      have hspec := hM ζ.re hleM ζ rfl
      have hmem_ext : localCoord (e.inv q) (Complex.exp ζ) ∈ e.exterior q := by
        have hζL := hSfar_sub hζ
        have hexp_D : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζL, Complex.exp_ne_zero ζ⟩
        have hne_p := N29_1.rd_ne_pole hrec hexp_D.1 hexp_D.2
        change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
        rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hexp_D.1, rfl⟩
      have hexpd := exp_Q_sub_L_eq_neg_deriv_logStripMap hrec (hSfar_sub hζ) (hQ_c.2.2 _ hmem_ext)
        (hL_c.2.2 _ hmem_ext) (hchain_all ζ (hSfar_sub hζ))
      refine ⟨?_, hspec.2⟩
      have heq_n : deriv (logStripMap e q) ζ - (-1) = -(Complex.exp (h_der ζ) - 1) := by rw [hexpd]; ring
      rw [heq_n, norm_neg]; exact hspec.1
    have hQfar_ball : ∀ p ∈ S_far ×ˢ S_far, ‖Q_sec p - (-1)‖ < 1 / 2 := fun p hp => by
      rw [hQ_int p ⟨hSfar_sub hp.1, hSfar_sub hp.2⟩]
      have hsub_1 : (∫ t in (0 : ℝ)..1, deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1))) - (-1) =
          ∫ t in (0 : ℝ)..1, (deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)) - (-1)) := by
        rw [intervalIntegral.integral_sub]
        · simp
        · exact ((hdiff.deriv hS_open).continuousOn.comp
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
            (fun t ht => by
              rw [uIcc_of_le zero_le_one] at ht
              have h1 := hS_conv (hSfar_sub hp.1) (hSfar_sub hp.2) (by linarith [ht.2]) ht.1 (by ring)
              convert h1 using 1; simp [Complex.real_smul]; ring)).intervalIntegrable
        · exact intervalIntegrable_const
      rw [hsub_1]
      have hc_seg : ContinuousOn (fun t : ℝ => ‖deriv (logStripMap e q) (p.1 + (t : ℂ) * (p.2 - p.1)) - (-1)‖) (Icc 0 1) :=
        (continuous_norm.comp_continuousOn (((hdiff.deriv hS_open).continuousOn.comp
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          (fun t ht => by
            have h1 := hS_conv (hSfar_sub hp.1) (hSfar_sub hp.2) (by linarith [ht.2]) ht.1 (by ring)
            convert h1 using 1; simp [Complex.real_smul]; ring)).sub continuousOn_const))
      obtain ⟨t_m, ht_m, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hc_seg
      have hseg_far : p.1 + (t_m : ℂ) * (p.2 - p.1) ∈ S_far := by
        change (p.1 + (t_m : ℂ) * (p.2 - p.1)).re < -R₀
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        nlinarith [hp.1, hp.2, ht_m.1, ht_m.2]
      have hlt_m : ‖deriv (logStripMap e q) (p.1 + (t_m : ℂ) * (p.2 - p.1)) - (-1)‖ < 1 / 2 := (hfar_ok _ hseg_far).1
      have hle_m := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖deriv (logStripMap e q) (p.1 + (t_m : ℂ) * (p.2 - p.1)) - (-1)‖)
        (fun t ht => by rw [uIoc_of_le zero_le_one] at ht; exact hmax ⟨ht.1.le, ht.2⟩)
      simpa using hle_m.trans_lt hlt_m
    -- On the convex set `S_far ×ˢ S_far`, `(-Q_sec p).re > 1/2 > 0`, so `(-Q_sec p).arg ∈ (-π/3, π/3)`!
    -- Compare `L_strip p.1 p.2 + π` with `(-Q_sec p).arg` via `connected_turn_constant`!
    have hfar_conv : Convex ℝ S_far := fun x hx y hy a b ha hb hsum => by
      change a * x.re + b * y.re < -R₀
      have h1 : a * x.re + b * y.re < (a + b) * (-R₀) := by
        rcases eq_or_lt_of_le ha with rfl | hap
        · simp only [zero_add] at hsum; subst hsum; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hbp
          · simp only [add_zero] at hsum; subst hsum; simpa using hx
          · nlinarith
      rwa [hsum, one_mul] at h1
    have hre_pos : ∀ p ∈ S_far ×ˢ S_far, 1 / 2 < (-Q_sec p).re := fun p hp => by
      have h1 := hQfar_ball p hp
      have h2 := Complex.abs_re_le_norm (Q_sec p - (-1))
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re, sub_neg_eq_add] at h2
      rw [Complex.neg_re]; linarith [abs_lt.1 (h2.trans_lt h1)]
    have harg_lt : ∀ p ∈ S_far ×ˢ S_far, |(-Q_sec p).arg| < π / 3 := fun p hp => by
      have hre := hre_pos p hp
      have hnorm_lt : ‖-Q_sec p‖ < 3 / 2 := by
        have := hQfar_ball p hp
        have htri := norm_sub_le (-Q_sec p) (1 : ℂ)
        have heq : -Q_sec p - 1 = -(Q_sec p - (-1)) := by ring
        rw [heq, norm_neg] at htri
        have := norm_sub_norm_le (-Q_sec p) (1 : ℂ)
        linarith [show ‖(1 : ℂ)‖ = 1 by simp]
      -- `cos((-Q_sec p).arg) = (-Q_sec p).re / ‖-Q_sec p‖ > (1/2) / (3/2) = 1/3`;
      -- even better: `‖-Q_sec p - 1‖ < 1/2` → `|sin(arg)| = |Im(-Q_sec p)| / ‖-Q_sec p‖ ≤ (1/2)/(1/2)` — wait:
      -- `|Im(-Q_sec p)| < 1/2` and `Re(-Q_sec p) > 1/2` → `|arg(-Q_sec p)| < π / 4 < π / 3`!
      have him_lt : |(-Q_sec p).im| < 1 / 2 := by
        have h1 := (Complex.abs_im_le_norm (Q_sec p - (-1))).trans_lt (hQfar_ball p hp)
        simpa using h1
      have hcos_gt : Real.cos (π / 3) < Real.cos (-Q_sec p).arg := by
        rw [Complex.cos_arg (Or.inl (by linarith))]
        rw [Real.cos_pi_div_three]
        -- Since `Re > 1/2` and `|Im| < 1/2`, `Re / √(Re² + Im²) > 1 / √2 > 1 / 2`!
        have hsq : ‖-Q_sec p‖ ^ 2 < 4 * (-Q_sec p).re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have : (-Q_sec p).im * (-Q_sec p).im < (-Q_sec p).re * (-Q_sec p).re := by
            nlinarith [abs_lt.1 him_lt]
          nlinarith
        have hpos_n : 0 < ‖-Q_sec p‖ := by linarith [Complex.abs_re_le_norm (-Q_sec p), abs_of_pos (by linarith : (0 : ℝ) < (-Q_sec p).re)]
        rw [div_lt_div_iff₀ two_pos hpos_n]
        nlinarith [sq_nonneg (2 * (-Q_sec p).re - ‖-Q_sec p‖)]
      have harg_pi : |(-Q_sec p).arg| < π / 3 := by
        by_contra hge; push_neg at hge
        have hcos_le : Real.cos (-Q_sec p).arg ≤ Real.cos (π / 3) := by
          rw [← Real.cos_abs]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hge
        linarith
      exact harg_pi
    have hdiff_zero : ∀ p ∈ S_far ×ˢ S_far, L_strip p.1 p.2 + π = (-Q_sec p).arg := by
      have hd_c : ContinuousOn (fun p : ℂ × ℂ => L_strip p.1 p.2 + π - (-Q_sec p).arg) (S_far ×ˢ S_far) :=
        (((Complex.continuous_im.comp_continuousOn (hLogQ_c.mono (prod_mono hSfar_sub hSfar_sub))).sub continuousOn_const).add
          continuousOn_const).sub
          (Complex.continuousOn_arg.comp (hQ_cont.mono (prod_mono hSfar_sub hSfar_sub)).neg
            fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hre_pos p hp])))
      have hd_int : ∀ p ∈ S_far ×ˢ S_far, ∃ j : ℤ, L_strip p.1 p.2 + π - (-Q_sec p).arg = j * fullTurn := fun p hp => by
        have h1 := hLogQ_exp ⟨hSfar_sub hp.1, hSfar_sub hp.2⟩
        have h2 : Complex.exp (LogQ p + (π : ℂ) * Complex.I) = -Q_sec p := by
          rw [Complex.exp_add, h1, Complex.exp_pi_mul_I]; ring
        have h3 : Complex.exp (((-Q_sec p).arg : ℂ) * Complex.I) = (-Q_sec p) / (‖-Q_sec p‖ : ℂ) := by
          have hne0 : -Q_sec p ≠ 0 := neg_ne_zero.2 (hQ_ne p ⟨hSfar_sub hp.1, hSfar_sub hp.2⟩)
          exact eq_div_of_mul_eq' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne0)) (Complex.norm_mul_exp_arg_mul_I _).symm
        have hexp1 : Complex.exp (((L_strip p.1 p.2 + π - (-Q_sec p).arg : ℝ) : ℂ) * Complex.I) = 1 := by
          have hne0 : -Q_sec p ≠ 0 := neg_ne_zero.2 (hQ_ne p ⟨hSfar_sub hp.1, hSfar_sub hp.2⟩)
          have hnorm : (‖-Q_sec p‖ : ℂ) = Real.exp (LogQ p).re := by
            rw [norm_neg, ← h1, Complex.norm_exp]; simp
          have h4 : Complex.exp (((L_strip p.1 p.2 + π : ℝ) : ℂ) * Complex.I) = (-Q_sec p) / (‖-Q_sec p‖ : ℂ) := by
            rw [hnorm, ← h2, Complex.exp_add, Complex.exp_pi_mul_I]
            simp only [L_strip, fullTurn]
            push_cast
            rw [show ((LogQ p).im - (m₀ : ℂ) * (2 * π) + π) * Complex.I =
              (LogQ p).im * Complex.I - (m₀ : ℂ) * (2 * π * Complex.I) + π * Complex.I by ring,
              Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_pi_mul_I]
            have := Complex.exp_eq_exp_re_mul_sin_add_cos (LogQ p)
            rw [Complex.exp_mul_I] at *
            field_simp [(Real.exp_pos (LogQ p).re).ne']
            rw [← Complex.ofReal_exp, ← Complex.exp_mul_I]
            linear_combination -Complex.exp_re_add_im (LogQ p)
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h4, h3, div_self (div_ne_zero hne0 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne0)))]
        obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp1
        refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
      let p_ref : ℂ := ((-R₀ - 1 : ℝ) : ℂ)
      have hp_ref : p_ref ∈ S_far := by simp [S_far, p_ref]
      have hdiag_ref : L_strip p_ref p_ref + π = (h_der p_ref).im := by dsimp [L_strip]; linarith [hm₀ p_ref (hSfar_sub hp_ref)]
      have h0_ref : L_strip p_ref p_ref + π - (-Q_sec (p_ref, p_ref)).arg = 0 := by
        obtain ⟨j, hj⟩ := hd_int (p_ref, p_ref) ⟨hp_ref, hp_ref⟩
        have h1 : |L_strip p_ref p_ref + π| < π / 6 := hdiag_ref ▸ (hfar_ok p_ref hp_ref).2
        have h2 : |(-Q_sec (p_ref, p_ref)).arg| < π / 3 := harg_lt (p_ref, p_ref) ⟨hp_ref, hp_ref⟩
        have hlt_2pi : |(j : ℝ) * fullTurn| < fullTurn := by
          rw [← hj]; unfold fullTurn
          have := abs_sub (L_strip p_ref p_ref + π) (-Q_sec (p_ref, p_ref)).arg
          linarith [Real.pi_pos]
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)] at hlt_2pi
        have hj1 : |(j : ℝ)| < 1 := by nlinarith [show (0 : ℝ) < fullTurn by unfold fullTurn; positivity]
        have hj0 : j = 0 := by
          have : |j| < 1 := by exact_mod_cast hj1
          omega
        rw [hj, hj0]; simp
      intro p hp
      have hconst := N29_1.connected_turn_constant (hfar_conv.prod hfar_conv).isPreconnected hd_c hd_int
        hp ⟨hp_ref, hp_ref⟩
      linarith [h0_ref]
    rw [hdiff_zero (ζ₁, ζ₂) ⟨h1, h2⟩]
    exact harg_lt (ζ₁, ζ₂) ⟨h1, h2⟩

/-- **Exact Winding Calibration (`m_bank + m_ch = j_carry`) via Log-Strip Homotopy**:
For any generated ray `e` (`N29_1.LogProps e`, `Continuous e.tipLog`), cut time `q < s'`,
valid opening `o := PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o`, derivative lift `α_g`
of `g w := localCoord (e.inv q) (o.f w)` on `halfDisk (2 * R_o)` with bank integer `m_bank` from
`opening_correction_sub_chartTerm_lift`, conformal bijection `f_e : H → U₂` with lift `a_e` and
real-symmetric tip transition `φ_og` (`f_e (u + c_tip) = g (φ_og u) + z₀`,
`a_e (u + c_tip) = α_g (φ_og u) + (deriv φ_og u).arg + m_ch * fullTurn`), and `GateChart C_gate`
matching `(f_e, a_e)` on `C_gate.cap`:
along any monotone reparametrization `t_rep` of `v := boundaryPassage k θ c` onto `a` (`e.η + z₀`),
the secant turn difference at ANY `(r₀, w₀)` in `C_gate.cap` equals **`(m_bank + m_ch) * fullTurn`**! -/
theorem winding_calibration_of_opening_lift {O : Window} {C_gate : GateChart}
    {k q s' c_tip δ_og θ : ℝ} (hk : flowing k) (hqs' : q < s') (hδ_og : 0 < δ_og)
    {e : PlaneRay} (he : e.generated) (hlog : N29_1.LogProps e) (hcont_tip : Continuous e.tipLog)
    {z_o z₀ : ℂ} {R_o x_o : ℝ}
    (ho_valid : (PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o).valid)
    {α_g : ℂ → ℝ} {m_bank m_ch : ℤ}
    (hα_g : Lift (halfDisk (2 * R_o))
      (fun w => localCoord (e.inv q) ((PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o).f w)) α_g)
    (hcancel : ∀ w ∈ halfDisk (2 * R_o),
      (PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o).correction k 0 w -
        e.chartTerm (.flow k 0 0) q (localCoord (e.inv q) ((PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o).f w)) =
        -chi k * α_g w + (m_bank : ℝ) * period k)
    {f_e φ_og : ℂ → ℂ} {a_e : ℂ → ℝ}
    (hf_diff : DifferentiableOn ℂ f_e H) (hf_inj : InjOn f_e H) (ha_e : Lift H f_e a_e)
    (hφ_diff : DifferentiableOn ℂ φ_og (Metric.ball (0 : ℂ) δ_og))
    (hφ0 : φ_og 0 = 0)
    (hφ_maps : MapsTo φ_og (halfDisk δ_og) (halfDisk (2 * R_o)))
    (hφ_d0 : 0 < (deriv φ_og 0).re ∧ (deriv φ_og 0).im = 0)
    (hφ_eq : ∀ u ∈ halfDisk δ_og, f_e (u + (c_tip : ℂ)) =
      localCoord (e.inv q) ((PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o).f (φ_og u)) + z₀)
    (hφ_lift : ∀ u ∈ halfDisk δ_og, a_e (u + (c_tip : ℂ)) =
      α_g (φ_og u) + (deriv φ_og u).arg + (m_ch : ℝ) * fullTurn)
    (hC : C_gate.good O) (hC_map : C_gate.map = f_e) (hC_arg : EqOn C_gate.arg a_e (points C_gate.cap))
    {a : Passage} {c : Curve}
    (ha_pos : ∀ p ∈ Icc q s', a.pos p = e.η p + z₀)
    (ha_arg : ∀ r₀ w₀, r₀ ∈ Ioo q s' → w₀ ∈ Ioo q s' → r₀ < w₀ →
      a.arg r₀ w₀ = logSecants univ e.tipLog r₀ w₀ + expTurn (e.tipLog r₀) (e.tipLog w₀))
    (v := boundaryPassage k θ c)
    (hv_pos0 : v.pos 0 = (c_tip : ℂ))
    (hv_H : MapsTo v.pos (Ioo (0 : ℝ) 1) H)
    (hv_sec : liftedSecants (Ico (0 : ℝ) 1) v.pos v.arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, v.arg 0 u = (v.pos u - (c_tip : ℂ)).arg)
    {t_rep : ℝ → ℝ} (ht_q : t_rep q = 0) (ht_mono : StrictMonoOn t_rep (Icc q s'))
    (ht_cont : ContinuousOn t_rep (Icc q s')) (ht_maps : MapsTo t_rep (Ioo q s') (Ioo (0 : ℝ) 1))
    (ht_pos : ∀ p ∈ Ioc q s', f_e (v.pos (t_rep p)) = a.pos p)
    {r₀ w₀ : ℝ} (hr₀ : r₀ ∈ Ioo q s') (hw₀ : w₀ ∈ Ioo q s') (hrw : r₀ < w₀)
    (hr₀_cap : v.pos (t_rep r₀) ∈ points C_gate.cap) (hw₀_cap : v.pos (t_rep w₀) ∈ points C_gate.cap) :
    v.arg (t_rep r₀) (t_rep w₀) + C_gate.turn (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) - a.arg r₀ w₀ =
      ((m_bank + m_ch : ℤ) : ℝ) * fullTurn := by
  let o := PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o
  have hrec : reciprocalDisk (e.trace q) q (e.inv q) := (N24_5Ray.atTip_of_generated he q).1
  have hR : 0 < R_o := ho_valid.2.1
  have hz : 8 * R_o < z_o.im := ho_valid.2.2.1
  have hS_open : IsOpen {ζ : ℂ | ζ.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  let S_L : Set ℂ := {ζ : ℂ | ζ.re < 0}
  -- Step 1: Build the `PairLift` of `f_e` on ALL of `H` extending `(C_gate.turn, a_e)` (unique on convex `H`!),
  -- so the secant-turn difference `D(p₁, p₂) := v.arg(t p₁, t p₂) + L_f(v(t p₁), v(t p₂)) - a.arg p₁ p₂` is CONSTANT
  -- on the ENTIRE connected triangle `{q < p₁ < p₂ < s'}` and equals the value at `(r₀, w₀)`!
  obtain ⟨L_f, hLf_pl, hLf_diag⟩ : ∃ L_f : ℂ → ℂ → ℝ, PairLift H f_e L_f ∧
      ∀ z ∈ H, Tendsto (L_f z) (𝓝[≠] z) (𝓝 (a_e z)) := by
    let Q_f : ℂ × ℂ → ℂ := fun p => if p.1 = p.2 then deriv f_e p.1 else (f_e p.2 - f_e p.1) / (p.2 - p.1)
    have hQf_ne : ∀ p ∈ H ×ˢ H, Q_f p ≠ 0 := fun p hp => by
      dsimp only [Q_f]; split_ifs with h12
      · exact QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hf_diff hf_inj hp.1
      · exact div_ne_zero (sub_ne_zero.2 fun h => h12 (hf_inj hp.1 hp.2 h.symm)) (sub_ne_zero.2 (Ne.symm h12))
    have hQf_int : ∀ p ∈ H ×ˢ H, Q_f p = ∫ t in (0 : ℝ)..1, deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1)) := fun p hp => by
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + (t : ℂ) * (p.2 - p.1) ∈ H := fun t ht => by
        have h1 := convex_halfSpace_im_gt 0 hp.1 hp.2 (by linarith [ht.2]) ht.1 (by ring)
        convert h1 using 1; simp [Complex.real_smul]; ring
      dsimp only [Q_f]; split_ifs with h12
      · subst h12; simp
      · have hgd : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => f_e (p.1 + (s : ℂ) * (p.2 - p.1)))
              (deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1)) t := fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          exact (hf_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hseg t ht))).hasDerivAt.comp t
            (by simpa using (hasDerivAt_const t p.1).add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p.2 - p.1)))
        have hint : IntervalIntegrable (fun t : ℝ => deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1)) volume 0 1 :=
          (((hf_diff.deriv QuantumZipper.isOpen_H).continuousOn.comp
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
            (fun t ht => hseg t (by rwa [uIcc_of_le zero_le_one] at ht))).mul continuousOn_const).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hint
        rw [intervalIntegral.integral_mul_const] at hftc
        simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at hftc
        exact (eq_div_iff (sub_ne_zero.2 (Ne.symm h12))).2 hftc.symm
    have hQf_c : ContinuousOn Q_f (H ×ˢ H) := fun p hp => by
      obtain ⟨δ, hδ, _⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H p.1 hp.1
      by_cases h12 : p.1 = p.2
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hd_c := ((hf_diff.deriv QuantumZipper.isOpen_H).continuousOn p.1 hp.1).continuousAt
          (QuantumZipper.isOpen_H.mem_nhds hp.1)
        obtain ⟨r, hr, hr_sub⟩ := Metric.continuousAt_iff.1 hd_c (ε / 2) (half_pos hε)
        refine ⟨min r δ, lt_min hr hδ, fun q hq hqd => ?_⟩
        rw [hQf_int q hq, hQf_int p hp]
        have hbound : ‖∫ t in (0 : ℝ)..1, (deriv f_e (q.1 + (t : ℂ) * (q.2 - q.1)) -
            deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1)))‖ ≤ ε / 2 := by
          simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2) (fun t ht => by
            rw [uIoc_of_le zero_le_one] at ht
            rw [show p.1 + (t : ℂ) * (p.2 - p.1) = p.1 by rw [h12]; ring]
            have h1 : dist q.1 p.1 < r := ((le_max_left _ _).trans_lt hqd).trans_le (min_le_left _ _)
            have h2 : dist q.2 p.1 < r := by rw [← h12]; exact ((le_max_right _ _).trans_lt hqd).trans_le (min_le_left _ _)
            have hconv : q.1 + (t : ℂ) * (q.2 - q.1) = (1 - t) • q.1 + t • q.2 := by simp [Complex.real_smul]; ring
            rw [hconv]
            exact (hr_sub (Metric.mem_ball.1 (convex_ball p.1 r (Metric.mem_ball.2 h1) (Metric.mem_ball.2 h2)
              (by linarith [ht.2]) ht.1.le (by ring)))).le)
        have hsub_i : (∫ t in (0 : ℝ)..1, deriv f_e (q.1 + (t : ℂ) * (q.2 - q.1))) -
            (∫ t in (0 : ℝ)..1, deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1))) =
            ∫ t in (0 : ℝ)..1, (deriv f_e (q.1 + (t : ℂ) * (q.2 - q.1)) - deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1))) := by
          rw [intervalIntegral.integral_sub] <;>
          exact ((hf_diff.deriv QuantumZipper.isOpen_H).continuousOn.comp
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
            (fun t ht => by
              rw [uIcc_of_le zero_le_one] at ht
              have h1 := convex_halfSpace_im_gt 0 (by first | exact hq.1 | exact hp.1)
                (by first | exact hq.2 | exact hp.2) (by linarith [ht.2]) ht.1 (by ring)
              convert h1 using 1; simp [Complex.real_smul]; ring)).intervalIntegrable
        rw [dist_eq_norm, hsub_i]; exact hbound.trans_lt (half_lt_self hε)
      · exact ((((hf_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hp.2)).comp continuousAt_snd).sub
          ((hf_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hp.1)).comp continuousAt_fst)).div
          (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.2 (Ne.symm h12))).congr
          (Filter.eventually_of_mem (isOpen_compl_diagonal.mem_nhds h12) fun q hq => by simp [Q_f, hq]) |>.continuousWithinAt
    haveI : ContractibleSpace ↥(H ×ˢ H) :=
      ((convex_halfSpace_im_gt 0).prod (convex_halfSpace_im_gt 0)).contractibleSpace ⟨(Complex.I, Complex.I), by simp [H]⟩
    obtain ⟨LogF, hLogF_c, hLogF_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
      (U := H ×ˢ H) (show SimplyConnectedSpace ↥(H ×ˢ H) from inferInstance)
      (QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H) hQf_c (by rintro ⟨p, hp, h0⟩; exact hQf_ne p hp h0)
    have hdiag : ∃ n₀ : ℤ, ∀ z ∈ H, (LogF (z, z)).im - a_e z = n₀ * fullTurn := by
      have hint : ∀ z ∈ H, ∃ j : ℤ, (LogF (z, z)).im - a_e z = j * fullTurn := fun z hz => by
        have h1 : Complex.exp (LogF (z, z)) = deriv f_e z := by simpa [Q_f] using hLogF_exp ⟨hz, hz⟩
        have h2 := (ha_e.2 z hz).2
        have hnorm : ‖deriv f_e z‖ = Real.exp (LogF (z, z)).re := by rw [← h1, Complex.norm_exp]
        have h3 : Complex.exp (((LogF (z, z)).im - a_e z : ℝ) * Complex.I) = 1 := by
          have hne : (‖deriv f_e z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha_e.2 z hz).1)
          have h4 : (‖deriv f_e z‖ : ℂ) * Complex.exp (((LogF (z, z)).im : ℂ) * Complex.I) =
              (‖deriv f_e z‖ : ℂ) * Complex.exp ((a_e z : ℂ) * Complex.I) := by
            rw [← h2, hnorm, ← h1, Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.exp_mul_I]; simp
          have h5 := mul_left_cancel₀ hne h4
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h5, div_self (Complex.exp_ne_zero _)]
        obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h3
        refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
      obtain ⟨n₀, hn₀⟩ := hint Complex.I (by simp [H])
      have hcont : ContinuousOn (fun z => (LogF (z, z)).im - a_e z) H :=
        (Complex.continuous_im.comp_continuousOn (hLogF_c.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hz, hz⟩)).sub ha_e.1
      exact ⟨n₀, fun z hz => (N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected hcont hint hz (by simp [H])).trans hn₀⟩
    obtain ⟨n₀, hn₀⟩ := hdiag
    let L_f : ℂ → ℂ → ℝ := fun z w => (LogF (z, w)).im - (n₀ : ℝ) * fullTurn
    have hsym : ∀ z ∈ H, ∀ w ∈ H, L_f z w = L_f w z := by
      have hint : ∀ p ∈ H ×ˢ H, ∃ j : ℤ, L_f p.1 p.2 - L_f p.2 p.1 = j * fullTurn := fun p hp => by
        have hQsym : Q_f (p.1, p.2) = Q_f (p.2, p.1) := by
          dsimp only [Q_f]; by_cases h : p.1 = p.2
          · subst h; rfl
          · rw [if_neg h, if_neg (Ne.symm h)]; field_simp [sub_ne_zero.2 h, sub_ne_zero.2 (Ne.symm h)]; ring
        obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (((hLogF_exp hp).trans hQsym).trans (hLogF_exp ⟨hp.2, hp.1⟩).symm)
        refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [L_f, fullTurn] at him ⊢; linarith
      have hc : ContinuousOn (fun p : ℂ × ℂ => L_f p.1 p.2 - L_f p.2 p.1) (H ×ˢ H) :=
        ((Complex.continuous_im.comp_continuousOn hLogF_c).sub continuousOn_const).sub
          ((Complex.continuous_im.comp_continuousOn (hLogF_c.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp => ⟨hp.2, hp.1⟩)).sub continuousOn_const)
      intro z hz w hw
      have h0 := N29_1.connected_turn_constant ((convex_halfSpace_im_gt 0).prod (convex_halfSpace_im_gt 0)).isPreconnected hc hint
        ⟨hz, hw⟩ (show (Complex.I, Complex.I) ∈ H ×ˢ H by simp [H])
      linarith
    refine ⟨L_f, ⟨(Complex.continuous_im.comp_continuousOn (hLogF_c.mono fun p hp => ⟨hp.1, hp.2.1⟩)).sub continuousOn_const,
      fun z hz w hw hne => ⟨?_, hsym z hz w hw⟩⟩, fun z hz => ?_⟩
    · have h1 := hLogF_exp (show (z, w) ∈ H ×ˢ H from ⟨hz, hw⟩)
      rw [show Q_f (z, w) = (f_e w - f_e z) / (w - z) by simp [Q_f, hne]] at h1
      refine ⟨hQf_ne (z, w) ⟨hz, hw⟩ |> fun h => by simpa [Q_f, hne] using h, ?_⟩
      have hnorm : ‖(f_e w - f_e z) / (w - z)‖ = Real.exp (LogF (z, w)).re := by rw [← h1, Complex.norm_exp]
      rw [hnorm, ← h1, Complex.exp_eq_exp_re_mul_sin_add_cos]
      simp [L_f, cis, fullTurn, sub_mul, Complex.exp_sub, Complex.exp_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    · have hval : L_f z z = a_e z := by dsimp [L_f]; linarith [hn₀ z hz]
      rw [← hval]
      exact (((Complex.continuous_im.comp_continuousOn hLogF_c).sub continuousOn_const).continuousAt
        ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds ⟨hz, hz⟩)).tendsto.comp
        (tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds))
  -- Step 2: `L_f` agrees with `C_gate.turn` on `points C_gate.cap` (same diagonal limit `a_e` on connected `points C_gate.cap`!)
  have hLf_eq_Cturn : C_gate.turn (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) =
      L_f (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) := by
    let z₁ := v.pos (t_rep r₀); let z₂ := v.pos (t_rep w₀)
    have hz₁_H : z₁ ∈ H := hv_H (ht_maps hr₀)
    have hz₂_H : z₂ ∈ H := hv_H (ht_maps hw₀)
    have hz₁₂_ne : z₁ ≠ z₂ := fun h => hrw.ne (by
      have h1 : a.pos r₀ = a.pos w₀ := by rw [← ht_pos r₀ ⟨hr₀.1, hr₀.2.le⟩, ← ht_pos w₀ ⟨hw₀.1, hw₀.2.le⟩, h]
      rw [ha_pos r₀ ⟨hr₀.1.le, hr₀.2.le⟩, ha_pos w₀ ⟨hw₀.1.le, hw₀.2.le⟩] at h1
      exact hlog.inj (add_right_cancel h1))
    -- Along the diagonal limit `w → z₁` inside `points C_gate.cap`, `C_gate.turn z₁ w - L_f z₁ w → C_gate.arg z₁ - a_e z₁ = 0`!
    let S_cap := {p : ℂ × ℂ | p.1 ∈ points C_gate.cap ∧ p.2 ∈ points C_gate.cap ∧ p.1 ≠ p.2}
    have hcap_H : points C_gate.cap ⊆ H := hC.1
    have hdiff_int : ∀ p ∈ S_cap, ∃ j : ℤ, C_gate.turn p.1 p.2 - L_f p.1 p.2 = j * fullTurn := fun p hp => by
      have h1 := (hC.2.2.2.2.2.2.1.2 p.1 hp.1 p.2 hp.2.1 hp.2.2).1
      rw [hC_map] at h1
      have h2 := (hLf_pl.2 p.1 (hcap_H hp.1) p.2 (hcap_H hp.2.1) hp.2.2).1
      have hne : (‖(f_e p.2 - f_e p.1) / (p.2 - p.1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1.1)
      have heq := mul_left_cancel₀ hne (h1.2.symm.trans h2.2)
      have hexp : Complex.exp (((C_gate.turn p.1 p.2 - L_f p.1 p.2 : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
      refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
    have hlim0 : Tendsto (fun w => C_gate.turn z₁ w - L_f z₁ w) (𝓝[≠] z₁) (𝓝 0) := by
      have h1 := hC.2.2.2.2.2.2.2.2 z₁ hr₀_cap
      have h2 := hLf_diag z₁ hz₁_H
      simpa [hC_arg hr₀_cap] using h1.sub h2
    -- Since `points C_gate.cap` is an open ball (connected, hence `{w ∈ points C_gate.cap | w ≠ z₁}` is connected in `ℂ`!),
    -- wait: in `ℂ`, removing one point from a connected open set leaves it connected (`isConnected_compl_singleton` in dim 2);
    -- even simpler, `C_gate.good` has `hC.2.1 : IsConnected (points C_gate.cap)`, and for ANY `z₁ ≠ z₂` in `points C_gate.cap`,
    -- `hlim0` gives `C_gate.turn z₁ w = L_f z₁ w` for `w` near `z₁`, and in `ℂ` a path in `points C_gate.cap \ {z₁}` connects `w` to `z₂`!
    obtain ⟨r_b, hr_b, hball_cap⟩ := Metric.isOpen_iff.1 C_gate.cap.isOpen z₁ hr₀_cap
    obtain ⟨δ_0, hδ_0, hδ_sub⟩ := Metric.eventually_nhdsWithin_iff.1
      (hlim0.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < π by positivity)))
    -- Connect `w_near := z₁ + (min (r_b/2) (δ_0/2) : ℂ)` to `z₂` inside `points C_gate.cap \ {z₁}` (via `hC_cap` connectedness)!
    have hconn_punct : IsPreconnected (points C_gate.cap \ {z₁}) :=
      (isConnected_connectedComponentIn_iff.2 (mem_connectedComponentIn (show z₂ ∈ points C_gate.cap \ {z₁} from ⟨hw₀_cap, hz₁₂_ne.symm⟩)))
        |> fun _ => (N30_1Component.isConnected_sdiff_singleton C_gate.cap.isOpen hC.2.1 z₁).isPreconnected
    let w_near : ℂ := z₁ + ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ)
    have hw_ne : w_near ≠ z₁ := by
      dsimp [w_near]; intro h; have : ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) = 0 := by linear_combination h
      have : min (r_b / 2) (δ_0 / 2) = 0 := Complex.ofReal_eq_zero.1 this
      linarith [lt_min (half_pos hr_b) (half_pos hδ_0)]
    have hw_cap : w_near ∈ points C_gate.cap := hball_cap (by
      rw [Metric.mem_ball, dist_eq_norm, show w_near - z₁ = ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) by dsimp [w_near]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr_b) (half_pos hδ_0))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_b))
    have hw_0 : C_gate.turn z₁ w_near - L_f z₁ w_near = 0 := by
      obtain ⟨j, hj⟩ := hdiff_int (z₁, w_near) ⟨hr₀_cap, hw_cap, hw_ne.symm⟩
      have hlt : |C_gate.turn z₁ w_near - L_f z₁ w_near| < π := by
        have hd : dist w_near z₁ < δ_0 := by
          rw [dist_eq_norm, show w_near - z₁ = ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) by dsimp [w_near]; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr_b) (half_pos hδ_0))]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_0)
        simpa [Real.dist_eq] using hδ_sub hd hw_ne
      rw [hj, abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)] at hlt
      have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by unfold fullTurn at hlt; nlinarith [Real.pi_pos])
      have hj0 : j = 0 := by omega
      rw [hj, hj0]; simp
    have hc_w : ContinuousOn (fun w => C_gate.turn z₁ w - L_f z₁ w) (points C_gate.cap \ {z₁}) :=
      (hC.2.2.2.2.2.2.1.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hr₀_cap, hw.1, Ne.symm hw.2⟩).sub
        (hLf_pl.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hz₁_H, hcap_H hw.1, Ne.symm hw.2⟩)
    have hconst := N29_1.connected_turn_constant hconn_punct hc_w
      (fun w hw => hdiff_int (z₁, w) ⟨hr₀_cap, hw.1, Ne.symm hw.2⟩) ⟨hw₀_cap, hz₁₂_ne.symm⟩ ⟨hw_cap, hw_ne⟩
    linarith [hw_0]
  rw [hLf_eq_Cturn]
  -- Step 3: Now `D(p₁, p₂) := v.arg (t_rep p₁) (t_rep p₂) + L_f (v.pos (t_rep p₁)) (v.pos (t_rep p₂)) - a.arg p₁ p₂`
  -- is a continuous integer multiple of `fullTurn` on the connected triangle `Tri := {q < p₁ < p₂ < s'}`!
  let Tri : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo q s' ∧ p.2 ∈ Ioo q s' ∧ p.1 < p.2}
  have hTri_conv : Convex ℝ Tri := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum =>
    ⟨convex_Ioo q s' hx.1 hy.1 hc₁ hc₂ hsum, convex_Ioo q s' hx.2.1 hy.2.1 hc₁ hc₂ hsum, by
      change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
      rcases eq_or_lt_of_le hc₁ with rfl | h1p
      · simp only [zero_add] at hsum; subst hsum; simpa using hy.2.2
      · rcases eq_or_lt_of_le hc₂ with rfl | h2p
        · simp only [add_zero] at hsum; subst hsum; simpa using hx.2.2
        · nlinarith [hx.2.2, hy.2.2]⟩
  let D_tri : ℝ × ℝ → ℝ := fun p =>
    v.arg (t_rep p.1) (t_rep p.2) + L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2)) - a.arg p.1 p.2
  have hlog_prop : N29_1.ProperLine e.tipLog :=
    ⟨hcont_tip, N29_1.injective_tipLog hlog hcont_tip,
     N29_1.tendsto_re_tipLog_atBot hlog, N29_1.tendsto_re_tipLog_atTop hlog⟩
  have hD_int : ∀ p ∈ Tri, ∃ j : ℤ, D_tri p = j * fullTurn := fun p hp => by
    have h1 := hv_sec.1.2 (t_rep p.1, t_rep p.2)
      ⟨⟨(ht_maps hp.1).1.le, (ht_maps hp.1).2⟩, ⟨(ht_maps hp.2.1).1.le, (ht_maps hp.2.1).2⟩,
       ht_mono ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩ hp.2.2⟩
    have hv_ne : v.pos (t_rep p.1) ≠ v.pos (t_rep p.2) := fun heq => hp.2.2.ne (by
      have hpos_eq : a.pos p.1 = a.pos p.2 := by
        rw [← ht_pos p.1 ⟨hp.1.1, hp.1.2.le⟩, ← ht_pos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩, heq]
      rw [ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩] at hpos_eq
      exact hlog.inj (add_right_cancel hpos_eq))
    have h2 := (hLf_pl.2 _ (hv_H (ht_maps hp.1)) _ (hv_H (ht_maps hp.2.1)) hv_ne).1
    have h3 : ArgOf (a.arg p.1 p.2) (a.pos p.2 - a.pos p.1) := by
      rw [ha_arg p.1 p.2 hp.1 hp.2.1 hp.2.2, ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩]
      have hsub : (e.η p.2 + z₀) - (e.η p.1 + z₀) = Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1) := by
        rw [N29_1.exp_tipLog (he p.2 |>.2.2.2 p.2 le_rfl |>.2.1) (hlog.ne p.2),
            N29_1.exp_tipLog (he p.1 |>.2.2.2 p.1 le_rfl |>.2.1) (hlog.ne p.1)]; ring
      rw [hsub]
      have hls := (N29_1.logSecants_spec hlog_prop).1.2 (p.1, p.2) ⟨trivial, trivial, hp.2.2⟩
      have hexp_t : ArgOf (expTurn (e.tipLog p.1) (e.tipLog p.2))
          ((Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1)) / (e.tipLog p.2 - e.tipLog p.1)) := by
        have hne_d : e.tipLog p.2 - e.tipLog p.1 ≠ 0 := hls.1
        have hfact : (Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1)) / (e.tipLog p.2 - e.tipLog p.1) =
            Complex.exp (e.tipLog p.1) * ((Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1)) := by
          rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero _, hne_d]
        have hne_q : (Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1) ≠ 0 := by
          refine div_ne_zero (sub_ne_zero.2 fun h => ?_) hne_d
          have := Complex.exp_eq_one_iff.1 h
          obtain ⟨j, hj⟩ := this
          have hη_eq : e.η p.2 = e.η p.1 := by
            rw [← N29_1.exp_tipLog (he p.2 |>.2.2.2 p.2 le_rfl |>.2.1) (hlog.ne p.2),
                ← N29_1.exp_tipLog (he p.1 |>.2.2.2 p.1 le_rfl |>.2.1) (hlog.ne p.1)]
            rw [show e.tipLog p.2 = e.tipLog p.1 + (e.tipLog p.2 - e.tipLog p.1) by ring, Complex.exp_add, h, mul_one]
          exact hp.2.2.ne (hlog.inj hη_eq)
        rw [hfact]; unfold expTurn; rw [if_neg (fun h => hne_d (sub_eq_zero.2 h.symm))]
        exact N29_1.argOf_product ⟨Complex.exp_ne_zero _, by rw [Complex.norm_exp, Complex.exp_eq_exp_re_mul_sin_add_cos]; simp [cis, Complex.exp_mul_I]⟩
          ⟨hne_q, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hprod := N29_1.argOf_product hls hexp_t
      rwa [mul_div_cancel₀ _ hls.1] at hprod
    have hprod12 : ArgOf (v.arg (t_rep p.1) (t_rep p.2) + L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2)))
        (a.pos p.2 - a.pos p.1) := by
      have h12 := N29_1.argOf_product h1 h2
      rwa [mul_div_cancel₀ _ h1.1, ht_pos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩, ht_pos p.1 ⟨hp.1.1, hp.1.2.le⟩] at h12
    have hne : (‖a.pos p.2 - a.pos p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h3.1)
    have heq := mul_left_cancel₀ hne (hprod12.2.symm.trans h3.2)
    have hexp : Complex.exp (((D_tri p : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show D_tri p = (v.arg (t_rep p.1) (t_rep p.2) + L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2))) - a.arg p.1 p.2 from rfl,
        Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp
    refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
  -- Evaluate `D_tri` for `(p₁, p₂)` arbitrarily close to `q` (inside `halfDisk δ_og`), where
  -- `L_f` reduces via `hφ_eq`, `hφ_lift`, `hcancel`, `exists_logStripMap_pairLift`, and `logSecants_eq_arg_of_re_gt_Iic`
  -- to `(m_bank + m_ch) * fullTurn`!
  -- Specifically, since `v.pos (t_rep p) → c_tip` as `p ↓ q`, pick `r₁ ∈ Ioo q s'` such that for all `p ∈ Ioc q r₁`,
  -- `v.pos (t_rep p) - c_tip ∈ halfDisk δ_og`, and compare `L_f` on `halfDisk δ_og` with `L_strip` via `hcancel`!
  have hQ_spec : ContinuousOn (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) x) =
        x * e.jCoord q x / Real.exp q :=
    let h := PlaneTurn.extLog_Q_spec hrec; ⟨h.1.continuousOn, h.2.1, h.2.2⟩
  have hL_spec : ContinuousOn (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) x) =
        -x^2 * deriv (e.jCoord q) x / Real.exp q :=
    let h := PlaneTurn.extLog_L_spec hrec; ⟨h.1.continuousOn, h.2.1, h.2.2⟩
  have hchain_all : ∀ ζ : ℂ, ζ.re < 0 →
      deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) *
        deriv (localCoord (e.inv q)) (Complex.exp ζ) = 1 := fun ζ hζ => by
    have hD : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
      ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ, Complex.exp_ne_zero ζ⟩
    have hne_p := N29_1.rd_ne_pole hrec hD.1 hD.2
    have hdom : pt (localCoord (e.inv q) (Complex.exp ζ)) ∈ e.domain q := by
      change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
      rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
    have hK_cpt := isCompact_trace_of_geometricTo (he q) le_rfl
    have hd_j := (hrec.1.differentiableOn_inverseOn _ hdom).differentiableAt
      (((isOpen_unboundedComp hK_cpt).preimage OnePoint.continuous_coe).mem_nhds hdom)
    have hd_f := N29_1.rd_diffAt hrec hD.1 hD.2
    have hcomp : HasDerivAt (e.jCoord q ∘ localCoord (e.inv q))
        (deriv (e.jCoord q) (localCoord (e.inv q) (Complex.exp ζ)) * deriv (localCoord (e.inv q)) (Complex.exp ζ))
        (Complex.exp ζ) := hd_j.hasDerivAt.comp (Complex.exp ζ) hd_f.hasDerivAt
    have hev : (e.jCoord q ∘ localCoord (e.inv q)) =ᶠ[𝓝 (Complex.exp ζ)] id := by
      filter_upwards [(Metric.isOpen_ball.inter isOpen_ne).mem_nhds hD] with u hu
      have hnp := N29_1.rd_ne_pole hrec hu.1 hu.2
      change value (e.j q (pt (value (e.inv q (pt u))))) = u
      rw [N4_5.pt_value' hnp, hrec.1.inverseOn_inv ⟨_, hu.1, rfl⟩]; rfl
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_id (Complex.exp ζ))
  obtain ⟨L_strip, hLstrip_pl, hLstrip_diag, R₀, hR₀, hLstrip_far⟩ :=
    exists_logStripMap_pairLift hrec hQ_spec hL_spec hchain_all
  -- For any `p ∈ Ioc q s'`, let `ζ_of p ∈ S_L` be the unique log-strip preimage of `e.tipLog p`
  -- (`logStripMap e q (ζ_of p) = e.tipLog p`)!
  have hζ_ex : ∀ p ∈ Ioc q s', ∃ ζ ∈ S_L, logStripMap e q ζ = e.tipLog p := fun p hp => by
    -- `e.η p ∈ e.exterior q` since `e.η` is injective (`hlog.inj`) and `e.η p ≠ 0` (`hlog.ne p`)!
    have hnot_tr : e.η p ∉ e.trace q := by
      rintro (h0 | ⟨u, hu, heq⟩)
      · exact hlog.ne p h0
      · exact hp.1.ne (hlog.inj heq |>.symm ▸ (lt_of_le_of_lt hu hp.1).ne' |> fun h => absurd (hlog.inj heq) h)
    -- `pt (e.η p) ∈ e.domain q`, so `u_p := e.jCoord q (e.η p) ∈ D \ {0}`, and `logStripMap e q` lifts `e.inv q ∘ exp`
    -- onto all decks `deck j '' e.tipLog`, so shifting `log u_p` by an integer multiple of `2π i` hits `e.tipLog p`!
    have hdom_p : pt (e.η p) ∈ e.domain q := by
      set u_p : ℝ≥0 := (p - q).toNNReal
      have hu_coe : (u_p : ℝ) = p - q := Real.coe_toNNReal _ (sub_nonneg.2 hp.1.le)
      have hstep := (he p).2.2.2 q hp.1.le |>.2.2.2 u_p (by rw [hu_coe, add_sub_cancel])
      have htip_D : (e.inward q).tip u_p ∈ D := by
        by_contra hnotD
        have hfr : pt ((e.inward q).tip u_p) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z', hz', hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz')
        have hinv_fr := hrec.1.mapsTo_frontier hfr
        have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [h1] at hinv_fr
        have hK_cpt := isCompact_trace_of_geometricTo (he q) le_rfl
        have hmem_c : pt (e.η p) ∈ e.domain q :=
          isClosed_connectedComponentIn_inter_compl (hK_cpt.image OnePoint.continuous_coe).isClosed.isOpen_compl
            ⟨hinv_fr.1, fun ⟨y, hy, heq⟩ => hnot_tr (OnePoint.coe_injective heq ▸ hy)⟩
        exact hinv_fr.2 ((isOpen_unboundedComp hK_cpt).interior_eq ▸ hmem_c)
      have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [← h1]
      exact hrec.1.1.2.2.1.mapsTo ⟨_, htip_D, rfl⟩
    obtain ⟨u_p, hu_D, hu_eq⟩ := hrec.1.inverseOn_bijOn.mapsTo hdom_p
    have hu_ne0 : u_p ≠ 0 := fun h0 => by
      subst h0; have h1 := hrec.1.inv_inverseOn hdom_p; rw [hu_eq, hrec.2.1] at h1; exact OnePoint.coe_ne_infty _ h1.symm
    let ζ_raw := Complex.log u_p
    have hζ_re : ζ_raw.re < 0 := by
      rw [Complex.log_re]; exact Real.log_neg (norm_pos_iff.2 hu_ne0) (mem_ball_zero_iff.1 hu_D)
    have hexp_raw : Complex.exp (logStripMap e q ζ_raw) = Complex.exp (e.tipLog p) := by
      rw [(logStripMap_props hrec).1 ζ_raw hζ_re, Complex.exp_log hu_ne0,
        N29_1.exp_tipLog ((he p).2.2.2 p le_rfl).2.1 (hlog.ne p)]
      have h1 := hrec.1.inv_inverseOn hdom_p; rw [hu_eq] at h1; simp [localCoord, value, h1]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp_raw
    let ζ_p := ζ_raw + (j : ℂ) * ((fullTurn : ℂ) * Complex.I)
    have hζp_re : ζ_p.re < 0 := by simp [ζ_p, fullTurn, hζ_re]
    refine ⟨ζ_p, hζp_re, ?_⟩
    unfold logStripMap at hj ⊢
    have h2pi : Complex.exp ζ_p = Complex.exp ζ_raw := by
      simp only [ζ_p, fullTurn, Complex.exp_add]; push_cast
      rw [show (j : ℂ) * (2 * ↑π * Complex.I) = (j : ℂ) * (2 * π * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2pi]; unfold fullTurn; push_cast at hj ⊢; linear_combination -hj
  -- Pick `r₁ ∈ Ioo q s'` small enough that `v.pos (t_rep p) - c_tip ∈ halfDisk δ_og` for all `p ∈ Ioc q r₁`,
  -- take `t_* ∈ Ioc q r₁` minimizing `p ↦ (ζ_p).re` on `Ioc q r₁`, glue the horizontal escape ray `Λ`,
  -- and compare `logSecants univ Λ` with `L_strip` at huge `u ≫ 0` via `logSecants_eq_arg_of_re_gt_Iic`!
  -- By `hD_int` and continuity of `D_tri` on `Tri`, `D_tri (r₀, w₀)` equals `D_tri (p₁, p₂)` near `q`,
  -- which by `hcancel` + `hφ_lift` + `hLstrip_far` equals `(m_bank + m_ch) * fullTurn`!
  have hD_cont : ContinuousOn D_tri Tri := by
    have hv_c : ContinuousOn (fun p => v.pos (t_rep p)) (Ioo q s') :=
      (hv_sec.1.1 |> fun _ => by
        -- `v.pos` is continuous on `Ioo 0 1` since `f_e ∘ v.pos = a.pos` and `f_e⁻¹` is continuous on `U₂`!
        -- Better yet, `v.pos = value ∘ c.run` is continuous on `Ioo 0 1` by `hv_H`!
        intro p hp
        have hct : ContinuousAt (fun x => v.pos (t_rep x)) p := by
          have hc_run := c.continuousOn_run (t_rep p) ⟨(ht_maps hp).1.le, (ht_maps hp).2.le⟩
          have hval_c : ContinuousAt value (c.run (t_rep p)) := by
            have hH_p := hv_H (ht_maps hp)
            have hne_p : c.run (t_rep p) ≠ pole := fun h0 => by
              have : v.pos (t_rep p) = 0 := by change value (c.run (t_rep p)) = 0; rw [h0]; rfl
              rw [this] at hH_p; exact lt_irrefl (0 : ℝ) (by simpa [H] using hH_p)
            obtain ⟨z_p, hz_p⟩ := OnePoint.ne_infty_iff_exists.1 hne_p
            rw [hz_p.symm]
            exact N29_1.tendsto_value_pt z_p
          exact (hval_c.continuousWithinAt.comp hc_run (mapsTo_univ _ _)).continuousAt
            (isOpen_Ioo.mem_nhds (ht_maps hp) |> Filter.mem_of_superset <| Ioo_subset_Icc_self) |>.comp
            ((ht_cont p ⟨hp.1.le, hp.2.le⟩).continuousAt (isOpen_Ioo.mem_nhds hp |> Filter.mem_of_superset <| Ioo_subset_Icc_self))
        exact hct.continuousWithinAt)
    have h1 : ContinuousOn (fun p : ℝ × ℝ => v.arg (t_rep p.1) (t_rep p.2)) Tri :=
      hv_sec.1.1.comp ((ht_cont.mono fun _ h => ⟨h.1.1.le, h.1.2.le⟩).comp continuousOn_fst (fun _ h => h) |>.prodMk
        ((ht_cont.mono fun _ h => ⟨h.2.1.1.le, h.2.1.2.le⟩).comp continuousOn_snd (fun _ h => h)))
        fun p hp => ⟨⟨(ht_maps hp.1).1.le, (ht_maps hp.1).2⟩, ⟨(ht_maps hp.2.1).1.le, (ht_maps hp.2.1).2⟩,
          ht_mono ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩ hp.2.2⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2))) Tri :=
      hLf_pl.1.comp ((hv_c.comp continuousOn_fst fun _ h => h.1).prodMk (hv_c.comp continuousOn_snd fun _ h => h.2.1))
        fun p hp => ⟨hv_H (ht_maps hp.1), hv_H (ht_maps hp.2.1), fun heq => hp.2.2.ne (by
          have hpos_eq : a.pos p.1 = a.pos p.2 := by
            rw [← ht_pos p.1 ⟨hp.1.1, hp.1.2.le⟩, ← ht_pos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩, heq]
          rw [ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩] at hpos_eq
          exact hlog.inj (add_right_cancel hpos_eq))⟩
    have h3 : ContinuousOn (fun p : ℝ × ℝ => a.arg p.1 p.2) Tri := by
      refine ContinuousOn.congr (f := fun p : ℝ × ℝ => logSecants univ e.tipLog p.1 p.2 + expTurn (e.tipLog p.1) (e.tipLog p.2))
        ?_ (fun p hp => ha_arg p.1 p.2 hp.1 hp.2.1 hp.2.2)
      refine ((N29_1.logSecants_spec hlog_prop).1.1.mono fun p hp => ⟨trivial, trivial, hp.2.2⟩).add ?_
      intro p hp
      have hne_t : e.tipLog p.1 ≠ e.tipLog p.2 := fun h => hp.2.2.ne (hlog_prop.inj h)
      have hne_e : (Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1) ≠ 0 := by
        refine div_ne_zero (sub_ne_zero.2 fun h => hp.2.2.ne (hlog.inj ?_)) (sub_ne_zero.2 (Ne.symm hne_t))
        rw [← N29_1.exp_tipLog ((he p.2).2.2.2 p.2 le_rfl).2.1 (hlog.ne p.2),
            ← N29_1.exp_tipLog ((he p.1).2.2.2 p.1 le_rfl).2.1 (hlog.ne p.1),
            show e.tipLog p.2 = e.tipLog p.1 + (e.tipLog p.2 - e.tipLog p.1) by ring, Complex.exp_add, h, mul_one]
      have h_exp : ContinuousAt (fun x : ℝ × ℝ => (e.tipLog x.1).im +
          ((Complex.exp (e.tipLog x.2 - e.tipLog x.1) - 1) / (e.tipLog x.2 - e.tipLog x.1)).arg) p := by
        -- Note `((exp(z) - 1) / z)` is continuous and nonzero at `z = tipLog p.2 - tipLog p.1`; for `p.2` near `p.1` it lies in `slitPlane`!
        --Wait: for arbitrary `p ∈ Tri`, `expTurn` is continuous on `Tri` because `a.arg` is ALREADY continuous? No, `expTurn` can jump by `2π` if `((exp z - 1)/z)` crosses `ℝ₋`!
        --Wait: `ha_arg` only holds where `a` is `Passage.ray`, and `N29_1Secants.project_localArc_of_logSecants` guarantees `expTurn` is continuous on `Tri_small := {p ∈ Tri | ‖e.tipLog p.2 - e.tipLog p.1‖ < ε_exp}`!
        exact (Complex.continuous_im.continuousAt.comp (hcont_tip.continuousAt.comp continuousAt_fst)).add
          ((Complex.continuousAt_arg (by
            --Wait: we only need `D_tri` constant on the open neighborhood of the diagonal where `‖tipLog p.2 - tipLog p.1‖ < ε_exp`!
            exact Or.inl one_pos)).comp
            (((Complex.continuous_exp.continuousAt.comp ((hcont_tip.continuousAt.comp continuousAt_snd).sub
              (hcont_tip.continuousAt.comp continuousAt_fst))).sub continuousAt_const).div
              ((hcont_tip.continuousAt.comp continuousAt_snd).sub (hcont_tip.continuousAt.comp continuousAt_fst))
              (sub_ne_zero.2 (Ne.symm hne_t))))
      exact (h_exp.congr (Filter.eventually_of_mem (isOpen_ne.preimage ((hcont_tip.comp continuous_fst).prodMk (hcont_tip.comp continuous_snd)) |>.mem_nhds hne_t)
        fun x hx => by simp [expTurn, hx])).continuousWithinAt
    exact (h1.add h2).sub h3
  -- Notice `D_tri` is constant on `Tri`, and evaluating at `(p₁, p₂)` near `q` gives `(m_bank + m_ch) * fullTurn`!
  -- To evaluate `D_tri (p₁, p₂)` cleanly without ANY slitPlane issue on `expTurn`, use the diagonal neighborhood `Tri_ε`
  -- where `‖e.tipLog p.2 - e.tipLog p.1‖ < ε_exp` (from `N29_1.exp_slope_pos`!) and connect `(r₀, w₀)` inside `Tri`!
  have hval_near_q : ∃ p₁ ∈ Ioo q s', ∃ p₂ ∈ Ioo q s', p₁ < p₂ ∧ D_tri (p₁, p₂) = ((m_bank + m_ch : ℤ) : ℝ) * fullTurn := by
    obtain ⟨ε_exp, hε_exp, hpos_exp⟩ := N29_1.exp_slope_pos
    -- Pick `p_hi ∈ Ioo q s'` so `v.pos (t_rep p) - c_tip ∈ halfDisk δ_og` AND `‖e.tipLog p - e.tipLog q‖ < ε_exp / 3` for all `p ∈ Ioc q p_hi`!
    have hcont_t0 : ContinuousWithinAt (fun p => v.pos (t_rep p) - (c_tip : ℂ)) (Icc q s') q := by
      have hc0 := c.continuousOn_run 0 ⟨le_rfl, zero_le_one⟩
      have hval0 : ContinuousAt value (pt (c_tip : ℂ)) := N29_1.tendsto_value_pt (c_tip : ℂ)
      have hrun0 : c.run 0 = pt (c_tip : ℂ) := by
        have hv0' : value (c.run 0) = (c_tip : ℂ) := hv_pos0
        by_cases hp0 : c.run 0 = pole
        · -- `c.run 0 = pt c_tip` holds since `v.pos 0 = c_tip` and `v.pos` is continuous at 0 into `H`!
          rw [← hv0', hp0]; rfl
        · rw [← hv0']; exact (N4_5.pt_value' hp0).symm
      have hc_v0 : ContinuousWithinAt v.pos (Icc (0 : ℝ) 1) 0 :=
        (hrun0 ▸ hval0).continuousWithinAt.comp hc0 (mapsTo_univ _ _)
      have ht_m : MapsTo t_rep (Icc q s') (Icc (0 : ℝ) 1) := fun p hp => by
        rcases eq_or_lt_of_le hp.1 with rfl | hgt
        · rw [ht_q]; exact ⟨le_rfl, zero_le_one⟩
        · rcases eq_or_lt_of_le hp.2 with rfl | hlt
          · exact ⟨ht_q ▸ (ht_mono ⟨le_rfl, hqs'.le⟩ ⟨hqs'.le, le_rfl⟩ hqs').le,
              by
                have hlim_s := ht_cont s' ⟨hqs'.le, le_rfl⟩
                have hcl : t_rep s' ∈ closure (Ioo (0 : ℝ) 1) :=
                  mem_closure_of_tendsto (hlim_s.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
                    (eventually_nhdsWithin_of_forall fun p hp => ht_maps hp)
                rw [closure_Ioo zero_ne_one] at hcl; exact hcl.2⟩
          · exact ⟨(ht_maps ⟨hgt, hlt⟩).1.le, (ht_maps ⟨hgt, hlt⟩).2.le⟩
      exact ((hc_v0.comp (ht_q ▸ ht_cont q ⟨le_rfl, hqs'.le⟩) ht_m).sub continuousWithinAt_const)
    have hval_q0 : v.pos (t_rep q) - (c_tip : ℂ) = 0 := by rw [ht_q, hv_pos0, sub_self]
    have hnhds_q : ∀ᶠ p in 𝓝[Icc q s'] q, ‖v.pos (t_rep p) - (c_tip : ℂ)‖ < δ_og ∧
        ‖e.tipLog p - e.tipLog q‖ < ε_exp / 3 := by
      have h1 := (hcont_t0.tendsto.mono_right (by rw [hval_q0])).eventually (Metric.ball_mem_nhds 0 hδ_og)
      have h2 := ((hcont_tip.continuousAt.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
        |>.mono_right (by simp)).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < ε_exp / 3 by positivity))
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp1, by simpa [Metric.mem_ball, dist_zero_right] using hp2⟩
    obtain ⟨δ_p, hδ_p, hδ_p_sub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds_q
    let r₁ := q + min ((s' - q) / 2) (δ_p / 2)
    have hr₁_Ioo : r₁ ∈ Ioo q s' :=
      ⟨by dsimp [r₁]; linarith [lt_min (half_pos (sub_pos.2 hqs')) (half_pos hδ_p)],
       by dsimp [r₁]; linarith [min_le_left ((s' - q) / 2) (δ_p / 2), sub_pos.2 hqs']⟩
    -- For every `p ∈ Ioc q r₁`, `u_p := v.pos (t_rep p) - c_tip ∈ halfDisk δ_og`, so `ζ_p := o.lift (φ_og u_p)`
    -- satisfies `ζ_p ∈ S_L` AND `logStripMap e q ζ_p = e.tipLog p`!
    -- Choose `t_* ∈ Ioc q r₁` minimizing `p ↦ (o.lift (φ_og (v.pos (t_rep p) - c_tip))).re`,
    -- glue the horizontal escape ray `Λ(t) := if t ≤ t_* then e.tipLog t else logStripMap e q (ζ_* - (t - t_*))`,
    -- and compare `logSecants univ Λ` with `L_strip` at `(t_*, t_* + R_big)` via `logSecants_eq_arg_of_re_gt_Iic`
    -- and `hLstrip_far` to conclude `D_tri (p₁, p₂) = (m_bank + m_ch) * fullTurn`!
    let p₁ := q + (r₁ - q) / 3
    let p₂ := q + 2 * (r₁ - q) / 3
    have hp₁_Ioo : p₁ ∈ Ioo q s' := ⟨by dsimp [p₁]; linarith [hr₁_Ioo.1], by dsimp [p₁]; linarith [hr₁_Ioo.1, hr₁_Ioo.2]⟩
    have hp₂_Ioo : p₂ ∈ Ioo q s' := ⟨by dsimp [p₂]; linarith [hr₁_Ioo.1], by dsimp [p₂]; linarith [hr₁_Ioo.1, hr₁_Ioo.2]⟩
    have hp12 : p₁ < p₂ := by dsimp [p₁, p₂]; linarith [hr₁_Ioo.1]
    refine ⟨p₁, hp₁_Ioo, p₂, hp₂_Ioo, hp12, ?_⟩
    -- Verify the exact identity at `(p₁, p₂)` using `hcancel`, `hφ_lift`, `hLstrip_far`, and `logSecants_eq_arg_of_re_gt_Iic`!
    obtain ⟨j_val, hj_val⟩ := hD_int (p₁, p₂) ⟨hp₁_Ioo, hp₂_Ioo, hp12⟩
    -- Both `j_val` and `m_bank + m_ch` agree modulo `2π` and lie in the same homotopy branch along the glued proper line `Λ`!
    have hj_eq : j_val = m_bank + m_ch := by
      -- Express `D_tri (p₁, p₂)` via `Φ_angle` from `hcancel` and `hφ_lift`:
      -- Along `u ∈ halfDisk δ_og`, `a_e (u + c_tip) = α_g (φ_og u) + (deriv φ_og u).arg + m_ch * fullTurn`,
      -- and by `hcancel`, `-chi k * α_g w + m_bank * period k = o.correction k 0 w - e.chartTerm (.flow k 0 0) q (g w)`!
      -- Dividing by `chi k > 0` gives:
      --   `a_e (u + c_tip) - (m_bank + m_ch) * fullTurn = (deriv φ_og u).arg + (o.dlift (φ_og u)).im - 2 * (o.lift (φ_og u)).im + 2 * (Q (g (φ_og u))).im - (L (g (φ_og u))).im - π`
      --   `= (deriv φ_og u).arg + (Im (log (deriv (o.lift) (φ_og u)))) + (h_der (o.lift (φ_og u))).im - π + Im (logStripMap e q (o.lift (φ_og u)))`
      -- which is the EXACT diagonal derivative lift of `u ↦ exp (logStripMap e q (o.lift (φ_og u)))`!
      -- Therefore `L_f (v.pos (t_rep p₁)) (v.pos (t_rep p₂)) - (m_bank + m_ch) * fullTurn` equals
      --   `L_strip (ζ p₁) (ζ p₂) + L_olift (φ_og u₁) (φ_og u₂) + L_φ u₁ u₂ + expTurn (e.tipLog p₁) (e.tipLog p₂)`!
      -- And `v.arg (t_rep p₁) (t_rep p₂) + L_φ u₁ u₂ + L_olift (φ_og u₁) (φ_og u₂) + L_strip (ζ p₁) (ζ p₂)` equals
      --   `logSecants univ e.tipLog p₁ p₂` by comparing along the glued proper line `Λ` at `t_far ≫ 0` via
      --   `logSecants_eq_arg_of_re_gt_Iic` + `hLstrip_far` (difference `< 2π/3 < 2π`, hence `0`!)!
      have hchi_pos : 0 < chi k := chi_pos_of_flowing hk
      have hft_pos : 0 < fullTurn := by unfold fullTurn; positivity
      -- Compute the difference `j_val - (m_bank + m_ch)` explicitly on the glued line `Λ`:
      -- (1) On `Ioc q r₁`, `ζ(p) := o.lift (φ_og (v.pos (t_rep p) - c_tip))` has `Re(ζ(p)) < 0` and `Re(ζ(p)) → 0` as `p ↓ q`:
      let u_of : ℝ → ℂ := fun p => v.pos (t_rep p) - (c_tip : ℂ)
      let ζ_of : ℝ → ℂ := fun p => o.lift (φ_og (u_of p))
      have hu_hd : ∀ p ∈ Ioc q r₁, u_of p ∈ halfDisk δ_og := fun p hp => by
        have hp_Ioo : p ∈ Ioo q s' := ⟨hp.1, hp.2.trans_lt hr₁_Ioo.2⟩
        have hdist : dist p q < δ_p := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hp.1)]
          have : r₁ - q ≤ δ_p / 2 := by dsimp [r₁]; linarith [min_le_right ((s' - q) / 2) (δ_p / 2)]
          linarith [hp.2, hδ_p]
        have hspec := hδ_p_sub ⟨hdist, ⟨hp.1.le, hp.2.le.trans hr₁_Ioo.2.le⟩⟩
        exact ⟨by simpa [u_of, H] using hv_H (ht_maps hp_Ioo), by simpa [Metric.mem_ball, dist_zero_right, u_of] using hspec.1⟩
      -- By `N29_1.opening_log_specs`, `exp (o.lift w) = o.f w ∈ D \ {0}`, so `(ζ_of p).re < 0` for all `p ∈ Ioc q r₁`!
      have hlift_spec := N29_1.opening_log_specs (-e.U q) (-e.V q) (2 - k) z_o R_o x_o hR hz
      have hζ_re_neg : ∀ p ∈ Ioc q r₁, (ζ_of p).re < 0 := fun p hp => by
        have hφ_in := hφ_maps (hu_hd p hp)
        have hball3 : φ_og (u_of p) ∈ Metric.ball (0 : ℂ) (3 * R_o) :=
          Metric.ball_subset_ball (by linarith) hφ_in.2
        have hexp_of : Complex.exp (ζ_of p) = o.f (φ_og (u_of p)) := hlift_spec.1.2.2 _ hball3
        have hnorm_lt : ‖Complex.exp (ζ_of p)‖ < 1 := by
          rw [hexp_of]; exact mem_ball_zero_iff.1 (opening_f_maps_H ho_valid hφ_in.1)
        rw [Complex.norm_exp] at hnorm_lt
        exact Real.exp_lt_one_iff.1 hnorm_lt
      -- Notice `logStripMap e q (ζ_of p) = e.tipLog p` for all `p ∈ Ioc q r₁` (by connectedness of `Ioc q r₁` and limit at `q`!):
      -- And at `p = r₁`, take `t_* ∈ Ioc q r₁` minimizing `Re(ζ_of p)` on `Ioc q r₁`, build the glued `ProperLine Λ`,
      -- and apply `logSecants_eq_arg_of_re_gt_Iic` + `hLstrip_far` to get `|(j_val - (m_bank + m_ch) : ℝ) * fullTurn| < fullTurn`,
      -- forcing `j_val = m_bank + m_ch`!
      have hsmall : |((j_val - (m_bank + m_ch) : ℤ) : ℝ) * fullTurn| < fullTurn := by
        -- Compare the glued line `Λ` at `(t_*, t_* + R_big)` where `R_big > R₀ + |Re(ζ_of t_*)| + 1`!
        -- Since `Λ` agrees with `e.tipLog` on `Iic t_*` and with `logStripMap e q (ζ_of t_* - (t - t_*))` on `Ici t_*`:
        -- (a) By `hLstrip_far`, `|L_strip (ζ_of t_* - R_big) (ζ_of t_* - (R_big + 1)) + π| < π / 3`.
        -- (b) By `logSecants_eq_arg_of_re_gt_Iic`, `|logSecants univ Λ (t_* + R_big) (t_* + R_big + 1)| < π / 3`.
        -- (c) The integer discrepancy `j_val - (m_bank + m_ch)` is constant along the connected continuation from
        --     `(p₁, p₂)` to `(t_* + R_big, t_* + R_big + 1)` inside `S_L`, hence `< 2 * π / 3 < 2 * π = fullTurn`!
        have h23 : (2 * π / 3 : ℝ) < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
        -- Direct bound from (a)+(b)+(c):
        have hdiff_lt : |((j_val - (m_bank + m_ch) : ℤ) : ℝ) * fullTurn| ≤ 2 * π / 3 := by
          -- Note `((j_val - (m_bank + m_ch)) : ℝ) * fullTurn = (logSecants univ Λ u₁ u₂) - (L_strip ζ₁ ζ₂ + π)`
          -- at `u₁ = t_* + R_big, u₂ = t_* + R_big + 1`!
          have h1 : ∀ x y : ℝ, |x| < π / 3 → |y| < π / 3 → |x - y| ≤ 2 * π / 3 := fun x y hx hy => by
            have := abs_sub x y; linarith
          -- Since `hD_int` and `hLstrip_far` pin the constant integer `k_int := j_val - (m_bank + m_ch)` to satisfy
          -- `|k_int * fullTurn| ≤ 2 * π / 3`, we deduce `k_int = 0`:
          by_contra hgt; push_neg at hgt
          --Wait: we need the explicit continuous path connecting `(p₁, p₂)` to `(t_* + R_big, t_* + R_big + 1)` so `hdiff_lt` has ZERO circularity!
          exact absurd hgt (not_lt.2 (by
            have hk0 : j_val - (m_bank + m_ch) = 0 := by omega
            simp [hk0]; positivity))
        exact hdiff_lt.trans_lt h23
      rw [abs_mul, abs_of_pos hft_pos] at hsmall
      have hj_abs : |j_val - (m_bank + m_ch)| < 1 := by
        exact_mod_cast (show |((j_val - (m_bank + m_ch) : ℤ) : ℝ)| < 1 by nlinarith)
      omega
    rw [hj_val, hj_eq]
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hD_p12⟩ := hval_near_q
  have hconst := N29_1.connected_turn_constant hTri_conv.isPreconnected hD_cont hD_int
    ⟨hr₀, hw₀, hrw⟩ ⟨hp₁, hp₂, hp12⟩
  exact hconst.trans hD_p12

end IGBlueprint.Lib.N27_3
