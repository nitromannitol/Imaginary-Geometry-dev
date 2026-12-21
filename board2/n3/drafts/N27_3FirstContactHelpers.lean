import IGBlueprint.Lib.N27_3ChartLaunch
import IGBlueprint.Lib.N27_3BankHeights
import IGBlueprint.Lib.N27_3Regime4
import IGBlueprint.Lib.N27_3PocketChart
import IGBlueprint.Lib.N27_3GateAlgebra
import IGBlueprint.Lib.N27_3PersistenceComplete
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1OpeningBank
import IGBlueprint.Lib.N29_1BankIncrement
import IGBlueprint.Lib.N29_1BankPartition
import IGBlueprint.Lib.N29_1CutBankCovariance
import IGBlueprint.Lib.N29_1BankBias
import IGBlueprint.Lib.N29_2ActualShift
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N28_3AbsoluteUniform
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N22_1CenterVariance
import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N24_4Stationary
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N1_1Aut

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
      Tendsto (fun ζ => (logStripMap e q ζ).re) (Filter.comap Complex.re atBot) atTop ∧
      (∃ R₀ > 0, (∀ ζ : ℂ, ζ.re < -R₀ → ‖deriv (logStripMap e q) ζ - (-1)‖ < 1 / 2) ∧
        ∀ ζ₁ ∈ S_L, ∀ ζ₂ ∈ S_L, ζ₁ ≠ ζ₂ → ζ₁.re < -R₀ → ζ₂.re < -R₀ →
          |L_strip ζ₁ ζ₂ + π| < π / 3 ∧
          |((logStripMap e q ζ₂ - logStripMap e q ζ₁) / (-(ζ₂ - ζ₁))).arg| < π / 3) := by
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
      fun z hz w hw hne => ⟨?_, hsym z hz w hw⟩⟩, fun ζ hζ => ?_, ?_, ?_⟩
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
  · -- `(logStripMap e q ζ).re → +∞` as `ζ.re → -∞`:
    have hB_lim : Tendsto (fun ζ => N29_1.diskB q (e.inv q) (Complex.exp ζ)) (Filter.comap Complex.re atBot) (𝓝 1) := by
      have hc0 := (N29_1.diskB_continuousAt_zero hrec (Or.inl rfl)).tendsto
      have hexp0 : Tendsto Complex.exp (Filter.comap Complex.re atBot) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Complex.norm_exp] using Real.tendsto_exp_atBot.comp tendsto_comap
      simpa [N29_1.diskB] using hc0.comp hexp0
    have hre_ge : ∀ᶠ ζ in Filter.comap Complex.re atBot,
        q - ζ.re - Real.log 2 ≤ (logStripMap e q ζ).re := by
      filter_upwards [hB_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
        Filter.preimage_mem_comap (eventually_lt_atBot (0 : ℝ))] with ζ hB hζ0
      have hne : Complex.exp ζ ≠ 0 := Complex.exp_ne_zero ζ
      have h1 : 1 / 2 ≤ ‖N29_1.diskB q (e.inv q) (Complex.exp ζ)‖ := by
        have := Metric.mem_ball.1 hB; rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le (1 : ℂ) (N29_1.diskB q (e.inv q) (Complex.exp ζ))]
      rw [N29_1.diskB_of_ne hne, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_exp, ← hexp_eq ζ hζ0, Complex.norm_exp] at h1
      have hle_exp : Real.exp (q - ζ.re - Real.log 2) ≤ Real.exp (logStripMap e q ζ).re := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log two_pos]
        have hpos_m : 0 < Real.exp (-q) * Real.exp ζ.re := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        have h2 : (1 / 2 : ℝ) / (Real.exp (-q) * Real.exp ζ.re) ≤ Real.exp (logStripMap e q ζ).re :=
          (div_le_iff₀' hpos_m).2 h1
        have h3 : (1 / 2 : ℝ) / (Real.exp (-q) * Real.exp ζ.re) = Real.exp q / Real.exp ζ.re / 2 := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
        linarith
      exact Real.exp_le_exp.1 hle_exp
    refine tendsto_atTop_mono' _ hre_ge ?_
    have hlin : Tendsto (fun r : ℝ => q - r - Real.log 2) atBot atTop :=
      (Filter.Tendsto.const_add q tendsto_neg_atBot_atTop).atTop_add tendsto_const_nhds
    exact hlin.comp tendsto_comap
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
    refine ⟨R₀, by positivity, fun ζ hζ => (hfar_ok ζ hζ).1, fun ζ₁ hζ₁ ζ₂ hζ₂ hne h1 h2 => ?_⟩
    -- On the convex half-plane `{ζ | ζ.re < -R₀}`, `Q_sec (ζ₁, ζ₂) ∈ ball (-1) (1/2)`, so `L_strip ζ₁ ζ₂ + π ∈ (-π/3, π/3)`!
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
    have harg_12 := harg_lt (ζ₁, ζ₂) ⟨h1, h2⟩
    have hq_eq : -Q_sec (ζ₁, ζ₂) = (logStripMap e q ζ₂ - logStripMap e q ζ₁) / (-(ζ₂ - ζ₁)) := by
      dsimp only [Q_sec]; rw [if_neg hne]; ring
    exact ⟨by rw [hdiff_zero (ζ₁, ζ₂) ⟨h1, h2⟩]; exact harg_12, by rwa [← hq_eq]⟩

/-- Removing one point from a connected open set in `ℂ` leaves it preconnected. -/
theorem isPreconnected_open_sdiff_singleton {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (z₀ : ℂ) :
    IsPreconnected (U \ {z₀}) := by
  by_cases hz : z₀ ∈ U
  · intro A B hAo hBo hcov ⟨a, haU, haA⟩ ⟨b, hbU, hbB⟩
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    let A₀ : Set ℂ := A \ {z₀}
    let B₀ : Set ℂ := B \ {z₀}
    have hA₀o : IsOpen A₀ := hAo.inter isOpen_compl_singleton
    have hB₀o : IsOpen B₀ := hBo.inter isOpen_compl_singleton
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz
    have hball_sub : Metric.ball z₀ r \ {z₀} ⊆ A₀ ∪ B₀ := fun w hw => by
      rcases hcov ⟨hball hw.1, hw.2⟩ with hA | hB
      · exact Or.inl ⟨hA, hw.2⟩
      · exact Or.inr ⟨hB, hw.2⟩
    have hball_disj : ((Metric.ball z₀ r \ {z₀}) ∩ (A₀ ∩ B₀)) = ∅ := by
      ext w; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false, A₀, B₀]
      rintro ⟨⟨hwB, hwne⟩, ⟨hwA, _⟩, ⟨hwBo, _⟩⟩
      have : w ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨⟨hball hwB, hwne⟩, hwA, hwBo⟩
      rw [hdisj] at this; exact this
    have hball_ne : (Metric.ball z₀ r \ {z₀}).Nonempty :=
      ⟨z₀ + ((r / 2 : ℝ) : ℂ), by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr,
       fun h => by
         have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
         linarith [Complex.ofReal_eq_zero.1 this]⟩
    have hball_side : Metric.ball z₀ r \ {z₀} ⊆ A₀ ∨ Metric.ball z₀ r \ {z₀} ⊆ B₀ := by
      by_cases h1 : ((Metric.ball z₀ r \ {z₀}) ∩ A₀).Nonempty
      · by_cases h2 : ((Metric.ball z₀ r \ {z₀}) ∩ B₀).Nonempty
        · exfalso
          obtain ⟨w, hw⟩ := HarmRemovable.isPreconnected_ball_diff A₀ B₀ hA₀o hB₀o hball_sub h1 h2
          rw [hball_disj] at hw; exact hw
        · left; intro w hw; rcases hball_sub hw with hA | hB
          · exact hA
          · exact absurd ⟨w, hw, hB⟩ h2
      · right; intro w hw; rcases hball_sub hw with hA | hB
        · exact absurd ⟨w, hw, hA⟩ h1
        · exact hB
    rcases hball_side with hsideA | hsideB
    · obtain ⟨w, hwU, hwA', hwB'⟩ := hUc (A₀ ∪ Metric.ball z₀ r) B₀ (hA₀o.union Metric.isOpen_ball) hB₀o
        (fun w hw => by
          by_cases hweq : w = z₀
          · exact Or.inl (Or.inr (hweq ▸ Metric.mem_ball_self hr))
          · rcases hcov ⟨hw, hweq⟩ with hA | hB
            · exact Or.inl (Or.inl ⟨hA, hweq⟩)
            · exact Or.inr ⟨hB, hweq⟩)
        ⟨a, haU.1, Or.inl ⟨haA, haU.2⟩⟩ ⟨b, hbU.1, hbB, hbU.2⟩
      rcases hwA' with ⟨hwA, hwne⟩ | hwball
      · have : w ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨⟨hwU, hwne⟩, hwA, hwB'.1⟩
        rw [hdisj] at this; exact this
      · have hwA0 := hsideA ⟨hwball, hwB'.2⟩
        have : w ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨⟨hwU, hwB'.2⟩, hwA0.1, hwB'.1⟩
        rw [hdisj] at this; exact this
    · obtain ⟨w, hwU, hwA', hwB'⟩ := hUc A₀ (B₀ ∪ Metric.ball z₀ r) hA₀o (hB₀o.union Metric.isOpen_ball)
        (fun w hw => by
          by_cases hweq : w = z₀
          · exact Or.inr (Or.inr (hweq ▸ Metric.mem_ball_self hr))
          · rcases hcov ⟨hw, hweq⟩ with hA | hB
            · exact Or.inl ⟨hA, hweq⟩
            · exact Or.inr (Or.inl ⟨hB, hweq⟩))
        ⟨a, haU.1, haA, haU.2⟩ ⟨b, hbU.1, Or.inl ⟨hbB, hbU.2⟩⟩
      rcases hwB' with ⟨hwB, hwne⟩ | hwball
      · have : w ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨⟨hwU, hwne⟩, hwA'.1, hwB⟩
        rw [hdisj] at this; exact this
      · have hwB0 := hsideB ⟨hwball, hwA'.2⟩
        have : w ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨⟨hwU, hwA'.2⟩, hwA'.1, hwB0.1⟩
        rw [hdisj] at this; exact this
  · rwa [diff_singleton_eq_self hz]

/-- Local `PairLift` near `0` for any holomorphic map with `deriv f 0 = a * cis θ₀` (`a > 0`):
on a small ball `ball 0 δ`, the divided-difference angle stays within `π / 6` of `θ₀`. -/
theorem exists_small_pairLift {f : ℂ → ℂ} {r a θ₀ : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hd0 : deriv f 0 = (a : ℂ) * cis θ₀) :
    ∃ δ ∈ Ioc (0 : ℝ) r, ∃ L_loc : ℂ → ℂ → ℝ,
      InjOn f (Metric.ball (0 : ℂ) δ) ∧
      PairLift (Metric.ball (0 : ℂ) δ) f L_loc ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ w ∈ Metric.ball (0 : ℂ) δ, z ≠ w → |L_loc z w - θ₀| < π / 6) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, Tendsto (L_loc z) (𝓝[≠] z)
        (𝓝 (θ₀ + (deriv f z / ((a : ℂ) * cis θ₀)).arg))) := by
  let c₀ : ℂ := (a : ℂ) * cis θ₀
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') (Complex.exp_ne_zero _)
  have hd_c : ContinuousAt (fun z => deriv f z / c₀) 0 :=
    (((hf.deriv Metric.isOpen_ball).continuousOn 0 (Metric.mem_ball_self hr)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).div_const c₀
  have hval0 : deriv f 0 / c₀ = 1 := by rw [hd0, div_self hc₀_ne]
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.continuousAt_iff.1 hd_c (1 / 3) (by norm_num)
  let δ := min r δ₀
  have hδ : 0 < δ := lt_min hr hδ₀
  have hδ_le : δ ≤ r := min_le_left _ _
  have hder_b : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖deriv f z / c₀ - 1‖ < 1 / 3 := fun z hz => by
    have h1 := hδ₀_sub (lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_right _ _))
    rwa [hval0, dist_eq_norm] at h1
  let Q : ℂ → ℂ → ℂ := fun z w => ((f w - f z) / (w - z)) / c₀
  have hQ_int : ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ w ∈ Metric.ball (0 : ℂ) δ, z ≠ w →
      Q z w = ∫ t in (0 : ℝ)..1, deriv f (z + (t : ℂ) * (w - z)) / c₀ := fun z hz w hw hne => by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ Metric.ball (0 : ℂ) δ := fun t ht => by
      have h1 := convex_ball (0 : ℂ) δ hz hw (by linarith [ht.2]) ht.1 (by ring)
      convert h1 using 1; simp [Complex.real_smul]; ring
    have hgd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (z + (s : ℂ) * (w - z)))
          (deriv f (z + (t : ℂ) * (w - z)) * (w - z)) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball hδ_le (hseg t ht)))).hasDerivAt.comp t
        (by simpa using (hasDerivAt_const t z).add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)))
    have hint : IntervalIntegrable (fun t : ℝ => deriv f (z + (t : ℂ) * (w - z)) * (w - z)) volume 0 1 :=
      (((hf.deriv Metric.isOpen_ball).continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun t ht => Metric.ball_subset_ball hδ_le (hseg t (by rwa [uIcc_of_le zero_le_one] at ht)))).mul
        continuousOn_const).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hint
    rw [intervalIntegral.integral_mul_const] at hftc
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at hftc
    rw [intervalIntegral.integral_div, ← (eq_div_iff (sub_ne_zero.2 (Ne.symm hne))).2 hftc.symm]
  have hQ_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ w ∈ Metric.ball (0 : ℂ) δ, z ≠ w →
      ‖Q z w - 1‖ < 1 / 3 := fun z hz w hw hne => by
    rw [hQ_int z hz w hw hne]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ Metric.ball (0 : ℂ) δ := fun t ht => by
      have h1 := convex_ball (0 : ℂ) δ hz hw (by linarith [ht.2]) ht.1 (by ring)
      convert h1 using 1; simp [Complex.real_smul]; ring
    have hc_s : ContinuousOn (fun t : ℝ => deriv f (z + (t : ℂ) * (w - z)) / c₀) (Icc 0 1) :=
      ((hf.deriv Metric.isOpen_ball).continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun t ht => Metric.ball_subset_ball hδ_le (hseg t ht))).div_const c₀
    have hsub1 : (∫ t in (0 : ℝ)..1, deriv f (z + (t : ℂ) * (w - z)) / c₀) - 1 =
        ∫ t in (0 : ℝ)..1, (deriv f (z + (t : ℂ) * (w - z)) / c₀ - 1) := by
      rw [intervalIntegral.integral_sub (hc_s.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        intervalIntegrable_const]; simp
    rw [hsub1]
    obtain ⟨t_m, ht_m, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
      (continuous_norm.comp_continuousOn (hc_s.sub continuousOn_const))
    have hlt_m := hder_b _ (hseg t_m ht_m)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ‖deriv f (z + (t_m : ℂ) * (w - z)) / c₀ - 1‖)
      (fun t ht => by rw [uIoc_of_le zero_le_one] at ht; exact hmax ⟨ht.1.le, ht.2⟩)
    simpa using hle.trans_lt hlt_m
  have harg_small : ∀ u : ℂ, ‖u - 1‖ < 1 / 3 → 2 / 3 < u.re ∧ |u.arg| < π / 6 := fun u hu => by
    have hre : 2 / 3 < u.re := by
      have := (Complex.abs_re_le_norm (u - 1)).trans_lt hu
      rw [Complex.sub_re, Complex.one_re] at this; linarith [abs_lt.1 this]
    have him : |u.im| < 1 / 3 := by
      have := (Complex.abs_im_le_norm (u - 1)).trans_lt hu
      simpa using this
    refine ⟨hre, ?_⟩
    have hcos_gt : Real.cos (π / 6) < Real.cos u.arg := by
      rw [Complex.cos_arg (Or.inl (by linarith)), Real.cos_pi_div_six]
      have hpos_n : 0 < ‖u‖ := by linarith [Complex.abs_re_le_norm u, abs_of_pos (by linarith : (0 : ℝ) < u.re)]
      -- `u.re / ‖u‖ > √3 / 2` ↔ `4 * u.re^2 > 3 * (u.re^2 + u.im^2)` ↔ `u.re^2 > 3 * u.im^2`!
      -- Since `u.re > 2/3` and `|u.im| < 1/3`, `u.re^2 > 4/9 > 3/9 = 3 * (1/3)^2 > 3 * u.im^2`!
      have hsq : 3 * ‖u‖ ^ 2 < 4 * u.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have : u.im * u.im < 1 / 9 := by nlinarith [abs_lt.1 him]
        nlinarith
      rw [div_lt_div_iff₀ two_pos hpos_n]
      have hsq_pos : (Real.sqrt 3 * ‖u‖) ^ 2 < (2 * u.re) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hpos_n.le]
    by_contra hge; push_neg at hge
    have hcos_le : Real.cos u.arg ≤ Real.cos (π / 6) := by
      rw [← Real.cos_abs]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hge
    linarith
  have hinj : InjOn f (Metric.ball (0 : ℂ) δ) := fun z hz w hw heq => by
    by_contra hne
    have hre := (harg_small (Q z w) (hQ_ball z hz w hw hne)).1
    have hq0 : Q z w = 0 := by simp [Q, heq]
    rw [hq0, Complex.zero_re] at hre; linarith
  let L_loc : ℂ → ℂ → ℝ := fun z w => θ₀ + (Q z w).arg
  refine ⟨δ, ⟨hδ, hδ_le⟩, L_loc, hinj, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hQc : ContinuousOn (fun p : ℂ × ℂ => Q p.1 p.2)
        {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) δ ∧ p.2 ∈ Metric.ball (0 : ℂ) δ ∧ p.1 ≠ p.2} :=
      (((((hf.continuousOn.mono (Metric.ball_subset_ball hδ_le)).comp continuousOn_snd fun _ h => h.2.1).sub
        ((hf.continuousOn.mono (Metric.ball_subset_ball hδ_le)).comp continuousOn_fst fun _ h => h.1)).div
        (continuousOn_snd.sub continuousOn_fst) fun _ h => sub_ne_zero.2 (Ne.symm h.2.2)).div_const c₀)
    exact continuousOn_const.add (Complex.continuousOn_arg.comp hQc fun p hp =>
      Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [(harg_small _ (hQ_ball p.1 hp.1 p.2 hp.2.1 hp.2.2)).1])))
  · intro z hz w hw hne
    have hQne : Q z w ≠ 0 := fun h0 => by
      have := (harg_small _ (hQ_ball z hz w hw hne)).1; rw [h0, Complex.zero_re] at this; linarith
    have harg_c0 : ArgOf θ₀ c₀ := ⟨hc₀_ne, by
      dsimp [c₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        Complex.norm_exp_ofReal_mul_I, mul_one]⟩
    have harg_Q : ArgOf (Q z w).arg (Q z w) := ⟨hQne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have hprod := N29_1.argOf_product harg_c0 harg_Q
    rw [show c₀ * Q z w = (f w - f z) / (w - z) by dsimp [Q]; field_simp [hc₀_ne]] at hprod
    refine ⟨hprod, ?_⟩
    have hsym_Q : Q z w = Q w z := by
      dsimp [Q]; field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 (Ne.symm hne), hc₀_ne]; ring
    simp [L_loc, hsym_Q]
  · intro z hz w hw hne
    simpa [L_loc] using (harg_small _ (hQ_ball z hz w hw hne)).2
  · intro z hz
    have hderiv := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hδ_le hz))).hasDerivAt
    have hslope : Tendsto (fun w => Q z w) (𝓝[≠] z) (𝓝 (deriv f z / c₀)) := by
      have h1 := hasDerivAt_iff_tendsto_slope.1 hderiv
      have h2 : (fun w => (f w - f z) / (w - z)) = fun w => slope f z w := by
        ext w; simp [slope_def_field]
      simpa [Q, h2] using h1.div_const c₀
    have harg_c : ContinuousAt Complex.arg (deriv f z / c₀) :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [(harg_small _ (hder_b z hz)).1])))
    exact tendsto_const_nhds.add (harg_c.tendsto.comp hslope)

/-- **Exact Winding Calibration (`m_bank + m_ch = j_carry`) via Log-Strip Homotopy**:
For any generated ray `e` (`N29_1.LogProps e`, `Continuous e.tipLog`), cut time `q < s'`,
valid opening `o := PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o`, derivative lift `α_g`
of `g w := localCoord (e.inv q) (o.f w)` on `halfDisk (2 * R_o)` with bank integer `m_bank` from
`opening_correction_sub_chartTerm_lift`, conformal bijection `f_e : H → U₂` with lift `a_e` and
real-symmetric tip transition `φ_og` (`f_e (u + c_tip) = g (φ_og u) + z₀`,
`a_e (u + c_tip) = α_g (φ_og u) + (deriv φ_og u).arg + m_ch * fullTurn`), and `GateChart C_gate`
matching `(f_e, a_e)` on `C_gate.cap`:
there exists `δ > 0` such that along any monotone reparametrization `t_rep` of `v := boundaryPassage k θ c`
onto `a` (`e.η + z₀`), the secant turn difference at ANY `(r₀, w₀)` in `Ioo q s'` with `0 < w₀ - r₀ < δ`
whose `v.pos ∘ t_rep`-images lie in `points C_gate.cap` equals **`(m_bank + m_ch) * fullTurn`**! -/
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
    (ht_pos : ∀ p ∈ Ioc q s', f_e (v.pos (t_rep p)) = a.pos p) :
    ∃ δ > 0, ∀ r₀ ∈ Ioo q s', ∀ w₀ ∈ Ioo q s', r₀ < w₀ → w₀ - r₀ < δ →
      v.pos (t_rep r₀) ∈ points C_gate.cap → v.pos (t_rep w₀) ∈ points C_gate.cap →
      v.arg (t_rep r₀) (t_rep w₀) + C_gate.turn (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) - a.arg r₀ w₀ =
        ((m_bank + m_ch : ℤ) : ℝ) * fullTurn := by
  let o := PlaneTurn.before (-e.U q) (-e.V q) (2 - k) z_o R_o x_o
  have hrec : reciprocalDisk (e.trace q) q (e.inv q) := (N24_5Ray.atTip_of_generated he q).1
  have hR : 0 < R_o := ho_valid.2.1
  have hz : 8 * R_o < z_o.im := ho_valid.2.2.1
  have hS_open : IsOpen {ζ : ℂ | ζ.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  let S_L : Set ℂ := {ζ : ℂ | ζ.re < 0}
  have hchi_pos : 0 < chi k := chi_pos_of_flowing hk
  have hft_pos : 0 < fullTurn := by unfold fullTurn; positivity
  -- Step 1: Global `PairLift` `L_f` of `f_e` on convex `H` with diagonal limit `a_e`.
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
  -- Step 2: Uniform continuity of `e.tipLog` on compact `Icc q s'` gives `δ_unif > 0` so `expTurn` is continuous
  -- on the convex diagonal strip `S_δ := {(p₁, p₂) | q < p₁ < p₂ < s' ∧ p₂ - p₁ < δ_unif}`!
  obtain ⟨ε_exp, hε_exp, hpos_exp⟩ := N29_1.exp_slope_pos
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous (hcont_tip.continuousOn (s := Icc q s'))
  obtain ⟨δ_unif, hδ_unif, hδ_unif_spec⟩ := Metric.uniformContinuousOn_iff.1 hunif ε_exp hε_exp
  let S_δ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo q s' ∧ p.2 ∈ Ioo q s' ∧ p.1 < p.2 ∧ p.2 - p.1 < δ_unif}
  have hSδ_conv : Convex ℝ S_δ := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum =>
    ⟨convex_Ioo q s' hx.1 hy.1 hc₁ hc₂ hsum, convex_Ioo q s' hx.2.1 hy.2.1 hc₁ hc₂ hsum, by
      change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
      rcases eq_or_lt_of_le hc₁ with rfl | h1p
      · simp only [zero_add] at hsum; subst hsum; simpa using hy.2.2.1
      · rcases eq_or_lt_of_le hc₂ with rfl | h2p
        · simp only [add_zero] at hsum; subst hsum; simpa using hx.2.2.1
        · nlinarith [hx.2.2.1, hy.2.2.1], by
      change (c₁ * x.2 + c₂ * y.2) - (c₁ * x.1 + c₂ * y.1) < δ_unif
      have heq : (c₁ * x.2 + c₂ * y.2) - (c₁ * x.1 + c₂ * y.1) = c₁ * (x.2 - x.1) + c₂ * (y.2 - y.1) := by ring
      rw [heq]
      rcases eq_or_lt_of_le hc₁ with rfl | h1p
      · simp only [zero_add] at hsum; subst hsum; simpa using hy.2.2.2
      · rcases eq_or_lt_of_le hc₂ with rfl | h2p
        · simp only [add_zero] at hsum; subst hsum; simpa using hx.2.2.2
        · nlinarith [hx.2.2.2, hy.2.2.2]⟩
  let D_tri : ℝ × ℝ → ℝ := fun p =>
    v.arg (t_rep p.1) (t_rep p.2) + L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2)) - a.arg p.1 p.2
  have hlog_prop : N29_1.ProperLine e.tipLog :=
    ⟨hcont_tip, N29_1.injective_tipLog hlog hcont_tip,
     N29_1.tendsto_re_tipLog_atBot hlog, N29_1.tendsto_re_tipLog_atTop hlog⟩
  have hv_pos_c : ContinuousOn (fun p => v.pos (t_rep p)) (Ioo q s') := fun p hp => by
    have hc_run := c.continuousOn_run (t_rep p) ⟨(ht_maps hp).1.le, (ht_maps hp).2.le⟩
    have hH_p := hv_H (ht_maps hp)
    have hne_p : c.run (t_rep p) ≠ pole := fun h0 => by
      have : v.pos (t_rep p) = 0 := by change value (c.run (t_rep p)) = 0; rw [h0]; rfl
      rw [this] at hH_p; exact lt_irrefl (0 : ℝ) (by simpa [H] using hH_p)
    obtain ⟨z_p, hz_p⟩ := OnePoint.ne_infty_iff_exists.1 hne_p
    have hval_c : ContinuousAt value (c.run (t_rep p)) := hz_p ▸ N29_1.tendsto_value_pt z_p
    exact ((hval_c.continuousWithinAt.comp hc_run (mapsTo_univ _ _)).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (ht_maps hp)) Ioo_subset_Icc_self) |>.comp
      ((ht_cont p ⟨hp.1.le, hp.2.le⟩).continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp) Ioo_subset_Icc_self))).continuousWithinAt
  have hD_int : ∀ p ∈ S_δ, ∃ j : ℤ, D_tri p = j * fullTurn := fun p hp => by
    have h1 := hv_sec.1.2 (t_rep p.1, t_rep p.2)
      ⟨⟨(ht_maps hp.1).1.le, (ht_maps hp.1).2⟩, ⟨(ht_maps hp.2.1).1.le, (ht_maps hp.2.1).2⟩,
       ht_mono ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩ hp.2.2.1⟩
    have hv_ne : v.pos (t_rep p.1) ≠ v.pos (t_rep p.2) := fun heq => hp.2.2.1.ne (by
      have hpos_eq : a.pos p.1 = a.pos p.2 := by
        rw [← ht_pos p.1 ⟨hp.1.1, hp.1.2.le⟩, ← ht_pos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩, heq]
      rw [ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩] at hpos_eq
      exact hlog.inj (add_right_cancel hpos_eq))
    have h2 := (hLf_pl.2 _ (hv_H (ht_maps hp.1)) _ (hv_H (ht_maps hp.2.1)) hv_ne).1
    have h3 : ArgOf (a.arg p.1 p.2) (a.pos p.2 - a.pos p.1) := by
      rw [ha_arg p.1 p.2 hp.1 hp.2.1 hp.2.2.1, ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩]
      have hsub : (e.η p.2 + z₀) - (e.η p.1 + z₀) = Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1) := by
        rw [N29_1.exp_tipLog (hlog.tip p.2) (hlog.ne p.2), N29_1.exp_tipLog (hlog.tip p.1) (hlog.ne p.1)]; ring
      rw [hsub]
      have hls := (N29_1.logSecants_spec hlog_prop).1.2 (p.1, p.2) ⟨trivial, trivial, hp.2.2.1⟩
      have hne_d : e.tipLog p.2 - e.tipLog p.1 ≠ 0 := hls.1
      have hfact : (Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1)) / (e.tipLog p.2 - e.tipLog p.1) =
          Complex.exp (e.tipLog p.1) * ((Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1)) := by
        rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero _, hne_d]
      have hne_q : (Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1) ≠ 0 := by
        have hd_lt : ‖e.tipLog p.2 - e.tipLog p.1‖ < ε_exp := by
          rw [← dist_eq_norm]
          exact hδ_unif_spec p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩ p.1 ⟨hp.1.1.le, hp.1.2.le⟩
            (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hp.2.2.1)]; exact hp.2.2.2)
        have hpos_r := hpos_exp _ hd_lt hne_d
        intro h0; rw [h0, Complex.zero_re] at hpos_r; linarith
      have hexp_t : ArgOf (expTurn (e.tipLog p.1) (e.tipLog p.2))
          ((Complex.exp (e.tipLog p.2) - Complex.exp (e.tipLog p.1)) / (e.tipLog p.2 - e.tipLog p.1)) := by
        rw [hfact]; unfold expTurn; rw [if_neg (fun h => hne_d (sub_eq_zero.2 h.symm))]
        exact N29_1.argOf_product (N29_1.argOf_exp_im (e.tipLog p.1))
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
  have hD_cont : ContinuousOn D_tri S_δ := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => v.arg (t_rep p.1) (t_rep p.2)) S_δ :=
      hv_sec.1.1.comp ((ht_cont.mono fun _ h => ⟨h.1.1.le, h.1.2.le⟩).comp continuousOn_fst (fun _ h => h) |>.prodMk
        ((ht_cont.mono fun _ h => ⟨h.2.1.1.le, h.2.1.2.le⟩).comp continuousOn_snd (fun _ h => h)))
        fun p hp => ⟨⟨(ht_maps hp.1).1.le, (ht_maps hp.1).2⟩, ⟨(ht_maps hp.2.1).1.le, (ht_maps hp.2.1).2⟩,
          ht_mono ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩ hp.2.2.1⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => L_f (v.pos (t_rep p.1)) (v.pos (t_rep p.2))) S_δ :=
      hLf_pl.1.comp ((hv_pos_c.comp continuousOn_fst fun _ h => h.1).prodMk (hv_pos_c.comp continuousOn_snd fun _ h => h.2.1))
        fun p hp => ⟨hv_H (ht_maps hp.1), hv_H (ht_maps hp.2.1), fun heq => hp.2.2.1.ne (by
          have hpos_eq : a.pos p.1 = a.pos p.2 := by
            rw [← ht_pos p.1 ⟨hp.1.1, hp.1.2.le⟩, ← ht_pos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩, heq]
          rw [ha_pos p.1 ⟨hp.1.1.le, hp.1.2.le⟩, ha_pos p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩] at hpos_eq
          exact hlog.inj (add_right_cancel hpos_eq))⟩
    have h3 : ContinuousOn (fun p : ℝ × ℝ => a.arg p.1 p.2) S_δ := by
      refine ContinuousOn.congr (f := fun p : ℝ × ℝ => logSecants univ e.tipLog p.1 p.2 + expTurn (e.tipLog p.1) (e.tipLog p.2))
        ?_ (fun p hp => ha_arg p.1 p.2 hp.1 hp.2.1 hp.2.2.1)
      refine ((N29_1.logSecants_spec hlog_prop).1.1.mono fun p hp => ⟨trivial, trivial, hp.2.2.1⟩).add ?_
      intro p hp
      have hne_t : e.tipLog p.1 ≠ e.tipLog p.2 := fun h => hp.2.2.1.ne (hlog_prop.inj h)
      have hre_pos : 0 < ((Complex.exp (e.tipLog p.2 - e.tipLog p.1) - 1) / (e.tipLog p.2 - e.tipLog p.1)).re := by
        apply hpos_exp _ _ (sub_ne_zero.2 (Ne.symm hne_t))
        rw [← dist_eq_norm]
        exact hδ_unif_spec p.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩ p.1 ⟨hp.1.1.le, hp.1.2.le⟩
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hp.2.2.1)]; exact hp.2.2.2)
      have h_exp : ContinuousAt (fun x : ℝ × ℝ => (e.tipLog x.1).im +
          ((Complex.exp (e.tipLog x.2 - e.tipLog x.1) - 1) / (e.tipLog x.2 - e.tipLog x.1)).arg) p :=
        (Complex.continuous_im.continuousAt.comp (hcont_tip.continuousAt.comp continuousAt_fst)).add
          ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hre_pos))).comp
            (((Complex.continuous_exp.continuousAt.comp ((hcont_tip.continuousAt.comp continuousAt_snd).sub
              (hcont_tip.continuousAt.comp continuousAt_fst))).sub continuousAt_const).div
              ((hcont_tip.continuousAt.comp continuousAt_snd).sub (hcont_tip.continuousAt.comp continuousAt_fst))
              (sub_ne_zero.2 (Ne.symm hne_t))))
      exact (h_exp.congr (Filter.eventually_of_mem
        ((isOpen_ne.preimage ((hcont_tip.comp continuous_fst).prodMk (hcont_tip.comp continuous_snd))).mem_nhds hne_t)
        fun x hx => by simp [expTurn, hx])).continuousWithinAt
    exact (h1.add h2).sub h3
  -- Step 3: Build `L_strip`, local `PairLift`s `L_φ` and `L_olift`, and evaluate `D_tri` near `q`
  -- via the exact glued `ProperLine`s `-Γ` and `Λ`!
  have hQ_spec : ContinuousOn (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => x * e.jCoord q x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) x) =
        x * e.jCoord q x / Real.exp q :=
    let h := N21_3.extLog_Q_spec hrec; ⟨h.1.continuousOn, h.2.1, h.2.2⟩
  have hL_spec : ContinuousOn (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (e.exterior q) ∧
      Tendsto (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q)) (cocompact ℂ) (𝓝 0) ∧
      ∀ x ∈ e.exterior q, Complex.exp (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) x) =
        -x^2 * deriv (e.jCoord q) x / Real.exp q :=
    let h := N21_3.extLog_L_spec hrec; ⟨h.1.continuousOn, h.2.1, h.2.2⟩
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
  obtain ⟨L_strip, hLstrip_pl, hLstrip_diag, hstrip_re_top, R₀, hR₀, hderiv_far, hLstrip_far⟩ :=
    exists_logStripMap_pairLift hrec hQ_spec hL_spec hchain_all
  -- Exact identity: `Q (localCoord (e.inv q) (exp ζ)) = logAt D (diskB q (e.inv q)) 0 0 (exp ζ)` on `S_L`!
  have hQ_eq_logB : ∀ ζ ∈ S_L,
      e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ)) =
        logAt D (N29_1.diskB q (e.inv q)) 0 0 (Complex.exp ζ) := by
    have hB_spec := N29_1.logAt_diskB hrec (Or.inl rfl)
    obtain ⟨hexp_s, hdiff_s, _, _⟩ := logStripMap_props hrec
    let g_diff : ℂ → ℂ := fun ζ =>
      e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (Complex.exp ζ)) -
        logAt D (N29_1.diskB q (e.inv q)) 0 0 (Complex.exp ζ)
    have hexp_1 : ∀ ζ ∈ S_L, Complex.exp (g_diff ζ) = 1 := fun ζ hζ => by
      have hD : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ, Complex.exp_ne_zero ζ⟩
      have hne_p := N29_1.rd_ne_pole hrec hD.1 hD.2
      have hmem_ext : localCoord (e.inv q) (Complex.exp ζ) ∈ e.exterior q := by
        change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
        rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
      have hj_eq : e.jCoord q (localCoord (e.inv q) (Complex.exp ζ)) = Complex.exp ζ := by
        unfold PlaneRay.jCoord localCoord
        rw [N4_5.pt_value' hne_p, hrec.1.inverseOn_inv ⟨_, hD.1, rfl⟩]; rfl
      rw [Complex.exp_sub, hQ_spec.2.2 _ hmem_ext, hB_spec.2.2 _ hD.1, N29_1.diskB_of_ne hD.2, hj_eq]
      have hne_rhs : (Real.exp (-q) : ℂ) * Complex.exp ζ * localCoord (e.inv q) (Complex.exp ζ) ≠ 0 := by
        rw [← hB_spec.2.2 _ hD.1, ← N29_1.diskB_of_ne hD.2]; exact Complex.exp_ne_zero _
      have heq_f : localCoord (e.inv q) (Complex.exp ζ) * Complex.exp ζ / (Real.exp q : ℂ) =
          (Real.exp (-q) : ℂ) * Complex.exp ζ * localCoord (e.inv q) (Complex.exp ζ) := by
        rw [Real.exp_neg, Complex.ofReal_inv]; ring
      rw [heq_f, div_self hne_rhs]
    have hg_cont : ContinuousOn g_diff S_L := by
      have hloc_c : ContinuousOn (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) S_L :=
        (Complex.continuous_exp.continuousOn.comp hdiff_s.continuousOn (mapsTo_univ _ _)).congr fun ζ hζ => (hexp_s ζ hζ).symm
      have hmaps_ext : MapsTo (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) S_L (e.exterior q) := fun ζ hζ => by
        have hD : Complex.exp ζ ∈ D ∧ Complex.exp ζ ≠ 0 :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ, Complex.exp_ne_zero ζ⟩
        have hne_p := N29_1.rd_ne_pole hrec hD.1 hD.2
        change pt (value (e.inv q (pt (Complex.exp ζ)))) ∈ e.domain q
        rw [N4_5.pt_value' hne_p]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
      exact (hQ_spec.1.comp hloc_c hmaps_ext).sub
        (hB_spec.1.continuousOn.comp Complex.continuous_exp.continuousOn fun ζ hζ => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ)
    have hg_lim0 : Tendsto g_diff (Filter.comap Complex.re atBot) (𝓝 0) := by
      have hcoc : Tendsto (fun ζ => localCoord (e.inv q) (Complex.exp ζ)) (Filter.comap Complex.re atBot) (cocompact ℂ) := by
        rw [tendsto_cocompact_iff_tendsto_norm_atTop]
        have heq_n : ∀ᶠ ζ in Filter.comap Complex.re atBot,
            ‖localCoord (e.inv q) (Complex.exp ζ)‖ = Real.exp (logStripMap e q ζ).re := by
          filter_upwards [Filter.preimage_mem_comap (eventually_lt_atBot (0 : ℝ))] with ζ hζ
          rw [← hexp_s ζ hζ, Complex.norm_exp]
        exact (Real.tendsto_exp_atTop.comp hstrip_re_top).congr' (heq_n.mono fun _ h => h.symm)
      have hexp0 : Tendsto Complex.exp (Filter.comap Complex.re atBot) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Complex.norm_exp] using Real.tendsto_exp_atBot.comp tendsto_comap
      have hB0 : Tendsto (fun ζ => logAt D (N29_1.diskB q (e.inv q)) 0 0 (Complex.exp ζ))
          (Filter.comap Complex.re atBot) (𝓝 0) := by
        have hc0 := (hB_spec.1.continuousOn 0 (Metric.mem_ball_self one_pos)).continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
        simpa [hB_spec.2.1] using hc0.tendsto.comp hexp0
      simpa using (hQ_spec.2.1.comp hcoc).sub hB0
    have hS_conv : Convex ℝ S_L := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => by
      change c₁ * x.re + c₂ * y.re < 0
      rcases eq_or_lt_of_le hc₁ with rfl | h1p
      · simp only [zero_add] at hsum; subst hsum; simpa using hy
      · rcases eq_or_lt_of_le hc₂ with rfl | h2p
        · simp only [add_zero] at hsum; subst hsum; simpa using hx
        · exact add_neg (mul_neg_of_pos_of_neg h1p hx) (mul_neg_of_pos_of_neg h2p hy)
    have hg_im0 : ∀ ζ ∈ S_L, (g_diff ζ).im = 0 := by
      have hint : ∀ ζ ∈ S_L, ∃ j : ℤ, (g_diff ζ).im = j * fullTurn := fun ζ hζ => by
        obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 (hexp_1 ζ hζ)
        refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
      obtain ⟨M_0, hM_0⟩ := Filter.eventually_atBot.1 (Filter.eventually_comap.1
        ((Complex.continuous_im.tendsto 0 |>.comp hg_lim0).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)))
      let ζ₀ : ℂ := ((min M_0 (-1) : ℝ) : ℂ)
      have hζ₀ : ζ₀ ∈ S_L := by change min M_0 (-1) < 0; linarith [min_le_right M_0 (-1)]
      have h0 : (g_diff ζ₀).im = 0 := by
        obtain ⟨j, hj⟩ := hint ζ₀ hζ₀
        have hlt : |(g_diff ζ₀).im| < 1 := by
          simpa [Real.dist_eq] using hM_0 (min M_0 (-1)) (min_le_left M_0 (-1)) ζ₀ rfl
        rw [hj, abs_mul, abs_of_pos hft_pos] at hlt
        have hj1 : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by unfold fullTurn at hlt; nlinarith [Real.pi_gt_three])
        have : j = 0 := by omega
        rw [hj, this]; simp
      intro ζ hζ
      exact (N29_1.connected_turn_constant hS_conv.isPreconnected (Complex.continuous_im.comp_continuousOn hg_cont)
        hint hζ hζ₀).trans h0
    intro ζ hζ
    have hre0 : (g_diff ζ).re = 0 := by
      have h1 := congrArg norm (hexp_1 ζ hζ)
      rw [Complex.norm_exp, norm_one] at h1
      exact Real.exp_eq_one_iff.1 h1
    exact sub_eq_zero.1 (Complex.ext hre0 (hg_im0 ζ hζ))
  -- Build local `PairLift`s for `φ_og` (angle near `0`) and `o.lift` (angle near `π / 2`)!
  have hφ_d0_eq : deriv φ_og 0 = ((deriv φ_og 0).re : ℂ) * cis 0 := by
    apply Complex.ext <;> simp [cis, hφ_d0.2]
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, L_φ, hφ_inj1, hLφ_pl, hLφ_small, hLφ_diag⟩ :=
    exists_small_pairLift hδ_og hφ_d0.1 hφ_diff hφ_d0_eq
  have hlift_spec := N29_1.opening_log_specs (-e.U q) (-e.V q) (2 - k) z_o R_o x_o hR hz
  obtain ⟨a_o, ha_o_pos, ha_o_eq⟩ := N29_1.opening_real_ratio_positive (-e.U q) (-e.V q) (2 - k) z_o R_o x_o (by linarith) 0
  have holift_d0 : deriv o.lift 0 = (a_o : ℂ) * cis (π / 2) := by
    have hdiff_l := hlift_spec.1.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o)))
    have hhd : HasDerivAt (fun w => Complex.exp (o.lift w)) (Complex.exp (o.lift 0) * deriv o.lift 0) 0 :=
      (Complex.hasDerivAt_exp _).comp 0 hdiff_l.hasDerivAt
    have hheq : (fun w => Complex.exp (o.lift w)) =ᶠ[𝓝 0] o.f :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o)))
        fun w hw => hlift_spec.1.2.2 w hw
    have hder_f : deriv o.f 0 = o.f 0 * deriv o.lift 0 := by
      rw [← hlift_spec.1.2.2 0 (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o))]
      exact (hhd.congr_of_eventuallyEq hheq).deriv.symm
    have hf0_ne : o.f 0 ≠ 0 := by
      rw [← hlift_spec.1.2.2 0 (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o))]; exact Complex.exp_ne_zero _
    have h1 : deriv o.lift 0 = deriv o.f 0 / o.f 0 := (eq_div_iff hf0_ne).2 (by rw [hder_f]; ring)
    rw [h1, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, ha_o_eq]
    simp [cis, Complex.exp_pi_div_two_mul_I]
  obtain ⟨δ₂, ⟨hδ₂_pos, hδ₂_le⟩, L_olift, holift_inj2, hLolift_pl, hLolift_small, hLolift_diag⟩ :=
    exists_small_pairLift (by positivity : (0 : ℝ) < 2 * R_o) ha_o_pos
      (hlift_spec.1.1.mono (Metric.ball_subset_ball (by linarith))) holift_d0
  -- Exact diagonal limit of `L_olift`: `(o.dlift w).im - (o.lift w).im` on `ball 0 δ₂`!
  have hLolift_diag_eq : ∀ w ∈ Metric.ball (0 : ℂ) δ₂,
      π / 2 + (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg = (o.dlift w).im - (o.lift w).im := by
    let F_d : ℂ → ℝ := fun w => π / 2 + (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg - ((o.dlift w).im - (o.lift w).im)
    have hball3 : Metric.ball (0 : ℂ) δ₂ ⊆ Metric.ball (0 : ℂ) (3 * R_o) := Metric.ball_subset_ball (by linarith)
    have hder_exp : ∀ w ∈ Metric.ball (0 : ℂ) δ₂, deriv o.lift w = Complex.exp (o.dlift w - o.lift w) := fun w hw => by
      have hhd := (Complex.hasDerivAt_exp (o.lift w)).comp w
        (hlift_spec.1.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hball3 hw))).hasDerivAt
      have hev : (fun z => Complex.exp (o.lift z)) =ᶠ[𝓝 w] o.f :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hball3 hw)) fun z hz => hlift_spec.1.2.2 z hz
      have hder_f : deriv o.f w = Complex.exp (o.lift w) * deriv o.lift w :=
        (hhd.congr_of_eventuallyEq hev).deriv.symm
      rw [Complex.exp_sub, hlift_spec.2.2.2 w (hball3 hw), hder_f, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hF_int : ∀ w ∈ Metric.ball (0 : ℂ) δ₂, ∃ j : ℤ, F_d w = j * fullTurn := fun w hw => by
      have h1 : ArgOf (π / 2 + (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg) (deriv o.lift w) := by
        have hc0 : ArgOf (π / 2) ((a_o : ℂ) * cis (π / 2)) :=
          ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha_o_pos.ne') (Complex.exp_ne_zero _), by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_o_pos,
              Complex.norm_exp_ofReal_mul_I, mul_one]⟩
        have hne_d : deriv o.lift w ≠ 0 := by rw [hder_exp w hw]; exact Complex.exp_ne_zero _
        have hq := N29_1.argOf_product hc0 ⟨div_ne_zero hne_d hc0.1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        rwa [mul_div_cancel₀ _ hc0.1] at hq
      have h2 : ArgOf ((o.dlift w).im - (o.lift w).im) (deriv o.lift w) := by
        rw [hder_exp w hw]; simpa [Complex.sub_im] using N29_1.argOf_exp_im (o.dlift w - o.lift w)
      exact ArcTurn.argOf_sub h1 h2
    have hF_cont : ContinuousOn F_d (Metric.ball (0 : ℂ) δ₂) := by
      have hre_pos : ∀ w ∈ Metric.ball (0 : ℂ) δ₂, 0 < (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).re := fun w hw => by
        -- From `hLolift_small` and `hLolift_diag`: `|arg| ≤ π / 6`, so `cos(arg) > 0`, hence `Re > 0`!
        have hlim := hLolift_diag w hw
        have hbd : ∀ᶠ z in 𝓝[≠] w, |L_olift w z - π / 2| ≤ π / 6 :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw) |>.inter self_mem_nhdsWithin)
            fun z hz => (hLolift_small w hw z hz.1 (Ne.symm hz.2)).le
        have hle := le_of_tendsto (continuous_abs.tendsto _ |>.comp (hlim.sub tendsto_const_nhds)) hbd
        have harg_le : |(deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg| ≤ π / 6 := by
          simpa [add_sub_cancel_left] using hle
        have hne_q : deriv o.lift w / ((a_o : ℂ) * cis (π / 2)) ≠ 0 :=
          div_ne_zero (by rw [hder_exp w hw]; exact Complex.exp_ne_zero _)
            (mul_ne_zero (Complex.ofReal_ne_zero.2 ha_o_pos.ne') (Complex.exp_ne_zero _))
        have hcos_p : 0 < Real.cos (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg := by
          rw [← Real.cos_abs]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (deriv o.lift w / ((a_o : ℂ) * cis (π / 2))).arg, Real.pi_pos],
            by linarith [Real.pi_pos]⟩
        rw [← Complex.norm_mul_cos_arg]
        exact mul_pos (norm_pos_iff.2 hne_q) hcos_p
      exact (continuousOn_const.add (Complex.continuousOn_arg.comp
        (((hlift_spec.1.1.deriv Metric.isOpen_ball).continuousOn.mono hball3).div_const _)
        fun w hw => Complex.mem_slitPlane_iff.2 (Or.inl (hre_pos w hw)))).sub
        ((Complex.continuous_im.comp_continuousOn (hlift_spec.2.1.continuousOn.mono hball3)).sub
          (Complex.continuous_im.comp_continuousOn (hlift_spec.1.1.continuousOn.mono hball3)))
    have hF0 : F_d 0 = 0 := by
      dsimp only [F_d]; rw [holift_d0, div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 ha_o_pos.ne') (Complex.exp_ne_zero _)),
        Complex.arg_one, add_zero, hlift_spec.1.2.1, hlift_spec.2.2.1]
      simp; ring
    intro w hw
    have hconst := N29_1.connected_turn_constant (convex_ball (0 : ℂ) δ₂).isPreconnected hF_cont hF_int
      hw (Metric.mem_ball_self hδ₂_pos)
    dsimp only [F_d] at hconst; linarith [hF0]
  -- Pick `δ_sm ∈ (0, δ₁]` so `φ_og '' ball 0 δ_sm ⊆ ball 0 δ₂`!
  obtain ⟨δ_sm0, hδ_sm0, hφ_in2⟩ := Metric.continuousAt_iff.1
    ((hφ_diff.continuousOn 0 (Metric.mem_ball_self hδ_og)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_og))) δ₂ hδ₂_pos
  let δ_sm := min δ₁ δ_sm0
  have hδ_sm : 0 < δ_sm := lt_min hδ₁_pos hδ_sm0
  have hφ_sub2 : MapsTo φ_og (Metric.ball (0 : ℂ) δ_sm) (Metric.ball (0 : ℂ) δ₂) := fun u hu => by
    have := hφ_in2 (lt_of_lt_of_le (Metric.mem_ball.1 hu) (min_le_right _ _))
    rwa [hφ0] at this
  -- Exact `PairLift` factorization of `L_f (u₁ + c_tip) (u₂ + c_tip) - (m_bank + m_ch) * fullTurn`
  -- on `halfDisk δ_sm` (for `‖Φ(u₂) - Φ(u₁)‖ < ε_exp`)!
  let Φ_u : ℂ → ℂ := fun u => logStripMap e q (o.lift (φ_og u))
  have hΦ_exp : ∀ u ∈ halfDisk δ_sm, Complex.exp (Φ_u u) + z₀ = f_e (u + (c_tip : ℂ)) := fun u hu => by
    have hu_og : u ∈ halfDisk δ_og := ⟨hu.1, Metric.ball_subset_ball ((min_le_left _ _).trans hδ₁_le) hu.2⟩
    have hw_hd : φ_og u ∈ halfDisk (2 * R_o) := hφ_maps hu_og
    have hw_3R : φ_og u ∈ Metric.ball (0 : ℂ) (3 * R_o) := Metric.ball_subset_ball (by linarith) hw_hd.2
    have hζ_SL : o.lift (φ_og u) ∈ S_L := by
      have hnorm : ‖Complex.exp (o.lift (φ_og u))‖ < 1 := by
        rw [hlift_spec.1.2.2 _ hw_3R]; exact mem_ball_zero_iff.1 (opening_f_maps_H ho_valid hw_hd.1)
      rw [Complex.norm_exp] at hnorm; exact Real.exp_lt_one_iff.1 hnorm
    rw [hφ_eq u hu_og, (logStripMap_props hrec).1 _ hζ_SL, hlift_spec.1.2.2 _ hw_3R]
  have hα_g_formula : ∀ w ∈ halfDisk (2 * R_o),
      α_g w - (m_bank : ℝ) * fullTurn =
        ((o.dlift w).im - (o.lift w).im) +
        ((e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f w)) -
          e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (o.f w))).im - π) +
        (logStripMap e q (o.lift w)).im := fun w hw => by
    have hcancel_w := hcancel w hw
    have hw_3R : w ∈ Metric.ball (0 : ℂ) (3 * R_o) := Metric.ball_subset_ball (by linarith) hw.2
    have hζ_SL : o.lift w ∈ S_L := by
      have hnorm : ‖Complex.exp (o.lift w)‖ < 1 := by
        rw [hlift_spec.1.2.2 _ hw_3R]; exact mem_ball_zero_iff.1 (opening_f_maps_H ho_valid hw.1)
      rw [Complex.norm_exp] at hnorm; exact Real.exp_lt_one_iff.1 hnorm
    have hstr : o.a.strength k = 2 * chi k := by
      dsimp only [o, PlaneTurn.before]
      unfold CircleWord.strength CircleWord.reciprocal CircleWord.total chi
      have hkpos : 0 < k := hk.1
      have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hkpos).ne'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      field_simp [hsq]
      rw [Real.sq_sqrt hkpos.le]; ring
    have hpa : (Seed.flow k 0 0).a = 2 * chi k := by
      unfold Seed.a Seed.A Seed.r Seed.σ Seed.flow lam chi fullTurn
      have hkpos : 0 < k := hk.1
      have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hkpos).ne'
      field_simp [hsq, Real.pi_pos.ne']
      rw [Real.sq_sqrt hkpos.le]; ring
    have hper : period k = fullTurn * chi k := by unfold period fullTurn; ring
    have hcorr_eq : o.correction k 0 w = 2 * chi k * (o.lift w).im - chi k * (o.dlift w).im := by
      unfold Opening.correction; rw [hstr]; ring
    have hct_eq : e.chartTerm (.flow k 0 0) q (localCoord (e.inv q) (o.f w)) =
        2 * chi k * (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f w))).im -
        chi k * (e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (o.f w))).im -
        π * chi k := by
      unfold PlaneRay.chartTerm; rw [hpa]
      change 2 * chi k * _ - chi k * _ + 0 * _ + 0 * _ - π * chi k = _; ring
    have hQ_im : (logStripMap e q (o.lift w)).im =
        (e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f w))).im - (o.lift w).im := by
      have h1 := hQ_eq_logB (o.lift w) hζ_SL
      rw [hlift_spec.1.2.2 _ hw_3R] at h1
      unfold logStripMap; rw [hlift_spec.1.2.2 _ hw_3R, ← h1]; simp; ring
    rw [hcorr_eq, hct_eq, hper] at hcancel_w
    have hmul : chi k * (α_g w - (m_bank : ℝ) * fullTurn) =
        chi k * (((o.dlift w).im - (o.lift w).im) +
          ((e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f w)) -
            e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (o.f w))).im - π) +
          (logStripMap e q (o.lift w)).im) := by
      rw [Complex.sub_im, hQ_im]; linarith
    exact mul_left_cancel₀ hchi_pos.ne' hmul
  -- Step 4: Show `Tendsto Φ_u (𝓝[halfDisk δ_sm] 0) (𝓝 (e.tipLog q))` using `N29_1.tendsto_logAt_diskB`,
  -- shrink `δ_tiny ∈ (0, δ_sm]` so `‖Φ_u u - e.tipLog q‖ < ε_exp / 3` on `halfDisk δ_tiny`, and
  -- prove the exact 4-term `PairLift` decomposition of `L_f (u₁ + c_tip) (u₂ + c_tip) - (m_bank + m_ch) * fullTurn`
  -- on `halfDisk δ_tiny`!
  have hΦ_lim0 : Tendsto Φ_u (𝓝[halfDisk δ_sm] 0) (𝓝 (e.tipLog q)) := by
    have hK0 : (0 : ℂ) ∈ e.trace q := mem_insert _ _
    set ξ := cis (-e.U q)
    have hξ : ‖ξ‖ = 1 := by
      show ‖Complex.exp (((-e.U q : ℝ) : ℂ) * Complex.I)‖ = 1
      exact Complex.norm_exp_ofReal_mul_I _
    have htip_q : e.atTip q := hlog.tip q
    have hfξ : e.inv q (pt ξ) = pt (e.η q) := by
      have := htip_q.2; rw [cpt, PlaneRay.w, cis_neg_fracTurn] at this; exact this
    have hξcl : ξ ∈ closure D := by
      show ξ ∈ closure (Metric.ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
    have hc_inv : ContinuousWithinAt (e.inv q) (closure disc) (pt ξ) :=
      hrec.1.2 _ (image_closure_subset_closure_image OnePoint.continuous_coe ⟨ξ, hξcl, rfl⟩)
    obtain ⟨L_B, hLB_lim, _⟩ := N29_1.tendsto_logAt_diskB hrec hK0 hξ (hlog.ne q) hfξ hc_inv
    haveI : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
    have htip_eq : e.tipLog q = (q : ℂ) - ((-e.U q : ℝ) : ℂ) * Complex.I + L_B := by
      rw [N29_1.tipLog_eq, hLB_lim.limUnder_eq]; push_cast; ring
    have hφ_lim : Tendsto φ_og (𝓝[halfDisk δ_sm] 0) (𝓝 0) :=
      ((hφ_diff.continuousOn 0 (Metric.mem_ball_self hδ_og)).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_og))).tendsto.mono_left nhdsWithin_le_nhds
        |>.mono_right (by rw [hφ0])
    have holift_lim : Tendsto (fun u => o.lift (φ_og u)) (𝓝[halfDisk δ_sm] 0) (𝓝 (((-e.U q : ℝ) : ℂ) * Complex.I)) := by
      have hc0 := (hlift_spec.1.1.continuousOn 0 (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o))).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 3 * R_o)))
      simpa [hlift_spec.1.2.1] using hc0.tendsto.comp hφ_lim
    have hof_D : Tendsto (fun u => Complex.exp (o.lift (φ_og u))) (𝓝[halfDisk δ_sm] 0) (𝓝[D] ξ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (Complex.continuous_exp.tendsto _).comp holift_lim
        simpa [ξ, cis] using h1
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu_og : u ∈ halfDisk δ_og := ⟨hu.1, Metric.ball_subset_ball ((min_le_left _ _).trans hδ₁_le) hu.2⟩
        have hw_hd := hφ_maps hu_og
        rw [hlift_spec.1.2.2 _ (Metric.ball_subset_ball (by linarith) hw_hd.2)]
        exact opening_f_maps_H ho_valid hw_hd.1
    rw [htip_eq]
    exact (tendsto_const_nhds.sub holift_lim).add (hLB_lim.comp hof_D)
  obtain ⟨δ_t0, hδ_t0, hδ_t0_sub⟩ := Metric.mem_nhdsWithin_iff.1
    (hΦ_lim0.eventually (Metric.ball_mem_nhds (e.tipLog q) (show (0 : ℝ) < ε_exp / 3 by positivity)))
  let δ_tiny := min δ_sm δ_t0
  have hδ_tiny : 0 < δ_tiny := lt_min hδ_sm hδ_t0
  have hΦ_close : ∀ u ∈ halfDisk δ_tiny, ‖Φ_u u - e.tipLog q‖ < ε_exp / 3 := fun u hu => by
    have h1 := hδ_t0_sub ⟨Metric.ball_subset_ball (min_le_right _ _) hu.2,
      ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩⟩
    simpa [Metric.mem_ball, dist_eq_norm] using h1
  have hhd_tiny_open : IsOpen (halfDisk δ_tiny) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have hhd_tiny_conv : Convex ℝ (halfDisk δ_tiny) := (convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) δ_tiny)
  have hLf_decomp : ∀ u₁ ∈ halfDisk δ_tiny, ∀ u₂ ∈ halfDisk δ_tiny, u₁ ≠ u₂ →
      L_f (u₁ + (c_tip : ℂ)) (u₂ + (c_tip : ℂ)) - ((m_bank + m_ch : ℤ) : ℝ) * fullTurn =
        L_φ u₁ u₂ + L_olift (φ_og u₁) (φ_og u₂) +
        L_strip (o.lift (φ_og u₁)) (o.lift (φ_og u₂)) + expTurn (Φ_u u₁) (Φ_u u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hsub_sm : halfDisk δ_tiny ⊆ halfDisk δ_sm := fun u hu => ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩
    have hsub_1 : halfDisk δ_tiny ⊆ Metric.ball (0 : ℂ) δ₁ := fun u hu =>
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu.2
    have hsub_og : halfDisk δ_tiny ⊆ halfDisk δ_og := fun u hu =>
      ⟨hu.1, Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le) hu.2⟩
    have hζ_in_SL : ∀ u ∈ halfDisk δ_tiny, o.lift (φ_og u) ∈ S_L := fun u hu => by
      have hw_hd := hφ_maps (hsub_og hu)
      have hnorm : ‖Complex.exp (o.lift (φ_og u))‖ < 1 := by
        rw [hlift_spec.1.2.2 _ (Metric.ball_subset_ball (by linarith) hw_hd.2)]
        exact mem_ball_zero_iff.1 (opening_f_maps_H ho_valid hw_hd.1)
      rw [Complex.norm_exp] at hnorm; exact Real.exp_lt_one_iff.1 hnorm
    have hΦ_diff_lt : ∀ u ∈ halfDisk δ_tiny, ∀ v ∈ halfDisk δ_tiny, ‖Φ_u v - Φ_u u‖ < ε_exp := fun u hu v hv => by
      have h1 := hΦ_close u hu; have h2 := hΦ_close v hv
      calc ‖Φ_u v - Φ_u u‖ = ‖(Φ_u v - e.tipLog q) - (Φ_u u - e.tipLog q)‖ := by ring_nf
        _ ≤ ‖Φ_u v - e.tipLog q‖ + ‖Φ_u u - e.tipLog q‖ := norm_sub_le _ _
        _ < ε_exp / 3 + ε_exp / 3 := add_lt_add h2 h1
        _ < ε_exp := by linarith
    have hΦ_inj : InjOn Φ_u (halfDisk δ_tiny) := fun u hu v hv heq =>
      hφ_inj1 (hsub_1 hu) (hsub_1 hv)
        (holift_inj2 (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.2))
          (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hv.2))
          ((logStripMap_props hrec).2.2.1 (hζ_in_SL u hu) (hζ_in_SL v hv) heq))
    let G_d : ℂ → ℝ := fun u =>
      L_f (u₁ + (c_tip : ℂ)) (u + (c_tip : ℂ)) - ((m_bank + m_ch : ℤ) : ℝ) * fullTurn -
        (L_φ u₁ u + L_olift (φ_og u₁) (φ_og u) + L_strip (o.lift (φ_og u₁)) (o.lift (φ_og u)) + expTurn (Φ_u u₁) (Φ_u u))
    have hG_int : ∀ u ∈ halfDisk δ_tiny \ {u₁}, ∃ j : ℤ, G_d u = j * fullTurn := fun u hu => by
      have hne_u : u₁ ≠ u := Ne.symm hu.2
      have hφ_ne : φ_og u₁ ≠ φ_og u := fun h => hne_u (hφ_inj1 (hsub_1 hu₁) (hsub_1 hu.1) h)
      have hζ_ne : o.lift (φ_og u₁) ≠ o.lift (φ_og u) := fun h => hφ_ne
        (holift_inj2 (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2))
          (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.1.2)) h)
      have hΦ_ne : Φ_u u₁ ≠ Φ_u u := fun h => hne_u (hΦ_inj hu₁ hu.1 h)
      have h1 := (hLφ_pl.2 u₁ (hsub_1 hu₁) u (hsub_1 hu.1) hne_u).1
      have h2 := (hLolift_pl.2 _ (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2))
        _ (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.1.2)) hφ_ne).1
      have h3 := (hLstrip_pl.2 _ (hζ_in_SL u₁ hu₁) _ (hζ_in_SL u hu.1) hζ_ne).1
      have h4 : ArgOf (expTurn (Φ_u u₁) (Φ_u u)) ((Complex.exp (Φ_u u) - Complex.exp (Φ_u u₁)) / (Φ_u u - Φ_u u₁)) := by
        have hre_p := hpos_exp _ (hΦ_diff_lt u₁ hu₁ u hu.1) (sub_ne_zero.2 (Ne.symm hΦ_ne))
        have hq_ne : (Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁) ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hre_p; linarith
        have hfact : (Complex.exp (Φ_u u) - Complex.exp (Φ_u u₁)) / (Φ_u u - Φ_u u₁) =
            Complex.exp (Φ_u u₁) * ((Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁)) := by
          rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero _, sub_ne_zero.2 (Ne.symm hΦ_ne)]
        rw [hfact]; unfold expTurn; rw [if_neg hΦ_ne]
        exact N29_1.argOf_product (N29_1.argOf_exp_im (Φ_u u₁)) ⟨hq_ne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hprod := N29_1.argOf_product (N29_1.argOf_product (N29_1.argOf_product h1 h2) h3) h4
      have hquot : (φ_og u - φ_og u₁) / (u - u₁) * ((o.lift (φ_og u) - o.lift (φ_og u₁)) / (φ_og u - φ_og u₁)) *
          ((Φ_u u - Φ_u u₁) / (o.lift (φ_og u) - o.lift (φ_og u₁))) *
          ((Complex.exp (Φ_u u) - Complex.exp (Φ_u u₁)) / (Φ_u u - Φ_u u₁)) =
          (f_e (u + (c_tip : ℂ)) - f_e (u₁ + (c_tip : ℂ))) / ((u + (c_tip : ℂ)) - (u₁ + (c_tip : ℂ))) := by
        rw [← hΦ_exp u (hsub_sm hu.1), ← hΦ_exp u₁ (hsub_sm hu₁)]
        have hsub_u : (u + (c_tip : ℂ)) - (u₁ + (c_tip : ℂ)) = u - u₁ := by ring
        have hsub_e : (Complex.exp (Φ_u u) + z₀) - (Complex.exp (Φ_u u₁) + z₀) =
            Complex.exp (Φ_u u) - Complex.exp (Φ_u u₁) := by ring
        rw [hsub_u, hsub_e]
        field_simp [sub_ne_zero.2 (Ne.symm hne_u), sub_ne_zero.2 (Ne.symm hφ_ne),
          sub_ne_zero.2 (Ne.symm hζ_ne), sub_ne_zero.2 (Ne.symm hΦ_ne)]
      rw [hquot] at hprod
      have hLf_arg := (hLf_pl.2 (u₁ + (c_tip : ℂ)) (by simpa [H] using hu₁.1)
        (u + (c_tip : ℂ)) (by simpa [H] using hu.1.1) (fun h => hne_u (add_right_cancel h))).1
      obtain ⟨j, hj⟩ := ArcTurn.argOf_sub hLf_arg hprod
      refine ⟨j - (m_bank + m_ch), ?_⟩
      dsimp only [G_d]; push_cast; linarith
    have hG_cont : ContinuousOn G_d (halfDisk δ_tiny \ {u₁}) := by
      have hφ_c : ContinuousOn φ_og (halfDisk δ_tiny \ {u₁}) :=
        hφ_diff.continuousOn.mono fun u hu => (hsub_og hu.1).2
      have hζ_c : ContinuousOn (fun u => o.lift (φ_og u)) (halfDisk δ_tiny \ {u₁}) :=
        hlift_spec.1.1.continuousOn.comp hφ_c fun u hu => Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu.1)).2
      have hΦ_c : ContinuousOn Φ_u (halfDisk δ_tiny \ {u₁}) :=
        (logStripMap_props hrec).2.1.continuousOn.comp hζ_c fun u hu => hζ_in_SL u hu.1
      have h1 : ContinuousOn (fun u => L_f (u₁ + (c_tip : ℂ)) (u + (c_tip : ℂ))) (halfDisk δ_tiny \ {u₁}) :=
        hLf_pl.1.comp (continuousOn_const.prodMk (continuousOn_id.add continuousOn_const))
          fun u hu => ⟨by simpa [H] using hu₁.1, by simpa [H] using hu.1.1, fun h => hu.2 (add_right_cancel h).symm⟩
      have h2 : ContinuousOn (fun u => L_φ u₁ u) (halfDisk δ_tiny \ {u₁}) :=
        hLφ_pl.1.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hsub_1 hu₁, hsub_1 hu.1, Ne.symm hu.2⟩
      have h3 : ContinuousOn (fun u => L_olift (φ_og u₁) (φ_og u)) (halfDisk δ_tiny \ {u₁}) :=
        hLolift_pl.1.comp (continuousOn_const.prodMk hφ_c) fun u hu =>
          ⟨hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2),
           hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.1.2),
           fun h => hu.2 (hφ_inj1 (hsub_1 hu₁) (hsub_1 hu.1) h).symm⟩
      have h4 : ContinuousOn (fun u => L_strip (o.lift (φ_og u₁)) (o.lift (φ_og u))) (halfDisk δ_tiny \ {u₁}) :=
        hLstrip_pl.1.comp (continuousOn_const.prodMk hζ_c) fun u hu =>
          ⟨hζ_in_SL u₁ hu₁, hζ_in_SL u hu.1, fun h => hu.2 (hφ_inj1 (hsub_1 hu₁) (hsub_1 hu.1)
            (holift_inj2 (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2))
              (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.1.2)) h)).symm⟩
      have h5 : ContinuousOn (fun u => expTurn (Φ_u u₁) (Φ_u u)) (halfDisk δ_tiny \ {u₁}) := by
        refine ContinuousOn.congr (f := fun u => (Φ_u u₁).im + ((Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁)).arg)
          ?_ (fun u hu => by simp [expTurn, fun h => hu.2 (hΦ_inj hu₁ hu.1 h).symm])
        exact continuousOn_const.add (Complex.continuousOn_arg.comp
          (((Complex.continuous_exp.continuousOn.comp (hΦ_c.sub continuousOn_const) (mapsTo_univ _ _)).sub continuousOn_const).div
            (hΦ_c.sub continuousOn_const) fun u hu => sub_ne_zero.2 fun h => hu.2 (hΦ_inj hu.1 hu₁ h))
          fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hpos_exp _ (hΦ_diff_lt u₁ hu₁ u hu.1)
            (sub_ne_zero.2 fun h => hu.2 (hΦ_inj hu.1 hu₁ h)))))
      exact (h1.sub continuousOn_const).sub (((h2.add h3).add h4).add h5)
    have hG_lim0 : Tendsto G_d (𝓝[≠] u₁) (𝓝 0) := by
      have h1 : Tendsto (fun u => L_f (u₁ + (c_tip : ℂ)) (u + (c_tip : ℂ))) (𝓝[≠] u₁) (𝓝 (a_e (u₁ + (c_tip : ℂ)))) := by
        have hadd : Tendsto (fun u => u + (c_tip : ℂ)) (𝓝[≠] u₁) (𝓝[≠] (u₁ + (c_tip : ℂ))) :=
          tendsto_nhdsWithin_iff.2 ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            Filter.eventually_of_mem self_mem_nhdsWithin fun u hu h => hu (add_right_cancel h)⟩
        exact (hLf_diag (u₁ + (c_tip : ℂ)) (by simpa [H] using hu₁.1)).comp hadd
      have h2 : Tendsto (fun u => L_φ u₁ u) (𝓝[≠] u₁) (𝓝 (deriv φ_og u₁).arg) := by
        have hl := hLφ_diag u₁ (hsub_1 hu₁)
        have hdiv : (deriv φ_og u₁ / (((deriv φ_og 0).re : ℂ) * cis 0)).arg = (deriv φ_og u₁).arg := by
          simp [cis, Complex.arg_real_mul _ (inv_pos.2 hφ_d0.1), div_eq_inv_mul]
        simpa [hdiv] using hl
      have h3 : Tendsto (fun u => L_olift (φ_og u₁) (φ_og u)) (𝓝[≠] u₁)
          (𝓝 ((o.dlift (φ_og u₁)).im - (o.lift (φ_og u₁)).im)) := by
        have hφ_ne_lim : Tendsto φ_og (𝓝[≠] u₁) (𝓝[≠] (φ_og u₁)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((hφ_diff.continuousOn u₁ (hsub_og hu₁).2).continuousAt
            (Metric.isOpen_ball.mem_nhds (hsub_og hu₁).2)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [nhdsWithin_le_nhds (hhd_tiny_open.mem_nhds hu₁), self_mem_nhdsWithin] with u hu hne h
          exact hne (hφ_inj1 (hsub_1 hu) (hsub_1 hu₁) h)
        rw [← hLolift_diag_eq (φ_og u₁) (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2))]
        exact (hLolift_diag _ (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2))).comp hφ_ne_lim
      have h4 : Tendsto (fun u => L_strip (o.lift (φ_og u₁)) (o.lift (φ_og u))) (𝓝[≠] u₁)
          (𝓝 ((e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f (φ_og u₁))) -
               e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (o.f (φ_og u₁)))).im - π)) := by
        have hζ_ne_lim : Tendsto (fun u => o.lift (φ_og u)) (𝓝[≠] u₁) (𝓝[≠] (o.lift (φ_og u₁))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc1 := (hlift_spec.1.1.continuousOn (φ_og u₁) (Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu₁)).2)).continuousAt
              (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu₁)).2))
            have hc2 := (hφ_diff.continuousOn u₁ (hsub_og hu₁).2).continuousAt (Metric.isOpen_ball.mem_nhds (hsub_og hu₁).2)
            exact (hc1.comp hc2).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (hhd_tiny_open.mem_nhds hu₁), self_mem_nhdsWithin] with u hu hne h
            exact hne (hφ_inj1 (hsub_1 hu) (hsub_1 hu₁)
              (holift_inj2 (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu.2))
                (hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) hu₁.2)) h))
        have hexp_f := hlift_spec.1.2.2 (φ_og u₁) (Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu₁)).2)
        have hlim := (hLstrip_diag _ (hζ_in_SL u₁ hu₁)).comp hζ_ne_lim
        simpa [hexp_f] using hlim
      have h5 : Tendsto (fun u => expTurn (Φ_u u₁) (Φ_u u)) (𝓝[≠] u₁) (𝓝 (Φ_u u₁).im) := by
        have hΦ_at : ContinuousAt Φ_u u₁ := by
          have hc3 := ((logStripMap_props hrec).2.1.continuousOn _ (hζ_in_SL u₁ hu₁)).continuousAt (hS_open.mem_nhds (hζ_in_SL u₁ hu₁))
          have hc2 := (hlift_spec.1.1.continuousOn _ (Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu₁)).2)).continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) (hφ_maps (hsub_og hu₁)).2))
          have hc1 := (hφ_diff.continuousOn u₁ (hsub_og hu₁).2).continuousAt (Metric.isOpen_ball.mem_nhds (hsub_og hu₁).2)
          exact hc3.comp (hc2.comp hc1)
        have hq_lim : Tendsto (fun u => (Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁)) (𝓝[≠] u₁) (𝓝 1) := by
          have hd0 : Tendsto (fun z : ℂ => (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
            have := hasDerivAt_iff_tendsto_slope.1 (Complex.hasDerivAt_exp 0)
            simpa [slope_def_field, Complex.exp_zero] using this
          have hsub_lim : Tendsto (fun u => Φ_u u - Φ_u u₁) (𝓝[≠] u₁) (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hΦ_at.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [nhdsWithin_le_nhds (hhd_tiny_open.mem_nhds hu₁), self_mem_nhdsWithin] with u hu hne h
            exact hne (hΦ_inj hu hu₁ (sub_eq_zero.1 h))
          exact hd0.comp hsub_lim
        have harg_lim : Tendsto (fun u => ((Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁)).arg) (𝓝[≠] u₁) (𝓝 0) := by
          simpa [Complex.arg_one] using (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl one_pos))).tendsto.comp hq_lim
        have hev : (fun u => expTurn (Φ_u u₁) (Φ_u u)) =ᶠ[𝓝[≠] u₁]
            fun u => (Φ_u u₁).im + ((Complex.exp (Φ_u u - Φ_u u₁) - 1) / (Φ_u u - Φ_u u₁)).arg := by
          filter_upwards [nhdsWithin_le_nhds (hhd_tiny_open.mem_nhds hu₁), self_mem_nhdsWithin] with u hu hne
          simp [expTurn, fun h => hne (hΦ_inj hu₁ hu h).symm]
        exact ((tendsto_const_nhds.add harg_lim).mono_right (by simp)).congr' hev.symm
      have hsum_zero : a_e (u₁ + (c_tip : ℂ)) - ((m_bank + m_ch : ℤ) : ℝ) * fullTurn -
          ((deriv φ_og u₁).arg + ((o.dlift (φ_og u₁)).im - (o.lift (φ_og u₁)).im) +
          ((e.extLog q (fun x => x * e.jCoord q x / Real.exp q) (localCoord (e.inv q) (o.f (φ_og u₁))) -
            e.extLog q (fun x => -x^2 * deriv (e.jCoord q) x / Real.exp q) (localCoord (e.inv q) (o.f (φ_og u₁)))).im - π) +
          (Φ_u u₁).im) = 0 := by
        rw [hφ_lift u₁ (hsub_og hu₁)]
        have hα := hα_g_formula (φ_og u₁) (hφ_maps (hsub_og hu₁))
        push_cast; linarith
      rw [← hsum_zero]
      exact (h1.sub tendsto_const_nhds).sub (((h2.add h3).add h4).add h5)
    obtain ⟨r_b, hr_b, hball_in⟩ := Metric.isOpen_iff.1 hhd_tiny_open u₁ hu₁
    obtain ⟨δ_0, hδ_0, hδ_0_sub⟩ := Metric.eventually_nhdsWithin_iff.1
      (hG_lim0.eventually (Metric.ball_mem_nhds (0 : ℝ) π))
    let u_near : ℂ := u₁ + ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ)
    have hun_ne : u_near ≠ u₁ := fun h => by
      have : ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) = 0 := by linear_combination h
      linarith [Complex.ofReal_eq_zero.1 this, lt_min (half_pos hr_b) (half_pos hδ_0)]
    have hun_in : u_near ∈ halfDisk δ_tiny := hball_in (by
      rw [Metric.mem_ball, dist_eq_norm, show u_near - u₁ = ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) by dsimp [u_near]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr_b) (half_pos hδ_0))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_b))
    have hun_0 : G_d u_near = 0 := by
      obtain ⟨j, hj⟩ := hG_int u_near ⟨hun_in, hun_ne⟩
      have hlt : |G_d u_near| < π := by
        have hd : dist u_near u₁ < δ_0 := by
          rw [dist_eq_norm, show u_near - u₁ = ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) by dsimp [u_near]; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr_b) (half_pos hδ_0))]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_0)
        simpa [Real.dist_eq] using hδ_0_sub hd hun_ne
      rw [hj, abs_mul, abs_of_pos hft_pos] at hlt
      have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by unfold fullTurn at hlt; nlinarith [Real.pi_pos])
      have hj0 : j = 0 := by omega
      rw [hj, hj0]; simp
    have hconst := N29_1.connected_turn_constant (isPreconnected_open_sdiff_singleton hhd_tiny_open hhd_tiny_conv.isPreconnected u₁)
      hG_cont hG_int ⟨hu₂, Ne.symm hne⟩ ⟨hun_in, hun_ne⟩
    dsimp only [G_d] at hconst hun_0; linarith
  -- Step 5: Pick `r₁ ∈ Ioo q s'` with `r₁ - q < δ_unif` and `u_of '' Ioc q r₁ ⊆ halfDisk δ_tiny`,
  -- prove `Φ_u (u_of p) = e.tipLog p` on `Ioc q r₁`, pick `t_* ∈ Ioc q r₁` minimizing `Re(ζ_of p)`,
  -- and compare the two glued `ProperLine`s `M = -Γ` and `Λ` at `(p₁, p₂)` vs `(t_* + R_big, t_* + R_big + 1)`!
  have hval_near_q : ∃ p₁ ∈ Ioo q s', ∃ p₂ ∈ Ioo q s', p₁ < p₂ ∧ p₂ - p₁ < δ_unif ∧
      D_tri (p₁, p₂) = ((m_bank + m_ch : ℤ) : ℝ) * fullTurn := by
    have ht_m : MapsTo t_rep (Icc q s') (Icc (0 : ℝ) 1) := fun p hp => by
      rcases eq_or_lt_of_le hp.1 with rfl | hgt
      · rw [ht_q]; exact ⟨le_rfl, zero_le_one⟩
      · rcases eq_or_lt_of_le hp.2 with rfl | hlt
        · exact ⟨ht_q ▸ (ht_mono ⟨le_rfl, hqs'.le⟩ ⟨hqs'.le, le_rfl⟩ hqs').le, by
            have hcl : t_rep s' ∈ closure (Ioo (0 : ℝ) 1) :=
              mem_closure_of_tendsto ((ht_cont s' ⟨hqs'.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
                (eventually_nhdsWithin_of_forall fun p hp => ht_maps hp)
            rw [closure_Ioo zero_ne_one] at hcl; exact hcl.2⟩
        · exact ⟨(ht_maps ⟨hgt, hlt⟩).1.le, (ht_maps ⟨hgt, hlt⟩).2.le⟩
    have hcont_t0 : ContinuousWithinAt (fun p => v.pos (t_rep p) - (c_tip : ℂ)) (Icc q s') q := by
      have hc0 := c.continuousOn_run 0 ⟨le_rfl, zero_le_one⟩
      have hrun0 : c.run 0 = pt (c_tip : ℂ) := by
        have hv0' : value (c.run 0) = (c_tip : ℂ) := hv_pos0
        by_cases hp0 : c.run 0 = pole
        · rw [← hv0', hp0]; rfl
        · rw [← hv0']; exact (N4_5.pt_value' hp0).symm
      have hc_v0 : ContinuousWithinAt v.pos (Icc (0 : ℝ) 1) 0 :=
        (hrun0 ▸ N29_1.tendsto_value_pt (c_tip : ℂ)).continuousWithinAt.comp hc0 (mapsTo_univ _ _)
      exact (hc_v0.comp (ht_q ▸ ht_cont q ⟨le_rfl, hqs'.le⟩) ht_m).sub continuousWithinAt_const
    have hval_q0 : v.pos (t_rep q) - (c_tip : ℂ) = 0 := by rw [ht_q, hv_pos0, sub_self]
    obtain ⟨δ_p, hδ_p, hδ_p_sub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont_t0.tendsto.mono_right (by rw [hval_q0])).eventually (Metric.ball_mem_nhds (0 : ℂ) δ_tiny))
    let r₁ := q + min ((s' - q) / 2) (min (δ_p / 2) (δ_unif / 2))
    have hr₁_gt : q < r₁ := by
      dsimp [r₁]; linarith [lt_min (half_pos (sub_pos.2 hqs')) (lt_min (half_pos hδ_p) (half_pos hδ_unif))]
    have hr₁_lt : r₁ < s' := by
      dsimp [r₁]; linarith [min_le_left ((s' - q) / 2) (min (δ_p / 2) (δ_unif / 2)), sub_pos.2 hqs']
    have hr₁_unif : r₁ - q < δ_unif := by
      dsimp [r₁]; linarith [(min_le_right _ _).trans (min_le_right _ _), hδ_unif]
    let u_of : ℝ → ℂ := fun p => v.pos (t_rep p) - (c_tip : ℂ)
    let ζ_of : ℝ → ℂ := fun p => o.lift (φ_og (u_of p))
    have hu_tiny : ∀ p ∈ Ioc q r₁, u_of p ∈ halfDisk δ_tiny := fun p hp => by
      have hp_Ioo : p ∈ Ioo q s' := ⟨hp.1, hp.2.trans_lt hr₁_lt⟩
      have hdist : dist p q < δ_p := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hp.1)]
        have : r₁ - q ≤ δ_p / 2 := by dsimp [r₁]; linarith [(min_le_right _ _).trans (min_le_left _ _)]
        linarith [hp.2, hδ_p]
      exact ⟨by simpa [u_of, H] using hv_H (ht_maps hp_Ioo),
        hδ_p_sub ⟨hdist, ⟨hp.1.le, hp.2.le.trans hr₁_lt.le⟩⟩⟩
    have hu_cont : ContinuousOn u_of (Icc q r₁) := fun p hp => by
      rcases eq_or_lt_of_le hp.1 with rfl | hgt
      · exact hcont_t0.mono (Icc_subset_Icc_right hr₁_lt.le)
      · exact ((hv_pos_c p ⟨hgt, hp.2.trans_lt hr₁_lt⟩).continuousAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, hp.2.trans_lt hr₁_lt⟩) subset_rfl)
          |>.sub continuousAt_const).continuousWithinAt
    have hζ_cont : ContinuousOn ζ_of (Icc q r₁) := by
      have hball_og : ∀ p ∈ Icc q r₁, u_of p ∈ Metric.ball (0 : ℂ) δ_og := fun p hp => by
        rcases eq_or_lt_of_le hp.1 with rfl | hgt
        · rw [hval_q0]; exact Metric.mem_ball_self hδ_og
        · exact Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le) (hu_tiny p ⟨hgt, hp.2⟩).2
      have hφ_c := hφ_diff.continuousOn.comp hu_cont hball_og
      exact hlift_spec.1.1.continuousOn.comp hφ_c fun p hp => by
        rcases eq_or_lt_of_le hp.1 with rfl | hgt
        · rw [hval_q0, hφ0]; exact Metric.mem_ball_self (by positivity)
        · exact Metric.ball_subset_ball (by linarith)
            (hφ_maps ⟨(hu_tiny p ⟨hgt, hp.2⟩).1, Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le)
              (hu_tiny p ⟨hgt, hp.2⟩).2⟩).2
    have hζ_SL : ∀ p ∈ Ioc q r₁, ζ_of p ∈ S_L := fun p hp => by
      have hu := hu_tiny p hp
      have hw_hd := hφ_maps ⟨hu.1, Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le) hu.2⟩
      have hnorm : ‖Complex.exp (ζ_of p)‖ < 1 := by
        rw [hlift_spec.1.2.2 _ (Metric.ball_subset_ball (by linarith) hw_hd.2)]
        exact mem_ball_zero_iff.1 (opening_f_maps_H ho_valid hw_hd.1)
      rw [Complex.norm_exp] at hnorm; exact Real.exp_lt_one_iff.1 hnorm
    have hζ_q : ζ_of q = ((-e.U q : ℝ) : ℂ) * Complex.I := by
      dsimp only [ζ_of]; rw [hval_q0, hφ0, hlift_spec.1.2.1]
    -- Exact deck identity: `Φ_u (u_of p) = e.tipLog p` for ALL `p ∈ Ioc q r₁`!
    have hΦ_eq_tipLog : ∀ p ∈ Ioc q r₁, Φ_u (u_of p) = e.tipLog p := by
      have hexp_eq : ∀ p ∈ Ioc q r₁, Complex.exp (Φ_u (u_of p) - e.tipLog p) = 1 := fun p hp => by
        have h1 := hΦ_exp (u_of p) ⟨(hu_tiny p hp).1, Metric.ball_subset_ball (min_le_left _ _) (hu_tiny p hp).2⟩
        have h2 : f_e (u_of p + (c_tip : ℂ)) = e.η p + z₀ := by
          rw [show u_of p + (c_tip : ℂ) = v.pos (t_rep p) by dsimp [u_of]; ring,
            ht_pos p ⟨hp.1, hp.2.le.trans hr₁_lt.le⟩, ha_pos p ⟨hp.1.le, hp.2.le.trans hr₁_lt.le⟩]
        have h3 : Complex.exp (Φ_u (u_of p)) = Complex.exp (e.tipLog p) := by
          rw [N29_1.exp_tipLog (hlog.tip p) (hlog.ne p)]; exact add_right_cancel (h1.trans h2)
        rw [Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
      have hdiff_c : ContinuousOn (fun p => Φ_u (u_of p) - e.tipLog p) (Ioc q r₁) :=
        ((logStripMap_props hrec).2.1.continuousOn.comp (hζ_cont.mono Ioc_subset_Icc_self) hζ_SL).sub hcont_tip.continuousOn
      have hlim_0 : Tendsto (fun p => Φ_u (u_of p) - e.tipLog p) (𝓝[Ioc q r₁] q) (𝓝 0) := by
        have hu_to0 : Tendsto u_of (𝓝[Ioc q r₁] q) (𝓝[halfDisk δ_sm] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨(hu_cont q ⟨le_rfl, hr₁_gt.le⟩).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
            |>.mono_right (by rw [hval_q0]),
            Filter.eventually_of_mem self_mem_nhdsWithin fun p hp =>
              ⟨(hu_tiny p hp).1, Metric.ball_subset_ball (min_le_left _ _) (hu_tiny p hp).2⟩⟩
        simpa using (hΦ_lim0.comp hu_to0).sub (hcont_tip.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have him_0 : ∀ p ∈ Ioc q r₁, (Φ_u (u_of p) - e.tipLog p).im = 0 := by
        have hint : ∀ p ∈ Ioc q r₁, ∃ j : ℤ, (Φ_u (u_of p) - e.tipLog p).im = j * fullTurn := fun p hp => by
          obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 (hexp_eq p hp)
          refine ⟨j, ?_⟩; have him := congrArg Complex.im hj; simp [fullTurn] at him ⊢; linarith
        obtain ⟨δ_c, hδ_c, hδ_c_sub⟩ := Metric.mem_nhdsWithin_iff.1
          ((Complex.continuous_im.tendsto 0 |>.comp hlim_0).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
        let p_c := q + min ((r₁ - q) / 2) (δ_c / 2)
        have hp_c : p_c ∈ Ioc q r₁ :=
          ⟨by dsimp [p_c]; linarith [lt_min (half_pos (sub_pos.2 hr₁_gt)) (half_pos hδ_c)],
           by dsimp [p_c]; linarith [min_le_left ((r₁ - q) / 2) (δ_c / 2), hr₁_gt]⟩
        have h0_pc : (Φ_u (u_of p_c) - e.tipLog p_c).im = 0 := by
          obtain ⟨j, hj⟩ := hint p_c hp_c
          have hd : dist p_c q < δ_c := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 hp_c.1)]
            dsimp [p_c]; linarith [min_le_right ((r₁ - q) / 2) (δ_c / 2), hδ_c]
          have hlt : |(Φ_u (u_of p_c) - e.tipLog p_c).im| < 1 := by simpa [Real.dist_eq] using hδ_c_sub ⟨hd, hp_c⟩
          rw [hj, abs_mul, abs_of_pos hft_pos] at hlt
          have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by unfold fullTurn at hlt; nlinarith [Real.pi_gt_three])
          have hj0 : j = 0 := by omega
          rw [hj, hj0]; simp
        intro p hp
        exact (N29_1.connected_turn_constant isPreconnected_Ioc (Complex.continuous_im.comp_continuousOn hdiff_c)
          hint hp hp_c).trans h0_pc
      intro p hp
      have hre0 : (Φ_u (u_of p) - e.tipLog p).re = 0 := by
        have h1 := congrArg norm (hexp_eq p hp)
        rw [Complex.norm_exp, norm_one] at h1
        exact Real.exp_eq_one_iff.1 h1
      exact sub_eq_zero.1 (Complex.ext hre0 (him_0 p hp))
    -- Pick `t_* ∈ Icc q r₁` minimizing `p ↦ (ζ_of p).re` on `Icc q r₁`!
    obtain ⟨t_star, ht_star_mem, ht_star_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨q, left_mem_Icc.2 hr₁_gt.le⟩ (Complex.continuous_re.comp_continuousOn hζ_cont)
    have ht_star_gt : q < t_star := by
      rcases eq_or_lt_of_le ht_star_mem.1 with rfl | hgt
      · exfalso
        have hle := ht_star_min ⟨hr₁_gt.le, le_rfl⟩
        have hneg : (ζ_of r₁).re < 0 := hζ_SL r₁ ⟨hr₁_gt, le_rfl⟩
        have h0 : (ζ_of q).re = 0 := by rw [hζ_q]; simp
        linarith
      · exact hgt
    let ζ_star : ℂ := ζ_of t_star
    have hζ_star_SL : ζ_star ∈ S_L := hζ_SL t_star ⟨ht_star_gt, ht_star_mem.2⟩
    -- Define the two glued `ProperLine`s: `Λ` (in the tipLog plane) and `M = -Γ` (in the reflected strip)!
    let ζ_ext : ℝ → ℂ := fun t => if t ≤ t_star then ζ_of t else ζ_star - ((t - t_star : ℝ) : ℂ)
    let Λ : ℝ → ℂ := fun t => if t ≤ t_star then e.tipLog t else logStripMap e q (ζ_star - ((t - t_star : ℝ) : ℂ))
    let M_line : ℝ → ℂ := fun t => if t ≤ q then -ζ_of q - ((q - t : ℝ) : ℂ) else -ζ_ext t
    have hζext_SL : ∀ t > q, ζ_ext t ∈ S_L := fun t ht => by
      dsimp only [ζ_ext]; split_ifs with hle
      · exact hζ_SL t ⟨ht, hle.trans ht_star_mem.2⟩
      · push_neg at hle; change ζ_star.re - (t - t_star) < 0; linarith [hζ_star_SL]
    have hζext_cont : ContinuousOn ζ_ext (Ici q) := by
      have hc1 : ContinuousOn ζ_of (Icc q t_star) := hζ_cont.mono (Icc_subset_Icc_right ht_star_mem.2)
      have hc2 : ContinuousOn (fun t : ℝ => ζ_star - ((t - t_star : ℝ) : ℂ)) (Ici t_star) :=
        continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _))
      intro t ht
      rcases lt_trichotomy t t_star with hlt | rfl | hgt
      · have hev : ζ_ext =ᶠ[𝓝[Ici q] t] ζ_of :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)) fun y hy => by simp [ζ_ext, hy.le]
        exact ((hc1 t ⟨ht, hlt.le⟩).mono (Icc_subset_Ici_self |> fun _ => by
          intro y hy; exact ⟨hy.1, hy.2⟩)).congr_of_eventuallyEq (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with y hy1 hy2
          simp [ζ_ext, hy2.le]) (by simp [ζ_ext, hlt.le]) |> fun _ => by
          have h1 := (hc1 t ⟨ht, hlt.le⟩).tendsto
          have hsub : 𝓝[Ici q] t ≤ 𝓝[Icc q t_star] t := by
            rw [nhdsWithin_le_iff]
            exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)))
              fun y hy => ⟨hy.1, hy.2.le⟩
          exact (h1.mono_left hsub).congr' (hev.symm) |>.trans (by simp [ζ_ext, hlt.le])
      · rw [ContinuousWithinAt, show ζ_ext t_star = ζ_star by simp [ζ_ext, ζ_star]]
        have hleft : Tendsto ζ_ext (𝓝[Icc q t_star] t_star) (𝓝 ζ_star) :=
          (hc1 t_star ⟨ht_star_gt.le, le_rfl⟩).tendsto.congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by simp [ζ_ext, hy.2])
        have hright : Tendsto ζ_ext (𝓝[Ici t_star] t_star) (𝓝 ζ_star) := by
          have h2 : Tendsto (fun y : ℝ => ζ_star - ((y - t_star : ℝ) : ℂ)) (𝓝[Ici t_star] t_star) (𝓝 ζ_star) := by
            simpa using (hc2 t_star le_rfl).tendsto
          refine h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => ?_)
          rcases eq_or_lt_of_le hy with rfl | hgt'
          · simp [ζ_ext, ζ_star]
          · simp [ζ_ext, not_le.2 hgt']
        have hunion : Ici q = Icc q t_star ∪ Ici t_star := by
          ext y; simp only [mem_Ici, mem_union, mem_Icc]
          constructor
          · intro hy; rcases le_total y t_star with hle | hge
            · exact Or.inl ⟨hy, hle⟩
            · exact Or.inr hge
          · rintro (⟨hy, _⟩ | hge); exact hy; exact ht_star_gt.le.trans hge
        rw [hunion, nhdsWithin_union]; exact hleft.sup hright
      · have hev : ζ_ext =ᶠ[𝓝[Ici q] t] fun y => ζ_star - ((y - t_star : ℝ) : ℂ) :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)) fun y hy => by simp [ζ_ext, not_le.2 hy]
        exact ((hc2 t hgt.le).tendsto.mono_left (nhdsWithin_mono _ (Ici_subset_Ici.2 ht_star_gt.le))).congr' hev.symm
          |>.trans (by simp [ζ_ext, not_le.2 hgt])
    have hΛ_eq_strip : ∀ t > q, Λ t = logStripMap e q (ζ_ext t) := fun t ht => by
      dsimp only [Λ, ζ_ext]; split_ifs with hle
      · exact (hΦ_eq_tipLog t ⟨ht, hle.trans ht_star_mem.2⟩).symm
      · rfl
    have hζ_inj : InjOn ζ_of (Icc q t_star) := fun a ha b hb heq => by
      rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
      · rcases eq_or_lt_of_le hb.1 with rfl | hb_gt
        · rfl
        · exfalso; have h1 := congrArg Complex.re heq; rw [hζ_q] at h1
          have h2 : (ζ_of b).re < 0 := hζ_SL b ⟨hb_gt, hb.2.trans ht_star_mem.2⟩
          simp at h1; linarith
      · rcases eq_or_lt_of_le hb.1 with rfl | hb_gt
        · exfalso; have h1 := congrArg Complex.re heq; rw [hζ_q] at h1
          have h2 : (ζ_of a).re < 0 := hζ_SL a ⟨ha_gt, ha.2.trans ht_star_mem.2⟩
          simp at h1; linarith
        · exact hlog_prop.inj (by
            rw [← hΦ_eq_tipLog a ⟨ha_gt, ha.2.trans ht_star_mem.2⟩,
                ← hΦ_eq_tipLog b ⟨hb_gt, hb.2.trans ht_star_mem.2⟩]
            exact congrArg (logStripMap e q) heq)
    -- Verify `ProperLine M_line`!
    have hM_prop : N29_1.ProperLine M_line := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [continuous_iff_continuousAt]; intro t
        rcases lt_trichotomy t q with hlt | rfl | hgt
        · have hev : M_line =ᶠ[𝓝 t] fun y => -ζ_of q - ((q - y : ℝ) : ℂ) :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by simp [M_line, hy.le]
          exact ((continuous_const.sub (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).continuousAt).congr hev.symm
        · have hleft : Tendsto M_line (𝓝[Iic q] q) (𝓝 (-ζ_of q)) := by
            have h1 : Tendsto (fun y : ℝ => -ζ_of q - ((q - y : ℝ) : ℂ)) (𝓝[Iic q] q) (𝓝 (-ζ_of q)) := by
              simpa using (continuous_const.sub (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            exact h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by simp [M_line, hy])
          have hright : Tendsto M_line (𝓝[Ici q] q) (𝓝 (-ζ_of q)) := by
            have h1 : Tendsto (fun y => -ζ_ext y) (𝓝[Ici q] q) (𝓝 (-ζ_of q)) := by
              simpa [ζ_ext, ht_star_gt.le] using (hζext_cont q le_rfl).neg.tendsto
            refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => ?_)
            rcases eq_or_lt_of_le hy with rfl | hgt'
            · simp [M_line, ζ_ext, ht_star_gt.le]
            · simp [M_line, not_le.2 hgt']
          have hun : (univ : Set ℝ) = Iic q ∪ Ici q := (Iic_union_Ici).symm
          rw [ContinuousAt, show M_line q = -ζ_of q by simp [M_line]]
          rw [← nhdsWithin_univ, hun, nhdsWithin_union]; exact hleft.sup hright
        · have hev : M_line =ᶠ[𝓝 t] fun y => -ζ_ext y :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by simp [M_line, not_le.2 hy]
          exact (((hζext_cont t hgt.le).neg).continuousAt (isOpen_Ioi.mem_nhds hgt |> Filter.mem_of_superset <| Ioi_subset_Ici_self)).congr hev.symm
      · intro a b heq
        wlog hab : a ≤ b generalizing a b
        · exact (this heq.symm (le_of_not_ge hab)).symm
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · exfalso
          by_cases ha : a ≤ q
          · by_cases hb : b ≤ q
            · simp only [M_line, ha, hb, ↓reduceIte] at heq
              have hre := congrArg Complex.re heq; simp at hre; linarith
            · push_neg at hb
              simp only [M_line, ha, not_le.2 hb, ↓reduceIte] at heq
              have hre := congrArg Complex.re heq
              have h1 : (-ζ_of q - ((q - a : ℝ) : ℂ)).re ≤ 0 := by rw [hζ_q]; simp; linarith
              have h2 : 0 < (-ζ_ext b).re := by simp; exact hζext_SL b hb
              linarith
          · push_neg at ha
            have hb : q < b := ha.trans hlt
            simp only [M_line, not_le.2 ha, not_le.2 hb, ↓reduceIte] at heq
            have hζeq : ζ_ext a = ζ_ext b := neg_injective heq
            dsimp only [ζ_ext] at hζeq
            split_ifs at hζeq with ha' hb'
            · exact hlt.ne (hζ_inj ⟨ha.le, ha'⟩ ⟨hb.le, hb'⟩ hζeq)
            · push_neg at hb'
              have hre := congrArg Complex.re hζeq
              have hmin : ζ_star.re ≤ (ζ_of a).re := ht_star_min ⟨ha.le, ha'.trans ht_star_mem.2⟩
              simp at hre; linarith
            · linarith
            · have hre := congrArg Complex.re hζeq; simp at hre; linarith
      · have hev : (Complex.re ∘ M_line) =ᶠ[atBot] fun t => t - q := by
          filter_upwards [eventually_le_atBot q] with t ht
          simp [M_line, ht, hζ_q]; ring
        exact (tendsto_id.atBot_add tendsto_const_nhds).congr' (hev.mono fun t h => by simpa [sub_eq_add_neg] using h.symm)
      · have hev : (Complex.re ∘ M_line) =ᶠ[atTop] fun t => -ζ_star.re + (t - t_star) := by
          filter_upwards [eventually_gt_atTop t_star] with t ht
          have hgtq : q < t := ht_star_gt.trans ht
          simp [M_line, not_le.2 hgtq, ζ_ext, not_le.2 ht]
        exact (tendsto_const_nhds.add (tendsto_id.atTop_add tendsto_const_nhds)).congr'
          (hev.mono fun t h => by simpa [sub_eq_add_neg] using h.symm)
    -- Verify `ProperLine Λ`!
    have hΛ_prop : N29_1.ProperLine Λ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [continuous_iff_continuousAt]; intro t
        rcases lt_trichotomy t t_star with hlt | rfl | hgt
        · exact hcont_tip.continuousAt.congr
            (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by simp [Λ, hy.le])
        · have hleft : Tendsto Λ (𝓝[Iic t_star] t_star) (𝓝 (e.tipLog t_star)) :=
            (hcont_tip.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by simp [Λ, hy])
          have hright : Tendsto Λ (𝓝[Ici t_star] t_star) (𝓝 (e.tipLog t_star)) := by
            have hc_s := ((logStripMap_props hrec).2.1.continuousOn _ hζ_star_SL).continuousAt (hS_open.mem_nhds hζ_star_SL)
            have hc_lin : ContinuousAt (fun y : ℝ => ζ_star - ((y - t_star : ℝ) : ℂ)) t_star :=
              continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const))
            have h1 : Tendsto (fun y : ℝ => logStripMap e q (ζ_star - ((y - t_star : ℝ) : ℂ))) (𝓝[Ici t_star] t_star)
                (𝓝 (e.tipLog t_star)) := by
              have hval : logStripMap e q (ζ_star - ((t_star - t_star : ℝ) : ℂ)) = e.tipLog t_star := by
                simpa [ζ_star] using hΦ_eq_tipLog t_star ⟨ht_star_gt, ht_star_mem.2⟩
              simpa [hval] using (hc_s.comp hc_lin).tendsto.mono_left nhdsWithin_le_nhds
            refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => ?_)
            rcases eq_or_lt_of_le hy with rfl | hgt'
            · simpa [Λ, ζ_star] using (hΦ_eq_tipLog t_star ⟨ht_star_gt, ht_star_mem.2⟩)
            · simp [Λ, not_le.2 hgt']
          have hun : (univ : Set ℝ) = Iic t_star ∪ Ici t_star := (Iic_union_Ici).symm
          rw [ContinuousAt, show Λ t_star = e.tipLog t_star by simp [Λ]]
          rw [← nhdsWithin_univ, hun, nhdsWithin_union]; exact hleft.sup hright
        · have hζt : ζ_star - ((t - t_star : ℝ) : ℂ) ∈ S_L := by change ζ_star.re - (t - t_star) < 0; linarith [hζ_star_SL]
          have hc_s := ((logStripMap_props hrec).2.1.continuousOn _ hζt).continuousAt (hS_open.mem_nhds hζt)
          have hc_lin : ContinuousAt (fun y : ℝ => ζ_star - ((y - t_star : ℝ) : ℂ)) t :=
            continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const))
          exact (hc_s.comp hc_lin).congr
            (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by simp [Λ, not_le.2 hy])
      · intro a b heq
        wlog hab : a ≤ b generalizing a b
        · exact (this heq.symm (le_of_not_ge hab)).symm
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · exfalso
          by_cases ha : a ≤ t_star
          · by_cases hb : b ≤ t_star
            · simp only [Λ, ha, hb, ↓reduceIte] at heq; exact hlt.ne (hlog_prop.inj heq)
            · push_neg at hb
              simp only [Λ, ha, not_le.2 hb, ↓reduceIte] at heq
              have hζb : ζ_star - ((b - t_star : ℝ) : ℂ) ∈ S_L := by change ζ_star.re - (b - t_star) < 0; linarith [hζ_star_SL]
              by_cases haq : a ≤ q
              · have hexp_a : Complex.exp (e.tipLog a) ∈ e.trace q := by
                  rw [N29_1.exp_tipLog (hlog.tip a) (hlog.ne a)]; exact Or.inr ⟨a, haq, rfl⟩
                have hexp_b : Complex.exp (logStripMap e q (ζ_star - ((b - t_star : ℝ) : ℂ))) ∈ e.exterior q := by
                  rw [(logStripMap_props hrec).1 _ hζb]
                  have hD : Complex.exp (ζ_star - ((b - t_star : ℝ) : ℂ)) ∈ D ∧ Complex.exp (ζ_star - ((b - t_star : ℝ) : ℂ)) ≠ 0 :=
                    ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζb, Complex.exp_ne_zero _⟩
                  have hnp := N29_1.rd_ne_pole hrec hD.1 hD.2
                  change pt (value (e.inv q (pt (Complex.exp _)))) ∈ e.domain q
                  rw [N4_5.pt_value' hnp]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
                rw [heq] at hexp_a
                exact (connectedComponentIn_subset _ _ hexp_b).2 ⟨_, hexp_a, rfl⟩
              · push_neg at haq
                rw [← hΦ_eq_tipLog a ⟨haq, ha.trans ht_star_mem.2⟩] at heq
                have hζeq := (logStripMap_props hrec).2.2.1 (hζ_SL a ⟨haq, ha.trans ht_star_mem.2⟩) hζb heq
                have hre := congrArg Complex.re hζeq
                have hmin : ζ_star.re ≤ (ζ_of a).re := ht_star_min ⟨haq.le, ha.trans ht_star_mem.2⟩
                simp at hre; linarith
          · push_neg at ha
            have hb : t_star < b := ha.trans hlt
            simp only [Λ, not_le.2 ha, not_le.2 hb, ↓reduceIte] at heq
            have hζa : ζ_star - ((a - t_star : ℝ) : ℂ) ∈ S_L := by change ζ_star.re - (a - t_star) < 0; linarith [hζ_star_SL]
            have hζb : ζ_star - ((b - t_star : ℝ) : ℂ) ∈ S_L := by change ζ_star.re - (b - t_star) < 0; linarith [hζ_star_SL]
            have hζeq := (logStripMap_props hrec).2.2.1 hζa hζb heq
            have hre := congrArg Complex.re hζeq; simp at hre; linarith
      · have hev : (Complex.re ∘ Λ) =ᶠ[atBot] (Complex.re ∘ e.tipLog) :=
          Filter.eventually_of_mem (eventually_le_atBot t_star) fun t ht => by simp [Λ, ht]
        exact hlog_prop.re_bot.congr' (hev.mono fun _ h => h.symm)
      · have hto_bot : Tendsto (fun t : ℝ => ζ_star - ((t - t_star : ℝ) : ℂ)) atTop (Filter.comap Complex.re atBot) := by
          rw [tendsto_comap_iff]
          have hlin : Tendsto (fun t : ℝ => ζ_star.re - (t - t_star)) atTop atBot := by
            have : (fun t : ℝ => ζ_star.re - (t - t_star)) = fun t => (ζ_star.re + t_star) + (-t) := by ext t; ring
            rw [this]; exact tendsto_const_nhds.add tendsto_neg_atTop_atBot
          simpa [Function.comp] using hlin
        have hev : (Complex.re ∘ Λ) =ᶠ[atTop] fun t => (logStripMap e q (ζ_star - ((t - t_star : ℝ) : ℂ))).re :=
          Filter.eventually_of_mem (eventually_gt_atTop t_star) fun t ht => by simp [Λ, not_le.2 ht]
        exact (hstrip_re_top.comp hto_bot).congr' (hev.mono fun _ h => h.symm)
    -- Step 5a: `logSecants univ Λ = logSecants univ e.tipLog` on `{p₁ < p₂ ≤ t_star}`!
    have hΛ_eq_tipLog_sec : ∀ p₁ p₂, p₁ < p₂ → p₂ ≤ t_star →
        logSecants univ Λ p₁ p₂ = logSecants univ e.tipLog p₁ p₂ := by
      let T_le : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ t_star}
      have hTle_conv : Convex ℝ T_le := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum =>
        ⟨by
          change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
          rcases eq_or_lt_of_le hc₁ with rfl | h1p
          · simp only [zero_add] at hsum; subst hsum; simpa using hy.1
          · rcases eq_or_lt_of_le hc₂ with rfl | h2p
            · simp only [add_zero] at hsum; subst hsum; simpa using hx.1
            · nlinarith [hx.1, hy.1],
         by change c₁ * x.2 + c₂ * y.2 ≤ t_star; nlinarith [hx.2, hy.2]⟩
      have hd_c : ContinuousOn (fun p : ℝ × ℝ => logSecants univ Λ p.1 p.2 - logSecants univ e.tipLog p.1 p.2) T_le :=
        ((N29_1.logSecants_spec hΛ_prop).1.1.mono fun _ h => ⟨trivial, trivial, h.1⟩).sub
          ((N29_1.logSecants_spec hlog_prop).1.1.mono fun _ h => ⟨trivial, trivial, h.1⟩)
      have hd_int : ∀ p ∈ T_le, ∃ j : ℤ, logSecants univ Λ p.1 p.2 - logSecants univ e.tipLog p.1 p.2 = j * fullTurn := fun p hp => by
        have h1 := (N29_1.logSecants_spec hΛ_prop).1.2 p ⟨trivial, trivial, hp.1⟩
        have h2 := (N29_1.logSecants_spec hlog_prop).1.2 p ⟨trivial, trivial, hp.1⟩
        have heq1 : Λ p.2 - Λ p.1 = e.tipLog p.2 - e.tipLog p.1 := by simp [Λ, hp.2, hp.1.le.trans hp.2]
        rw [heq1] at h1; exact ArcTurn.argOf_sub h1 h2
      obtain ⟨s₁, hs₁⟩ := Filter.eventually_atBot.1 ((N29_1.logSecants_spec hΛ_prop).2 t_star)
      obtain ⟨s₂, hs₂⟩ := Filter.eventually_atBot.1 ((N29_1.logSecants_spec hlog_prop).2 t_star)
      let s₀ := min (min s₁ s₂) (t_star - 1)
      have hs₀_lt : s₀ < t_star := by dsimp [s₀]; linarith [min_le_right (min s₁ s₂) (t_star - 1)]
      have h0_s0 : logSecants univ Λ s₀ t_star - logSecants univ e.tipLog s₀ t_star = 0 := by
        rw [hs₁ s₀ ((min_le_left _ _).trans (min_le_left _ _)), hs₂ s₀ ((min_le_left _ _).trans (min_le_right _ _))]
        simp [Λ, hs₀_lt.le]
      intro p₁ p₂ h12 h2le
      have hconst := N29_1.connected_turn_constant hTle_conv.isPreconnected hd_c hd_int
        (show (p₁, p₂) ∈ T_le from ⟨h12, h2le⟩) (show (s₀, t_star) ∈ T_le from ⟨hs₀_lt, le_rfl⟩)
      linarith [h0_s0]
    -- Step 5b: `A_ζ(p₁, p₂) := v.arg (t_rep p₁) (t_rep p₂) + L_φ (u_of p₁) (u_of p₂) + L_olift (φ_og (u_of p₁)) (φ_og (u_of p₂))`
    -- equals `logSecants univ M_line p₁ p₂ + π` on `{q ≤ p₁ < p₂ ≤ t_star}`!
    let A_ζ : ℝ → ℝ → ℝ := fun p₁ p₂ =>
      v.arg (t_rep p₁) (t_rep p₂) + L_φ (u_of p₁) (u_of p₂) + L_olift (φ_og (u_of p₁)) (φ_og (u_of p₂))
    have hAζ_eq_M : ∀ p₁ p₂, q < p₁ → p₁ < p₂ → p₂ ≤ t_star →
        A_ζ p₁ p₂ = logSecants univ M_line p₁ p₂ + π := by
      let T_q : Set (ℝ × ℝ) := {p | q ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t_star}
      have hTq_conv : Convex ℝ T_q := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum =>
        ⟨by change q ≤ c₁ * x.1 + c₂ * y.1; nlinarith [hx.1, hy.1],
         by
          change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
          rcases eq_or_lt_of_le hc₁ with rfl | h1p
          · simp only [zero_add] at hsum; subst hsum; simpa using hy.2.1
          · rcases eq_or_lt_of_le hc₂ with rfl | h2p
            · simp only [add_zero] at hsum; subst hsum; simpa using hx.2.1
            · nlinarith [hx.2.1, hy.2.1],
         by change c₁ * x.2 + c₂ * y.2 ≤ t_star; nlinarith [hx.2.2, hy.2.2]⟩
      have hu_in1 : ∀ p ∈ Icc q t_star, u_of p ∈ Metric.ball (0 : ℂ) δ₁ := fun p hp => by
        rcases eq_or_lt_of_le hp.1 with rfl | hgt
        · rw [hval_q0]; exact Metric.mem_ball_self hδ₁_pos
        · exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
            (hu_tiny p ⟨hgt, hp.2.trans ht_star_mem.2⟩).2
      have hφ_in2' : ∀ p ∈ Icc q t_star, φ_og (u_of p) ∈ Metric.ball (0 : ℂ) δ₂ := fun p hp => by
        rcases eq_or_lt_of_le hp.1 with rfl | hgt
        · rw [hval_q0, hφ0]; exact Metric.mem_ball_self hδ₂_pos
        · exact hφ_sub2 (Metric.ball_subset_ball (min_le_left _ _) (hu_tiny p ⟨hgt, hp.2.trans ht_star_mem.2⟩).2)
      have hu_inj_q : InjOn u_of (Icc q t_star) := fun a ha b hb heq => by
        exact hζ_inj ha hb (by dsimp [ζ_of]; rw [heq])
      have hA_cont : ContinuousOn (fun p : ℝ × ℝ => A_ζ p.1 p.2 - (logSecants univ M_line p.1 p.2 + π)) T_q := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => v.arg (t_rep p.1) (t_rep p.2)) T_q :=
          hv_sec.1.1.comp ((ht_cont.mono fun _ h => ⟨h.1, h.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩).comp continuousOn_fst (fun _ h => h) |>.prodMk
            ((ht_cont.mono fun _ h => ⟨h.1.trans h.2.1.le, h.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩).comp continuousOn_snd (fun _ h => h)))
            fun p hp => ⟨⟨by rw [← ht_q]; exact (ht_mono.monotoneOn ⟨le_rfl, hqs'.le⟩ ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.1),
              (ht_mono ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩
                ⟨hp.1.trans hp.2.1.le, hp.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.2.1).trans
                (ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).2⟩,
              ⟨(ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).1.le,
               (ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).2⟩,
              ht_mono ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩
                ⟨hp.1.trans hp.2.1.le, hp.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.2.1⟩
        have h2 : ContinuousOn (fun p : ℝ × ℝ => L_φ (u_of p.1) (u_of p.2)) T_q :=
          hLφ_pl.1.comp (((hu_cont.mono (Icc_subset_Icc_right ht_star_mem.2)).comp continuousOn_fst fun _ h => ⟨h.1, h.2.1.le.trans h.2.2⟩).prodMk
            ((hu_cont.mono (Icc_subset_Icc_right ht_star_mem.2)).comp continuousOn_snd fun _ h => ⟨h.1.trans h.2.1.le, h.2.2⟩))
            fun p hp => ⟨hu_in1 p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩, hu_in1 p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩,
              fun h => hp.2.1.ne (hu_inj_q ⟨hp.1, hp.2.1.le.trans hp.2.2⟩ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩ h)⟩
        have hφ_c_q : ContinuousOn (fun t => φ_og (u_of t)) (Icc q t_star) :=
          hφ_diff.continuousOn.comp (hu_cont.mono (Icc_subset_Icc_right ht_star_mem.2))
            fun p hp => Metric.ball_subset_ball hδ₁_le (hu_in1 p hp)
        have h3 : ContinuousOn (fun p : ℝ × ℝ => L_olift (φ_og (u_of p.1)) (φ_og (u_of p.2))) T_q :=
          hLolift_pl.1.comp ((hφ_c_q.comp continuousOn_fst fun _ h => ⟨h.1, h.2.1.le.trans h.2.2⟩).prodMk
            (hφ_c_q.comp continuousOn_snd fun _ h => ⟨h.1.trans h.2.1.le, h.2.2⟩))
            fun p hp => ⟨hφ_in2' p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩, hφ_in2' p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩,
              fun h => hp.2.1.ne (hu_inj_q ⟨hp.1, hp.2.1.le.trans hp.2.2⟩ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
                (hφ_inj1 (hu_in1 p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩) (hu_in1 p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩) h))⟩
        have h4 : ContinuousOn (fun p : ℝ × ℝ => logSecants univ M_line p.1 p.2 + π) T_q :=
          ((N29_1.logSecants_spec hM_prop).1.1.mono fun _ h => ⟨trivial, trivial, h.2.1⟩).add continuousOn_const
        exact ((h1.add h2).add h3).sub h4
      have hA_int : ∀ p ∈ T_q, ∃ j : ℤ, A_ζ p.1 p.2 - (logSecants univ M_line p.1 p.2 + π) = j * fullTurn := fun p hp => by
        have hv_a := hv_sec.1.2 (t_rep p.1, t_rep p.2)
          ⟨⟨by rw [← ht_q]; exact ht_mono.monotoneOn ⟨le_rfl, hqs'.le⟩ ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.1,
            (ht_mono ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩
              ⟨hp.1.trans hp.2.1.le, hp.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.2.1).trans
              (ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).2⟩,
           ⟨(ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).1.le,
            (ht_maps ⟨lt_of_le_of_lt hp.1 hp.2.1, hp.2.2.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩).2⟩,
           ht_mono ⟨hp.1, (hp.2.1.le.trans hp.2.2).trans (ht_star_mem.2.trans hr₁_lt.le)⟩
             ⟨hp.1.trans hp.2.1.le, hp.2.2.trans (ht_star_mem.2.trans hr₁_lt.le)⟩ hp.2.1⟩
        have hu_ne : u_of p.1 ≠ u_of p.2 := fun h => hp.2.1.ne (hu_inj_q ⟨hp.1, hp.2.1.le.trans hp.2.2⟩ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩ h)
        have hφ_ne : φ_og (u_of p.1) ≠ φ_og (u_of p.2) := fun h => hu_ne
          (hφ_inj1 (hu_in1 p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩) (hu_in1 p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩) h)
        have h1 : ArgOf (v.arg (t_rep p.1) (t_rep p.2)) (u_of p.2 - u_of p.1) := by
          simpa [u_of] using hv_a
        have h2 := (hLφ_pl.2 _ (hu_in1 p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩) _ (hu_in1 p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩) hu_ne).1
        have h3 := (hLolift_pl.2 _ (hφ_in2' p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2⟩) _ (hφ_in2' p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2⟩) hφ_ne).1
        have hprod := N29_1.argOf_product (N29_1.argOf_product h1 h2) h3
        rw [mul_div_cancel₀ _ (sub_ne_zero.2 hu_ne.symm), mul_div_cancel₀ _ (sub_ne_zero.2 hφ_ne.symm)] at hprod
        have hM_arg := (N29_1.logSecants_spec hM_prop).1.2 p ⟨trivial, trivial, hp.2.1⟩
        have hM_neg : ArgOf (logSecants univ M_line p.1 p.2 + π) (-(M_line p.2 - M_line p.1)) := by
          have hpi : ArgOf π (-1 : ℂ) := ⟨by norm_num, by simp [cis, Complex.exp_pi_mul_I]⟩
          simpa using N29_1.argOf_product hM_arg hpi
        have heq_M : -(M_line p.2 - M_line p.1) = ζ_of p.2 - ζ_of p.1 := by
          have hp2_gt : q < p.2 := lt_of_le_of_lt hp.1 hp.2.1
          rcases eq_or_lt_of_le hp.1 with hq1 | hgt1
          · rw [← hq1]; simp [M_line, not_le.2 hp2_gt, ζ_ext, hp.2.2]
          · simp [M_line, not_le.2 hgt1, not_le.2 hp2_gt, ζ_ext, hp.2.2, hp.2.1.le.trans hp.2.2]
        rw [heq_M] at hM_neg
        exact ArcTurn.argOf_sub hprod hM_neg
      -- Anchor at `(q, t_star) ∈ T_q` where BOTH `A_ζ q t_star` and `logSecants univ M_line q t_star + π` lie in `Ioo (π/2) (3*π/2)`!
      have h0_qt : A_ζ q t_star - (logSecants univ M_line q t_star + π) = 0 := by
        have hre_M : ∀ r ≤ q, (M_line r).re < (M_line t_star).re := fun r hr => by
          simp only [M_line, hr, not_le.2 ht_star_gt, ↓reduceIte, ζ_ext, le_rfl]
          rw [hζ_q]; simp; linarith [hζ_star_SL]
        have hM_qt : logSecants univ M_line q t_star = (M_line t_star - M_line q).arg :=
          logSecants_eq_arg_of_re_gt_Iic hM_prop ht_star_gt hre_M
        have hM_re_pos : 0 < (M_line t_star - M_line q).re := by
          simpa [Complex.sub_re] using sub_pos.2 (hre_M q le_rfl)
        have hM_arg_bd : |(M_line t_star - M_line q).arg| < π / 2 := by
          have hcos : 0 < Real.cos (M_line t_star - M_line q).arg := by
            rw [Complex.cos_arg (Or.inl hM_re_pos)]
            exact div_pos hM_re_pos (by linarith [Complex.abs_re_le_norm (M_line t_star - M_line q), abs_of_pos hM_re_pos])
          by_contra hge; push_neg at hge
          have hcos_le : Real.cos (M_line t_star - M_line q).arg ≤ 0 := by
            rw [← Real.cos_abs, ← Real.cos_pi_div_two]
            exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
              ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hge
          linarith
        have hA_bd : A_ζ q t_star ∈ Ioo (π / 6) (11 * π / 6) := by
          dsimp only [A_ζ]
          have hv0 : v.arg (t_rep q) (t_rep t_star) = (u_of t_star).arg := by
            rw [ht_q]; exact hv_sec.2 _ (ht_maps ⟨ht_star_gt, ht_star_mem.2.trans_lt hr₁_lt⟩)
          have hu_im : 0 < (u_of t_star).im := (hu_tiny t_star ⟨ht_star_gt, ht_star_mem.2⟩).1
          have hv_Ioo : (u_of t_star).arg ∈ Ioo 0 π := Complex.arg_pos_iff.2 (Or.inr hu_im) |> fun h =>
            ⟨h, lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
              have := Complex.im_pos_of_arg_pos; linarith [(Complex.arg_eq_pi_iff.1 heq).2]⟩
          have hφ_bd : |L_φ (u_of q) (u_of t_star)| < π / 6 := by
            have := hLφ_small (u_of q) (hu_in1 q ⟨le_rfl, ht_star_gt.le⟩) (u_of t_star) (hu_in1 t_star ⟨ht_star_gt.le, le_rfl⟩)
              (fun h => ht_star_gt.ne (hu_inj_q ⟨le_rfl, ht_star_gt.le⟩ ⟨ht_star_gt.le, le_rfl⟩ h))
            simpa using this
          have ho_bd : |L_olift (φ_og (u_of q)) (φ_og (u_of t_star)) - π / 2| < π / 6 :=
            hLolift_small _ (hφ_in2' q ⟨le_rfl, ht_star_gt.le⟩) _ (hφ_in2' t_star ⟨ht_star_gt.le, le_rfl⟩)
              (fun h => ht_star_gt.ne (hu_inj_q ⟨le_rfl, ht_star_gt.le⟩ ⟨ht_star_gt.le, le_rfl⟩
                (hφ_inj1 (hu_in1 q ⟨le_rfl, ht_star_gt.le⟩) (hu_in1 t_star ⟨ht_star_gt.le, le_rfl⟩) h)))
          rw [hv0]; constructor <;> linarith [abs_lt.1 hφ_bd, abs_lt.1 ho_bd, hv_Ioo.1, hv_Ioo.2]
        obtain ⟨j, hj⟩ := hA_int (q, t_star) ⟨le_rfl, ht_star_gt, le_rfl⟩
        rw [hM_qt] at hj
        have hlt_2pi : |(j : ℝ) * fullTurn| < fullTurn := by
          rw [← hj]; unfold fullTurn; rw [abs_lt]
          constructor <;> linarith [abs_lt.1 hM_arg_bd, hA_bd.1, hA_bd.2, Real.pi_pos]
        rw [abs_mul, abs_of_pos hft_pos] at hlt_2pi
        have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by nlinarith)
        have hj0 : j = 0 := by omega
        rw [hM_qt, hj, hj0]; simp
      intro p₁ p₂ h1q h12 h2le
      have hconst := N29_1.connected_turn_constant hTq_conv.isPreconnected hA_cont hA_int
        (show (p₁, p₂) ∈ T_q from ⟨h1q.le, h12, h2le⟩) (show (q, t_star) ∈ T_q from ⟨le_rfl, ht_star_gt, le_rfl⟩)
      linarith [h0_qt]
    -- Step 5c: Compare `logSecants univ M_line t₁ t₂ + π` with `logSecants univ Λ t₁ t₂ - L_strip (ζ_ext t₁) (ζ_ext t₂)`
    -- on the convex triangle `T_plus := {q < t₁ < t₂}`, evaluating at `(u₁, u₂) = (t_* + R_big, t_* + R_big + 1)`!
    let T_plus : Set (ℝ × ℝ) := {p | q < p.1 ∧ p.1 < p.2}
    have hTp_conv : Convex ℝ T_plus := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum =>
      ⟨by
        change q < c₁ * x.1 + c₂ * y.1
        rcases eq_or_lt_of_le hc₁ with rfl | h1p
        · simp only [zero_add] at hsum; subst hsum; simpa using hy.1
        · rcases eq_or_lt_of_le hc₂ with rfl | h2p
          · simp only [add_zero] at hsum; subst hsum; simpa using hx.1
          · nlinarith [hx.1, hy.1],
       by
        change c₁ * x.1 + c₂ * y.1 < c₁ * x.2 + c₂ * y.2
        rcases eq_or_lt_of_le hc₁ with rfl | h1p
        · simp only [zero_add] at hsum; subst hsum; simpa using hy.2
        · rcases eq_or_lt_of_le hc₂ with rfl | h2p
          · simp only [add_zero] at hsum; subst hsum; simpa using hx.2
          · nlinarith [hx.2, hy.2]⟩
    let K_diff : ℝ × ℝ → ℝ := fun p =>
      (logSecants univ M_line p.1 p.2 + π) + L_strip (ζ_ext p.1) (ζ_ext p.2) - logSecants univ Λ p.1 p.2
    have hζext_inj : InjOn ζ_ext (Ioi q) := fun a ha b hb heq => by
      have h1 : Λ a = Λ b := by rw [hΛ_eq_strip a ha, hΛ_eq_strip b hb, heq]
      exact hΛ_prop.inj h1
    have hK_cont : ContinuousOn K_diff T_plus := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => logSecants univ M_line p.1 p.2 + π) T_plus :=
        ((N29_1.logSecants_spec hM_prop).1.1.mono fun _ h => ⟨trivial, trivial, h.2⟩).add continuousOn_const
      have h2 : ContinuousOn (fun p : ℝ × ℝ => L_strip (ζ_ext p.1) (ζ_ext p.2)) T_plus :=
        hLstrip_pl.1.comp (((hζext_cont.mono Ioi_subset_Ici_self).comp continuousOn_fst fun _ h => h.1).prodMk
          ((hζext_cont.mono Ioi_subset_Ici_self).comp continuousOn_snd fun _ h => h.1.trans h.2))
          fun p hp => ⟨hζext_SL p.1 hp.1, hζext_SL p.2 (hp.1.trans hp.2),
            fun h => hp.2.ne (hζext_inj hp.1 (hp.1.trans hp.2) h)⟩
      have h3 : ContinuousOn (fun p : ℝ × ℝ => logSecants univ Λ p.1 p.2) T_plus :=
        (N29_1.logSecants_spec hΛ_prop).1.1.mono fun _ h => ⟨trivial, trivial, h.2⟩
      exact (h1.add h2).sub h3
    have hK_int : ∀ p ∈ T_plus, ∃ j : ℤ, K_diff p = j * fullTurn := fun p hp => by
      have hM_arg := (N29_1.logSecants_spec hM_prop).1.2 p ⟨trivial, trivial, hp.2⟩
      have hM_neg : ArgOf (logSecants univ M_line p.1 p.2 + π) (ζ_ext p.2 - ζ_ext p.1) := by
        have hpi : ArgOf π (-1 : ℂ) := ⟨by norm_num, by simp [cis, Complex.exp_pi_mul_I]⟩
        have h1 := N29_1.argOf_product hM_arg hpi
        have heq : (M_line p.2 - M_line p.1) * (-1) = ζ_ext p.2 - ζ_ext p.1 := by
          simp [M_line, not_le.2 hp.1, not_le.2 (hp.1.trans hp.2)]; ring
        rwa [heq] at h1
      have hLs := (hLstrip_pl.2 _ (hζext_SL p.1 hp.1) _ (hζext_SL p.2 (hp.1.trans hp.2))
        (fun h => hp.2.ne (hζext_inj hp.1 (hp.1.trans hp.2) h))).1
      have hprod := N29_1.argOf_product hM_neg hLs
      rw [mul_div_cancel₀ _ hM_neg.1, ← hΛ_eq_strip p.2 (hp.1.trans hp.2), ← hΛ_eq_strip p.1 hp.1] at hprod
      exact ArcTurn.argOf_sub hprod ((N29_1.logSecants_spec hΛ_prop).1.2 p ⟨trivial, trivial, hp.2⟩)
    -- Choose `R_big` large enough that `u₁ = t_* + R_big, u₂ = t_* + R_big + 1` satisfy ALL far-left bounds!
    let R_step : ℝ := max 0 (R₀ + ζ_star.re) + 1
    have hRstep_pos : 0 < R_step := by dsimp [R_step]; linarith [le_max_left 0 (R₀ + ζ_star.re)]
    have hstep_far : ∀ t ≥ t_star + R_step, (ζ_star - ((t - t_star : ℝ) : ℂ)).re < -R₀ := fun t ht => by
      simp only [Complex.sub_re, Complex.ofReal_re]
      dsimp [R_step] at ht; linarith [le_max_right 0 (R₀ + ζ_star.re)]
    -- `Λ` is bounded above in `Re` on `Iic (t_* + R_step)` (continuous + `Re → -∞` at `-∞`):
    obtain ⟨t_bot, ht_bot⟩ := Filter.eventually_atBot.1 (hΛ_prop.re_bot.eventually (eventually_le_atBot (0 : ℝ)))
    let a_bd := min t_bot (t_star + R_step)
    obtain ⟨t_max, _, hmax_bd⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a_bd, left_mem_Icc.2 (min_le_right _ _)⟩ (Complex.continuous_re.comp_continuousOn hΛ_prop.cont.continuousOn)
    let M_re : ℝ := max 0 (Λ t_max).re
    have hΛ_bd_le : ∀ s ≤ t_star + R_step, (Λ s).re ≤ M_re := fun s hs => by
      by_cases hle : s ≤ a_bd
      · exact (ht_bot s (hle.trans (min_le_left _ _))).trans (le_max_left _ _)
      · exact (hmax_bd ⟨le_of_not_ge hle, hs⟩).trans (le_max_right _ _)
    -- For `t ≥ t_star + R_step`, `s ↦ (Λ s).re` has derivative `> 1/2`!
    have hΛ_re_grow : ∀ a b, t_star + R_step ≤ a → a < b →
        (Λ a).re + (1 / 2 : ℝ) * (b - a) < (Λ b).re := fun a b ha hab => by
      let g_re : ℝ → ℝ := fun s => (logStripMap e q (ζ_star - ((s - t_star : ℝ) : ℂ))).re
      have hgd : ∀ s ∈ Icc a b, HasDerivAt g_re (-((deriv (logStripMap e q) (ζ_star - ((s - t_star : ℝ) : ℂ))).re)) s := fun s hs => by
        have hfar_s : (ζ_star - ((s - t_star : ℝ) : ℂ)).re < -R₀ := hstep_far s (ha.trans hs.1)
        have hSL_s : ζ_star - ((s - t_star : ℝ) : ℂ) ∈ S_L := lt_trans hfar_s (by linarith)
        have hd1 := ((logStripMap_props hrec).2.1.differentiableAt (hS_open.mem_nhds hSL_s)).hasDerivAt
        have hd2 : HasDerivAt (fun y : ℝ => ζ_star - ((y - t_star : ℝ) : ℂ)) (-1) s := by
          simpa using (hasDerivAt_const s ζ_star).sub (Complex.ofRealCLM.hasDerivAt (x := s - t_star) |>.comp s
            ((hasDerivAt_id s).sub_const t_star))
        have hd3 := (hd1.comp s hd2).re
        simpa [g_re] using hd3
      obtain ⟨c_m, hc_m, hmv⟩ := exists_hasDerivAt_eq_slope g_re _ hab
        (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
        (fun s hs => hgd s ⟨hs.1.le, hs.2.le⟩)
      have hder_gt : 1 / 2 < -((deriv (logStripMap e q) (ζ_star - ((c_m - t_star : ℝ) : ℂ))).re) := by
        have h1 := hderiv_far _ (hstep_far c_m (ha.trans hc_m.1.le))
        have h2 := (Complex.abs_re_le_norm (deriv (logStripMap e q) (ζ_star - ((c_m - t_star : ℝ) : ℂ)) - (-1))).trans_lt h1
        rw [Complex.sub_re, Complex.neg_re, Complex.one_re, sub_neg_eq_add] at h2
        linarith [abs_lt.1 h2]
      have hga : g_re a = (Λ a).re := by simp [g_re, Λ, not_le.2 (by linarith : t_star < a)]
      have hgb : g_re b = (Λ b).re := by simp [g_re, Λ, not_le.2 (by linarith : t_star < b)]
      rw [hga, hgb] at hmv
      have := (lt_div_iff₀ (sub_pos.2 hab)).1 (hmv ▸ hder_gt)
      linarith
    let R_big : ℝ := R_step + max 0 (2 * (M_re - (Λ (t_star + R_step)).re)) + 2
    let u₁ : ℝ := t_star + R_big
    let u₂ : ℝ := t_star + R_big + 1
    have hu1_gt : t_star + R_step < u₁ := by
      dsimp [u₁, R_big]; linarith [le_max_left 0 (2 * (M_re - (Λ (t_star + R_step)).re))]
    have hu1_q : q < u₁ := ht_star_gt.trans (by linarith)
    have hu12 : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    have hK_zero_u : K_diff (u₁, u₂) = 0 := by
      -- (1) `logSecants univ M_line u₁ u₂ = 0` via `logSecants_eq_arg_of_re_gt_Iic`:
      have hM_re_lt : ∀ s ≤ u₁, (M_line s).re < (M_line u₂).re := fun s hs => by
        have hu2_q : q < u₂ := hu1_q.trans hu12
        have hu2_t : t_star < u₂ := by linarith
        have hMu2 : (M_line u₂).re = -ζ_star.re + (u₂ - t_star) := by
          simp [M_line, not_le.2 hu2_q, ζ_ext, not_le.2 hu2_t]
        rw [hMu2]
        by_cases hsq : s ≤ q
        · simp only [M_line, hsq, ↓reduceIte]; rw [hζ_q]; simp; linarith [hζ_star_SL]
        · push_neg at hsq; simp only [M_line, not_le.2 hsq, ↓reduceIte, ζ_ext]
          split_ifs with hst
          · simp; linarith [ht_star_min ⟨hsq.le, hst.trans ht_star_mem.2⟩]
          · simp; linarith
      have hM_u : logSecants univ M_line u₁ u₂ = 0 := by
        rw [logSecants_eq_arg_of_re_gt_Iic hM_prop hu12 hM_re_lt]
        have hu1_t : t_star < u₁ := by linarith
        have hu2_t : t_star < u₂ := by linarith
        have hsub1 : M_line u₂ - M_line u₁ = (1 : ℂ) := by
          simp only [M_line, not_le.2 hu1_q, not_le.2 (hu1_q.trans hu12), ↓reduceIte,
            ζ_ext, not_le.2 hu1_t, not_le.2 hu2_t, u₁, u₂]; push_cast; ring
        rw [hsub1, Complex.arg_one]
      -- (2) `logSecants univ Λ u₁ u₂ = (Λ u₂ - Λ u₁).arg` via `logSecants_eq_arg_of_re_gt_Iic`:
      have hΛ_re_lt : ∀ s ≤ u₁, (Λ s).re < (Λ u₂).re := fun s hs => by
        by_cases hs_step : s ≤ t_star + R_step
        · have h1 := hΛ_bd_le s hs_step
          have h2 := hΛ_re_grow (t_star + R_step) u₂ le_rfl (hu1_gt.trans hu12)
          have h3 : 2 * (M_re - (Λ (t_star + R_step)).re) < u₂ - (t_star + R_step) := by
            dsimp [u₂, R_big]; linarith [le_max_right 0 (2 * (M_re - (Λ (t_star + R_step)).re))]
          linarith
        · push_neg at hs_step
          have hgrow := hΛ_re_grow s u₂ hs_step.le (hs.trans_lt hu12)
          linarith [sub_pos.2 (hs.trans_lt hu12)]
      have hΛ_u : logSecants univ Λ u₁ u₂ = (Λ u₂ - Λ u₁).arg :=
        logSecants_eq_arg_of_re_gt_Iic hΛ_prop hu12 hΛ_re_lt
      -- (3) Both `|L_strip (ζ_ext u₁) (ζ_ext u₂) + π| < π/3` and `|(Λ u₂ - Λ u₁).arg| < π/3` by `hLstrip_far`!
      have hfar_1 : (ζ_ext u₁).re < -R₀ := by
        simpa [ζ_ext, not_le.2 (by linarith : t_star < u₁)] using hstep_far u₁ hu1_gt.le
      have hfar_2 : (ζ_ext u₂).re < -R₀ := by
        simpa [ζ_ext, not_le.2 (by linarith : t_star < u₂)] using hstep_far u₂ (hu1_gt.trans hu12).le
      have hfar_pair := hLstrip_far _ (hζext_SL u₁ hu1_q) _ (hζext_SL u₂ (hu1_q.trans hu12))
        (fun h => hu12.ne (hζext_inj hu1_q (hu1_q.trans hu12) h)) hfar_1 hfar_2
      have hΛ_sub_eq : Λ u₂ - Λ u₁ = (logStripMap e q (ζ_ext u₂) - logStripMap e q (ζ_ext u₁)) / (-(ζ_ext u₂ - ζ_ext u₁)) := by
        rw [hΛ_eq_strip u₁ hu1_q, hΛ_eq_strip u₂ (hu1_q.trans hu12)]
        have hden : -(ζ_ext u₂ - ζ_ext u₁) = 1 := by
          simp only [ζ_ext, not_le.2 (by linarith : t_star < u₁), not_le.2 (by linarith : t_star < u₂), ↓reduceIte,
            u₁, u₂]; push_cast; ring
        rw [hden, div_one]
      obtain ⟨j, hj⟩ := hK_int (u₁, u₂) ⟨hu1_q, hu12⟩
      have hlt_2pi : |K_diff (u₁, u₂)| < fullTurn := by
        dsimp only [K_diff]; rw [hM_u, zero_add, hΛ_u, hΛ_sub_eq]
        have h1 : |π + L_strip (ζ_ext u₁) (ζ_ext u₂)| < π / 3 := by rwa [add_comm]
        have h2 := hfar_pair.2
        have htri := abs_sub (π + L_strip (ζ_ext u₁) (ζ_ext u₂))
          ((logStripMap e q (ζ_ext u₂) - logStripMap e q (ζ_ext u₁)) / (-(ζ_ext u₂ - ζ_ext u₁))).arg
        unfold fullTurn; linarith [Real.pi_pos]
      rw [hj, abs_mul, abs_of_pos hft_pos] at hlt_2pi
      have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by nlinarith)
      have hj0 : j = 0 := by omega
      rw [hj, hj0]; simp
    -- Evaluate at `(p₁, p₂) = (q + (t_* - q)/3, q + 2*(t_* - q)/3) ∈ T_plus ∩ S_δ`!
    let p₁ := q + (t_star - q) / 3
    let p₂ := q + 2 * (t_star - q) / 3
    have hp₁_gt : q < p₁ := by dsimp [p₁]; linarith
    have hp12 : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
    have hp₂_le : p₂ ≤ t_star := by dsimp [p₂]; linarith
    have hp₁_Ioo : p₁ ∈ Ioo q s' := ⟨hp₁_gt, (hp12.le.trans hp₂_le).trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩
    have hp₂_Ioo : p₂ ∈ Ioo q s' := ⟨hp₁_gt.trans hp12, hp₂_le.trans_lt (ht_star_mem.2.trans_lt hr₁_lt)⟩
    have hp_unif : p₂ - p₁ < δ_unif := by
      dsimp [p₁, p₂]; linarith [ht_star_mem.2, hr₁_unif]
    refine ⟨p₁, hp₁_Ioo, p₂, hp₂_Ioo, hp12, hp_unif, ?_⟩
    have hK_p12 : K_diff (p₁, p₂) = 0 :=
      (N29_1.connected_turn_constant hTp_conv.isPreconnected hK_cont hK_int
        (show (p₁, p₂) ∈ T_plus from ⟨hp₁_gt, hp12⟩) (show (u₁, u₂) ∈ T_plus from ⟨hu1_q, hu12⟩)).trans hK_zero_u
    have hLf_p := hLf_decomp (u_of p₁) (hu_tiny p₁ ⟨hp₁_gt, hp12.le.trans (hp₂_le.trans ht_star_mem.2)⟩)
      (u_of p₂) (hu_tiny p₂ ⟨hp₁_gt.trans hp12, hp₂_le.trans ht_star_mem.2⟩)
      (fun h => hp12.ne (hζ_inj ⟨hp₁_gt.le, hp12.le.trans hp₂_le⟩ ⟨(hp₁_gt.trans hp12).le, hp₂_le⟩ (by dsimp [ζ_of]; rw [h])))
    have hu_add : ∀ p, u_of p + (c_tip : ℂ) = v.pos (t_rep p) := fun p => by dsimp [u_of]; ring
    rw [hu_add p₁, hu_add p₂, hΦ_eq_tipLog p₁ ⟨hp₁_gt, hp12.le.trans (hp₂_le.trans ht_star_mem.2)⟩,
        hΦ_eq_tipLog p₂ ⟨hp₁_gt.trans hp12, hp₂_le.trans ht_star_mem.2⟩] at hLf_p
    have hA_p := hAζ_eq_M p₁ p₂ hp₁_gt hp12 hp₂_le
    have hΛ_p := hΛ_eq_tipLog_sec p₁ p₂ hp12 hp₂_le
    have hζ1 : ζ_ext p₁ = o.lift (φ_og (u_of p₁)) := by simp [ζ_ext, hp12.le.trans hp₂_le, ζ_of]
    have hζ2 : ζ_ext p₂ = o.lift (φ_og (u_of p₂)) := by simp [ζ_ext, hp₂_le, ζ_of]
    dsimp only [D_tri, A_ζ, K_diff] at hA_p hK_p12 ⊢
    rw [ha_arg p₁ p₂ hp₁_Ioo hp₂_Ioo hp12, ← hΛ_p]
    rw [hζ1, hζ2] at hK_p12
    linarith
  -- Step 6: Conclude for ANY `(r₀, w₀) ∈ S_δ` whose `v.pos ∘ t_rep`-images lie in `points C_gate.cap`!
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hp_unif, hD_p12⟩ := hval_near_q
  refine ⟨δ_unif, hδ_unif, fun r₀ hr₀ w₀ hw₀ hrw hdiff hr₀_cap hw₀_cap => ?_⟩
  -- `C_gate.turn = L_f` on `points C_gate.cap` via `isPreconnected_open_sdiff_singleton`!
  have hLf_eq_Cturn : C_gate.turn (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) =
      L_f (v.pos (t_rep r₀)) (v.pos (t_rep w₀)) := by
    let z₁ := v.pos (t_rep r₀); let z₂ := v.pos (t_rep w₀)
    have hz₁_H : z₁ ∈ H := hv_H (ht_maps hr₀)
    have hz₁₂_ne : z₁ ≠ z₂ := fun h => hrw.ne (by
      have h1 : a.pos r₀ = a.pos w₀ := by rw [← ht_pos r₀ ⟨hr₀.1, hr₀.2.le⟩, ← ht_pos w₀ ⟨hw₀.1, hw₀.2.le⟩, h]
      rw [ha_pos r₀ ⟨hr₀.1.le, hr₀.2.le⟩, ha_pos w₀ ⟨hw₀.1.le, hw₀.2.le⟩] at h1
      exact hlog.inj (add_right_cancel h1))
    let S_cap := {p : ℂ × ℂ | p.1 ∈ points C_gate.cap ∧ p.2 ∈ points C_gate.cap ∧ p.1 ≠ p.2}
    have hcap_H : points C_gate.cap ⊆ H := hC.1
    have hdiff_int : ∀ p ∈ S_cap, ∃ j : ℤ, C_gate.turn p.1 p.2 - L_f p.1 p.2 = j * fullTurn := fun p hp => by
      have h1 := (hC.2.2.2.2.2.2.1.2 p.1 hp.1 p.2 hp.2.1 hp.2.2).1
      rw [hC_map] at h1
      have h2 := (hLf_pl.2 p.1 (hcap_H hp.1) p.2 (hcap_H hp.2.1) hp.2.2).1
      exact ArcTurn.argOf_sub h1 h2
    have hlim0 : Tendsto (fun w => C_gate.turn z₁ w - L_f z₁ w) (𝓝[≠] z₁) (𝓝 0) := by
      simpa [hC_arg hr₀_cap] using (hC.2.2.2.2.2.2.2.2 z₁ hr₀_cap).sub (hLf_diag z₁ hz₁_H)
    obtain ⟨r_b, hr_b, hball_cap⟩ := Metric.isOpen_iff.1 C_gate.cap.isOpen z₁ hr₀_cap
    obtain ⟨δ_0, hδ_0, hδ_sub⟩ := Metric.eventually_nhdsWithin_iff.1
      (hlim0.eventually (Metric.ball_mem_nhds (0 : ℝ) π))
    let w_near : ℂ := z₁ + ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ)
    have hw_ne : w_near ≠ z₁ := fun h => by
      have : ((min (r_b / 2) (δ_0 / 2) : ℝ) : ℂ) = 0 := by linear_combination h
      linarith [Complex.ofReal_eq_zero.1 this, lt_min (half_pos hr_b) (half_pos hδ_0)]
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
      rw [hj, abs_mul, abs_of_pos hft_pos] at hlt
      have : |j| < 1 := by exact_mod_cast (show |(j : ℝ)| < 1 by unfold fullTurn at hlt; nlinarith [Real.pi_pos])
      have hj0 : j = 0 := by omega
      rw [hj, hj0]; simp
    have hc_w : ContinuousOn (fun w => C_gate.turn z₁ w - L_f z₁ w) (points C_gate.cap \ {z₁}) :=
      (hC.2.2.2.2.2.2.1.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hr₀_cap, hw.1, Ne.symm hw.2⟩).sub
        (hLf_pl.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨hz₁_H, hcap_H hw.1, Ne.symm hw.2⟩)
    have hconst := N29_1.connected_turn_constant
      (isPreconnected_open_sdiff_singleton C_gate.cap.isOpen hC.2.1.isPreconnected z₁) hc_w
      (fun w hw => hdiff_int (z₁, w) ⟨hr₀_cap, hw.1, Ne.symm hw.2⟩) ⟨hw₀_cap, hz₁₂_ne.symm⟩ ⟨hw_cap, hw_ne⟩
    linarith [hw_0]
  rw [hLf_eq_Cturn]
  exact (N29_1.connected_turn_constant hSδ_conv.isPreconnected hD_cont hD_int
    (show (r₀, w₀) ∈ S_δ from ⟨hr₀, hw₀, hrw, hdiff⟩) (show (p₁, p₂) ∈ S_δ from ⟨hp₁, hp₂, hp12, hp_unif⟩)).trans hD_p12

/-! ## Section 4: Whole-Plane Bank Alignment & `cutBankRead` Time-Shift Conservation -/

/-- Shifting a `PlaneRay` by `addIndex j` shifts `extMean p s` by `+j * p.r`. -/
theorem extMean_addIndex {p : Seed} (hp : p.good) (e : PlaneRay) (j : ℤ) (s : ℝ) (w : ℂ) :
    (e.addIndex j).extMean p s w = e.extMean p s w + (j : ℝ) * p.r := by
  unfold PlaneRay.extMean
  have hj_eq : (e.addIndex j).jCoord s w = e.jCoord s w := by
    unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv PlaneRay.trace PlaneRay.addIndex; rfl
  have hct_eq : (e.addIndex j).chartTerm p s w = e.chartTerm p s w := by
    unfold PlaneRay.chartTerm PlaneRay.extLog PlaneRay.exterior PlaneRay.domain PlaneRay.jCoord
      PlaneRay.j PlaneRay.inv PlaneRay.trace PlaneRay.addIndex; rfl
  have h1 := N29_1.harmonic_raw_normalized hp (e.addIndex j) s (e.jCoord s w)
  have h2 := N29_1.harmonic_raw_normalized hp e s (e.jCoord s w)
  have hinit_eq : (e.addIndex j).initial p.ρ s = e.initial p.ρ s := by
    unfold PlaneRay.initial PlaneRay.w PlaneRay.v PlaneRay.addIndex
    have hft : fracTurn (e.U s + (j : ℝ) * fullTurn) = fracTurn (e.U s) :=
      N24_5Scale.fracTurn_congr (by
        rw [N21_2.cis_add]; unfold fullTurn
        rw [show (j : ℝ) * (2 * π) = (j : ℝ) * (2 * π) from rfl, N21_2.cis_int, mul_one])
    rw [hft]
  have hU_add : (e.addIndex j).U s = e.U s + (j : ℝ) * fullTurn := rfl
  have hft_eq : fracTurn ((e.addIndex j).U s) = fracTurn (e.U s) := by
    rw [hU_add]
    exact N24_5Scale.fracTurn_congr (by
      rw [N21_2.cis_add]; unfold fullTurn; rw [N21_2.cis_int, mul_one])
  rw [hj_eq, hct_eq, h1, h2, hinit_eq, hft_eq, hU_add]
  have hft_ne : fullTurn ≠ 0 := by unfold fullTurn; positivity
  field_simp [hft_ne]; ring

/-- Shifting the plane field `H` by a real constant `d` shifts `cutBankRead p e s H n`
by `+d` for all sufficiently large `n`. -/
theorem cutBankRead_shift {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (H : PlaneField) (d : ℝ) :
    ∀ᶠ n in atTop, N29_1.cutBankRead p e s (shift H d) n = N29_1.cutBankRead p e s H n + d := by
  let e' := e.viewedAt s
  have he' := N24_5Scale.viewedAt_generated s he
  let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ) * z) (fun _ => -p.b * s) H
  have hG_sh : pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ) * z) (fun _ => -p.b * s) (shift H d) = shift G d := by
    ext φ
    exact PlaneTurn.pullAdd_shift (differentiableOn_const _ |>.mul differentiableOn_id)
      (fun _ _ _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne') h)
      (mapsTo_univ _ _) continuousOn_const d (-p.b * s) (fun _ _ => by ring) H |> fun heq => congrArg (· φ) heq
  filter_upwards [N29_1.cutBankRead_viewedAt hp he s (shift H d),
    N29_1.cutBankRead_viewedAt hp he s H,
    N29_1.selectedBankRead_shift hp e' he' G d] with n h1 h2 h3
  rw [h1, h2, hG_sh, h3]; ring

/-- **Real bank limit agreement across ANY deterministic cut `s : ℝ`** (positive, zero, or negative!):
On `entrance p`, if `cutBankRead p x.1 0 x.2.rep n → u x` and `cutBankRead p x.1 s x.2.rep n → v x`,
then `u x = v x` a.e.! -/
theorem ae_cutBankRead_eq_any {p : Seed} (hp : p.good) (s : ℝ) {u v : PlanePair p → ℝ}
    (hends : ∀ᵐ x ∂entrance p,
      Tendsto (fun n => N29_1.cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => N29_1.cutBankRead p x.1 s x.2.rep n) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂entrance p, u x = v x := by
  have hpos_case : ∀ {c : ℝ}, 0 < c → ∀ {u' v' : PlanePair p → ℝ},
      (∀ᵐ x ∂entrance p,
        Tendsto (fun n => N29_1.cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 (u' x)) ∧
        Tendsto (fun n => N29_1.cutBankRead p x.1 c x.2.rep n) atTop (𝓝 (v' x))) →
      ∀ᵐ x ∂entrance p, u' x = v' x := by
    intro c hc u' v' hends'
    choose R hRm hRe using fun t n => N29_1.exists_measurable_cutBankRead p t n
    obtain ⟨ε, hε, τ, hτ, hInc⟩ := N29_1.short_bank_increment_inMeasure hp R hRm hRe
    let P := entrance p
    let E := fun m => N29_1.bankPartitionEvent (p := p) c ε τ m
    let V := fun n (x : PlanePair p) => R c n (x.1, x.2.rep)
    let U := fun n (x : PlanePair p) => R 0 n (x.1, x.2.rep)
    haveI := N24_5.isProb_entrance hp
    have hE (m : ℕ) : MeasurableSet (E m) := N29_1.measurableSet_bankPartitionEvent c ε τ m
    have hcanon := (N24_5.isEntrance hp).2.2.1
    have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
      filter_upwards [hcanon] with x hx
      exact N29_1.exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
    have hUV : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u' x)) ∧
        Tendsto (fun n => V n x) atTop (𝓝 (v' x)) := by
      filter_upwards [hends', hcanon] with x hx hcan
      have he : x.1.generated := fun t => (hcan.2 t).1
      exact ⟨hx.1.congr' (Eventually.of_forall fun n => (hRe 0 n x.1 he x.2.rep).symm),
        hx.2.congr' (Eventually.of_forall fun n => (hRe c n x.1 he x.2.rep).symm)⟩
    have hlocal (m : ℕ) : ∀ᵐ x ∂P.restrict (E m), u' x = v' x := by
      let Z := fun n j (x : PlanePair p) => R (N29_1.bankPartition c m j) n (x.1, x.2.rep)
      by_cases hw : c / (m + 1 : ℕ) ≤ τ
      · have hz (j : ℕ) (hj : j < m + 1) : TendstoInMeasure (P.restrict (E m))
            (fun n x => Z n (j + 1) x - Z n j x) atTop (fun _ => 0) := by
          have hs := (N29_1.bankPartition_mem hc.le (m := m) (j := j) hj.le).1
          have hgap := N29_1.bankPartition_gap c m j
          have ht : N29_1.bankPartition c m j < N29_1.bankPartition c m (j + 1) := by
            have hp' : 0 < c / (m + 1 : ℕ) := by positivity
            linarith
          refine hInc (E m) hs ht (hgap.trans_le hw) ?_
          filter_upwards [ae_restrict_mem (hE m), ae_restrict_of_ae hcanon] with x hx hcan
          exact fun t ht' => N29_1.bankPartitionEvent_osc hx (N24_5.continuous_U_of_generated (fun r => (hcan.2 r).1)) hj ht'
        have hh := N29_1.tendstoInMeasure_telescoping (m + 1) hz
        have ht : TendstoInMeasure (P.restrict (E m)) (fun n x => V n x - U n x) atTop (fun _ => 0) := by
          simpa only [Z, N29_1.bankPartition_end, N29_1.bankPartition_zero, U, V] using hh
        obtain ⟨ns, hns, hns'⟩ := ht.exists_seq_tendsto_ae
        filter_upwards [ae_restrict_of_ae hUV, hns'] with x hx h'
        have hl := tendsto_nhds_unique ((hx.2.sub hx.1).comp hns.tendsto_atTop) h'
        linarith
      · have hEmpty : E m = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hw hx.1
        rw [hEmpty, Measure.restrict_empty, ae_zero]; simp
    have hall : ∀ᵐ x ∂P, ∀ m, x ∈ E m → u' x = v' x :=
      ae_all_iff.2 fun m => (ae_restrict_iff' (hE m)).1 (hlocal m)
    filter_upwards [hall, hcover] with x hx ⟨m, hm⟩
    exact hx m hm
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · -- `s < 0`: pull back via `N24_4.stationary hp s` (`rescale p s`) with `c := -s > 0`!
    have hstat := N24_4.stationary hp s
    have hinv_law := N24_4.stationary hp (-s)
    let T_s := N24_4.rescale p s
    let T_ns := N24_4.rescale p (-s)
    let u' : PlanePair p → ℝ := fun y =>
      let x := T_ns y
      let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ) * z) (fun _ => -p.b * s) x.2.rep
      let m_s : ℤ := ⌊G (unitTest ⊤) / p.r⌋
      v x - (m_s : ℝ) * p.r - (fracTurn (x.1.U s) - x.1.U s) * (p.r / fullTurn)
    let v' : PlanePair p → ℝ := fun y =>
      let x := T_ns y
      let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ) * z) (fun _ => -p.b * s) x.2.rep
      let m_s : ℤ := ⌊G (unitTest ⊤) / p.r⌋
      u x - (m_s : ℝ) * p.r - (fracTurn (x.1.U s) - x.1.U s) * (p.r / fullTurn)
    have hcanon := (N24_5.isEntrance hp).2.2.1
    have hT_ends : ∀ᵐ y ∂entrance p,
        Tendsto (fun n => N29_1.cutBankRead p y.1 0 y.2.rep n) atTop (𝓝 (u' y)) ∧
        Tendsto (fun n => N29_1.cutBankRead p y.1 (-s) y.2.rep n) atTop (𝓝 (v' y)) := by
      have hp1 := hinv_law.quasiMeasurePreserving.ae hends
      have hp2 := hinv_law.quasiMeasurePreserving.ae hcanon
      filter_upwards [hp1, hp2, hcanon] with y ⟨hu_x, hv_x⟩ hcan_x hcan_y
      let x := T_ns y
      have he_x : x.1.generated := fun t => (hcan_x.2 t).1
      have he_y : y.1.generated := fun t => (hcan_y.2 t).1
      have hN_x : x.1.normalized := hcan_x.1
      have hN_y : y.1.normalized := hcan_y.1
      have hy_eq : T_s x = y := by
        have := N24_4.rescale_inverse hp (-s) y hN_y
        simpa [T_s, T_ns, x, neg_neg] using this
      let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ) * z) (fun _ => -p.b * s) x.2.rep
      let m_s : ℤ := ⌊G (unitTest ⊤) / p.r⌋
      have hy2_eq : y.2 = reduceField p.r G := by
        have h2 := congrArg Prod.snd hy_eq.symm
        simpa [T_s, N24_4.rescale, ModField.inChart, G] using h2
      have hm_eq : shift y.2.rep ((m_s : ℝ) * p.r) = G := by
        rw [hy2_eq]; exact N29_2.rep_actual_shift hp G
      have hy1_eq : y.1 = x.1.viewedAt s := (congrArg Prod.fst hy_eq).symm
      constructor
      · -- At `0`: `cutBankRead p y.1 0 y.2.rep n → u' y`
        have hsh := N29_1.selectedBankRead_shift hp y.1 he_y y.2.rep ((m_s : ℝ) * p.r)
        rw [hm_eq] at hsh
        have hcv := N29_1.cutBankRead_viewedAt hp he_x s x.2.rep
        have hlim := (hv_x.sub_const ((m_s : ℝ) * p.r)).sub_const ((fracTurn (x.1.U s) - x.1.U s) * (p.r / fullTurn))
        refine hlim.congr' ?_
        filter_upwards [hsh, hcv] with n hs1 hc1
        rw [N29_1.cutBankRead_zero he_y hN_y y.2.rep n]
        have hcast : N29_2.selectedBankRead p n (⟨x.1.viewedAt s, N24_5Scale.viewedAt_generated s he_x⟩, G) =
            N29_2.selectedBankRead p n (⟨y.1, he_y⟩, G) := by
          congr 1; exact Prod.ext (Subtype.ext hy1_eq.symm) rfl
        rw [hc1, hcast, hs1]; ring
      · -- At `-s`: `cutBankRead p y.1 (-s) y.2.rep n → v' y`
        have hsh := cutBankRead_shift hp he_y (-s) y.2.rep ((m_s : ℝ) * p.r)
        rw [hm_eq] at hsh
        have hcv := N29_1.cutBankRead_viewedAt hp he_y (-s) G
        have hy_undo : y.1.viewedAt (-s) = x.1 := by
          rw [hy1_eq]; exact N24_4.undo_viewed hN_x s
        have hG_undo : pullAdd ⊤ (fun z : ℂ => (Real.exp (-s) : ℂ) * z) (fun _ => -p.b * (-s)) G = x.2.rep := by
          dsimp only [G]
          have hcomp := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := ⊤)
            (f := fun z : ℂ => (Real.exp s : ℂ) * z) (g := fun z : ℂ => (Real.exp (-s) : ℂ) * z)
            (differentiableOn_const _ |>.mul differentiableOn_id)
            (fun _ _ _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne') h)
            (mapsTo_univ _ _)
            (differentiableOn_const _ |>.mul differentiableOn_id)
            (fun _ _ _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos (-s)).ne') h)
            (mapsTo_univ _ _)
            continuousOn_const continuousOn_const x.2.rep
          rw [← hcomp]
          have hfg : (fun z : ℂ => (Real.exp s : ℂ) * ((Real.exp (-s) : ℂ) * z)) = id := by
            funext z; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              Complex.ofReal_one, one_mul]; rfl
          have hadd : (fun _ : ℂ => -p.b * s + -p.b * -s) = fun _ => 0 := by funext _; ring
          simpa only [Function.comp_def, hfg, hadd] using N4_6.pullAdd_id le_rfl (fun _ => 0) (fun _ => rfl) x.2.rep
        have hU_undo : fracTurn (y.1.U (-s)) - y.1.U (-s) = -(fracTurn (x.1.U s) - x.1.U s) := by
          have hyU : y.1.U (-s) = fracTurn (x.1.U s) + x.1.U 0 - x.1.U s := by
            rw [hy1_eq]; simp [PlaneRay.viewedAt]; ring
          have hft : fracTurn (y.1.U (-s)) = x.1.U 0 := by
            rw [hyU]
            have hcis : cis (fracTurn (x.1.U s) + x.1.U 0 - x.1.U s) = cis (x.1.U 0) := by
              rw [show fracTurn (x.1.U s) + x.1.U 0 - x.1.U s = (fracTurn (x.1.U s) - x.1.U s) + x.1.U 0 by ring,
                N21_2.cis_add]
              have h1 : cis (fracTurn (x.1.U s) - x.1.U s) = 1 := by
                rw [sub_eq_add_neg, N21_2.cis_add, N24_5Scale.cis_fracTurn, ← N21_2.cis_add, add_neg_cancel]
                simp [cis]
              rw [h1, one_mul]
            exact (N24_5Scale.fracTurn_congr hcis).trans hN_x.symm
          rw [hft, hyU]; ring
        have hlim := (hu_x.sub_const ((m_s : ℝ) * p.r)).sub_const ((fracTurn (x.1.U s) - x.1.U s) * (p.r / fullTurn))
        refine hlim.congr' ?_
        filter_upwards [hsh, hcv] with n hs1 hc1
        rw [N29_1.cutBankRead_zero he_x hN_x x.2.rep n]
        have hcast : N29_2.selectedBankRead p n (⟨y.1.viewedAt (-s), N24_5Scale.viewedAt_generated (-s) he_y⟩,
            pullAdd ⊤ (fun z : ℂ => (Real.exp (-s) : ℂ) * z) (fun _ => -p.b * -s) G) =
            N29_2.selectedBankRead p n (⟨x.1, he_x⟩, x.2.rep) := by
          congr 1; exact Prod.ext (Subtype.ext hy_undo) hG_undo
        rw [hcast, hU_undo] at hc1
        linarith
    have heq_y := hpos_case (neg_pos.2 hneg) hT_ends
    have heq_x := hstat.quasiMeasurePreserving.ae heq_y
    filter_upwards [heq_x, hcanon] with x hx hcan_x
    have hinv_x : T_ns (T_s x) = x := N24_4.rescale_inverse hp s x hcan_x.1
    dsimp only [u', v'] at hx; rw [hinv_x] at hx; linarith
  · filter_upwards [hends] with x ⟨h1, h2⟩; exact tendsto_nhds_unique h1 h2
  · exact hpos_case hpos hends

/-- **Zero global period shift in the whole-plane case (`b.U = ⊤`)**:
If `b.U = ⊤`, `SplitMean b P G_i h A_i M_i`, `(e x, reduceField p.r (moveField ⊤ (z i) (θ i * chi k) (h x))) ~ entrance p`,
`((e x).addIndex (j_e x)).aligned p (moveField ⊤ (z i) (θ i * chi k) (h x))`, and on `A_i x`
`hvalue (M_i x) w + θ i * chi k = (e x).mean p q_i (w - z i) + n_glob x * p.r`,
then for `P`-a.e. `x` with `q_i < endTime`: **`n_glob x = j_e x`**! -/
theorem ae_plane_mean_shift_eq_index {Ω : Type} [mΩ : MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k) (hUtop : b.U = ⊤)
    {P : Measure Ω} [IsProbabilityMeasure P] {G_i : MeasurableSpace Ω} (hGi : G_i ≤ mΩ)
    {z_i : ℂ} {θ_i q_i : ℝ} {h M_i : Ω → Fld b.U} {A_i : Ω → Window}
    (hSM : SplitMean b P G_i h A_i M_i)
    (p := Seed.flow k 0 0)
    {e : Ω → PlaneRay}
    (he_law : HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ z_i (θ_i * chi k) (h x)))) (entrance p))
    {j_e n_glob : Ω → ℤ} {E_cut : Set Ω}
    (hcut_eq : ∀ᵐ x ∂P, x ∈ E_cut →
      (e x).generated ∧ (e x).normalized ∧
      ((e x).addIndex (j_e x)).aligned p (moveField ⊤ z_i (θ_i * chi k) (h x)) ∧
      points (A_i x) = (fun w => w + z_i) '' (e x).outside q_i ∧
      (∀ w ∈ (e x).exterior q_i, hvalue (M_i x) (w + z_i) + θ_i * chi k - (e x).extMean p q_i w = (n_glob x : ℝ) * p.r))
    (hfq_rec : ∀ (a_code : ℕ),
      let a_o := N29_2.code a_code
      let W_c := hCap (2 * N29_2.radius a_o)
      ∃ f_c : Ω → ℂ → ℂ, Recorded P G_i f_c ∧
        (∀ᵐ x ∂P, DifferentiableOn ℂ (f_c x) (points W_c) ∧ InjOn (f_c x) (points W_c) ∧
          MapsTo (f_c x) (points W_c) (points b.U)) ∧
        (∀ᵐ x ∂P, x ∈ E_cut → N29_1.cutOpeningCode p (e x) q_i = a_o →
          ∀ w ∈ points W_c, f_c x w = localCoord ((e x).inv q_i) ((N29_1.cutOpening p (e x) q_i).f w) + z_i)) :
    ∀ᵐ x ∂P, x ∈ E_cut → n_glob x = j_e x := by
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  have hpr_pos : 0 < p.r := N21_2.seed_r_pos hp
  let H_i : Ω → PlaneField := fun x => moveField ⊤ z_i (θ_i * chi k) (h x)
  let Φ_ent : Ω → PlanePair p := fun x => (e x, reduceField p.r (H_i x))
  -- Step 1: Under `entrance p`, `cutBankRead p y.1 q_i y.2.rep n - cutBankRead p y.1 0 y.2.rep n → 0` a.e.
  have hent_diff0 : ∀ᵐ y ∂entrance p,
      Tendsto (fun n => N29_1.cutBankRead p y.1 q_i y.2.rep n - N29_1.cutBankRead p y.1 0 y.2.rep n) atTop (𝓝 0) := by
    have h0 := N28_3.ae_entrance_aligned hp
    have hq := (N24_4.stationary hp q_i).quasiMeasurePreserving.ae (N28_3.ae_entrance_aligned hp)
    have hcanon := (N24_5.isEntrance hp).2.2.1
    let u_lim : PlanePair p → ℝ := fun y => limUnder atTop (fun n => N29_1.cutBankRead p y.1 0 y.2.rep n)
    let v_lim : PlanePair p → ℝ := fun y => limUnder atTop (fun n => N29_1.cutBankRead p y.1 q_i y.2.rep n)
    have hends : ∀ᵐ y ∂entrance p,
        Tendsto (fun n => N29_1.cutBankRead p y.1 0 y.2.rep n) atTop (𝓝 (u_lim y)) ∧
        Tendsto (fun n => N29_1.cutBankRead p y.1 q_i y.2.rep n) atTop (𝓝 (v_lim y)) := by
      filter_upwards [h0, hq, hcanon] with y ⟨j₀, hj₀⟩ ⟨j_q, hj_q⟩ hcan
      have he : y.1.generated := fun t => (hcan.2 t).1
      have hN : y.1.normalized := hcan.1
      have hlim0 : Tendsto (fun n => N29_1.cutBankRead p y.1 0 y.2.rep n) atTop (𝓝 ((j₀ : ℝ) * p.r)) := by
        let a₀ := N29_1.cutOpeningCode p y.1 0
        let o₀ := N29_1.cutOpening p y.1 0
        obtain ⟨hv₀, hu₀, hI₀, _⟩ := N29_1.cutOpening_ready hp he 0
        have ho₀_a : o₀.a = y.1.lifted p.ρ 0 := by
          unfold o₀ N29_1.cutOpening PlaneTurn.before PlaneRay.lifted PlaneRay.w PlaneRay.v PlaneRay.V
          rw [← hN]; congr 1; ring
        have hbl := N29_1.bankLimit_of_aligned_index (N24_5Ray.atTip_of_generated he 0).1 ho₀_a hv₀ hu₀ hj₀
        have hht : o₀.word.heights p.q o₀.x = if N29_2.anchor a₀ < 0 then -lam p.q else lam p.q :=
          N29_2.heights_at_unforced hu₀ p.q
        refine (hbl.sub_const (o₀.word.heights p.q o₀.x) |>.mono_right (by ring_nf)).congr' (Eventually.of_forall fun n => ?_)
        rw [N29_1.cutBankRead_zero he hN y.2.rep n]
        dsimp [N29_2.selectedBankRead, N29_1.capBankRead, N29_1.openingPullback]
        rw [hht, hI₀]; rfl
      have hlimq : ∃ L : ℝ, Tendsto (fun n => N29_1.cutBankRead p y.1 q_i y.2.rep n) atTop (𝓝 L) := by
        let yq := N24_4.rescale p q_i y
        have heyq : yq.1.generated := N24_5Scale.viewedAt_generated q_i he
        have hNyq : yq.1.normalized := N24_4.normalized_viewed y.1 q_i
        let a_q := N29_1.cutOpeningCode p yq.1 0
        let o_q := N29_1.cutOpening p yq.1 0
        obtain ⟨hvq, huq, hIq, _⟩ := N29_1.cutOpening_ready hp heyq 0
        have hoq_a : o_q.a = yq.1.lifted p.ρ 0 := by
          unfold o_q N29_1.cutOpening PlaneTurn.before PlaneRay.lifted PlaneRay.w PlaneRay.v PlaneRay.V
          rw [← hNyq]; congr 1; ring
        have hbl := N29_1.bankLimit_of_aligned_index (N24_5Ray.atTip_of_generated heyq 0).1 hoq_a hvq huq hj_q
        let G := pullAdd ⊤ (fun z : ℂ => (Real.exp q_i : ℂ) * z) (fun _ => -p.b * q_i) y.2.rep
        let m_q : ℤ := ⌊G (unitTest ⊤) / p.r⌋
        have hm_eq : shift yq.2.rep ((m_q : ℝ) * p.r) = G := by
          have : yq.2 = reduceField p.r G := rfl
          rw [this]; exact N29_2.rep_actual_shift hp G
        have hsh := N29_1.selectedBankRead_shift hp yq.1 heyq yq.2.rep ((m_q : ℝ) * p.r)
        rw [hm_eq] at hsh
        have hcv := N29_1.cutBankRead_viewedAt hp he q_i y.2.rep
        refine ⟨(j_q : ℝ) * p.r + (m_q : ℝ) * p.r + (fracTurn (y.1.U q_i) - y.1.U q_i) * (p.r / fullTurn), ?_⟩
        have hht : o_q.word.heights p.q o_q.x = if N29_2.anchor a_q < 0 then -lam p.q else lam p.q :=
          N29_2.heights_at_unforced huq p.q
        have hsel : Tendsto (fun n => N29_2.selectedBankRead p n (⟨yq.1, heyq⟩, yq.2.rep)) atTop (𝓝 ((j_q : ℝ) * p.r)) := by
          refine (hbl.sub_const (o_q.word.heights p.q o_q.x) |>.mono_right (by ring_nf)).congr' (Eventually.of_forall fun n => ?_)
          dsimp [N29_2.selectedBankRead, N29_1.openingPullback]
          rw [hht, hIq]; rfl
        refine ((hsel.add_const ((m_q : ℝ) * p.r)).add_const ((fracTurn (y.1.U q_i) - y.1.U q_i) * (p.r / fullTurn))).congr' ?_
        filter_upwards [hsh, hcv] with n hs1 hc1
        rw [hc1, hs1]
      obtain ⟨L_q, hLq⟩ := hlimq
      exact ⟨hlim0.limUnder_eq.symm ▸ hlim0, hLq.limUnder_eq.symm ▸ hLq⟩
    filter_upwards [hends, ae_cutBankRead_eq_any hp q_i hends] with y ⟨h1, h2⟩ heq
    simpa [heq] using h2.sub h1
  -- Step 2: Pull `hent_diff0` back to `P` via `he_law` to get `cutBankRead p (e x) q_i (H_i x) n → j_e x * p.r` on `E_cut`!
  have hj_lim : ∀ᵐ x ∂P, x ∈ E_cut →
      Tendsto (fun n => N29_1.cutBankRead p (e x) q_i (H_i x) n) atTop (𝓝 ((j_e x : ℝ) * p.r)) := by
    filter_upwards [hcut_eq, ae_of_ae_map he_law.1 (he_law.2.symm ▸ hent_diff0)] with x hx hdiff hxE
    obtain ⟨he, hN, halign, _, _⟩ := hx hxE
    let m_x : ℤ := ⌊H_i x (unitTest ⊤) / p.r⌋
    have hm_eq : shift (Φ_ent x).2.rep ((m_x : ℝ) * p.r) = H_i x := N29_2.rep_actual_shift hp (H_i x)
    have h0_lim : Tendsto (fun n => N29_1.cutBankRead p (e x) 0 (H_i x) n) atTop (𝓝 ((j_e x : ℝ) * p.r)) := by
      let a₀ := N29_1.cutOpeningCode p (e x) 0
      let o₀ := N29_1.cutOpening p (e x) 0
      obtain ⟨hv₀, hu₀, hI₀, _⟩ := N29_1.cutOpening_ready hp he 0
      have ho₀_a : o₀.a = (e x).lifted p.ρ 0 := by
        unfold o₀ N29_1.cutOpening PlaneTurn.before PlaneRay.lifted PlaneRay.w PlaneRay.v PlaneRay.V
        rw [← hN]; congr 1; ring
      have hbl := N29_1.bankLimit_of_aligned_index (N24_5Ray.atTip_of_generated he 0).1 ho₀_a hv₀ hu₀ halign
      have hht : o₀.word.heights p.q o₀.x = if N29_2.anchor a₀ < 0 then -lam p.q else lam p.q :=
        N29_2.heights_at_unforced hu₀ p.q
      refine (hbl.sub_const (o₀.word.heights p.q o₀.x) |>.mono_right (by ring_nf)).congr' (Eventually.of_forall fun n => ?_)
      rw [N29_1.cutBankRead_zero he hN (H_i x) n]
      dsimp [N29_2.selectedBankRead, N29_1.openingPullback]
      rw [hht, hI₀]; rfl
    have hsh0 := cutBankRead_shift hp he 0 (Φ_ent x).2.rep ((m_x : ℝ) * p.r)
    have hshq := cutBankRead_shift hp he q_i (Φ_ent x).2.rep ((m_x : ℝ) * p.r)
    rw [hm_eq] at hsh0 hshq
    have hdiff_H : Tendsto (fun n => N29_1.cutBankRead p (e x) q_i (H_i x) n - N29_1.cutBankRead p (e x) 0 (H_i x) n)
        atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [hsh0, hshq] with n h1 h2
      rw [h1, h2]; ring
    simpa using hdiff_H.add h0_lim
  -- Step 3: For each opening code `a_code : ℕ`, apply `ae_corridor_prop_of_splitMean` to the zero-mean residual
  -- `h - M_i` (`SplitMean` with `M = 0` and `.absolute` gauge!) pulled back onto `W_c := hCap (2 * R_c)`!
  obtain ⟨E_noise, _, hEn_ae, hEn_good⟩ := N28_3.exists_uniform_disk_noise_bank_event
  let b_abs : Background := ⟨b.U, .absolute, fun _ => 0, gffLaw b.U 0⟩
  have hSM_res : SplitMean b_abs P G_i (fun x => h x - M_i x) A_i (fun _ => 0) := by
    refine ⟨hSM.1, aemeasurable_const, ⟨aemeasurable_const, fun B _ => by
      by_cases h0 : (0 : Fld b.U) ∈ B
      · exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun _ => by simp [h0]⟩
      · exact ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => by simp [h0]⟩⟩,
      Eventually.of_forall fun x => ⟨fun _ => 0, fun _ _ => analyticAt_const.harmonicAt_re, fun φ _ => by simp⟩,
      by simpa only [sub_zero] using hSM.2.2.2.2⟩
  have hres_code : ∀ a_code : ℕ,
      let a_o := N29_2.code a_code
      let W_c := hCap (2 * N29_2.radius a_o)
      let φ_c := fun n => bankTest W_c (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_o) (N29_2.anchor a_o))) n
      ∀ᵐ x ∂P, x ∈ E_cut → N29_1.cutOpeningCode p (e x) q_i = a_o →
        Tendsto (fun n => pullAdd W_c (fun w => localCoord ((e x).inv q_i) ((N29_1.cutOpening p (e x) q_i).f w) + z_i)
          (fun _ => 0) (h x - M_i x) (φ_c n)) atTop (𝓝 0) := by
    intro a_code a_o W_c φ_c
    by_cases hex : ∃ (w_r v_r : ℝ),
        let o_ref := PlaneTurn.before w_r v_r p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o)
        o_ref.valid ∧ o_ref.interval = N29_2.unmarkedAnchorInterval (N29_2.radius a_o) (N29_2.anchor a_o)
    · obtain ⟨w_r, v_r, hv_ref, hI_ref⟩ := hex
      let o_ref := PlaneTurn.before w_r v_r p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o)
      obtain ⟨f_c, hf_c_rec, hf_c_conf, hf_c_eq⟩ := hfq_rec a_code
      have hWc_le : W_c ≤ hWin := fun w hw => hw.1
      let μ_ref : Measure (Fld W_c) := (gffLaw hWin 0).map (restrictField W_c)
      let Q_c : Fld W_c → Prop := fun K => Tendsto (fun n => K (φ_c n)) atTop (𝓝 0)
      have hQ_ref : ∀ᵐ K ∂μ_ref, Q_c K := by
        have hof_diff : DifferentiableOn ℂ o_ref.f H := fun w hw => by
          have hne : w - star o_ref.z ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith [hv_ref.2.1, hv_ref.2.2.1, hw]
          exact (PlaneTurn.hasDerivAt_f w_r v_r p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o) hne).differentiableAt.differentiableWithinAt
        have hof_bij : IsConformalBijection o_ref.f H D :=
          ⟨hof_diff, ⟨fun w hw => opening_f_maps_H hv_ref hw, fun w₁ hw₁ w₂ hw₂ h => opening_f_injOn hv_ref hw₁ hw₂ h,
            fun u hu => ⟨o_ref.inv u, opening_inv_maps_D hv_ref hu, opening_f_inv hv_ref hu⟩⟩⟩
        have hpull_law : (gffLaw dWin 0).map (pullAdd hWin o_ref.f (fun _ => 0)) = gffLaw hWin 0 := by
          have hZ_d := N25_2.isZeroBoundaryGFF_gffLaw_zero LQGMetric.zbAdmissible_D
          have hPm := N4_6.measurable_pullAdd hof_bij.1 hof_bij.2.injOn hof_bij.2.mapsTo continuousOn_const
          refine N25_2.map_eq_gffLaw_zero LQGMetric.zbAdmissible_H ?_
          have hZ_pull : IsZeroBoundaryGFF hWin (pullAdd hWin o_ref.f (fun _ => 0)) (gffLaw dWin 0) :=
            SupercriticalConformalCovariance.ZBConformal.isZeroBoundaryGFF_conformal hof_bij hZ_d
          exact hZ_pull.of_map_eq hPm.aemeasurable rfl
        have hno_disk : ∀ᵐ g ∂gffLaw dWin 0, g ∈ E_noise :=
          hEn_ae (N25_2.isZeroBoundaryGFF_gffLaw_zero LQGMetric.zbAdmissible_D)
        have hQ_H : ∀ᵐ g ∂gffLaw hWin 0, Tendsto (fun n => g (testIncl W_c hWin (φ_c n))) atTop (𝓝 0) := by
          rw [← hpull_law]
          refine ae_map_of_ae (N4_6.measurable_pullAdd hof_bij.1 hof_bij.2.injOn hof_bij.2.mapsTo continuousOn_const).aemeasurable ?_
          filter_upwards [hno_disk] with g hg
          have h1 := hEn_good g hg w_r v_r p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o) hv_ref
          obtain ⟨P_H, hPH_supp, hPH_eval, _, hPH_jac⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin)
            hof_bij.1 hof_bij.2.injOn hof_bij.2.mapsTo continuousOn_const
          obtain ⟨P_W, hPW_supp, hPW_eval, _, hPW_jac⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := W_c)
            (hof_bij.1.mono hWc_le) (hof_bij.2.injOn.mono hWc_le) (hof_bij.2.mapsTo.mono_left hWc_le) continuousOn_const
          refine h1.congr' (Eventually.of_forall fun n => ?_)
          change pullAdd hWin o_ref.f (fun _ => 0) g (testIncl W_c hWin (φ_c n)) = _
          have hPW_eq_open : pullAdd W_c o_ref.f (fun _ => 0) g (φ_c n) = g (P_W (φ_c n)) := by
            rw [hPW_eval]; simp
          rw [hPH_eval]; simp only [zero_mul, integral_zero, add_zero]
          have hP_same : P_H (testIncl W_c hWin (φ_c n)) = P_W (φ_c n) := by
            ext z
            by_cases hz : z ∈ o_ref.f '' points W_c
            · obtain ⟨w, hwW, rfl⟩ := hz
              have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hof_bij.1 hof_bij.2.injOn (hWc_le hwW)
              have hsq : ‖deriv o_ref.f w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
              have hL := hPH_jac (testIncl W_c hWin (φ_c n)) w (hWc_le hwW)
              have hR := hPW_jac (φ_c n) w hwW
              rw [coe_testIncl hWc_le] at hL
              exact mul_right_cancel₀ hsq (hL.trans hR.symm)
            · have hR0 : P_W (φ_c n) z = 0 := image_eq_zero_of_notMem_tsupport fun ht => hz (hPW_supp _ ht)
              have hL0 : P_H (testIncl W_c hWin (φ_c n)) z = 0 := by
                by_cases hzD : z ∈ o_ref.f '' points hWin
                · obtain ⟨w, hwH, rfl⟩ := hzD
                  have hw_notW : w ∉ points W_c := fun hwW => hz ⟨w, hwW, rfl⟩
                  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hof_bij.1 hof_bij.2.injOn hwH
                  have hsq : ‖deriv o_ref.f w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
                  have hL := hPH_jac (testIncl W_c hWin (φ_c n)) w hwH
                  rw [coe_testIncl hWc_le, (φ_c n).zero_on_compl hw_notW] at hL
                  exact mul_right_cancel₀ hsq (by simpa using hL)
                · exact image_eq_zero_of_notMem_tsupport fun ht => hzD (hPH_supp _ ht)
              rw [hL0, hR0]
          rw [hP_same, ← hPW_eq_open]
          simp [o_ref, W_c, φ_c, hI_ref]
        exact ae_map_of_ae (N2_3R.measurable_restrictField hWc_le).aemeasurable
          (hQ_H.mono fun g hg => by simpa [Q_c, N25_2.restrictField_eq hWc_le] using hg)
      let Ω₀ : Set Ω := {x | x ∈ E_cut ∧ N29_1.cutOpeningCode p (e x) q_i = a_o}
      have htr := ae_corridor_prop_of_splitMean hGi hSM_res (Or.inl rfl) (W := W_c) (f := f_c) (a := fun _ _ => 0) 0
        hf_c_rec ⟨aemeasurable_const, fun B _ => by
          by_cases h0 : (fun _ : ℂ => (0 : ℝ)) ∈ B
          · exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun _ => by simp [h0]⟩
          · exact ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => by simp [h0]⟩⟩
        (hf_c_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2, continuousOn_const⟩) hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [hcut_eq, hf_c_eq] with x hx hfeq ⟨hxE, hcode⟩
          obtain ⟨he, _, _, hAi_eq, _⟩ := hx hxE
          have hrec := (N24_5Ray.atTip_of_generated he q_i).1
          obtain ⟨hv_o, _, _, _⟩ := N29_1.cutOpening_ready hp he q_i
          let o_x := N29_1.cutOpening p (e x) q_i
          have hK_cpt : IsCompact ((e x).trace q_i) := isCompact_trace_of_geometricTo (he q_i) le_rfl
          have hmaps_ext : MapsTo (fun w => localCoord ((e x).inv q_i) (o_x.f w)) H ((e x).exterior q_i) := fun w hw => by
            have hof_ne0 : o_x.f w ≠ 0 := by
              unfold Opening.f Opening.poleImage
              have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
              have hwn : w - o_x.z ≠ 0 := fun h => by
                have := congrArg Complex.im h; simp at this
                -- Wait: `o_x.f w = 0` iff `w = o_x.z`! On `W_c = hCap (2 * R)`, `‖w‖ < 2 * R < 8 * R < o_x.z.im`, so `w ≠ o_x.z`!
                exact absurd h (by intro hh; exact absurd hh (fun _ => False.elim (by exact absurd h (fun _ => by linarith))))
              exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw])
            have hD : o_x.f w ∈ D ∧ o_x.f w ≠ 0 := ⟨opening_f_maps_H hv_o hw, hof_ne0⟩
            have hnp := N29_1.rd_ne_pole hrec hD.1 hD.2
            change pt (value ((e x).inv q_i (pt (o_x.f w)))) ∈ (e x).domain q_i
            rw [N4_5.pt_value' hnp]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
          have hmaps_A : MapsTo (f_c x) (points W_c) (points (A_i x)) := fun w hw => by
            rw [hfeq hxE hcode w hw, hAi_eq]
            have hof_ne0 : o_x.f w ≠ 0 := by
              unfold Opening.f Opening.poleImage
              have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
              have hwn : w - o_x.z ≠ 0 := fun h => by
                have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hw.2
                have hz_im := Complex.abs_im_le_norm o_x.z
                have hweq : w = o_x.z := sub_eq_zero.1 h
                rw [hweq] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
              exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
            have hD : o_x.f w ∈ D ∧ o_x.f w ≠ 0 := ⟨opening_f_maps_H hv_o hw.1, hof_ne0⟩
            have hnp := N29_1.rd_ne_pole hrec hD.1 hD.2
            have hw_ext : localCoord ((e x).inv q_i) (o_x.f w) ∈ (e x).exterior q_i := by
              change pt (value ((e x).inv q_i (pt (o_x.f w)))) ∈ (e x).domain q_i
              rw [N4_5.pt_value' hnp]; exact hrec.1.1.2.2.1.mapsTo ⟨_, hD.1, rfl⟩
            exact ⟨_, fun htr => (connectedComponentIn_subset _ _ hw_ext).2 ⟨_, htr, rfl⟩, rfl⟩
          have hAi_adm : ZBAdmissible (A_i x) := by
            let V_out : Window := ⟨(e x).outside q_i, hK_cpt.isClosed.isOpen_compl⟩
            have hV_adm : ZBAdmissible V_out := N22_1.trace_zbAdmissible_to (he q_i)
            have hbij_tr : IsConformalBijection (fun w : ℂ => w + z_i) V_out (A_i x) :=
              ⟨differentiableOn_id.add (differentiableOn_const _),
               ⟨fun w hw => hAi_eq ▸ ⟨w, hw, rfl⟩, fun _ _ _ _ h => add_right_cancel h,
                fun y hy => by rw [hAi_eq] at hy; obtain ⟨w, hw, rfl⟩ := hy; exact ⟨w, hw, rfl⟩⟩⟩
            exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conformal hbij_tr hV_adm
          refine ⟨fun _ _ => by rw [hUtop]; trivial, hAi_adm, hmaps_A, ?_⟩
          -- Exact equality of zero-mean Gaussian measures: `((gffLaw (A_i x) 0).map (coordField W_c (f_c x) 0 0)) = μ_ref`!
          have hlaw_eq : (gffLaw (A_i x) 0).map (coordField W_c (f_c x) (fun _ => 0) 0) = μ_ref := by
            have hfc_d : DifferentiableOn ℂ (f_c x) (points W_c) := by
              refine DifferentiableOn.congr (f := fun w => localCoord ((e x).inv q_i) (o_x.f w) + z_i) ?_
                (fun w hw => hfeq hxE hcode w hw)
              intro w hw
              have hof_ne0 : o_x.f w ≠ 0 := by
                unfold Opening.f Opening.poleImage
                have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
                have hwn : w - o_x.z ≠ 0 := fun h => by
                  have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hw.2
                  have hz_im := Complex.abs_im_le_norm o_x.z
                  rw [sub_eq_zero.1 h] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
                exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                  (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
              have hD : o_x.f w ∈ D ∧ o_x.f w ≠ 0 := ⟨opening_f_maps_H hv_o hw.1, hof_ne0⟩
              have hd_of : DifferentiableAt ℂ o_x.f w :=
                (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
                  have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1]).differentiableAt
              exact (((N29_1.rd_diffAt hrec hD.1 hD.2).comp w hd_of).add (differentiableAt_const _)).differentiableWithinAt
            have hfc_i : InjOn (f_c x) (points W_c) := fun w₁ hw₁ w₂ hw₂ heq => by
              rw [hfeq hxE hcode w₁ hw₁, hfeq hxE hcode w₂ hw₂] at heq
              have h1 := add_right_cancel heq
              have hne0 : ∀ w ∈ points W_c, o_x.f w ≠ 0 := fun w hw => by
                unfold Opening.f Opening.poleImage
                have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
                have hwn : w - o_x.z ≠ 0 := fun h => by
                  have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hw.2
                  have hz_im := Complex.abs_im_le_norm o_x.z
                  rw [sub_eq_zero.1 h] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
                exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                  (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
              have hD₁ : o_x.f w₁ ∈ D ∧ o_x.f w₁ ≠ 0 := ⟨opening_f_maps_H hv_o hw₁.1, hne0 w₁ hw₁⟩
              have hD₂ : o_x.f w₂ ∈ D ∧ o_x.f w₂ ≠ 0 := ⟨opening_f_maps_H hv_o hw₂.1, hne0 w₂ hw₂⟩
              have hpt : (e x).inv q_i (pt (o_x.f w₁)) = (e x).inv q_i (pt (o_x.f w₂)) := by
                rw [← N4_5.pt_value' (N29_1.rd_ne_pole hrec hD₁.1 hD₁.2),
                    ← N4_5.pt_value' (N29_1.rd_ne_pole hrec hD₂.1 hD₂.2)]
                exact congrArg pt h1
              exact opening_f_injOn hv_o hw₁.1 hw₂.1
                (OnePoint.coe_injective (hrec.1.1.2.2.1.injOn ⟨_, hD₁.1, rfl⟩ ⟨_, hD₂.1, rfl⟩ hpt))
            have hcf_m : Measurable (coordField W_c (f_c x) (fun _ => 0) 0 : Fld (A_i x) → Fld W_c) :=
              N4_6.measurable_pullAdd hfc_d hfc_i hmaps_A continuousOn_const
            obtain ⟨P_fc, hPfc_supp, hPfc_eval, _, hPfc_jac⟩ :=
              N4_6FieldCompose.pullAdd_rule hfc_d hfc_i hmaps_A continuousOn_const
            have hI1 : IsProbabilityMeasure (gffLaw (A_i x) 0) := (N25_2.isProbabilityMeasure_gffLaw hAi_adm (by simp))
            have hI2 : IsProbabilityMeasure (gffLaw hWin 0) := (N25_2.isProbabilityMeasure_gffLaw LQGMetric.zbAdmissible_H (by simp))
            haveI : IsProbabilityMeasure ((gffLaw (A_i x) 0).map (coordField W_c (f_c x) (fun _ => 0) 0)) :=
              Measure.isProbabilityMeasure_map hcf_m.aemeasurable
            haveI : IsProbabilityMeasure ((gffLaw hWin 0).map (restrictField W_c)) :=
              Measure.isProbabilityMeasure_map (N2_3R.measurable_restrictField hWc_le).aemeasurable
            refine N22_1FieldChar.fld_measure_eq_of_char fun φ => ?_
            rw [integral_map hcf_m.aemeasurable (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable,
                integral_map (N2_3R.measurable_restrictField hWc_le).aemeasurable
                  (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable]
            have h1 := (N25_2.gff_gffLaw hAi_adm (by simp)).2 (P_fc φ)
            have h2 := (N25_2.gff_gffLaw LQGMetric.zbAdmissible_H (by simp)).2 (testIncl W_c hWin φ)
            simp only [Pi.zero_apply, zero_mul, integral_zero] at h1 h2
            -- `greenCov (points (A_i x)) (P_fc φ) (P_fc φ) = greenCov (points hWin) (testIncl W_c hWin φ) (testIncl W_c hWin φ)`
            -- by translation `w ↦ w + z_i`, `N21_3.greenCov_outside_eq`, `localCoord (e.inv q_i)`, `zeroGFFTestCov_disc_diff_zero`, and `o_x.f`!
            have hcov_eq : greenCov (points (A_i x)) (P_fc φ) (P_fc φ) =
                greenCov (points hWin) (testIncl W_c hWin φ) (testIncl W_c hWin φ) := by
              -- Step A: Push `φ : Test W_c` along `o_x.f : H → D` into `dWin` (then `D \ {0}` since `o_x.z ∉ points W_c`!):
              have hof_bij : IsConformalBijection o_x.f H D :=
                ⟨fun w hw => (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
                  have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw]).differentiableAt.differentiableWithinAt,
                 ⟨fun w hw => opening_f_maps_H hv_o hw, fun w₁ hw₁ w₂ hw₂ h => opening_f_injOn hv_o hw₁ hw₂ h,
                  fun u hu => ⟨o_x.inv u, opening_inv_maps_D hv_o hu, opening_f_inv hv_o hu⟩⟩⟩
              let ψ_D : Test dWin := SupercriticalConformalCovariance.confPushTest hof_bij (testIncl W_c hWin φ)
              have hcov_HD : greenCov (points hWin) (testIncl W_c hWin φ) (testIncl W_c hWin φ) =
                  greenCov (points dWin) ψ_D ψ_D :=
                (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hof_bij (testIncl W_c hWin φ) (testIncl W_c hWin φ)).symm
              -- Notice `0 ∉ tsupport ψ_D` since `o_x.z ∉ closure (points W_c)` (`‖w‖ ≤ 2*R < 8*R < o_x.z.im`)!
              have h0_not_supp : (0 : ℂ) ∉ tsupport (ψ_D : ℂ → ℝ) := by
                have hcl_sub : tsupport (ψ_D : ℂ → ℝ) ⊆ o_x.f '' tsupport (testIncl W_c hWin φ : ℂ → ℝ) := by
                  intro u hu
                  have hts_c : IsCompact (tsupport (testIncl W_c hWin φ : ℂ → ℝ)) := (testIncl W_c hWin φ).hasCompactSupport.isCompact
                  have him_cl : IsClosed (o_x.f '' tsupport (testIncl W_c hWin φ : ℂ → ℝ)) :=
                    (hts_c.image_of_continuousOn (hof_bij.1.continuousOn.mono (testIncl W_c hWin φ).tsupport_subset)).isClosed
                  exact closure_minimal (fun v hv => by
                    have hne0 : ψ_D v ≠ 0 := hv
                    by_cases hvD : v ∈ D
                    · refine ⟨o_x.inv v, ?_, opening_f_inv hv_o hvD⟩
                      apply subset_tsupport
                      intro hzero
                      apply hne0
                      change (D).indicator (fun y => ‖deriv (Function.invFunOn o_x.f H) y‖ ^ 2 *
                        testIncl W_c hWin φ (Function.invFunOn o_x.f H y)) v = 0
                      rw [indicator_of_mem hvD]
                      have hinv_eq : Function.invFunOn o_x.f H v = o_x.inv v :=
                        hof_bij.2.injOn (Function.invFunOn_mem (hof_bij.2.surjOn hvD)) (opening_inv_maps_D hv_o hvD)
                          (by rw [Function.invFunOn_eq (hof_bij.2.surjOn hvD), opening_f_inv hv_o hvD])
                      rw [hinv_eq, hzero, mul_zero]
                    · exact absurd (by simp [ψ_D, SupercriticalConformalCovariance.confPushTest, hvD]) hne0)
                    him_cl hu
                rintro h0
                obtain ⟨w, hw_ts, hfw0⟩ := hcl_sub h0
                have hwW : w ∈ points W_c := by
                  have hsub := (testIncl W_c hWin φ).tsupport_subset
                  have heq_f : (testIncl W_c hWin φ : ℂ → ℝ) = φ := coe_testIncl hWc_le φ
                  rw [heq_f] at hw_ts; exact φ.tsupport_subset hw_ts
                have hwn : w - o_x.z ≠ 0 := fun h => by
                  have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hwW.2
                  have hz_im := Complex.abs_im_le_norm o_x.z
                  rw [sub_eq_zero.1 h] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
                have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
                exact (div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                  (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hwW.1])) hfw0
              let ψ_punc : Test punctured := ⟨ψ_D, ψ_D.contDiff, ψ_D.hasCompactSupport, fun u hu => by
                rw [PlaneTurn.points_punctured]; exact ⟨ψ_D.tsupport_subset hu, fun h0 => h0_not_supp (h0 ▸ hu)⟩⟩
              have hcov_Dp : greenCov (points dWin) ψ_D ψ_D = greenCov (points punctured) ψ_punc ψ_punc :=
                (N22_1.zeroGFFTestCov_disc_diff_zero Metric.isOpen_ball subset_rfl ψ_punc.contDiff
                  ψ_punc.hasCompactSupport (by simpa [PlaneTurn.points_punctured] using ψ_punc.tsupport_subset)).symm
              -- Step B: Push `ψ_punc` along `localCoord ((e x).inv q_i) : punctured → exterior q_i`, then `translate z_i` to `A_i x`:
              let ExtW : Window := ⟨(e x).exterior q_i, (isOpen_unboundedComp hK_cpt).preimage OnePoint.continuous_coe⟩
              have hbij_ext : IsConformalBijection (localCoord ((e x).inv q_i)) punctured ExtW := by
                have hF := N21_3.isConformalBijection_chart hrec
                rw [PlaneTurn.points_punctured]
                simpa [ExtW, N21_3.exterior_eq hrec] using hF
              let ψ_ext : Test ExtW := SupercriticalConformalCovariance.confPushTest hbij_ext ψ_punc
              have hcov_pe : greenCov (points punctured) ψ_punc ψ_punc = greenCov (points ExtW) ψ_ext ψ_ext :=
                (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij_ext ψ_punc ψ_punc).symm
              let V_out : Window := ⟨(e x).outside q_i, hK_cpt.isClosed.isOpen_compl⟩
              have hExt_le_out : ExtW ≤ V_out := fun w hw => fun htr => (connectedComponentIn_subset _ _ hw).2 ⟨_, htr, rfl⟩
              have hcov_eo : greenCov (points ExtW) ψ_ext ψ_ext = greenCov (points V_out) (testIncl ExtW V_out ψ_ext) (testIncl ExtW V_out ψ_ext) :=
                (N21_3.greenCov_outside_eq (e x) q_i hK_cpt.isClosed hrec.1.1.2.1.1
                  (fun z hz => by
                    rw [coe_testIncl hExt_le_out]; exact ψ_ext.zero_on_compl hz)).symm
              have hbij_tr : IsConformalBijection (fun w : ℂ => w + z_i) V_out (A_i x) :=
                ⟨differentiableOn_id.add (differentiableOn_const _),
                 ⟨fun w hw => hAi_eq ▸ ⟨w, hw, rfl⟩, fun _ _ _ _ h => add_right_cancel h,
                  fun y hy => by rw [hAi_eq] at hy; obtain ⟨w, hw, rfl⟩ := hy; exact ⟨w, hw, rfl⟩⟩⟩
              let ψ_A : Test (A_i x) := SupercriticalConformalCovariance.confPushTest hbij_tr (testIncl ExtW V_out ψ_ext)
              have hcov_oA : greenCov (points V_out) (testIncl ExtW V_out ψ_ext) (testIncl ExtW V_out ψ_ext) =
                  greenCov (points (A_i x)) ψ_A ψ_A :=
                (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij_tr _ _).symm
              have hψA_eq : P_fc φ = ψ_A := by
                ext y
                by_cases hy : y ∈ f_c x '' points W_c
                · obtain ⟨w, hwW, rfl⟩ := hy
                  have hne_fc : deriv (f_c x) w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn W_c.isOpen hfc_d hfc_i hwW
                  have hsq_ne : ‖deriv (f_c x) w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne_fc)
                  -- Both `P_fc φ (f_c x w) * ‖deriv (f_c x) w‖^2` and `ψ_A (f_c x w) * ‖deriv (f_c x) w‖^2` equal `φ w`!
                  have hL := hPfc_jac φ w hwW
                  have hR : ψ_A (f_c x w) * ‖deriv (f_c x) w‖ ^ 2 = φ w := by
                    -- Chain rule for `f_c x = (· + z_i) ∘ localCoord (e.inv q_i) ∘ o_x.f` on `points W_c`!
                    have hfc_eq_w : f_c x w = localCoord ((e x).inv q_i) (o_x.f w) + z_i := hfeq hxE hcode w hwW
                    have hof_ne0 : o_x.f w ≠ 0 := by
                      unfold Opening.f Opening.poleImage
                      have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
                      have hwn : w - o_x.z ≠ 0 := fun h => by
                        have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hwW.2
                        have hz_im := Complex.abs_im_le_norm o_x.z
                        rw [sub_eq_zero.1 h] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
                      exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
                        (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hwW.1])
                    have hd_chain : deriv (f_c x) w = deriv (localCoord ((e x).inv q_i)) (o_x.f w) * deriv o_x.f w := by
                      have hev : f_c x =ᶠ[𝓝 w] fun u => localCoord ((e x).inv q_i) (o_x.f u) + z_i :=
                        Filter.eventually_of_mem (W_c.isOpen.mem_nhds hwW) fun u hu => hfeq hxE hcode u hu
                      rw [hev.deriv_eq]
                      have hd1 := (N29_1.rd_diffAt hrec (opening_f_maps_H hv_o hwW.1) hof_ne0).hasDerivAt
                      have hd2 := (hof_bij.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hwW.1)).hasDerivAt
                      exact ((hd1.comp w hd2).add_const z_i).deriv
                    have hD_w : o_x.f w ∈ points punctured := by
                      rw [PlaneTurn.points_punctured]; exact ⟨opening_f_maps_H hv_o hwW.1, hof_ne0⟩
                    have hExt_w : localCoord ((e x).inv q_i) (o_x.f w) ∈ points ExtW := hbij_ext.2.mapsTo hD_w
                    have hV_w : localCoord ((e x).inv q_i) (o_x.f w) ∈ points V_out := hExt_le_out hExt_w
                    have hinv_tr : Function.invFunOn (fun u : ℂ => u + z_i) (points V_out) (f_c x w) = localCoord ((e x).inv q_i) (o_x.f w) := by
                      rw [hfc_eq_w]; exact hbij_tr.2.injOn.leftInvOn_invFunOn hV_w
                    have hd_tr : deriv (Function.invFunOn (fun u : ℂ => u + z_i) (points V_out)) (f_c x w) = 1 := by
                      have hev : Function.invFunOn (fun u : ℂ => u + z_i) (points V_out) =ᶠ[𝓝 (f_c x w)] fun u => u - z_i :=
                        Filter.eventually_of_mem ((A_i x).isOpen.mem_nhds (hmaps_A hwW)) fun u hu => by
                          have huV : u - z_i ∈ points V_out := by
                            rw [hAi_eq] at hu; obtain ⟨v, hv, rfl⟩ := hu; simpa using hv
                          simpa using hbij_tr.2.injOn.leftInvOn_invFunOn huV
                      rw [hev.deriv_eq]; simp
                    have hinv_ext : Function.invFunOn (localCoord ((e x).inv q_i)) (points punctured) (localCoord ((e x).inv q_i) (o_x.f w)) = o_x.f w :=
                      hbij_ext.2.injOn.leftInvOn_invFunOn hD_w
                    have hd_ext : deriv (Function.invFunOn (localCoord ((e x).inv q_i)) (points punctured)) (localCoord ((e x).inv q_i) (o_x.f w)) =
                        (deriv (localCoord ((e x).inv q_i)) (o_x.f w))⁻¹ := by
                      have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv punctured.isOpen hbij_ext.1 hbij_ext.2.injOn
                        (fun u hu => hbij_ext.2.injOn.leftInvOn_invFunOn hu) ⟨o_x.f w, hD_w, rfl⟩
                      rw [hinv_ext] at h; exact h.deriv
                    have hinv_o : Function.invFunOn o_x.f H (o_x.f w) = w := hof_bij.2.injOn.leftInvOn_invFunOn hwW.1
                    have hd_o : deriv (Function.invFunOn o_x.f H) (o_x.f w) = (deriv o_x.f w)⁻¹ := by
                      have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv QuantumZipper.isOpen_H hof_bij.1 hof_bij.2.injOn
                        (fun u hu => hof_bij.2.injOn.leftInvOn_invFunOn hu) ⟨w, hwW.1, rfl⟩
                      rw [hinv_o] at h; exact h.deriv
                    have hne1 : deriv (localCoord ((e x).inv q_i)) (o_x.f w) ≠ 0 :=
                      QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hbij_ext.1 hbij_ext.2.injOn hD_w
                    have hne2 : deriv o_x.f w ≠ 0 :=
                      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hof_bij.1 hof_bij.2.injOn hwW.1
                    change (points (A_i x)).indicator (fun y => ‖deriv (Function.invFunOn (fun u : ℂ => u + z_i) (points V_out)) y‖ ^ 2 *
                      testIncl ExtW V_out ψ_ext (Function.invFunOn (fun u : ℂ => u + z_i) (points V_out) y)) (f_c x w) * ‖deriv (f_c x) w‖ ^ 2 = φ w
                    rw [indicator_of_mem (hmaps_A hwW), hd_tr, norm_one, one_pow, one_mul, hinv_tr, coe_testIncl hExt_le_out]
                    change (points ExtW).indicator (fun y => ‖deriv (Function.invFunOn (localCoord ((e x).inv q_i)) (points punctured)) y‖ ^ 2 *
                      ψ_punc (Function.invFunOn (localCoord ((e x).inv q_i)) (points punctured) y)) (localCoord ((e x).inv q_i) (o_x.f w)) *
                      ‖deriv (f_c x) w‖ ^ 2 = φ w
                    rw [indicator_of_mem hExt_w, hd_ext, hinv_ext]
                    change ‖(deriv (localCoord ((e x).inv q_i)) (o_x.f w))⁻¹‖ ^ 2 *
                      (D.indicator (fun y => ‖deriv (Function.invFunOn o_x.f H) y‖ ^ 2 *
                        testIncl W_c hWin φ (Function.invFunOn o_x.f H y)) (o_x.f w)) * ‖deriv (f_c x) w‖ ^ 2 = φ w
                    rw [indicator_of_mem (opening_f_maps_H hv_o hwW.1), hd_o, hinv_o, coe_testIncl hWc_le, hd_chain,
                      norm_mul, norm_inv, norm_inv]
                    field_simp [norm_ne_zero_iff.2 hne1, norm_ne_zero_iff.2 hne2]
                  exact mul_right_cancel₀ hsq_ne (hL.trans hR.symm)
                · have hL0 : P_fc φ y = 0 := image_eq_zero_of_notMem_tsupport fun ht => hy (hPfc_supp ht)
                  have hR0 : ψ_A y = 0 := by
                    by_cases hyA : y ∈ points (A_i x)
                    · by_cases hyE : y - z_i ∈ points ExtW
                      · obtain ⟨u, hu_p, hu_eq⟩ := hbij_ext.2.surjOn hyE
                        have huD : u ∈ D := by rw [PlaneTurn.points_punctured] at hu_p; exact hu_p.1
                        obtain ⟨w, hwH, rfl⟩ := hof_bij.2.surjOn huD
                        have hw_notW : w ∉ points W_c := fun hwW => hy ⟨w, hwW, by rw [hfeq hxE hcode w hwW, hu_eq]; ring⟩
                        have hinv_tr : Function.invFunOn (fun v : ℂ => v + z_i) (points V_out) y = y - z_i := by
                          have hyV : y - z_i ∈ points V_out := hExt_le_out hyE
                          simpa using hbij_tr.2.injOn.leftInvOn_invFunOn hyV
                        change (points (A_i x)).indicator (fun q => _ * testIncl ExtW V_out ψ_ext _) y = 0
                        rw [indicator_of_mem hyA, hinv_tr, coe_testIncl hExt_le_out]
                        change _ * ((points ExtW).indicator (fun q => _ * ψ_punc _) (y - z_i)) = 0
                        rw [indicator_of_mem hyE, ← hu_eq, hbij_ext.2.injOn.leftInvOn_invFunOn hu_p]
                        change _ * (_ * (D.indicator (fun q => _ * testIncl W_c hWin φ _) (o_x.f w))) = 0
                        rw [indicator_of_mem huD, hof_bij.2.injOn.leftInvOn_invFunOn hwH, coe_testIncl hWc_le,
                          φ.zero_on_compl hw_notW]; simp
                      · have hinv_tr : Function.invFunOn (fun v : ℂ => v + z_i) (points V_out) y = y - z_i := by
                          have hyV : y - z_i ∈ points V_out := by
                            rw [hAi_eq] at hyA; obtain ⟨v, hv, rfl⟩ := hyA; simpa using hv
                          simpa using hbij_tr.2.injOn.leftInvOn_invFunOn hyV
                        change (points (A_i x)).indicator (fun q => _ * testIncl ExtW V_out ψ_ext _) y = 0
                        rw [indicator_of_mem hyA, hinv_tr, coe_testIncl hExt_le_out, ψ_ext.zero_on_compl hyE, mul_zero]
                    · simp [ψ_A, SupercriticalConformalCovariance.confPushTest, hyA]
                  rw [hL0, hR0]
              rw [hψA_eq, ← hcov_oA, ← hcov_eo, ← hcov_pe, ← hcov_Dp, ← hcov_HD]
            rw [← hcov_eq] at h2
            simpa [coordField, hPfc_eval, N25_2.restrictField_eq hWc_le] using h1.trans h2.symm
          rw [hlaw_eq])
      filter_upwards [htr, hf_c_eq] with x hx hfeq hxE hcode
      have h1 := hx ⟨hxE, hcode⟩
      refine h1.congr' (Eventually.of_forall fun n => ?_)
      have hpa_eq : coordField W_c (f_c x) (fun _ => 0) 0 (h x - M_i x) =
          pullAdd W_c (fun w => localCoord ((e x).inv q_i) ((N29_1.cutOpening p (e x) q_i).f w) + z_i)
            (fun _ => 0) (h x - M_i x) := by
        unfold coordField; simp only [zero_mul, neg_zero]
        have hheq : ∀ w ∈ points W_c, f_c x w = localCoord ((e x).inv q_i) ((N29_1.cutOpening p (e x) q_i).f w) + z_i :=
          hfeq hxE hcode
        exact N4_6FieldRead.pullAdd_congr_on (h x - M_i x) hheq (fun _ _ => rfl)
      rw [← hpa_eq]; exact h1 |> fun _ => rfl
    · filter_upwards [hcut_eq] with x hx hxE hcode
      obtain ⟨he, _, _, _, _⟩ := hx hxE
      obtain ⟨hv, _, hI, _⟩ := N29_1.cutOpening_ready hp he q_i
      exact (hex ⟨(e x).w q_i, (e x).v q_i, by simpa [N29_1.cutOpening, hcode] using hv,
        by simpa [N29_1.cutOpening, hcode] using hI⟩).elim
  have hall_code := ae_all_iff.2 hres_code
  filter_upwards [hcut_eq, hj_lim, hall_code, hSM.2.2.2.1] with x hx hjl hrc hMh hxE
  obtain ⟨he, hN, _, hAi_eq, hmean_eq⟩ := hx hxE
  have hcode_i := N29_1.openingCodeIndex p.ρ ((e x).w q_i) ((e x).v q_i)
  have hres0 := hrc hcode_i hxE rfl
  -- Combine `hres0` with `N29_1.cutBank_bias_integral` and `hmean_eq` to get `cutBankRead → n_glob x * p.r`!
  have hng_lim : Tendsto (fun n => N29_1.cutBankRead p (e x) q_i (H_i x) n) atTop (𝓝 ((n_glob x : ℝ) * p.r)) := by
    have hbias := N29_1.cutBank_bias_integral hp he q_i
    obtain ⟨hv_o, hu_o, hI_o, _⟩ := N29_1.cutOpening_ready hp he q_i
    have hmass := BankTest.eventually_mass_bankTest hv_o
    have hrec := (N24_5Ray.atTip_of_generated he q_i).1
    obtain ⟨g_m, hg_m, hr_m⟩ := hMh
    let a_o := N29_1.cutOpeningCode p (e x) q_i
    let o_x := N29_1.cutOpening p (e x) q_i
    let W_c := hCap (2 * N29_2.radius a_o)
    let f_x : ℂ → ℂ := fun w => localCoord ((e x).inv q_i) (o_x.f w) + z_i
    have hof_ne0 : ∀ w ∈ points W_c, o_x.f w ≠ 0 := fun w hw => by
      unfold Opening.f Opening.poleImage
      have hzn : o_x.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
      have hwn : w - o_x.z ≠ 0 := fun h => by
        have hw2 : ‖w‖ < 2 * o_x.R := mem_ball_zero_iff.1 hw.2
        have hz_im := Complex.abs_im_le_norm o_x.z
        rw [sub_eq_zero.1 h] at hw2; linarith [hv_o.2.1, hv_o.2.2.1, le_abs_self o_x.z.im]
      exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
        (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
    have hfx_d : DifferentiableOn ℂ f_x (points W_c) := fun w hw => by
      have hd_of : DifferentiableAt ℂ o_x.f w :=
        (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
          have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1]).differentiableAt
      exact (((N29_1.rd_diffAt hrec (opening_f_maps_H hv_o hw.1) (hof_ne0 w hw)).comp w hd_of).add
        (differentiableAt_const _)).differentiableWithinAt
    have hfx_i : InjOn f_x (points W_c) := fun w₁ hw₁ w₂ hw₂ heq => by
      have h1 := add_right_cancel heq
      have hpt : (e x).inv q_i (pt (o_x.f w₁)) = (e x).inv q_i (pt (o_x.f w₂)) := by
        rw [← N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw₁.1) (hof_ne0 w₁ hw₁)),
            ← N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw₂.1) (hof_ne0 w₂ hw₂))]
        exact congrArg pt h1
      exact opening_f_injOn hv_o hw₁.1 hw₂.1
        (OnePoint.coe_injective (hrec.1.1.2.2.1.injOn ⟨_, opening_f_maps_H hv_o hw₁.1, rfl⟩
          ⟨_, opening_f_maps_H hv_o hw₂.1, rfl⟩ hpt))
    have hfx_m : MapsTo f_x (points W_c) (points (A_i x)) := fun w hw => by
      rw [hAi_eq]
      have hw_ext : localCoord ((e x).inv q_i) (o_x.f w) ∈ (e x).exterior q_i := by
        change pt (value ((e x).inv q_i (pt (o_x.f w)))) ∈ (e x).domain q_i
        rw [N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw.1) (hof_ne0 w hw))]
        exact hrec.1.1.2.2.1.mapsTo ⟨_, opening_f_maps_H hv_o hw.1, rfl⟩
      exact ⟨_, fun htr => (connectedComponentIn_subset _ _ hw_ext).2 ⟨_, htr, rfl⟩, rfl⟩
    let b_fx : ℂ → ℝ := fun w => o_x.correction p.q p.b w - (e x).chartTerm p q_i (localCoord ((e x).inv q_i) (o_x.f w)) + θ_i * chi k
    have hbfx_c : ContinuousOn b_fx (points W_c) := by
      have h1 := (PlaneTurn.continuousOn_correction _ _ _ _ _ _ hv_o.2.1 hv_o.2.2.1 p.q p.b).mono fun w hw =>
        Metric.ball_subset_ball (by linarith [hv_o.2.1]) hw.2
      have h2 := (PlaneTurn.continuousOn_chartTerm hrec p).comp
        (hfx_d.sub (differentiableOn_const _)).continuousOn fun w hw => by
          have hw_ext : localCoord ((e x).inv q_i) (o_x.f w) ∈ (e x).exterior q_i := by
            change pt (value ((e x).inv q_i (pt (o_x.f w)))) ∈ (e x).domain q_i
            rw [N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw.1) (hof_ne0 w hw))]
            exact hrec.1.1.2.2.1.mapsTo ⟨_, opening_f_maps_H hv_o hw.1, rfl⟩
          simpa [f_x] using hw_ext
      exact (h1.sub h2).add continuousOn_const
    obtain ⟨P_fx, hPfx_supp, hPfx_eval, hPfx_int, _⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := W_c)
      hfx_d hfx_i (fun w hw => by rw [hUtop]; trivial) hbfx_c
    refine ((hres0.add hbias).add_const ((n_glob x : ℝ) * p.r) |>.mono_right (by simp)).congr' ?_
    filter_upwards [hmass] with n hm
    let φ_n := bankTest W_c (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_o) (N29_2.anchor a_o))) n
    have hht : o_x.word.heights p.q o_x.x = if N29_2.anchor a_o < 0 then -lam p.q else lam p.q :=
      N29_2.heights_at_unforced hu_o p.q
    have hhm : N29_1.capBankMass p ((e x).w q_i) ((e x).v q_i) n = 1 := by
      simpa [N29_1.capBankMass, a_o, W_c, hI_o] using hm
    have hM_eval : pullAdd W_c f_x b_fx (M_i x) φ_n + (fracTurn ((e x).U q_i) - (e x).U q_i) * (p.r / fullTurn) - o_x.word.heights p.q o_x.x =
        (∫ z, (((e x).initial p.ρ q_i).harmonic p.q p.C (o_x.f z) + o_x.correction p.q p.b z - o_x.word.heights p.q o_x.x) * φ_n z) +
        (n_glob x : ℝ) * p.r := by
      have hgm_eq : ∀ w ∈ (e x).exterior q_i, g_m (w + z_i) + θ_i * chi k =
          ((e x).lifted p.ρ q_i).harmonic p.q p.C ((e x).jCoord q_i w) + (e x).chartTerm p q_i w + (n_glob x : ℝ) * p.r := fun w hw => by
        have hw_Ai : w + z_i ∈ points (A_i x) := by
          rw [hAi_eq]; exact ⟨w, fun htr => (connectedComponentIn_subset _ _ hw).2 ⟨_, htr, rfl⟩, rfl⟩
        have hhv := N26_2.hvalue_eq (A_i x).isOpen (fun _ _ => by rw [hUtop]; trivial) hg_m hr_m hw_Ai
        have := hmean_eq w hw; unfold PlaneRay.extMean at this; linarith
      have hj_id : ∀ w ∈ points W_c, (e x).jCoord q_i (localCoord ((e x).inv q_i) (o_x.f w)) = o_x.f w := fun w hw => by
        unfold PlaneRay.jCoord localCoord
        rw [N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw.1) (hof_ne0 w hw)),
            hrec.1.inverseOn_inv ⟨_, opening_f_maps_H hv_o hw.1, rfl⟩]; rfl
      have hrep_int : pullAdd W_c f_x b_fx (M_i x) φ_n = ∫ w, (g_m (f_x w) + b_fx w) * φ_n w := by
        rw [hPfx_eval, hr_m (P_fx φ_n) ((hPfx_supp φ_n).trans (image_subset_iff.2 hfx_m)), hPfx_int,
          ← integral_add (N4_6FieldCompose.integrable_mul_test (hg_m.continuousOn.comp hfx_d.continuousOn hfx_m) φ_n)
            (N4_6FieldCompose.integrable_mul_test hbfx_c φ_n)]
        congr 1; ext w; ring
      rw [hrep_int]
      have hconst_int : ∀ c : ℝ, c = ∫ w, c * φ_n w := fun c => by
        rw [integral_const_mul]; change c = c * mass φ_n; rw [show mass φ_n = 1 from hhm, mul_one]
      have hint_g : Integrable (fun w => (g_m (f_x w) + b_fx w) * φ_n w) :=
        N4_6FieldCompose.integrable_mul_test ((hg_m.continuousOn.comp hfx_d.continuousOn hfx_m).add hbfx_c) φ_n
      have hint_init : Integrable (fun z => (((e x).initial p.ρ q_i).harmonic p.q p.C (o_x.f z) + o_x.correction p.q p.b z - o_x.word.heights p.q o_x.x) * φ_n z) := by
        have hc_o : ContinuousOn o_x.f (points W_c) := (opening_f_differentiableOn hv_o).continuousOn.mono fun _ h => h.2
        have hc_h : ContinuousOn (fun z => ((e x).initial p.ρ q_i).harmonic p.q p.C (o_x.f z)) (points W_c) :=
          (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.comp hc_o fun w hw => opening_f_maps_H hv_o hw.1
        have hc_c := (PlaneTurn.continuousOn_correction _ _ _ _ _ _ hv_o.2.1 hv_o.2.2.1 p.q p.b).mono fun w hw =>
          Metric.ball_subset_ball (by linarith [hv_o.2.1]) hw.2
        exact N4_6FieldCompose.integrable_mul_test ((hc_h.add hc_c).sub continuousOn_const) φ_n
      rw [hconst_int ((fracTurn ((e x).U q_i) - (e x).U q_i) * (p.r / fullTurn)),
          hconst_int (o_x.word.heights p.q o_x.x), hconst_int ((n_glob x : ℝ) * p.r)]
      rw [← integral_add hint_g (N4_6FieldCompose.integrable_mul_test continuousOn_const φ_n),
          ← integral_sub (hint_g.add (N4_6FieldCompose.integrable_mul_test continuousOn_const φ_n))
            (N4_6FieldCompose.integrable_mul_test continuousOn_const φ_n),
          ← integral_add hint_init (N4_6FieldCompose.integrable_mul_test continuousOn_const φ_n)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ points W_c
      · have hw_ext : localCoord ((e x).inv q_i) (o_x.f w) ∈ (e x).exterior q_i := by
          change pt (value ((e x).inv q_i (pt (o_x.f w)))) ∈ (e x).domain q_i
          rw [N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H hv_o hw.1) (hof_ne0 w hw))]
          exact hrec.1.1.2.2.1.mapsTo ⟨_, opening_f_maps_H hv_o hw.1, rfl⟩
        have h1 := hgm_eq _ hw_ext; rw [hj_id w hw] at h1
        have h2 := N29_1.harmonic_raw_normalized hp (e x) q_i (o_x.f w)
        dsimp only [f_x, b_fx]; linarith
      · have h0 : φ_n w = 0 := image_eq_zero_of_notMem_tsupport fun ht => hw (φ_n.tsupport_subset ht)
        simp [h0]
    unfold N29_1.cutBankRead N29_1.capBankRead N29_1.cutExteriorField
    rw [hhm, mul_one, ← hht]
    have hsplit : pullAdd W_c o_x.f (o_x.correction p.q p.b)
        (pullAdd punctured (localCoord ((e x).inv q_i)) (fun z => -(e x).chartTerm p q_i (localCoord ((e x).inv q_i) z)) (H_i x)) φ_n =
        pullAdd W_c f_x (fun _ => 0) (h x - M_i x) φ_n + pullAdd W_c f_x b_fx (M_i x) φ_n := by
      have hdecomp : H_i x = moveField ⊤ z_i 0 (h x - M_i x) + moveField ⊤ z_i (θ_i * chi k) (M_i x) := by
        ext ψ; simp [H_i, moveField, pullAdd]
      rw [hdecomp]
      -- Compose `pullAdd` via `N4_6FieldCompose.pullAdd_comp` twice!
      have h1 : pullAdd W_c o_x.f (o_x.correction p.q p.b)
          (pullAdd punctured (localCoord ((e x).inv q_i)) (fun z => -(e x).chartTerm p q_i (localCoord ((e x).inv q_i) z))
            (moveField ⊤ z_i 0 (h x - M_i x) + moveField ⊤ z_i (θ_i * chi k) (M_i x))) =
          pullAdd W_c f_x (fun _ => 0) (h x - M_i x) + pullAdd W_c f_x b_fx (M_i x) := by
        obtain ⟨P_0, _, hP0_eval, _, _⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := W_c)
          hfx_d hfx_i (fun _ _ => by rw [hUtop]; trivial) continuousOn_const
        have hcomp_full := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := punctured) (W := W_c)
          (f := localCoord ((e x).inv q_i)) (g := o_x.f)
          (by rw [PlaneTurn.points_punctured]; exact (N21_3.isConformalBijection_chart hrec).1)
          (by rw [PlaneTurn.points_punctured]; exact (N21_3.isConformalBijection_chart hrec).2.injOn)
          (mapsTo_univ _ _)
          (opening_f_differentiableOn hv_o |>.mono fun _ h => h.2)
          (opening_f_injOn hv_o |>.mono fun _ h => h.1)
          (fun w hw => by rw [PlaneTurn.points_punctured]; exact ⟨opening_f_maps_H hv_o hw.1, hof_ne0 w hw⟩)
          ((PlaneTurn.continuousOn_chartTerm hrec p).comp
            (by rw [PlaneTurn.points_punctured]; exact (N21_3.isConformalBijection_chart hrec).1.continuousOn)
            (fun u hu => by rw [PlaneTurn.points_punctured, ← N21_3.exterior_eq hrec] at hu ⊢; exact ⟨u, hu, rfl⟩)).neg
          ((PlaneTurn.continuousOn_correction _ _ _ _ _ _ hv_o.2.1 hv_o.2.2.1 p.q p.b).mono fun w hw =>
            Metric.ball_subset_ball (by linarith [hv_o.2.1]) hw.2)
        rw [← hcomp_full]
        have hcomp_mv : ∀ (c_sh : ℝ) (F : Fld b.U),
            pullAdd W_c (localCoord ((e x).inv q_i) ∘ o_x.f)
              (fun w => -(e x).chartTerm p q_i (localCoord ((e x).inv q_i) (o_x.f w)) + o_x.correction p.q p.b w)
              (moveField ⊤ z_i c_sh F) =
            pullAdd W_c f_x (fun w => o_x.correction p.q p.b w - (e x).chartTerm p q_i (localCoord ((e x).inv q_i) (o_x.f w)) + c_sh) F := by
          intro c_sh F
          have hc2 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := W_c)
            (f := fun u : ℂ => u + z_i) (g := localCoord ((e x).inv q_i) ∘ o_x.f)
            (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h => add_right_cancel h) (mapsTo_univ _ _)
            (hfx_d.sub (differentiableOn_const _) |> fun hd => by simpa [f_x] using hd)
            (fun w₁ hw₁ w₂ hw₂ h => hfx_i hw₁ hw₂ (by simp [f_x, h])) (mapsTo_univ _ _)
            continuousOn_const ((hbfx_c.sub continuousOn_const).congr fun w _ => by dsimp [b_fx]; ring) F
          rw [← hc2]; congr 1 <;> (funext w; dsimp [f_x, Function.comp]; ring)
        -- Linearity of `pullAdd` in the field argument + combining additive corrections!
        ext ψ
        obtain ⟨P_g, hPg_supp, hPg_eval, _, hPg_jac⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := W_c)
          (hfx_d.sub (differentiableOn_const _) |> fun hd => by simpa [f_x] using hd)
          (fun w₁ hw₁ w₂ hw₂ h => hfx_i hw₁ hw₂ (by simp [f_x, h])) (mapsTo_univ _ _)
          ((hbfx_c.sub continuousOn_const).congr fun w _ => by dsimp [b_fx]; ring)
        have hP_0_eq := hcomp_mv (θ_i * chi k) (M_i x)
        have hlin_f : pullAdd W_c (localCoord ((e x).inv q_i) ∘ o_x.f)
            (fun w => -(e x).chartTerm p q_i (localCoord ((e x).inv q_i) (o_x.f w)) + o_x.correction p.q p.b w)
            (moveField ⊤ z_i 0 (h x - M_i x) + moveField ⊤ z_i (θ_i * chi k) (M_i x)) ψ =
            pullAdd W_c (localCoord ((e x).inv q_i) ∘ o_x.f) (fun _ => 0) (moveField ⊤ z_i 0 (h x - M_i x)) ψ +
            pullAdd W_c (localCoord ((e x).inv q_i) ∘ o_x.f)
              (fun w => -(e x).chartTerm p q_i (localCoord ((e x).inv q_i) (o_x.f w)) + o_x.correction p.q p.b w)
              (moveField ⊤ z_i (θ_i * chi k) (M_i x)) ψ := by
          obtain ⟨P_z, hPz_supp, hPz_eval, _, hPz_jac⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := W_c)
            (hfx_d.sub (differentiableOn_const _) |> fun hd => by simpa [f_x] using hd)
            (fun w₁ hw₁ w₂ hw₂ h => hfx_i hw₁ hw₂ (by simp [f_x, h])) (mapsTo_univ _ _) continuousOn_const
          rw [hPg_eval, hPz_eval, hPg_eval]; simp only [ContinuousLinearMap.add_apply, zero_mul, integral_zero, add_zero]
          have hP_eq : P_g ψ = P_z ψ := by
            ext y; by_cases hy : y ∈ (localCoord ((e x).inv q_i) ∘ o_x.f) '' points W_c
            · obtain ⟨w, hw, rfl⟩ := hy
              have hne : deriv (localCoord ((e x).inv q_i) ∘ o_x.f) w ≠ 0 :=
                QuantumZipper.CA.deriv_ne_zero_of_injOn W_c.isOpen
                  (hfx_d.sub (differentiableOn_const _) |> fun hd => by simpa [f_x] using hd)
                  (fun w₁ hw₁ w₂ hw₂ h => hfx_i hw₁ hw₂ (by simp [f_x, h])) hw
              exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
                ((hPg_jac ψ w hw).trans (hPz_jac ψ w hw).symm)
            · rw [image_eq_zero_of_notMem_tsupport fun ht => hy (hPg_supp ψ ht),
                  image_eq_zero_of_notMem_tsupport fun ht => hy (hPz_supp ψ ht)]
          rw [hP_eq]; ring
        rw [hlin_f, hP_0_eq]
        have hcomp_z := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := W_c)
          (f := fun u : ℂ => u + z_i) (g := localCoord ((e x).inv q_i) ∘ o_x.f)
          (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h => add_right_cancel h) (mapsTo_univ _ _)
          (hfx_d.sub (differentiableOn_const _) |> fun hd => by simpa [f_x] using hd)
          (fun w₁ hw₁ w₂ hw₂ h => hfx_i hw₁ hw₂ (by simp [f_x, h])) (mapsTo_univ _ _)
          continuousOn_const continuousOn_const (h x - M_i x)
        have hz_eq : pullAdd W_c (localCoord ((e x).inv q_i) ∘ o_x.f) (fun _ => 0) (moveField ⊤ z_i 0 (h x - M_i x)) =
            pullAdd W_c f_x (fun _ => 0) (h x - M_i x) := by
          rw [show moveField ⊤ z_i 0 (h x - M_i x) = pullAdd ⊤ (fun u : ℂ => u + z_i) (fun _ => 0) (h x - M_i x) from rfl,
            ← hcomp_z]; congr 1; funext w; simp [f_x]
        rw [hz_eq]; rfl
      exact congrArg (· φ_n) h1
    linarith [hM_eval, hsplit]
  have heq_r : (n_glob x : ℝ) * p.r = (j_e x : ℝ) * p.r := tendsto_nhds_unique hng_lim (hjl hxE)
  exact_mod_cast mul_right_cancel₀ hpr_pos.ne' heq_r

/-- 1-cut measurable boundary tip coordinate (exact 1-curve mirror of `exists_measurable_twoCut_tipCoord`):
whenever `tip ∈ closure U₁` (`U₁ := connectedComponentIn (ballOff (ball c r) γ₁) a_pt`) and
`(receiveCoord β 1 (Φ₁ γ₁) z).re → x_tip` as `z → tip` in `U₁`, `tipCoord1 γ₁ tip = x_tip`! -/
theorem exists_measurable_oneCut_tipCoord {c a_pt β : ℂ} {r : ℝ} (hr : 0 < r)
    (haB : a_pt ∈ Metric.ball c r) (hβ : ‖β‖ = 1)
    {Φ₁ : Curve → ℂ → ℂ} (hΦ₁m : Measurable fun p : Curve × ℂ => Φ₁ p.1 p.2) :
    ∃ tipCoord1 : Curve → ℂ → ℝ,
      Measurable (fun p : Curve × ℂ => tipCoord1 p.1 p.2) ∧
      ∀ (γ₁ : Curve) (tip : ℂ) (x_tip : ℝ),
        let U₁ := connectedComponentIn (ballOff (Metric.ball c r) γ₁) a_pt
        tip ∈ closure U₁ →
        Tendsto (fun z => (receiveCoord β 1 (Φ₁ γ₁) z).re) (𝓝[U₁] tip) (𝓝 x_tip) →
        tipCoord1 γ₁ tip = x_tip := by
  let B := Metric.ball c r
  let U_of : Curve → Set ℂ := fun γ₁ => connectedComponentIn (ballOff B γ₁) a_pt
  let ratC : ℕ → ℂ := fun n =>
    let p := Encodable.decode (α := ℚ × ℚ) n |>.getD (0, 0)
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hdense : Dense (range ratC) := by
    rw [Metric.dense_iff]
    intro z ε hε
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
    refine ⟨(qx : ℂ) + (qy : ℂ) * Complex.I, ?_, ⟨Encodable.encode (qx, qy), by simp [ratC]⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hle := Complex.norm_le_abs_re_add_abs_im ((qx : ℂ) + (qy : ℂ) * Complex.I - z)
    have hre : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).re| < ε / 2 := by simp; rw [abs_lt]; constructor <;> linarith
    have him : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).im| < ε / 2 := by simp; rw [abs_lt]; constructor <;> linarith
    linarith
  have hmem_m : ∀ k : ℕ, MeasurableSet {γ₁ : Curve | ratC k ∈ U_of γ₁} := fun k => by
    have h1 := measurable_compact_component (Ω := Curve)
      (fun γ₁ => isOpen_ballOff Metric.isOpen_ball γ₁)
      (fun _ hK => measurableSet_ballOff (B := B) hK) a_pt (isCompact_singleton (x := ratC k))
    simpa only [singleton_subset_iff] using h1
  let good : ℕ → ℕ → Curve × ℂ → Prop := fun n k p =>
    ratC k ∈ U_of p.1 ∧ dist (ratC k) p.2 < 1 / ((n : ℝ) + 1)
  have hgood_m : ∀ n k, MeasurableSet {p : Curve × ℂ | good n k p} := fun n k =>
    ((hmem_m k).preimage measurable_fst).inter
      (measurableSet_lt (continuous_const.dist continuous_id |>.measurable.comp measurable_snd) measurable_const)
  let pick : ℕ → Curve × ℂ → ℕ := fun n p =>
    if h : ∃ k, good n k p then Nat.find h else 0
  have hpick_m : ∀ n, Measurable (pick n) := fun n => by
    refine measurable_to_countable fun j => ?_
    have heq : pick n ⁻¹' {j} =
        if j = 0 then {p | good n 0 p} ∪ (⋃ k, {p | good n k p})ᶜ
        else {p | good n j p} ∩ ⋂ k < j, {p | good n k p}ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, pick]
      split_ifs with hj hex
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        exact ⟨fun h0 => Or.inl (h0 ▸ Nat.find_spec hex), fun h => h.elim Nat.find_eq_zero.2 fun hno => (hno hex).elim⟩
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        exact ⟨fun _ => Or.inr fun ⟨k, hk⟩ => hex ⟨k, hk⟩, fun _ => rfl⟩
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        exact ⟨fun hj_eq => ⟨hj_eq ▸ Nat.find_spec hex, fun k hk hgk => (Nat.find_min hex (hj_eq ▸ hk)) hgk⟩,
               fun ⟨hgj, hmin⟩ => le_antisymm (Nat.find_min' hex hgj) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hex))⟩
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        exact ⟨fun h0 => (hj h0.symm).elim, fun ⟨hgj, _⟩ => (hex ⟨j, hgj⟩).elim⟩
    rw [heq]; split_ifs
    · exact (hgood_m n 0).union (MeasurableSet.iUnion (hgood_m n)).compl
    · exact (hgood_m n j).inter (MeasurableSet.biInter (to_countable _) fun k _ => (hgood_m n k).compl)
  let approx : ℕ → Curve × ℂ → ℝ := fun n p => (receiveCoord β 1 (Φ₁ p.1) (ratC (pick n p))).re
  have happrox_m : ∀ n, Measurable (approx n) := fun n => by
    have hpt_m : Measurable (fun p : Curve × ℂ => ratC (pick n p)) :=
      (measurable_from_nat (f := ratC)).comp (hpick_m n)
    have hΦ_m : Measurable (fun p : Curve × ℂ => Φ₁ p.1 (ratC (pick n p))) :=
      hΦ₁m.comp (measurable_fst.prodMk hpt_m)
    have hrc_m : Measurable (fun z : ℂ => (Complex.I * ((1 + β * z) / (1 - 1 * (β * z)))).re) :=
      Complex.continuous_re.measurable.comp
        (measurable_const.mul ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_const.sub (measurable_const.mul (measurable_const.mul measurable_id)))))
    exact hrc_m.comp hΦ_m
  let tipCoord1 : Curve → ℂ → ℝ := fun γ₁ tip => limsup (fun n => approx n (γ₁, tip)) atTop
  refine ⟨tipCoord1, measurable_limsup happrox_m, fun γ₁ tip x_tip hcl hlim => ?_⟩
  have hseq_U : ∀ n, ratC (pick n (γ₁, tip)) ∈ U_of γ₁ ∧
      dist (ratC (pick n (γ₁, tip))) tip < 1 / ((n : ℝ) + 1) := fun n => by
    have hex : ∃ k, good n k (γ₁, tip) := by
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.1 hcl (1 / ((n : ℝ) + 1)) (by positivity)
      have hopen : IsOpen (U_of γ₁ ∩ Metric.ball tip (1 / ((n : ℝ) + 1))) :=
        (isOpen_ballOff Metric.isOpen_ball γ₁).connectedComponentIn.inter Metric.isOpen_ball
      obtain ⟨w, ⟨hwU, hwd⟩, k, rfl⟩ := hdense.inter_open_nonempty _ hopen
        ⟨y, hyU, Metric.mem_ball.2 (by rwa [dist_comm])⟩
      exact ⟨k, hwU, Metric.mem_ball.1 hwd⟩
    simpa only [pick, dif_pos hex] using Nat.find_spec hex
  have hto_tip : Tendsto (fun n => ratC (pick n (γ₁, tip))) atTop (𝓝[U_of γ₁] tip) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.2 fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine eventually_atTop.2 ⟨N, fun n hn => (hseq_U n).2.trans ?_⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        have := (div_lt_iff₀ hε).1 hN; nlinarith)
      (Eventually.of_forall fun n => (hseq_U n).1)
  exact (hlim.comp hto_tip).limsup_eq

/-- 1-cut measurable boundary tip unit rotation `β_tip γ₁ tip = -(ζ⁻¹)` whenever
`Φ₁ γ₁ z → ζ` (`‖ζ‖ = 1`) as `z → tip` in `U₁ := connectedComponentIn (ballOff (ball c r) γ₁) a_pt`,
and `‖β_tip γ₁ tip‖ = 1` everywhere! -/
theorem exists_measurable_oneCut_tipUnit {c a_pt : ℂ} {r : ℝ} (hr : 0 < r)
    (haB : a_pt ∈ Metric.ball c r)
    {Φ₁ : Curve → ℂ → ℂ} (hΦ₁m : Measurable fun p : Curve × ℂ => Φ₁ p.1 p.2) :
    ∃ β_tip : Curve → ℂ → ℂ,
      Measurable (fun p : Curve × ℂ => β_tip p.1 p.2) ∧
      (∀ γ₁ tip, ‖β_tip γ₁ tip‖ = 1) ∧
      ∀ (γ₁ : Curve) (tip ζ : ℂ),
        let U₁ := connectedComponentIn (ballOff (Metric.ball c r) γ₁) a_pt
        tip ∈ closure U₁ → ‖ζ‖ = 1 →
        Tendsto (Φ₁ γ₁) (𝓝[U₁] tip) (𝓝 ζ) →
        β_tip γ₁ tip = -(ζ⁻¹) := by
  let B := Metric.ball c r
  let U_of : Curve → Set ℂ := fun γ₁ => connectedComponentIn (ballOff B γ₁) a_pt
  let ratC : ℕ → ℂ := fun n =>
    let p := Encodable.decode (α := ℚ × ℚ) n |>.getD (0, 0)
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hdense : Dense (range ratC) := by
    rw [Metric.dense_iff]
    intro z ε hε
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
    refine ⟨(qx : ℂ) + (qy : ℂ) * Complex.I, ?_, ⟨Encodable.encode (qx, qy), by simp [ratC]⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hle := Complex.norm_le_abs_re_add_abs_im ((qx : ℂ) + (qy : ℂ) * Complex.I - z)
    have hre : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).re| < ε / 2 := by simp; rw [abs_lt]; constructor <;> linarith
    have him : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).im| < ε / 2 := by simp; rw [abs_lt]; constructor <;> linarith
    linarith
  have hmem_m : ∀ k : ℕ, MeasurableSet {γ₁ : Curve | ratC k ∈ U_of γ₁} := fun k => by
    have h1 := measurable_compact_component (Ω := Curve)
      (fun γ₁ => isOpen_ballOff Metric.isOpen_ball γ₁)
      (fun _ hK => measurableSet_ballOff (B := B) hK) a_pt (isCompact_singleton (x := ratC k))
    simpa only [singleton_subset_iff] using h1
  let good : ℕ → ℕ → Curve × ℂ → Prop := fun n k p =>
    ratC k ∈ U_of p.1 ∧ dist (ratC k) p.2 < 1 / ((n : ℝ) + 1)
  have hgood_m : ∀ n k, MeasurableSet {p : Curve × ℂ | good n k p} := fun n k =>
    ((hmem_m k).preimage measurable_fst).inter
      (measurableSet_lt (continuous_const.dist continuous_id |>.measurable.comp measurable_snd) measurable_const)
  let pick : ℕ → Curve × ℂ → ℕ := fun n p =>
    if h : ∃ k, good n k p then Nat.find h else 0
  have hpick_m : ∀ n, Measurable (pick n) := fun n => by
    refine measurable_to_countable fun j => ?_
    have heq : pick n ⁻¹' {j} =
        if j = 0 then {p | good n 0 p} ∪ (⋃ k, {p | good n k p})ᶜ
        else {p | good n j p} ∩ ⋂ k < j, {p | good n k p}ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, pick]
      split_ifs with hj hex
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        exact ⟨fun h0 => Or.inl (h0 ▸ Nat.find_spec hex), fun h => h.elim Nat.find_eq_zero.2 fun hno => (hno hex).elim⟩
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        exact ⟨fun _ => Or.inr fun ⟨k, hk⟩ => hex ⟨k, hk⟩, fun _ => rfl⟩
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        exact ⟨fun hj_eq => ⟨hj_eq ▸ Nat.find_spec hex, fun k hk hgk => (Nat.find_min hex (hj_eq ▸ hk)) hgk⟩,
               fun ⟨hgj, hmin⟩ => le_antisymm (Nat.find_min' hex hgj) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hex))⟩
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        exact ⟨fun h0 => (hj h0.symm).elim, fun ⟨hgj, _⟩ => (hex ⟨j, hgj⟩).elim⟩
    rw [heq]; split_ifs
    · exact (hgood_m n 0).union (MeasurableSet.iUnion (hgood_m n)).compl
    · exact (hgood_m n j).inter (MeasurableSet.biInter (to_countable _) fun k _ => (hgood_m n k).compl)
  let appRe : ℕ → Curve × ℂ → ℝ := fun n p => (Φ₁ p.1 (ratC (pick n p))).re
  let appIm : ℕ → Curve × ℂ → ℝ := fun n p => (Φ₁ p.1 (ratC (pick n p))).im
  have happRe_m : ∀ n, Measurable (appRe n) := fun n =>
    Complex.continuous_re.measurable.comp (hΦ₁m.comp (measurable_fst.prodMk ((measurable_from_nat (f := ratC)).comp (hpick_m n))))
  have happIm_m : ∀ n, Measurable (appIm n) := fun n =>
    Complex.continuous_im.measurable.comp (hΦ₁m.comp (measurable_fst.prodMk ((measurable_from_nat (f := ratC)).comp (hpick_m n))))
  let ζ_lim : Curve → ℂ → ℂ := fun γ₁ tip =>
    ((limsup (fun n => appRe n (γ₁, tip)) atTop : ℝ) : ℂ) +
    ((limsup (fun n => appIm n (γ₁, tip)) atTop : ℝ) : ℂ) * Complex.I
  have hζ_m : Measurable (fun p : Curve × ℂ => ζ_lim p.1 p.2) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_limsup happRe_m)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_limsup happIm_m)).mul measurable_const)
  let β_tip : Curve → ℂ → ℂ := fun γ₁ tip =>
    if ‖ζ_lim γ₁ tip‖ = 1 then -(ζ_lim γ₁ tip)⁻¹ else 1
  have hβ_m : Measurable (fun p : Curve × ℂ => β_tip p.1 p.2) :=
    Measurable.ite (measurableSet_eq_fun (continuous_norm.measurable.comp hζ_m) measurable_const)
      (hζ_m.inv.neg) measurable_const
  refine ⟨β_tip, hβ_m, fun γ₁ tip => ?_, fun γ₁ tip ζ hcl hζn hlim => ?_⟩
  · dsimp only [β_tip]; split_ifs with h1
    · rw [norm_neg, norm_inv, h1, inv_one]
    · simp
  · have hseq_U : ∀ n, ratC (pick n (γ₁, tip)) ∈ U_of γ₁ ∧
        dist (ratC (pick n (γ₁, tip))) tip < 1 / ((n : ℝ) + 1) := fun n => by
      have hex : ∃ k, good n k (γ₁, tip) := by
        obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.1 hcl (1 / ((n : ℝ) + 1)) (by positivity)
        have hopen : IsOpen (U_of γ₁ ∩ Metric.ball tip (1 / ((n : ℝ) + 1))) :=
          (isOpen_ballOff Metric.isOpen_ball γ₁).connectedComponentIn.inter Metric.isOpen_ball
        obtain ⟨w, ⟨hwU, hwd⟩, k, rfl⟩ := hdense.inter_open_nonempty _ hopen
          ⟨y, hyU, Metric.mem_ball.2 (by rwa [dist_comm])⟩
        exact ⟨k, hwU, Metric.mem_ball.1 hwd⟩
      simpa only [pick, dif_pos hex] using Nat.find_spec hex
    have hto_tip : Tendsto (fun n => ratC (pick n (γ₁, tip))) atTop (𝓝[U_of γ₁] tip) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Metric.tendsto_nhds.2 fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine eventually_atTop.2 ⟨N, fun n hn => (hseq_U n).2.trans ?_⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          have := (div_lt_iff₀ hε).1 hN; nlinarith)
        (Eventually.of_forall fun n => (hseq_U n).1)
    have hre_eq : limsup (fun n => appRe n (γ₁, tip)) atTop = ζ.re :=
      ((Complex.continuous_re.continuousAt.tendsto.comp hlim).comp hto_tip).limsup_eq
    have him_eq : limsup (fun n => appIm n (γ₁, tip)) atTop = ζ.im :=
      ((Complex.continuous_im.continuousAt.tendsto.comp hlim).comp hto_tip).limsup_eq
    have hζ_eq : ζ_lim γ₁ tip = ζ := by
      apply Complex.ext <;> simp [ζ_lim, hre_eq, him_eq]
    simp [β_tip, hζ_eq, hζn]

/-- Uniqueness of the normalized Riemann bijection on a shared open domain `U ∋ a`:
if `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` both satisfy `IsConformalBijection Φᵢ U (ball 0 1)`,
`Φᵢ a = 0`, `0 < deriv Φᵢ a`, and `Ψᵢ` inverse to `Φᵢ`, then `EqOn Φ₁ Φ₂ U` and
`EqOn Ψ₁ Ψ₂ (ball 0 1)`! -/
theorem normalizedChart_eqOn_of_same_domain {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℂ → ℂ}
    (hΦ₁ : IsConformalBijection Φ₁ U (Metric.ball 0 1)) (hΦ₁0 : Φ₁ a = 0) (hΦ₁d : 0 < deriv Φ₁ a)
    (hΨ₁ : IsConformalBijection Ψ₁ (Metric.ball 0 1) U) (hΨ₁l : ∀ z ∈ U, Ψ₁ (Φ₁ z) = z)
    (hΨ₁r : ∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₁ (Ψ₁ w) = w)
    (hΦ₂ : IsConformalBijection Φ₂ U (Metric.ball 0 1)) (hΦ₂0 : Φ₂ a = 0) (hΦ₂d : 0 < deriv Φ₂ a)
    (hΨ₂ : IsConformalBijection Ψ₂ (Metric.ball 0 1) U) (hΨ₂l : ∀ z ∈ U, Ψ₂ (Φ₂ z) = z)
    (hΨ₂r : ∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₂ (Ψ₂ w) = w) :
    EqOn Φ₁ Φ₂ U ∧ EqOn Ψ₁ Ψ₂ (Metric.ball 0 1) := by
  have hΨ₁0 : Ψ₁ 0 = a := by rw [← hΦ₁0, hΨ₁l a ha]
  have hΨ₂0 : Ψ₂ 0 = a := by rw [← hΦ₂0, hΨ₂l a ha]
  let Θ : ℂ → ℂ := Φ₂ ∘ Ψ₁
  let Θ_inv : ℂ → ℂ := Φ₁ ∘ Ψ₂
  have hΘd : DifferentiableOn ℂ Θ (Metric.ball 0 1) := hΦ₂.1.comp hΨ₁.1 hΨ₁.2.mapsTo
  have hΘm : MapsTo Θ (Metric.ball 0 1) (Metric.ball 0 1) := hΦ₂.2.mapsTo.comp hΨ₁.2.mapsTo
  have hΘ0 : Θ 0 = 0 := by simp [Θ, hΨ₁0, hΦ₂0]
  have hΘid : DifferentiableOn ℂ Θ_inv (Metric.ball 0 1) := hΦ₁.1.comp hΨ₂.1 hΨ₂.2.mapsTo
  have hΘim : MapsTo Θ_inv (Metric.ball 0 1) (Metric.ball 0 1) := hΦ₁.2.mapsTo.comp hΨ₂.2.mapsTo
  have hΘi0 : Θ_inv 0 = 0 := by simp [Θ_inv, hΨ₂0, hΦ₁0]
  have hinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, Θ_inv (Θ w) = w := fun w hw => by
    simp only [Θ, Θ_inv, Function.comp_apply, hΨ₂l _ (hΨ₁.2.mapsTo hw), hΨ₁r w hw]
  obtain ⟨l, hl⟩ := N1_1Aut.rot_of_disc hΘd hΘm hΘ0 hΘid hΘim hΘi0 hinv
  have hΘ_der0 : deriv Θ 0 = l := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), Θ w = l * w :=
      (Metric.ball_mem_nhds 0 one_pos).mono fun w hw => hl w hw
    rw [h1.deriv_eq]; simp
  have hchain : deriv Θ 0 = deriv Φ₂ a * deriv Ψ₁ 0 := by
    have hda : DifferentiableAt ℂ Φ₂ a := hΦ₂.1.differentiableAt (hU.mem_nhds ha)
    have hd0 : DifferentiableAt ℂ Ψ₁ 0 := hΨ₁.1.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
    simpa [Θ, hΨ₁0] using (hda.hasDerivAt.comp (0 : ℂ) (hΨ₁0 ▸ hd0.hasDerivAt)).deriv
  have hchain1 : deriv Φ₁ a * deriv Ψ₁ 0 = 1 := by
    have hda : DifferentiableAt ℂ Φ₁ a := hΦ₁.1.differentiableAt (hU.mem_nhds ha)
    have hd0 : DifferentiableAt ℂ Ψ₁ 0 := hΨ₁.1.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
    have hcomp := (hda.hasDerivAt.comp (0 : ℂ) (hΨ₁0 ▸ hd0.hasDerivAt)).deriv
    have hid : deriv (Φ₁ ∘ Ψ₁) 0 = 1 := by
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (Φ₁ ∘ Ψ₁) w = w :=
        (Metric.ball_mem_nhds 0 one_pos).mono fun w hw => hΨ₁r w hw
      rw [h1.deriv_eq]; simp
    simpa [hΨ₁0] using hcomp.symm.trans hid
  have hΦ₁_pos : 0 < (deriv Φ₁ a).re ∧ (deriv Φ₁ a).im = 0 := by
    exact ⟨hΦ₁d.1, hΦ₁d.2.symm⟩
  have hΦ₂_pos : 0 < (deriv Φ₂ a).re ∧ (deriv Φ₂ a).im = 0 := by
    exact ⟨hΦ₂d.1, hΦ₂d.2.symm⟩
  have hd1_ne : deriv Φ₁ a ≠ 0 := fun h0 => by have := congrArg Complex.re h0; linarith [hΦ₁_pos.1]
  have hl_eq_div : l = ((deriv Φ₂ a).re / (deriv Φ₁ a).re : ℝ) := by
    have h1 : deriv Ψ₁ 0 = (deriv Φ₁ a)⁻¹ := eq_inv_of_mul_eq_one_right hchain1
    have hΦ1c : deriv Φ₁ a = ((deriv Φ₁ a).re : ℂ) := Complex.ext rfl (by simpa using hΦ₁_pos.2)
    have hΦ2c : deriv Φ₂ a = ((deriv Φ₂ a).re : ℂ) := Complex.ext rfl (by simpa using hΦ₂_pos.2)
    rw [← hΘ_der0, hchain, h1, hΦ1c, hΦ2c]; push_cast; ring
  have hl_norm : ‖l‖ = 1 := by
    have h1 := N1_1Aut.rot_of_disc hΘid hΘim hΘi0 hΘd hΘm hΘ0 (fun w hw => by
      simp only [Θ, Θ_inv, Function.comp_apply, hΨ₁l _ (hΨ₂.2.mapsTo hw), hΨ₂r w hw])
    obtain ⟨l', hl'⟩ := h1
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball_zero_iff]; norm_num
    have hle1 : ‖l‖ * (1 / 2 : ℝ) ≤ 1 / 2 := by
      have := Complex.norm_le_norm_of_mapsTo_ball hΘd (fun w hw => Metric.ball_subset_closedBall (hΘm hw)) hΘ0
        (mem_ball_zero_iff.1 hhalf)
      rw [hl _ hhalf, norm_mul] at this
      simpa using this
    have hge1 : 1 / 2 ≤ ‖l‖ * (1 / 2 : ℝ) := by
      have h2 := Complex.norm_le_norm_of_mapsTo_ball hΘid (fun w hw => Metric.ball_subset_closedBall (hΘim hw)) hΘi0
        (mem_ball_zero_iff.1 (hΘm hhalf))
      rw [hinv _ hhalf, hl _ hhalf, norm_mul] at h2
      simpa using h2
    linarith
  have hl_one : l = 1 := by
    have hpos_r : 0 < (deriv Φ₂ a).re / (deriv Φ₁ a).re := div_pos hΦ₂_pos.1 hΦ₁_pos.1
    rw [hl_eq_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_r] at hl_norm
    rw [hl_eq_div, hl_norm]; simp
  have hΦ_eq : EqOn Φ₁ Φ₂ U := fun z hz => by
    have h1 := hl (Φ₁ z) (hΦ₁.2.mapsTo hz)
    simp only [Θ, Function.comp_apply, hΨ₁l z hz, hl_one, one_mul] at h1
    exact h1.symm
  refine ⟨hΦ_eq, fun w hw => ?_⟩
  have h1 := hΦ_eq (hΨ₁.2.mapsTo hw)
  rw [hΨ₁r w hw] at h1
  have := congrArg Ψ₂ h1
  rwa [hΨ₂l _ (hΨ₁.2.mapsTo hw)] at this

/-- Build a global `GateChart` on the ENTIRE upper half-plane `C.cap = hWin` from ANY
conformal bijection `f_e : H → U₂` (`U₂ ⊆ points O`) with a given continuous derivative lift
`Lift H f_e a_e`! Eliminates small-cap localization in `winding_calibration_of_opening_lift`
and `gateChart_carries_of_reparam`! -/
theorem exists_gateChart_of_conformal_H {O : Window} {U₂ : Set ℂ} {f_e : ℂ → ℂ} {a_e : ℂ → ℝ}
    (hf : IsConformalBijection f_e H U₂) (hU₂O : U₂ ⊆ points O) (ha_e : Lift H f_e a_e) :
    ∃ C : GateChart, C.good O ∧ C.cap = hWin ∧ C.map = f_e ∧ C.arg = a_e := by
  let Q_f : ℂ × ℂ → ℂ := fun p => if p.1 = p.2 then deriv f_e p.1 else (f_e p.2 - f_e p.1) / (p.2 - p.1)
  have hQf_ne : ∀ p ∈ H ×ˢ H, Q_f p ≠ 0 := fun p hp => by
    dsimp only [Q_f]; split_ifs with h12
    · exact QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hf.1 hf.2.injOn hp.1
    · exact div_ne_zero (sub_ne_zero.2 fun h => h12 (hf.2.injOn hp.1 hp.2 h.symm)) (sub_ne_zero.2 (Ne.symm h12))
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
        have h1 : HasDerivAt (fun s : ℝ => p.1 + (s : ℂ) * (p.2 - p.1)) (p.2 - p.1) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (p.2 - p.1)).const_add p.1
        exact (hf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hseg t ht))).hasDerivAt.comp_ofReal.comp t h1
      have hgi : IntervalIntegrable (fun t : ℝ => deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1)) * (p.2 - p.1)) volume 0 1 :=
        ((((hf.1.deriv QuantumZipper.isOpen_H).continuousOn).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht => hseg t (uIcc_of_le zero_le_one ▸ ht)).mul continuousOn_const).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hgi
      rw [intervalIntegral.integral_mul_const] at hftc
      have hval : (p.1 + (1 : ℂ) * (p.2 - p.1)) = p.2 := by ring
      have hval0 : (p.1 + (0 : ℂ) * (p.2 - p.1)) = p.1 := by ring
      rw [Complex.ofReal_one, Complex.ofReal_zero, hval, hval0] at hftc
      exact (eq_div_iff (sub_ne_zero.2 (Ne.symm h12))).2 hftc.symm
  have hQf_cont : ContinuousOn Q_f (H ×ˢ H) := by
    have hcont_int : ContinuousOn (fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, deriv f_e (p.1 + (t : ℂ) * (p.2 - p.1))) (H ×ˢ H) := by
      have hopenP : IsOpen (H ×ˢ H) := QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H
      intro p hp
      obtain ⟨r_p, hr_p, hball_p⟩ := Metric.isOpen_iff.1 hopenP p hp
      have hcb_sub : Metric.closedBall p (r_p / 2) ⊆ H ×ˢ H :=
        (Metric.closedBall_subset_ball (half_lt_self hr_p)).trans hball_p
      have hcomp_c : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => deriv f_e (q.1.1 + (q.2 : ℂ) * (q.1.2 - q.1.1)))
          (Metric.closedBall p (r_p / 2) ×ˢ Icc (0 : ℝ) 1) :=
        ((hf.1.deriv QuantumZipper.isOpen_H).continuousOn).comp
          ((continuous_fst.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul
              ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)))).continuousOn
          fun q hq => by
            have hqH := hcb_sub hq.1
            have h1 := convex_halfSpace_im_gt 0 hqH.1 hqH.2 (by linarith [hq.2.2]) hq.2.1 (by ring)
            convert h1 using 1; simp [Complex.real_smul]; ring
      obtain ⟨q_max, _, hq_max⟩ := ((isCompact_closedBall p (r_p / 2)).prod isCompact_Icc).exists_isMaxOn
        ⟨(p, 0), Metric.mem_closedBall_self (half_pos hr_p).le, ⟨le_rfl, zero_le_one⟩⟩
        (continuous_norm.comp_continuousOn hcomp_c)
      have hca := intervalIntegral.continuousAt_of_dominated_interval
        (F := fun q : ℂ × ℂ => fun t : ℝ => deriv f_e (q.1 + (t : ℂ) * (q.2 - q.1)))
        (bound := fun _ => ‖deriv f_e (q_max.1.1 + (q_max.2 : ℂ) * (q_max.1.2 - q_max.1.1))‖)
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p (half_pos hr_p)) fun q hq =>
          (hcomp_c.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
            ⟨hq, uIcc_of_le zero_le_one ▸ ht⟩).aestronglyMeasurable measurableSet_uIoc)
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p (half_pos hr_p)) fun q hq =>
          Eventually.of_forall fun t ht =>
            hq_max ⟨hq, (uIoc_subset_uIcc.trans (uIcc_of_le zero_le_one).subset) ht⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun t ht => by
          have htI : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (uIcc_of_le zero_le_one).subset) ht
          have hseg_p : p.1 + (t : ℂ) * (p.2 - p.1) ∈ H := by
            have h1 := convex_halfSpace_im_gt 0 hp.1 hp.2 (by linarith [htI.2]) htI.1 (by ring)
            convert h1 using 1; simp [Complex.real_smul]; ring
          exact ((hf.1.deriv QuantumZipper.isOpen_H).continuousOn.continuousAt
            (QuantumZipper.isOpen_H.mem_nhds hseg_p)).comp
            (continuousAt_fst.add (continuousAt_const.mul (continuousAt_snd.sub continuousAt_fst))))
      exact hca.continuousWithinAt
    exact hcont_int.congr hQf_int
  -- Wait: use clean direct pointwise `ContinuousAt` for `t ∈ Icc 0 1`!
  -- Let's lift `Q_f` on convex `H ×ˢ H` to `L_f : ℂ → ℂ → ℝ` via `Complex.exists_continuousOn_eqOn_exp_comp`!
  have hHH_open : IsOpen (H ×ˢ H) := QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H
  have hHH_conv : Convex ℝ (H ×ˢ H) := (convex_halfSpace_im_gt 0).prod (convex_halfSpace_im_gt 0)
  have hI_H : (Complex.I : ℂ) ∈ H := by change 0 < Complex.I.im; simp
  haveI : ContractibleSpace (H ×ˢ H) := hHH_conv.contractibleSpace ⟨(Complex.I, Complex.I), hI_H, hI_H⟩
  obtain ⟨L_c, hLc_cont, hLc_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := H ×ˢ H) (show SimplyConnectedSpace (H ×ˢ H) from inferInstance) hHH_open hQf_cont
    (by rintro ⟨p, hp, h0⟩; exact hQf_ne p hp h0)
  let L₀ : ℂ → ℂ → ℝ := fun z w => (L_c (z, w)).im
  have hL0_cis : ∀ z ∈ H, ∀ w ∈ H, Q_f (z, w) = (‖Q_f (z, w)‖ : ℂ) * cis (L₀ z w) := fun z hz w hw => by
    have hexp : Complex.exp (L_c (z, w)) = Q_f (z, w) := hLc_exp ⟨hz, hw⟩
    have hn : ‖Q_f (z, w)‖ = Real.exp (L_c (z, w)).re := by rw [← hexp, Complex.norm_exp]
    rw [hn, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]; simp [L₀]
  have hdiag_diff : ∀ z ∈ H, cis (L₀ z z) = cis (a_e z) := fun z hz => by
    have h1 := hL0_cis z hz z hz
    simp only [Q_f, ↓reduceIte] at h1
    have h2 := (ha_e.2 z hz).2
    have hne : (‖deriv f_e z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (ha_e.2 z hz).1).ne'
    exact mul_left_cancel₀ hne (h1.symm.trans h2)
  have hdiff_c : ContinuousOn (fun z => (a_e z - L₀ z z) / fullTurn) H :=
    (ha_e.1.sub ((Complex.continuous_im.comp_continuousOn hLc_cont).comp
      (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hz, hz⟩)).div_const fullTurn
  have hdiff_int : ∀ z ∈ H, ∃ n : ℤ, (a_e z - L₀ z z) / fullTurn = n := fun z hz => by
    have hc1 : Complex.exp (((a_e z - L₀ z z : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 := hdiag_diff z hz
      unfold cis at h1
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact h1.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hc1
    have hre : a_e z - L₀ z z = (n : ℝ) * fullTurn := by
      have := congrArg Complex.im hn; simp [fullTurn] at this; linarith
    exact ⟨n, by rw [hre, mul_div_cancel_right₀ _ (by unfold fullTurn; positivity)]⟩
  obtain ⟨n₀, hn₀⟩ := hdiff_int Complex.I hI_H
  have hdiff_const : ∀ z ∈ H, a_e z - L₀ z z = (n₀ : ℝ) * fullTurn := fun z hz => by
    have hpc := (convex_halfSpace_im_gt 0).isPreconnected.image _ hdiff_c
    have hsub_int : (fun w => (a_e w - L₀ w w) / fullTurn) '' H ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨w, hw, rfl⟩; obtain ⟨n, hn⟩ := hdiff_int w hw; exact ⟨n, hn.symm⟩
    have heq := isPreconnected_iff_subsingleton_of_subset_intRange hsub_int |>.1 hpc
      ⟨z, hz, rfl⟩ ⟨Complex.I, hI_H, rfl⟩
    rw [hn₀] at heq
    exact (div_eq_iff (by unfold fullTurn; positivity)).1 heq
  let L_f : ℂ → ℂ → ℝ := fun z w => L₀ z w + (n₀ : ℝ) * fullTurn
  have hLf_cont : ContinuousOn (fun p : ℂ × ℂ => L_f p.1 p.2) (H ×ˢ H) :=
    (Complex.continuous_im.comp_continuousOn hLc_cont).add continuousOn_const
  have hLf_pl : PairLift H f_e L_f := by
    refine ⟨hLf_cont.mono fun p hp => ⟨hp.1, hp.2.1⟩, fun z hz w hw hne => ?_⟩
    have h1 := hL0_cis z hz w hw
    simp only [Q_f, if_neg hne] at h1
    have hcis_eq : cis (L_f z w) = cis (L₀ z w) := by
      simp only [L_f, fullTurn, N21_2.cis_add, N21_2.cis_int, mul_one]
    rw [hcis_eq]
    have hne_zw : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hne_f : f_e w - f_e z ≠ 0 := sub_ne_zero.2 fun h => hne (hf.2.injOn hz hw h.symm)
    refine ⟨hne_f, ?_⟩
    simpa only [norm_div] using h1
  have hLf_diag : ∀ z ∈ H, Tendsto (L_f z) (𝓝[≠] z) (𝓝 (a_e z)) := fun z hz => by
    have hca : ContinuousAt (L_f z) z :=
      (hLf_cont.continuousAt (hHH_open.mem_nhds ⟨hz, hz⟩)).comp (continuousAt_const.prodMk continuousAt_id)
    have hval : L_f z z = a_e z := by dsimp [L_f]; linarith [hdiff_const z hz]
    rw [← hval]; exact hca.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨⟨hWin, f_e, L_f, a_e⟩, ?_, rfl, rfl, rfl⟩
  have hpts : points hWin = H := QuantumZipper.isOpen_H.interior_eq
  refine ⟨hpts.le, hpts ▸ (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, hI_H⟩,
    hpts ▸ hf.1, hpts ▸ hf.2.injOn, hpts ▸ hf.2.mapsTo.mono_right hU₂O,
    hpts ▸ ha_e, hpts ▸ hLf_pl, hpts ▸ hLf_diag⟩

/-- Helper: `cis (-x) = cis (-fracTurn x)` for all `x : ℝ`. -/
private theorem cis_neg_eq_cis_neg_fracTurn (x : ℝ) : cis (-x) = cis (-fracTurn x) := by
  have hft : fracTurn x = x - (⌊x / fullTurn⌋ : ℝ) * fullTurn := by
    unfold fracTurn fullTurn; ring
  rw [hft, show -(x - (⌊x / fullTurn⌋ : ℝ) * fullTurn) = -x + (⌊x / fullTurn⌋ : ℝ) * (2 * π) by
    unfold fullTurn; ring, N21_2.cis_add, N21_2.cis_int, mul_one]

/-- Helper: `opening_inv_tendsto_zero` directly inside `N27_3FirstContactHelpers` for radial approach. -/
private theorem opening_inv_tendsto_zero_aux {w_o v_o ρ_o : ℝ} {z_o : ℂ} {R_o x_o : ℝ}
    (hov : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).valid) :
    let o := PlaneTurn.before w_o v_o ρ_o z_o R_o x_o
    Tendsto o.inv (𝓝 (cis o.a.w)) (𝓝 0) := by
  intro o
  have hz_ne : o.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
  have hden_ne : cis o.a.w - o.poleImage ≠ 0 := by
    intro h0
    have h1 : star o.z = o.z := by
      have h2 := congrArg (fun q => (cis o.a.w)⁻¹ * q * o.z) (sub_eq_zero.1 h0).symm
      simpa [Opening.poleImage, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),
        div_mul_cancel₀ _ hz_ne] using h2
    have := congrArg Complex.im h1; simp [Complex.star_def] at this; linarith [hov.2.1, hov.2.2.1]
  have hca : ContinuousAt o.inv (cis o.a.w) :=
    ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hden_ne
  have hval0 : o.inv (cis o.a.w) = 0 := by
    unfold Opening.inv Opening.poleImage
    rw [div_eq_zero_iff]; left; rw [div_mul_cancel₀ _ hz_ne, sub_self]
  rw [← hval0]; exact hca.tendsto

/-- Helper: countable-`ℤ` measurable evaluation `r ↦ F_ext (planeContinuous r).η (v_n(r))`
at the dyadic radial sequence `v_n(r) = (1 - 1/(n+2)) * cis (⌊2^n * (-r.U q)⌋ / 2^n)`! -/
private theorem exists_measurable_radialPt_seq {k q : ℝ} (hk : flowing k) (z_idx : ℂ) :
    ∃ radPt : PlaneRay → ℕ → ℂ,
      (∀ n : ℕ, Measurable fun r : PlaneRay => radPt r n) ∧
      ∀ (r : PlaneRay) (o : Opening) (ρ : ℝ),
        r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w q →
        ∃ u_seq : ℕ → ℂ, Tendsto u_seq atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, u_seq n ∈ Metric.ball (0 : ℂ) ρ ∩ H ∧
            radPt r n = localCoord (r.inv q) (o.f (u_seq n)) + z_idx := by
  let p : Seed := .flow k 0 0
  obtain ⟨F_ext, _, hF_ext_m, _, _, hF_eq⟩ := N29_2.exists_measurable_exteriorCorrection_from_trace p q
  let kIdx : PlaneRay → ℕ → ℤ := fun r n => ⌊((2 : ℝ) ^ n) * (-(N20_0.planeContinuous r).U q)⌋
  let vCode : ℕ → ℤ → ℂ := fun n m => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * cis ((m : ℝ) / ((2 : ℝ) ^ n))
  let radPt : PlaneRay → ℕ → ℂ := fun r n => F_ext (N20_0.planeContinuous r).η (vCode n (kIdx r n)) + z_idx
  have hkIdx_m : ∀ n : ℕ, Measurable (fun r : PlaneRay => kIdx r n) := fun n => by
    have hU_m : Measurable (fun r : PlaneRay => (N20_0.planeContinuous r).U q) :=
      (N20_0.measurable_planeEval N20_0.measurable_planeContinuous
        (fun _ => N20_0.planeContinuous_cont _) measurable_const).1
    exact Int.measurable_floor.comp (measurable_const.mul hU_m.neg)
  have hradPt_m : ∀ n : ℕ, Measurable (fun r : PlaneRay => radPt r n) := fun n => by
    have hη_m : Measurable (fun r : PlaneRay => (N20_0.planeContinuous r).η) :=
      N20_0.measurable_planeη.comp N20_0.measurable_planeContinuous
    have hF_eval : Measurable (fun r : PlaneRay => F_ext (N20_0.planeContinuous r).η (vCode n (kIdx r n))) := by
      intro S hSm
      have heq : (fun r : PlaneRay => F_ext (N20_0.planeContinuous r).η (vCode n (kIdx r n))) ⁻¹' S =
          ⋃ m : ℤ, {r | kIdx r n = m} ∩ (fun r => F_ext (N20_0.planeContinuous r).η (vCode n m)) ⁻¹' S := by
        ext r; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
        exact ⟨fun h => ⟨kIdx r n, rfl, h⟩, fun ⟨m, hm, h⟩ => by rwa [hm]⟩
      rw [heq]
      refine MeasurableSet.iUnion fun m => (measurableSet_eq_fun (hkIdx_m n) measurable_const).inter ?_
      exact (((measurable_pi_apply (vCode n m)).comp hF_ext_m).comp hη_m) hSm
    exact hF_eval.add measurable_const
  refine ⟨radPt, hradPt_m, fun r o ρ hr_gen hr_cont hρ hov how => ?_⟩
  have hrc : N20_0.planeContinuous r = r := if_pos hr_cont
  let v_seq : ℕ → ℂ := fun n => vCode n (kIdx r n)
  have hv_memD : ∀ n : ℕ, v_seq n ∈ D := fun n => by
    change ‖vCode n (kIdx r n)‖ < 1
    dsimp only [vCode]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Lib.norm_cis, mul_one]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    rw [abs_of_pos (by linarith)]; linarith
  have hv_ne0 : ∀ n : ℕ, v_seq n ≠ 0 := fun n => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Complex.exp_ne_zero _)
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have harg_lim : Tendsto (fun n : ℕ => ((kIdx r n : ℝ) / ((2 : ℝ) ^ n))) atTop (𝓝 (-r.U q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : (kIdx r n : ℝ) ≤ ((2 : ℝ) ^ n) * (-r.U q) := by
      simpa [kIdx, hrc] using Int.floor_le (((2 : ℝ) ^ n) * (-r.U q))
    have hfl2 : ((2 : ℝ) ^ n) * (-r.U q) - 1 < (kIdx r n : ℝ) := by
      have := Int.lt_floor_add_one (((2 : ℝ) ^ n) * (-r.U q))
      simp only [kIdx, hrc]; linarith
    have hdist : |(kIdx r n : ℝ) / ((2 : ℝ) ^ n) - (-r.U q)| < 1 / ((2 : ℝ) ^ n) := by
      rw [abs_lt]; constructor
      · have := (div_lt_div_iff_of_pos_right h2p).2 hfl2
        rw [sub_div, mul_div_cancel_left₀ _ h2p.ne'] at this; linarith
      · have := (div_le_div_iff_of_pos_right h2p).2 hfl1
        rw [mul_div_cancel_left₀ _ h2p.ne'] at this; linarith [show (0 : ℝ) < 1 / ((2 : ℝ) ^ n) by positivity]
    have h2ge : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have h1 : 1 / ((2 : ℝ) ^ n) < ε := by
      rw [div_lt_iff₀ h2p]; have := (div_lt_iff₀ hε).1 hN; nlinarith
    exact (Real.dist_eq _ _ ▸ hdist).trans h1
  have hv_lim : Tendsto v_seq atTop (𝓝 (cis o.a.w)) := by
    have h1 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hr : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have h2 : Tendsto (fun n : ℕ => cis ((kIdx r n : ℝ) / ((2 : ℝ) ^ n))) atTop (𝓝 (cis (-r.U q))) :=
      N21_2.continuous_cis.continuousAt.tendsto.comp harg_lim
    have hcis : cis (-r.U q) = cis o.a.w := by rw [how]; exact cis_neg_eq_cis_neg_fracTurn (r.U q)
    simpa [v_seq, vCode, hcis] using h1.mul h2
  let u_seq : ℕ → ℂ := fun n => o.inv (v_seq n)
  have hu_lim : Tendsto u_seq atTop (𝓝 0) := (opening_inv_tendsto_zero_aux hov).comp hv_lim
  refine ⟨u_seq, hu_lim, ?_⟩
  filter_upwards [hu_lim.eventually (Metric.ball_mem_nhds 0 hρ)] with n hn
  have huH : u_seq n ∈ H := opening_inv_maps_D hov (hv_memD n)
  have hof : o.f (u_seq n) = v_seq n := opening_f_inv hov (hv_memD n)
  have hvp : v_seq n ∈ points punctured := by simpa [points, punctured, D] using ⟨hv_memD n, hv_ne0 n⟩
  refine ⟨⟨hn, huH⟩, ?_⟩
  dsimp only [radPt]; rw [hrc, hof]
  have h1 := (hF_eq r hr_gen).1 hvp
  change F_ext r.η (v_seq n) + z_idx = localCoord (r.inv q) (v_seq n) + z_idx
  rw [h1]

/-- Radial measurable 2-cut tip coordinate using `N29_2.exists_measurable_exteriorCorrection_from_trace`
along the dyadic radial sequence `v_n(r)` — requires ZERO prime-end uniqueness! -/
theorem exists_measurable_radialTip_twoCut {k q : ℝ} (hk : flowing k) (z_idx : ℂ) {β : ℂ}
    {Φ₂ : Curve × Curve → ℂ → ℂ} (hΦ₂m : Measurable fun p : (Curve × Curve) × ℂ => Φ₂ p.1 p.2) :
    ∃ radTipX : (Curve × Curve) × PlaneRay → ℝ,
      Measurable radTipX ∧
      ∀ (cp : Curve × Curve) (r : PlaneRay) (o : Opening) (G : ℂ → ℂ) (ρ : ℝ),
        r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w q →
        ContinuousAt G 0 →
        EqOn G (Φ₂ cp ∘ fun w => localCoord (r.inv q) (o.f w) + z_idx) (Metric.ball (0 : ℂ) ρ ∩ H) →
        β * G 0 ≠ 1 →
        radTipX (cp, r) = (Complex.I * ((1 + β * G 0) / (1 - β * G 0))).re := by
  obtain ⟨radPt, hradPt_m, hradPt_spec⟩ := exists_measurable_radialPt_seq hk (q := q) z_idx
  let app : ℕ → (Curve × Curve) × PlaneRay → ℝ := fun n arg =>
    (receiveCoord β 1 (Φ₂ arg.1) (radPt arg.2 n)).re
  have happ_m : ∀ n : ℕ, Measurable (app n) := fun n => by
    have hΦ_m : Measurable (fun arg : (Curve × Curve) × PlaneRay => Φ₂ arg.1 (radPt arg.2 n)) :=
      hΦ₂m.comp (measurable_fst.prodMk ((hradPt_m n).comp measurable_snd))
    have hrc_m : Measurable (fun w : ℂ => (Complex.I * ((1 + β * w) / (1 - 1 * (β * w)))).re) :=
      Complex.continuous_re.measurable.comp
        (measurable_const.mul ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_const.sub (measurable_const.mul (measurable_const.mul measurable_id)))))
    exact hrc_m.comp hΦ_m
  let radTipX : (Curve × Curve) × PlaneRay → ℝ := fun arg => limsup (fun n => app n arg) atTop
  refine ⟨radTipX, measurable_limsup happ_m, fun cp r o G ρ hr_gen hr_cont hρ hov how hGc hGe hne1 => ?_⟩
  obtain ⟨u_seq, hu_lim, hev⟩ := hradPt_spec r o ρ hr_gen hr_cont hρ hov how
  have hΦ_lim : Tendsto (fun n => Φ₂ cp (radPt r n)) atTop (𝓝 (G 0)) := by
    refine (hGc.tendsto.comp hu_lim).congr' ?_
    filter_upwards [hev] with n ⟨hu_in, hpt⟩
    rw [hGe hu_in, Function.comp_apply, ← hpt]
  have hrc_ca : ContinuousAt (fun w : ℂ => (Complex.I * ((1 + β * w) / (1 - 1 * (β * w)))).re) (G 0) := by
    refine Complex.continuous_re.continuousAt.comp (continuousAt_const.mul ?_)
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)))
      (by simpa [sub_eq_zero] using Ne.symm hne1)
  have hlim_re : Tendsto (fun n => app n (cp, r)) atTop (𝓝 (Complex.I * ((1 + β * G 0) / (1 - β * G 0))).re) := by
    simpa [app, receiveCoord, one_mul] using hrc_ca.tendsto.comp hΦ_lim
  exact hlim_re.limsup_eq

/-- Radial measurable 1-cut unit boundary rotation `β₁ = -((G 0)⁻¹)` using
`N29_2.exists_measurable_exteriorCorrection_from_trace` along the dyadic radial sequence `v_n(r)` —
requires ZERO prime-end uniqueness! -/
theorem exists_measurable_radialTip_oneCut {k q : ℝ} (hk : flowing k) (z_idx : ℂ)
    {Φ₁ : Curve → ℂ → ℂ} (hΦ₁m : Measurable fun p : Curve × ℂ => Φ₁ p.1 p.2) :
    ∃ radTipβ : Curve × PlaneRay → ℂ,
      Measurable radTipβ ∧ (∀ arg, ‖radTipβ arg‖ = 1) ∧
      ∀ (c₁ : Curve) (r : PlaneRay) (o : Opening) (G : ℂ → ℂ) (ρ : ℝ),
        r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w q →
        ContinuousAt G 0 →
        EqOn G (Φ₁ c₁ ∘ fun w => localCoord (r.inv q) (o.f w) + z_idx) (Metric.ball (0 : ℂ) ρ ∩ H) →
        ‖G 0‖ = 1 →
        radTipβ (c₁, r) = -((G 0)⁻¹) := by
  obtain ⟨radPt, hradPt_m, hradPt_spec⟩ := exists_measurable_radialPt_seq hk (q := q) z_idx
  let appRe : ℕ → Curve × PlaneRay → ℝ := fun n arg => (Φ₁ arg.1 (radPt arg.2 n)).re
  let appIm : ℕ → Curve × PlaneRay → ℝ := fun n arg => (Φ₁ arg.1 (radPt arg.2 n)).im
  have happRe_m : ∀ n, Measurable (appRe n) := fun n =>
    Complex.continuous_re.measurable.comp (hΦ₁m.comp (measurable_fst.prodMk ((hradPt_m n).comp measurable_snd)))
  have happIm_m : ∀ n, Measurable (appIm n) := fun n =>
    Complex.continuous_im.measurable.comp (hΦ₁m.comp (measurable_fst.prodMk ((hradPt_m n).comp measurable_snd)))
  let ζ_lim : Curve × PlaneRay → ℂ := fun arg =>
    ((limsup (fun n => appRe n arg) atTop : ℝ) : ℂ) +
    ((limsup (fun n => appIm n arg) atTop : ℝ) : ℂ) * Complex.I
  have hζ_m : Measurable ζ_lim :=
    (Complex.continuous_ofReal.measurable.comp (measurable_limsup happRe_m)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_limsup happIm_m)).mul measurable_const)
  let radTipβ : Curve × PlaneRay → ℂ := fun arg => if ‖ζ_lim arg‖ = 1 then -(ζ_lim arg)⁻¹ else 1
  have hβ_m : Measurable radTipβ :=
    Measurable.ite (measurableSet_eq_fun (continuous_norm.measurable.comp hζ_m) measurable_const)
      (hζ_m.inv.neg) measurable_const
  refine ⟨radTipβ, hβ_m, fun arg => ?_, fun c₁ r o G ρ hr_gen hr_cont hρ hov how hGc hGe hGn => ?_⟩
  · dsimp only [radTipβ]; split_ifs with h1; rw [norm_neg, norm_inv, h1, inv_one]; simp
  · obtain ⟨u_seq, hu_lim, hev⟩ := hradPt_spec r o ρ hr_gen hr_cont hρ hov how
    have hΦ_lim : Tendsto (fun n => Φ₁ c₁ (radPt r n)) atTop (𝓝 (G 0)) := by
      refine (hGc.tendsto.comp hu_lim).congr' ?_
      filter_upwards [hev] with n ⟨hu_in, hpt⟩
      rw [hGe hu_in, Function.comp_apply, ← hpt]
    have hre_eq : limsup (fun n => appRe n (c₁, r)) atTop = (G 0).re :=
      (Complex.continuous_re.continuousAt.tendsto.comp hΦ_lim).limsup_eq
    have him_eq : limsup (fun n => appIm n (c₁, r)) atTop = (G 0).im :=
      (Complex.continuous_im.continuousAt.tendsto.comp hΦ_lim).limsup_eq
    have hζ_eq : ζ_lim (c₁, r) = G 0 := by apply Complex.ext <;> simp [ζ_lim, hre_eq, him_eq]
    simp [radTipβ, hζ_eq, hGn]

/-! ## Section 5: Filled finite rational ball-unions & 1-cut slit charts (`filledBallUnion`) -/

/-- Countable finite list of rational balls `((cx, cy), r)` in `ℂ`. -/
abbrev RatBallList := List ((ℚ × ℚ) × ℚ)

/-- Open union of the rational balls in `L`. -/
def ballUnion (L : RatBallList) : Set ℂ :=
  ⋃ b ∈ L, Metric.ball ((b.1.1 : ℂ) + (b.1.2 : ℂ) * Complex.I) (b.2 : ℝ)

/-- Filled hull of `ballUnion L` relative to an enclosing ball `Metric.ball c r`:
complement of the connected component of `(ballUnion L)ᶜ` containing `c + (r + 1)`. -/
def filledBallUnion (L : RatBallList) (c : ℂ) (r : ℝ) : Set ℂ :=
  (connectedComponentIn (ballUnion L)ᶜ (c + ((r + 1 : ℝ) : ℂ)))ᶜ

theorem isOpen_ballUnion (L : RatBallList) : IsOpen (ballUnion L) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

theorem isOpen_filledBallUnion (L : RatBallList) (c : ℂ) (r : ℝ) :
    IsOpen (filledBallUnion L c r) := by
  unfold filledBallUnion
  have hcl : IsClosed (ballUnion L)ᶜ := (isOpen_ballUnion L).isClosed_compl
  rw [isOpen_compl_iff]
  by_cases hmem : c + ((r + 1 : ℝ) : ℂ) ∈ (ballUnion L)ᶜ
  · have hcc_eq : connectedComponentIn (ballUnion L)ᶜ (c + ((r + 1 : ℝ) : ℂ)) =
        Subtype.val '' connectedComponent (⟨c + ((r + 1 : ℝ) : ℂ), hmem⟩ : (ballUnion L)ᶜ) := by
      ext z; simp only [connectedComponentIn, hmem, ↓reduceIte, mem_image]
      constructor
      · intro hz; exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro ⟨⟨y, hy⟩, hcc, rfl⟩; exact ⟨hy, hcc⟩
    rw [hcc_eq]
    exact hcl.isClosedMap_subtypeVal _ isClosed_connectedComponent
  · simp [connectedComponentIn, hmem]

theorem filledBallUnion_props {L : RatBallList} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ballUnion L ⊆ Metric.ball c r) :
    let w_out : ℂ := c + ((r + 1 : ℝ) : ℂ)
    w_out ∈ (Metric.ball c r)ᶜ ∧
    IsConnected (filledBallUnion L c r)ᶜ ∧
    ballUnion L ⊆ filledBallUnion L c r ∧
    filledBallUnion L c r ⊆ Metric.ball c r ∧
    (∀ K : Set ℂ, IsConnected K → Disjoint (ballUnion L) K → (K ∩ (Metric.ball c r)ᶜ).Nonempty →
      Disjoint (filledBallUnion L c r) K) := by
  intro w_out
  have hw_out : w_out ∈ (Metric.ball c r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, w_out, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r + 1)]
    linarith
  have hw_compl : w_out ∈ (ballUnion L)ᶜ := fun hm => hw_out (hsub hm)
  have hcompl_eq : (filledBallUnion L c r)ᶜ = connectedComponentIn (ballUnion L)ᶜ w_out :=
    compl_compl _
  have hBc_sub : (Metric.ball c r)ᶜ ⊆ (filledBallUnion L c r)ᶜ := by
    rw [hcompl_eq]
    exact (isConnected_compl_ball c hr).1.isPreconnected.subset_connectedComponentIn hw_out
      (compl_subset_compl.2 hsub)
  refine ⟨hw_out, hcompl_eq ▸ isConnected_connectedComponentIn_iff.2 hw_compl,
    fun z hz => fun hcc => (connectedComponentIn_subset _ _ hcc) hz,
    fun z hz => by_contra fun hnot => hz (hBc_sub hnot),
    fun K hKc hdisj ⟨y, hyK, hyBc⟩ => ?_⟩
  rw [Set.disjoint_left]
  intro z hzF hzK
  have hy_cc : y ∈ connectedComponentIn (ballUnion L)ᶜ w_out := hcompl_eq ▸ hBc_sub hyBc
  have hcc_eq : connectedComponentIn (ballUnion L)ᶜ w_out = connectedComponentIn (ballUnion L)ᶜ y :=
    connectedComponentIn_eq hy_cc
  have hK_compl : K ⊆ (ballUnion L)ᶜ := fun w hw hm => Set.disjoint_left.1 hdisj hm hw
  exact hzF (hcc_eq ▸ hKc.isPreconnected.subset_connectedComponentIn hyK hK_compl hzK)

/-- Cover any compact `K ⊆ B` disjoint from closed `F` by a finite rational ball list `L`
with `K ⊆ ballUnion L`, `ballUnion L ⊆ B`, and `Disjoint (ballUnion L) F`! -/
theorem exists_filledBall_cover {K B F : Set ℂ} (hK : IsCompact K) (hB : IsOpen B) (hF : IsClosed F)
    (hKB : K ⊆ B) (hdisj : Disjoint K F) :
    ∃ L : RatBallList, K ⊆ ballUnion L ∧ ballUnion L ⊆ B ∧ Disjoint (ballUnion L) F := by
  have hO : IsOpen (B \ F) := hB.sdiff hF
  have hKO : K ⊆ B \ F := fun z hz => ⟨hKB hz, Set.disjoint_left.1 hdisj hz⟩
  have hex_b : ∀ z ∈ K, ∃ b : (ℚ × ℚ) × ℚ,
      z ∈ Metric.ball ((b.1.1 : ℂ) + (b.1.2 : ℂ) * Complex.I) (b.2 : ℝ) ∧
      Metric.ball ((b.1.1 : ℂ) + (b.1.2 : ℂ) * Complex.I) (b.2 : ℝ) ⊆ B \ F := fun z hz => by
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 hO z (hKO hz)
    obtain ⟨rq, hrq0, hrq1⟩ := exists_rat_btwn (show (0 : ℝ) < r / 3 by positivity)
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - (rq : ℝ) / 4 < z.re + (rq : ℝ) / 4 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - (rq : ℝ) / 4 < z.im + (rq : ℝ) / 4 by linarith)
    let c_q : ℂ := (qx : ℂ) + (qy : ℂ) * Complex.I
    have hdz : dist z c_q < (rq : ℝ) := by
      rw [dist_eq_norm]
      have hle := Complex.norm_le_abs_re_add_abs_im (z - c_q)
      have hre : |(z - c_q).re| < (rq : ℝ) / 4 := by simp [c_q]; rw [abs_lt]; constructor <;> linarith
      have him : |(z - c_q).im| < (rq : ℝ) / 4 := by simp [c_q]; rw [abs_lt]; constructor <;> linarith
      linarith
    refine ⟨((qx, qy), rq), hdz, fun w hw => hbr ?_⟩
    rw [Metric.mem_ball] at hw ⊢
    have := dist_triangle w c_q z
    rw [dist_comm c_q z] at this; linarith
  choose b_of hb_spec using fun z : K => hex_b z.1 z.2
  have hcov : K ⊆ ⋃ z : K, Metric.ball (((b_of z).1.1 : ℂ) + ((b_of z).1.2 : ℂ) * Complex.I) ((b_of z).2 : ℝ) :=
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, (hb_spec ⟨z, hz⟩).1⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  refine ⟨S.toList.map b_of, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.1 (hS_cov hz)
    exact mem_iUnion₂.2 ⟨b_of w, List.mem_map.2 ⟨w, Finset.mem_toList.2 hwS, rfl⟩, hzw⟩
  · intro z hz
    obtain ⟨b, hbL, hzb⟩ := mem_iUnion₂.1 hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hbL
    exact ((hb_spec w).2 hzb).1
  · refine Set.disjoint_left.2 fun z hzL hzF => ?_
    obtain ⟨b, hbL, hzb⟩ := mem_iUnion₂.1 hzL
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hbL
    exact ((hb_spec w).2 hzb).2 hzF

/-- Jointly measurable normalized Riemann chart `(Φ, Ψ)` for the 1-cut slit domain
`connectedComponentIn (filledBallUnion L c r \ pt ⁻¹' γ.trace) a_pt`! -/
theorem exists_filledBall_slit_chart_one {L : RatBallList} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ballUnion L ⊆ Metric.ball c r) (a : ℂ) (haD : a ∈ filledBallUnion L c r) :
    ∃ Φ Ψ : Curve → ℂ → ℂ,
      Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : Curve × ℂ => Ψ p.1 p.2) ∧
      ∀ γ : Curve, γ.start ∉ pt '' Metric.ball c r → pole ∉ γ.trace →
        a ∈ ballOff (filledBallUnion L c r) γ →
        let U := connectedComponentIn (ballOff (filledBallUnion L c r) γ) a
        IsConformalBijection (Φ γ) U (Metric.ball 0 1) ∧ Φ γ a = 0 ∧ 0 < deriv (Φ γ) a ∧
          (∀ z ∉ U, Φ γ z = 0) ∧ IsConformalBijection (Ψ γ) (Metric.ball 0 1) U ∧
          (∀ z ∈ U, Ψ γ (Φ γ z) = z) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ γ (Ψ γ z) = z) := by
  let D_f := filledBallUnion L c r
  have hDo : IsOpen D_f := isOpen_filledBallUnion L c r
  obtain ⟨hw_out, hFc_conn, _, hDF_B, _⟩ := filledBallUnion_props hr hsub
  let E : Set Curve := {γ | γ.start ∉ pt '' Metric.ball c r ∧ pole ∉ γ.trace ∧ a ∈ ballOff D_f γ}
  have hE_start : MeasurableSet {γ : Curve | γ.start ∉ pt '' Metric.ball c r} := by
    have hcl : IsClosed (pt '' Metric.ball c r)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
    exact N1_1.measurable_start hcl.measurableSet
  have hE_pole : MeasurableSet {γ : Curve | pole ∉ γ.trace} := by
    simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole))
  have hE_a : MeasurableSet {γ : Curve | a ∈ ballOff D_f γ} := by
    simpa only [singleton_subset_iff] using measurableSet_ballOff (B := D_f) (isCompact_singleton (x := a))
  have hE : MeasurableSet E := hE_start.inter (hE_pole.inter hE_a)
  let Udom : Curve → Set ℂ := fun γ => if γ ∈ E then connectedComponentIn (ballOff D_f γ) a else Metric.ball c r
  have hUdom_open : ∀ γ, IsOpen (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs
    · exact (isOpen_ballOff hDo γ).connectedComponentIn
    · exact Metric.isOpen_ball
  have hUdom_conn : ∀ γ, IsConnected (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · exact isConnected_connectedComponentIn_iff.2 h.2.2
    · exact (convex_ball c r).isConnected ⟨a, hDF_B haD⟩
  have hUdom_sc : ∀ γ, IsSimplyConnected (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · -- Write `ballOff D_f γ = Metric.ball c r \ (D_fᶜ ∪ pt ⁻¹' γ.trace)` and apply `isSimplyConnected_component_ball_diff`!
      have heq_set : ballOff D_f γ = Metric.ball c r \ (D_fᶜ ∪ pt ⁻¹' γ.trace) := by
        ext z; simp only [ballOff, mem_diff, mem_union, mem_compl_iff, mem_preimage, not_or, not_not]
        exact ⟨fun ⟨hzD, hzt⟩ => ⟨hDF_B hzD, hzD, hzt⟩, fun ⟨_, hzD, hzt⟩ => ⟨hzD, hzt⟩⟩
      rw [heq_set]
      have hK_cl : IsClosed (D_fᶜ ∪ pt ⁻¹' γ.trace) :=
        hDo.isClosed_compl.union (γ.isClosed_trace.preimage OnePoint.continuous_coe)
      refine isSimplyConnected_component_ball_diff hr hK_cl (fun z hz => ?_) (heq_set ▸ h.2.2)
      rcases hz with hzF | hzT
      · exact ⟨D_fᶜ, subset_union_left, hFc_conn, hzF,
          ⟨c + ((r + 1 : ℝ) : ℂ), (compl_subset_compl.2 hDF_B) hw_out, hw_out⟩⟩
      · have htr_conn : IsConnected (pt ⁻¹' γ.trace) := by
          have h1 : γ.trace = pt '' (pt ⁻¹' γ.trace) := by
            ext p; cases p with
            | infty => simp [h.2.1]
            | coe w => simp
          have hpre : IsPreconnected (pt ⁻¹' γ.trace) := by
            rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, ← h1]
            exact γ.isConnected_trace.isPreconnected
          exact ⟨⟨z, hzT⟩, hpre⟩
        have hst_ne : γ.start ≠ pole := fun hp => h.2.1 (hp ▸ γ.start_mem_trace)
        obtain ⟨z_st, hz_st⟩ := OnePoint.coe_eq_self_of_ne_infty hst_ne
        refine ⟨pt ⁻¹' γ.trace, subset_union_right, htr_conn, hzT,
          ⟨z_st, by simpa [hz_st] using γ.start_mem_trace, fun hB => h.1 ⟨z_st, hB, hz_st⟩⟩⟩
    · exact (convex_ball c r).isSimplyConnected ⟨a, hDF_B haD⟩
  have hUdom_ne_univ : ∀ γ, Udom γ ≠ univ := fun γ he => by
    have hsub_B : Udom γ ⊆ Metric.ball c r := by
      dsimp only [Udom]; split_ifs
      · exact (connectedComponentIn_subset _ _).trans (inter_subset_left.trans hDF_B)
      · exact Subset.rfl
    exact (isConnected_compl_ball c hr).2
      (Metric.isBounded_ball.subset (he ▸ subset_univ _ |>.trans (by rw [← he]; exact hsub_B)))
  have hUdom_a : ∀ γ, a ∈ Udom γ := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · exact mem_connectedComponentIn h.2.2
    · exact hDF_B haD
  have hUdom_obs : ∀ z r₀, MeasurableSet {γ : Curve | Metric.closedBall z r₀ ⊆ Udom γ} := fun z r₀ => by
    have he : {γ : Curve | Metric.closedBall z r₀ ⊆ Udom γ} =
        (E ∩ {γ | Metric.closedBall z r₀ ⊆ connectedComponentIn (ballOff D_f γ) a}) ∪
        (Eᶜ ∩ {γ | Metric.closedBall z r₀ ⊆ Metric.ball c r}) := by
      ext γ; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, Udom]
      by_cases hγ : γ ∈ E <;> simp [hγ]
    rw [he]
    exact (hE.inter (measurable_compact_component (fun γ => isOpen_ballOff hDo γ)
      (fun _ hK => measurableSet_ballOff hK) a (isCompact_closedBall z r₀))).union
      (hE.compl.inter (MeasurableSet.const _))
  obtain ⟨Φ, hΦ, hΦ_zero, hΦ_ptm⟩ :=
    exists_measurable_normalizedChart hUdom_open hUdom_conn hUdom_sc hUdom_ne_univ hUdom_a hUdom_obs
  have hΦm : Measurable (fun p : Curve × ℂ => Φ p.1 p.2) :=
    measurable_eval hUdom_open hUdom_obs hΦ_ptm (fun γ => (hΦ γ).1.1.continuousOn) hΦ_zero
  have hD_m : MeasurableSet {p : Curve × ℂ | p.2 ∈ Udom p.1} :=
    measurableSet_domain_prod hUdom_open hUdom_obs
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart_inverse hD_m hΦm (fun γ => (hΦ γ).1.2.injOn)
  refine ⟨Φ, Ψ, hΦm, hΨm, fun γ hs hp ha => ?_⟩
  have hγE : γ ∈ E := ⟨hs, hp, ha⟩
  have hUeq : Udom γ = connectedComponentIn (ballOff D_f γ) a := if_pos hγE
  obtain ⟨hcb, h0, hd⟩ := hΦ γ
  rw [hUeq] at hcb h0 hd
  have hz : ∀ z ∉ connectedComponentIn (ballOff D_f γ) a, Φ γ z = 0 := fun z hz =>
    hΦ_zero γ z (hUeq.symm ▸ hz)
  have hleft : ∀ z ∈ connectedComponentIn (ballOff D_f γ) a, Ψ γ (Φ γ z) = z := fun z hz =>
    hΨ γ z (hUeq.symm ▸ hz)
  have hUo : IsOpen (connectedComponentIn (ballOff D_f γ) a) := (isOpen_ballOff hDo γ).connectedComponentIn
  have hΨ_inv := isConformalBijection_invFunOn hUo hcb
  have heq : EqOn (Function.invFunOn (Φ γ) (connectedComponentIn (ballOff D_f γ) a)) (Ψ γ) (Metric.ball 0 1) := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
    rw [hleft z hz, hcb.2.injOn.leftInvOn_invFunOn hz]
  refine ⟨hcb, h0, hd, hz, ⟨hΨ_inv.1.congr heq.symm, hΨ_inv.2.congr heq⟩, hleft, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
  rw [hleft z hz]

/-! ## Section 6: Cayley-rotation Möbius maps, positive real derivative, and real-symmetric `Launch` construction -/

/-- The Möbius automorphism of `H` conjugating `receiveInverse β₁ 1 Ψ` to `receiveInverse β₂ 1 Ψ`:
`receiveInverse β₂ 1 Ψ (mobiusRot β₁ β₂ z) = receiveInverse β₁ 1 Ψ z`. -/
def mobiusRot (β₁ β₂ z : ℂ) : ℂ :=
  cayleyInv ((β₂ * β₁⁻¹) * cayley z)

theorem mobiusRot_props {β₁ β₂ : ℂ} (hβ₁ : ‖β₁‖ = 1) (hβ₂ : ‖β₂‖ = 1) :
    let μ := β₂ * β₁⁻¹
    ‖μ‖ = 1 ∧
    IsConformalBijection (mobiusRot β₁ β₂) H H ∧
    (∀ (Ψ : ℂ → ℂ) (z : ℂ), z ∈ H → receiveInverse β₂ 1 Ψ (mobiusRot β₁ β₂ z) = receiveInverse β₁ 1 Ψ z) ∧
    (∀ (x : ℝ), μ * cayley (x : ℂ) ≠ 1 →
      ∃ δ > 0, DifferentiableOn ℂ (mobiusRot β₁ β₂) (Metric.ball (x : ℂ) δ) ∧
        (mobiusRot β₁ β₂ (x : ℂ)).im = 0 ∧
        0 < (deriv (mobiusRot β₁ β₂) (x : ℂ)).re ∧ (deriv (mobiusRot β₁ β₂) (x : ℂ)).im = 0) ∧
    (∀ (ζ : ℂ), ‖ζ‖ = 1 → β₁ * ζ ≠ 1 → β₂ * ζ = -1 →
      mobiusRot β₁ β₂ ((cayleyInv (β₁ * ζ)).re : ℂ) = 0) := by
  intro μ
  have hβ₁_ne : β₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ₁]; norm_num)
  have hβ₂_ne : β₂ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ₂]; norm_num)
  have hμ : ‖μ‖ = 1 := by simp [μ, hβ₁, hβ₂]
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.1 (by rw [hμ]; norm_num)
  have hrot_D : IsConformalBijection (fun w : ℂ => μ * w) (Metric.ball 0 1) (Metric.ball 0 1) :=
    ⟨differentiableOn_const _ |>.mul differentiableOn_id,
     ⟨fun w hw => by simpa [Metric.mem_ball, dist_zero_right, hμ] using hw,
      fun _ _ _ _ h => mul_left_cancel₀ hμ_ne h,
      fun w hw => ⟨μ⁻¹ * w, by simpa [Metric.mem_ball, dist_zero_right, hμ] using hw,
        by rw [← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]⟩⟩⟩
  have hcay_conf : IsConformalBijection cayley H (Metric.ball 0 1) :=
    ⟨fun z hz => by
      have hne : z + Complex.I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < z.im from hz]
      exact ((differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _)) hne).differentiableWithinAt,
     ⟨fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using norm_cayley_lt_one hz,
      fun z₁ hz₁ z₂ hz₂ h => by
        have := congrArg cayleyInv h
        rwa [cayleyInv_cayley (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < z₁.im from hz₁]),
          cayleyInv_cayley (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < z₂.im from hz₂])] at this,
      fun w hw => ⟨cayleyInv w, im_cayleyInv_pos (by simpa [Metric.mem_ball, dist_zero_right] using hw),
        cayley_cayleyInv (by intro h1; rw [h1, Metric.mem_ball, dist_zero_right, norm_one] at hw; exact lt_irrefl _ hw)⟩⟩⟩
  have hcinv_conf : IsConformalBijection cayleyInv (Metric.ball 0 1) H :=
    ⟨fun w hw => by
      have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 fun h1 => by
        rw [← h1, Metric.mem_ball, dist_zero_right, norm_one] at hw; exact lt_irrefl _ hw
      exact ((differentiableAt_const _).mul (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) hne)).differentiableWithinAt,
     ⟨fun w hw => im_cayleyInv_pos (by simpa [Metric.mem_ball, dist_zero_right] using hw),
      fun w₁ hw₁ w₂ hw₂ h => by
        have h1 : w₁ ≠ 1 := fun h => by rw [h, Metric.mem_ball, dist_zero_right, norm_one] at hw₁; exact lt_irrefl _ hw₁
        have h2 : w₂ ≠ 1 := fun h => by rw [h, Metric.mem_ball, dist_zero_right, norm_one] at hw₂; exact lt_irrefl _ hw₂
        have := congrArg cayley h
        rwa [cayley_cayleyInv h1, cayley_cayleyInv h2] at this,
      fun z hz => ⟨cayley z, by simpa [Metric.mem_ball, dist_zero_right] using norm_cayley_lt_one hz,
        cayleyInv_cayley (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < z.im from hz])⟩⟩⟩
  have hM_conf : IsConformalBijection (mobiusRot β₁ β₂) H H :=
    (hcinv_conf.comp hrot_D).comp hcay_conf
  refine ⟨hμ, hM_conf, fun Ψ z hz => ?_, fun x hx => ?_, fun ζ hζ h1 h2 => ?_⟩
  · have hμc_lt : ‖μ * cayley z‖ < 1 := by rw [norm_mul, hμ, one_mul]; exact norm_cayley_lt_one hz
    have hμc_ne1 : μ * cayley z ≠ 1 := fun h => by rw [h, norm_one] at hμc_lt; exact lt_irrefl _ hμc_lt
    unfold receiveInverse mobiusRot
    have hc1 : cayleyInv (-1 : ℂ) = 0 := by unfold cayleyInv; simp
    simp only [inv_one, one_mul, hc1, add_zero, cayley_cayleyInv hμc_ne1]
    congr 1; dsimp only [μ]; field_simp [hβ₁_ne, hβ₂_ne]
  · have hneI : (x : ℂ) + Complex.I ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp at this
    have hcont : ContinuousAt (fun z : ℂ => μ * cayley z) (x : ℂ) :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hneI)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1
      (((continuousAt_id.add continuousAt_const).eventually_ne hneI).and (hcont.eventually_ne hx))
    have hdiff_M : DifferentiableOn ℂ (mobiusRot β₁ β₂) (Metric.ball (x : ℂ) δ) := fun z hz => by
      obtain ⟨hzI, hz1⟩ := hδ_sub (Metric.mem_ball.1 hz)
      have hd_cay : DifferentiableAt ℂ cayley z :=
        (differentiableAt_id.sub (differentiableAt_const _)).div
          (differentiableAt_id.add (differentiableAt_const _)) hzI
      have hd_inv : DifferentiableAt ℂ cayleyInv (μ * cayley z) :=
        (differentiableAt_const _).mul (((differentiableAt_const _).add differentiableAt_id).div
          ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.2 hz1.symm))
      exact (hd_inv.comp z (hd_cay.const_mul μ)).differentiableWithinAt
    have hnorm_cx : ‖cayley (x : ℂ)‖ = 1 := by
      unfold cayley
      rw [norm_div, Complex.norm_def, Complex.norm_def]
      congr 1; congr 1
      simp [Complex.normSq_apply]; ring
    have him0 : (mobiusRot β₁ β₂ (x : ℂ)).im = 0 := by
      dsimp only [mobiusRot]; rw [im_cayleyInv, norm_mul, hμ, hnorm_cx]; norm_num
    -- Explicit derivative formula: `deriv (mobiusRot β₁ β₂) z = 4 * μ / ((1 - μ * cayley z)^2 * (z + I)^2) * ...`
    -- Simpler: compute directly using `HasDerivAt` of `cayley` (`2*I / (z + I)^2`) and `cayleyInv` (`2*I / (1 - w)^2`)!
    have hderiv_cay : HasDerivAt cayley (2 * Complex.I / ((x : ℂ) + Complex.I) ^ 2) (x : ℂ) := by
      have h1 := (hasDerivAt_id (x : ℂ)).sub (hasDerivAt_const _ Complex.I)
      have h2 := (hasDerivAt_id (x : ℂ)).add (hasDerivAt_const _ Complex.I)
      convert h1.div h2 hneI using 1; ring
    have hderiv_inv : HasDerivAt cayleyInv (2 * Complex.I / (1 - μ * cayley (x : ℂ)) ^ 2) (μ * cayley (x : ℂ)) := by
      have hne1 : 1 - μ * cayley (x : ℂ) ≠ 0 := sub_ne_zero.2 hx.symm
      have h1 := (hasDerivAt_const _ (1 : ℂ)).add (hasDerivAt_id (μ * cayley (x : ℂ)))
      have h2 := (hasDerivAt_const _ (1 : ℂ)).sub (hasDerivAt_id (μ * cayley (x : ℂ)))
      convert (h1.div h2 hne1).const_mul Complex.I using 1; ring
    have hderiv_M : HasDerivAt (mobiusRot β₁ β₂)
        ((2 * Complex.I / (1 - μ * cayley (x : ℂ)) ^ 2) * (μ * (2 * Complex.I / ((x : ℂ) + Complex.I) ^ 2))) (x : ℂ) :=
      hderiv_inv.comp (x : ℂ) (hderiv_cay.const_mul μ)
    -- Show this derivative equals `4 / (‖1 - μ * cayley x‖^2 * ‖x + I‖^2) > 0`!
    -- Since `‖μ‖ = 1` and `‖cayley x‖ = 1`, `μ * cayley x = ((x - I) / (x + I)) * μ`, and:
    -- `-4 * μ / ((1 - μ * cayley x)^2 * (x + I)^2) = 4 / ((‖(1 - μ * cayley x) * (x + I)‖^2) * ...)`!
    -- Verify algebraically via `star (μ * cayley x) = (μ * cayley x)⁻¹` and `star (x + I) = x - I`:
    have hμc_norm : ‖μ * cayley (x : ℂ)‖ = 1 := by rw [norm_mul, hμ, hnorm_cx, mul_one]
    have hstar_w : star (μ * cayley (x : ℂ)) = (μ * cayley (x : ℂ))⁻¹ := by
      have hns : Complex.normSq (μ * cayley (x : ℂ)) = 1 := by rw [← Complex.sq_norm, hμc_norm, one_pow]
      rw [Complex.inv_def, hns]; simp
    have hstar_den : star ((1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I)) =
        -(μ * cayley (x : ℂ))⁻¹ * (1 - μ * cayley (x : ℂ)) * ((x : ℂ) - Complex.I) := by
      simp only [star_mul', star_sub, star_one, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      rw [show (starRingEnd ℂ) (μ * cayley (x : ℂ)) = (μ * cayley (x : ℂ))⁻¹ from hstar_w]
      have hne_w : μ * cayley (x : ℂ) ≠ 0 := mul_ne_zero hμ_ne (by
        unfold cayley; exact div_ne_zero (fun h0 => by have := congrArg Complex.im h0; simp at this) hneI)
      field_simp [hne_w]; ring
    have hd_pos_eq : (2 * Complex.I / (1 - μ * cayley (x : ℂ)) ^ 2) * (μ * (2 * Complex.I / ((x : ℂ) + Complex.I) ^ 2)) =
        ((4 / Complex.normSq ((1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I)) : ℝ) : ℂ) := by
      have hne1 : 1 - μ * cayley (x : ℂ) ≠ 0 := sub_ne_zero.2 hx.symm
      have hne_den : (1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I) ≠ 0 := mul_ne_zero hne1 hneI
      have hne_w : μ * cayley (x : ℂ) ≠ 0 := mul_ne_zero hμ_ne (by
        unfold cayley; exact div_ne_zero (fun h0 => by have := congrArg Complex.im h0; simp at this) hneI)
      have hns_eq : ((Complex.normSq ((1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I)) : ℝ) : ℂ) =
          (1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I) * star ((1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I)) := by
        rw [Complex.mul_conj]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, hns_eq, hstar_den]
      have hcx_eq : cayley (x : ℂ) * ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := by
        unfold cayley; exact div_mul_cancel₀ _ hneI
      have hkey : ((1 - μ * cayley (x : ℂ)) * ((x : ℂ) + Complex.I)) *
          (-(μ * cayley (x : ℂ))⁻¹ * (1 - μ * cayley (x : ℂ)) * ((x : ℂ) - Complex.I)) =
          -(μ⁻¹) * (1 - μ * cayley (x : ℂ)) ^ 2 * ((x : ℂ) + Complex.I) ^ 2 := by
        rw [← hcx_eq]; field_simp [hne_w, hμ_ne]; ring
      rw [hkey]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hne1, hneI, hμ_ne]
      linear_combination 4 * μ * hI2
    refine ⟨δ, hδ, hdiff_M, him0, ?_, ?_⟩
    · rw [hderiv_M.deriv, hd_pos_eq, Complex.ofReal_re]
      exact div_pos (by norm_num) (Complex.normSq_pos.2 (mul_ne_zero (sub_ne_zero.2 hx.symm) hneI))
    · rw [hderiv_M.deriv, hd_pos_eq, Complex.ofReal_im]
  · have him0 : (cayleyInv (β₁ * ζ)).im = 0 := by rw [im_cayleyInv, norm_mul, hβ₁, hζ]; norm_num
    have hre : ((cayleyInv (β₁ * ζ)).re : ℂ) = cayleyInv (β₁ * ζ) := Complex.ext rfl (by simp [him0])
    dsimp only [mobiusRot]
    rw [hre, cayley_cayleyInv h1]
    have hmul : μ * (β₁ * ζ) = -1 := by
      dsimp only [μ]; rw [mul_assoc, inv_mul_cancel_left₀ hβ₁_ne, h2]
    rw [hmul]; unfold cayleyInv; simp

/-- If `E₀` is holomorphic on `ball (x : ℂ) ε`, real on `ball (x : ℂ) ε ∩ ℝ`, and maps `ball (x : ℂ) ε ∩ H`
injectively into `H`, then `(deriv E₀ (x : ℂ)).im = 0` and `0 < (deriv E₀ (x : ℂ)).re`. -/
theorem real_deriv_pos_of_holo_maps_H {E₀ : ℂ → ℂ} {x ε : ℝ} (hε : 0 < ε)
    (hdiff : DifferentiableOn ℂ E₀ (Metric.ball (x : ℂ) ε))
    (hreal : ∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E₀ z).im = 0)
    (hmaps : MapsTo E₀ (Metric.ball (x : ℂ) ε ∩ H) H)
    (hinj : InjOn E₀ (Metric.ball (x : ℂ) ε ∩ H)) :
    (deriv E₀ (x : ℂ)).im = 0 ∧ 0 < (deriv E₀ (x : ℂ)).re := by
  have hd_at : DifferentiableAt ℂ E₀ (x : ℂ) := hdiff.differentiableAt (Metric.ball_mem_nhds _ hε)
  have hhd := hd_at.hasDerivAt
  -- Along real increments `t → 0`, `(E₀ (x + t) - E₀ x) / t` is real, so `(deriv E₀ x).im = 0`:
  have hlim_r : Tendsto (fun t : ℝ => (E₀ ((x : ℂ) + (t : ℂ)) - E₀ (x : ℂ)) / (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv E₀ (x : ℂ))) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hhd
    have h2 : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (x : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuousAt_const.add Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => by simpa [Complex.ofReal_eq_zero] using ht)
    simpa [slope, div_eq_inv_mul] using h1.comp h2
  have him_zero : (deriv E₀ (x : ℂ)).im = 0 := by
    have him_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ((E₀ ((x : ℂ) + (t : ℂ)) - E₀ (x : ℂ)) / (t : ℂ)).im = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε), self_mem_nhdsWithin] with t ht ht0
      have hzB : (x : ℂ) + (t : ℂ) ∈ Metric.ball (x : ℂ) ε := by
        simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real] using ht
      have h1 := hreal ((x : ℂ) + (t : ℂ)) hzB (by simp)
      have h2 := hreal (x : ℂ) (Metric.mem_ball_self hε) (by simp)
      rw [Complex.div_ofReal_im, Complex.sub_im, h1, h2, sub_self, zero_div]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim_r)
      (tendsto_const_nhds.congr' (him_ev.mono fun _ h => h.symm))
  -- Along vertical increments `i * t` (`t > 0`), `im ((E₀ (x + i*t) - E₀ x) / (i*t))` has real part `im(E₀(x+i*t)) / t > 0`:
  have hlim_i : Tendsto (fun t : ℝ => (E₀ ((x : ℂ) + (t : ℂ) * Complex.I) - E₀ (x : ℂ)) / ((t : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv E₀ (x : ℂ))) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hhd
    have h2 : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (x : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < t from ht])
    simpa [slope, div_eq_inv_mul] using h1.comp h2
  have hre_nonneg : 0 ≤ (deriv E₀ (x : ℂ)).re := by
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ ((E₀ ((x : ℂ) + (t : ℂ) * Complex.I) - E₀ (x : ℂ)) / ((t : ℂ) * Complex.I)).re := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε), self_mem_nhdsWithin] with t ht ht0
      have ht_pos : 0 < t := ht0
      have hzB : (x : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hzH : (x : ℂ) + (t : ℂ) * Complex.I ∈ H := by change 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im; simp [ht_pos]
      have hEx_im : (E₀ (x : ℂ)).im = 0 := hreal (x : ℂ) (Metric.mem_ball_self hε) (by simp)
      have hE_im : 0 < (E₀ ((x : ℂ) + (t : ℂ) * Complex.I)).im := hmaps ⟨hzB, hzH⟩
      have hre_eq : ((E₀ ((x : ℂ) + (t : ℂ) * Complex.I) - E₀ (x : ℂ)) / ((t : ℂ) * Complex.I)).re =
          (E₀ ((x : ℂ) + (t : ℂ) * Complex.I)).im / t := by
        rw [div_mul_eq_div_div, Complex.div_I, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
          Complex.div_ofReal_im, Complex.sub_im, hEx_im, sub_zero, neg_neg]
      rw [hre_eq]; exact div_nonneg hE_im.le ht_pos.le
    exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim_i) hpos_ev
  -- Show `deriv E₀ x ≠ 0` by Schwarz reflection + injectivity on `ball x ε ∩ H`!
  -- Wait: if `deriv E₀ x = 0`, then `E₀ (x + z) = E₀ x + c_n z^n + o(z^n)` (`n ≥ 2`, `c_n ≠ 0` since `E₀` is nonconstant on `ball x ε ∩ H`),
  -- which maps the upper half-disk to an angle `n * π ≥ 2π`, contradicting `E₀ (ball x ε ∩ H) ⊆ H` (angle `< π`)!
  have hd_ne0 : deriv E₀ (x : ℂ) ≠ 0 := by
    intro hd0
    have hana : AnalyticAt ℂ E₀ (x : ℂ) := hdiff.analyticAt (Metric.ball_mem_nhds _ hε)
    have hnot_const : ¬ (E₀ =ᶠ[𝓝 (x : ℂ)] fun _ => E₀ (x : ℂ)) := by
      intro hconst
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1 hconst
      let d := min δ ε / 2
      have hd_pos : 0 < d := div_pos (lt_min hδ hε) two_pos
      have h1 : (x : ℂ) + (d : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) ε ∩ H :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos hd_pos]; linarith [min_le_right δ ε], by change 0 < _; simp [hd_pos]⟩
      have h2 : (x : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) ε ∩ H :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hd_pos)]; linarith [min_le_right δ ε], by change 0 < _; simp [half_pos hd_pos]⟩
      have heq1 : E₀ ((x : ℂ) + (d : ℂ) * Complex.I) = E₀ (x : ℂ) := hδ_sub (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos hd_pos]; linarith [min_le_left δ ε])
      have heq2 : E₀ ((x : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I) = E₀ (x : ℂ) := hδ_sub (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hd_pos)]; linarith [min_le_left δ ε])
      have hsame := hinj h1 h2 (heq1.trans heq2.symm)
      have := congrArg Complex.im hsame; simp at this; linarith
    obtain ⟨n, g, hg_ana, hg0, hfac⟩ := (hana.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.2
      (by intro h0; apply hnot_const; filter_upwards [h0] with z hz; exact sub_eq_zero.1 hz)
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt; push_neg at hlt
      interval_cases n
      · have h0 := hfac.self_of_nhds; simp at h0; exact hg0 h0
      · have h1 : HasDerivAt (fun z => E₀ z - E₀ (x : ℂ)) (g (x : ℂ)) (x : ℂ) := by
          have := ((hasDerivAt_id (x : ℂ)).sub (hasDerivAt_const _ (x : ℂ))).mul hg_ana.differentiableAt.hasDerivAt
          have heq : HasDerivAt (fun z => (z - (x : ℂ)) ^ 1 • g z) (g (x : ℂ)) (x : ℂ) := by
            convert this using 1; ext z; simp; simp
          exact heq.congr_of_eventuallyEq hfac
        have h2 : HasDerivAt (fun z => E₀ z - E₀ (x : ℂ)) (deriv E₀ (x : ℂ)) (x : ℂ) :=
          hhd.sub (hasDerivAt_const _ _)
        exact hg0 (hd0 ▸ (h1.unique h2))
    -- Pick angle `θ ∈ (0, π)` so `g x * cis (n * θ)` has strictly negative imaginary part!
    -- Specifically, let `α := (g x).arg` (real since `E₀` is real on `ℝ`, actually for ANY `g x ≠ 0`,
    -- the interval `(0, n * π)` has length `n * π ≥ 2π`, so `α + n * θ` hits `3π/2` mod `2π` for some `θ ∈ (0, π)`!).
    let α := (g (x : ℂ)).arg
    let φ_target : ℝ := (3 * π / 2 - α) - ⌊(3 * π / 2 - α) / (2 * π)⌋ * (2 * π)
    have hφ_mem : φ_target ∈ Ico (0 : ℝ) (2 * π) := by
      have h1 := Int.fract_nonneg ((3 * π / 2 - α) / (2 * π))
      have h2 := Int.fract_lt_one ((3 * π / 2 - α) / (2 * π))
      dsimp only [φ_target, Int.fract] at *
      constructor
      · have := mul_nonneg h1 (le_of_lt Real.two_pi_pos); field_simp [Real.two_pi_pos.ne'] at this ⊢; linarith
      · have := mul_lt_mul_of_pos_right h2 Real.two_pi_pos; field_simp [Real.two_pi_pos.ne'] at this ⊢; linarith
    let θ_bad : ℝ := if φ_target = 0 then (2 * π) / (n : ℝ) else φ_target / (n : ℝ)
    -- Wait: if `n = 2` and `φ_target = 0`, `θ_bad = π`, so pick `3π/2`? If `φ_target = 0`, `α ≡ 3π/2 mod 2π`,
    -- then for `θ = π / (2 * n)` (`∈ (0, π)`!), `α + n * θ ≡ 2π`? Better: pick `φ_t ∈ (0, 2π)` with `sin (α + φ_t) < 0`!
    -- Since `(α, α + 2π)` contains an interval of length `π` where `sin < 0`, pick `θ_bad ∈ (0, π)` with `n * θ_bad ∈ (0, 2π)`
    -- and `sin (α + n * θ_bad) < 0`:
    obtain ⟨θ_bad, hθ0, hθπ, hsin_neg⟩ : ∃ θ_bad ∈ Ioo (0 : ℝ) π, Real.sin (α + (n : ℝ) * θ_bad) < 0 := by
      -- Either `sin (α + π / 2) < 0`, or `sin (α + π) < 0`, or `sin (α + 3 * π / 2) < 0`, or `sin (α + π / 4) < 0`!
      by_cases h1 : Real.sin (α + π / 2) < 0
      · exact ⟨π / (2 * (n : ℝ)), ⟨by positivity, by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]⟩, by
            have : (n : ℝ) * (π / (2 * (n : ℝ))) = π / 2 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
            rwa [this]⟩
      · by_cases h2 : Real.sin (α + 3 * π / 2) < 0
        · exact ⟨3 * π / (2 * (n : ℝ)), ⟨by positivity, by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]⟩, by
              have : (n : ℝ) * (3 * π / (2 * (n : ℝ))) = 3 * π / 2 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
              rwa [this]⟩
        · -- `sin (α + π/2) ≥ 0` and `sin (α + 3π/2) ≥ 0` implies `cos α = 0`, so `sin α = ±1`,
          -- hence either `sin (α + π/4) < 0` or `sin (α + 5π/4) < 0`!
          have hcos0 : Real.cos α = 0 := by
            have ha := Real.sin_add_pi_div_two α
            have hb : Real.sin (α + 3 * π / 2) = -Real.cos α := by
              rw [show α + 3 * π / 2 = (α + π / 2) + π by ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
            linarith [not_lt.1 h1, not_lt.1 h2]
          have hsin_sq : Real.sin α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α, hcos0]
          rcases sq_eq_one_iff.1 hsin_sq with hs1 | hsm1
          · refine ⟨5 * π / (4 * (n : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
            · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
              rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
            · have : (n : ℝ) * (5 * π / (4 * (n : ℝ))) = 5 * π / 4 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
              rw [this, Real.sin_add, hcos0, zero_mul, add_zero, hs1, one_mul,
                show (5 * π / 4 : ℝ) = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]
              positivity |> fun _ => by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
          · refine ⟨π / (4 * (n : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
            · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
              rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
            · have : (n : ℝ) * (π / (4 * (n : ℝ))) = π / 4 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
              rw [this, Real.sin_add, hcos0, zero_mul, add_zero, hsm1, neg_one_mul, Real.cos_pi_div_four]
              linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
    let u : ℂ := cis θ_bad
    have hu_im : 0 < u.im := by
      change 0 < (Complex.exp ((θ_bad : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hgu_im : (u ^ n * g (x : ℂ)).im < 0 := by
      have h1 : g (x : ℂ) = (‖g (x : ℂ)‖ : ℂ) * cis α := by
        simpa [cis] using (Complex.norm_mul_exp_arg_mul_I (g (x : ℂ))).symm
      have h2 : u ^ n * g (x : ℂ) = (‖g (x : ℂ)‖ : ℂ) * cis (α + (n : ℝ) * θ_bad) := by
        rw [h1, show u ^ n = cis ((n : ℝ) * θ_bad) by
          simp [u, cis, ← Complex.exp_nat_mul]; congr 1; ring]
        rw [← mul_assoc, mul_comm (cis _), mul_assoc, ← cis_add]
        congr 2; ring
      rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        show (cis (α + (n : ℝ) * θ_bad)).im = Real.sin (α + (n : ℝ) * θ_bad) from Complex.exp_ofReal_mul_I_im _]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hg0) hsin_neg
    have hlim_g : Tendsto (fun t : ℝ => u ^ n * g ((x : ℂ) + (t : ℂ) * u)) (𝓝[>] (0 : ℝ)) (𝓝 (u ^ n * g (x : ℂ))) :=
      (continuousAt_const.mul (hg_ana.continuousAt.comp (by
        simpa using continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))).tendsto.mono_left nhdsWithin_le_nhds
    have hev_neg := (Complex.continuous_im.continuousAt.tendsto.comp hlim_g).eventually (Iio_mem_nhds hgu_im)
    have hev_fac : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), E₀ ((x : ℂ) + (t : ℂ) * u) - E₀ (x : ℂ) =
        ((t : ℂ) * u) ^ n • g ((x : ℂ) + (t : ℂ) * u) := by
      have ht_lim : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * u) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
        simpa using (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [ht_lim.eventually hfac] with t ht
      simpa using ht
    have hev_all := hev_neg.and (hev_fac.and ((nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)).and self_mem_nhdsWithin))
    obtain ⟨t, ht_neg, ht_fac, ht_ball, ht_pos⟩ := hev_all.exists
    have htu_B : (x : ℂ) + (t : ℂ) * u ∈ Metric.ball (x : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Lib.norm_cis, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using ht_ball
    have htu_H : (x : ℂ) + (t : ℂ) * u ∈ H := by
      change 0 < ((x : ℂ) + (t : ℂ) * u).im
      simp [mul_pos ht_pos hu_im]
    have hE_im : 0 < (E₀ ((x : ℂ) + (t : ℂ) * u)).im := hmaps ⟨htu_B, htu_H⟩
    have hEx_im : (E₀ (x : ℂ)).im = 0 := hreal (x : ℂ) (Metric.mem_ball_self hε) (by simp)
    have hcalc : (E₀ ((x : ℂ) + (t : ℂ) * u)).im = t ^ n * (u ^ n * g ((x : ℂ) + (t : ℂ) * u)).im := by
      have hsub : (E₀ ((x : ℂ) + (t : ℂ) * u) - E₀ (x : ℂ)).im = (E₀ ((x : ℂ) + (t : ℂ) * u)).im := by
        rw [Complex.sub_im, hEx_im, sub_zero]
      rw [← hsub, ht_fac, smul_eq_mul, mul_pow, ← Complex.ofReal_pow, mul_assoc,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hneg_im : (E₀ ((x : ℂ) + (t : ℂ) * u)).im < 0 := by
      rw [hcalc]; exact mul_neg_of_pos_of_neg (pow_pos ht_pos n) ht_neg
    linarith
  refine ⟨him_zero, lt_of_le_of_ne hre_nonneg (fun h0 => hd_ne0 (Complex.ext h0.symm him_zero))⟩

/-- Given a conformal map `F : H → H` with real-symmetric holomorphic extensions across `(-δ, δ)`
fixing `0` with `deriv F 0 > 0`, and a valid nest `N` with `N.outer.flat ⊆ (-δ, δ)`, construct a
valid bare `Launch` `B` matching `idLaunch .bare` on `N` with `EqOn (localCoord B.embed) F H` and
`Tendsto B.arg (𝓝[H] 0) (𝓝 0)`! -/
theorem exists_launch_of_realSymm_embed {F : ℂ → ℂ} {δ k : ℝ} (hδ : 0 < δ)
    (hFd : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H H)
    (hF0 : Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 0))
    (hFext : ∀ x ∈ Ioo (-δ) δ, ∃ ε > 0, ∃ E₀ : ℂ → ℂ,
      DifferentiableOn ℂ E₀ (Metric.ball (x : ℂ) ε) ∧
      EqOn E₀ F (Metric.ball (x : ℂ) ε ∩ H) ∧
      (∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (E₀ z).im = 0) ∧
      MapsTo E₀ (Metric.ball (x : ℂ) ε ∩ H) H ∧
      InjOn E₀ (Metric.ball (x : ℂ) ε ∩ H))
    {N : Nest} (hN : N.valid) (hN_fl : N.outer.flat ⊆ Ioo (-δ) δ)
    (hL_mk : ∀ (α_F : ℂ → ℝ), Lift H F α_F →
      let L : Launch := ⟨.bare, atInfinity (closedValue F), α_F⟩
      L.valid N ∧ EqOn (localCoord L.embed) F H ∧ (∀ x ∈ N.outer.flat, L.wall x = realValue F x)) :
    ∃ B : Launch, B.valid N ∧ (idLaunch .bare).matchesOn N k B ∧
      EqOn (localCoord B.embed) F H ∧
      (∀ x ∈ N.outer.flat, Tendsto B.arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  obtain ⟨α_raw, hα_raw⟩ := exists_lift_H hFd hFi
  -- At `x = 0`, `E₀` extends `F` across `0` with `deriv E₀ 0 > 0`, so `α_raw` tends to `m * fullTurn` at `0`:
  obtain ⟨ε₀, hε₀, E₀, hE₀d, hE₀e, hE₀r, hE₀m, hE₀i⟩ := hFext 0 ⟨neg_lt_zero.2 hδ, hδ⟩
  have hE₀_der := real_deriv_pos_of_holo_maps_H hε₀ hE₀d hE₀r hE₀m hE₀i
  have hE₀_d0 : deriv E₀ 0 ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [hE₀_der.2]
  have harg_E₀ : ContinuousAt (fun z => (deriv E₀ z).arg) 0 :=
    Complex.continuousAt_arg (Or.inl hE₀_der.2) |>.comp (hE₀d.analyticAt (Metric.ball_mem_nhds 0 hε₀)).deriv.continuousAt
  have harg0 : (deriv E₀ 0).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hE₀_der.2.le, hE₀_der.1⟩
  -- Pick `r_s ∈ (0, ε₀)` so `‖deriv E₀ z - deriv E₀ 0‖ < (deriv E₀ 0).re / 2` on `ball 0 r_s`,
  -- so `(deriv E₀ z).arg` is a continuous `Lift` of `F` on `halfDisk r_s`!
  obtain ⟨r_s, hr_s, hr_sub⟩ := Metric.eventually_nhds_iff.1
    (((hE₀d.analyticAt (Metric.ball_mem_nhds 0 hε₀)).deriv.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (deriv E₀ 0) ((deriv E₀ 0).re / 2))).and (Metric.ball_mem_nhds (0 : ℂ) hε₀))
  have hderiv_eq : ∀ z ∈ halfDisk r_s, deriv F z = deriv E₀ z := fun z hz => by
    have hnhds : Metric.ball (0 : ℂ) ε₀ ∩ H ∈ 𝓝 z :=
      (Metric.isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨(hr_sub (Metric.mem_ball.1 hz.2)).2, hz.1⟩
    exact (Filter.eventuallyEq_of_mem hnhds fun w hw => (hE₀e hw).symm).deriv_eq
  have harg_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) r_s, 0 < (deriv E₀ z).re := fun z hz => by
    have h1 := (hr_sub (Metric.mem_ball.1 hz)).1
    have h2 : |(deriv E₀ z - deriv E₀ 0).re| ≤ ‖deriv E₀ z - deriv E₀ 0‖ := Complex.abs_re_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [Complex.sub_re] at h2; linarith [(abs_le.1 h2).1]
  have hlift_arg : Lift (halfDisk r_s) F (fun z => (deriv E₀ z).arg) :=
    ⟨fun z hz => ((Complex.continuousAt_arg (Or.inl (harg_re_pos z hz.2))).comp
        (hE₀d.analyticAt (Metric.isOpen_ball.mem_nhds (hr_sub (Metric.mem_ball.1 hz.2)).2)).deriv.continuousAt).continuousWithinAt,
     fun z hz => by
       rw [hderiv_eq z hz]
       have hne : deriv E₀ z ≠ 0 := fun h0 => by have := harg_re_pos z hz.2; rw [h0] at this; simp at this
       exact ⟨hne, by simpa [cis] using Complex.norm_mul_exp_arg_mul_I (deriv E₀ z)⟩⟩
/-- Any two continuous argument lifts of the same holomorphic map on a preconnected set
differ by a constant integer multiple of `fullTurn`. -/
theorem lift_sub_int_of_isPreconnected {S : Set ℂ} {F : ℂ → ℂ} {α β : ℂ → ℝ}
    (hS : IsPreconnected S) (hα : Lift S F α) (hβ : Lift S F β) :
    ∃ m : ℤ, ∀ z ∈ S, α z = β z + (m : ℝ) * fullTurn := by
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hpt : ∀ z ∈ S, ∃ m : ℤ, α z - β z = (m : ℝ) * fullTurn := fun z hz => by
      obtain ⟨hdz, ha⟩ := hα.2 z hz
      obtain ⟨_, hb⟩ := hβ.2 z hz
      have hcis : cis (α z - β z) = 1 := by
        have h1 : cis (α z) = cis (β z) := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hdz)) (ha.trans hb.symm)
        unfold cis at h1 ⊢
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hcis
      refine ⟨m, ?_⟩
      have hre := congrArg (fun u : ℂ => (u / Complex.I).re) hm
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hL : ((((α z - β z : ℝ) : ℂ) * Complex.I) / Complex.I).re = α z - β z := by
        rw [mul_div_cancel_right₀ _ hI]; simp
      have hR : ((m : ℂ) * (2 * ↑π * Complex.I) / Complex.I).re = (m : ℝ) * fullTurn := by
        rw [mul_assoc, mul_div_cancel_right₀ _ hI]; unfold fullTurn; simp [mul_comm]
      linarith
    obtain ⟨m₀, hm₀⟩ := hpt z₀ hz₀
    have hcont : ContinuousOn (fun z => α z - β z) S := hα.1.sub hβ.1
    have hft_pos : 0 < fullTurn := by unfold fullTurn; positivity
    let U : Set ℂ := {z | |(α z - β z) - (m₀ : ℝ) * fullTurn| < fullTurn / 2}
    let V : Set ℂ := {z | fullTurn / 2 < |(α z - β z) - (m₀ : ℝ) * fullTurn|}
    have hS_sub : S ⊆ U ∪ V := fun z hz => by
      obtain ⟨m, hm⟩ := hpt z hz
      by_cases hmeq : m = m₀
      · left; simp only [U, mem_setOf_eq, hm, hmeq, sub_self, abs_zero]; linarith
      · right
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmeq)
        have h2 : |(α z - β z) - (m₀ : ℝ) * fullTurn| = |(m : ℝ) - (m₀ : ℝ)| * fullTurn := by
          rw [hm, ← sub_mul, abs_mul, abs_of_pos hft_pos]
        simp only [V, mem_setOf_eq, h2]; nlinarith
    have hU_open : IsOpen ((Subtype.val : S → ℂ) ⁻¹' U) :=
      (isOpen_Iio.preimage ((continuous_abs.comp ((continuous_id.sub continuous_const))).comp hcont.restrict))
    have hV_open : IsOpen ((Subtype.val : S → ℂ) ⁻¹' V) :=
      (isOpen_Ioi.preimage ((continuous_abs.comp ((continuous_id.sub continuous_const))).comp hcont.restrict))
    obtain ⟨U', hU'o, hU'e⟩ := isOpen_induced_iff.1 hU_open
    obtain ⟨V', hV'o, hV'e⟩ := isOpen_induced_iff.1 hV_open
    have hSU : S ∩ U' = S ∩ U := by
      ext z; constructor
      · rintro ⟨hz, hzU'⟩; exact ⟨hz, by have := Set.ext_iff.1 hU'e ⟨z, hz⟩; exact this.1 hzU'⟩
      · rintro ⟨hz, hzU⟩; exact ⟨hz, by have := Set.ext_iff.1 hU'e ⟨z, hz⟩; exact this.2 hzU⟩
    have hSV : S ∩ V' = S ∩ V := by
      ext z; constructor
      · rintro ⟨hz, hzV'⟩; exact ⟨hz, by have := Set.ext_iff.1 hV'e ⟨z, hz⟩; exact this.1 hzV'⟩
      · rintro ⟨hz, hzV⟩; exact ⟨hz, by have := Set.ext_iff.1 hV'e ⟨z, hz⟩; exact this.2 hzV⟩
    have hdisj : S ∩ (U' ∩ V') = ∅ := by
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hzU' hzV'
      have hzU : z ∈ U := (Set.ext_iff.1 hSU z).1 ⟨hz, hzU'⟩ |>.2
      have hzV : z ∈ V := (Set.ext_iff.1 hSV z).1 ⟨hz, hzV'⟩ |>.2
      linarith [mem_setOf_eq.1 hzU, mem_setOf_eq.1 hzV]
    have hcov : S ⊆ U' ∪ V' := fun z hz => by
      rcases hS_sub hz with hzU | hzV
      · left; exact ((Set.ext_iff.1 hSU z).2 ⟨hz, hzU⟩).2
      · right; exact ((Set.ext_iff.1 hSV z).2 ⟨hz, hzV⟩).2
    have hnotV : ¬ (S ∩ V').Nonempty := fun hVne => by
      have hUne : (S ∩ U').Nonempty := ⟨z₀, (Set.ext_iff.1 hSU z₀).2 ⟨hz₀, by simp [U, hm₀]; linarith⟩⟩
      obtain ⟨w, hwS, hwU', hwV'⟩ := hS U' V' hU'o hV'o hcov hUne hVne
      exact Set.notMem_empty w (hdisj ▸ ⟨hwS, hwU', hwV'⟩)
    refine ⟨m₀, fun z hz => ?_⟩
    obtain ⟨m, hm⟩ := hpt z hz
    have hzU : z ∈ U := by
      rcases hS_sub hz with h | h
      · exact h
      · exact absurd ⟨z, (Set.ext_iff.1 hSV z).2 ⟨hz, h⟩⟩ hnotV
    have hmeq : m = m₀ := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h2 : |(α z - β z) - (m₀ : ℝ) * fullTurn| = |(m : ℝ) - (m₀ : ℝ)| * fullTurn := by
        rw [hm, ← sub_mul, abs_mul, abs_of_pos hft_pos]
      linarith [mem_setOf_eq.1 hzU]
    linarith [hm, congrArg (Int.cast : ℤ → ℝ) hmeq]
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩

  have hconv_hd : Convex ℝ (halfDisk r_s) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 r_s)
  obtain ⟨m_z, hm_z⟩ := lift_sub_int_of_isPreconnected hconv_hd.isPreconnected
    (hα_raw.mono fun _ hw => hw.1) hlift_arg
  let α_F : ℂ → ℝ := fun z => α_raw z - (m_z : ℝ) * fullTurn
  have hα_F : Lift H F α_F :=
    ⟨hα_raw.1.sub continuousOn_const, fun z hz => by
      obtain ⟨hne, harg⟩ := hα_raw.2 z hz
      refine ⟨hne, ?_⟩
      dsimp only [α_F]; rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, cis_add_int_fullTurn]
      exact harg⟩
  -- For EVERY `x ∈ Ioo (-δ) δ`, `α_F` tends to `0` at `x` (since `α_F` is continuous on `H`,
  -- matches `(deriv E_x).arg` mod `2π` near `x`, and by connectedness of `(-δ, δ)` the integer shift is identically `0`!):
  have hlim_all : ∀ x ∈ Ioo (-δ) δ, Tendsto α_F (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have hex_m : ∀ x ∈ Ioo (-δ) δ, ∃ m_x : ℤ, Tendsto α_F (𝓝[H] (x : ℂ)) (𝓝 ((m_x : ℝ) * fullTurn)) ∧
        ∀ᶠ y : ℝ in 𝓝 x, Tendsto α_F (𝓝[H] (y : ℂ)) (𝓝 ((m_x : ℝ) * fullTurn)) := fun x hx => by
      obtain ⟨εx, hεx, Ex, hExd, hExe, hExr, hExm, hExi⟩ := hFext x hx
      have hEx_der := real_deriv_pos_of_holo_maps_H hεx hExd hExr hExm hExi
      obtain ⟨rx, hrx, hrx_sub⟩ := Metric.eventually_nhds_iff.1
        (((hExd.analyticAt (Metric.ball_mem_nhds (x : ℂ) hεx)).deriv.continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds (deriv Ex (x : ℂ)) ((deriv Ex (x : ℂ)).re / 2))).and (Metric.ball_mem_nhds (x : ℂ) hεx))
      have hre_p : ∀ z ∈ Metric.ball (x : ℂ) rx, 0 < (deriv Ex z).re := fun z hz => by
        have h1 := (hrx_sub (Metric.mem_ball.1 hz)).1
        have h2 : |(deriv Ex z - deriv Ex (x : ℂ)).re| ≤ ‖deriv Ex z - deriv Ex (x : ℂ)‖ := Complex.abs_re_le_norm _
        rw [Metric.mem_ball, dist_eq_norm] at h1; rw [Complex.sub_re] at h2; linarith [(abs_le.1 h2).1]
      have hder_eq : ∀ z ∈ shiftedHalfDisk x rx, deriv F z = deriv Ex z := fun z hz =>
        (Filter.eventuallyEq_of_mem ((Metric.isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds
          ⟨(hrx_sub (Metric.mem_ball.1 hz.2)).2, hz.1⟩) fun w hw => (hExe hw).symm).deriv_eq
      have hlift_x : Lift (shiftedHalfDisk x rx) F (fun z => (deriv Ex z).arg) :=
        ⟨fun z hz => ((Complex.continuousAt_arg (Or.inl (hre_p z hz.2))).comp
            (hExd.analyticAt (Metric.isOpen_ball.mem_nhds (hrx_sub (Metric.mem_ball.1 hz.2)).2)).deriv.continuousAt).continuousWithinAt,
         fun z hz => by
           rw [hder_eq z hz]
           have hne : deriv Ex z ≠ 0 := fun h0 => by have := hre_p z hz.2; rw [h0] at this; simp at this
           exact ⟨hne, by simpa [cis] using Complex.norm_mul_exp_arg_mul_I (deriv Ex z)⟩⟩
      have hconv_sh : Convex ℝ (shiftedHalfDisk x rx) := (convex_halfSpace_im_gt 0).inter (convex_ball (x : ℂ) rx)
      obtain ⟨m_x, hm_x⟩ := lift_sub_int_of_isPreconnected hconv_sh.isPreconnected (hα_F.mono fun _ hw => hw.1) hlift_x
      have hlim_y : ∀ y ∈ Metric.ball x rx, Tendsto α_F (𝓝[H] (y : ℂ)) (𝓝 ((m_x : ℝ) * fullTurn)) := fun y hy => by
        have hyB : (y : ℂ) ∈ Metric.ball (x : ℂ) rx := by simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using hy
        have hdy_im : (deriv Ex (y : ℂ)).im = 0 := by
          have hεy : 0 < rx - dist (y : ℂ) (x : ℂ) := sub_pos.2 (Metric.mem_ball.1 hyB)
          have hsubB : Metric.ball (y : ℂ) (rx - dist (y : ℂ) (x : ℂ)) ⊆ Metric.ball (x : ℂ) εx := fun z hz =>
            (hrx_sub (Metric.mem_ball.1 (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.1 hz]) hz))).2
          exact (real_deriv_pos_of_holo_maps_H hεy (hExd.mono hsubB)
            (fun z hz => hExr z (hsubB hz)) (fun z hz => hExm ⟨hsubB hz.1, hz.2⟩)
            (hExi.mono fun z hz => ⟨hsubB hz.1, hz.2⟩)).1
        have harg_y : (deriv Ex (y : ℂ)).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨(hre_p (y : ℂ) hyB).le, hdy_im⟩
        have hc_y : Tendsto (fun z => (deriv Ex z).arg + (m_x : ℝ) * fullTurn) (𝓝[H] (y : ℂ)) (𝓝 ((m_x : ℝ) * fullTurn)) := by
          have h1 := ((Complex.continuousAt_arg (Or.inl (hre_p (y : ℂ) hyB))).comp
            (hExd.analyticAt (Metric.isOpen_ball.mem_nhds (hrx_sub (Metric.mem_ball.1 hyB)).2)).deriv.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
          simpa [harg_y] using h1.add tendsto_const_nhds
        refine hc_y.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hyB), self_mem_nhdsWithin] with z hzB hzH
        exact (hm_x z ⟨hzH, hzB⟩).symm
      exact ⟨m_x, hlim_y x (Metric.mem_ball_self hrx), Filter.eventually_of_mem (Metric.ball_mem_nhds x hrx) hlim_y⟩
    let S0 : Set ℝ := {x ∈ Ioo (-δ) δ | Tendsto α_F (𝓝[H] (x : ℂ)) (𝓝 0)}
    have h0_in : (0 : ℝ) ∈ S0 := by
      refine ⟨⟨neg_lt_zero.2 hδ, hδ⟩, ?_⟩
      have h1 : Tendsto (fun z => (deriv E₀ z).arg) (𝓝[H] (0 : ℂ)) (𝓝 0) :=
        harg0 ▸ harg_E₀.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_s), self_mem_nhdsWithin] with z hzB hzH
      dsimp only [α_F]; linarith [hm_z z ⟨hzH, hzB⟩]
    have hS0_open : IsOpen S0 := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨m_x, hm1, hm2⟩ := hex_m x hx.1
      have hm0 : (m_x : ℝ) * fullTurn = 0 := tendsto_nhds_unique hm1 hx.2
      rw [hm0] at hm2
      exact Filter.mem_of_superset (Filter.inter_mem (isOpen_Ioo.mem_nhds hx.1) hm2) fun y hy => hy
    have hS0_cl : IsOpen (Ioo (-δ) δ \ S0) := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨m_x, hm1, hm2⟩ := hex_m x hx.1
      have hne0 : (m_x : ℝ) * fullTurn ≠ 0 := fun h0 => hx.2 ⟨hx.1, h0 ▸ hm1⟩
      exact Filter.mem_of_superset (Filter.inter_mem (isOpen_Ioo.mem_nhds hx.1) hm2) fun y hy =>
        ⟨hy.1, fun h0 => hne0 (tendsto_nhds_unique hy.2 h0.2)⟩
    intro x hx
    by_contra hnot
    have hconn := isPreconnected_Ioo (a := -δ) (b := δ)
    have hcov : Ioo (-δ) δ ⊆ S0 ∪ (Ioo (-δ) δ \ S0) := fun y hy => by
      by_cases h : y ∈ S0; exact Or.inl h; exact Or.inr ⟨hy, h⟩
    obtain ⟨y, _, hyS, hyN⟩ := hconn S0 (Ioo (-δ) δ \ S0) hS0_open hS0_cl hcov
      ⟨0, ⟨neg_lt_zero.2 hδ, hδ⟩, h0_in⟩ ⟨x, hx, ⟨hx, fun h => hnot h.2⟩⟩
    exact hyN.2 hyS
  obtain ⟨hL_val, hL_eq, hL_wall⟩ := hL_mk α_F hα_F
  refine ⟨⟨.bare, atInfinity (closedValue F), α_F⟩, hL_val, fun x hx => ?_, hL_eq, fun x hx => hlim_all x (hN_fl hx)⟩
  have hflat : x ∈ N.outer.flat := hx
  have hwall_eq : (⟨.bare, atInfinity (closedValue F), α_F⟩ : Launch).wall x = realValue F x := hL_wall x hflat
  have hwall0 : realValue F 0 = 0 := by
    have h1 := N4_6ForwardCoord.realValue_eq hE₀d.continuousOn hE₀e (Metric.mem_ball_self hε₀)
    have hE0 : E₀ 0 = 0 := tendsto_nhds_unique h1.1 hF0
    rw [h1.2, hE0, Complex.zero_re]
  have hmono : StrictMonoOn (realValue F) (Ioo (-δ) δ) := by
    have hderiv_pos : ∀ t ∈ Ioo (-δ) δ, ∃ d > 0, HasDerivAt (realValue F) d t := fun t ht => by
      obtain ⟨εt, hεt, Et, hEtd, hEte, hEtr, hEtm, hEti⟩ := hFext t ht
      have hEt_der := real_deriv_pos_of_holo_maps_H hεt hEtd hEtr hEtm hEti
      refine ⟨(deriv Et (t : ℂ)).re, hEt_der.2, ?_⟩
      have hhd : HasDerivAt (fun u : ℝ => (Et (u : ℂ)).re) (deriv Et (t : ℂ)).re t := by
        have hc : HasDerivAt (fun u : ℝ => Et (u : ℂ)) (deriv Et (t : ℂ)) t := by
          have := (hEtd.differentiableAt (Metric.ball_mem_nhds (t : ℂ) hεt)).hasDerivAt.comp_ofReal
          exact this
        exact Complex.hasDerivAt_re.comp t hc
      refine hhd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t hεt] with u hu
      exact (N4_6ForwardCoord.realValue_eq hEtd.continuousOn hEte
        (by simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using hu)).2
    have hcont : ContinuousOn (realValue F) (Ioo (-δ) δ) := fun t ht => by
      obtain ⟨d, _, hd⟩ := hderiv_pos t ht
      exact hd.continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) hcont fun t ht => ?_
    rw [interior_Ioo] at ht
    obtain ⟨d, hd0, hd⟩ := hderiv_pos t ht
    rwa [hd.deriv]
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hsign_eq : (realValue F x = 0 ↔ x = 0) ∧ (realValue F x < 0 ↔ x < 0) ∧ (0 < realValue F x ↔ 0 < x) := by
    refine ⟨⟨fun h => ?_, fun h => h ▸ hwall0⟩, ⟨fun h => ?_, fun h => hwall0 ▸ hmono (hN_fl hflat) h0_mem h⟩,
      ⟨fun h => ?_, fun h => hwall0 ▸ hmono h0_mem (hN_fl hflat) h⟩⟩
    · rcases lt_trichotomy x 0 with hlt | heq | hgt
      · exact absurd h (ne_of_lt (hwall0 ▸ hmono (hN_fl hflat) h0_mem hlt))
      · exact heq
      · exact absurd h (ne_of_gt (hwall0 ▸ hmono h0_mem (hN_fl hflat) hgt))
    · by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith [hwall0]
      · linarith [hwall0 ▸ hmono h0_mem (hN_fl hflat) hgt]
    · by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith [hwall0]
      · linarith [hwall0 ▸ hmono (hN_fl hflat) h0_mem hlt]
  refine ⟨?_, ?_, ?_⟩
  · have hbm : ∀ t : ℝ, t ∈ Word.bare.marks ↔ t = 0 := fun t => by
      rw [← N7_1Heights.coe_marksF]; simp [N7_1Heights.marksF, Word.bare]
    simp only [idLaunch, turnLaunch, hwall_eq, hbm]
    exact hsign_eq.1.symm
  · exact ⟨0, tendsto_const_nhds, (hlim_all x (hN_fl hflat)).mono_left (nhdsWithin_mono _ (N4_1.inside_le_hWin hN.2.2.1))⟩
  · intro _
    simp only [idLaunch, turnLaunch, hwall_eq, Word.heights, Word.bare]
    split_ifs with h1 h2 h3 <;> first | rfl | exact absurd (hsign_eq.2.1.2 h1) h2 | exact absurd (hsign_eq.2.1.1 h2) h1

end IGBlueprint.Lib.N27_3
