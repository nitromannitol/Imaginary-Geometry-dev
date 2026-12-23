import IGBlueprint.Lib.N72_7FinKfbRoo
import IGBlueprint.Lib.N72_7FinFloEnd

/-!
# Node 72.7, `FlankB`: the foot is visited once before the visit of its copy

`edge_tip'`: at a visit of `y` the accesses just to the left of the driver have real values `< y`. `once_before`: so a second visit of the foot before that of `1 + q` would give a real
point beyond the foot at once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep coverStep_im coverStep_exp coverStep_near coverInv_step coverTip_step tip_step continuousOn_backre continuous_coverTip)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N64_7Fin (real_ext value_at step_self)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order back_real)
open IGBlueprint.Lib.N72_7Fin.Flk (Free under tip_cv)
open IGBlueprint.Lib.N72_7Fin.Flo (Rg Lft edge acc uniq moves)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {s σ : ℝ≥0} {e y φ q : ℝ}

/-- **At a visit to the least value the end of the free arc is the driver.** (ADAPTED COPY of `Flo.edge_tip` for `CutL`.) -/
theorem edge_tip' (h : Rg r) (hC : CutL r) (he : -1 < e) (hey : e < y) (hy : y < 0) (hσ : 0 < σ) (hf : ∀ φ ∈ Ico e y, Free r σ φ) (ht : cv r σ = y) :
    ∀ z, r.W σ - 2 * π + r.oneGap σ < z → z < r.W σ → ∃ b : ℝ, radialCoverInv r.W σ z = b ∧ b < r.W 0 + 2 * π * y := by
  have hp := Real.pi_pos
  have hA := h.gen
  obtain ⟨L, hL1, hL2, hLv, hLb⟩ := edge h he hey hy.le hf
  have hsm : ∀ φ ∈ Ico e y, r.W 0 + 2 * π * φ < r.W 0 + 2 * π * y := fun φ hφ => by nlinarith [hφ.2]
  suffices hLW : L = r.W σ by
    intro z h1 h2
    obtain ⟨φ, hφ, b, hb, hbφ⟩ := hLb z h1 (by rw [hLW]; exact h2)
    exact ⟨b, hb, hbφ.trans_lt (hsm φ hφ)⟩
  by_contra hne
  have hlt : L < r.W σ := lt_of_le_of_ne hL2 hne
  obtain ⟨x, hx1, hx2⟩ := exists_between hlt
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hWc := cont_real hA.cont
  have hXc := cont_real h.force.cont
  -- the access of the tip
  have htv : radialCoverInv r.W σ (r.W σ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := by
    show radialCoverTip r.W σ = _
    rw [tip_cv, ht]; push_cast; rfl
  let c : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal σ ((x + 2 * π : ℝ) : ℂ)).re
  let b : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal σ (r.W σ : ℂ)).re
  have hcc : ContinuousWithinAt c (Iic (σ : ℝ)) σ :=
    (continuousOn_backre hA σ (x + 2 * π) (a := 0) (b := σ) le_rfl σ ⟨hσ'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hσ')
  have hbc : ContinuousWithinAt b (Iic (σ : ℝ)) σ :=
    (continuousOn_backre hA σ (r.W σ) (a := 0) (b := σ) le_rfl σ ⟨hσ'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hσ')
  have ec : c σ = x + 2 * π := by simp only [c]; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have eb : b σ = r.W σ := by simp only [b]; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have hg0 := (h.force.mem σ).1
  have hev : ∀ᶠ u in 𝓝[Iic (σ : ℝ)] (σ : ℝ), (coverStep r.W u.toNNReal σ ((x + 2 * π : ℝ) : ℂ)).im = 0 ∧
      r.W u.toNNReal + r.oneGap u.toNNReal < c u ∧ c u < b u + 2 * π := by
    refine (real_ext hA σ (x + 2 * π) ⟨hσ', le_rfl⟩ (by rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_im]) (by
      rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]; constructor <;> linarith)).and
      (((hWc.add hXc).continuousWithinAt.eventually_lt hcc ?_).and (hcc.eventually_lt (hbc.add continuousWithinAt_const) ?_))
    · show r.W (σ : ℝ).toNNReal + r.oneGap (σ : ℝ).toNNReal < c σ
      rw [ec, Real.toNNReal_coe]; linarith
    · show c σ < b σ + 2 * π
      rw [ec, eb]; linarith
  obtain ⟨l, hl, hlP⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hσ').1 hev
  obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hl hσ')
  have hm0 : 0 ≤ m := (le_max_right _ _).trans hm1.le
  have hmc : (m.toNNReal : ℝ) = m := Real.coe_toNNReal _ hm0
  have hmσ : m.toNNReal ≤ σ := by rw [← NNReal.coe_le_coe, hmc]; exact hm2.le
  obtain ⟨p1, p2, p3⟩ := hlP (show m ∈ Ioc l (σ : ℝ) from ⟨(le_max_left _ _).trans_lt hm1, hm2.le⟩)
  have hfm : ∀ φ ∈ Ico e y, Free r m.toNNReal φ := fun φ hφ =>
    ⟨closure_mono (N20_2.radialDomain_anti hmσ) (hf φ hφ).1, fun ⟨u, hu, e'⟩ => (hf φ hφ).2 ⟨u, ⟨hu.1, hu.2.trans hmσ⟩, e'⟩⟩
  obtain ⟨M, -, -, hMv, hMb⟩ := edge h he hey hy.le hfm
  -- the only access of `y` at the time `m`
  have hbv : radialCoverInv r.W m.toNNReal (b m : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := (back_real hA htv hmσ).2
  have hroot : cis (r.W 0 + 2 * π * y) ≠ cis (r.W 0) := fun e' => by
    rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp] at e'
    obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e'
    have h1 : r.W 0 + 2 * π * y = r.W 0 + 2 * π * n := by exact_mod_cast hn
    have h2 : y = n := by nlinarith
    have h3 : -1 < y := he.trans hey
    rw [h2] at hy h3
    have h4 : n < 0 := by exact_mod_cast hy
    have h5 : -1 < n := by exact_mod_cast h3
    omega
  have hMe : b m = M := uniq hA hroot (hC _ e y he hey hy (hfm e ⟨le_rfl, hey⟩)) hbv hMv
  -- so the access at `x` has the value of a point below `y`
  obtain ⟨φ, hφ, v, hv, hvφ⟩ := hMb (c m - 2 * π) (by linarith) (by rw [← hMe]; linarith)
  have hxv : radialCoverInv r.W σ (x : ℂ) = (v : ℂ) := by
    have h1 : radialCoverInv r.W σ ((x + 2 * π : ℝ) : ℂ) = radialCoverInv r.W m.toNNReal (c m : ℂ) := value_at hA (T := σ) (y := x + 2 * π) (a := m) hm2.le p1
    have h2 := Flo.deck hA σ x 1
    have h3 := Flo.deck hA m.toNNReal (c m - 2 * π) 1
    rw [show x + 2 * π * ((1 : ℤ) : ℝ) = x + 2 * π by simp, h1] at h2
    rw [show c m - 2 * π + 2 * π * ((1 : ℤ) : ℝ) = c m by simp, h2, hv] at h3
    exact add_right_cancel h3
  have hvy : v < r.W 0 + 2 * π * y := hvφ.trans_lt (hsm φ hφ)
  obtain ⟨φ', h1, h2⟩ := exists_between hφ.2
  obtain ⟨x', -, hx', hxv', -⟩ := acc h ⟨he.trans_le (hφ.1.trans h1.le), h2.trans hy⟩ (hf φ' ⟨hφ.1.trans h1.le, h2⟩)
  have h3 := back_order hA hxv hxv' (by nlinarith)
  have h4 := back_order hA hxv' hLv (by nlinarith)
  linarith

/-- **A second visit of the foot before that of `1 + q` is impossible.** -/
theorem once_before (h : Rg r) (hB : Bfo r q) (hC : CutL r) (hL : LeftL r) {t t' : ℝ≥0} (htt : t < t') (ht : cv r t = q) (ht' : cv r t' = q)
    (hno : ∀ s ≤ t', cv r s ≠ ((1 + q : ℝ) : ℂ)) : False := by
  have hp := Real.pi_gt_three
  have hA := h.gen
  have hq := hB.foot
  have hcv : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _
  obtain ⟨u, hu, hne⟩ := moves hA htt q ht
  -- the first return after `u`
  set E : Set ℝ≥0 := {s | u ≤ s ∧ cv r s = q} with hE
  have hEc : IsClosed E := isClosed_Ici.inter (isClosed_eq hcv continuous_const)
  have hEn : t' ∈ E := ⟨hu.2.le, ht'⟩
  obtain ⟨σ, hσE, hσm, hσt⟩ : ∃ σ ∈ E, (∀ s ∈ Ico u σ, cv r s ≠ q) ∧ σ ≤ t' :=
    ⟨sInf E, hEc.csInf_mem ⟨t', hEn⟩ (OrderBot.bddBelow E), fun s hs e => notMem_of_lt_csInf hs.2 (OrderBot.bddBelow E) ⟨hs.1, e⟩, csInf_le (OrderBot.bddBelow E) hEn⟩
  have huσ : u < σ := lt_of_le_of_ne hσE.1 fun e => hne (by rw [e]; exact hσE.2)
  have hσ0 : 0 < σ := bot_le.trans_lt huσ
  have hlft := hL t u σ q hu.1.le huσ ht hσE.2 (fun s _ y' hy' => hB.low hy') hσm
  have hnoσ : ∀ s ≤ σ, cv r s ≠ ((1 + q : ℝ) : ℂ) := fun s hs => hno s (hs.trans hσt)
  obtain ⟨b, hb1, hb2, hbf⟩ := gap_left hA hB hnoσ
  have hval := edge_tip' h hC hb1 hb2 hq.2 hσ0 hbf hσE.2
  obtain ⟨L, hL1, hL2, -, -⟩ := edge h hb1 hb2 hq.2.le hbf
  -- a visit just to the left of the driver
  obtain ⟨δ₁, hδ₁, k1⟩ := coverStep_near hA (σ + 1) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨δ₂, hδ₂, k2⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := σ)) 1 one_pos
  set g := r.W σ - (r.W σ - 2 * π + r.oneGap σ) with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨v, hv0, hv1, x, hx, hxe⟩ := hlft (min (min δ₁ δ₂) (min g 1)) (lt_min (lt_min hδ₁ hδ₂) (lt_min hg0 one_pos))
  have a1 := (min_le_left _ _).trans (min_le_left δ₁ δ₂) |>.trans_lt' hv1
  have a2 := (min_le_left _ _).trans (min_le_right δ₁ δ₂) |>.trans_lt' hv1
  have a4 := (min_le_right (min δ₁ δ₂) _).trans (min_le_right g 1) |>.trans_lt' hv1
  have a5 : -g < x := by linarith [hx.1, (min_le_right (min δ₁ δ₂) _).trans (min_le_left g 1)]
  have a6 : -1 < x := by linarith [hx.1, (min_le_right (min δ₁ δ₂) _).trans (min_le_right g 1)]
  have hx0 := hx.2
  rw [show shiftW r.W σ 0 = r.W σ by show r.W (σ + 0) = _; rw [add_zero]] at hxe
  set w := coverStep r.W σ (σ + v) (r.W (σ + v)) with hw
  have hwt : N23_1.radialCoverTip (shiftW r.W σ) v = w := by
    have := tip_step (W := r.W) σ (σ + v) le_self_add
    rwa [add_tsub_cancel_left] at this
  have hA' : AllGen (shiftW r.W σ) := N28_1Fin.allGen_shift hA σ
  rw [← radialCoverTip_exp hA'.cont (hA'.gen0 v), hwt, N23_1Fin.cis_eq_exp] at hxe
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq hxe
  have b1 : ‖w - r.W (σ + v)‖ ≤ 1 := k1 σ (σ + v) le_self_add (by rw [← NNReal.coe_le_coe]; push_cast; linarith) (by push_cast; linarith) _ (by simp)
  have b2 : |r.W (σ + v) - r.W σ| < 1 := k2 (x := σ + v) (by rw [NNReal.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg v.coe_nonneg]; exact a2)
  have hn0 : n = 0 := by
    have e1 : ((x + 2 * π * n - (r.W (σ + v) - r.W σ) : ℝ) : ℂ) = w - r.W (σ + v) := by rw [hn]; push_cast; ring
    rw [← e1, Complex.norm_real, Real.norm_eq_abs] at b1
    have b1' := abs_le.1 b1
    have b2' := abs_lt.1 b2
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with h1 | h1
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      nlinarith
  rw [hn0] at hn
  obtain ⟨c, hc1, hc2⟩ := hval (r.W σ + x) (by linarith) (by linarith)
  have h6 : N23_1.radialCoverTip r.W (σ + v) = (c : ℂ) := by
    rw [← hc1, coverTip_step hA (u := σ) (v := σ + v) le_self_add, add_tsub_cancel_left, hwt, hn]; simp
  rw [tip_cv] at h6
  have h7 : cv r (σ + v) = (((c - r.W 0) / (2 * π) : ℝ) : ℂ) := by
    have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    push_cast; rw [eq_div_iff h2p]; linear_combination h6
  have h8 := hB.low h7
  rw [le_div_iff₀ (by linarith)] at h8
  linarith

end IGBlueprint.Lib.N72_7Fin.Kfb
