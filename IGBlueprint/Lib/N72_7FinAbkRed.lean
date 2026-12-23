import IGBlueprint.Lib.N72_7FinAbkAsm
import IGBlueprint.Lib.N72_7FinAbkCht
import IGBlueprint.Lib.N72_7FinAbkAng

/-!
# Node 72.7, `AbsBankN` from `AbkPic`

`cfg_of`: the picture at the angle `α` in the coordinate of `Near`. `absBankN_of_pic : AbkPic → AbsBankN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Lap (dn)
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_kE kE kE_cont kE_maps kE_inj sE sE_eq)
open IGBlueprint.Lib.N23_1 (radialCoverInv)
open IGBlueprint.Lib.N6_3Nest (cdisk)

namespace Abk

/-- A small point of the half disc comes from a small point of the half-plane. -/
theorem kE_small {ξ : ℂ} (h0 : 0 ≤ ξ.im) (h : ‖ξ‖ < 1 / 16) : kE ξ = pt (ξ / (1 + ξ ^ 2)) ∧ kE ξ ∈ nb := by
  have hI : ξ ≠ Complex.I := fun e => by rw [e, Complex.norm_I] at h; norm_num at h
  have h1 : kE ξ = pt (ξ / (1 + ξ ^ 2)) := by unfold kE; rw [ite_eq_right hI, sE_eq]
  refine ⟨h1, ⟨_, ?_, h1.symm⟩, kE_maps ⟨h0, by linarith⟩⟩
  have h2 : 1 / 2 ≤ ‖1 + ξ ^ 2‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (-ξ ^ 2)
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h3
    nlinarith [norm_nonneg ξ]
  rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (by linarith)]
  linarith

theorem cfg_of {p : ConeProfile} {x : DiskPair} {P : Sph} {t : ℝ} {v : ℚ≥0} {α ε₀ z₀ : ℝ} {y ρ : ℚ} {s : ℝ≥0} {l r : ℝ} {C : Curve} {O : Set Sph}
    (hA : Ang p x P v α) (hρ1 : (ρ : ℝ) < 1) (hN : Near p x v y ρ (nf x.1.W v y ρ)) (hB : Beyond p x v y ρ) (hW : x.1.W v < y) (hy : α < y) (hy' : (y : ℝ) < α + ρ / 32)
    (hε : 2 * (ρ : ℝ) ≤ ε₀) (hz : z₀ ∈ Ioo (α + ε₀) (x.1.W v + 2 * π)) (h : Pkt p x t v α ε₀ z₀ (ρ / 32) y s l r C O) :
    Cfg p x P t v y ρ (nf x.1.W v y ρ) s l r (C.map fun z => kE ((value z - y) / ρ)) O := by
  have hρ : (0 : ℝ) < ρ := hN.pos
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hyc : ((y : ℝ) : ℂ) = (y : ℂ) := by push_cast; rfl
  have hrc : ((ρ : ℝ) : ℂ) = (ρ : ℂ) := by push_cast; rfl
  -- the points of the half disc
  have key : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ - α‖ < ρ / 32 → 0 ≤ ((ζ - y) / ρ).im ∧ ‖(ζ - y) / ρ‖ < 1 / 16 ∧ (y : ℂ) + ρ * ((ζ - y) / ρ) = ζ := fun ζ h1 h2 => by
    refine ⟨?_, ?_, by field_simp; ring⟩
    · rw [← hyc, ← hrc, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]; positivity
    · rw [← hyc, ← hrc, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
      have h3 : ‖ζ - (y : ℝ)‖ ≤ ‖ζ - α‖ + |α - y| := by
        rw [show ζ - ((y : ℝ) : ℂ) = (ζ - α) + ((α - y : ℝ) : ℂ) by push_cast; ring]
        exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
      have h4 : |α - y| < ρ / 32 := by rw [abs_lt]; constructor <;> linarith
      linarith
  set g : SphereMap := fun z => kE ((value z - y) / ρ) with hg
  have hC : ∀ z ∈ C.trace, ∃ ζ : ℂ, z = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ - α‖ < ρ / 32 := fun z hz => by
    obtain ⟨ζ, h1, e⟩ := h.sub hz; exact ⟨ζ, e.symm, h1.1, h1.2⟩
  have hgm : ∀ z ∈ C.trace, (value z - y) / ρ ∈ cdisk 1 := fun z hz => by
    obtain ⟨ζ, rfl, h1, h2⟩ := hC z hz
    obtain ⟨k1, k2, -⟩ := key ζ h1 h2
    exact ⟨k1, by show ‖(ζ - y) / ρ‖ ≤ 1; linarith⟩
  have hvc : ContinuousOn value C.trace := fun z hz => by
    obtain ⟨ζ, rfl, -, -⟩ := hC z hz
    exact (N64_7Fin.cont_value (OnePoint.coe_ne_infty ζ)).continuousWithinAt
  have hgc : ContinuousOn g C.trace := kE_cont.comp ((hvc.sub continuousOn_const).div_const _) hgm
  have hgi : InjOn g C.trace := fun a ha b hb e => by
    have h1 := kE_inj (hgm a ha) (hgm b hb) e
    obtain ⟨ζ, rfl, -, -⟩ := hC a ha
    obtain ⟨ξ, rfl, -, -⟩ := hC b hb
    have h2 : ζ - y = ξ - y := (div_left_inj' hρc).1 h1
    rw [sub_left_inj.1 h2]
  have hgh : MapsTo g C.trace (closure half) := fun z hz => kE_maps (hgm z hz)
  have hgE : ∀ z ∈ C.trace, (y : ℂ) + ρ * mE (g z) = value z := fun z hz => by
    obtain ⟨ζ, rfl, h1, h2⟩ := hC z hz
    rw [hg]; show (y : ℂ) + ρ * mE (kE ((ζ - y) / ρ)) = ζ
    rw [mE_kE (show (ζ - y) / ρ ∈ cdisk 1 from hgm _ hz)]; exact (key ζ h1 h2).2.2
  have hK : IsCompact C.trace := isCompact_Icc.image (N17_2Window.continuous_run C)
  obtain ⟨θ, hθ⟩ := N47_2Fin.exists_seen hgc hgi
  have hdkc : ContinuousOn (dk y ρ) (closure half) := by
    refine OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul ?_))))
    exact N72_5Fin.mE_cont
  have hdk : (C.map g).map (dk y ρ) = C.map ex := by
    rw [N17_2Chart.map_map hK cl_cpt Subset.rfl hgc hgh hdkc]
    refine N1_2.ofFun_congr fun u hu => ?_
    show pt (Complex.exp (Complex.I * (((y : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE (g (C.run u))))) = _
    rw [hyc, hrc, hgE _ ⟨u, hu, rfl⟩]; rfl
  have hnf : (C.map g).map (nf x.1.W v y ρ) = (banks p x .left).part l r := by
    rw [N17_2Chart.map_map hK cl_cpt Subset.rfl hgc hgh hN.chart.1.2, ← h.bank]
    refine N1_2.ofFun_congr fun u hu => ?_
    show dn (radialCoverInv x.1.W v (((y : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE (g (C.run u)))) = _
    rw [hyc, hrc, hgE _ ⟨u, hu, rfl⟩]; rfl
  have hM : ex '' hb α (ρ / 32) ⊆ dk y ρ '' nb := by
    rintro _ ⟨_, ⟨ζ, ⟨h1, h2⟩, rfl⟩, rfl⟩
    obtain ⟨k1, k2, k3⟩ := key ζ h1 h2
    refine ⟨_, (kE_small k1 k2).2, ?_⟩
    show pt (Complex.exp (Complex.I * (((y : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE (kE ((ζ - y) / ρ))))) = pt (Complex.exp (Complex.I * ζ))
    rw [mE_kE ⟨k1, by linarith⟩, hyc, hrc, k3]
  refine ⟨hA.lt, by exact_mod_cast hρ1, hN, hB, hW, ?_, ⟨h.before_cut, z₀, ?_, ?_⟩, h.before, h.after, hθ.simple.2 h.simple, ?_, hnf, ?_⟩
  · -- the landing
    have h1 : ‖(α : ℂ) - α‖ < ρ / 32 := by rw [sub_self, norm_zero]; positivity
    obtain ⟨-, k2, k3⟩ := key α (by simp) h1
    set b : ℝ := (α - y) / ρ with hb
    have hbc : ((α : ℂ) - y) / ρ = (b : ℂ) := by rw [hb]; push_cast; rfl
    rw [hbc] at k2 k3
    have hb0 : b < 0 := div_neg_of_neg_of_pos (by linarith) hρ
    have hb1 : -(1 / 16) < b := by rw [Complex.norm_real, Real.norm_eq_abs] at k2; exact (abs_lt.1 k2).1
    have h2 : kE b = realPt (b / (1 + b ^ 2)) := by rw [(kE_small (by simp) k2).1]; unfold realPt; push_cast; rfl
    have h3 : mE (realPt (b / (1 + b ^ 2))) = b := by rw [← h2]; exact mE_kE ⟨by simp, by linarith⟩
    refine ⟨b / (1 + b ^ 2), ⟨?_, div_neg_of_neg_of_pos hb0 (by positivity)⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · unfold nf; rw [h3, hyc, hrc, k3]; exact hA.lap
    · rw [h3, hyc, hrc, k3, hA.tip]; unfold cis; rw [mul_comm]
  · exact ⟨by linarith [hz.1], hz.2⟩
  · refine ⟨closure_mono (connectedComponentIn_mono _ (sdiff_subset_sdiff_right ?_)) h.free.1, h.free.2⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨((y : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE z, ⟨?_, ?_⟩, rfl⟩
    · rw [arg_im]; exact mul_nonneg hρ.le (mE_mem hz).1
    · rw [show ((y : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE z - α = ((y - α : ℝ) : ℂ) + ((ρ : ℝ) : ℂ) * mE z by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (by linarith)]
      have := mul_le_of_le_one_right hρ.le (mE_mem hz).2
      linarith
  · rw [hθ.trace]; exact hgh.image_subset
  · rw [hdk]
    exact ⟨h.pic.off, h.pic.full, h.pic.back, h.pic.left, h.pic.dense, h.pic.pocket.trans hM, h.pic.late.trans hM⟩

end Abk

/-- **`AbkCfg` from the picture at the angle.** -/
theorem abkCfg_of (h : AbkPic) : AbkCfg := by
  intro p hp hc S hS
  filter_upwards [h p hp hc S hS, Abk.ang hp hc S, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x h1 h2 h3 hf hsh d hd t ht e v₀ hv₀
  obtain ⟨v₁, hv₁, h4⟩ := h1 hf hsh d hd t ht e
  obtain ⟨v, α, k1, hA⟩ := h2 hf d hd (max v₀ v₁) (max_lt hv₀ hv₁)
  obtain ⟨ε₀, hε₀, z₀, hz₀, h5⟩ := h4 v α ((le_max_right _ _).trans_lt k1) hA
  obtain ⟨δ, hδ, h6⟩ := Abk.near_ex (h3 hf).sound.gen hA
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (ε₀ / 2) from lt_min hδ (by linarith))
  obtain ⟨y₁, hy₁, h7⟩ := h5 (ρ / 32) (by positivity)
  obtain ⟨y, hy0, hy1⟩ := exists_rat_btwn (show α < min y₁ (α + min δ (ρ / 32)) from lt_min hy₁ (by have := lt_min hδ (show (0 : ℝ) < ρ / 32 by positivity); linarith))
  have hy2 := hy1.trans_le (min_le_right _ _)
  obtain ⟨s, l, r, C, O, h8⟩ := h7 y hy0 (hy1.trans_le (min_le_left _ _))
  obtain ⟨m1, m2, m3, m4⟩ := h6 y ρ hρ0 (hρ1.trans_le (min_le_left _ _)) (by
    rw [abs_of_pos (by linarith)]; linarith [min_le_left δ ((ρ : ℝ) / 32)])
  exact ⟨v, y, ρ, _, s, l, r, _, O, (le_max_left _ _).trans_lt k1, Abk.cfg_of hA m1 m2 m3 m4 hy0 (by linarith [min_le_right δ ((ρ : ℝ) / 32)])
    (by linarith [hρ1.trans_le (min_le_right δ (ε₀ / 2))]) hz₀ h8⟩

/-- **`AbsBankN` from the picture at the angle.** -/
theorem absBankN_of_pic (h : AbkPic) : AbsBankN := absBankN_of (abkCfg_of h)

end IGBlueprint.Lib.N72_7Fin
