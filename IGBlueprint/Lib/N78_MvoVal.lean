import IGBlueprint.Lib.N78_MvpCvg
import IGBlueprint.Lib.N78_MvpTip

/-!
# Node 78.1, `TipStep`: the values at the two sides of the tip

`b` is the stage `a` stopped at the time `T`. `mean_at`: off the hull of `T` the limit mean of `b` is the mean of `a` at the time `T`.
`tip_val`: in the chart `zipMap a T` its value, corrected by the argument, is `λ` right of the tip and `-λ` left of it, up to the images of `0±`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq)
open IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N78_Mvp
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)
open QuantumZipper.RS (shiftDrive)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0} {G : ℂ → ℝ}

/-- The limit mean of the stopped stage off the hull. -/
theorem mean_at (E : Env k w (RootData.stopped a T) G) (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) (h0 : 0 < T) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ fwdHull (drv a) T) : G z = N4_5W.stageMean k w a T z := by
  have hzo : z ∈ N4_5K.offTr (RootData.stopped a T).path := (trace_stop hF hT).symm.subset (by
    rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
    refine ⟨hz, ?_⟩
    rintro ⟨r, hr, rfl⟩
    exact hzK ((N10_4Fin.hull_fill hF.gen hT).symm.subset ⟨hz, .inl (subset_closure ⟨r, hr, rfl⟩)⟩))
  obtain ⟨l, hne, hle, hl⟩ := E.lim z hzo
  have hlt : (T : ℝ≥0∞) < QuantumZipper.swallowTime (drv a) z := by
    by_contra h
    exact hzK ⟨hz, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 h⟩
  have hcl : closing (RootData.stopped a T) z = T := by rw [closing_stop hF hz, min_eq_left hlt.le]
  have h1 := open_lim (k := k) hF hT h0 hz hzK
  have h2 : toClose (RootData.stopped a T) z = N7_3Fin.before T := by unfold toClose; rw [hcl]
  rw [← h2, stageMean_stop a le_rfl z] at h1
  exact tendsto_nhds_unique hl (h1.mono_left hle)

/-- **The value near the tip.** -/
theorem tip_val (E : Env k w (RootData.stopped a T) G) (hF : Facts w a) (hR : Reg w a) (hT : (T : ℝ≥0∞) < a.life) (h0 : 0 < T) {x s : ℝ}
    (hs : OnSide (drv a) T x s) :
    Tendsto (fun u => G (zipMap a T u) - chi k * zipArg a T u) (𝓝[QH] (x : ℂ)) (𝓝 (lam k * (1 - 2 * s / π))) := by
  have hW := drv_c hR
  have hW0 := drv_z hR
  have hx0 : 0 < |x| := abs_pos.2 (by rcases hs with ⟨-, h, -⟩ | ⟨-, h, -⟩; exacts [h.ne', h.ne])
  have h00 : (0 : ℂ) ∉ ball (x : ℂ) |x| := fun h => by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
    exact lt_irrefl _ h
  have hdis : Disjoint (ball (x : ℂ) |x|) (fwdHull (shiftDrive (drv a) T) 0) := by
    refine Set.disjoint_left.2 fun v _ hv => ?_
    have h1 := QuantumZipper.swallowTime_pos (QuantumZipper.RS.continuous_shiftDrive hW T) hv.1
    have h2 := hv.2
    rw [ENNReal.ofReal_zero] at h2
    exact absurd h1 (not_lt.2 h2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < Cw k w + |chi k| + 1 := by have := Cw_nonneg (k := k) (w := w); positivity
  set ε' := ε / 2 / (Cw k w + |chi k| + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have key : ∀ᶠ v in 𝓝[QH] (x : ℂ), ∃ p q, bL (drv a) (T + (0 : ℝ≥0) : ℝ) ≤ p ∧ q ≤ bR (drv a) (T + (0 : ℝ≥0) : ℝ) ∧
      Seen s ε' (fwdMap (shiftDrive (drv a) T) (0 : ℝ≥0) v) (logDerivFwd (shiftDrive (drv a) T) (0 : ℝ≥0) v) p q := by
    rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · filter_upwards [hid_right hW T.coe_nonneg h1 h2 hx0 h00 hε'0] with v hv
      exact ⟨_, _, N11_1Rep.bm_nonpos hW (add_nonneg T.coe_nonneg le_rfl), le_rfl, hv _ le_rfl hdis⟩
    · filter_upwards [hid_left hW T.coe_nonneg h1 h2 hx0 h00 hε'0] with v hv
      exact ⟨_, _, le_rfl, N11_1Rep.bp_nonneg hW (add_nonneg T.coe_nonneg le_rfl), hv _ le_rfl hdis⟩
  filter_upwards [key, self_mem_nhdsWithin] with u ⟨p, q, hp, hq, hS⟩ hu
  have hz := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 T.coe_nonneg hu
  have e : zipMap a T u = fwdMapInv (drv a) T u := zip_eq hR hT.le hu
  have ea : zipArg a T u = -(logDerivFwd (drv a) T (fwdMapInv (drv a) T u)).im := rfl
  rw [e, ea, mean_at E hF hT h0 hz.1 hz.2]
  rw [← QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 T.coe_nonneg hu] at hS
  have h1 := mean_near (k := k) hF E.ord (T := T) (r := 0) (by rwa [add_zero]) (z := fwdMapInv (drv a) T u) (by
    rw [NNReal.coe_zero, add_zero]; exact hz) hp hq hS
  rw [add_zero] at h1
  rw [Real.dist_eq, show N4_5W.stageMean k w a T (fwdMapInv (drv a) T u) - chi k * -(logDerivFwd (drv a) T (fwdMapInv (drv a) T u)).im - lam k * (1 - 2 * s / π) =
    N4_5W.stageMean k w a T (fwdMapInv (drv a) T u) - (lam k * (1 - 2 * s / π) - chi k * (logDerivFwd (drv a) T (fwdMapInv (drv a) T u)).im) by ring]
  refine h1.trans_lt ?_
  have h5 : (Cw k w + |chi k| + 1) * ε' = ε / 2 := by rw [hε']; field_simp
  nlinarith

end IGBlueprint.Lib.N78_Mvo
