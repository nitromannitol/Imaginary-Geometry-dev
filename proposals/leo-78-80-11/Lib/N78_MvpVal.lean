import IGBlueprint.Lib.N78_KmvCnd
import IGBlueprint.Lib.N78_MvpAng
import IGBlueprint.Lib.N78_MvaTxt

/-!
# Node 78.1, `PathSidesStep`: the value of the mean at a hidden point

`core_val`: `D` is a component which is alive at the time `T`. Where the map at the time `T` sends points of `D` close to a point `y` of the right (left) side
of the tip, the limit mean (a limit along some times which tend to the closing time), corrected by the argument at the time `T`, tends to `λ` (`-λ`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Kmv (drv)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open QuantumZipper.RS (shiftDrive)

variable {k : ℝ} {w : Word} {a : Stage}

theorem left_mark (hF : Facts w a) (ho : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (i : Fin w.left.length) :
    a.toDrive.left w i t - a.W t ≤ bL (drv a) t := by
  have h1 := N42_1Fin.left_img hF.frozen.1 hF.trans ht i
  have h2 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (N78_Kmv.cont_drv hF).neg t.coe_nonneg (neg_nonneg.2 (ho.2.1 i))
  have h3 : drv a t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  rw [h1]
  unfold bL
  rw [h3]
  exact sub_le_sub_right (neg_le_neg h2) _

theorem right_mark (hF : Facts w a) (ho : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (j : Fin w.right.length) :
    bR (drv a) t ≤ a.toDrive.right w j t - a.W t := by
  have h1 := N42_1Fin.right_img hF.frozen.1 hF.zero hF.trans ht j
  have h2 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (N78_Kmv.cont_drv hF) t.coe_nonneg (ho.2.2.2 j)
  have h3 : drv a t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  rw [h1]
  unfold bR
  rw [h3]
  exact sub_le_sub_right h2 _

/-- The constant of the estimate. -/
def Cw (k : ℝ) (w : Word) : ℝ := 1 / Real.sqrt k * (2 + ∑ i, |w.ρL i| + ∑ i, |w.ρR i|)

theorem Cw_nonneg : 0 ≤ Cw k w := by
  unfold Cw
  have h1 : 0 ≤ ∑ i, |w.ρL i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i, |w.ρR i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

theorem harm_near {s ε : ℝ} {f l : ℂ} {p q : ℝ} (h : Seen s ε f l p q) {vL : Fin w.left.length → ℝ} {vR : Fin w.right.length → ℝ}
    (hL : ∀ i, vL i ≤ p) (hR : ∀ i, q ≤ vR i) :
    |InteractingSLE.Ito.meanHarmonic k w.ρL w.ρR vL vR f - lam k * (1 - 2 * s / π)| ≤ Cw k w * ε := by
  have hpi := Real.pi_pos
  have e : InteractingSLE.Ito.meanHarmonic k w.ρL w.ρR vL vR f - lam k * (1 - 2 * s / π) =
      1 / Real.sqrt k * (-(2 * (f.arg - s)) - ∑ i, w.ρL i * (f - vL i).arg - ∑ i, w.ρR i * ((f - vR i).arg - π)) := by
    have e1 : ∑ i, w.ρR i * ((f - vR i).arg - π) = ∑ i, w.ρR i * (f - vR i).arg - (∑ i, w.ρR i) * π := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    unfold InteractingSLE.Ito.meanHarmonic
    rw [N7_3Fin.lam_eq]
    have e2 : π / Real.sqrt k * (1 - 2 * s / π) = 1 / Real.sqrt k * (π - 2 * s) := by field_simp
    rw [e2]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt k), Cw, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b1 : |∑ i, w.ρL i * (f - vL i).arg| ≤ (∑ i, |w.ρL i|) * ε := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.left _ (hL i)) (abs_nonneg _)
  have b2 : |∑ i, w.ρR i * ((f - vR i).arg - π)| ≤ (∑ i, |w.ρR i|) * ε := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.right _ (hR i)) (abs_nonneg _)
  have b0 := abs_le.1 h.tip
  have b1' := abs_le.1 b1
  have b2' := abs_le.1 b2
  rw [abs_le]
  constructor <;> nlinarith

/-- The mean at a later time, from the angles. -/
theorem mean_near (hF : Facts w a) (ho : w.ordered) {T r : ℝ≥0} (ht : ((T + r : ℝ≥0) : ℝ≥0∞) < a.life) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull (drv a) (T + r : ℝ)) {s ε : ℝ} {p q : ℝ} (hp : bL (drv a) (T + r : ℝ) ≤ p) (hq : q ≤ bR (drv a) (T + r : ℝ))
    (h : Seen s ε (fwdMap (shiftDrive (drv a) T) r (fwdMap (drv a) T z)) (logDerivFwd (shiftDrive (drv a) T) r (fwdMap (drv a) T z)) p q) :
    |N4_5W.stageMean k w a (T + r) z - (lam k * (1 - 2 * s / π) - chi k * (logDerivFwd (drv a) T z).im)| ≤ (Cw k w + |chi k|) * ε := by
  have hW := N78_Kmv.cont_drv hF
  have hW0 : drv a 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hF.zero
  have hc : ((T + r : ℝ≥0) : ℝ) = T + r := NNReal.coe_add _ _
  have h1 := (InteractingSLE.fwdMap_add_shift hW hW0 T.coe_nonneg r.coe_nonneg hz).2
  have h2 := InteractingSLE.Sec5.Markov.logDerivFwd_add hW T.coe_nonneg r.coe_nonneg hz
  have hz' : z ∈ QuantumZipper.H \ fwdHull (drv a) ((T + r : ℝ≥0) : ℝ) := by rwa [hc]
  have hbL0 : ∀ t : ℝ, 0 ≤ t → bL (drv a) t ≤ 0 := fun t ht => N11_1Rep.bm_nonpos hW ht
  have hbR0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ bR (drv a) t := fun t ht => N11_1Rep.bp_nonneg hW ht
  have h3 : N4_5W.stageMean k w a (T + r) z = InteractingSLE.Ito.meanHarmonic k w.ρL w.ρR (fun i => a.toDrive.left w i (T + r) - a.W (T + r))
      (fun i => a.toDrive.right w i (T + r) - a.W (T + r)) (fwdMap (drv a) ((T + r : ℝ≥0) : ℝ) z) - QuantumZipper.chiC k * (logDerivFwd (drv a) ((T + r : ℝ≥0) : ℝ) z).im :=
    InteractingSLE.Ito.couplingMean_eq_meanHarmonic (fun i => (left_mark hF ho ht i).trans (hbL0 _ (NNReal.coe_nonneg _)))
      (fun i => (hbR0 _ (NNReal.coe_nonneg _)).trans (right_mark hF ho ht i)) (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () (T + r))
      (QuantumZipper.FwdHolo.mapsTo_fwdMap hW (NNReal.coe_nonneg _) hz')
  rw [h3, hc, ← h1, h2]
  have h4 := harm_near (k := k) h (fun i => (left_mark hF ho ht i).trans (by rw [hc]; exact hp)) fun i => le_trans (by rw [hc]; exact hq) (right_mark hF ho ht i)
  have h5 : |chi k * (logDerivFwd (shiftDrive (drv a) T) r (fwdMap (drv a) T z)).im| ≤ |chi k| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.lift (abs_nonneg _)
  have h6 : QuantumZipper.chiC k = chi k := rfl
  have h7 : logDerivFwd (fun u => drv a (T + u) - drv a T) r (fwdMap (drv a) T z) = logDerivFwd (shiftDrive (drv a) T) r (fwdMap (drv a) T z) := rfl
  rw [h6, h7, Complex.add_im]
  have h4' := abs_le.1 h4
  have h5' := abs_le.1 h5
  rw [abs_le]
  constructor <;> nlinarith

/-- The hidden point `y` and the side (`s = 0` right, `s = π` left). -/
def OnSide (W : ℝ → ℝ) (T y s : ℝ) : Prop := (s = 0 ∧ 0 < y ∧ y < bR W T) ∨ (s = π ∧ y < 0 ∧ bL W T < y)

/-- **The value of the limit mean at a hidden point.** -/
theorem core_val (hF : Facts w a) (ho : w.ordered) {G : ℂ → ℝ}
    (hG : ∀ z ∈ offTr a.path, ∃ l : Filter ℝ≥0, l.NeBot ∧ l ≤ toClose a z ∧ Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) l (𝓝 (G z)))
    {φ : ℂ → ℂ} (hφ : ∀ u ∈ H, φ u ∈ offTr a.path) (hc : IsPreconnected (φ '' H)) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < a.life)
    (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {x y s : ℝ}
    (hμ : Tendsto (fun u => fwdMap (drv a) T (φ u)) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)))
    (hsurj : ∃ δ > 0, ball (y : ℂ) δ ∩ H ⊆ (fun u => fwdMap (drv a) T (φ u)) '' H) (hs : OnSide (drv a) T y s) :
    Tendsto (fun u => G (φ u) + chi k * (logDerivFwd (drv a) T (φ u)).im) (𝓝[H] (x : ℂ)) (𝓝 (lam k * (1 - 2 * s / π))) := by
  have hW := N78_Kmv.cont_drv hF
  have hW0 : drv a 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hF.zero
  obtain ⟨δ, hδ, hsub⟩ := hsurj
  have hy0 : 0 < |y| := abs_pos.2 (by rcases hs with ⟨-, h, -⟩ | ⟨-, h, -⟩; exacts [h.ne', h.ne])
  set ρ := min δ |y| with hρd
  have hρ : 0 < ρ := lt_min hδ hy0
  have h00 : (0 : ℂ) ∉ ball (y : ℂ) ρ := fun h => by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
    exact absurd h (not_lt.2 (min_le_right _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < Cw k w + |chi k| + 1 := by have := Cw_nonneg (k := k) (w := w); positivity
  set ε' := ε / 2 / (Cw k w + |chi k| + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have key : ∀ᶠ v in 𝓝[H] (y : ℂ), ∀ r, 0 ≤ r → Disjoint (ball (y : ℂ) ρ) (fwdHull (shiftDrive (drv a) T) r) → ∃ p q,
      bL (drv a) (T + r) ≤ p ∧ q ≤ bR (drv a) (T + r) ∧ Seen s ε' (fwdMap (shiftDrive (drv a) T) r v) (logDerivFwd (shiftDrive (drv a) T) r v) p q := by
    rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · filter_upwards [hid_right hW T.coe_nonneg h1 h2 hρ h00 hε'0] with v hv r hr hd
      exact ⟨_, _, N11_1Rep.bm_nonpos hW (add_nonneg T.coe_nonneg hr), le_rfl, hv r hr hd⟩
    · filter_upwards [hid_left hW T.coe_nonneg h1 h2 hρ h00 hε'0] with v hv r hr hd
      exact ⟨_, _, le_rfl, N11_1Rep.bp_nonneg hW (add_nonneg T.coe_nonneg hr), hv r hr hd⟩
  filter_upwards [hμ.eventually key, self_mem_nhdsWithin] with u hu huH
  have hz := hφ u huH
  have hzH : φ u ∈ QuantumZipper.H := hz.1
  have hTc : (T : ℝ≥0∞) < closing a (φ u) := by
    refine lt_min hT (not_le.1 fun h => hal u huH ⟨hzH, ?_⟩)
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨l, hne, hle, hGl⟩ := hG _ hz
  have hfar : ∀ᶠ t in toClose a (φ u), |N4_5W.stageMean k w a t (φ u) - (lam k * (1 - 2 * s / π) - chi k * (logDerivFwd (drv a) T (φ u)).im)| ≤ (Cw k w + |chi k|) * ε' := by
    have h1 : ∀ᶠ t : ℝ≥0 in toClose a (φ u), (T : ℝ≥0∞) < (t : ℝ≥0∞) := tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hTc))
    filter_upwards [h1, N18_1Fin.eventually_lt_close (φ u)] with t h2 h3
    have h2' : T ≤ t := (ENNReal.coe_lt_coe.1 h2).le
    obtain ⟨r, rfl⟩ := exists_add_of_le h2'
    have hdis := N4_5CompactMeanLimit.disjoint_hull hF.gen hc (by rintro _ ⟨v, hv, rfl⟩; exact hφ v hv) (mem_image_of_mem φ huH) h3
    have hout : ∀ v ∈ H, φ v ∈ QuantumZipper.H \ fwdHull (drv a) (T + r : ℝ) := fun v hv =>
      ⟨(hφ v hv).1, fun h => Set.disjoint_left.1 hdis (mem_image_of_mem φ hv) (by rw [NNReal.coe_add]; exact h)⟩
    have hd : Disjoint (ball (y : ℂ) ρ) (fwdHull (shiftDrive (drv a) T) r) := by
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨u', hu', rfl⟩ := hsub ⟨ball_subset_ball (min_le_left _ _) hv, hv'.1⟩
      exact (InteractingSLE.fwdMap_add_shift hW hW0 T.coe_nonneg r.coe_nonneg (hout u' hu')).1.2 hv'
    obtain ⟨p, q, hp, hq, hS⟩ := hu r r.coe_nonneg hd
    exact mean_near hF ho (h3.trans_le (min_le_left _ _)) (hout u huH) hp hq hS
  have h4 := le_of_tendsto ((hGl.sub_const _).abs) (hle hfar)
  rw [Real.dist_eq, show G (φ u) + chi k * (logDerivFwd (drv a) T (φ u)).im - lam k * (1 - 2 * s / π) =
    G (φ u) - (lam k * (1 - 2 * s / π) - chi k * (logDerivFwd (drv a) T (φ u)).im) by ring]
  refine h4.trans_lt ?_
  have h5 : (Cw k w + |chi k| + 1) * ε' = ε / 2 := by rw [hε']; field_simp
  nlinarith

end IGBlueprint.Lib.N78_Mvp
