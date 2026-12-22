import IGBlueprint.Lib.N18_1FinMea
import IGBlueprint.Lib.N18_1FinStepB
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Sec7.Lemma71BLocal

/-!
# Node 18.1: the mean near the closing time, with simple approximations

`Setup`: a good critical stage, a point swallowed at the time `T`, simple stages converging to it in the Fréchet
distance, and pockets of these stages which contain the point. `near_left`, `near_right`: near the point and
before `T` the mean is close to `∓λ - χ L_q`, and `-L_q` is close to the argument of the pocket charts.
-/

set_option autoImplicit false
noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H fwdHull fwdMap logDerivFwd)
open InteractingSLE.MartChar.RealFlow (rightImg)

theorem rightImg_eq {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) :
    rightImg W 0 q = W q + rEnd W q := by
  have h := InteractingSLE.Certify2426.add_sInf_rightSet_eq_rightImg (w := fun r : ℝ≥0 => W r) (by fun_prop) (by simpa using hW0)
    le_rfl ⟨q, hq⟩
  have hag : EqOn (fun s : ℝ => W (s.toNNReal : ℝ)) W (Icc 0 q) := fun s hs => by
    show W _ = W s
    rw [Real.coe_toNNReal s hs.1]
  have h2 : rightImg (fun s : ℝ => W (s.toNNReal : ℝ)) 0 q = rightImg W 0 q :=
    InteractingSLE.Sec7.Lemma71B.rightImg_congr hW hq hag 0
  have h3 : W q + _ = rightImg (fun s : ℝ => W (s.toNNReal : ℝ)) 0 q := h
  rw [← h2, ← h3]
  congr 1
  unfold rEnd
  congr 1
  ext c
  refine exists_congr fun y => and_congr Iff.rfl (and_congr ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩ ?_)
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag
  · exact QuantumZipper.B5.isForwardSol_of_eqOn hu hag.symm
  · have e : fwdMap (fun s : ℝ => W (s.toNNReal : ℝ)) q y = fwdMap W q y :=
      InteractingSLE.fwdMap_eq_of_eqOn hq hag
    rw [← e]; rfl

/-- The left end depends continuously on the driver. -/
theorem lEnd_near (hM : MarkNear) {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W')
    (hW0' : W' 0 = 0) {q δ : ℝ} (hq : 0 ≤ q) (h : ∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ δ) :
    |lEnd W q - lEnd W' q| ≤ 2 * δ := by
  have h1 := hM (-W) (-W') hW.neg (by simp [hW0]) hW'.neg (by simp [hW0']) q δ hq fun t ht => by
    have := h t ht
    rw [abs_sub_comm] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    show -W t - -W' t = _; ring
  rw [rightImg_eq hW.neg (by simp [hW0]) hq, rightImg_eq hW'.neg (by simp [hW0']) hq, rEnd_refl W hq,
    rEnd_refl W' hq] at h1
  have h2 := h q ⟨hq, le_rfl⟩
  have e : lEnd W q - lEnd W' q = -(((-W) q + -lEnd W q) - ((-W') q + -lEnd W' q)) - (W q - W' q) := by
    show _ = -((-W q + -lEnd W q) - (-W' q + -lEnd W' q)) - (W q - W' q); ring
  rw [e]
  calc _ ≤ |-(((-W) q + -lEnd W q) - ((-W') q + -lEnd W' q))| + |W q - W' q| := abs_sub _ _
    _ ≤ δ + δ := by rw [abs_neg]; exact add_le_add h1 h2
    _ = _ := by ring

/-- The scene. -/
structure Setup (K : ℝ) (a : Stage) (z : ℂ) (T : ℝ) (b : ℕ → Stage) (p : ℕ → Pocket) (ζ : ℕ → ℂ) (s : Side) :
    Prop where
  fine : Fine (cw K) a
  good : a ∈ GoodSt
  pkt : Pkt a.toDrive.realDriver (rtr a) T z
  miss : ∀ q : NNRat, ∀ᵐ x : ℝ, x ∈ Ioo (lEnd a.toDrive.realDriver q) (rEnd a.toDrive.realDriver q) →
    ∀ u, 0 ≤ u → tail a.toDrive.realDriver q u ≠ x
  bgood : ∀ n, b n ∈ GoodSt
  inj : ∀ n, Function.Injective (b n).η
  pos : ∀ n t, 0 < t → 0 < ((b n).η t).im
  fd : Tendsto (fun n => (b n).path.fd a.path) atTop (𝓝 0)
  pocket : ∀ n, (p n).ofChord (b n).path
  side : ∀ n, (p n).side = s
  mem : ∀ n, ζ n ∈ H
  coord : ∀ n, localCoord (p n).chart (ζ n) = z

namespace Setup

variable {K : ℝ} {a : Stage} {z : ℂ} {T : ℝ} {b : ℕ → Stage} {p : ℕ → Pocket} {ζ : ℕ → ℂ}

theorem appr {s : Side} (S : Setup K a z T b p ζ s) : Appr a.toDrive.realDriver (rtr a)
    (fun n => (b n).toDrive.realDriver) (fun n => rtr (b n)) := appr_of_fd S.good S.bgood S.inj S.pos S.fd

theorem ends_tendsto {s : Side} (S : Setup K a z T b p ζ s) (hM : MarkNear) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n => lEnd (b n).toDrive.realDriver q) atTop (𝓝 (lEnd a.toDrive.realDriver q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [S.appr.close hq (show 0 < ε / 4 by positivity)] with n hn
  rw [dist_comm, Real.dist_eq]
  have := lEnd_near hM (StrongMarkov.continuous_realDriver S.good) (StrongMarkov.realDriver_zero S.good)
    (StrongMarkov.continuous_realDriver (S.bgood n)) (StrongMarkov.realDriver_zero (S.bgood n)) hq hn
  linarith

/-- **The left case.** -/
theorem near_left (S : Setup K a z T b p ζ .left) (hA : ArcLeft) (hM : MarkNear) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, 0 ≤ q ∧ q < T ∧ ∃ r₀, 0 < r₀ ∧
      (∀ t, q ≤ t → t < T → ∀ y, dist y z < r₀ →
        |N4_5W.stageMean K (cw K) a t.toNNReal y -
          (-lam K - chi K * (logDerivFwd a.toDrive.realDriver q y).im)| ≤ (cst K + |chi K|) * ε) ∧
      ∀ᶠ n in atTop, |(p n).arg (ζ n) + (logDerivFwd a.toDrive.realDriver q z).im| ≤ 2 * ε ∧
        (ζ n).arg ≤ 2 * ε := by
  have hA' := fun n => hA (b n) (S.bgood n) (S.inj n) (S.pos n) (p n) (S.pocket n) (S.side n) (ζ n) (S.mem n)
  simp only [S.coord] at hA'
  obtain ⟨q, hq0, hqT, r₀, hr₀, hb, hl, hev⟩ := S.appr.close_lim S.pkt (fun n => (hA' n).2.1) S.miss hε
  refine ⟨q, hq0, hqT, r₀, hr₀, fun t ht htT y hy => ?_, ?_⟩
  · have ht0 := hq0.trans ht
    obtain ⟨h1, h2, h3⟩ := hl t ht htT y hy
    have hyt := S.pkt.out_hull ht0 htT (hb y hy)
    have et : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
    have h4 := mean_near_left S.fine (t := t.toNNReal) (z := y) (ε := ε) (by rwa [et]) (by rwa [et]) (by rwa [et])
    rw [et] at h4
    refine (abs_sub_le _ _ _).trans ((add_le_add h4 ?_).trans_eq (add_mul _ _ _).symm)
    rw [show -lam K - chi K * (logDerivFwd a.toDrive.realDriver t y).im -
        (-lam K - chi K * (logDerivFwd a.toDrive.realDriver q y).im) =
        -(chi K * ((logDerivFwd a.toDrive.realDriver t y).im - (logDerivFwd a.toDrive.realDriver q y).im)) by ring,
      abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · have hzq := S.pkt.out_hull hq0 hqT S.pkt.self
    have hw := sub_mem_H (QuantumZipper.FwdHolo.mapsTo_fwdMap S.pkt.hW hq0 hzq) (lEnd a.toDrive.realDriver q)
    have h1 : Tendsto (fun n => (fwdMap (b n).toDrive.realDriver q z - lEnd (b n).toDrive.realDriver q).arg) atTop
        (𝓝 (fwdMap a.toDrive.realDriver q z - lEnd a.toDrive.realDriver q).arg) :=
      (continuousAt_arg (Or.inr (ne_of_gt hw))).tendsto.comp ((S.appr.map_tendsto S.pkt.hW hq0 hzq).sub
        ((continuous_ofReal.tendsto _).comp (S.ends_tendsto hM hq0)))
    have h2 := (hl q le_rfl hqT z (by rwa [dist_self])).2.2
    filter_upwards [hev, h1.eventually (gt_mem_nhds (show _ < 2 * ε by linarith))] with n hn hn'
    refine ⟨?_, ((hA' n).2.2.2 q hq0).trans hn'.le⟩
    have h3 : Tendsto (fun t => |(logDerivFwd (b n).toDrive.realDriver t z).im -
        (logDerivFwd a.toDrive.realDriver q z).im|) atTop
        (𝓝 |-(p n).arg (ζ n) - (logDerivFwd a.toDrive.realDriver q z).im|) :=
      ((hA' n).2.2.1.sub_const _).abs
    have h4 := le_of_tendsto h3 ((eventually_ge_atTop q).mono fun t ht => hn t ht)
    rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at h4

/-- **The right case.** -/
theorem near_right (S : Setup K a z T b p ζ .right) (hA : ArcRight) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, 0 ≤ q ∧ q < T ∧ ∃ r₀, 0 < r₀ ∧
      (∀ t, q ≤ t → t < T → ∀ y, dist y z < r₀ →
        |N4_5W.stageMean K (cw K) a t.toNNReal y -
          (lam K - chi K * (logDerivFwd a.toDrive.realDriver q y).im)| ≤ (cst K + |chi K|) * ε) ∧
      ∀ᶠ n in atTop, |(p n).arg (ζ n) + (logDerivFwd a.toDrive.realDriver q z).im| ≤ 2 * ε := by
  have hA' := fun n => hA (b n) (S.bgood n) (S.inj n) (S.pos n) (p n) (S.pocket n) (S.side n) (ζ n) (S.mem n)
  simp only [S.coord] at hA'
  obtain ⟨q, hq0, hqT, r₀, hr₀, hb, hl, hev⟩ := S.appr.close_lim_right S.pkt (fun n => (hA' n).1)
    (fun n => (hA' n).2.1) S.miss hε
  refine ⟨q, hq0, hqT, r₀, hr₀, fun t ht htT y hy => ?_, ?_⟩
  · have ht0 := hq0.trans ht
    obtain ⟨h1, h2, h3⟩ := hl t ht htT y hy
    have hyt := hb y hy t ht0 htT
    have et : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
    have h4 := mean_near_right S.fine (t := t.toNNReal) (z := y) (ε := ε) (by rwa [et]) (by rwa [et]) (by rwa [et])
    rw [et] at h4
    refine (abs_sub_le _ _ _).trans ((add_le_add h4 ?_).trans_eq (add_mul _ _ _).symm)
    rw [show lam K - chi K * (logDerivFwd a.toDrive.realDriver t y).im -
        (lam K - chi K * (logDerivFwd a.toDrive.realDriver q y).im) =
        -(chi K * ((logDerivFwd a.toDrive.realDriver t y).im - (logDerivFwd a.toDrive.realDriver q y).im)) by ring,
      abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · filter_upwards [hev] with n hn
    have h3 : Tendsto (fun t => |(logDerivFwd (b n).toDrive.realDriver t z).im -
        (logDerivFwd a.toDrive.realDriver q z).im|) atTop
        (𝓝 |-(p n).arg (ζ n) - (logDerivFwd a.toDrive.realDriver q z).im|) :=
      ((hA' n).2.2.sub_const _).abs
    have h4 := le_of_tendsto h3 ((eventually_ge_atTop q).mono fun t ht => hn t ht)
    rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at h4

end Setup

end IGBlueprint.Lib.N18_1Fin
