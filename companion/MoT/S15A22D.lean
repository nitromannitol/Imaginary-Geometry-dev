import MoT.S15A22C

/-!
# 15.A22, part D: the change of measure

`tilt`: let `S` be a rule which sees only the path up to itself, bounded, and such that the gap of `x` is at least `δ > 0` up to `S`. For a functional `Φ` which
does not decrease when the path is continued differently after `S`, the mean of `Φ` times the martingale at `S` under the forward law is at most
`x^{-4/k-2r/k}` times the mean of `Φ` under the law with the additional force `-4` at `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1

variable {k r x δ : ℝ}

theorem drv_eq {a : Stage} (h : Continuous a.W) (t : ℝ≥0) : drv a t = a.W t := congrFun (StageLaw.reg_eq h) t

theorem rl_drv {a : Stage} (h : Continuous a.W) : rl (drv a) = a.realDriver := funext fun s => drv_eq h _

theorem measurable_drv : Measurable drv := ContinuousMap.measurable_iff_eval.2 fun t =>
  measurable_pi_iff.1 (StageLaw.measurable_reg (X := fun s (a : Stage) => a.W s) S08I.measurable_W) t

/-- A rule which sees only the path up to itself is at most `t` exactly if it is so for the path stopped at `t`. -/
theorem Loc.le_iff {S : Dr → ℝ≥0} (hS : Loc S) (w : Dr) (t : ℝ≥0) : S w ≤ t ↔ S (stopD w t) ≤ t := by
  have h : ∀ u ≤ t, w u = stopD w t u := fun u hu => by show w u = w (min t u); rw [min_eq_right hu]
  constructor
  · intro h1; rwa [hS w (stopD w t) fun u hu => h u (hu.trans h1)]
  · intro h1; rwa [hS (stopD w t) w fun u hu => (h u (hu.trans h1)).symm]

/-- The forward path never stops. -/
theorem life_top (hr : -2 < r) {X : Drive} {b : ℝ≥0 → ℝ} (hW : Continuous X.W) (hV : ∀ s i, Continuous (X.V s i))
    (hp : IsIntegratedSLEPath k (fw r).xL (fw r).xR (fw r).ρL (fw r).ρR X.W (X.left (fw r)) (X.right (fw r)) b X.life) : X.life = ⊤ := by
  by_contra hne
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = X.life := ⟨_, ENNReal.coe_toNNReal hne⟩
  rcases eq_or_lt_of_le (show 0 ≤ T from bot_le) with h0 | h0
  · refine not_thr_fw hr _ _ _ (hp.isForcePath.threshold_of_eq_zero ?_)
    rw [← hT, ← h0, ENNReal.coe_zero]
  · have hc : ContinuousAt (fun t => (X.W t, fun i => X.left (fw r) i t, fun i => X.right (fw r) i t)) T :=
      hW.continuousAt.prodMk ((continuousAt_pi.2 fun i => (hV _ _).continuousAt).prodMk (continuousAt_pi.2 fun i => (hV _ _).continuousAt))
    exact not_thr_fw hr _ _ _ (hp.isForcePath.threshold_of_tendsto h0 hT (hc.tendsto.mono_left nhdsWithin_le_nhds))

/-- The cut drift of the change of measure. -/
def thD {Ω : Type} (k x δ : ℝ) (D : Ω → Dr) (T : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T ω then 4 / √k * recipCut δ (D ω t - im x (D ω) t) else 0

section Drift

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {D : Ω → Dr} {T : Ω → ℝ≥0}

theorem abs_thD_le (hδ : 0 < δ) (t : ℝ≥0) (ω : Ω) : |thD k x δ D T t ω| ≤ 4 / √k * δ⁻¹ := by
  unfold thD
  have h0 : 0 ≤ 4 / √k := by positivity
  split_ifs
  · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (abs_recipCut_le hδ _) h0
  · rw [abs_zero]; positivity

theorem continuous_core (D : Ω → Dr) (hδ : 0 < δ) (ω : Ω) : Continuous fun t : ℝ≥0 => 4 / √k * recipCut δ (D ω t - im x (D ω) t) :=
  continuous_const.mul ((continuous_recipCut hδ).comp ((D ω).continuous.sub (im x (D ω)).continuous))

theorem prog_thD (hδ : 0 < δ) (hD : ∀ t, Measurable[𝓕 t] fun ω => D ω t) (hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t}) :
    IsStronglyProgressive 𝓕 (thD k x δ D T) := by
  refine isStronglyProgressive_of_rightContinuous (fun t => ?_) fun ω t => ?_
  · have h1 : MeasurableSet[𝓕 t] {ω | t < T ω} := by
      have : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by ext ω; simp
      rw [this]; exact (hT t).compl
    have h2 : Measurable[𝓕 t] fun ω => im x (D ω) t :=
      measurable_rightImg_realPath (𝓕 := 𝓕) (W := fun t ω => D ω t) hD (fun ω => (D ω).continuous) x t
    exact (Measurable.ite h1 (((continuous_recipCut hδ).measurable.comp ((hD t).sub h2)).const_mul _) measurable_const).stronglyMeasurable
  · by_cases ht : t < T ω
    · refine ((continuous_core (k := k) (x := x) D hδ ω).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact ite_eq_left (show s < T ω from hs)
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (not_lt.2 ((not_lt.1 ht).trans hs))

theorem reg_thD (hδ : 0 < δ) (P : Measure Ω) : IsRiemannRegular P (thD k x δ D T) := Eventually.of_forall fun ω => by
  filter_upwards [ae_ne_real (T ω : ℝ)] with u hne
  rcases le_or_gt (T ω) u.toNNReal with h | h
  · rcases eq_or_lt_of_le h with h1 | h1
    · rcases le_or_gt u 0 with hu | hu
      · have h2 : T ω = 0 := by rw [h1, Real.toNNReal_of_nonpos hu]
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s _ => ?_) ?_
        · exact ite_eq_right (not_lt.2 (h2.le.trans bot_le))
        · exact ite_eq_right (not_lt.2 h)
      · exact absurd (by rw [h1, Real.coe_toNNReal _ hu.le]) hne
    · refine ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h1] with s hs
      exact ite_eq_right (not_lt.2 (le_of_lt hs))
  · refine ((continuous_core (k := k) (x := x) D hδ ω).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with s hs
    exact ite_eq_left (show s < T ω from hs)

end Drift

/-- The drive with the driver `w`, the images of the two sides of `0` and infinite life. -/
def hatD (w : Dr) : Drive where
  W := w
  V s _ t := s.select (limg (rl w) 0 t) (rightImg (rl w) 0 t)
  life := ⊤

/-- Local path up to `⊤` is a path with infinite life. -/
theorem path_of_top {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ}
    {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} (h : IsSLEPathUpTo a xL xR ρL ρR w vL vR b ⊤) :
    IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ⊤ :=
  ⟨h.w_zero, h.vL_zero, h.vR_zero, h.continuousOn_w, h.continuousOn_vL, h.continuousOn_vR, fun _ ht => h.antitone_vL ht, fun _ ht => h.vL_le_w ht,
    fun _ ht => h.w_le_vR ht, fun _ ht => h.monotone_vR ht, fun _ ht => h.integrable_gapL ht, fun _ ht => h.integrable_gapR ht, fun _ ht => h.w_eq ht,
    fun _ ht => h.vL_eq ht, fun _ ht => h.vR_eq ht, h.volume_collisionL, h.volume_collisionR, fun _ ht => h.not_threshold ht,
    fun h0 => absurd h0 ENNReal.top_ne_zero, fun _ _ h0 => absurd h0 ENNReal.coe_ne_top⟩

/-- What is known of almost every sample of the forward run, for its continuous driver `w`. -/
structure Smp (k r : ℝ) (w : Dr) (b : ℝ≥0 → ℝ) : Prop where
  zero : w 0 = 0
  path : IsSLEPathUpTo k (fw r).xL (fw r).xR (fw r).ρL (fw r).ρR (hatD w).W (imgL (fw r) (hatD w).realDriver) (imgR (fw r) (hatD w).realDriver) b ⊤
  sR : ∀ t : ℝ≥0, forceDefect (fun t : ℝ≥0 => (hatD w).realDriver t) (fun t : ℝ≥0 => rightImg (hatD w).realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, forceDefect (fun t : ℝ≥0 => -(hatD w).realDriver t) (fun t : ℝ≥0 => rightImg (fun s => -(hatD w).realDriver s) 0 t) t = 0

theorem hatD_left (w : Dr) (r : ℝ) : (hatD w).left (dw [] r) = imgL (dw [] r) (rl w) := by
  funext i t
  rw [show i = (⟨0, Nat.one_pos⟩ : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  rfl

theorem hatD_right (w : Dr) (r : ℝ) : (hatD w).right (dw [] r) = imgR (dw [] r) (rl w) := by
  funext i t
  rw [show i = (⟨0, Nat.one_pos⟩ : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  rfl

/-- The density of the library, for the forward run. -/
theorem density {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω)) (hk : 0 < k) (hr : -2 < r) (hx : 0 < x) (hδ : 0 < δ)
    {D : Ω → Dr} (hD : ∀ t, Measurable[𝓕 t] fun ω => D ω t) {T : Ω → ℝ≥0} {N : ℝ≥0} (hTN : ∀ ω, T ω ≤ N) (hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t})
    (hg : ∀ ω, ∀ t ≤ T ω, δ ≤ gp x (D ω) t) (hS : ∀ᵐ ω ∂P, Smp k r (D ω) (B · ω)) :
    ∀ᵐ ω ∂P, mart k r x (D ω) (T ω) / x ^ (-(4 / k) - 2 * r / k) = doleansDensity P 𝓕 B (thD k x δ D T) N ω := by
  have key := Lib.N7_2ItoLog.martRatio_eq_doleansDensity_ae hB (ae_of_all _ hBc) hk hδ (p := pr r) (u₁ := wa r) (u₂ := wb r x)
  rw [word_wa, word_wb] at key
  have hval : ∀ s, (pr r).required s → s = .right := fun s hs => by
    cases s
    · exact absurd hs (pr_left r)
    · rfl
  have hpos : ∀ i : (wb r x .right).Idx, Side.right.sign * (wb r x .right).pos i = x := fun i => by
    have hi : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]; show (1 : ℝ) * x = x; rw [one_mul]
  have hlt : ∀ i j : (wb r x .right).Idx, ¬ i < j := fun i j h => absurd h (by
    rw [show i = j from Subsingleton.elim (α := Fin 1) _ _]; exact lt_irrefl _)
  have hgaps : ∀ ω, ∀ t : ℝ≥0, t ≤ T ω → Alive (rl (D ω)) x t ∧ δ ≤ |rl (D ω) t - rightImg (rl (D ω)) x t| ∧
      δ ≤ |rightImg (rl (D ω)) x t - rightImg (rl (D ω)) 0 t| ∧ δ ≤ |rightImg (rl (D ω)) x t - limg (rl (D ω)) 0 t| := fun ω t ht => by
    have h1 := hg ω t ht
    have h2 := gp_le x (D ω) t
    have h3 : rl (D ω) t ≤ rightImg (rl (D ω)) 0 t := le_rightImg (continuous_rl _) 0 t.coe_nonneg
    have h4 : -rl (D ω) t ≤ rightImg (fun s => -rl (D ω) s) (-0) t := le_rightImg (w := fun s => -rl (D ω) s) (continuous_rl _).neg (-0) t.coe_nonneg
    have h5 : limg (rl (D ω)) 0 t = -rightImg (fun s => -rl (D ω) s) (-0) t := rfl
    rw [gp_apply, im_apply, im_apply] at h1 h2
    rw [← rl_coe] at h2
    refine ⟨alive_of_gp hx (hδ.trans_le (hg ω t ht)).ne', ?_, ?_, ?_⟩
    · rw [abs_sub_comm]; exact (h1.trans h2).trans (le_abs_self _)
    · exact h1.trans (le_abs_self _)
    · refine le_trans ?_ (le_abs_self _); linarith
  have h := key (fun s hs => ?_) (fun s hs => ?_) (fun s hs => rfl) (X := fun ω => hatD (D ω)) (fun t A hA => ?_) (fun ω => (D ω).continuous)
    hTN hT (ae_of_all _ fun ω => ENNReal.coe_lt_top) (hS.mono fun ω h => ?_) (ae_of_all _ fun ω t ht => ⟨fun s hs i => ?_, fun s hs i => ?_,
      fun s hs i => ?_, fun s hs i j hij => ?_, fun hs => absurd hs (pr_left r)⟩) (prog_thD (k := k) (x := x) hδ hD hT) (abs_thD_le hδ) (reg_thD hδ P)
    (ae_of_all _ fun ω t ht => ?_) (ae_of_all _ fun ω t ht => ite_eq_right (not_lt.2 ht.le))
  · filter_upwards [h, hS] with ω hω h2
    rw [← hω]
    exact (ratio_eq hk h2.zero hx (T ω)).symm
  · exact ⟨fun i => (show Fin 0 from i).elim0, fun i => (show Fin 0 from i).elim0⟩
  · refine ⟨fun i j h => absurd h (by rw [show i = j from Subsingleton.elim (α := Fin 1) _ _]; exact lt_irrefl _), fun i => ?_⟩
    rw [show i = (⟨0, Nat.one_pos⟩ : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; exact hx
  · have : {ω | (t : ℝ≥0∞) < ⊤ ∧ (D ω) t ∈ A} = (fun ω => D ω t) ⁻¹' A := by ext ω; simp
    show MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ⊤ ∧ (D ω) t ∈ A}
    rw [this]; exact hD t hA
  · rw [hatD_left, hatD_right]
    exact ⟨h.zero, path_of_top (path_dw hk hr (a := ⟨hatD (D ω), fun _ => 0⟩) (D ω).continuous h.zero h.path (fun t _ => h.sR t) fun t _ => h.sL t),
      fun t _ => h.sR t, fun t _ => h.sL t⟩
  · exact (show Fin 0 from i).elim0
  · obtain rfl := hval s hs
    obtain ⟨g1, g2, g3, g4⟩ := hgaps ω t ht
    rw [hpos i]
    exact ⟨g1, g2, g3, g4⟩
  · exact (show Fin 0 from i).elim0
  · obtain rfl := hval s hs
    exact absurd hij (hlt i j)
  · rw [theta_dw_dw]
    refine (ite_eq_left ht).trans ?_
    obtain ⟨-, g2, -, -⟩ := hgaps ω t ht.le
    rw [recipCut_of_le hδ (by rw [← rl_coe]; exact g2), ← rl_coe]
    rfl

end MoT.S15A22
