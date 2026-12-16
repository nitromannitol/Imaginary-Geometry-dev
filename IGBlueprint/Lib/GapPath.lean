import IGBlueprint.Lib.GapContraction
import InteractingSLE.Stochastic.Bessel.Comparison
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # The radial gap equation: regularized drifts and pathwise solutions

Deterministic layer of the strong construction of the radial gap process (20.0, "Finite-time
construction"). The gap drift `a cot(x/2) - m` is regularized by clamping the space variable to
`[ε, 2π - ε]`; the regularized drift is antitone, bounded and Lipschitz. For a bounded Lipschitz
drift `b` and a continuous path `w`, `pathSol b x w` is the unique continuous solution of
`X t = x + w t + ∫₀ᵗ b (X s) ds` (Picard-Lindelöf for `X - w`, as in Leo's `Bessel.Regularized`).
For an antitone drift `b₁`, two solutions with drifts `b₁`, `b₂` differ by at most the integrated
drift discrepancy along the second (`abs_sub_le_of_antitone`). -/

namespace IGBlueprint.Lib.GapPath

/-! ### The clamp and the regularized drift -/

def clampE (ε x : ℝ) : ℝ := max ε (min x (2 * π - ε))

theorem clampE_mem {ε : ℝ} (hε : ε ≤ π) (x : ℝ) : clampE ε x ∈ Icc ε (2 * π - ε) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampE_of_mem {ε x : ℝ} (hx : x ∈ Icc ε (2 * π - ε)) : clampE ε x = x := by
  unfold clampE; rw [min_eq_left hx.2, max_eq_right hx.1]

theorem monotone_clampE (ε : ℝ) : Monotone (clampE ε) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem lipschitzWith_clampE (ε : ℝ) : LipschitzWith 1 (clampE ε) :=
  (LipschitzWith.const_max (LipschitzWith.min_const LipschitzWith.id _) _)

theorem antitoneOn_cot_half' : AntitoneOn (fun v => Real.cot (v / 2)) (Ioo 0 (2 * π)) := by
  have hs : ∀ v ∈ Ioo (0 : ℝ) (2 * π), Real.sin (v / 2) ≠ 0 := fun v hv =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2])).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (2 * π)) ?_ ?_ ?_
  · exact fun v hv => (GapContraction.hasDerivAt_cot_half (hs v hv)).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    exact (GapContraction.hasDerivAt_cot_half (hs v hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    rw [(GapContraction.hasDerivAt_cot_half (hs v hv)).deriv]
    have : 0 ≤ 1 / (2 * Real.sin (v / 2) ^ 2) := by positivity
    linarith

theorem cot_half_two_pi_sub (x : ℝ) : Real.cot ((2 * π - x) / 2) = -Real.cot (x / 2) := by
  rw [show (2 * π - x) / 2 = π - x / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

theorem abs_cot_half_le_of_mem {ε y : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hy : y ∈ Icc ε (2 * π - ε)) :
    |Real.cot (y / 2)| ≤ Real.cot (ε / 2) := by
  have hm : ∀ z ∈ Icc ε (2 * π - ε), z ∈ Ioo (0 : ℝ) (2 * π) := fun z hz =>
    ⟨hε.trans_le hz.1, by linarith [hz.2]⟩
  have h1 := antitoneOn_cot_half' (hm ε ⟨le_rfl, by linarith⟩) (hm y hy) hy.1
  have h2 := antitoneOn_cot_half' (hm y hy) (hm (2 * π - ε) ⟨by linarith, le_rfl⟩) hy.2
  simp only at h1 h2
  rw [cot_half_two_pi_sub] at h2
  rw [abs_le]; constructor <;> linarith

/-- The derivative of `cot(y/2)` is bounded by `1/(2 sin²(ε/2))` on `[ε, 2π - ε]`. -/
theorem abs_deriv_cot_half_le {ε y : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hy : y ∈ Icc ε (2 * π - ε)) :
    |1 / (2 * Real.sin (y / 2) ^ 2)| ≤ 1 / (2 * Real.sin (ε / 2) ^ 2) := by
  have hsε : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy1 := hy.1
  have hy2 := hy.2
  have hsy : Real.sin (ε / 2) ≤ Real.sin (y / 2) := by
    rcases le_total y π with h | h
    · have a1 : -(π / 2) ≤ ε / 2 := by linarith
      have a2 : y / 2 ≤ π / 2 := by linarith
      have a3 : ε / 2 ≤ y / 2 := by linarith
      exact Real.sin_le_sin_of_le_of_le_pi_div_two a1 a2 a3
    · rw [show Real.sin (y / 2) = Real.sin ((2 * π - y) / 2) by
        rw [show (2 * π - y) / 2 = π - y / 2 by ring, Real.sin_pi_sub]]
      have a1 : -(π / 2) ≤ ε / 2 := by linarith
      have a2 : (2 * π - y) / 2 ≤ π / 2 := by linarith
      have a3 : ε / 2 ≤ (2 * π - y) / 2 := by linarith
      exact Real.sin_le_sin_of_le_of_le_pi_div_two a1 a2 a3
  rw [abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  have := pow_le_pow_left₀ hsε.le hsy 2
  linarith

theorem lipschitzOnWith_cot_half {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    LipschitzOnWith (Real.toNNReal (1 / (2 * Real.sin (ε / 2) ^ 2)))
      (fun y => Real.cot (y / 2)) (Icc ε (2 * π - ε)) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun y =>
    -(1 / (2 * Real.sin (y / 2) ^ 2))) (fun y hy => ?_) (fun y hy => ?_)
  · have hs : Real.sin (y / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
    exact (GapContraction.hasDerivAt_cot_half hs).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_neg, Real.coe_toNNReal _
      (by positivity)]
    exact abs_deriv_cot_half_le hε hεπ hy

/-- The regularized gap drift `a cot(clamp(x)/2) - m`. -/
def gDrift (a m ε x : ℝ) : ℝ := a * Real.cot (clampE ε x / 2) - m

theorem gDrift_of_mem {a m ε x : ℝ} (hx : x ∈ Icc ε (2 * π - ε)) :
    gDrift a m ε x = a * Real.cot (x / 2) - m := by
  rw [gDrift, clampE_of_mem hx]

theorem antitone_gDrift {a m ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε ≤ π) :
    Antitone (gDrift a m ε) := by
  intro x y hxy
  have hm : ∀ z, clampE ε z ∈ Ioo (0 : ℝ) (2 * π) := fun z =>
    ⟨hε.trans_le (clampE_mem hεπ z).1, by linarith [(clampE_mem hεπ z).2]⟩
  have := antitoneOn_cot_half' (hm x) (hm y) (monotone_clampE ε hxy)
  simp only at this
  unfold gDrift
  nlinarith

theorem abs_gDrift_le {a m ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (x : ℝ) :
    |gDrift a m ε x| ≤ a * Real.cot (ε / 2) + |m| := by
  have h := abs_cot_half_le_of_mem hε hεπ (clampE_mem hεπ.le x)
  unfold gDrift
  calc |a * Real.cot (clampE ε x / 2) - m| ≤ |a * Real.cot (clampE ε x / 2)| + |m| := abs_sub _ _
    _ = a * |Real.cot (clampE ε x / 2)| + |m| := by rw [abs_mul, abs_of_nonneg ha]
    _ ≤ a * Real.cot (ε / 2) + |m| := by gcongr

theorem lipschitzWith_gDrift {a m ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) :
    LipschitzWith (Real.toNNReal (a * (1 / (2 * Real.sin (ε / 2) ^ 2)))) (gDrift a m ε) := by
  have hL := lipschitzOnWith_cot_half hε hεπ
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hL.dist_le_mul _ (clampE_mem hεπ.le x) _ (clampE_mem hεπ.le y)
  have h2 := (lipschitzWith_clampE ε).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at h2
  rw [Real.coe_toNNReal _ (by positivity)] at h1 ⊢
  simp only [gDrift, dist_sub_right, Real.dist_eq] at h1 h2 ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) ha

theorem continuous_gDrift {a m ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) :
    Continuous (gDrift a m ε) := (lipschitzWith_gDrift (m := m) ha hε hεπ).continuous

theorem admissible_gDrift {a m ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) :
    (∃ K, LipschitzWith K (gDrift a m ε)) ∧ ∃ M, ∀ y, |gDrift a m ε y| ≤ M :=
  ⟨⟨_, lipschitzWith_gDrift ha hε hεπ⟩, ⟨_, abs_gDrift_le ha hε hεπ⟩⟩

/-! ### Pathwise solutions for a bounded Lipschitz drift -/

section PathEq

variable {b : ℝ → ℝ} {w : ℝ → ℝ}

theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a c t : ℝ}
    (h : HasDerivWithinAt f f' (Icc a c) t) (ht : t ∈ Ico a c) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

theorem exists_unc_sol {K : ℝ≥0} (hb : LipschitzWith K b) {M : ℝ} (hM : ∀ y, |b y| ≤ M)
    (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    ∃ v : ℝ → ℝ, v 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (b (v t + w t)) (Icc 0 T) t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT⟩
  set t0 : Icc (0 : ℝ) T := ⟨0, h0mem⟩ with ht0_def
  have ht0_coe : (t0 : ℝ) = 0 := rfl
  have hshift : ∀ a : ℝ, LipschitzWith K (fun v => b (v + a)) := fun a =>
    LipschitzWith.of_dist_le_mul fun v u => by
      have := hb.dist_le_mul (v + a) (u + a)
      rwa [dist_add_right] at this
  have hf : IsPicardLindelof (fun t v => b (v + w t)) t0 x
      (Real.toNNReal (M * T)) 0 (Real.toNNReal M) K := by
    refine ⟨fun t _ => (hshift _).lipschitzOnWith, fun v _ => ?_, ?_, ?_⟩
    · exact (hb.continuous.comp (continuous_const.add hw)).continuousOn
    · intro t _ v _
      rw [Real.coe_toNNReal _ hM0, Real.norm_eq_abs]
      exact hM _
    · simp only [ht0_coe, sub_zero, NNReal.coe_zero, max_eq_left hT,
        Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (mul_nonneg hM0 hT), le_refl]
  have hx : x ∈ Metric.closedBall x ((0 : ℝ≥0) : ℝ) := Metric.mem_closedBall_self (le_refl _)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_⟩
  · show α.compProj (t0 : ℝ) = x
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
      x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- The drift is admissible: Lipschitz and bounded. -/
def Admissible (b : ℝ → ℝ) : Prop := (∃ K, LipschitzWith K b) ∧ ∃ M, ∀ y, |b y| ≤ M

open Classical in
/-- `X - w` for the solution of `X = x + w + ∫ b(X)` (junk `0` off the admissible case). -/
def uncSol (b : ℝ → ℝ) (x : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  if h : Admissible b ∧ Continuous w then
    Classical.choose (exists_unc_sol (Classical.choose_spec h.1.1)
      (Classical.choose_spec h.1.2) h.2 (le_max_right t 0) x) t else 0

/-- **The pathwise solution** `X = x + w + ∫₀^· b(X)`. -/
def pathSol (b : ℝ → ℝ) (x : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := uncSol b x w t + w t

variable {x : ℝ}

theorem uncSol_eq_of_sol (hb : Admissible b) (hw : Continuous w) {T : ℝ} {V : ℝ → ℝ}
    (hV0 : V 0 = x) (hV : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt V (b (V t + w t)) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, uncSol b x w t = V t := by
  intro t ht
  have hh : Admissible b ∧ Continuous w := ⟨hb, hw⟩
  rw [uncSol, dite_cond_eq_true (eq_true hh)]
  obtain ⟨hv0, hvd⟩ := Classical.choose_spec (exists_unc_sol (Classical.choose_spec hh.1.1)
      (Classical.choose_spec hh.1.2) hh.2 (le_max_right t 0) x)
  set v := Classical.choose (exists_unc_sol (Classical.choose_spec hh.1.1)
      (Classical.choose_spec hh.1.2) hh.2 (le_max_right t 0) x) with hvdef
  have hK := Classical.choose_spec hh.1.1
  have hshift : ∀ a : ℝ, LipschitzWith (Classical.choose hh.1.1) (fun v => b (v + a)) := fun a =>
    LipschitzWith.of_dist_le_mul fun v u => by
      have := hK.dist_le_mul (v + a) (u + a)
      rwa [dist_add_right] at this
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (max t 0) := Icc_subset_Icc_right (le_max_left _ _)
  have hsubT : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have key := ODE_solution_unique (v := fun s v => b (v + w s))
    (fun s => hshift _) (f := v) (g := V) (a := 0) (b := t)
    (fun s hs => (hvd s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc ((hvd s (hsub (Ico_subset_Icc_self hs))).mono hsub)
      hs)
    (fun s hs => (hV s (hsubT hs)).continuousWithinAt.mono hsubT)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc ((hV s (hsubT (Ico_subset_Icc_self hs))).mono hsubT)
      hs)
    (by rw [hv0, hV0])
  exact key ⟨ht.1, le_rfl⟩

theorem uncSol_hasDerivWithinAt (hb : Admissible b) (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (uncSol b x w) (b (pathSol b x w t)) (Icc 0 T) t := by
  obtain ⟨K, hK⟩ := hb.1
  obtain ⟨M, hM⟩ := hb.2
  obtain ⟨v, hv0, hvd⟩ := exists_unc_sol hK hM hw hT x
  have heq := uncSol_eq_of_sol hb hw hv0 hvd
  intro t ht
  have e : pathSol b x w t = v t + w t := by rw [pathSol, heq t ht]
  rw [e]
  exact (hvd t ht).congr_of_mem heq ht

theorem uncSol_zero (hb : Admissible b) (hw : Continuous w) : uncSol b x w 0 = x := by
  obtain ⟨K, hK⟩ := hb.1
  obtain ⟨M, hM⟩ := hb.2
  obtain ⟨v, hv0, hvd⟩ := exists_unc_sol hK hM hw le_rfl x
  rw [uncSol_eq_of_sol hb hw hv0 hvd 0 ⟨le_rfl, le_rfl⟩, hv0]

theorem continuousOn_pathSol (hb : Admissible b) (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (pathSol b x w) (Icc 0 T) :=
  (show ContinuousOn (uncSol b x w) (Icc 0 T) from fun t ht =>
    (uncSol_hasDerivWithinAt hb hw hT t ht).continuousWithinAt).add hw.continuousOn

theorem continuousOn_pathSol_Ici (hb : Admissible b) (hw : Continuous w) :
    ContinuousOn (pathSol b x w) (Ici 0) := by
  intro t ht
  have h := continuousOn_pathSol (x := x) hb hw (T := t + 1) (by linarith [mem_Ici.1 ht])
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact (h t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

theorem pathSol_eq (hb : Admissible b) (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    pathSol b x w t = x + w t + ∫ s in (0 : ℝ)..t, b (pathSol b x w s) := by
  have hcont : ContinuousOn (uncSol b x w) (Icc 0 t) := fun s hs =>
    (uncSol_hasDerivWithinAt hb hw ht s hs).continuousWithinAt
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (uncSol b x w) (b (pathSol b x w s)) s := fun s hs =>
    (uncSol_hasDerivWithinAt hb hw ht s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hint : IntervalIntegrable (fun s => b (pathSol b x w s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    obtain ⟨K, hK⟩ := hb.1
    exact hK.continuous.comp_continuousOn (continuousOn_pathSol hb hw ht)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
  rw [uncSol_zero hb hw] at key
  rw [pathSol, key]
  ring

/-- FTC inside a closed interval. -/
theorem hasDerivWithinAt_integral_Icc {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun x => ∫ r in (0 : ℝ)..x, f r) (f s) (Icc 0 T) s := by
  haveI : Fact (s ∈ Icc 0 T) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

/-- Uniqueness: any continuous solution of the integral equation is `pathSol`. -/
theorem eq_pathSol (hb : Admissible b) (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) {X : ℝ → ℝ}
    (hXc : ContinuousOn X (Icc 0 T))
    (hX : ∀ t ∈ Icc (0 : ℝ) T, X t = x + w t + ∫ s in (0 : ℝ)..t, b (X s)) :
    ∀ t ∈ Icc (0 : ℝ) T, X t = pathSol b x w t := by
  obtain ⟨K, hK⟩ := hb.1
  have hbc : Continuous b := hK.continuous
  set V : ℝ → ℝ := fun t => x + ∫ s in (0 : ℝ)..t, b (X s) with hVdef
  have hV0 : V 0 = x := by simp [hVdef]
  have hVX : ∀ t ∈ Icc (0 : ℝ) T, V t + w t = X t := fun t ht => by
    rw [hX t ht]; simp only [hVdef]; ring
  have hV : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt V (b (V t + w t)) (Icc 0 T) t := by
    intro t ht
    rw [hVX t ht]
    exact (hasDerivWithinAt_integral_Icc (hbc.comp_continuousOn hXc) ht).const_add x
  intro t ht
  have := uncSol_eq_of_sol hb hw hV0 hV t ht
  rw [pathSol, this, hVX t ht]

/-! ### Difference of solutions with an antitone drift -/

/-- If `b₁` is antitone, the solutions of `X = x + w + ∫ b₁(X)` and `Y = x + w + ∫ b₂(Y)` satisfy
`|X t - Y t| ≤ ∫₀ᵗ |b₁(Y) - b₂(Y)|`. -/
theorem abs_sub_le_of_antitone {b₁ b₂ : ℝ → ℝ} (hb₁ : Antitone b₁) (hc₁ : Continuous b₁)
    (hc₂ : Continuous b₂) {T : ℝ} {X Y : ℝ → ℝ} (hXc : ContinuousOn X (Icc 0 T))
    (hYc : ContinuousOn Y (Icc 0 T))
    (hX : ∀ t ∈ Icc (0 : ℝ) T, X t = x + w t + ∫ s in (0 : ℝ)..t, b₁ (X s))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = x + w t + ∫ s in (0 : ℝ)..t, b₂ (Y s)) :
    ∀ t ∈ Icc (0 : ℝ) T, |X t - Y t| ≤ ∫ s in (0 : ℝ)..t, |b₁ (Y s) - b₂ (Y s)| := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : IntervalIntegrable (fun s => b₁ (X s)) volume 0 T :=
    (hc₁.comp_continuousOn hXc).intervalIntegrable_of_Icc hT
  have h2 : IntervalIntegrable (fun s => b₂ (Y s)) volume 0 T :=
    (hc₂.comp_continuousOn hYc).intervalIntegrable_of_Icc hT
  have he : IntervalIntegrable (fun s => |b₁ (Y s) - b₂ (Y s)|) volume 0 T :=
    (((hc₁.comp_continuousOn hYc).sub (hc₂.comp_continuousOn hYc)).abs).intervalIntegrable_of_Icc hT
  have hsub : ∀ u ∈ Icc (0 : ℝ) T, ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 T →
      IntervalIntegrable f volume 0 u := fun u hu f hf => hf.mono_set (by
    rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
  set E : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, |b₁ (Y s) - b₂ (Y s)|
  have hEc : ContinuousOn E (Icc 0 T) := fun u hu =>
    (hasDerivWithinAt_integral_Icc (((hc₁.comp_continuousOn hYc).sub
      (hc₂.comp_continuousOn hYc)).abs) hu).continuousWithinAt
  have hE0 : E 0 = 0 := by simp [E]
  have hE0' : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ E u := fun u hu =>
    intervalIntegral.integral_nonneg hu.1 fun _ _ => abs_nonneg _
  have hdiff : ∀ u ∈ Icc (0 : ℝ) T,
      X u - Y u = ∫ s in (0 : ℝ)..u, (b₁ (X s) - b₂ (Y s)) := by
    intro u hu
    rw [hX u hu, hY u hu, intervalIntegral.integral_sub (hsub u hu _ h1) (hsub u hu _ h2)]
    ring
  have hup := InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => X u - Y u) (Y := E)
    (f := fun s => b₁ (X s) - b₂ (Y s)) (h := fun s => |b₁ (Y s) - b₂ (Y s)|)
    (hXc.sub hYc) hEc (h1.sub h2) he
    (by show X 0 - Y 0 ≤ E 0; rw [hdiff 0 ⟨le_rfl, hT⟩, hE0]; simp)
    (fun u hu => by
      show X u - Y u - E u = X 0 - Y 0 - E 0 + ∫ s in (0 : ℝ)..u,
        (b₁ (X s) - b₂ (Y s) - |b₁ (Y s) - b₂ (Y s)|)
      rw [hdiff u hu, hdiff 0 ⟨le_rfl, hT⟩, hE0, intervalIntegral.integral_same,
        intervalIntegral.integral_sub (hsub u hu _ (h1.sub h2)) (hsub u hu _ he)]
      ring)
    (Eventually.of_forall fun s hs hlt => by
      have hpos : Y s < X s := by linarith [hE0' s hs]
      have := hb₁ hpos.le
      linarith [le_abs_self (b₁ (Y s) - b₂ (Y s))])
  have hdn := InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => Y u - X u) (Y := E)
    (f := fun s => b₂ (Y s) - b₁ (X s)) (h := fun s => |b₁ (Y s) - b₂ (Y s)|)
    (hYc.sub hXc) hEc (h2.sub h1) he
    (by show Y 0 - X 0 ≤ E 0; have := hdiff 0 ⟨le_rfl, hT⟩; rw [hE0]; simp at this; linarith)
    (fun u hu => by
      show Y u - X u - E u = Y 0 - X 0 - E 0 + ∫ s in (0 : ℝ)..u,
        (b₂ (Y s) - b₁ (X s) - |b₁ (Y s) - b₂ (Y s)|)
      have h0 := hdiff 0 ⟨le_rfl, hT⟩
      simp only [intervalIntegral.integral_same] at h0
      have hu' : Y u - X u = ∫ s in (0 : ℝ)..u, (b₂ (Y s) - b₁ (X s)) := by
        rw [hX u hu, hY u hu, intervalIntegral.integral_sub (hsub u hu _ h2) (hsub u hu _ h1)]
        ring
      rw [hu', show Y 0 - X 0 = 0 by linarith, hE0,
        intervalIntegral.integral_sub (hsub u hu _ (h2.sub h1)) (hsub u hu _ he)]
      ring)
    (Eventually.of_forall fun s hs hlt => by
      have hpos : X s < Y s := by linarith [hE0' s hs]
      have := hb₁ hpos.le
      linarith [neg_abs_le (b₁ (Y s) - b₂ (Y s))])
  have a1 := hup t ht
  have a2 := hdn t ht
  rw [abs_le]; constructor <;> linarith

end PathEq

end IGBlueprint.Lib.GapPath
