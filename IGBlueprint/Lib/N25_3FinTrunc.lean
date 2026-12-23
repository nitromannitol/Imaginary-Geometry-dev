import IGBlueprint.Lib.N25_1FinSplit
import IGBlueprint.Lib.N22_1FinGreen

/-!
# Node 25.3: Dirichlet vectors vanishing on an increasing family of compact sets

A vector of the Dirichlet space of an admissible window `U` that belongs to the spaces of the
windows `V k`, where every compact subset of `U` meets some `V k` inside `W`, belongs to the space
of `W` (`mem_rg_of_forall`). The proof combines two smooth approximations `h`, `f` of the vector by
the smooth function `2 h f² / (h² + f² + δ)`, whose support lies in both supports.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  QuantumZipper QuantumZipper.K3 N25_1Fin N30_2PlanarSquare N30_2MeanAnchor

/-! ### The combination of two approximations -/

/-- A smooth function of `a, b` close to `a` if `a` is close to `b`, zero if `a = 0` or `b = 0`. -/
def med (δ a b : ℝ) : ℝ := 2 * a * b ^ 2 / (a ^ 2 + b ^ 2 + δ)

theorem abs_med_sub_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |med (δ ^ 2) a b - a| ≤ 2 * |a - b| + δ := by
  have hD : 0 < a ^ 2 + b ^ 2 + δ ^ 2 := by positivity
  have e : med (δ ^ 2) a b - a =
      (a * (b + a) * (b - a) - a * δ ^ 2) / (a ^ 2 + b ^ 2 + δ ^ 2) := by
    unfold med; field_simp; ring
  rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have h1 : |a * (b + a) * (b - a) - a * δ ^ 2| ≤ |a * (b + a)| * |a - b| + |a| * δ ^ 2 := by
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul (a * (b + a)), abs_mul a (δ ^ 2), abs_of_pos (show 0 < δ ^ 2 by positivity),
      abs_sub_comm b a]
  have h2 : |a * (b + a)| ≤ 2 * (a ^ 2 + b ^ 2 + δ ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg δ]
  have h3 : |a| * δ ^ 2 ≤ δ * (a ^ 2 + b ^ 2 + δ ^ 2) := by
    have : |a| * δ ≤ a ^ 2 + b ^ 2 + δ ^ 2 := by
      nlinarith [sq_nonneg (|a| - δ), sq_abs a, sq_nonneg b, sq_nonneg (|a| + δ)]
    nlinarith
  nlinarith [abs_nonneg (a - b), mul_le_mul_of_nonneg_right h2 (abs_nonneg (a - b))]

theorem contDiff_med {δ : ℝ} (hδ : 0 < δ) {h f : ℂ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => med δ (h z) (f z) := by
  unfold med
  exact ((contDiff_const.mul hh).mul (hf.pow 2)).div (((hh.pow 2).add (hf.pow 2)).add
    contDiff_const) fun z => by positivity

theorem norm_fderiv_med_le {δ : ℝ} (hδ : 0 < δ) {h f : ℂ → ℝ} {z : ℂ}
    (hh : DifferentiableAt ℝ h z) (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun z => med δ (h z) (f z)) z‖ ≤ 2 * ‖fderiv ℝ h z‖ + 2 * ‖fderiv ℝ f z‖ := by
  set a := h z
  set b := f z
  set D := a ^ 2 + b ^ 2 + δ with hD
  have hD0 : 0 < D := by positivity
  have h1 := hh.hasFDerivAt
  have h2 := hf.hasFDerivAt
  have hN : HasFDerivAt (fun z => 2 * h z * f z ^ 2)
      ((2 * b ^ 2) • fderiv ℝ h z + (4 * a * b) • fderiv ℝ f z) z := by
    refine ((h1.const_mul 2).mul (h2.pow 2)).congr_fderiv ?_
    ext v
    simp [a, b]
    ring
  have hE : HasFDerivAt (fun z => (h z ^ 2 + f z ^ 2 + δ)⁻¹)
      (-(D ^ 2)⁻¹ • ((2 * a) • fderiv ℝ h z + (2 * b) • fderiv ℝ f z)) z := by
    have h3 : HasFDerivAt (fun z => h z ^ 2 + f z ^ 2 + δ)
        ((2 * a) • fderiv ℝ h z + (2 * b) • fderiv ℝ f z) z := by
      refine (((h1.pow 2).add (h2.pow 2)).add_const δ).congr_fderiv ?_
      ext v
      simp [a, b]
    exact (hasDerivAt_inv hD0.ne').comp_hasFDerivAt z h3
  have hG := hN.mul hE
  have e : (fun z => med δ (h z) (f z)) = fun z => 2 * h z * f z ^ 2 *
      (h z ^ 2 + f z ^ 2 + δ)⁻¹ := funext fun z => div_eq_mul_inv _ _
  have hG' : fderiv ℝ (fun z => 2 * h z * f z ^ 2 * (h z ^ 2 + f z ^ 2 + δ)⁻¹) z = _ := hG.fderiv
  rw [e, hG']
  have e2 : (2 * h z * f z ^ 2) • (-(D ^ 2)⁻¹ • ((2 * a) • fderiv ℝ h z + (2 * b) • fderiv ℝ f z)) +
      (h z ^ 2 + f z ^ 2 + δ)⁻¹ • ((2 * b ^ 2) • fderiv ℝ h z + (4 * a * b) • fderiv ℝ f z) =
      ((2 * b ^ 2 * D - 4 * a ^ 2 * b ^ 2) / D ^ 2) • fderiv ℝ h z +
        (4 * a * b * (D - b ^ 2) / D ^ 2) • fderiv ℝ f z := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    show 2 * a * b ^ 2 * (-(D ^ 2)⁻¹ * _) + D⁻¹ * _ = _
    field_simp
    ring
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < D ^ 2 by positivity),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg a, sq_nonneg b,
      mul_nonneg (sq_nonneg a) (sq_nonneg b), mul_nonneg (sq_nonneg b) hδ.le,
      mul_nonneg (sq_nonneg a) hδ.le, sq_nonneg δ, mul_nonneg (sq_nonneg b) (sq_nonneg b),
      mul_nonneg (sq_nonneg a) (sq_nonneg a)]
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h4 : |a * b| ≤ D / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    have h5 : 0 ≤ D - b ^ 2 := by nlinarith [sq_nonneg a]
    have h6 : D - b ^ 2 ≤ D := by nlinarith [sq_nonneg b]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < D ^ 2 by positivity),
      div_le_iff₀ (by positivity), show 4 * a * b * (D - b ^ 2) = 4 * (a * b) * (D - b ^ 2) by ring,
      abs_mul, abs_mul, abs_of_nonneg h5, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have := mul_le_mul h4 h6 h5 (by positivity)
    nlinarith

/-! ### Weak limits -/

theorem norm_gd_sq' (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ‖gd f‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 := norm_gd_sq f

theorem integrable_grad_fun {f : ℂ → ℝ} (h1 : ContDiff ℝ 1 f) (h2 : HasCompactSupport f) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have hc : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
    (h1.continuous_fderiv one_ne_zero).norm.pow 2
  have hs : HasCompactSupport fun z => ‖fderiv ℝ f z‖ ^ 2 :=
    (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun x : ℂ →L[ℝ] ℝ => ‖x‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

theorem integrable_grad (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    Integrable fun z => ‖fderiv ℝ f.1 z‖ ^ 2 :=
  integrable_grad_fun (f.2.1.of_le (by simp)) f.2.2.1

/-- The combination as an element of the test space of `W`. -/
theorem med_mem {δ : ℝ} (hδ : 0 < δ) {W : Opens ℂ} {h f : zsSub ((⊤ : Opens ℂ) : Set ℂ)}
    (hs : tsupport h.1 ∩ tsupport f.1 ⊆ W) :
    (fun z => med δ (h.1 z) (f.1 z)) ∈ zeroSpace (W : Set ℂ) := by
  have h1 : tsupport (fun z => med δ (h.1 z) (f.1 z)) ⊆ tsupport h.1 := by
    refine closure_mono fun z hz => ?_
    refine fun h0 => hz ?_
    show med δ (h.1 z) (f.1 z) = 0
    rw [h0]; simp [med]
  have h2 : tsupport (fun z => med δ (h.1 z) (f.1 z)) ⊆ tsupport f.1 := by
    refine closure_mono fun z hz => ?_
    refine fun h0 => hz ?_
    show med δ (h.1 z) (f.1 z) = 0
    rw [h0]; simp [med]
  exact ⟨contDiff_med hδ h.2.1 f.2.1, h.2.2.1.of_isClosed_subset (isClosed_tsupport _) h1,
    (subset_inter h1 h2).trans hs⟩

theorem norm_med_le {δ : ℝ} (hδ : 0 < δ) {W : Opens ℂ} {h f : zsSub ((⊤ : Opens ℂ) : Set ℂ)}
    (hs : tsupport h.1 ∩ tsupport f.1 ⊆ W) :
    ‖gd (up (W := (W : Set ℂ)) ⟨_, med_mem hδ hs⟩)‖ ≤ 4 * (‖gd h‖ + ‖gd f‖) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ∀ z, ‖fderiv ℝ (fun z => med δ (h.1 z) (f.1 z)) z‖ ^ 2 ≤
      8 * ‖fderiv ℝ h.1 z‖ ^ 2 + 8 * ‖fderiv ℝ f.1 z‖ ^ 2 := fun z => by
    have h2 := norm_fderiv_med_le hδ (h.2.1.differentiable (by simp) z)
      (f.2.1.differentiable (by simp) z)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖fderiv ℝ h.1 z‖ - ‖fderiv ℝ f.1 z‖)]
  have h2 : ‖gd (up (W := (W : Set ℂ)) ⟨_, med_mem hδ hs⟩)‖ ^ 2 ≤
      8 * ‖gd h‖ ^ 2 + 8 * ‖gd f‖ ^ 2 := by
    rw [norm_gd_sq', norm_gd_sq', norm_gd_sq']
    have h3 := integral_mono (integrable_grad (up (W := (W : Set ℂ)) ⟨_, med_mem hδ hs⟩))
      (((integrable_grad h).const_mul 8).add ((integrable_grad f).const_mul 8)) h1
    have h4 : ∫ z, (8 * ‖fderiv ℝ h.1 z‖ ^ 2 + 8 * ‖fderiv ℝ f.1 z‖ ^ 2) =
        8 * (∫ z, ‖fderiv ℝ h.1 z‖ ^ 2) + 8 * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 := by
      rw [integral_add ((integrable_grad h).const_mul 8) ((integrable_grad f).const_mul 8),
        integral_const_mul, integral_const_mul]
    have h5 : ∫ z, ‖fderiv ℝ (up (W := (W : Set ℂ)) ⟨_, med_mem hδ hs⟩).1 z‖ ^ 2 ≤ _ := h3.trans_eq h4
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (2 * π)⁻¹ by positivity)
    exact h6.trans (le_of_eq (by ring))
  nlinarith [mul_nonneg (norm_nonneg (gd h)) (norm_nonneg (gd f)), sq_nonneg ‖gd h‖,
    sq_nonneg ‖gd f‖]

/-- Pairings with a fixed test are bounded by the energy, with absolute values inside. -/
theorem exists_abs_bound {U : Opens ℂ} (hU : ZBAdmissible U) (hne : (U : Set ℂ).Nonempty)
    (φ : TestC) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : zsSub (U : Set ℂ),
      ∫ z, |φ z| * |f.1 z| ≤ C * ‖gd (up f)‖ := by
  obtain ⟨β, hβ, hβ1⟩ := LQGMetric.HarmLoc.exists_unit_test U.isOpen hne
  let βU : TestOn U := ⟨β, β.contDiff, β.hasCompactSupport, hβ⟩
  obtain ⟨l, hl, hKl⟩ := exists_meshSquare (φ.hasCompactSupport.isCompact.isBounded.union
    β.hasCompactSupport.isCompact.isBounded)
  obtain ⟨C, hC, hb⟩ := N30_2GreenLocalL2.exists_local_L2_energy_bound hU hl βU
    (subset_union_right.trans hKl) hβ1
  set K := meshSquare (-l / 2) (-l / 2) l
  set V := ∫ z in K, |φ z| ^ 2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨√(V * C), Real.sqrt_nonneg _, fun f => ?_⟩
  have hfc : Continuous f.1 := f.2.1.continuous
  have h1 : ∫ z, |φ z| * |f.1 z| = ∫ z in K, |φ z| * |f.1 z| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hKl (Or.inl h)), abs_zero, zero_mul]
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict K) (ρ := fun z => |φ z|)
    (f := fun z => |f.1 z|)
    (integrableOn_meshSquare (φ.continuous.abs.pow 2) _ _ _)
    (integrableOn_meshSquare (hfc.abs.pow 2) _ _ _)
    (integrableOn_meshSquare (φ.continuous.abs.mul hfc.abs) _ _ _)
  have h3 : ∫ z in K, |f.1 z| ^ 2 ≤ C * ‖gd (up f)‖ ^ 2 := by
    simp only [sq_abs]
    refine (hb f.1 f.2).trans (le_of_eq ?_)
    have e : dirichletEnergyOn (U : Set ℂ) f.1 = gradEnergy f.1 := N22_1Fin.en_eq_grad f.2
    rw [norm_gd_sq, e]; rfl
  rw [h1]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := h2
    _ ≤ V * (C * ‖gd (up f)‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hV
    _ = _ := by ring

/-- A bounded sequence of a closed subspace of `rg U` converging weakly on the dense pairings. -/
theorem mem_of_weak {U : Opens ℂ} {S : Submodule ℝ HH} (hS : IsClosed (S : Set HH))
    (hSU : S ≤ rg U) {w : HH} (hw : w ∈ rg U) {s : ℕ → HH} (hs : ∀ n, s n ∈ S) {C : ℝ}
    (hC : ∀ n, ‖s n‖ ≤ C) (h : ∀ k : zsSub (U : Set ℂ),
      Tendsto (fun n => ⟪s n, gd (up k)⟫) atTop (𝓝 ⟪w, gd (up k)⟫)) : w ∈ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  set p := w - S.starProjection w with hp
  have hpS : ∀ u ∈ S, ⟪u, p⟫ = 0 :=
    (Submodule.mem_orthogonal S p).1 (S.sub_starProjection_mem_orthogonal w)
  have hpU : p ∈ rg U := sub_mem hw (hSU (S.starProjection_apply_mem w))
  obtain ⟨k, hk⟩ := exists_seq_rg hpU
  have h0 : ⟪w, p⟫ = 0 := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have h1 : ∀ m, |⟪w, gd (up (k m))⟫| ≤ C * ‖gd (up (k m)) - p‖ := fun m => by
      refine le_of_tendsto (h (k m)).abs (Eventually.of_forall fun n => ?_)
      have e : ⟪s n, gd (up (k m))⟫ = ⟪s n, gd (up (k m)) - p⟫ := by
        rw [inner_sub_right, hpS _ (hs n), sub_zero]
      rw [e]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
    have h2 : Tendsto (fun m => C * ‖gd (up (k m)) - p‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hk).const_mul C
      rwa [mul_zero] at this
    have h3 : Tendsto (fun m => |⟪w, gd (up (k m))⟫|) atTop (𝓝 |⟪w, p⟫|) :=
      (tendsto_const_nhds.inner hk).abs
    have h4 := le_of_tendsto_of_tendsto' h3 h2 h1
    exact abs_nonpos_iff.1 h4
  have h5 : ⟪p, p⟫ = 0 := by
    have e : ⟪p, p⟫ = ⟪w, p⟫ - ⟪S.starProjection w, p⟫ := by rw [← inner_sub_left]
    rw [e, h0, hpS _ (S.starProjection_apply_mem w), sub_zero]
  have h6 : p = 0 := inner_self_eq_zero.1 h5
  rw [sub_eq_zero.1 h6]
  exact S.starProjection_apply_mem w

/-- **Dirichlet vectors of an increasing family of exclusions.** -/
theorem mem_rg_of_forall {U W : Opens ℂ} (hU : ZBAdmissible U) (hne : (U : Set ℂ).Nonempty)
    (hWU : W ≤ U) {V : ℕ → Opens ℂ} (hVU : ∀ k, V k ≤ U)
    (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ k, (V k : Set ℂ) ∩ K ⊆ W) {w : HH}
    (hw : ∀ k, w ∈ rg (V k)) : w ∈ rg W := by
  have hwU : w ∈ rg U := rg_mono (hVU 0) (hw 0)
  have h1 : ∀ n : ℕ, ∃ h f : zsSub (U : Set ℂ), tsupport h.1 ∩ tsupport f.1 ⊆ W ∧
      ‖gd (up h) - w‖ < 1 / ((n : ℝ) + 1) ∧ ‖gd (up f) - w‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨f, hf⟩ := exists_seq_rg hwU
    obtain ⟨m, hm⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hf).eventually
      (gt_mem_nhds hn)).exists
    obtain ⟨k, hk⟩ := hc _ (f m).2.2.1.isCompact (f m).2.2.2
    obtain ⟨h, hh⟩ := exists_seq_rg (hw k)
    obtain ⟨m', hm'⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hh).eventually
      (gt_mem_nhds hn)).exists
    exact ⟨⟨(h m').1, (h m').2.1, (h m').2.2.1, (h m').2.2.2.trans (hVU k)⟩, f m,
      (inter_subset_inter_left _ (h m').2.2.2).trans hk, hm', hm⟩
  choose h f hs hh hf using h1
  have hd : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hd2 : ∀ n : ℕ, (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 := fun n => by positivity
  have hd1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  let g : ∀ n : ℕ, zsSub (W : Set ℂ) := fun n =>
    ⟨_, med_mem (h := up (h n)) (f := up (f n)) (hd2 n) (hs n)⟩
  have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hhw : Tendsto (fun n => gd (up (h n))) atTop (𝓝 w) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hh n).le) ht0)
  refine mem_of_weak (isClosed_rg W) (rg_mono hWU) hwU (s := fun n => gd (up (g n)))
    (fun n => gd_mem _) (C := 8 * (‖w‖ + 1)) (fun n => ?_) fun k => ?_
  · have h2 := norm_med_le (h := up (h n)) (f := up (f n)) (hd2 n) (hs n)
    have h3 : ‖gd (up (h n))‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (gd (up (h n))) w
      linarith [(hh n).le.trans (hd1 n)]
    have h4 : ‖gd (up (f n))‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (gd (up (f n))) w
      linarith [(hf n).le.trans (hd1 n)]
    exact h2.trans (by linarith)
  · set φ := cmTest (zsTest k.2) with hφ
    obtain ⟨C, hC, hb⟩ := exists_abs_bound hU hne φ
    have e1 : ∀ u : zsSub (U : Set ℂ), ⟪gd (up u), gd (up k)⟫ = ∫ x, φ x * u.1 x := fun u => by
      rw [← rv_lap hU k, real_inner_comm, inner_rv_gd hU]
    have h2 : Tendsto (fun n => ⟪gd (up (h n)), gd (up k)⟫) atTop (𝓝 ⟪w, gd (up k)⟫) :=
      hhw.inner tendsto_const_nhds
    let g' : ∀ n : ℕ, zsSub (U : Set ℂ) := fun n =>
      ⟨(g n).1, (g n).2.1, (g n).2.2.1, (g n).2.2.2.trans hWU⟩
    have hint : ∀ u : ℂ → ℝ, Continuous u → Integrable fun x => φ x * u x := fun u hu =>
      (φ.continuous.mul hu).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    have h3 : ∀ n, |⟪gd (up (g n)), gd (up k)⟫ - ⟪gd (up (h n)), gd (up k)⟫| ≤
        2 * (C * (2 * (1 / ((n : ℝ) + 1)))) + (1 / ((n : ℝ) + 1)) * ∫ x, |φ x| := fun n => by
      have e2 : ⟪gd (up (g n)), gd (up k)⟫ = ∫ x, φ x * (g' n).1 x := e1 (g' n)
      have hgc : Continuous (g' n).1 := (g' n).2.1.continuous
      have hhc : Continuous (h n).1 := (h n).2.1.continuous
      have hfc : Continuous (f n).1 := (f n).2.1.continuous
      rw [e2, e1, ← integral_sub (hint _ hgc) (hint _ hhc)]
      have h4 : ∀ x, |φ x * (g' n).1 x - φ x * (h n).1 x| ≤
          2 * (|φ x| * |(h n - f n).1 x|) + (1 / ((n : ℝ) + 1)) * |φ x| := fun x => by
        rw [← mul_sub, abs_mul]
        have := mul_le_mul_of_nonneg_left (abs_med_sub_le (hd n) ((h n).1 x) ((f n).1 x))
          (abs_nonneg (φ x))
        refine this.trans (le_of_eq ?_)
        show |φ x| * (2 * |(h n).1 x - (f n).1 x| + _) = 2 * (|φ x| * |(h n).1 x - (f n).1 x|) + _
        ring
      have i1 : Integrable fun x => |φ x| * |(h n - f n).1 x| := by
        have := (hint (h n - f n).1 (h n - f n).2.1.continuous).abs
        simpa only [abs_mul] using this
      have i2 : Integrable fun x => |φ x| := by
        have := (hint (fun _ => 1) continuous_const).abs
        simpa only [mul_one] using this
      have h5 := (abs_integral_le_integral_abs (f := fun x => φ x * (g' n).1 x - φ x * (h n).1 x)
        (μ := volume)).trans (integral_mono ((hint _ hgc).sub (hint _ hhc)).abs
          ((i1.const_mul 2).add (i2.const_mul (1 / ((n : ℝ) + 1)))) h4)
      refine h5.trans ?_
      have h6 : ∫ x, (2 * (|φ x| * |(h n - f n).1 x|) + (1 / ((n : ℝ) + 1)) * |φ x|) =
          2 * (∫ x, |φ x| * |(h n - f n).1 x|) + (1 / ((n : ℝ) + 1)) * ∫ x, |φ x| := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul]
      refine h6.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left ((hb _).trans ?_)
        zero_le_two) _)
      refine mul_le_mul_of_nonneg_left ?_ hC
      have e3 : gd (up (h n - f n)) = (gd (up (h n)) - w) - (gd (up (f n)) - w) := by
        have : up (h n - f n) = up (h n) - up (f n) := rfl
        rw [this, map_sub]; abel
      rw [e3]
      exact (norm_sub_le _ _).trans (by linarith [(hh n).le, (hf n).le])
    have h4 : Tendsto (fun n : ℕ => 2 * (C * (2 * (1 / ((n : ℝ) + 1)))) +
        (1 / ((n : ℝ) + 1)) * ∫ x, |φ x|) atTop (𝓝 0) := by
      have := (((ht0.const_mul 2).const_mul C).const_mul 2).add (ht0.mul_const (∫ x, |φ x|))
      simpa using this
    have h5 : Tendsto (fun n => ⟪gd (up (g n)), gd (up k)⟫ - ⟪gd (up (h n)), gd (up k)⟫) atTop
        (𝓝 0) := squeeze_zero_norm h3 h4
    have h6 := h5.add h2
    rw [zero_add] at h6
    exact h6.congr fun n => sub_add_cancel _ _

end IGBlueprint.Lib.N25_3Fin
