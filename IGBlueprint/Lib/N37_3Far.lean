import IGBlueprint.Lib.MathlibAll
import InteractingSLE.Spec.Supplement.GB8EnergyKoebe
import InteractingSLE.Spec.Supplement.LP3Flow
import InteractingSLE.Spec.Supplement.LP3
import InteractingSLE.Spec.Exist.StagedLaw2Flow
import QuantumZipper.Proofs.Zipper.F1Side
import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.ForwardFlow
import QuantumZipper.Proofs.Loewner.ForwardHolo
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.Thm18.R18RTMaskNeg

/-!
# Node 37.3: the inverse Loewner map near infinity

For a continuous driver `W` from `0` and a time `T ≥ 0`, the inverse map `fwdMapInv W T`, defined
on `H`, extends holomorphically to the exterior `{R < |w|}` of a large disc (`exists_extF`):
* the extension `f` is the unique preimage under `fwdMap W T` of modulus `> X`. Every point of
  modulus `> X` is alive at `T` (`alive_large`: off the hull in `H`, Leo's hull radius
  `CaraR.fwdHull_subset_closedBall`; on `ℝ`, Leo's survival lemmas `LP3`; below `ℝ`, conjugation);
* existence of the preimage: on `H` it is `fwdMapInv`; below `ℝ` by conjugation; on `ℝ` as a limit
  point of preimages from `H` (compactness, Leo's uniform displacement
  `R18.exists_norm_fwdMapInv_sub_le`);
* holomorphy: `f` is a local left inverse of `fwdMap` (`HasStrictDerivAt.to_local_left_inverse`,
  injectivity `GB8.injOn_fwdMap_of_alive`);
* `f` commutes with conjugation, is real on `ℝ` with real derivative, and moves points by at most
  `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_3F

open QuantumZipper

/-- A point alive at time `T`. -/
def Alive (W : ℝ → ℝ) (T : ℝ) (z : ℂ) : Prop := ∃ u, IsForwardSol W z T u

variable {W : ℝ → ℝ} {T : ℝ}

theorem alive_conj {z : ℂ} (h : Alive W T z) : Alive W T (conj z) :=
  ⟨_, F1.isForwardSol_conj h.choose_spec⟩

theorem fwdMap_conj (hT : 0 ≤ T) {z : ℂ} (h : Alive W T z) :
    fwdMap W T (conj z) = conj (fwdMap W T z) := by
  obtain ⟨u, hu⟩ := h
  rw [F1.fwdMap_eq_of_isForwardSol (F1.isForwardSol_conj hu) ⟨hT, le_rfl⟩,
    F1.fwdMap_eq_of_isForwardSol hu ⟨hT, le_rfl⟩]

/-- **Points of large modulus are alive.** -/
theorem alive_large (hW : Continuous W) (hT : 0 ≤ T) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ z : ℂ, X < ‖z‖ → Alive W T z := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hW.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hMa : ∀ t ∈ Icc (0 : ℝ) T, |W t| ≤ M := fun t ht => by
    rw [← Real.norm_eq_abs]; exact hM t ht
  rcases hT.lt_or_eq with hTp | hT0
  · refine ⟨M + 3 * Real.sqrt T + 1, by positivity, fun z hz => ?_⟩
    have hH : ∀ z : ℂ, 0 < z.im → M + 3 * Real.sqrt T + 1 < ‖z‖ → Alive W T z := fun z hzi hz =>
      exists_isForwardSol_of_not_mem_fwdHull hT hzi fun hK => by
        have := CaraR.fwdHull_subset_closedBall hW hTp hMa hK
        rw [mem_closedBall, dist_zero_right] at this
        linarith
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · have h := alive_conj (hH (conj z) (by rw [conj_im]; linarith) (by rwa [norm_conj]))
      rwa [conj_conj] at h
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hi])
      rw [hz'] at hz ⊢
      rw [Complex.norm_real, Real.norm_eq_abs] at hz
      rcases le_or_gt 0 z.re with hr | hr
      · rw [abs_of_nonneg hr] at hz
        obtain ⟨v, hv, -⟩ := InteractingSLE.LP.LP3.exists_isForwardSol_of_forall_add_le hW hT
          one_pos (x := z.re) fun t ht => by
            have h1 := hMa t ht
            have h2 := le_abs_self (W t)
            nlinarith [Real.sqrt_nonneg T]
        exact ⟨v, hv⟩
      · rw [abs_of_neg hr] at hz
        obtain ⟨v, hv, -⟩ := InteractingSLE.LP.LP3.exists_isForwardSol_of_forall_le_sub hW hT
          one_pos (x := z.re) fun t ht => by
            have h1 := hMa t ht
            have h2 := neg_abs_le (W t)
            nlinarith [Real.sqrt_nonneg T]
        exact ⟨v, hv⟩
    · exact hH z hi hz
  · subst hT0
    refine ⟨M + 1, by positivity, fun z hz =>
      InteractingSLE.Exist.StagedLaw.exists_isForwardSol_zero_iff.2 fun h => ?_⟩
    have h1 := hMa 0 ⟨le_rfl, le_rfl⟩
    rw [h, Complex.norm_real, Real.norm_eq_abs] at hz
    linarith

theorem isOpen_far (X : ℝ) : IsOpen {z : ℂ | X < ‖z‖} := isOpen_lt continuous_const continuous_norm

/-- **Preimages of far points.** -/
theorem exists_pre (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) :
    ∃ X C R : ℝ, 0 ≤ X ∧ 0 ≤ C ∧ X + C < R ∧ (∀ z, X < ‖z‖ → Alive W T z) ∧
      ∀ w : ℂ, R < ‖w‖ → ∃ z, X < ‖z‖ ∧ fwdMap W T z = w ∧ ‖z - w‖ ≤ C := by
  obtain ⟨X, hX0, hX⟩ := alive_large hW hT
  obtain ⟨C₀, hC₀⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 hT
  set C := max C₀ 0
  have hC : ∀ u ∈ H, ‖fwdMapInv W T u - u‖ ≤ C := fun u hu => (hC₀ u hu).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨X, C, X + C + 2, hX0, hC0, by linarith, hX, fun w hw => ?_⟩
  have up : ∀ w : ℂ, 0 < w.im → X + C < ‖w‖ →
      ∃ z, X < ‖z‖ ∧ fwdMap W T z = w ∧ ‖z - w‖ ≤ C := fun w hwi hw => by
    refine ⟨fwdMapInv W T w, ?_, RS.fwdMap_fwdMapInv hW hW0 hT hwi, hC w hwi⟩
    have h1 := hC w hwi
    have h2 := norm_sub_norm_le w (w - fwdMapInv W T w)
    rw [sub_sub_cancel, norm_sub_rev] at h2
    linarith
  rcases lt_trichotomy w.im 0 with hi | hi | hi
  · obtain ⟨z, hzX, hzw, hzC⟩ := up (conj w) (by rw [conj_im]; linarith) (by rw [norm_conj]; linarith)
    refine ⟨conj z, by rwa [norm_conj], ?_, ?_⟩
    · rw [fwdMap_conj hT (hX z hzX), hzw, conj_conj]
    · rw [← norm_conj, map_sub, conj_conj]
      exact hzC
  · -- a real point: a limit point of preimages from `H`
    set e : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
    have he_im : ∀ n, (w + e n).im = 1 / ((n : ℝ) + 1) := fun n => by
      simp only [e, add_im, hi, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero]
    have he_norm : ∀ n, ‖e n‖ ≤ 1 := fun n => by
      simp only [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
    have he0 : Tendsto e atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat).ofReal.mul_const I
      simpa [e] using h
    have hwn : ∀ n, X + C < ‖w + e n‖ := fun n => by
      have := norm_sub_norm_le w (-(e n))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith [he_norm n]
    choose z hzX hzw hzC using fun n => up (w + e n) (by rw [he_im]; positivity) (hwn n)
    have hzB : ∀ n, z n ∈ closedBall w (C + 1) := fun n => by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z n - w‖ = ‖(z n - (w + e n)) + e n‖ := by ring_nf
        _ ≤ ‖z n - (w + e n)‖ + ‖e n‖ := norm_add_le _ _
        _ ≤ C + 1 := add_le_add (hzC n) (he_norm n)
    obtain ⟨zs, -, φ, hφ, hlim⟩ := (isCompact_closedBall w (C + 1)).tendsto_subseq hzB
    have hwlim : Tendsto (fun n => w + e (φ n)) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.add (he0.comp hφ.tendsto_atTop)
    have hzsC : ‖zs - w‖ ≤ C := by
      have h := (hlim.sub hwlim).norm
      exact le_of_tendsto h (Eventually.of_forall fun n => hzC (φ n))
    have hzsX : X < ‖zs‖ := by
      have := norm_sub_norm_le w (w - zs)
      rw [sub_sub_cancel, norm_sub_rev] at this
      linarith
    have hU : ∀ z ∈ {z : ℂ | X < ‖z‖}, ∃ u, IsForwardSol W z T u := fun z hz => hX z hz
    have hcont : ContinuousAt (fwdMap W T) zs :=
      ((InteractingSLE.Supp8.GB8.differentiableOn_fwdMap_of_alive hW hT hU).differentiableAt
        ((isOpen_far X).mem_nhds hzsX)).continuousAt
    have h1 : Tendsto (fun n => fwdMap W T (z (φ n))) atTop (𝓝 (fwdMap W T zs)) :=
      hcont.tendsto.comp hlim
    have h2 : (fun n => fwdMap W T (z (φ n))) = fun n => w + e (φ n) := funext fun n => hzw (φ n)
    rw [h2] at h1
    exact ⟨zs, hzsX, tendsto_nhds_unique h1 hwlim, hzsC⟩
  · exact up w hi (by linarith)

/-- **The inverse Loewner map near infinity.** -/
theorem exists_extF (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) :
    ∃ (R C : ℝ) (f : ℂ → ℂ), 0 < R ∧ 0 ≤ C ∧
      (∀ w : ℂ, R < ‖w‖ → HasDerivAt f (Complex.exp (logDerivFwd W T (f w)))⁻¹ w) ∧
      (∀ w ∈ H, R < ‖w‖ → f w = fwdMapInv W T w) ∧
      (∀ w : ℂ, R < ‖w‖ → ‖f w - w‖ ≤ C) ∧
      (∀ w : ℂ, R < ‖w‖ → f (conj w) = conj (f w)) := by
  obtain ⟨X, C, R, hX0, hC0, hR, hX, hpre⟩ := exists_pre hW hW0 hT
  set U : Set ℂ := {z : ℂ | X < ‖z‖}
  have hU : ∀ z ∈ U, ∃ u, IsForwardSol W z T u := fun z hz => hX z hz
  have hinj := InteractingSLE.Supp8.GB8.injOn_fwdMap_of_alive hW hT hU
  have hdiff := InteractingSLE.Supp8.GB8.differentiableOn_fwdMap_of_alive hW hT hU
  classical
  set f : ℂ → ℂ := fun w =>
    if h : ∃ z, X < ‖z‖ ∧ fwdMap W T z = w ∧ ‖z - w‖ ≤ C then h.choose else w with hf
  have hspec : ∀ w : ℂ, R < ‖w‖ → X < ‖f w‖ ∧ fwdMap W T (f w) = w ∧ ‖f w - w‖ ≤ C :=
    fun w hw => by
      have h := hpre w hw
      simp only [hf, dif_pos h]
      exact h.choose_spec
  have huniq : ∀ w : ℂ, R < ‖w‖ → ∀ z ∈ U, fwdMap W T z = w → f w = z := fun w hw z hz hzw =>
    hinj (hspec w hw).1 hz ((hspec w hw).2.1.trans hzw.symm)
  have hR0 : 0 < R := by linarith
  refine ⟨R, C, f, hR0, hC0, fun w hw => ?_, fun w hwH hw => ?_, fun w hw => (hspec w hw).2.2,
    fun w hw => ?_⟩
  · obtain ⟨hzX, hzw, -⟩ := hspec w hw
    set z0 := f w
    obtain ⟨u, hu⟩ := hX z0 hzX
    obtain ⟨δ, hδ, hlow, hzz⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu hT
    have hd : HasDerivAt (fwdMap W T) (Complex.exp (logDerivFwd W T z0)) z0 :=
      InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc hW hu hδ hlow hzz ⟨hT, le_rfl⟩
    have han : AnalyticAt ℂ (fwdMap W T) z0 := hdiff.analyticAt ((isOpen_far X).mem_nhds hzX)
    have hs : HasStrictDerivAt (fwdMap W T) (Complex.exp (logDerivFwd W T z0)) z0 := by
      have := han.hasStrictDerivAt
      rwa [hd.deriv] at this
    have hleft : ∀ᶠ z in 𝓝 z0, f (fwdMap W T z) = z := by
      have h1 : ∀ᶠ z in 𝓝 z0, R < ‖fwdMap W T z‖ := by
        have := hd.continuousAt.eventually ((isOpen_far R).mem_nhds (by rw [hzw]; exact hw))
        exact this
      filter_upwards [h1, (isOpen_far X).mem_nhds hzX] with z hz1 hz2
      exact huniq _ hz1 z hz2 rfl
    have := hs.to_local_left_inverse (Complex.exp_ne_zero _) hleft
    rw [hzw] at this
    exact this.hasDerivAt
  · have hmem : fwdMapInv W T w ∈ H \ fwdHull W T := RS.fwdMapInv_mem_compl_fwdHull hW hW0 hT hwH
    have hA : Alive W T (fwdMapInv W T w) := exists_isForwardSol_of_not_mem_fwdHull hT hmem.1 hmem.2
    have hinjA := InteractingSLE.Supp8.GB8.injOn_fwdMap_of_alive hW hT
      (U := {z : ℂ | Alive W T z}) fun z hz => hz
    exact hinjA (hX _ (hspec w hw).1) hA
      ((hspec w hw).2.1.trans (RS.fwdMap_fwdMapInv hW hW0 hT hwH).symm)
  · have hw' : R < ‖conj w‖ := by rwa [norm_conj]
    obtain ⟨hzX, hzw, -⟩ := hspec w hw
    refine huniq (conj w) hw' (conj (f w)) (by show X < ‖conj (f w)‖; rwa [norm_conj]) ?_
    rw [fwdMap_conj hT (hX _ hzX), hzw]

end IGBlueprint.Lib.N37_3F
