import IGBlueprint.Lib.PlaneCover
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weak partials near a bank and the reflected cutoff

Standard facts on weak derivatives in the strip `Sopen = {0 < im < π}`, used for node 10.2
(and reusable for 39.1):

* `bdry`: for `f` continuous on the closed strip with a weak partial `g` on the open strip, and a
  test `ψ` on the whole of `ℂ` with `(Im w) f ψ = 0` on both banks,
  `|∫_S f ∂_w ψ| ≤ ∫_S |g| |ψ|` (cut off near the banks, uniform continuity of `f ψ`).
  This form needs no measurability of `g` beyond that of `g²`.
* `V b f`: the cutoff reflected across the bank `im = b` (`b = 0` or `π`), extended by zero; it
  is continuous when `f` vanishes on the other bank (`cont_V`).
* `gsq_le`, `int_gsq_le`: the mollified reflection has `∫ |∇ u|² ≤ 2 ∫_S (g² + h²)`.
* `poincare`: `∫ u² ≤ 4 L² ∫ (∂_y u)²` for smooth `u` supported in `|im - b| ≤ L`.
* `main`: a smooth cutoff on `ℂ`, at least one where `f = 1`, with `∫ v² + E ≤ 808 · cost`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped Real Convolution Classical

namespace IGBlueprint.Lib.WeakReflect

open IGBlueprint Real

/-! ### The strip and boxes -/

theorem mem_Sclosed {z : ℂ} : z ∈ Sclosed ↔ 0 ≤ z.im ∧ z.im ≤ π := Iff.rfl

theorem mem_Sopen {z : ℂ} : z ∈ Sopen ↔ 0 < z.im ∧ z.im < π := Iff.rfl

theorem isOpen_Sopen : IsOpen Sopen := (isOpen_Ioo (a := (0 : ℝ)) (b := π)).preimage Complex.continuous_im

theorem mS : MeasurableSet Sopen := isOpen_Sopen.measurableSet

theorem Sopen_sub : Sopen ⊆ Sclosed := fun _ hz =>
  mem_Sclosed.2 ⟨(mem_Sopen.1 hz).1.le, (mem_Sopen.1 hz).2.le⟩

theorem isClosed_Sclosed : IsClosed Sclosed :=
  (isClosed_Icc (a := (0 : ℝ)) (b := π)).preimage Complex.continuous_im

theorem pts : points SWin = Sopen := isOpen_Sopen.interior_eq

theorem vol_box (s t : Set ℝ) :
    volume (Complex.re ⁻¹' s ∩ Complex.im ⁻¹' t) = volume s * volume t := by
  have e : Complex.re ⁻¹' s ∩ Complex.im ⁻¹' t =
      Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by ext z; simp
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

theorem box_real {R a c : ℝ} (hR : 0 ≤ R) (hac : a ≤ c) :
    volume.real (Complex.re ⁻¹' Icc (-R) R ∩ Complex.im ⁻¹' Icc a c) = 2 * R * (c - a) := by
  rw [measureReal_def, vol_box, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
  ring

theorem lines_null (t : Set ℝ) (ht : t.Finite) : volume (Complex.im ⁻¹' t) = 0 := by
  have h := vol_box univ t
  rw [preimage_univ, univ_inter, ht.measure_zero, mul_zero] at h
  exact h

def K (R : ℝ) : Set ℂ := Complex.re ⁻¹' Icc (-R) R ∩ Complex.im ⁻¹' Icc 0 π

theorem isCompact_K (R : ℝ) : IsCompact (K R) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im))
    ((isBounded_closedBall (x := (0 : ℂ)) (r := |R| + π)).subset fun z hz => ?_)
  rw [mem_closedBall, dist_zero_right]
  have h1 : |z.re| ≤ R := abs_le.2 hz.1
  have h2 : |z.im| ≤ π := abs_le.2 ⟨by linarith [hz.2.1, pi_pos], hz.2.2⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z, le_abs_self R]

theorem K_sub (R : ℝ) : K R ⊆ Sclosed := fun _ hz => mem_Sclosed.2 hz.2

theorem mem_K {R : ℝ} {z : ℂ} (hz : z ∈ Sclosed) (h : |z.re| ≤ R) : z ∈ K R :=
  ⟨abs_le.1 h, mem_Sclosed.1 hz⟩

theorem intS {f G : ℂ → ℝ} (hf : ContinuousOn f Sclosed) (hG : Continuous G)
    (hGc : HasCompactSupport G) : IntegrableOn (fun z => f z * G z) Sopen := by
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall 0
  have h1 : IntegrableOn (fun z => f z * G z) (K R) :=
    ((hf.mono (K_sub R)).mul hG.continuousOn).integrableOn_compact (isCompact_K R)
  refine h1.of_forall_diff_eq_zero mS fun z hz => ?_
  have hzK : ¬ |z.re| ≤ R := fun h => hz.2 (mem_K (Sopen_sub hz.1) h)
  have hz' : z ∉ tsupport G := fun h => by
    have h2 := hR h
    rw [mem_closedBall, dist_zero_right] at h2
    exact hzK ((Complex.abs_re_le_norm z).trans h2)
  rw [image_eq_zero_of_notMem_tsupport hz', mul_zero]

theorem intG {g G : ℂ → ℝ} (hg : IntegrableOn (fun z => g z ^ 2) Sopen) (hG : Continuous G)
    (hGc : HasCompactSupport G) : IntegrableOn (fun z => |g z| * G z) Sopen := by
  have hG2 : Integrable (fun z => G z ^ 2) := (hG.pow 2).integrable_of_hasCompactSupport
    (PlaneCover.hasCompactSupport_of_le hGc fun z hz => by simp [hz])
  have hm : AEStronglyMeasurable (fun z => |g z|) (volume.restrict Sopen) := by
    have e : (fun z => |g z|) = fun z => Real.sqrt (g z ^ 2) :=
      funext fun z => (Real.sqrt_sq_eq_abs _).symm
    rw [e]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable
  refine Integrable.mono' (hg.add hG2.integrableOn) (hm.mul hG.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  show ‖|g z| * G z‖ ≤ g z ^ 2 + G z ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  nlinarith [sq_abs (g z), sq_abs (G z), sq_nonneg (|g z| - |G z|), abs_nonneg (g z),
    abs_nonneg (G z)]

/-! ### Cutting off near the banks -/

theorem dT : ∃ D : ℝ, 0 < D ∧ ∀ s, |deriv smoothTransition s| ≤ D ∧
    (s < 0 ∨ 1 < s → deriv smoothTransition s = 0) := by
  have hz : ∀ s : ℝ, s < 0 ∨ 1 < s → deriv smoothTransition s = 0 := by
    rintro s (hs | hs)
    · have e : smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds hs).mono fun t ht => smoothTransition.zero_of_nonpos ht.le
      rw [e.deriv_eq, deriv_const]
    · have e : smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds hs).mono fun t ht => smoothTransition.one_of_one_le ht.le
      rw [e.deriv_eq, deriv_const]
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := ⊤)).continuous_deriv (by exact_mod_cast le_top)
  have hcs : HasCompactSupport (deriv smoothTransition) :=
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => hz s (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs; exact hs)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun s =>
    ⟨(by simpa using hC s : |deriv smoothTransition s| ≤ C).trans (le_max_left _ _), hz s⟩⟩

/-- Equal to one on `[2ε, π - 2ε]`, zero off `(ε, π - ε)`. -/
def cut (ε t : ℝ) : ℝ := smoothTransition (t / ε - 1) * smoothTransition ((π - t) / ε - 1)

theorem cut_mem (ε t : ℝ) : 0 ≤ cut ε t ∧ cut ε t ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem cut_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε ∨ π - ε ≤ t) : cut ε t = 0 := by
  unfold cut
  rcases ht with ht | ht
  · rw [smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact ht), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := (π - t) / ε - 1)
      (by rw [sub_nonpos, div_le_one hε]; linarith), mul_zero]

theorem cut_one {ε t : ℝ} (hε : 0 < ε) (h1 : 2 * ε ≤ t) (h2 : t ≤ π - 2 * ε) : cut ε t = 1 := by
  unfold cut
  rw [smoothTransition.one_of_one_le (x := t / ε - 1)
      (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith),
    smoothTransition.one_of_one_le (x := (π - t) / ε - 1)
      (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith), mul_one]

theorem contDiff_cut (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut ε) := by
  unfold cut
  exact (smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)).mul
    (smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const ε).sub contDiff_const))

theorem hasDerivAt_cut (ε t : ℝ) : HasDerivAt (cut ε)
    (deriv smoothTransition (t / ε - 1) * (1 / ε) * smoothTransition ((π - t) / ε - 1) +
      smoothTransition (t / ε - 1) * (deriv smoothTransition ((π - t) / ε - 1) * (-1 / ε))) t := by
  have hd : ∀ s, HasDerivAt smoothTransition (deriv smoothTransition s) s := fun s =>
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t / ε - 1) (1 / ε) t :=
    ((hasDerivAt_id' t).div_const ε).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => (π - t) / ε - 1) (-1 / ε) t :=
    (((hasDerivAt_id' t).const_sub π).div_const ε).sub_const 1
  exact ((hd _).comp t h1).mul ((hd _).comp t h2)

theorem aux_bound {a c A B D ε : ℝ} (hε : 0 < ε) (ha : |a| ≤ D) (hc : |c| ≤ D) (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    |a * (1 / ε) * B + A * (c * (-1 / ε))| ≤ 2 * D / ε := by
  rw [show a * (1 / ε) * B + A * (c * (-1 / ε)) = (a * B - A * c) / ε by ring, abs_div,
    abs_of_pos hε]
  refine (div_le_div_iff_of_pos_right hε).2 ?_
  have h1 : |a * B| ≤ D := by
    rw [abs_mul, abs_of_nonneg hB0]; nlinarith [abs_nonneg a, mul_le_mul_of_nonneg_left hB1 (abs_nonneg a)]
  have h2 : |A * c| ≤ D := by
    rw [abs_mul, abs_of_nonneg hA0]; nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_right hA1 (abs_nonneg c)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem dcut {ε : ℝ} (hε : 0 < ε) {D : ℝ} (hD : ∀ s, |deriv smoothTransition s| ≤ D ∧
    (s < 0 ∨ 1 < s → deriv smoothTransition s = 0)) (t : ℝ) :
    |deriv (cut ε) t| ≤ 2 * D / ε ∧
      (deriv (cut ε) t ≠ 0 → (ε ≤ t ∧ t ≤ 2 * ε) ∨ (π - 2 * ε ≤ t ∧ t ≤ π - ε)) := by
  rw [(hasDerivAt_cut ε t).deriv]
  refine ⟨aux_bound hε (hD _).1 (hD _).1 (smoothTransition.nonneg _) (smoothTransition.le_one _)
    (smoothTransition.nonneg _) (smoothTransition.le_one _), fun hne => ?_⟩
  by_cases ha : deriv smoothTransition (t / ε - 1) = 0
  · by_cases hc : deriv smoothTransition ((π - t) / ε - 1) = 0
    · exact (hne (by rw [ha, hc]; ring)).elim
    · right
      have h := mt (hD _).2 hc
      push_neg at h
      obtain ⟨h1, h2⟩ := h
      rw [sub_nonneg, le_div_iff₀ hε] at h1
      rw [sub_le_iff_le_add, div_le_iff₀ hε] at h2
      constructor <;> linarith
  · left
    have h := mt (hD _).2 ha
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    rw [sub_nonneg, le_div_iff₀ hε] at h1
    rw [sub_le_iff_le_add, div_le_iff₀ hε] at h2
    constructor <;> linarith

theorem abs_comb {c c' X Y M η L : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc' : |c'| ≤ L)
    (hX : |X| ≤ M) (hY : |Y| ≤ η) : |(1 - c) * X - c' * Y| ≤ M + L * η := by
  have hP : |(1 - c) * X| ≤ M := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)]
    nlinarith [mul_nonneg hc0 (abs_nonneg X)]
  have hQ : |c' * Y| ≤ L * η := by
    rw [abs_mul]; exact mul_le_mul hc' hY (abs_nonneg _) ((abs_nonneg _).trans hc')
  rw [abs_le] at hP hQ ⊢
  constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]

/-- **Weak partials up to the banks.** -/
theorem bdry {f g : ℂ → ℝ} {w : ℂ} (hf : ContinuousOn f Sclosed) (hg : WeakPartial SWin f g w)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hb : ∀ z ∈ Sclosed, (z.im = 0 ∨ z.im = π) → w.im * (f z * ψ z) = 0) :
    |∫ z in Sopen, f z * fderiv ℝ ψ z w| ≤ ∫ z in Sopen, |g z| * |ψ z| := by
  obtain ⟨D, hD0, hD⟩ := dT
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 1 with hRdef
  have hR : 0 < R := lt_max_of_lt_right one_pos
  have hout : ∀ z : ℂ, R < |z.re| → ψ z = 0 ∧ fderiv ℝ ψ z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport ψ := fun h => by
      have h1 := hR₀ h
      rw [mem_closedBall, dist_zero_right] at h1
      linarith [Complex.abs_re_le_norm z, le_max_left R₀ 1]
    exact ⟨image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz'⟩
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψ1 : Continuous fun z => fderiv ℝ ψ z w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ1c : HasCompactSupport fun z => fderiv ℝ ψ z w :=
    PlaneCover.hasCompactSupport_of_le (hψc.fderiv (𝕜 := ℝ)) fun z hz => by simp [hz]
  obtain ⟨M, hM⟩ := (isCompact_K R).exists_bound_of_continuousOn
    ((hf.mono (K_sub R)).mul hψ1.continuousOn)
  set M' := max M 0 with hM'def
  have hM' : 0 ≤ M' := le_max_right _ _
  have huc := (isCompact_K R).uniformContinuousOn_of_continuous
    (continuousOn_const.mul ((hf.mono (K_sub R)).mul hψ.continuous.continuousOn) :
      ContinuousOn (fun z => w.im * (f z * ψ z)) (K R))
  rw [Metric.uniformContinuousOn_iff] at huc
  have hsmall : ∀ η > 0, ∃ δ > 0, ∀ z ∈ Sclosed, (z.im < δ ∨ π - δ < z.im) →
      |w.im * (f z * ψ z)| ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hδF⟩ := huc η hη
    refine ⟨δ, hδ, fun z hz hzb => ?_⟩
    by_cases hre : R < |z.re|
    · rw [(hout z hre).1, mul_zero, mul_zero, abs_zero]; exact hη.le
    have hzK : z ∈ K R := mem_K hz (not_lt.1 hre)
    have key : ∀ y : ℝ, (y = 0 ∨ y = π) → |z.im - y| < δ → |w.im * (f z * ψ z)| ≤ η := by
      intro y hy hzy
      have hy' : (⟨z.re, y⟩ : ℂ) ∈ Sclosed := by
        rw [mem_Sclosed]; rcases hy with rfl | rfl <;> exact ⟨by simp [pi_pos.le], by simp [pi_pos.le]⟩
      have hz'K : (⟨z.re, y⟩ : ℂ) ∈ K R := mem_K hy' (not_lt.1 hre)
      have h0 := hb _ hy' hy
      have hd : dist z ⟨z.re, y⟩ < δ := by
        rw [Complex.dist_of_re_eq (z := z) (w := ⟨z.re, y⟩) rfl, Real.dist_eq]; exact hzy
      have h3 : dist (w.im * (f z * ψ z)) (w.im * (f ⟨z.re, y⟩ * ψ ⟨z.re, y⟩)) < η :=
        hδF z hzK _ hz'K hd
      rw [Real.dist_eq, h0, sub_zero] at h3
      exact h3.le
    rcases hzb with h | h
    · exact key 0 (Or.inl rfl) (by rw [sub_zero, abs_of_nonneg (mem_Sclosed.1 hz).1]; exact h)
    · exact key π (Or.inr rfl)
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [(mem_Sclosed.1 hz).2])]; linarith)
  refine le_of_forall_pos_le_add fun δ' hδ' => ?_
  set η := δ' / (32 * R * D) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hsm⟩ := hsmall η hη
  set ε := min (δ / 4) (min (π / 8) (δ' / (16 * R * (M' + 1)))) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ δ / 4 := min_le_left _ _
  have hε2 : ε ≤ π / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ δ' / (16 * R * (M' + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hdc := dcut hε hD
  have hoff : ∀ z, z ∉ Sopen → cut ε z.im = 0 ∧ deriv (cut ε) z.im = 0 := by
    intro z hz
    have h : z.im ≤ 0 ∨ π ≤ z.im := by
      by_contra h; push_neg at h; exact hz (mem_Sopen.2 ⟨h.1, h.2⟩)
    refine ⟨cut_zero hε (h.imp (fun h => by linarith) (fun h => by linarith)), ?_⟩
    by_contra hne
    rcases (hdc z.im).2 hne with h' | h' <;> rcases h with h | h <;>
      linarith [h'.1, h'.2, pi_pos]
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => cut ε z.im) :=
    (contDiff_cut ε).comp Complex.imCLM.contDiff
  have hsupp : tsupport (fun z : ℂ => ψ z * cut ε z.im) ⊆ (SWin : Set ℂ) := by
    have h1 : tsupport (fun z : ℂ => ψ z * cut ε z.im) ⊆ Complex.im ⁻¹' Icc ε (π - ε) := by
      refine closure_minimal (fun z hz => ?_) (isClosed_Icc.preimage Complex.continuous_im)
      by_contra hn
      apply hz
      rw [mem_preimage, mem_Icc, not_and_or, not_le, not_le] at hn
      show ψ z * cut ε z.im = 0
      rw [cut_zero hε (hn.imp le_of_lt le_of_lt), mul_zero]
    refine h1.trans fun z hz => ?_
    show z ∈ interior Sopen
    rw [isOpen_Sopen.interior_eq]
    exact mem_Sopen.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let φ : Test SWin := ⟨fun z => ψ z * cut ε z.im, hψ.mul hχc, hψc.mul_right, hsupp⟩
  have hφ : (⇑φ : ℂ → ℝ) = fun z => ψ z * cut ε z.im := rfl
  have hid : ∫ z, f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w =
      -∫ z, g z * (ψ z * cut ε z.im) := hg.2 φ
  have hder : ∀ z, fderiv ℝ (fun z => ψ z * cut ε z.im) z w =
      ψ z * (deriv (cut ε) z.im * w.im) + cut ε z.im * fderiv ℝ ψ z w := by
    intro z
    have h1 : HasFDerivAt (fun z : ℂ => cut ε z.im) (deriv (cut ε) z.im • Complex.imCLM) z :=
      (hasDerivAt_cut ε z.im).differentiableAt.hasDerivAt.comp_hasFDerivAt z
        Complex.imCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z => ψ z * cut ε z.im)
        (ψ z • (deriv (cut ε) z.im • Complex.imCLM) + cut ε z.im • fderiv ℝ ψ z) z :=
      (hψd z).hasFDerivAt.mul h1
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.imCLM_apply,
      smul_eq_mul]
  have hint1 : IntegrableOn (fun z => f z * fderiv ℝ ψ z w) Sopen := intS hf hψ1 hψ1c
  have hint2 : IntegrableOn (fun z => f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w) Sopen :=
    intS hf (((hψ.mul hχc).continuous_fderiv (by simp)).clm_apply continuous_const)
      (PlaneCover.hasCompactSupport_of_le (F := fderiv ℝ (fun z => ψ z * cut ε z.im))
        ((hψc.mul_right (f' := fun z : ℂ => cut ε z.im)).fderiv
        (𝕜 := ℝ)) fun z hz => by simp [hz])
  have hF2 : ∫ z in Sopen, f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w =
      ∫ z, f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [hder z, (hoff z hz).1, (hoff z hz).2]; ring
  -- the energy term
  have hgS : IntegrableOn (fun z => g z ^ 2) Sopen := by have := hg.1; rwa [pts] at this
  have hgψ : IntegrableOn (fun z => |g z| * |ψ z|) Sopen :=
    intG hgS hψ.continuous.abs (PlaneCover.hasCompactSupport_of_le hψc fun z hz => by simp [hz])
  have hgb : |∫ z, g z * (ψ z * cut ε z.im)| ≤ ∫ z in Sopen, |g z| * |ψ z| := by
    rw [← integral_indicator mS, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hgψ.integrable_indicator mS)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Sopen
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (cut_mem ε z.im).1]
      have h1 := (cut_mem ε z.im).2
      have h0 : 0 ≤ |g z| * |ψ z| := by positivity
      nlinarith [abs_nonneg (g z), abs_nonneg (ψ z), mul_le_mul_of_nonneg_left h1 h0]
    · rw [indicator_of_notMem hz, (hoff z hz).1]; simp
  -- the boundary layer
  set A1 := Complex.re ⁻¹' Icc (-R) R ∩ Complex.im ⁻¹' Icc 0 (2 * ε) with hA1def
  set A2 := Complex.re ⁻¹' Icc (-R) R ∩ Complex.im ⁻¹' Icc (π - 2 * ε) π with hA2def
  set κ := M' + 2 * D / ε * η with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hA1 : MeasurableSet A1 := (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Icc.preimage Complex.measurable_im)
  have hA2 : MeasurableSet A2 := (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Icc.preimage Complex.measurable_im)
  have hv1 : volume A1 ≠ ⊤ := by
    rw [hA1def, vol_box, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hv2 : volume A2 ≠ ⊤ := by
    rw [hA2def, vol_box, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hi1 : Integrable (A1.indicator fun _ => κ) := (integrableOn_const hv1).integrable_indicator hA1
  have hi2 : Integrable (A2.indicator fun _ => κ) := (integrableOn_const hv2).integrable_indicator hA2
  have hBi : Integrable (fun z => A1.indicator (fun _ => κ) z + A2.indicator (fun _ => κ) z) :=
    hi1.add hi2
  have hB0 : ∀ z, 0 ≤ A1.indicator (fun _ => κ) z + A2.indicator (fun _ => κ) z := fun z =>
    add_nonneg (indicator_nonneg (fun _ _ => hκ) _) (indicator_nonneg (fun _ _ => hκ) _)
  have hBint : ∫ z, (A1.indicator (fun _ => κ) z + A2.indicator (fun _ => κ) z) =
      8 * R * ε * M' + 16 * R * D * η := by
    rw [integral_add hi1 hi2, integral_indicator_const _ hA1, integral_indicator_const _ hA2,
      hA1def, hA2def, box_real hR.le (by linarith), box_real hR.le (by linarith), smul_eq_mul,
      smul_eq_mul, hκdef]
    field_simp
    ring
  have hΔ : |∫ z in Sopen, (f z * fderiv ℝ ψ z w -
      f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w)| ≤ 8 * R * ε * M' + 16 * R * D * η := by
    rw [← hBint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hBi.integrableOn ((ae_restrict_iff' mS).2
      (Eventually.of_forall fun z hz => ?_))).trans (setIntegral_le_integral hBi
        (Eventually.of_forall hB0))
    rw [Real.norm_eq_abs, show f z * fderiv ℝ ψ z w - f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w =
      (1 - cut ε z.im) * (f z * fderiv ℝ ψ z w) - deriv (cut ε) z.im * (w.im * (f z * ψ z)) by
        rw [hder z]; ring]
    by_cases hre : R < |z.re|
    · rw [(hout z hre).1, (hout z hre).2, ContinuousLinearMap.zero_apply]
      simp only [mul_zero, sub_zero, abs_zero]
      exact hB0 z
    have hzK : z ∈ K R := mem_K (Sopen_sub hz) (not_lt.1 hre)
    by_cases hlo : z.im ≤ 2 * ε ∨ π - 2 * ε ≤ z.im
    · have hX : |f z * fderiv ℝ ψ z w| ≤ M' :=
        (by simpa using hM z hzK : |f z * fderiv ℝ ψ z w| ≤ M).trans (le_max_left _ _)
      have hY : |w.im * (f z * ψ z)| ≤ η := hsm z (Sopen_sub hz)
        (hlo.imp (fun h => by linarith) (fun h => by linarith))
      refine (abs_comb (cut_mem ε z.im).1 (cut_mem ε z.im).2 (hdc z.im).1 hX hY).trans ?_
      have hmem : A1.indicator (fun _ => κ) z + A2.indicator (fun _ => κ) z ≥ κ := by
        have hre' := abs_le.1 (not_lt.1 hre)
        rcases hlo with h | h
        · rw [indicator_of_mem (show z ∈ A1 from ⟨hre', (mem_Sopen.1 hz).1.le, h⟩)]
          linarith [indicator_nonneg (fun _ _ => hκ) z (s := A2)]
        · rw [indicator_of_mem (show z ∈ A2 from ⟨hre', h, (mem_Sopen.1 hz).2.le⟩)]
          linarith [indicator_nonneg (fun _ _ => hκ) z (s := A1)]
      linarith
    · push_neg at hlo
      have hc1 : cut ε z.im = 1 := cut_one hε hlo.1.le hlo.2.le
      have hc2 : deriv (cut ε) z.im = 0 := by
        by_contra hne
        rcases (hdc z.im).2 hne with h' | h' <;> linarith [h'.1, h'.2, hlo.1, hlo.2]
      rw [hc1, hc2]
      simp only [sub_self, zero_mul, sub_zero, abs_zero]
      exact hB0 z
  have hsplit : ∫ z in Sopen, f z * fderiv ℝ ψ z w =
      (∫ z in Sopen, f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w) +
        ∫ z in Sopen, (f z * fderiv ℝ ψ z w - f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w) := by
    rw [integral_sub hint1 hint2]; ring
  have hfin1 : 8 * R * ε * M' ≤ δ' / 2 := by
    have h3 : ε * (16 * R * (M' + 1)) ≤ δ' := (le_div_iff₀ (by positivity)).1 hε3
    nlinarith [mul_pos hR hε]
  have hfin2 : 16 * R * D * η = δ' / 2 := by rw [hηdef]; field_simp; ring
  rw [hsplit, hF2, hid]
  calc |-(∫ z, g z * (ψ z * cut ε z.im)) + ∫ z in Sopen, (f z * fderiv ℝ ψ z w -
        f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w)|
      ≤ |-(∫ z, g z * (ψ z * cut ε z.im))| + |∫ z in Sopen, (f z * fderiv ℝ ψ z w -
        f z * fderiv ℝ (fun z => ψ z * cut ε z.im) z w)| := abs_add_le _ _
    _ ≤ (∫ z in Sopen, |g z| * |ψ z|) + (8 * R * ε * M' + 16 * R * D * η) := by
        rw [abs_neg]; exact add_le_add hgb hΔ
    _ ≤ (∫ z in Sopen, |g z| * |ψ z|) + δ' := by linarith

/-! ### Reflection across the bank `im = b` -/

def τ (b : ℝ) (z : ℂ) : ℂ := (starRingEnd ℂ) z + ((2 * b : ℝ) : ℂ) * Complex.I

@[simp] theorem τ_re (b : ℝ) (z : ℂ) : (τ b z).re = z.re := by
  simp only [τ, Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

@[simp] theorem τ_im (b : ℝ) (z : ℂ) : (τ b z).im = 2 * b - z.im := by
  simp only [τ, Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem τ_τ (b : ℝ) (z : ℂ) : τ b (τ b z) = z :=
  Complex.ext (by rw [τ_re, τ_re]) (by rw [τ_im, τ_im]; ring)

theorem τ_fix {b : ℝ} {z : ℂ} (h : z.im = b) : τ b z = z :=
  Complex.ext (τ_re b z) (by rw [τ_im]; linarith)

theorem cont_τ (b : ℝ) : Continuous (τ b) := by
  unfold τ; exact Complex.continuous_conj.add continuous_const

def τH (b : ℝ) : ℂ ≃ₜ ℂ where
  toFun := τ b
  invFun := τ b
  left_inv := τ_τ b
  right_inv := τ_τ b
  continuous_toFun := cont_τ b
  continuous_invFun := cont_τ b

theorem τ_eq (b : ℝ) : τ b = fun z => (Complex.conjCLE : ℂ →L[ℝ] ℂ) z + ((2 * b : ℝ) : ℂ) * Complex.I := by
  funext z; simp [τ]

theorem mp_τ (b : ℝ) : MeasurePreserving (τ b) := by
  have h1 := Complex.conjLIE.measurePreserving
  have h2 := measurePreserving_add_right (volume : Measure ℂ) (((2 * b : ℝ) : ℂ) * Complex.I)
  have e : τ b = (fun x => x + ((2 * b : ℝ) : ℂ) * Complex.I) ∘ Complex.conjLIE := by
    funext z; simp [τ]
  rw [e]; exact h2.comp h1

theorem me_τ (b : ℝ) : MeasurableEmbedding (τ b) := (τH b).measurableEmbedding

theorem integral_τ (b : ℝ) (F : ℂ → ℝ) : ∫ z, F (τ b z) = ∫ z, F z :=
  (mp_τ b).integral_comp (me_τ b) F

theorem integrable_τ (b : ℝ) {F : ℂ → ℝ} (hF : Integrable F) : Integrable (fun z => F (τ b z)) :=
  ((mp_τ b).integrable_comp_emb (me_τ b)).2 hF

theorem contDiff_τ (b : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ b) := by
  rw [τ_eq]; exact (ContinuousLinearMap.contDiff _).add contDiff_const

theorem hasFDerivAt_τ (b : ℝ) (z : ℂ) :
    HasFDerivAt (τ b) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
  rw [τ_eq]
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.add_const _

theorem τ_notMem {b : ℝ} (hb : b = 0 ∨ b = π) {z : ℂ} (hz : z ∈ Sopen) : τ b z ∉ Sopen := by
  intro h
  rw [mem_Sopen, τ_im] at h
  rw [mem_Sopen] at hz
  rcases hb with rfl | rfl <;> linarith [h.1, h.2, hz.1, hz.2]

theorem bank_cases {b : ℝ} (hb : b = 0 ∨ b = π) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π)
    (hC : t ≤ b - π ∨ b + π ≤ t) : t = π - b := by
  rcases hb with rfl | rfl <;> rcases hC with h | h <;> linarith [pi_pos]

/-- The cutoff reflected across the bank `im = b`, extended by zero. -/
def V (b : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ Sclosed then f z else if τ b z ∈ Sclosed then f (τ b z) else 0

theorem V_eq {b : ℝ} {f : ℂ → ℝ} {z : ℂ} (hz : z ∈ Sclosed) : V b f z = f z := by simp [V, hz]

theorem V_supp {b : ℝ} (hb : b = 0 ∨ b = π) {f : ℂ → ℝ} {z : ℂ} (h : V b f z ≠ 0) :
    |z.im - b| ≤ π := by
  have hb' : 0 ≤ b ∧ b ≤ π := by rcases hb with rfl | rfl <;> constructor <;> linarith [pi_pos]
  unfold V at h
  split_ifs at h with h1 h2
  · rw [mem_Sclosed] at h1; rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · rw [mem_Sclosed, τ_im] at h2; rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  · exact absurd rfl h

theorem cont_V {f : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (hf : ContinuousOn f Sclosed)
    (hopp : ∀ z ∈ Sclosed, z.im = π - b → f z = 0) : Continuous (V b f) := by
  set C : Set ℂ := {z | z.im ≤ b - π} ∪ {z | b + π ≤ z.im} with hC
  have hCc : IsClosed C := (isClosed_le Complex.continuous_im continuous_const).union
    (isClosed_le continuous_const Complex.continuous_im)
  have hcl' : IsClosed (τ b ⁻¹' Sclosed) := isClosed_Sclosed.preimage (cont_τ b)
  have h1 : ContinuousOn (V b f) Sclosed := hf.congr fun z hz => V_eq hz
  have h2 : ContinuousOn (V b f) (τ b ⁻¹' Sclosed) := by
    refine (hf.comp (cont_τ b).continuousOn fun z hz => hz).congr fun z hz => ?_
    have hz2 : τ b z ∈ Sclosed := hz
    by_cases hz' : z ∈ Sclosed
    · have hzb : z.im = b := by
        rw [mem_Sclosed, τ_im] at hz2
        rw [mem_Sclosed] at hz'
        rcases hb with rfl | rfl <;> linarith [hz2.1, hz2.2, hz'.1, hz'.2]
      rw [V_eq hz', Function.comp_apply, τ_fix hzb]
    · simp [V, hz', hz2]
  have h3 : ContinuousOn (V b f) C := by
    refine (continuousOn_const (c := (0 : ℝ))).congr (fun z hz => ?_)
    show V b f z = 0
    have hz' : z.im ≤ b - π ∨ b + π ≤ z.im := hz
    unfold V
    split_ifs with h h'
    · exact hopp z h (bank_cases hb (mem_Sclosed.1 h).1 (mem_Sclosed.1 h).2 hz')
    · have hC' : (τ b z).im ≤ b - π ∨ b + π ≤ (τ b z).im := by
        rw [τ_im]
        rcases hz' with hz' | hz'
        · right; linarith
        · left; linarith
      exact hopp _ h' (bank_cases hb (mem_Sclosed.1 h').1 (mem_Sclosed.1 h').2 hC')
    · rfl
  have hU : Sclosed ∪ τ b ⁻¹' Sclosed ∪ C = univ := by
    refine eq_univ_of_forall fun z => ?_
    simp only [mem_union, mem_preimage, mem_Sclosed, τ_im, hC, mem_setOf_eq]
    rcases hb with rfl | rfl
    · rcases le_or_gt z.im (-π) with h | h
      · right; left; linarith
      rcases lt_or_ge z.im 0 with h' | h'
      · left; right; constructor <;> linarith
      rcases le_or_gt z.im π with h'' | h''
      · left; left; exact ⟨h', h''⟩
      · right; right; linarith
    · rcases le_or_gt z.im 0 with h | h
      · right; left; linarith
      rcases le_or_gt z.im π with h' | h'
      · left; left; exact ⟨h.le, h'⟩
      rcases le_or_gt z.im (2 * π) with h'' | h''
      · left; right; constructor <;> linarith
      · right; right; linarith
  have h := (h1.union_of_isClosed h2 isClosed_Sclosed hcl').union_of_isClosed h3
    (isClosed_Sclosed.union hcl') hCc
  rw [hU] at h
  exact continuousOn_univ.1 h

theorem hcs_V {f : ℂ → ℝ} {b B : ℝ} (hb : b = 0 ∨ b = π)
    (hB : ∀ z ∈ Sclosed, B < |z.re| → f z = 0) : HasCompactSupport (V b f) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (|B| + 3 * π)) fun z hz => ?_
  by_contra hne
  apply hz
  rw [mem_closedBall, dist_zero_right]
  have him : |z.im| ≤ 2 * π := by
    have := V_supp hb hne
    have hb' : 0 ≤ b ∧ b ≤ π := by rcases hb with rfl | rfl <;> constructor <;> linarith [pi_pos]
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  have hre : |z.re| ≤ B := by
    unfold V at hne
    split_ifs at hne with h1 h2
    · exact not_lt.1 fun h => hne (hB z h1 h)
    · exact not_lt.1 fun h => hne (hB _ h2 (by rwa [τ_re]))
    · exact absurd rfl hne
  linarith [Complex.norm_le_abs_re_add_abs_im z, le_abs_self B, pi_pos]

/-- `∫ V Φ` as two integrals over the open strip. -/
theorem refl_int {f : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (Φ : ℂ → ℝ)
    (h1 : IntegrableOn (fun z => f z * Φ z) Sopen)
    (h2 : IntegrableOn (fun z => f z * Φ (τ b z)) Sopen) :
    ∫ z, V b f z * Φ z = (∫ z in Sopen, f z * Φ z) + ∫ z in Sopen, f z * Φ (τ b z) := by
  have hN : volume (Complex.im ⁻¹' ({0, π, 2 * b, 2 * b - π} : Set ℝ)) = 0 :=
    lines_null _ ((((finite_singleton _).insert _).insert _).insert _)
  have hae : (fun z => V b f z * Φ z) =ᵐ[volume] fun z =>
      Sopen.indicator (fun z => f z * Φ z) z +
        Sopen.indicator (fun z => f z * Φ (τ b z)) (τ b z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with z hz
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hz
    obtain ⟨n0, nπ, n2b, n2bπ⟩ := hz
    by_cases hS : z ∈ Sclosed
    · have hzS : z ∈ Sopen := mem_Sopen.2 ⟨lt_of_le_of_ne (mem_Sclosed.1 hS).1 (Ne.symm n0),
        lt_of_le_of_ne (mem_Sclosed.1 hS).2 nπ⟩
      rw [V_eq hS, indicator_of_mem hzS, indicator_of_notMem (τ_notMem hb hzS), add_zero]
    · have hzS : z ∉ Sopen := fun h => hS (Sopen_sub h)
      rw [indicator_of_notMem hzS, zero_add]
      by_cases hτ : τ b z ∈ Sclosed
      · have hτS : τ b z ∈ Sopen := by
          rw [mem_Sclosed, τ_im] at hτ
          rw [mem_Sopen, τ_im]
          exact ⟨lt_of_le_of_ne hτ.1 (fun h => n2b (by linarith)),
            lt_of_le_of_ne hτ.2 (fun h => n2bπ (by linarith))⟩
        rw [indicator_of_mem hτS, τ_τ]
        simp [V, hS, hτ]
      · rw [indicator_of_notMem (fun h => hτ (Sopen_sub h))]
        simp [V, hS, hτ]
  rw [integral_congr_ae hae, integral_add (h1.integrable_indicator mS)
    (integrable_τ b (h2.integrable_indicator mS)), integral_indicator mS,
    integral_τ b (Sopen.indicator fun z => f z * Φ (τ b z)), integral_indicator mS]

/-! ### The mollified reflection -/

theorem dconv_le {f g : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (hf : ContinuousOn f Sclosed)
    (hopp : ∀ z ∈ Sclosed, z.im = π - b → f z = 0) (hV : Continuous (V b f))
    {w : ℂ} {s : ℝ} (hs : (starRingEnd ℂ) w = (s : ℂ) * w) (hs1 : s = 1 ∨ s = -1)
    (hsw : s = 1 → w.im = 0) (hg : WeakPartial SWin f g w) (φ : ContDiffBump (0 : ℂ)) (q : ℂ) :
    |fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f) q w| ≤
      ∫ y, (Sopen.indicator (fun z => |g z|) y + Sopen.indicator (fun z => |g z|) (τ b y)) *
        φ.normed volume (q - y) := by
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ.normed volume) := φ.contDiff_normed
  have hc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  obtain ⟨t, ht_eq⟩ : ∃ t : Test (⊤ : Window), t = PlaneCover.tst hρ hc q := ⟨_, rfl⟩
  have htapp : ∀ y, t y = φ.normed volume (q - y) := by rw [ht_eq]; intro y; rfl
  have htder : ∀ y, fderiv ℝ t y w = -(fderiv ℝ (φ.normed volume) (q - y) w) := by
    rw [ht_eq]; exact fun y => PlaneCover.fderiv_tst hρ hc q y w
  have ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) t := t.contDiff
  have htc : HasCompactSupport t := t.hasCompactSupport
  have htd : Differentiable ℝ t := ht.differentiable (by simp)
  have ht0 : ∀ y, 0 ≤ t y := fun y => by rw [htapp]; exact φ.nonneg_normed _
  have htτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => t (τ b y)) := ht.comp (contDiff_τ b)
  have htτc : HasCompactSupport (fun y => t (τ b y)) := htc.comp_homeomorph (τH b)
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => t y + s * t (τ b y)) :=
    ht.add (contDiff_const.mul htτ)
  have hψc : HasCompactSupport (fun y => t y + s * t (τ b y)) :=
    PlaneCover.hasCompactSupport_of_le (F := fun y => t y + t (τ b y)) (htc.add htτc)
      fun y hy => by
        have hy' : t y + t (τ b y) = 0 := hy
        have e1 : t y = 0 := by linarith [ht0 y, ht0 (τ b y)]
        have e2 : t (τ b y) = 0 := by linarith [ht0 y, ht0 (τ b y)]
        rw [e1, e2]; ring
  have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hψw : ∀ z, fderiv ℝ (fun y => t y + s * t (τ b y)) z w =
      fderiv ℝ t z w + fderiv ℝ t (τ b z) w := by
    intro z
    have h1 : HasFDerivAt (fun y => t (τ b y))
        ((fderiv ℝ t (τ b z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
      (htd (τ b z)).hasFDerivAt.comp z (hasFDerivAt_τ b z)
    have h2 : HasFDerivAt (fun y => t y + s * t (τ b y))
        (fderiv ℝ t z + s • (fderiv ℝ t (τ b z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
      (htd z).hasFDerivAt.add (h1.const_mul s)
    rw [h2.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hs,
      ← Complex.real_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hss, one_mul]
  have hdt : Continuous fun y => fderiv ℝ t y w :=
    (ht.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtc : HasCompactSupport fun y => fderiv ℝ t y w :=
    PlaneCover.hasCompactSupport_of_le (htc.fderiv (𝕜 := ℝ)) fun z hz => by simp [hz]
  have i1 : IntegrableOn (fun z => f z * fderiv ℝ t z w) Sopen := intS hf hdt hdtc
  have i2 : IntegrableOn (fun z => f z * fderiv ℝ t (τ b z) w) Sopen :=
    intS hf (hdt.comp (cont_τ b)) (hdtc.comp_homeomorph (τH b))
  have hfd : fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f) q w =
      -(∫ z in Sopen, f z * fderiv ℝ (fun y => t y + s * t (τ b y)) z w) := by
    rw [PlaneCover.fderiv_conv_apply hV hρ hc]
    have e1 : ∫ y, fderiv ℝ (φ.normed volume) (q - y) w * V b f y =
        -∫ y, V b f y * fderiv ℝ t y w := by
      rw [← integral_neg]; congr 1; funext y; rw [htder]; ring
    rw [e1, refl_int hb _ i1 i2, ← integral_add i1 i2]
    simp only [hψw, mul_add]
  have hbd := bdry hf hg hψ hψc (fun z hz hz0 => by
    beta_reduce
    rcases hs1 with rfl | rfl
    · rw [hsw rfl, zero_mul]
    by_cases hzb : z.im = b
    · rw [τ_fix hzb]; ring
    · have e : z.im = π - b := by
        rcases hb with rfl | rfl <;> rcases hz0 with h0 | h0 <;>
          first | exact absurd h0 hzb | linarith
      rw [hopp z hz e]; ring)
  have hgS : IntegrableOn (fun z => g z ^ 2) Sopen := by have := hg.1; rwa [pts] at this
  have j1 : IntegrableOn (fun z => |g z| * t z) Sopen := intG hgS t.continuous htc
  have j2 : IntegrableOn (fun z => |g z| * t (τ b z)) Sopen :=
    intG hgS (t.continuous.comp (cont_τ b)) htτc
  rw [hfd, abs_neg]
  refine hbd.trans ?_
  calc ∫ z in Sopen, |g z| * |t z + s * t (τ b z)|
      ≤ ∫ z in Sopen, (|g z| * t z + |g z| * t (τ b z)) := by
        refine setIntegral_mono_on (intG hgS hψ.continuous.abs
          (PlaneCover.hasCompactSupport_of_le hψc fun z hz => by simp [hz])) (j1.add j2) mS
          fun z _ => ?_
        have h1 : |t z + s * t (τ b z)| ≤ t z + t (τ b z) := by
          have a := ht0 z; have c := ht0 (τ b z)
          rw [abs_le]; rcases hs1 with rfl | rfl <;> constructor <;> linarith
        calc |g z| * |t z + s * t (τ b z)| ≤ |g z| * (t z + t (τ b z)) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |g z| * t z + |g z| * t (τ b z) := by ring
    _ = ∫ y, (Sopen.indicator (fun z => |g z|) y + Sopen.indicator (fun z => |g z|) (τ b y)) *
          φ.normed volume (q - y) := by
        rw [integral_add j1 j2, ← integral_indicator mS, ← integral_indicator mS,
          ← integral_τ b (Sopen.indicator fun z => |g z| * t (τ b z)),
          ← integral_add (j1.integrable_indicator mS) (integrable_τ b (j2.integrable_indicator mS))]
        congr 1; funext y
        simp only [indicator_mul_left, τ_τ, htapp, add_mul]

theorem sq_step {k : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π)
    (hk : IntegrableOn (fun z => k z ^ 2) Sopen) (φ : ContDiffBump (0 : ℂ)) (q : ℂ) {X : ℝ}
    (hX : |X| ≤ ∫ y, (Sopen.indicator (fun z => |k z|) y + Sopen.indicator (fun z => |k z|) (τ b y)) *
        φ.normed volume (q - y)) :
    X ^ 2 ≤ ∫ y, (Sopen.indicator (fun z => k z ^ 2) y +
      Sopen.indicator (fun z => k z ^ 2) (τ b y)) * φ.normed volume (q - y) := by
  set ρ := φ.normed volume with hρdef
  have hρc : Continuous ρ := (φ.contDiff_normed (n := 0)).continuous
  have hw0 : ∀ y, 0 ≤ ρ (q - y) := fun y => φ.nonneg_normed _
  have hwi : Integrable (fun y => ρ (q - y)) := φ.integrable_normed.comp_sub_left q
  have hw1 : ∫ y, ρ (q - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y => ρ y) volume q]; exact φ.integral_normed
  obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support φ.hasCompactSupport_normed
  have hwm : AEStronglyMeasurable (fun y => ρ (q - y)) volume :=
    (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ y ∂(volume : Measure ℂ), ‖ρ (q - y)‖ ≤ C := Eventually.of_forall fun y => hC _
  have hsq : ∀ y, (Sopen.indicator (fun z => |k z|) y + Sopen.indicator (fun z => |k z|) (τ b y)) ^ 2
      = Sopen.indicator (fun z => k z ^ 2) y + Sopen.indicator (fun z => k z ^ 2) (τ b y) := by
    intro y
    by_cases hy : y ∈ Sopen
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_notMem (τ_notMem hb hy),
        indicator_of_notMem (τ_notMem hb hy), add_zero, add_zero, sq_abs]
    · by_cases hy' : τ b y ∈ Sopen
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_mem hy',
          indicator_of_mem hy', zero_add, zero_add, sq_abs]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy',
          indicator_of_notMem hy']; ring
  have hP : Integrable (fun y => Sopen.indicator (fun z => k z ^ 2) y +
      Sopen.indicator (fun z => k z ^ 2) (τ b y)) :=
    (hk.integrable_indicator mS).add (integrable_τ b (hk.integrable_indicator mS))
  have hPw := hP.mul_bdd hwm hbd
  have hcs := PlaneCover.sq_integral_le hw0 hwi hw1
    (g := fun y => Sopen.indicator (fun z => |k z|) y + Sopen.indicator (fun z => |k z|) (τ b y))
    (by simp only [hsq]; exact hPw)
  simp only [hsq] at hcs
  calc X ^ 2 = |X| ^ 2 := (sq_abs X).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg X) hX 2
    _ ≤ _ := hcs

/-- The energy density of both partials, reflected. -/
def Wt (b : ℝ) (g h : ℂ → ℝ) : ℂ → ℝ := fun y =>
  Sopen.indicator (fun z => g z ^ 2 + h z ^ 2) y + Sopen.indicator (fun z => g z ^ 2 + h z ^ 2) (τ b y)

theorem gsq_le {f g h : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (hf : ContinuousOn f Sclosed)
    (hopp : ∀ z ∈ Sclosed, z.im = π - b → f z = 0) (hV : Continuous (V b f))
    (hg : WeakPartial SWin f g 1) (hh : WeakPartial SWin f h Complex.I)
    (φ : ContDiffBump (0 : ℂ)) (q : ℂ) :
    PlaneCover.gsq (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f) q ≤
      ∫ y, Wt b g h y * φ.normed volume (q - y) := by
  have hgS : IntegrableOn (fun z => g z ^ 2) Sopen := by have := hg.1; rwa [pts] at this
  have hhS : IntegrableOn (fun z => h z ^ 2) Sopen := by have := hh.1; rwa [pts] at this
  have e1 := dconv_le hb hf hopp hV (s := 1) (by simp) (Or.inl rfl) (fun _ => by simp) hg φ q
  have e2 := dconv_le hb hf hopp hV (s := -1) (by simp) (Or.inr rfl)
    (fun h => by norm_num at h) hh φ q
  have s1 := sq_step hb hgS φ q e1
  have s2 := sq_step hb hhS φ q e2
  have hρc : Continuous (φ.normed volume) := (φ.contDiff_normed (n := 0)).continuous
  obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support φ.hasCompactSupport_normed
  have hwm : AEStronglyMeasurable (fun y => φ.normed volume (q - y)) volume :=
    (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ y ∂(volume : Measure ℂ), ‖φ.normed volume (q - y)‖ ≤ C :=
    Eventually.of_forall fun y => hC _
  have i1 : Integrable (fun y => (Sopen.indicator (fun z => g z ^ 2) y +
      Sopen.indicator (fun z => g z ^ 2) (τ b y)) * φ.normed volume (q - y)) :=
    ((hgS.integrable_indicator mS).add
      (integrable_τ b (hgS.integrable_indicator mS))).mul_bdd hwm hbd
  have i2 : Integrable (fun y => (Sopen.indicator (fun z => h z ^ 2) y +
      Sopen.indicator (fun z => h z ^ 2) (τ b y)) * φ.normed volume (q - y)) :=
    ((hhS.integrable_indicator mS).add
      (integrable_τ b (hhS.integrable_indicator mS))).mul_bdd hwm hbd
  unfold PlaneCover.gsq
  refine (add_le_add s1 s2).trans (le_of_eq ?_)
  rw [← integral_add i1 i2]
  congr 1; funext y
  simp only [Wt, indicator_apply]
  split_ifs <;> ring

theorem int_gsq_le {f g h : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (hf : ContinuousOn f Sclosed)
    (hopp : ∀ z ∈ Sclosed, z.im = π - b → f z = 0) (hV : Continuous (V b f))
    (hVc : HasCompactSupport (V b f))
    (hg : WeakPartial SWin f g 1) (hh : WeakPartial SWin f h Complex.I) (φ : ContDiffBump (0 : ℂ)) :
    ∫ q, PlaneCover.gsq (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f) q ≤
      2 * ∫ z in Sopen, (g z ^ 2 + h z ^ 2) := by
  set ρ := φ.normed volume with hρdef
  set u := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f with hudef
  have hgS : IntegrableOn (fun z => g z ^ 2) Sopen := by have := hg.1; rwa [pts] at this
  have hhS : IntegrableOn (fun z => h z ^ 2) Sopen := by have := hh.1; rwa [pts] at this
  have hP1 : Integrable (Sopen.indicator fun z => g z ^ 2 + h z ^ 2) :=
    (hgS.add hhS).integrable_indicator mS
  have hWi : Integrable (Wt b g h) := hP1.add (integrable_τ b hP1)
  set Φ := Wt b g h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ with hΦdef
  have hΦ : ∀ q, Φ q = ∫ y, Wt b g h y * ρ (q - y) := fun q => by
    rw [hΦdef, convolution_lsmul]; rfl
  have hΦi : Integrable Φ := hWi.integrable_convolution _ φ.integrable_normed
  have hΦint : ∫ q, Φ q = ∫ y, Wt b g h y := by
    rw [hΦdef, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hWi φ.integrable_normed,
      φ.integral_normed, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
  have hu1 : ContDiff ℝ 1 u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hV.locallyIntegrable (μ := volume))
  have hucs : HasCompactSupport u := HasCompactSupport.convolution
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) φ.hasCompactSupport_normed hVc
  have hgi : Integrable (PlaneCover.gsq u) :=
    (PlaneCover.continuous_gsq hu1).integrable_of_hasCompactSupport
      (PlaneCover.hasCompactSupport_of_le (hucs.fderiv (𝕜 := ℝ)) fun z hz => by
        simp [PlaneCover.gsq, hz])
  calc ∫ q, PlaneCover.gsq u q ≤ ∫ q, Φ q :=
        integral_mono hgi hΦi fun q => (gsq_le hb hf hopp hV hg hh φ q).trans_eq (hΦ q).symm
    _ = ∫ y, Wt b g h y := hΦint
    _ = 2 * ∫ z in Sopen, (g z ^ 2 + h z ^ 2) := by
        simp only [Wt]
        rw [integral_add hP1 (integrable_τ b hP1), integral_τ b, integral_indicator mS]; ring

/-! ### Vertical Poincaré inequality -/

theorem poincare {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {b L : ℝ}
    (hL : ∀ z ∈ tsupport u, |z.im - b| ≤ L) :
    ∫ z, u z ^ 2 ≤ 4 * L ^ 2 * ∫ z, (fderiv ℝ u z Complex.I) ^ 2 := by
  have hud : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hfd : Continuous fun z => fderiv ℝ u z Complex.I :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : Continuous fun z : ℂ => z.im - b := Complex.continuous_im.sub continuous_const
  have hmd : ∀ z, HasFDerivAt (fun z : ℂ => z.im - b) Complex.imCLM z := fun z =>
    Complex.imCLM.hasFDerivAt.sub_const b
  have hWd : ∀ z, fderiv ℝ (fun z => (z.im - b) * u z) z Complex.I =
      u z + (z.im - b) * fderiv ℝ u z Complex.I := by
    intro z
    have h2 : HasFDerivAt (fun z => (z.im - b) * u z)
        ((z.im - b) • fderiv ℝ u z + u z • Complex.imCLM) z := (hmd z).mul (hud z).hasFDerivAt
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.imCLM_apply,
      Complex.I_im, smul_eq_mul]
    ring
  have hcs1 : HasCompactSupport (fun z => fderiv ℝ u z Complex.I) :=
    PlaneCover.hasCompactSupport_of_le (hc.fderiv (𝕜 := ℝ)) fun z hz => by simp [hz]
  have iA : Integrable (fun z => fderiv ℝ u z Complex.I * ((z.im - b) * u z)) :=
    (hfd.mul (hm.mul hu.continuous)).integrable_of_hasCompactSupport hcs1.mul_right
  have iB : Integrable (fun z => u z * fderiv ℝ (fun z => (z.im - b) * u z) z Complex.I) := by
    simp_rw [hWd]
    exact (hu.continuous.mul (hu.continuous.add (hm.mul hfd))).integrable_of_hasCompactSupport
      hc.mul_right
  have iC : Integrable (fun z => u z * ((z.im - b) * u z)) :=
    (hu.continuous.mul (hm.mul hu.continuous)).integrable_of_hasCompactSupport hc.mul_right
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable iA iB iC
    (fun z _ => hud z) (fun z _ => (hmd z).differentiableAt.mul (hud z))
  simp_rw [hWd] at ibp
  have hu2 : Integrable (fun z => u z ^ 2) := (hu.continuous.pow 2).integrable_of_hasCompactSupport
    (PlaneCover.hasCompactSupport_of_le hc fun z hz => by simp [hz])
  have hd2 : Integrable (fun z => fderiv ℝ u z Complex.I ^ 2) :=
    (hfd.pow 2).integrable_of_hasCompactSupport
      (PlaneCover.hasCompactSupport_of_le hcs1 fun z hz => by simp [hz])
  have hB : Integrable (fun z => (z.im - b) * u z * fderiv ℝ u z Complex.I) :=
    ((hm.mul hu.continuous).mul hfd).integrable_of_hasCompactSupport hcs1.mul_left
  have e1 : ∫ z, u z * (u z + (z.im - b) * fderiv ℝ u z Complex.I) =
      (∫ z, u z ^ 2) + ∫ z, (z.im - b) * u z * fderiv ℝ u z Complex.I := by
    rw [← integral_add hu2 hB]; congr 1; funext z; ring
  have e2 : ∫ z, fderiv ℝ u z Complex.I * ((z.im - b) * u z) =
      ∫ z, (z.im - b) * u z * fderiv ℝ u z Complex.I := by
    congr 1; funext z; ring
  have hpt : ∀ z, -(2 * ((z.im - b) * u z * fderiv ℝ u z Complex.I)) ≤
      u z ^ 2 / 2 + 2 * L ^ 2 * fderiv ℝ u z Complex.I ^ 2 := by
    intro z
    by_cases hz : z ∈ tsupport u
    · have h2 : (z.im - b) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL z hz) 2
      nlinarith [sq_nonneg (u z + 2 * (z.im - b) * fderiv ℝ u z Complex.I),
        mul_le_mul_of_nonneg_right h2 (sq_nonneg (fderiv ℝ u z Complex.I))]
    · rw [image_eq_zero_of_notMem_tsupport hz]
      nlinarith [sq_nonneg (L * fderiv ℝ u z Complex.I)]
  have hmono : ∫ z, -(2 * ((z.im - b) * u z * fderiv ℝ u z Complex.I)) ≤
      ∫ z, (u z ^ 2 / 2 + 2 * L ^ 2 * fderiv ℝ u z Complex.I ^ 2) :=
    integral_mono (hB.const_mul 2).neg ((hu2.div_const 2).add (hd2.const_mul _)) hpt
  rw [integral_neg, integral_const_mul, integral_add (hu2.div_const 2) (hd2.const_mul _),
    integral_div, integral_const_mul] at hmono
  linarith [ibp, e1, e2, hmono]

/-! ### The smooth extension -/

theorem tsupport_conv {f : ℂ → ℝ} {b : ℝ} (hb : b = 0 ∨ b = π) (φ : ContDiffBump (0 : ℂ)) :
    ∀ z ∈ tsupport (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f),
      |z.im - b| ≤ π + φ.rOut := by
  have hsub : Function.support (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f) ⊆
      {z | |z.im - b| ≤ π + φ.rOut} := by
    refine (support_convolution_subset_swap _).trans ?_
    rintro _ ⟨y, hy, x, hx, rfl⟩
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hx
    have hy' : |y.im - b| ≤ π := V_supp hb hy
    have hx' : |x.im| ≤ ‖x‖ := Complex.abs_im_le_norm x
    show |(y + x).im - b| ≤ π + φ.rOut
    rw [Complex.add_im, show y.im + x.im - b = (y.im - b) + x.im by ring]
    linarith [abs_add_le (y.im - b) x.im]
  exact fun z hz => closure_minimal hsub
    (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
      continuous_const) hz

/-- **The extension step**: reflection, mollification and the vertical Poincaré inequality. -/
theorem main {f : ℂ → ℝ} {b B cost : ℝ} (hb : b = 0 ∨ b = π) (hf : ContinuousOn f Sclosed)
    (hopp : ∀ z ∈ Sclosed, z.im = π - b → f z = 0) (hB : ∀ z ∈ Sclosed, B < |z.re| → f z = 0)
    (hE : CutoffEnergy SWin f cost) :
    ∃ (v : ℂ → ℝ) (E' : ℝ), Continuous v ∧ Integrable (fun z => v z ^ 2) ∧
      CutoffEnergy (⊤ : Window) v E' ∧ (∀ z ∈ Sclosed, f z = 1 → 1 ≤ v z) ∧
      (∫ z, v z ^ 2) + E' ≤ 808 * cost := by
  obtain ⟨g, h, hg, hh, hcost⟩ := hE
  rw [pts] at hcost
  have hV := cont_V hb hf hopp
  have hVc := hcs_V hb hB
  obtain ⟨δ, hδ, hδV⟩ := Metric.uniformContinuous_iff.1
    (hVc.uniformContinuous_of_continuous hV) (1 / 2) (by norm_num)
  set r := min (δ / 2) 1 with hrdef
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1 : r ≤ 1 := min_le_right _ _
  let φ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  set u := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V b f with hudef
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hV.locallyIntegrable (μ := volume))
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hucs : HasCompactSupport u := HasCompactSupport.convolution
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) φ.hasCompactSupport_normed hVc
  have hv1 : ContDiff ℝ 1 (fun z => 2 * u z) := contDiff_const.mul hu1
  have hvcs : HasCompactSupport (fun z => 2 * u z) :=
    PlaneCover.hasCompactSupport_of_le hucs fun z hz => by simp [hz]
  have hvd : ∀ z w, fderiv ℝ (fun z => 2 * u z) z w = 2 * fderiv ℝ u z w := by
    intro z w
    rw [fderiv_const_mul (hu1.differentiable one_ne_zero z) 2, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
  have hfd : Continuous (fderiv ℝ u) := hu1.continuous_fderiv one_ne_zero
  have hdcs : HasCompactSupport (fderiv ℝ u) := hucs.fderiv (𝕜 := ℝ)
  have hgi : Integrable (PlaneCover.gsq u) :=
    (PlaneCover.continuous_gsq hu1).integrable_of_hasCompactSupport
      (PlaneCover.hasCompactSupport_of_le hdcs fun z hz => by simp [PlaneCover.gsq, hz])
  have hu2 : Integrable (fun z => u z ^ 2) := (hu.continuous.pow 2).integrable_of_hasCompactSupport
    (PlaneCover.hasCompactSupport_of_le hucs fun z hz => by simp [hz])
  have hI2 : Integrable (fun z => fderiv ℝ u z Complex.I ^ 2) :=
    ((hfd.clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (PlaneCover.hasCompactSupport_of_le hdcs fun z hz => by simp [hz])
  have hP := poincare hu1 hucs (tsupport_conv hb φ)
  have hDG : ∫ z, fderiv ℝ u z Complex.I ^ 2 ≤ ∫ z, PlaneCover.gsq u z :=
    integral_mono hI2 hgi fun z => le_add_of_nonneg_left (sq_nonneg _)
  have hG := int_gsq_le hb hf hopp hV hVc hg hh φ
  have hD0 : 0 ≤ ∫ z, fderiv ℝ u z Complex.I ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hL5 : 4 * (π + φ.rOut) ^ 2 ≤ 100 := by
    have h1 : π + φ.rOut ≤ 5 := by
      show π + r ≤ 5
      linarith [pi_lt_four]
    nlinarith [pi_pos, hr0]
  refine ⟨fun z => 2 * u z, 4 * ∫ z, PlaneCover.gsq u z, continuous_const.mul hu.continuous,
    ?_, ⟨fun z => fderiv ℝ (fun z => 2 * u z) z 1, fun z => fderiv ℝ (fun z => 2 * u z) z Complex.I,
      PlaneCover.weak_of_smooth hv1 hvcs 1, PlaneCover.weak_of_smooth hv1 hvcs Complex.I, ?_⟩, ?_, ?_⟩
  · simp_rw [mul_pow]; exact hu2.const_mul _
  · rw [points, TopologicalSpace.Opens.coe_top, setIntegral_univ]
    simp only [hvd]
    rw [← integral_const_mul]
    refine le_of_eq (congrArg _ (funext fun z => ?_))
    simp only [PlaneCover.gsq]; ring
  · intro z hz hz1
    have hd := φ.dist_normed_convolution_le (μ := volume) (x₀ := z) (ε := 1 / 2)
      hV.aestronglyMeasurable fun x hx => (hδV (lt_trans hx hrδ)).le
    rw [V_eq hz, hz1, Real.dist_eq, abs_le] at hd
    show 1 ≤ 2 * u z
    linarith [hd.1]
  · have hu2' : ∫ z, (2 * u z) ^ 2 = 4 * ∫ z, u z ^ 2 := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    rw [hu2']
    have hA : ∫ z, u z ^ 2 ≤ 100 * ∫ z, fderiv ℝ u z Complex.I ^ 2 :=
      hP.trans (mul_le_mul_of_nonneg_right hL5 hD0)
    linarith

end IGBlueprint.Lib.WeakReflect
