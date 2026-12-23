import IGBlueprint.Lenses
import IGBlueprint.Lib.N29_5FinTurn

/-!
# Node 29.5: the diamond coordinates of the log plane

`pk` is the finite part of `packed`: a homeomorphism of the plane onto the open diamond
`{|x| + |y| < 1}`, with inverse `unpk`. For two different points the ratio of the increments of `pk`
and of the identity is never a negative real number.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint

/-- The open diamond. -/
def Diam : Set ℂ := {w | |w.re| + |w.im| < 1}

/-- The finite part of `packed`. -/
def pk (z : ℂ) : ℂ := (squeeze z.re : ℂ) + (((1 - |squeeze z.re|) * squeeze z.im : ℝ) : ℂ) * Complex.I

theorem packed_eq (z : ℂ) : packed z = pt (pk z) := rfl

theorem pk_re (z : ℂ) : (pk z).re = squeeze z.re := by simp [pk]

theorem pk_im (z : ℂ) : (pk z).im = (1 - |squeeze z.re|) * squeeze z.im := by simp [pk]

theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

theorem strictMono_squeeze : StrictMono squeeze := fun x y h => by
  unfold squeeze
  have := Real.arctan_strictMono h
  have h2 := Real.pi_pos
  gcongr

theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := by
  have h2 := Real.pi_pos
  have h3 := Real.neg_pi_div_two_lt_arctan x
  have h4 := Real.arctan_lt_pi_div_two x
  unfold squeeze
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ h2]; linarith
  · rw [div_lt_iff₀ h2]; linarith

theorem squeeze_neg (x : ℝ) : squeeze (-x) = -squeeze x := by
  simp [squeeze, Real.arctan_neg, neg_div]

theorem squeeze_zero : squeeze 0 = 0 := by simp [squeeze]

theorem tendsto_squeeze_atTop : Tendsto squeeze atTop (𝓝 1) := by
  have h1 := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2).div_const Real.pi
  have e : 2 * (Real.pi / 2) / Real.pi = 1 := by
    have := Real.pi_ne_zero
    field_simp
  rwa [e] at h1

theorem tendsto_squeeze_atBot : Tendsto squeeze atBot (𝓝 (-1)) := by
  have h1 := (tendsto_squeeze_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h1.congr fun x => ?_
  simp [squeeze_neg]

theorem pk_mem (z : ℂ) : pk z ∈ Diam := by
  show |(pk z).re| + |(pk z).im| < 1
  have h1 := abs_squeeze_lt z.re
  have h2 := abs_squeeze_lt z.im
  rw [pk_re, pk_im, abs_mul, abs_of_pos (sub_pos.2 h1)]
  nlinarith [abs_nonneg (squeeze z.im)]

theorem continuous_pk : Continuous pk := by
  unfold pk
  have h1 := continuous_squeeze.comp Complex.continuous_re
  have h2 := continuous_squeeze.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp
    ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

/-- **Increments of `pk` are never negative multiples of the increments.** -/
theorem pk_slit {z w : ℂ} (h : z ≠ w) : (pk w - pk z) / (w - z) ∈ Complex.slitPlane := by
  by_contra hn
  have hwz : w - z ≠ 0 := sub_ne_zero.2 h.symm
  set q := (pk w - pk z) / (w - z) with hq
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  have he : pk w - pk z = ((q.re : ℝ) : ℂ) * (w - z) := by
    have : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [hn.2])
    rw [this, hq, div_mul_cancel₀ _ hwz]
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re, pk_re, pk_re] at h1
  rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.sub_im, pk_im, pk_im] at h2
  have hre : w.re = z.re := by
    rcases lt_trichotomy w.re z.re with h3 | h3 | h3
    · have := strictMono_squeeze h3
      nlinarith [hn.1]
    · exact h3
    · have := strictMono_squeeze h3
      nlinarith [hn.1]
  rw [hre, ← mul_sub] at h2
  have hp := sub_pos.2 (abs_squeeze_lt z.re)
  have him : w.im = z.im := by
    rcases lt_trichotomy w.im z.im with h3 | h3 | h3
    · have := mul_neg_of_pos_of_neg hp (sub_neg.2 (strictMono_squeeze h3))
      nlinarith [hn.1]
    · exact h3
    · have := mul_pos hp (sub_pos.2 (strictMono_squeeze h3))
      nlinarith [hn.1]
  exact h (Complex.ext hre him).symm

theorem pk_injective : Function.Injective pk := fun z w h => by
  by_contra hne
  have := pk_slit hne
  rw [h, sub_self, zero_div] at this
  exact Complex.zero_notMem_slitPlane this

theorem unpack_pk (z : ℂ) : unpack (pt (pk z)) = z := by
  have hex : ∃ w, packed w = pt (pk z) := ⟨z, rfl⟩
  have h := Classical.epsilon_spec hex
  rw [packed_eq] at h
  exact pk_injective (OnePoint.coe_injective h)

/-- The inverse of `squeeze`. -/
def spread (x : ℝ) : ℝ := Real.tan (Real.pi / 2 * x)

theorem squeeze_spread {x : ℝ} (hx : |x| < 1) : squeeze (spread x) = x := by
  have h2 := Real.pi_pos
  rw [abs_lt] at hx
  rw [spread, squeeze, Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp

theorem continuousOn_spread : ContinuousOn spread {x | |x| < 1} := by
  intro x hx
  have h2 := Real.pi_pos
  have hx' := abs_lt.1 (show |x| < 1 from hx)
  have hc : Real.cos (Real.pi / 2 * x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
  exact ((Real.continuousAt_tan.2 hc).comp (f := fun x => Real.pi / 2 * x)
    (by fun_prop)).continuousWithinAt

/-- The inverse of `pk` on the diamond. -/
def unpk (w : ℂ) : ℂ := (spread w.re : ℂ) + (spread (w.im / (1 - |w.re|)) : ℂ) * Complex.I

theorem diam_bounds {w : ℂ} (hw : w ∈ Diam) : |w.re| < 1 ∧ |w.im / (1 - |w.re|)| < 1 := by
  have h : |w.re| + |w.im| < 1 := hw
  have h1 : |w.re| < 1 := by linarith [abs_nonneg w.im]
  refine ⟨h1, ?_⟩
  rw [abs_div, abs_of_pos (sub_pos.2 h1), div_lt_one (sub_pos.2 h1)]
  linarith

theorem pk_unpk {w : ℂ} (hw : w ∈ Diam) : pk (unpk w) = w := by
  obtain ⟨h1, h2⟩ := diam_bounds hw
  have hr : (unpk w).re = spread w.re := by simp [unpk]
  have hi : (unpk w).im = spread (w.im / (1 - |w.re|)) := by simp [unpk]
  apply Complex.ext
  · rw [pk_re, hr, squeeze_spread h1]
  · rw [pk_im, hr, hi, squeeze_spread h1, squeeze_spread h2, mul_div_cancel₀ _ (sub_pos.2 h1).ne']

theorem unpk_pk (z : ℂ) : unpk (pk z) = z := pk_injective (pk_unpk (pk_mem z))

theorem unpack_eq {w : ℂ} (hw : w ∈ Diam) : unpack (pt w) = unpk w := by
  have := unpack_pk (unpk w)
  rwa [pk_unpk hw] at this

theorem range_pk : range pk = Diam :=
  Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact pk_mem z) fun w hw => ⟨unpk w, pk_unpk hw⟩

theorem continuousOn_unpk : ContinuousOn unpk Diam := by
  have h1 : ContinuousOn (fun w : ℂ => spread w.re) Diam :=
    continuousOn_spread.comp Complex.continuous_re.continuousOn fun w hw => (diam_bounds hw).1
  have h2 : ContinuousOn (fun w : ℂ => spread (w.im / (1 - |w.re|))) Diam := by
    refine continuousOn_spread.comp (ContinuousOn.div Complex.continuous_im.continuousOn
      (continuous_const.sub Complex.continuous_re.abs).continuousOn fun w hw => ?_)
      fun w hw => (diam_bounds hw).2
    exact (sub_pos.2 (diam_bounds hw).1).ne'
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add
    ((Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)

theorem isOpen_Diam : IsOpen Diam :=
  isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const

theorem isOpenMap_pk : IsOpenMap pk := by
  intro S hS
  have e : pk '' S = Diam ∩ unpk ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨pk_mem z, by rw [mem_preimage, unpk_pk]; exact hz⟩
    · rintro ⟨h1, h2⟩
      exact ⟨unpk w, h2, pk_unpk h1⟩
  rw [e]
  exact continuousOn_unpk.isOpen_inter_preimage isOpen_Diam hS

theorem Diam_smul {w : ℂ} (hw : w ∉ Diam) {t : ℝ} (ht : 1 ≤ t) : (t : ℂ) * w ∉ Diam := by
  intro h
  apply hw
  have h1 : |((t : ℂ) * w).re| + |((t : ℂ) * w).im| < 1 := h
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
    abs_of_pos (zero_lt_one.trans_le ht), ← mul_add] at h1
  show |w.re| + |w.im| < 1
  nlinarith [abs_nonneg w.re, abs_nonneg w.im]

theorem Diam_subset_ball : Diam ⊆ ball (0 : ℂ) 1 := by
  intro w hw
  have h : |w.re| + |w.im| < 1 := hw
  rw [mem_ball_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt h

theorem one_notMem_Diam : (1 : ℂ) ∉ Diam := fun h => by
  have : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := h
  norm_num at this

theorem neg_one_notMem_Diam : (-1 : ℂ) ∉ Diam := fun h => by
  have : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := h
  norm_num at this

theorem I_mul_notMem_Diam {y : ℝ} (hy : 1 ≤ |y|) : (y : ℂ) * Complex.I ∉ Diam := fun h => by
  have : |((y : ℂ) * Complex.I).re| + |((y : ℂ) * Complex.I).im| < 1 := h
  simp at this
  linarith

theorem pk_I_mul (y : ℝ) : pk ((y : ℂ) * Complex.I) = (squeeze y : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [pk_re]; simp [squeeze_zero]
  · rw [pk_im]; simp [squeeze_zero]

theorem tendsto_pk_right {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto (fun t => (g t).re) l atTop) : Tendsto (fun t => pk (g t)) l (𝓝 1) := by
  have h1 := tendsto_squeeze_atTop.comp hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun t => 2 * |squeeze (g t).re - 1|) l (𝓝 0) := by
    have := ((h1.sub_const 1).abs).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) (Eventually.of_forall fun t => ?_) h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (pk (g t) - 1).re = squeeze (g t).re - 1 := by rw [Complex.sub_re, pk_re]; simp
  have e2 : (pk (g t) - 1).im = (1 - |squeeze (g t).re|) * squeeze (g t).im := by
    rw [Complex.sub_im, pk_im]; simp
  have h3 := abs_squeeze_lt (g t).re
  have h4 := abs_squeeze_lt (g t).im
  rw [e1, e2, abs_mul, abs_of_pos (sub_pos.2 h3)]
  have h5 : 1 - |squeeze (g t).re| ≤ |squeeze (g t).re - 1| := by
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [le_abs_self (squeeze (g t).re)]
  nlinarith [abs_nonneg (squeeze (g t).im), sub_pos.2 h3]

theorem tendsto_pk_left {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto (fun t => (g t).re) l atBot) : Tendsto (fun t => pk (g t)) l (𝓝 (-1)) := by
  have h : ∀ z, pk (-z) = -pk z := fun z => by
    apply Complex.ext
    · rw [pk_re, Complex.neg_re, Complex.neg_re, squeeze_neg, pk_re]
    · rw [pk_im, Complex.neg_re, Complex.neg_im, Complex.neg_im, squeeze_neg, squeeze_neg, pk_im, abs_neg]
      ring
  have h1 := (tendsto_pk_right (l := l) (g := fun t => -g t)
    (tendsto_neg_atBot_atTop.comp hg)).neg
  simpa [h] using h1

end IGBlueprint.Lib.N29_5Fin
