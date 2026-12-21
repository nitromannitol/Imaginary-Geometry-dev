import IGBlueprint.Lenses
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N29_2LineDeck
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Step

/-!
# Node 29.5 (Stage 1): Packed diamond geometry, packed lines, side ordering, and `exp` bijection

Pure deterministic topology and complex analysis (ZERO probability, ZERO `n28_1`):
* `packedC` / `unpackC`: explicit homeomorphism `ℂ ≃ₜ openDiamond` with `packed z = pt (packedC z)`
  and `unpack (packed z) = z`, sending `Re z → ±∞` to `±1`.
* `packedRun` / `packedRaw`: exact `Curve.Simple`, `Curve.trace`, `Curve.precedes`,
  `Curve.between` trace and `openTrace` formulas for `a.packedLine` of any `ProperLine`.
* `sides_ordered_of_between`: the 5-line connectedness proof that
  `range b ⊆ closure (upSet a) ∩ closure (downSet c)` forces `Disjoint (downSet a) (upSet c)`,
  `range c ⊆ closure (upSet a)`, `range a ⊆ closure (downSet c)`, `downSet a ⊆ downSet c`, and
  `upSet c ⊆ upSet a`.
* `bijOn_exp_gapRegion` and `isComp_exp_image_of_gapRegion`: Clauses 4 and 5a of `logPartition`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5

open IGBlueprint IGBlueprint.Lib N29_1 N29_2

local notation "I" => unitInterval

/-! ### Part 1: The packed diamond `ℂ ≃ₜ openDiamond` -/

theorem squeeze_mem_Ioo (x : ℝ) : squeeze x ∈ Ioo (-1 : ℝ) 1 := by
  unfold squeeze
  have hlt := Real.neg_pi_div_two_lt_arctan x
  have hgt := Real.arctan_lt_pi_div_two x
  have hpi : 0 < π := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hpi]; linarith
  · rw [div_lt_iff₀ hpi]; linarith

theorem abs_squeeze_lt_one (x : ℝ) : |squeeze x| < 1 :=
  abs_lt.2 (squeeze_mem_Ioo x)

theorem strictMono_squeeze : StrictMono squeeze := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Real.arctan_strictMono h) two_pos) Real.pi_pos

theorem continuous_squeeze : Continuous squeeze :=
  (continuous_const.mul Real.continuous_arctan).div_const π

theorem tendsto_squeeze_atTop : Tendsto squeeze atTop (𝓝 (1 : ℝ)) := by
  have h1 : Tendsto (fun x => 2 * Real.arctan x / π) atTop (𝓝 (2 * (π / 2) / π)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).div_const π
  have h2 : 2 * (π / 2) / π = 1 := by field_simp [Real.pi_ne_zero]
  rwa [h2] at h1

theorem tendsto_squeeze_atBot : Tendsto squeeze atBot (𝓝 (-1 : ℝ)) := by
  have h1 : Tendsto (fun x => 2 * Real.arctan x / π) atBot (𝓝 (2 * (-(π / 2)) / π)) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2).div_const π
  have h2 : 2 * (-(π / 2)) / π = -1 := by field_simp [Real.pi_ne_zero]
  rwa [h2] at h1

/-- Explicit inverse of `squeeze` on `Ioo (-1) 1`. -/
def unsqueeze (u : ℝ) : ℝ := Real.tan (π / 2 * u)

theorem unsqueeze_squeeze (x : ℝ) : unsqueeze (squeeze x) = x := by
  unfold unsqueeze squeeze
  have h : π / 2 * (2 * Real.arctan x / π) = Real.arctan x := by field_simp [Real.pi_ne_zero]
  rw [h, Real.tan_arctan]

theorem squeeze_unsqueeze {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : squeeze (unsqueeze u) = u := by
  unfold squeeze unsqueeze
  have hpi : 0 < π := Real.pi_pos
  have hmem : π / 2 * u ∈ Ioo (-(π / 2)) (π / 2) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  rw [Real.arctan_tan hmem.1 hmem.2]
  field_simp [Real.pi_ne_zero]

theorem continuousOn_unsqueeze : ContinuousOn unsqueeze (Ioo (-1 : ℝ) 1) := fun u hu => by
  have hpi : 0 < π := Real.pi_pos
  have hcos : Real.cos (π / 2 * u) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).ne'
  exact ((Real.continuousAt_tan (by
    intro k hk
    have h0 := Real.cos_eq_zero_iff.2 ⟨k, hk⟩
    exact hcos h0)).comp_continuousWithinAt
      (continuous_const.mul continuous_id).continuousWithinAt)

/-- Complex-valued packing map: `packed z = pt (packedC z)`. -/
def packedC (z : ℂ) : ℂ :=
  (squeeze z.re : ℂ) + (((1 - |squeeze z.re|) * squeeze z.im : ℝ) : ℂ) * Complex.I

theorem packed_eq_pt_packedC (z : ℂ) : packed z = pt (packedC z) := rfl

theorem packedC_re (z : ℂ) : (packedC z).re = squeeze z.re := by
  simp [packedC]

theorem packedC_im (z : ℂ) : (packedC z).im = (1 - |squeeze z.re|) * squeeze z.im := by
  simp [packedC]

/-- The open diamond `{w : ℂ | |w.re| < 1 ∧ |w.im| < 1 - |w.re|}`. -/
def openDiamond : Set ℂ := {w : ℂ | |w.re| < 1 ∧ |w.im| < 1 - |w.re|}

/-- The closed diamond `{w : ℂ | |w.re| ≤ 1 ∧ |w.im| ≤ 1 - |w.re|}`. -/
def closedDiamond : Set ℂ := {w : ℂ | |w.re| ≤ 1 ∧ |w.im| ≤ 1 - |w.re|}

/-- Explicit inverse of `packedC` on `openDiamond`. -/
def unpackC (w : ℂ) : ℂ :=
  (unsqueeze w.re : ℂ) + (unsqueeze (w.im / (1 - |w.re|)) : ℂ) * Complex.I

theorem packedC_mem_openDiamond (z : ℂ) : packedC z ∈ openDiamond := by
  refine ⟨?_, ?_⟩
  · rw [packedC_re]; exact abs_squeeze_lt_one z.re
  · rw [packedC_re, packedC_im, abs_mul, abs_of_pos (sub_pos.2 (abs_squeeze_lt_one z.re))]
    exact mul_lt_of_lt_one_right (sub_pos.2 (abs_squeeze_lt_one z.re)) (abs_squeeze_lt_one z.im)

theorem unpackC_packedC (z : ℂ) : unpackC (packedC z) = z := by
  apply Complex.ext
  · simp [unpackC, packedC_re, unsqueeze_squeeze]
  · have hpos : 0 < 1 - |squeeze z.re| := sub_pos.2 (abs_squeeze_lt_one z.re)
    simp only [unpackC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add, packedC_re, packedC_im]
    rw [mul_div_cancel_left₀ _ hpos.ne', unsqueeze_squeeze]

theorem packedC_unpackC {w : ℂ} (hw : w ∈ openDiamond) : packedC (unpackC w) = w := by
  have h1 : 0 < 1 - |w.re| := sub_pos.2 hw.1
  have hre : w.re ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hw.1
  have him : w.im / (1 - |w.re|) ∈ Ioo (-1 : ℝ) 1 := by
    rw [← abs_lt, abs_div, abs_of_pos h1, div_lt_one h1]
    exact hw.2
  apply Complex.ext
  · simp [packedC, unpackC, squeeze_unsqueeze hre]
  · simp only [packedC_im, unpackC, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, zero_add]
    rw [squeeze_unsqueeze hre, squeeze_unsqueeze him, mul_div_cancel₀ _ h1.ne']

theorem packedC_injective : Function.Injective packedC :=
  Function.LeftInverse.injective unpackC_packedC

theorem packed_injective : Function.Injective packed :=
  OnePoint.coe_injective.comp packedC_injective

theorem unpack_packed (z : ℂ) : unpack (packed z) = z := by
  have hex : ∃ w : ℂ, packed w = packed z := ⟨z, rfl⟩
  exact packed_injective (Classical.epsilon_spec hex)

theorem unpack_pt_eq_unpackC {w : ℂ} (hw : w ∈ openDiamond) : unpack (pt w) = unpackC w := by
  have h : pt w = packed (unpackC w) := by rw [packed_eq_pt_packedC, packedC_unpackC hw]
  rw [h, unpack_packed]

theorem range_packedC : range packedC = openDiamond := by
  ext w; constructor
  · rintro ⟨z, rfl⟩; exact packedC_mem_openDiamond z
  · intro hw; exact ⟨unpackC w, packedC_unpackC hw⟩

theorem continuous_packedC : Continuous packedC :=
  (Complex.continuous_ofReal.comp (continuous_squeeze.comp Complex.continuous_re)).add
    ((Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_squeeze.comp Complex.continuous_re).abs).mul
        (continuous_squeeze.comp Complex.continuous_im))).mul continuous_const)

theorem continuous_packed : Continuous packed :=
  OnePoint.continuous_coe.comp continuous_packedC

theorem isOpen_openDiamond : IsOpen openDiamond :=
  (isOpen_lt (Complex.continuous_re.abs) continuous_const).inter
    (isOpen_lt (Complex.continuous_im.abs) (continuous_const.sub Complex.continuous_re.abs))

theorem isClosed_closedDiamond : IsClosed closedDiamond :=
  (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
    (isClosed_le (Complex.continuous_im.abs) (continuous_const.sub Complex.continuous_re.abs))

theorem continuousOn_unpackC : ContinuousOn unpackC openDiamond := by
  have h1 : ContinuousOn (fun w : ℂ => unsqueeze w.re) openDiamond :=
    continuousOn_unsqueeze.comp Complex.continuous_re.continuousOn fun w hw => abs_lt.1 hw.1
  have h2 : ContinuousOn (fun w : ℂ => w.im / (1 - |w.re|)) openDiamond :=
    Complex.continuous_im.continuousOn.div
      (continuousOn_const.sub Complex.continuous_re.abs.continuousOn)
      fun w hw => (sub_pos.2 hw.1).ne'
  have h3 : ContinuousOn (fun w : ℂ => unsqueeze (w.im / (1 - |w.re|))) openDiamond :=
    continuousOn_unsqueeze.comp h2 fun w hw => by
      have hp : 0 < 1 - |w.re| := sub_pos.2 hw.1
      rw [← abs_lt, abs_div, abs_of_pos hp, div_lt_one hp]; exact hw.2
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add
    ((Complex.continuous_ofReal.comp_continuousOn h3).mul continuousOn_const)

/-- Explicit homeomorphism `ℂ ≃ₜ openDiamond`. -/
def packedHomeomorph : ℂ ≃ₜ openDiamond where
  toFun z := ⟨packedC z, packedC_mem_openDiamond z⟩
  invFun w := unpackC w.1
  left_inv := unpackC_packedC
  right_inv w := Subtype.ext (packedC_unpackC w.2)
  continuous_toFun := continuous_packedC.subtype_mk _
  continuous_invFun := continuousOn_unpackC.comp_continuous continuous_subtype_val fun w => w.2

theorem isOpenMap_packedC : IsOpenMap packedC := fun U hU => by
  have h1 : IsOpen (packedHomeomorph '' U) := packedHomeomorph.isOpenMap U hU
  have h2 : IsOpen (((↑) : openDiamond → ℂ) '' (packedHomeomorph '' U)) :=
    isOpen_openDiamond.isOpenMap_subtype_val _ h1
  convert h2 using 1
  ext w; simp [packedHomeomorph]

theorem closure_openDiamond : closure openDiamond = closedDiamond := by
  refine (closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) isClosed_closedDiamond).antisymm ?_
  intro w hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := max (1 / 2) (1 - ε / (2 * (‖w‖ + 1)))
  have ht_lt : t < 1 := max_lt (by norm_num) (by
    have hpos : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
    linarith)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨(t : ℂ) * w, ?_, ?_⟩
  · constructor
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        abs_mul, abs_of_pos ht_pos]
      nlinarith [hw.1, abs_nonneg w.re]
    · rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_mul, add_zero, abs_mul, abs_mul, abs_of_pos ht_pos]
      have hle : t * |w.im| ≤ t * (1 - |w.re|) := mul_le_mul_of_nonneg_left hw.2 ht_pos.le
      nlinarith [abs_nonneg w.re]
  · rw [dist_eq_norm, show w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht_lt)]
    have h1t : 1 - t ≤ ε / (2 * (‖w‖ + 1)) := by
      have : 1 - ε / (2 * (‖w‖ + 1)) ≤ t := le_max_right _ _
      linarith
    calc (1 - t) * ‖w‖ ≤ (ε / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_le_mul h1t (by linarith) (norm_nonneg w) (by positivity)
      _ = ε / 2 := by field_simp [show (‖w‖ + 1 : ℝ) ≠ 0 by positivity]
      _ < ε := half_lt_self hε

theorem isCompact_closedDiamond : IsCompact closedDiamond := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closedDiamond ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨2, fun w hw => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have h1 : |w.re| ≤ 1 := hw.1
  have h2 : |w.im| ≤ 1 := hw.2.trans (by linarith [abs_nonneg w.re])
  have h3 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  linarith

theorem neg_one_notMem_openDiamond : (-1 : ℂ) ∉ openDiamond := fun h => by
  have := h.1; norm_num at this

theorem one_notMem_openDiamond : (1 : ℂ) ∉ openDiamond := fun h => by
  have := h.1; norm_num at this

theorem tendsto_packedC_of_re_atTop {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Tendsto (Complex.re ∘ f) l atTop) : Tendsto (packedC ∘ f) l (𝓝 (1 : ℂ)) := by
  have hre : Tendsto (fun x => squeeze (f x).re) l (𝓝 1) := tendsto_squeeze_atTop.comp hf
  have h1 : Tendsto (fun x => 1 - |squeeze (f x).re|) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hre.abs
    simpa using this
  have him : Tendsto (fun x => (1 - |squeeze (f x).re|) * squeeze (f x).im) l (𝓝 0) :=
    squeeze_zero_norm (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.2 (abs_squeeze_lt_one _))]
      exact mul_le_of_le_one_right (sub_nonneg.2 (abs_squeeze_lt_one _).le)
        (abs_squeeze_lt_one _).le) h1
  have hsum : Tendsto (fun x => ((squeeze (f x).re : ℝ) : ℂ) +
      (((1 - |squeeze (f x).re|) * squeeze (f x).im : ℝ) : ℂ) * Complex.I) l
      (𝓝 ((1 : ℂ) + (0 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul tendsto_const_nhds)
  simpa [Function.comp_def, packedC] using hsum

theorem tendsto_packedC_of_re_atBot {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Tendsto (Complex.re ∘ f) l atBot) : Tendsto (packedC ∘ f) l (𝓝 (-1 : ℂ)) := by
  have hre : Tendsto (fun x => squeeze (f x).re) l (𝓝 (-1)) := tendsto_squeeze_atBot.comp hf
  have h1 : Tendsto (fun x => 1 - |squeeze (f x).re|) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hre.abs
    simpa using this
  have him : Tendsto (fun x => (1 - |squeeze (f x).re|) * squeeze (f x).im) l (𝓝 0) :=
    squeeze_zero_norm (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.2 (abs_squeeze_lt_one _))]
      exact mul_le_of_le_one_right (sub_nonneg.2 (abs_squeeze_lt_one _).le)
        (abs_squeeze_lt_one _).le) h1
  have hsum : Tendsto (fun x => ((squeeze (f x).re : ℝ) : ℂ) +
      (((1 - |squeeze (f x).re|) * squeeze (f x).im : ℝ) : ℂ) * Complex.I) l
      (𝓝 ((-1 : ℂ) + (0 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul tendsto_const_nhds)
  simpa [Function.comp_def, packedC] using hsum

/-! ### Part 2: Packed lines of a `ProperLine` (`Curve.Simple`, `precedes`, `between`) -/

/-- Complex-valued parametrization on `[0, 1]` of `a.packedLine`. -/
def packedRun (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 0 then -1 else if 1 ≤ t then 1 else packedC (f (Real.log (t / (1 - t))))

theorem packedRun_zero (f : ℝ → ℂ) : packedRun f 0 = -1 := if_pos le_rfl

theorem packedRun_one (f : ℝ → ℂ) : packedRun f 1 = 1 := by
  unfold packedRun; rw [if_neg (by norm_num), if_pos le_rfl]

theorem packedRun_Ioo (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    packedRun f t = packedC (f (Real.log (t / (1 - t)))) := by
  unfold packedRun; rw [if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]

theorem logit_strictMonoOn : StrictMonoOn (fun t : ℝ => Real.log (t / (1 - t))) (Ioo 0 1) := by
  intro s hs t ht hst
  refine Real.log_lt_log (div_pos hs.1 (sub_pos.2 hs.2)) ?_
  rw [div_lt_div_iff₀ (sub_pos.2 hs.2) (sub_pos.2 ht.2)]
  nlinarith

theorem logit_surjOn : SurjOn (fun t : ℝ => Real.log (t / (1 - t))) (Ioo 0 1) univ := by
  intro r _
  let t : ℝ := Real.exp r / (1 + Real.exp r)
  have he : 0 < Real.exp r := Real.exp_pos r
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos he (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  refine ⟨t, ht, ?_⟩
  have h1t : 1 - t = 1 / (1 + Real.exp r) := by dsimp [t]; field_simp [show (1 + Real.exp r : ℝ) ≠ 0 by linarith]; ring
  rw [h1t, div_div_div_cancel_right₀ (show (1 + Real.exp r : ℝ) ≠ 0 by linarith), div_one, Real.log_exp]

theorem packedRun_image_Ioo (f : ℝ → ℂ) : packedRun f '' Ioo 0 1 = packedC '' range f := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩; rw [packedRun_Ioo f ht]; exact ⟨_, mem_range_self _, rfl⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    obtain ⟨t, ht, htr⟩ := logit_surjOn (mem_univ r)
    exact ⟨t, ht, by rw [packedRun_Ioo f ht, htr]⟩

theorem packedRun_image_Icc (f : ℝ → ℂ) :
    packedRun f '' Icc 0 1 = insert (-1) (insert 1 (packedC '' range f)) := by
  rw [← packedRun_image_Ioo]
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inl (packedRun_zero f)
    · rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact Or.inr (Or.inl (packedRun_one f))
      · exact Or.inr (Or.inr ⟨t, ⟨h0, h1⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, packedRun_zero f⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, packedRun_one f⟩
    · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

theorem packedRun_injOn {f : ℝ → ℂ} (hf : Function.Injective f) : InjOn (packedRun f) (Icc 0 1) := by
  intro s hs t ht heq
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [packedRun_zero] at heq
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rfl
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [packedRun_one] at heq; norm_num at heq
      · rw [packedRun_Ioo f ⟨ht0, ht1⟩] at heq
        exact (neg_one_notMem_openDiamond (heq ▸ packedC_mem_openDiamond _)).elim
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [packedRun_one] at heq
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [packedRun_zero] at heq; norm_num at heq
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rfl
        · rw [packedRun_Ioo f ⟨ht0, ht1⟩] at heq
          exact (one_notMem_openDiamond (heq ▸ packedC_mem_openDiamond _)).elim
    · rw [packedRun_Ioo f ⟨hs0, hs1⟩] at heq
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [packedRun_zero] at heq
        exact (neg_one_notMem_openDiamond (heq.symm ▸ packedC_mem_openDiamond _)).elim
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [packedRun_one] at heq
          exact (one_notMem_openDiamond (heq.symm ▸ packedC_mem_openDiamond _)).elim
        · rw [packedRun_Ioo f ⟨ht0, ht1⟩] at heq
          exact logit_strictMonoOn.injOn ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ (hf (packedC_injective heq))

theorem tendsto_logit_zero : Tendsto (fun t : ℝ => Real.log (t / (1 - t))) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuousAt_id (x := (0 : ℝ))).div (continuousAt_const.sub continuousAt_id) (by norm_num)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact div_pos ht.1 (sub_pos.2 ht.2)
  exact Real.tendsto_log_nhdsGT_zero.comp h1

theorem tendsto_logit_one : Tendsto (fun t : ℝ => Real.log (t / (1 - t))) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuousAt_const (b := (1 : ℝ))).sub continuousAt_id).tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.2 ht
    have hinv : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    have ht1 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop zero_lt_one ht1 hinv
  exact Real.tendsto_log_atTop.comp h1

theorem packedRun_continuousOn {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (packedRun f) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [ContinuousWithinAt, packedRun_zero]
    have hgt : Tendsto (packedRun f) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
      refine (tendsto_packedC_of_re_atBot (hf.lo.comp tendsto_logit_zero)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (packedRun_Ioo f hs).symm
    have hsub : Icc (0 : ℝ) 1 ⊆ insert 0 (Ioi 0) := fun s hs =>
      (eq_or_lt_of_le hs.1).imp Eq.symm id
    refine (tendsto_sup.2 ⟨?_, hgt⟩).mono_left ((nhdsWithin_mono 0 hsub).trans_eq (nhdsWithin_insert 0 _))
    rw [tendsto_pure_left]; intro V hV; rw [packedRun_zero]; exact mem_of_mem_nhds hV
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [ContinuousWithinAt, packedRun_one]
      have hlt : Tendsto (packedRun f) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
        refine (tendsto_packedC_of_re_atTop (hf.hi.comp tendsto_logit_one)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        exact (packedRun_Ioo f hs).symm
      have hsub : Icc (0 : ℝ) 1 ⊆ insert 1 (Iio 1) := fun s hs =>
        (eq_or_lt_of_le hs.2).imp id id
      refine (tendsto_sup.2 ⟨?_, hlt⟩).mono_left ((nhdsWithin_mono 1 hsub).trans_eq (nhdsWithin_insert 1 _))
      rw [tendsto_pure_left]; intro V hV; rw [packedRun_one]; exact mem_of_mem_nhds hV
    · have hcont : ContinuousAt (fun s : ℝ => packedC (f (Real.log (s / (1 - s))))) t := by
        have hpos : 0 < t / (1 - t) := div_pos ht0 (sub_pos.2 ht1)
        exact continuous_packedC.continuousAt.comp (hf.cont.continuousAt.comp
          ((Real.continuousAt_log hpos.ne').comp
            (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 ht1).ne')))
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩)] with s hs
      exact packedRun_Ioo f hs

/-- Raw curve for `a.packedLine`. -/
def packedRaw {f : ℝ → ℂ} (hf : ProperLine f) : RawCurve :=
  ⟨fun u : I => pt (packedRun f u),
    OnePoint.continuous_coe.comp ((packedRun_continuousOn hf).comp_continuous continuous_subtype_val fun u => u.2)⟩

theorem packedRaw_inj {f : ℝ → ℂ} (hf : ProperLine f) : Function.Injective (packedRaw hf) :=
  fun u v h => Subtype.ext (packedRun_injOn hf.inj u.2 v.2 (OnePoint.coe_injective h))

theorem packedLine_eq_ofRaw {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine = Curve.ofRaw (packedRaw ha) := by
  unfold Passage.packedLine
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show pt (packedRun a.pos u) = _
  unfold packedRun
  split_ifs <;> simp [packed_eq_pt_packedC]

theorem packedLine_simple {a : Passage} (ha : ProperLine a.pos) : a.packedLine.Simple := by
  rw [packedLine_eq_ofRaw ha]
  exact N4_5B.simple_ofRaw (packedRaw_inj ha)

theorem packedLine_trace {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.trace = pt '' (packedRun a.pos '' Icc 0 1) := by
  rw [packedLine_eq_ofRaw ha, N15_3G1Cut.trace_ofRaw]
  ext x; constructor
  · rintro ⟨u, rfl⟩; exact ⟨packedRun a.pos u, ⟨u, u.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

theorem packedLine_firstTime {a : Passage} (ha : ProperLine a.pos) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.packedLine.firstTime {pt (packedRun a.pos t)} = N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩ := by
  have hm : pt (packedRun a.pos t) ∈ a.packedLine.trace :=
    (packedLine_trace ha).symm ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨hu, he⟩ := N17_2Step.firstTime_spec hm
  have hr : a.packedLine.run (N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩) = pt (packedRun a.pos t) := by
    rw [packedLine_eq_ofRaw ha]
    exact N4_5B.run_Phi (packedRaw_inj ha) ⟨t, ht⟩
  exact packedLine_simple ha hu (N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩).2 (he.trans hr.symm)

theorem packedLine_precedes_iff {a : Passage} (ha : ProperLine a.pos) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    a.packedLine.precedes (pt (packedRun a.pos s)) (pt (packedRun a.pos t)) ↔ s ≤ t := by
  rw [Curve.precedes, packedLine_firstTime ha hs, packedLine_firstTime ha ht]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hle : N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩ ≤ N4_3Rep.Phi (packedRaw ha) ⟨s, hs⟩ :=
      N4_3Rep.Phi_mono (packedRaw ha) (show (⟨t, ht⟩ : I) ≤ ⟨s, hs⟩ from hlt.le)
    have heq : (N4_3Rep.Phi (packedRaw ha) ⟨s, hs⟩ : ℝ) = N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩ :=
      le_antisymm h.2.2 hle
    have hrun := congrArg a.packedLine.run heq
    rw [packedLine_eq_ofRaw ha, N4_5B.run_Phi (packedRaw_inj ha), N4_5B.run_Phi (packedRaw_inj ha)] at hrun
    exact hlt.ne' (packedRun_injOn ha.inj hs ht (OnePoint.coe_injective hrun))
  · intro hst
    refine ⟨(packedLine_trace ha).symm ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩,
      (packedLine_trace ha).symm ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    exact N4_3Rep.Phi_mono (packedRaw ha) (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst)

theorem packedLine_between_trace {a : Passage} (ha : ProperLine a.pos) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (a.packedLine.between (pt (packedRun a.pos s)) (pt (packedRun a.pos t))).trace =
      pt '' (packedRun a.pos '' Icc s t) := by
  have hp := (packedLine_precedes_iff ha hs ht).2 hst
  ext x
  rw [N15_1.trace_between_iff hp, packedLine_firstTime ha hs, packedLine_firstTime ha ht]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hL := N4_5B.clock_pos (packedRaw_inj ha)
    have hrI : r ∈ I := ⟨(N4_3Rep.Phi (packedRaw ha) ⟨s, hs⟩).2.1.trans hr.1,
      hr.2.trans (N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩).2.2⟩
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (packedRaw ha) hL ⟨r, hrI⟩
    have hr_eq : a.packedLine.run r = pt (packedRun a.pos u) := by
      have : r = (N4_3Rep.Phi (packedRaw ha) u : ℝ) := (congrArg Subtype.val hu).symm
      rw [this, packedLine_eq_ofRaw ha]
      exact N4_5B.run_Phi (packedRaw_inj ha) u
    have hsu : s ≤ (u : ℝ) := (packedLine_precedes_iff ha hs u.2).1
      ⟨(packedLine_trace ha).symm ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩,
       (packedLine_trace ha).symm ▸ ⟨_, ⟨u, u.2, rfl⟩, rfl⟩, by
        rw [packedLine_firstTime ha hs, packedLine_firstTime ha u.2]
        exact (congrArg Subtype.val hu).symm ▸ hr.1⟩
    have hut : (u : ℝ) ≤ t := (packedLine_precedes_iff ha u.2 ht).1
      ⟨(packedLine_trace ha).symm ▸ ⟨_, ⟨u, u.2, rfl⟩, rfl⟩,
       (packedLine_trace ha).symm ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by
        rw [packedLine_firstTime ha u.2, packedLine_firstTime ha ht]
        exact (congrArg Subtype.val hu).symm ▸ hr.2⟩
    exact ⟨packedRun a.pos u, ⟨u, ⟨hsu, hut⟩, rfl⟩, hr_eq.symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    refine ⟨N4_3Rep.Phi (packedRaw ha) ⟨u, huI⟩,
      ⟨N4_3Rep.Phi_mono (packedRaw ha) (show (⟨s, hs⟩ : I) ≤ ⟨u, huI⟩ from hu.1),
       N4_3Rep.Phi_mono (packedRaw ha) (show (⟨u, huI⟩ : I) ≤ ⟨t, ht⟩ from hu.2)⟩, ?_⟩
    rw [packedLine_eq_ofRaw ha]
    exact N4_5B.run_Phi (packedRaw_inj ha) ⟨u, huI⟩

theorem packedLine_between_openTrace {a : Passage} (ha : ProperLine a.pos) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    (a.packedLine.between (pt (packedRun a.pos s)) (pt (packedRun a.pos t))).openTrace =
      pt '' (packedRun a.pos '' Ioo s t) := by
  have h1 := packedLine_firstTime ha hs
  have h2 := packedLine_firstTime ha ht
  have hlt : a.packedLine.firstTime {pt (packedRun a.pos s)} <
      a.packedLine.firstTime {pt (packedRun a.pos t)} := by
    refine lt_of_le_of_ne ((packedLine_precedes_iff ha hs ht).2 hst.le).2.2 fun he => ?_
    have hrun := congrArg a.packedLine.run he
    rw [h1, h2, packedLine_eq_ofRaw ha, N4_5B.run_Phi (packedRaw_inj ha),
      N4_5B.run_Phi (packedRaw_inj ha)] at hrun
    exact hst.ne (packedRun_injOn ha.inj hs ht (OnePoint.coe_injective hrun))
  unfold Curve.between
  rw [N15_1Gaps.openTrace_part' (packedLine_simple ha)
    (h1 ▸ (N4_3Rep.Phi (packedRaw ha) ⟨s, hs⟩).2.1) hlt
    (h2 ▸ (N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩).2.2), h1, h2]
  ext x; constructor
  · rintro ⟨r, hr, rfl⟩
    have hL := N4_5B.clock_pos (packedRaw_inj ha)
    have hrI : r ∈ I := ⟨(N4_3Rep.Phi (packedRaw ha) ⟨s, hs⟩).2.1.trans hr.1.le,
      hr.2.le.trans (N4_3Rep.Phi (packedRaw ha) ⟨t, ht⟩).2.2⟩
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (packedRaw ha) hL ⟨r, hrI⟩
    have hr_eq : a.packedLine.run r = pt (packedRun a.pos u) := by
      have : r = (N4_3Rep.Phi (packedRaw ha) u : ℝ) := (congrArg Subtype.val hu).symm
      rw [this, packedLine_eq_ofRaw ha]
      exact N4_5B.run_Phi (packedRaw_inj ha) u
    have hsu : s < (u : ℝ) := by
      refine lt_of_le_of_ne ((packedLine_precedes_iff ha hs u.2).1
        ⟨(packedLine_trace ha).symm ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩,
         (packedLine_trace ha).symm ▸ ⟨_, ⟨u, u.2, rfl⟩, rfl⟩, by
          rw [h1, packedLine_firstTime ha u.2]
          exact (congrArg Subtype.val hu).symm ▸ hr.1.le⟩) fun h => ?_
      have : u = ⟨s, hs⟩ := Subtype.ext h.symm
      rw [this] at hu; exact hr.1.ne (congrArg Subtype.val hu)
    have hut : (u : ℝ) < t := by
      refine lt_of_le_of_ne ((packedLine_precedes_iff ha u.2 ht).1
        ⟨(packedLine_trace ha).symm ▸ ⟨_, ⟨u, u.2, rfl⟩, rfl⟩,
         (packedLine_trace ha).symm ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by
          rw [packedLine_firstTime ha u.2, h2]
          exact (congrArg Subtype.val hu).symm ▸ hr.2.le⟩) fun h => ?_
      have : u = ⟨t, ht⟩ := Subtype.ext h
      rw [this] at hu; exact hr.2.ne' (congrArg Subtype.val hu)
    exact ⟨packedRun a.pos u, ⟨u, ⟨hsu, hut⟩, rfl⟩, hr_eq.symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    refine ⟨N4_3Rep.Phi (packedRaw ha) ⟨u, huI⟩, ⟨?_, ?_⟩, ?_⟩
    · refine lt_of_le_of_ne (N4_3Rep.Phi_mono (packedRaw ha) (show (⟨s, hs⟩ : I) ≤ ⟨u, huI⟩ from hu.1.le)) fun he => ?_
      have hrun := congrArg a.packedLine.run (congrArg Subtype.val he)
      rw [packedLine_eq_ofRaw ha, N4_5B.run_Phi (packedRaw_inj ha), N4_5B.run_Phi (packedRaw_inj ha)] at hrun
      exact hu.1.ne (packedRun_injOn ha.inj hs huI (OnePoint.coe_injective hrun))
    · refine lt_of_le_of_ne (N4_3Rep.Phi_mono (packedRaw ha) (show (⟨u, huI⟩ : I) ≤ ⟨t, ht⟩ from hu.2.le)) fun he => ?_
      have hrun := congrArg a.packedLine.run (congrArg Subtype.val he)
      rw [packedLine_eq_ofRaw ha, N4_5B.run_Phi (packedRaw_inj ha), N4_5B.run_Phi (packedRaw_inj ha)] at hrun
      exact hu.2.ne (packedRun_injOn ha.inj huI ht (OnePoint.coe_injective hrun))
    · rw [packedLine_eq_ofRaw ha]; exact N4_5B.run_Phi (packedRaw_inj ha) ⟨u, huI⟩

/-! ### Part 3: Side ordering from betweenness (`sides_ordered_of_between`) -/

theorem properLine_of_line {a : Passage} (ha : a.line) : ProperLine a.pos :=
  ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩

theorem upSet_eq_above (a : Passage) : upSet a.pos = a.above := rfl
theorem downSet_eq_below (a : Passage) : downSet a.pos = a.below := rfl

theorem exists_far_up_down {f : ℝ → ℂ} (hf : ProperLine f) :
    (∀ᶠ y : ℝ in atTop, (y : ℂ) * Complex.I ∈ upSet f) ∧
    (∀ᶠ y : ℝ in atBot, (y : ℂ) * Complex.I ∈ downSet f) := by
  obtain ⟨M, hM⟩ := hf.exists_im_bound (-1) 1
  refine ⟨Filter.eventually_atTop.2 ⟨M + 1, fun y hy => ?_⟩,
    Filter.eventually_atBot.2 ⟨-(M + 1), fun y hy => ?_⟩⟩
  · refine hf.mem_upSet_of_ray (z := (y : ℂ) * Complex.I) fun s hs t ht => ?_
    have hre : (f t).re = 0 := by
      have := congrArg Complex.re ht; simpa using this
    have hbd := hM t ⟨by linarith, by linarith⟩
    have him : (f t).im = y + s := by
      have := congrArg Complex.im ht; simpa using this
    linarith [le_abs_self (f t).im]
  · refine hf.mem_downSet_of_ray (z := (y : ℂ) * Complex.I) fun s hs t ht => ?_
    have hre : (f t).re = 0 := by
      have := congrArg Complex.re ht; simpa using this
    have hbd := hM t ⟨by linarith, by linarith⟩
    have him : (f t).im = y - s := by
      have := congrArg Complex.im ht; simpa using this
    linarith [neg_abs_le (f t).im]

/-- **Pure topological side ordering from betweenness (5-line connectedness proof):**
if `a, b, c` are proper lines with `range b ⊆ closure (upSet a) ∩ closure (downSet c)`,
then `downSet a` and `upSet c` are disjoint, `range c ⊆ closure (upSet a)`,
`range a ⊆ closure (downSet c)`, `downSet a ⊆ downSet c`, and `upSet c ⊆ upSet a`. -/
theorem sides_ordered_of_between {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c)) :
    Disjoint (downSet a) (upSet c) ∧
    range c ⊆ closure (upSet a) ∧
    range a ⊆ closure (downSet c) ∧
    downSet a ⊆ downSet c ∧
    upSet c ⊆ upSet a := by
  obtain ⟨haU, haD, haDisj, haCov, haUc, haDc, ⟨Ya1, hYa1⟩, ⟨Ya2, hYa2⟩, haFr⟩ := ha.sides'
  obtain ⟨hbU, hbD, hbDisj, hbCov, hbUc, hbDc, ⟨Yb1, hYb1⟩, ⟨Yb2, hYb2⟩, _⟩ := hb.sides'
  obtain ⟨hcU, hcD, hcDisj, hcCov, hcUc, hcDc, ⟨Yc1, hYc1⟩, ⟨Yc2, hYc2⟩, hcFr⟩ := hc.sides'
  have hDisj : Disjoint (downSet a) (upSet c) := by
    rw [Set.disjoint_left]
    intro w hwA hwC
    have hsub : downSet a ∪ upSet c ⊆ (range b)ᶜ := by
      rintro z (hzA | hzC) hzb
      · exact haDisj.symm.closure_right.le_bot ⟨hzA, (hbet hzb).1⟩
      · exact hcDisj.closure_right.le_bot ⟨hzC, (hbet hzb).2⟩
    have hconn : IsPreconnected (downSet a ∪ upSet c) :=
      haDc.union' ⟨w, hwA, hwC⟩ hcUc
    let y₁ : ℝ := max Yc1 Yb1
    let y₂ : ℝ := min Ya2 Yb2
    have hy₁C : (y₁ : ℂ) * Complex.I ∈ upSet c := hYc1 y₁ (le_max_left _ _)
    have hy₁B : (y₁ : ℂ) * Complex.I ∈ upSet b := hYb1 y₁ (le_max_right _ _)
    have hy₂A : (y₂ : ℂ) * Complex.I ∈ downSet a := hYa2 y₂ (min_le_left _ _)
    have hy₂B : (y₂ : ℂ) * Complex.I ∈ downSet b := hYb2 y₂ (min_le_right _ _)
    have hcc : (y₁ : ℂ) * Complex.I ∈ connectedComponentIn (range b)ᶜ ((y₂ : ℂ) * Complex.I) :=
      hconn.subset_connectedComponentIn (Or.inl hy₂A) hsub (Or.inr hy₁C)
    rw [cc_eq_of_split hbD hbU hbDisj.symm (by rw [union_comm]; exact hbCov) hbDc hy₂B] at hcc
    exact Set.disjoint_left.1 hbDisj hy₁B hcc
  have hrc : range c ⊆ closure (upSet a) := by
    intro z hzc
    have hnot : z ∉ downSet a := fun hzD =>
      hDisj.closure_right.le_bot ⟨hzD, (hcFr hzc).1⟩
    by_cases hza : z ∈ range a
    · exact (haFr hza).1
    · have hmem : z ∈ upSet a ∪ downSet a := haCov.symm ▸ hza
      exact subset_closure (hmem.resolve_right hnot)
  have hra : range a ⊆ closure (downSet c) := by
    intro z hza
    have hnot : z ∉ upSet c := fun hzU =>
      hDisj.symm.closure_right.le_bot ⟨hzU, (haFr hza).2⟩
    by_cases hzc : z ∈ range c
    · exact (hcFr hzc).2
    · have hmem : z ∈ upSet c ∪ downSet c := hcCov.symm ▸ hzc
      exact subset_closure (hmem.resolve_left hnot)
  have hDD : downSet a ⊆ downSet c := by
    have hsub : downSet a ⊆ (range c)ᶜ := fun z hzA hzc =>
      haDisj.symm.closure_right.le_bot ⟨hzA, hrc hzc⟩
    let y₂ : ℝ := min Ya2 Yc2
    have hy₂A : (y₂ : ℂ) * Complex.I ∈ downSet a := hYa2 y₂ (min_le_left _ _)
    have hy₂C : (y₂ : ℂ) * Complex.I ∈ downSet c := hYc2 y₂ (min_le_right _ _)
    have hcc := haDc.subset_connectedComponentIn hy₂A hsub
    rwa [cc_eq_of_split hcD hcU hcDisj.symm (by rw [union_comm]; exact hcCov) hcDc hy₂C] at hcc
  have hUU : upSet c ⊆ upSet a := by
    have hsub : upSet c ⊆ (range a)ᶜ := fun z hzC hza =>
      hcDisj.closure_right.le_bot ⟨hzC, hra hza⟩
    let y₁ : ℝ := max Yc1 Ya1
    have hy₁C : (y₁ : ℂ) * Complex.I ∈ upSet c := hYc1 y₁ (le_max_left _ _)
    have hy₁A : (y₁ : ℂ) * Complex.I ∈ upSet a := hYa1 y₁ (le_max_right _ _)
    have hcc := hcUc.subset_connectedComponentIn hy₁C hsub
    rwa [cc_eq_of_split haU haD haDisj haCov haUc hy₁A] at hcc
  exact ⟨hDisj, hrc, hra, hDD, hUU⟩

/-! ### Part 4: Deck shifts & `Complex.exp` bijection (`BijOn` and `IsComp`) -/

theorem deck_apply (k : ℤ) (z : ℂ) : deck k z = z + (fullTurn : ℂ) * (k : ℂ) * Complex.I := rfl

theorem deck_add (j k : ℤ) (z : ℂ) : deck j (deck k z) = deck (j + k) z := by
  simp only [deck_apply]; push_cast; ring

theorem deck_zero (z : ℂ) : deck 0 z = z := by simp [deck_apply]

theorem deck_sub_cancel (k : ℤ) (z : ℂ) : deck (-k) (deck k z) = z := by
  rw [deck_add, neg_add_cancel, deck_zero]

theorem deck_mem_upSet_iff {f : ℝ → ℂ} (hf : ProperLine f) (k : ℤ) (z : ℂ) :
    deck k z ∈ upSet (deck k ∘ f) ↔ z ∈ upSet f := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)
  have hcomp : range (deck k ∘ f) = h '' range f := by
    ext w; simp [h, deck_apply]
  have hcompl : (range (deck k ∘ f))ᶜ = h '' (range f)ᶜ := by
    rw [hcomp, h.image_compl]
  obtain ⟨hfU, hfD, hfDisj, hfCov, hfUc, _, ⟨Y1, hY1⟩, _⟩ := hf.sides'
  obtain ⟨hkU, hkD, hkDisj, hkCov, hkUc, _, ⟨Yk1, hYk1⟩, _⟩ := (properLine_deck hf k).sides'
  have hY_big : ∀ y ≥ max Y1 (Yk1 - fullTurn * k),
      h ((y : ℂ) * Complex.I) ∈ upSet (deck k ∘ f) := by
    intro y hy
    have h1 : h ((y : ℂ) * Complex.I) = (((y + fullTurn * k : ℝ) : ℂ) * Complex.I) := by
      simp [h]; ring
    rw [h1]
    exact hYk1 (y + fullTurn * k) (by linarith [le_max_right Y1 (Yk1 - fullTurn * k)])
  let y₀ : ℝ := max Y1 (Yk1 - fullTurn * k)
  have hU_eq : h '' upSet f = upSet (deck k ∘ f) := by
    have hcc1 : connectedComponentIn (range f)ᶜ ((y₀ : ℂ) * Complex.I) = upSet f :=
      cc_eq_of_split hfU hfD hfDisj hfCov hfUc (hY1 y₀ (le_max_left _ _))
    have hcc2 : connectedComponentIn (range (deck k ∘ f))ᶜ (h ((y₀ : ℂ) * Complex.I)) = upSet (deck k ∘ f) :=
      cc_eq_of_split hkU hkD hkDisj hkCov hkUc (hY_big y₀ le_rfl)
    rw [← hcc1, ← hcc2, hcompl]
    exact h.image_connectedComponentIn _
  change h z ∈ upSet (deck k ∘ f) ↔ z ∈ upSet f
  rw [← hU_eq]
  exact h.injective.mem_set_image

theorem deck_mem_downSet_iff {f : ℝ → ℂ} (hf : ProperLine f) (k : ℤ) (z : ℂ) :
    deck k z ∈ downSet (deck k ∘ f) ↔ z ∈ downSet f := by
  obtain ⟨_, _, hfDisj, hfCov, _, _, _, _, _⟩ := hf.sides'
  obtain ⟨_, _, hkDisj, hkCov, _, _, _, _, _⟩ := (properLine_deck hf k).sides'
  have hrange : deck k z ∈ range (deck k ∘ f) ↔ z ∈ range f := by
    constructor
    · rintro ⟨t, ht⟩
      have := congrArg (deck (-k)) ht
      simp only [Function.comp_apply, deck_sub_cancel] at this
      exact ⟨t, this⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
  constructor
  · intro hkd
    have hnotr : z ∉ range f := fun hr =>
      (hkCov ▸ Or.inr hkd : deck k z ∉ range (deck k ∘ f)) (hrange.2 hr)
    have hnotu : z ∉ upSet f := fun hu =>
      Set.disjoint_left.1 hkDisj ((deck_mem_upSet_iff hf k z).2 hu) hkd
    exact (hfCov.symm ▸ hnotr : z ∈ upSet f ∪ downSet f).resolve_left hnotu
  · intro hd
    have hnotr : deck k z ∉ range (deck k ∘ f) := fun hr =>
      (hfCov ▸ Or.inr hd : z ∉ range f) (hrange.1 hr)
    have hnotu : deck k z ∉ upSet (deck k ∘ f) := fun hu =>
      Set.disjoint_left.1 hfDisj ((deck_mem_upSet_iff hf k z).1 hu) hd
    exact (hkCov.symm ▸ hnotr : deck k z ∈ upSet (deck k ∘ f) ∪ downSet (deck k ∘ f)).resolve_left hnotu

theorem upSet_deck_mono {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : upSet (deck 1 ∘ f) ⊆ upSet f) :
    ∀ k : ℕ, upSet (deck (k : ℤ) ∘ f) ⊆ upSet f
  | 0 => by
      have : deck (0 : ℤ) ∘ f = f := funext fun t => deck_zero (f t)
      rw [this]
  | k + 1 => by
      intro z hz
      have hshift : deck (-(k : ℤ)) z ∈ upSet (deck 1 ∘ f) := by
        have hcomp : deck (-(k : ℤ)) ∘ (deck ((k + 1 : ℕ) : ℤ) ∘ f) = deck 1 ∘ f := by
          funext t; simp only [Function.comp_apply, deck_add]; push_cast; ring_nf
        have := (deck_mem_upSet_iff (properLine_deck hf (k + 1 : ℕ)) (-(k : ℤ)) z).2 hz
        rwa [hcomp] at this
      have h2 : deck (-(k : ℤ)) z ∈ upSet f := h1 hshift
      have h3 : z ∈ upSet (deck (k : ℤ) ∘ f) := by
        have := (deck_mem_upSet_iff hf (k : ℤ) (deck (-(k : ℤ)) z)).2 h2
        rwa [deck_add, add_neg_cancel, deck_zero] at this
      exact upSet_deck_mono hf h1 k h3

theorem downSet_deck_mono {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : downSet f ⊆ downSet (deck 1 ∘ f)) :
    ∀ k : ℕ, downSet (deck (-(k : ℤ)) ∘ f) ⊆ downSet f
  | 0 => by
      have : deck (-(0 : ℕ) : ℤ) ∘ f = f := funext fun t => by simp [deck_zero]
      rw [this]
  | k + 1 => by
      intro z hz
      have hshift : deck ((k + 1 : ℕ) : ℤ) z ∈ downSet f := by
        have hcomp : deck ((k + 1 : ℕ) : ℤ) ∘ (deck (-((k + 1 : ℕ) : ℤ)) ∘ f) = f := by
          funext t; simp only [Function.comp_apply, deck_add, add_neg_cancel, deck_zero]
        have := (deck_mem_downSet_iff (properLine_deck hf (-((k + 1 : ℕ) : ℤ))) ((k + 1 : ℕ) : ℤ) z).2 hz
        rwa [hcomp] at this
      have h2 : deck ((k + 1 : ℕ) : ℤ) z ∈ downSet (deck 1 ∘ f) := h1 hshift
      have h3 : deck (k : ℤ) z ∈ downSet f := by
        have hcomp : deck (-1 : ℤ) ∘ (deck 1 ∘ f) = f := by
          funext t; simp only [Function.comp_apply, deck_add]; norm_num; exact deck_zero _
        have := (deck_mem_downSet_iff (properLine_deck hf 1) (-1) (deck ((k + 1 : ℕ) : ℤ) z)).2 h2
        rw [hcomp, deck_add] at this
        simpa [show (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) by omega] using this
      have h4 : z ∈ downSet (deck (-(k : ℤ)) ∘ f) := by
        have := (deck_mem_downSet_iff hf (-(k : ℤ)) (deck (k : ℤ) z)).2 h3
        rwa [deck_add, neg_add_cancel, deck_zero] at this
      exact downSet_deck_mono hf h1 k h4

theorem upSet_deck_antitone {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : upSet (deck 1 ∘ f) ⊆ upSet f) {i j : ℤ} (hij : i ≤ j) :
    upSet (deck j ∘ f) ⊆ upSet (deck i ∘ f) := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hij
  intro z hz
  have hshift : deck (-i) z ∈ upSet (deck (k : ℤ) ∘ f) := by
    have hcomp : deck (-i) ∘ (deck (i + k) ∘ f) = deck (k : ℤ) ∘ f := by
      funext t; simp only [Function.comp_apply, deck_add, neg_add_cancel_left]
    have := (deck_mem_upSet_iff (properLine_deck hf (i + k)) (-i) z).2 hz
    rwa [hcomp] at this
  have h2 := upSet_deck_mono hf h1 k hshift
  have := (deck_mem_upSet_iff hf i (deck (-i) z)).2 h2
  rwa [deck_add, add_neg_cancel, deck_zero] at this

theorem downSet_deck_monotone {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : downSet f ⊆ downSet (deck 1 ∘ f)) {i j : ℤ} (hij : i ≤ j) :
    downSet (deck i ∘ f) ⊆ downSet (deck j ∘ f) := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hij
  intro z hz
  have hshift : deck (-(i + k)) z ∈ downSet (deck (-(k : ℤ)) ∘ f) := by
    have hcomp : deck (-(i + k)) ∘ (deck i ∘ f) = deck (-(k : ℤ)) ∘ f := by
      funext t; simp only [Function.comp_apply, deck_add]; congr 1; omega
    have := (deck_mem_downSet_iff (properLine_deck hf i) (-(i + k)) z).2 hz
    rwa [hcomp] at this
  have h2 := downSet_deck_mono hf h1 k hshift
  have := (deck_mem_downSet_iff hf (i + k) (deck (-(i + k)) z)).2 h2
  rwa [deck_add, add_neg_cancel, deck_zero] at this

/-- **Clause 4 of `logPartition`**: `Complex.exp` maps `a.gapRegion c` bijectively onto `a.slitRegion`. -/
theorem bijOn_exp_gapRegion {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hc_deck : c.pos = deck 1 ∘ a.pos)
    (hbet : a.between b c) :
    BijOn Complex.exp (a.gapRegion c) a.slitRegion := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have hDD1 : downSet a.pos ⊆ downSet (deck 1 ∘ a.pos) := hc_deck ▸ hord.2.2.2.1
  have hUU1 : upSet (deck 1 ∘ a.pos) ⊆ upSet a.pos := hc_deck ▸ hord.2.2.2.2
  have hgap : a.gapRegion c = upSet a.pos ∩ downSet (deck 1 ∘ a.pos) := by
    unfold Passage.gapRegion Passage.above Passage.below; rw [hc_deck]; rfl
  rw [hgap]
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo: `z ∈ upSet a ∩ downSet (deck 1 ∘ a)` cannot equal `a.pos t + 2πi k` for any `k : ℤ`.
    intro z ⟨hzu, hzd⟩
    rw [Passage.slitRegion, mem_compl_iff, mem_insert_iff]
    rintro (h0 | ⟨w, ⟨t, rfl⟩, hexp⟩)
    · exact Complex.exp_ne_zero z h0.symm
    · rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hzk : z = deck (-k) (a.pos t) := by
        simp only [deck_apply, fullTurn]
        have : z = a.pos t - (k : ℂ) * (2 * ↑π * Complex.I) := by linear_combination -hk
        rw [this]; push_cast; ring
      have hmem_k : z ∈ range (deck (-k) ∘ a.pos) := ⟨t, hzk.symm⟩
      rcases lt_trichotomy (-k) 0 with hneg | hzero | hpos
      · -- `-k ≤ -1`: `range (deck (-k) ∘ a) ⊆ closure (downSet (deck (-k) ∘ a)) ⊆ closure (downSet a)`
        have hcl : z ∈ closure (downSet (deck (-k) ∘ a.pos)) :=
          ((properLine_deck ha (-k)).subset_closure_sides hmem_k).2
        have hcl0 : z ∈ closure (downSet a.pos) :=
          closure_mono (downSet_deck_monotone ha hDD1 hneg.le) hcl
        exact ha.sides'.2.2.1.closure_right.le_bot ⟨hzu, hcl0⟩
      · -- `-k = 0`: `z ∈ range a.pos`, contradicting `z ∈ upSet a.pos`
        rw [hzero] at hmem_k
        have hmem0 : z ∈ range a.pos := by simpa [deck_zero] using hmem_k
        exact (ha.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a.pos) hmem0
      · -- `-k ≥ 1`: `range (deck (-k) ∘ a) ⊆ closure (upSet (deck 1 ∘ a))`
        have hcl : z ∈ closure (upSet (deck (-k) ∘ a.pos)) :=
          ((properLine_deck ha (-k)).subset_closure_sides hmem_k).1
        have hcl1 : z ∈ closure (upSet (deck 1 ∘ a.pos)) :=
          closure_mono (upSet_deck_antitone ha hUU1 (by omega : (1 : ℤ) ≤ -k)) hcl
        exact (properLine_deck ha 1).sides'.2.2.1.symm.closure_right.le_bot ⟨hzd, hcl1⟩
  · -- InjOn: if `exp z₁ = exp z₂` with `z₁, z₂ ∈ upSet a ∩ downSet (deck 1 ∘ a)`, then `k = 0`.
    intro z₁ ⟨h1u, h1d⟩ z₂ ⟨h2u, h2d⟩ hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hdeck : z₁ = deck k z₂ := by
      simp only [deck_apply, fullTurn]; rw [hk]; ring
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · -- `k ≤ -1`, so `-k ≥ 1`: `z₂ = deck (-k) z₁ ∈ upSet (deck (-k) ∘ a) ⊆ upSet (deck 1 ∘ a)`
      have hz2 : z₂ = deck (-k) z₁ := by rw [hdeck, deck_sub_cancel]
      have hu2 : z₂ ∈ upSet (deck (-k) ∘ a.pos) := hz2 ▸ (deck_mem_upSet_iff ha (-k) z₁).2 h1u
      have hu1 : z₂ ∈ upSet (deck 1 ∘ a.pos) := upSet_deck_antitone ha hUU1 (by omega : (1 : ℤ) ≤ -k) hu2
      exact (Set.disjoint_left.1 (properLine_deck ha 1).sides'.2.2.1 hu1 h2d).elim
    · rw [hdeck, deck_zero]
    · -- `k ≥ 1`: `z₁ = deck k z₂ ∈ upSet (deck k ∘ a) ⊆ upSet (deck 1 ∘ a)`, contradicting `h1d`!
      have hu1 : z₁ ∈ upSet (deck k ∘ a.pos) := hdeck ▸ (deck_mem_upSet_iff ha k z₂).2 h2u
      have hu1' : z₁ ∈ upSet (deck 1 ∘ a.pos) := upSet_deck_antitone ha hUU1 (by omega : (1 : ℤ) ≤ k) hu1
      exact (Set.disjoint_left.1 (properLine_deck ha 1).sides'.2.2.1 hu1' h1d).elim
  · -- SurjOn: pick `z₀` with `exp z₀ = w`, take the least `k : ℤ` with `deck k z₀ ∈ upSet a`.
    intro w hw
    rw [Passage.slitRegion, mem_compl_iff, mem_insert_iff] at hw
    push_neg at hw
    obtain ⟨hw0, hwnot⟩ := hw
    let z₀ : ℂ := Complex.log w
    have hexp0 : Complex.exp z₀ = w := Complex.exp_log hw0
    have hnot_range : ∀ k : ℤ, deck k z₀ ∉ range a.pos := by
      rintro k ⟨t, ht⟩
      apply hwnot
      refine ⟨a.pos t, mem_range_self t, ?_⟩
      rw [ht, deck_apply, fullTurn, Complex.exp_add, mul_assoc,
        show (2 * ↑π : ℂ) * ((k : ℂ) * Complex.I) = (k : ℂ) * (2 * ↑π * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp0]
    obtain ⟨M, hM⟩ := ha.exists_im_bound (z₀.re - 1) (z₀.re + 1)
    have hfar_up : ∃ K : ℤ, ∀ k : ℤ, K ≤ k → deck k z₀ ∈ upSet a.pos := by
      obtain ⟨K, hK⟩ := exists_int_gt ((M + 1 - z₀.im) / fullTurn)
      refine ⟨K, fun k hk => ?_⟩
      refine ha.mem_upSet_of_ray (z := deck k z₀) fun s hs t ht => ?_
      have hre : (a.pos t).re = z₀.re := by
        have := congrArg Complex.re ht; simp [deck_apply, fullTurn] at this; exact this
      have him : (a.pos t).im = z₀.im + fullTurn * (k : ℝ) + s := by
        have := congrArg Complex.im ht; simp [deck_apply, fullTurn] at this; linarith
      have hbd := hM t ⟨by linarith, by linarith⟩
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hk' : (M + 1 - z₀.im) / fullTurn < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
      have hmul : M + 1 - z₀.im < fullTurn * (k : ℝ) := by
        have := (div_lt_iff₀ hft).1 hk'; linarith
      linarith [le_abs_self (a.pos t).im]
    have hfar_dn : ∃ K : ℤ, ∀ k : ℤ, k ≤ K → deck k z₀ ∈ downSet a.pos := by
      obtain ⟨K, hK⟩ := exists_int_lt ((-(M + 1) - z₀.im) / fullTurn)
      refine ⟨K, fun k hk => ?_⟩
      refine ha.mem_downSet_of_ray (z := deck k z₀) fun s hs t ht => ?_
      have hre : (a.pos t).re = z₀.re := by
        have := congrArg Complex.re ht; simp [deck_apply, fullTurn] at this; exact this
      have him : (a.pos t).im = z₀.im + fullTurn * (k : ℝ) - s := by
        have := congrArg Complex.im ht; simp [deck_apply, fullTurn] at this; linarith
      have hbd := hM t ⟨by linarith, by linarith⟩
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hk' : (k : ℝ) < (-(M + 1) - z₀.im) / fullTurn := (by exact_mod_cast hk : (k : ℝ) ≤ K).trans_lt hK
      have hmul : fullTurn * (k : ℝ) < -(M + 1) - z₀.im := by
        have := (lt_div_iff₀ hft).1 hk'; linarith
      linarith [neg_abs_le (a.pos t).im]
    obtain ⟨Ku, hKu⟩ := hfar_up
    obtain ⟨Kd, hKd⟩ := hfar_dn
    -- Find least `n : ℕ` such that `deck (Kd + n) z₀ ∈ upSet a.pos`!
    have hex_n : ∃ n : ℕ, deck (Kd + (n : ℤ)) z₀ ∈ upSet a.pos := by
      refine ⟨(max (Ku - Kd) 0).toNat, hKu _ ?_⟩
      have : (0 : ℤ) ≤ max (Ku - Kd) 0 := le_max_right _ _
      have hcoe : ((max (Ku - Kd) 0).toNat : ℤ) = max (Ku - Kd) 0 := Int.toNat_of_nonneg this
      rw [hcoe]; linarith [le_max_left (Ku - Kd) 0]
    let n₀ : ℕ := Nat.find hex_n
    have hn₀ : deck (Kd + (n₀ : ℤ)) z₀ ∈ upSet a.pos := Nat.find_spec hex_n
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Int.ofNat_zero, add_zero] at hn₀
      exact Set.disjoint_left.1 ha.sides'.2.2.1 hn₀ (hKd Kd le_rfl)
    have hprev_not : deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀ ∉ upSet a.pos :=
      Nat.find_min hex_n (Nat.sub_lt hn₀_pos one_pos)
    have hprev_dn : deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀ ∈ downSet a.pos :=
      (ha.sides'.2.2.2.1.symm ▸ hnot_range _ : _ ∈ upSet a.pos ∪ downSet a.pos).resolve_left hprev_not
    have hstep : deck (Kd + (n₀ : ℤ)) z₀ = deck 1 (deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀) := by
      rw [deck_add]; congr 1; omega
    have hzd : deck (Kd + (n₀ : ℤ)) z₀ ∈ downSet (deck 1 ∘ a.pos) :=
      hstep ▸ (deck_mem_downSet_iff ha 1 _).2 hprev_dn
    refine ⟨deck (Kd + (n₀ : ℤ)) z₀, ⟨hn₀, hzd⟩, ?_⟩
    rw [deck_apply, fullTurn, Complex.exp_add, mul_assoc,
      show (2 * ↑π : ℂ) * (((Kd + (n₀ : ℤ) : ℤ) : ℂ) * Complex.I) =
        ((Kd + (n₀ : ℤ) : ℤ) : ℂ) * (2 * ↑π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp0]

/-- **Clause 5a of `logPartition`**: `Complex.exp` maps every connected component of `a.gapRegion c`
onto a connected component of `a.slitRegion`. -/
theorem isComp_exp_image_of_gapRegion {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hc_deck : c.pos = deck 1 ∘ a.pos)
    (hbet : a.between b c) {U : Set ℂ} (hU : IsComp (a.gapRegion c) U) :
    IsComp a.slitRegion (Complex.exp '' U) := by
  have hbij := bijOn_exp_gapRegion ha hb hc hc_deck hbet
  have hG_open : IsOpen (a.gapRegion c) := ha.sides'.1.inter hc.sides'.2.1
  obtain ⟨z₀, hz₀G, rfl⟩ := hU
  have hU_open : IsOpen (connectedComponentIn (a.gapRegion c) z₀) :=
    hG_open.connectedComponentIn
  have hRest_open : IsOpen (a.gapRegion c \ connectedComponentIn (a.gapRegion c) z₀) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzG, hznot⟩
    refine mem_of_superset (hG_open.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzG)) ?_
    intro w hw
    refine ⟨connectedComponentIn_subset _ _ hw, fun hwin => hznot ?_⟩
    have heq := connectedComponentIn_eq hw
    have heq2 := connectedComponentIn_eq hwin
    rw [heq] at heq2
    exact heq2 ▸ mem_connectedComponentIn hzG
  have hImg_open : IsOpen (Complex.exp '' connectedComponentIn (a.gapRegion c) z₀) :=
    Complex.isOpenMap_exp _ hU_open
  have hRest_img_open : IsOpen (Complex.exp '' (a.gapRegion c \ connectedComponentIn (a.gapRegion c) z₀)) :=
    Complex.isOpenMap_exp _ hRest_open
  have hDisj : Disjoint (Complex.exp '' connectedComponentIn (a.gapRegion c) z₀)
      (Complex.exp '' (a.gapRegion c \ connectedComponentIn (a.gapRegion c) z₀)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨hyG, hynot⟩, heq⟩
    have hxG : x ∈ a.gapRegion c := connectedComponentIn_subset _ _ hx
    exact hynot (hbij.injOn hxG hyG heq.symm ▸ hx)
  have hCov : (Complex.exp '' connectedComponentIn (a.gapRegion c) z₀) ∪
      (Complex.exp '' (a.gapRegion c \ connectedComponentIn (a.gapRegion c) z₀)) = a.slitRegion := by
    rw [← image_union, union_diff_cancel (connectedComponentIn_subset _ _)]
    exact hbij.image_eq
  have hPre : IsPreconnected (Complex.exp '' connectedComponentIn (a.gapRegion c) z₀) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn
  refine ⟨Complex.exp z₀, hbij.mapsTo hz₀G, ?_⟩
  exact (cc_eq_of_split hImg_open hRest_img_open hDisj hCov hPre
    (mem_image_of_mem _ (mem_connectedComponentIn hz₀G))).symm

end IGBlueprint.Lib.N29_5
