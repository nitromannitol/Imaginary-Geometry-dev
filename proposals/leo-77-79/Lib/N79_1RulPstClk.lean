import IGBlueprint.Lib.N79_1RulPstWay
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N63_7FinCur

/-!
# `ClockStep`: the clock

`kap C` is the total clock of the curve plus the greatest distance of its points from `0`. Both are Borel functions of the curve, so no
parametrization is needed. Along a simple half path from `0` to `∞` the clock of the path up to the time `t` is continuous and strictly increasing
in `t`, and it goes from `0` to `∞` (`Tm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Clk

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll N79_1RulPst
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N62_7Fin (Clocked Clk exists_clocked ofFun_reparam)
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg measurable_Lc)
open N40_4Fin (hcf hcf_cont)

/-- Countably many places, dense in `[0, 1]`. -/
def pl (n : ℕ) : unitInterval := TopologicalSpace.denseSeq unitInterval n

/-- The greatest distance from `0`. -/
def rad (C : Curve) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal ‖value (C.run (pl n))‖

/-- **The clock.** -/
def kap (C : Curve) : ℝ≥0 := (Lc C).toNNReal + (rad C).toNNReal

theorem measurable_rad : Measurable rad :=
  Measurable.iSup fun n => (N1_1.measurable_value.comp (N1_1.measurable_run (pl n : ℝ))).norm.ennreal_ofReal

theorem measurable_kap : Measurable kap := measurable_Lc.real_toNNReal.add measurable_rad.ennreal_toNNReal

/-- The distance along a path in the plane. -/
theorem rad_eq {g : ℝ → ℂ} (hg : Continuous g) :
    rad (Curve.ofFun fun u => pt (g u)) = ENNReal.ofReal (sSup ((fun u => ‖g u‖) '' Icc (0 : ℝ) 1)) := by
  set F : ℝ → Sph := fun u => pt (g u) with hF
  have hFc : Continuous F := OnePoint.continuous_coe.comp hg
  obtain ⟨φ, hφ⟩ := exists_clocked hFc.continuousOn
  have hb : BddAbove ((fun u => ‖g u‖) '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hg.norm).bddAbove
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).run t = pt (g u) := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := hφ.surj ht
    exact ⟨u, hu, hφ.run u hu⟩
  have hc : Continuous fun t : unitInterval => ENNReal.ofReal ‖value ((Curve.ofFun F).run t)‖ := by
    refine ENNReal.continuous_ofReal.comp (Continuous.norm (continuous_iff_continuousAt.2 fun t => ?_))
    obtain ⟨u, -, e⟩ := hr t t.2
    refine ContinuousAt.comp (g := value) ?_ ((N17_2Window.continuous_run _).comp continuous_subtype_val).continuousAt
    show ContinuousAt value ((Curve.ofFun F).run t)
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id
  have hall : ∀ t : unitInterval, ENNReal.ofReal ‖value ((Curve.ofFun F).run t)‖ ≤ rad (Curve.ofFun F) := by
    have h1 : IsClosed {t : unitInterval | ENNReal.ofReal ‖value ((Curve.ofFun F).run t)‖ ≤ rad (Curve.ofFun F)} := isClosed_le hc continuous_const
    have h2 : range pl ⊆ {t : unitInterval | ENNReal.ofReal ‖value ((Curve.ofFun F).run t)‖ ≤ rad (Curve.ofFun F)} := by
      rintro _ ⟨n, rfl⟩
      exact le_iSup (fun n : ℕ => ENNReal.ofReal ‖value ((Curve.ofFun F).run (pl n))‖) n
    exact fun t => h1.closure_subset_iff.2 h2 (TopologicalSpace.denseRange_denseSeq unitInterval t)
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · obtain ⟨u, hu, e⟩ := hr (pl n) (pl n).2
    rw [e]
    exact ENNReal.ofReal_le_ofReal (le_csSup hb ⟨u, hu, rfl⟩)
  · obtain ⟨u, hu, e⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.2 zero_le_one) hg.norm.continuousOn
    rw [e]
    have h1 := hall ⟨φ u, hφ.maps hu⟩
    rwa [show (Curve.ofFun F).run ((⟨φ u, hφ.maps hu⟩ : unitInterval) : ℝ) = pt (g u) from hφ.run u hu] at h1

variable {X : HalfPath}

/-- The greatest distance from `0` up to the time `t`. -/
def far (X : HalfPath) (t : ℝ≥0) : ℝ := sSup ((fun u : ℝ => ‖X.η (t * u).toNNReal‖) '' Icc (0 : ℝ) 1)

theorem far_cont (hX : X.valid) : Continuous (far X) := by
  refine IsCompact.continuous_sSup (f := fun (t : ℝ≥0) (u : ℝ) => ‖X.η (t * u).toNNReal‖) isCompact_Icc ?_
  exact (hX.1.comp (by fun_prop)).norm

theorem le_far (hX : X.valid) {s t : ℝ≥0} (h : s ≤ t) : ‖X.η s‖ ≤ far X t := by
  have hc : Continuous fun u : ℝ => ‖X.η (t * u).toNNReal‖ := (hX.1.comp (by fun_prop)).norm
  refine le_csSup (isCompact_Icc.image hc).bddAbove ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [le_antisymm h zero_le]
  · refine ⟨(s : ℝ) / t, ⟨by positivity, (div_le_one (by positivity)).2 h⟩, ?_⟩
    have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
    show ‖X.η ((t : ℝ) * (s / t)).toNNReal‖ = _
    rw [mul_div_cancel₀ _ ht', Real.toNNReal_coe]

theorem far_mono (hX : X.valid) : Monotone (far X) := fun s t h => by
  refine csSup_le ((nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact le_far hX ((Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right s.2 hu.2)).trans h)

theorem far_zero (hX : X.valid) : far X 0 = 0 := by
  have : (fun u : ℝ => ‖X.η ((0 : ℝ≥0) * u).toNNReal‖) = fun _ => 0 := by
    funext u; simp [hX.2.1]
  rw [far, this, (nonempty_Icc.2 zero_le_one).image_const, csSup_singleton]

/-- The place of the time `t` in the curve of the whole path. -/
theorem place_run (hX : X.valid) {φ : ℝ → ℝ} (hφ : Clocked (hcf X) φ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (hcurve X).part 0 (φ u) = runTo X (tm u).toNNReal :=
  (N63_7Fin.part_begin hφ ⟨hu.1, hu.2.le⟩).trans (whole_part hX hu)

/-- The place in the unit interval of the time `t`. -/
def un (t : ℝ≥0) : ℝ := t / (1 + t)

theorem un_mem (t : ℝ≥0) : un t ∈ Ico (0 : ℝ) 1 :=
  ⟨by unfold un; positivity, by unfold un; rw [div_lt_one (by positivity)]; linarith⟩

theorem tm_un (t : ℝ≥0) : (tm (un t)).toNNReal = t := by
  have h : (0 : ℝ) < 1 + t := by positivity
  have : tm (un t) = t := by unfold tm un; field_simp; ring
  rw [this, Real.toNNReal_coe]

theorem un_tm {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : un (tm u).toNNReal = u := by
  have h : 0 < 1 - u := by linarith [hu.2]
  unfold un
  rw [Real.coe_toNNReal (tm u) (div_nonneg hu.1 h.le)]
  unfold tm; field_simp; ring

theorem un_mono : StrictMono un := fun s t h => by
  have h' : (s : ℝ) < t := h
  unfold un
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem un_cont : Continuous un := by
  unfold un
  exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by positivity

theorem hcf_clock (hX : X.valid) (hi : Function.Injective X.η) : ∃ φ, Clocked (hcf X) φ ∧ StrictMonoOn φ (Icc 0 1) := by
  obtain ⟨φ, hφ⟩ := exists_clocked (hcf_cont hX)
  refine ⟨φ, hφ, hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' ?_⟩⟩
  exact hcf_inj hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e

theorem kap_runTo (hX : X.valid) {φ : ℝ → ℝ} (hφ : Clocked (hcf X) φ) (t : ℝ≥0) :
    kap (runTo X t) = (φ (un t) * Lc (hcurve X)).toNNReal + (far X t).toNNReal := by
  have h1 := place_run hX hφ (un_mem t)
  rw [tm_un] at h1
  unfold kap
  congr 1
  · rw [← h1, Lc_part _ (hφ.maps (Ico_subset_Icc_self (un_mem t)))]
  · rw [runTo_coe, rad_eq (g := fun u => X.η (t * u).toNNReal) (hX.1.comp (by fun_prop))]
    rfl

/-- **The clock along the path.** -/
theorem kap_props (hX : X.valid) (hi : Function.Injective X.η) :
    StrictMono (fun t : ℝ≥0 => kap (runTo X t)) ∧ Function.Surjective fun t : ℝ≥0 => kap (runTo X t) := by
  obtain ⟨φ, hφ, hs⟩ := hcf_clock hX hi
  simp only [kap_runTo hX hφ]
  have hI : ∀ t, un t ∈ Icc (0 : ℝ) 1 := fun t => Ico_subset_Icc_self (un_mem t)
  have hL : 0 < Lc (hcurve X) := by
    refine N1_1.Lc_pos_of_ne ?_
    have h1 : (hcurve X).start = hcf X 0 := hφ.start
    have h2 : (hcurve X).finish = hcf X 1 := hφ.finish
    rw [h1, h2]
    intro e
    exact zero_ne_one (hcf_inj hi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)
  have hm : StrictMono fun t : ℝ≥0 => (φ (un t) * Lc (hcurve X)).toNNReal + (far X t).toNNReal := fun s t h => by
    refine add_lt_add_of_lt_of_le ?_ (Real.toNNReal_le_toNNReal (far_mono hX h.le))
    have h1 := hs (hI s) (hI t) (un_mono h)
    exact (Real.toNNReal_lt_toNNReal_iff (mul_pos ((hφ.maps (hI s)).1.trans_lt h1) hL)).2 (mul_lt_mul_of_pos_right h1 hL)
  refine ⟨hm, fun c => ?_⟩
  have hc : Continuous fun t : ℝ≥0 => (φ (un t) * Lc (hcurve X)).toNNReal + (far X t).toNNReal := by
    refine (continuous_real_toNNReal.comp ((hφ.cont.comp_continuous un_cont hI).mul continuous_const)).add
      (continuous_real_toNNReal.comp (far_cont hX))
  refine mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ?_
  · have : un 0 = 0 := by simp [un]
    simp [this, hφ.zero, far_zero hX]
  · have h1 : ∀ᶠ t in atTop, pt (X.η t) ∈ (pt '' Metric.closedBall 0 (c : ℝ))ᶜ :=
      hX.2.2.2.1 (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz))
    obtain ⟨t, ht⟩ := h1.exists
    refine ⟨t, le_add_left (NNReal.le_toNNReal_of_coe_le (le_trans ?_ (le_far hX le_rfl)))⟩
    by_contra hn
    exact ht ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hn).le, rfl⟩

end IGBlueprint.Lib.N79_1RulPst.Clk
