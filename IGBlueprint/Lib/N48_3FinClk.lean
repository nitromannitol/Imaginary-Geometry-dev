import IGBlueprint.Lib.N48_3FinChdDefs
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 48.3, `PathStep`: a clock which is read from the past

`ck c v` is the clock of the piece of `c` up to `v` plus the greatest modulus on this piece. It is a function of the piece (`ck_part`), strictly
increasing and continuous, and tends to infinity at the pole. `hp c` is the curve before the pole in this clock (`follows`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

/-- The greatest modulus up to `v`. -/
def nm (c : Curve) (v : ℝ) : ℝ≥0∞ := ⨆ q : ℚ, open scoped Classical in if (q:ℝ) ∈ I then ENNReal.ofReal ‖value (c.run (v * q))‖ else 0

/-- The clock. -/
def ck (c : Curve) (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (v * Lc c) + nm c v

/-- Its inverse. -/
def iv (c : Curve) (t : ℝ≥0) : ℝ := ⨆ q : ℚ, open scoped Classical in if (q:ℝ) ∈ I ∧ ck c q ≤ t then (q:ℝ) else 0

/-- The curve before the pole in this clock. -/
def hp (c : Curve) : HalfPath := ⟨fun t => value (c.run (iv c t))⟩

/-! ### Measurability -/

theorem meas_nm (v : ℝ) : Measurable fun c => nm c v := by
  refine Measurable.iSup fun q => ?_
  by_cases h : (q:ℝ) ∈ I
  · simp only [h, ite_true]
    exact ENNReal.measurable_ofReal.comp ((measurable_value.comp (measurable_run _)).norm)
  · simp only [h, ite_false]; exact measurable_const

theorem meas_ck (v : ℝ) : Measurable fun c => ck c v :=
  (ENNReal.measurable_ofReal.comp (measurable_Lc.const_mul v)).add (meas_nm v)

theorem meas_iv (t : ℝ≥0) : Measurable fun c => iv c t := by
  refine Measurable.iSup fun q => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_le (meas_ck _) measurable_const)

theorem iv_bdd (c : Curve) (t : ℝ≥0) : BddAbove (range fun q : ℚ => open scoped Classical in if (q:ℝ) ∈ I ∧ ck c q ≤ t then (q:ℝ) else 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, rfl⟩
  dsimp only
  split_ifs with h
  · exact h.1.2
  · exact zero_le_one

theorem iv_mem (c : Curve) (t : ℝ≥0) : iv c t ∈ I := by
  constructor
  · refine le_ciSup_of_le (iv_bdd c t) 0 ?_
    split_ifs with h <;> simp
  · refine ciSup_le fun q => ?_
    split_ifs with h
    · exact h.1.2
    · exact zero_le_one

theorem part_run (c : Curve) {σ v : ℝ} (hσ : σ ∈ I) (hv : v ∈ I) : (c.part 0 σ).run v = c.run (σ * v) := by
  have h1 := N1_2.run_eq_rep (c.part 0 σ) ⟨v, hv⟩
  have h2 := N1_2.run_eq_rep c (scaleI ⟨σ, hσ⟩ ⟨v, hv⟩)
  rw [show (c.part 0 σ).run v = _ from h1, rep_part c hσ]
  exact h2.symm

theorem meas_run_of {τ : Curve → ℝ} (hτ : Measurable τ) (h : ∀ c, τ c ∈ I) : Measurable fun c : Curve => c.run (τ c) := by
  have e : (fun c : Curve => c.run (τ c)) = fun c => (c.part 0 (τ c)).run 1 := funext fun c => by
    rw [part_run c (h c) ⟨zero_le_one, le_rfl⟩, mul_one]
  rw [e]
  exact (measurable_run 1).comp (measurable_part_of hτ)

theorem meas_hp (t : ℝ≥0) : Measurable fun c => (hp c).η t := measurable_value.comp (meas_run_of (meas_iv t) fun c => iv_mem c t)

/-! ### Pieces -/

theorem ck_part (c : Curve) {σ v : ℝ} (hσ : σ ∈ I) (hv : v ∈ I) : ck (c.part 0 σ) v = ck c (σ * v) := by
  unfold ck nm
  rw [Lc_part c hσ]
  congr 1
  · congr 1; ring
  · refine iSup_congr fun q => ?_
    split_ifs with hq
    · rw [part_run c hσ (unitInterval.mul_mem hv hq), mul_assoc]
    · rfl

/-! ### The clock of a curve which ends at the pole -/

/-- A curve in the closed half-plane from `0` to the pole, at the pole at its end only. -/
structure Cv (c : Curve) : Prop where
  start : c.start = pt 0
  finish : c.finish = pole
  pole : c.times pole = {1}
  sub : c.trace ⊆ closure half
  dense : ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ c.run t ∈ half

section
variable {c : Curve} (h : Cv c)
include h

theorem Cv.pt_run {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : pt (value (c.run v)) = c.run v := by
  have h1 : c.run v ≠ IGBlueprint.pole := fun h2 => by
    have : v ∈ c.times IGBlueprint.pole := ⟨⟨hv.1, hv.2.le⟩, h2⟩
    rw [h.pole] at this
    exact hv.2.ne this
  obtain ⟨w, h2⟩ := OnePoint.ne_infty_iff_exists.1 h1
  rw [← h2]; rfl

theorem Cv.contg : ContinuousOn (fun v => value (c.run v)) (Ico 0 1) := fun v hv => by
  have h1 : ContinuousWithinAt c.run (Ico 0 1) v := (N1_2.continuousOn_run c v ⟨hv.1, hv.2.le⟩).mono Ico_subset_Icc_self
  have h2 : ContinuousAt value (c.run v) := by rw [← h.pt_run hv]; exact continuousAt_value _
  exact h2.comp_continuousWithinAt h1

/-- The modulus along the pieces. -/
theorem Cv.scont {V : ℝ} (hV : V ∈ Ico (0:ℝ) 1) :
    Continuous fun p : ℝ × ℝ => ‖value (c.run ((projIcc 0 V hV.1 p.1 : ℝ) * (projIcc (0:ℝ) 1 zero_le_one p.2 : ℝ)))‖ := by
  have h1 : Continuous fun p : ℝ × ℝ => (projIcc 0 V hV.1 p.1 : ℝ) * (projIcc (0:ℝ) 1 zero_le_one p.2 : ℝ) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  refine (h.contg.comp_continuous h1 fun p => ?_).norm
  have h2 := (projIcc 0 V hV.1 p.1).2
  have h3 := (projIcc (0:ℝ) 1 zero_le_one p.2).2
  exact ⟨mul_nonneg h2.1 h3.1, lt_of_le_of_lt (by nlinarith [h2.1, h2.2, h3.1, h3.2]) hV.2⟩

end

/-- The greatest modulus, a real number. -/
def Nr (c : Curve) (v : ℝ) : ℝ := sSup ((fun q => ‖value (c.run (v * q))‖) '' I)

section
variable {c : Curve} (h : Cv c)
include h

theorem Cv.bdd {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ContinuousOn (fun q => ‖value (c.run (v * q))‖) I := by
  refine (h.contg.comp (continuousOn_const.mul continuousOn_id) fun q hq => ?_).norm
  have h3 : q ∈ I := hq
  exact ⟨mul_nonneg hv.1 h3.1, lt_of_le_of_lt (by nlinarith [hv.1, h3.2] : v * q ≤ v) hv.2⟩

theorem Cv.le_Nr {v q : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (hq : q ∈ I) : ‖value (c.run (v * q))‖ ≤ Nr c v :=
  le_csSup (isCompact_Icc.image_of_continuousOn (h.bdd hv)).bddAbove ⟨q, hq, rfl⟩

theorem Cv.Nr_cont : ContinuousOn (Nr c) (Ico 0 1) := by
  intro v hv
  obtain ⟨V, h1, h2⟩ := exists_between hv.2
  have hV : V ∈ Ico (0:ℝ) 1 := ⟨hv.1.trans h1.le, h2⟩
  have h3 := (isCompact_Icc (a := (0:ℝ)) (b := 1)).continuous_sSup
    (f := fun u q => ‖value (c.run ((projIcc 0 V hV.1 u : ℝ) * (projIcc (0:ℝ) 1 zero_le_one q : ℝ)))‖) (h.scont hV)
  have h4 : ∀ u ∈ Icc (0:ℝ) V, Nr c u = sSup ((fun q => ‖value (c.run ((projIcc 0 V hV.1 u : ℝ) * (projIcc (0:ℝ) 1 zero_le_one q : ℝ)))‖) '' Icc 0 1) := by
    intro u hu
    unfold Nr
    congr 1
    refine image_congr fun q hq => ?_
    rw [projIcc_of_mem hV.1 hu, projIcc_of_mem zero_le_one hq]
  refine (h3.continuousAt.continuousWithinAt (s := Ico 0 1)).congr_of_eventuallyEq ?_ (h4 v ⟨hv.1, h1.le⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with u hu hu' using h4 u ⟨hu.1, le_of_lt hu'⟩

theorem Cv.Nr_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : Nr c u ≤ Nr c v := by
  have hv' : v ∈ Ico (0:ℝ) 1 := ⟨hu.trans huv, hv⟩
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  dsimp only
  rcases hv'.1.eq_or_lt with h0 | h0
  · have : u = v := le_antisymm huv (h0 ▸ hu)
    rw [this]; exact h.le_Nr hv' hq
  · have e : u * q = v * (u * q / v) := by field_simp
    rw [e]
    refine h.le_Nr hv' ⟨by have := hq.1; positivity, (div_le_one h0).2 ?_⟩
    nlinarith [hq.1, hq.2]

theorem Cv.nm_eq {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : nm c v = ENNReal.ofReal (Nr c v) := by
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · exact ENNReal.ofReal_le_ofReal (h.le_Nr hv hq)
    · exact zero_le
  · obtain ⟨q, hq, h1⟩ := isCompact_Icc.exists_isMaxOn ⟨(0:ℝ), by simp⟩ (h.bdd hv)
    have h2 : Nr c v = ‖value (c.run (v * q))‖ := le_antisymm (csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by
      rintro _ ⟨r, hr, rfl⟩; exact h1 hr)) (h.le_Nr hv hq)
    rw [h2]
    have h3 : ContinuousWithinAt (fun q => ENNReal.ofReal ‖value (c.run (v * q))‖) I q :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt (h.bdd hv q hq)
    refine le_of_forall_lt fun x hx => ?_
    have h4 := h3.eventually (lt_mem_nhds hx)
    obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 h4
    have h5 : (O ∩ Ioo (0:ℝ) 1).Nonempty := by
      have : q ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hq
      exact mem_closure_iff.1 this O hO hqO
    obtain ⟨r, h6⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (hO.inter isOpen_Ioo) h5
    have h7 : (r:ℝ) ∈ I := ⟨h6.2.1.le, h6.2.2.le⟩
    refine lt_of_lt_of_le (hOs ⟨h6.1, h7⟩) ?_
    refine le_iSup_of_le r ?_
    rw [ite_eq_left h7]

/-- The clock, a real number. -/
theorem Cv.ck_eq {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ck c v = ENNReal.ofReal (v * Lc c + Nr c v) := by
  unfold ck
  rw [h.nm_eq hv, ENNReal.ofReal_add (mul_nonneg hv.1 (Lc_nonneg c)) ((norm_nonneg _).trans (h.le_Nr hv ⟨le_rfl, zero_le_one⟩))]

end

end IGBlueprint.Lib.N48_3Fin
