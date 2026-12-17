import IGBlueprint.Lib.N37_3Zmeas
import IGBlueprint.Lib.PathMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The path is measurable for the limit σ-algebra of announcing stopping times

Let `X` be the stage of IG I's coupling of a word, frozen, generated and driven from `0` almost
surely, and `S n` stopping times of its driving filtration with `S n < life` and `S n → life`
almost surely. Then the path of `X` agrees almost surely with a function measurable for
`⨆ n, 𝓕_{S n}` (**`exists_path_limit`**). This is the first clause of `N4_5L.LimitData` and the
path part of 7.3's `ObsLimit`.

* The stopped stage at `s` reads the path at the clock `min u (s/(1+s))` (`fromTime_stopped`), and
  it is good (`stopped_good`); so its raw path is the raw path of `X` composed with that clock
  (`raw_stopped`).
* After a finite lifetime the trace is frozen, so the raw path of `X` does not see clocks above
  `life/(1+life)` (`fromTime_min_life`); as `s ↑ life` the clocks converge uniformly, hence the
  stopped raw paths converge uniformly to the raw path (`tendsto_raw_stopped`).
* The stopped stage is `𝓕_{S n}`-measurable up to a null set (`N37_3.readStage`), and an almost
  sure limit of measurable maps into a Polish space has a measurable version (`exists_limit_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.PathLimitMeas

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-! ### A measurable version of an almost sure limit -/

/-- An almost sure limit (on an event `p`) of measurable maps into a complete separable metric
space agrees almost surely on `p` with a measurable map. The measure may live on any σ-algebra. -/
theorem exists_limit_ae {Ω E : Type*} {m : MeasurableSpace Ω} [mG : MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Inhabited E]
    {P : @Measure Ω m} {f : ℕ → Ω → E} (hf : ∀ n, Measurable (f n))
    {g : Ω → E} {p : Ω → Prop}
    (hg : ∀ᵐ ω ∂P, p ω → Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∃ Z : Ω → E, Measurable Z ∧ ∀ᵐ ω ∂P, p ω → Z ω = g ω := by
  classical
  set C := {ω | ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c)} with hCdef
  have hC : MeasurableSet C :=
    StronglyMeasurable.measurableSet_exists_tendsto fun n => (hf n).stronglyMeasurable
  refine ⟨fun ω => if ω ∈ C then limUnder atTop (fun n => f n ω) else default, ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ C then f n ω else default)
      (fun n => Measurable.ite hC (hf n) measurable_const) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ C
    · simp only [hω, ↓reduceIte]
      exact tendsto_nhds_limUnder hω
    · simp only [hω, ↓reduceIte]
      exact tendsto_const_nhds
  · filter_upwards [hg] with ω hω hp
    have hωC : ω ∈ C := ⟨g ω, hω hp⟩
    simp only [hωC, ↓reduceIte]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder hωC) (hω hp)

/-! ### The clock of a stop -/

/-- The path clock of the time `s`. -/
def sig (s : ℝ≥0) : ℝ := s / (1 + s)

theorem sig_nonneg (s : ℝ≥0) : 0 ≤ sig s := by unfold sig; positivity

theorem sig_lt (s : ℝ≥0) : sig s < 1 := by
  unfold sig
  rw [div_lt_one (by positivity)]
  linarith

theorem ratio_sig (s : ℝ≥0) : sig s / (1 - sig s) = s := by
  have h1 : (0 : ℝ) < 1 + s := by positivity
  unfold sig
  field_simp
  ring

theorem le_sig_iff {s : ℝ≥0} {u : ℝ} (hu : u < 1) : u ≤ sig s ↔ u / (1 - u) ≤ s := by
  have h1 : (0 : ℝ) < 1 + s := by positivity
  have h2 : (0 : ℝ) < 1 - u := sub_pos.2 hu
  unfold sig
  rw [le_div_iff₀ h1, div_le_iff₀ h2]
  constructor <;> intro h <;> nlinarith

theorem stopped_eta (a : Stage) (s t : ℝ≥0) : (RootData.stopped a s).η t = a.η (min s t) := rfl

theorem stopped_endPoint (a : Stage) (s : ℝ≥0) :
    (RootData.stopped a s).endPoint = pt (a.η s) := by
  show (if ((s : ℝ≥0∞)) = ⊤ then pole else pt ((RootData.stopped a s).η (s : ℝ≥0∞).toNNReal)) = _
  rw [if_neg ENNReal.coe_ne_top, ENNReal.toNNReal_coe, stopped_eta, min_self]

/-- **The stopped stage reads the path at the clock `min u (s/(1+s))`.** -/
theorem fromTime_stopped (a : Stage) (s : ℝ≥0) {u : ℝ} (hu : u ≤ 1) :
    (RootData.stopped a s).fromTime u = a.fromTime (min u (sig s)) := by
  have hσ := sig_lt s
  have hm : min u (sig s) < 1 := (min_le_right _ _).trans_lt hσ
  rcases hu.lt_or_eq with h1 | h1
  · simp only [Stage.fromTime, h1, hm, ↓reduceIte, stopped_eta]
    congr 2
    rcases le_total u (sig s) with h2 | h2
    · rw [min_eq_left h2, min_eq_right]
      exact Real.toNNReal_le_iff_le_coe.2 ((le_sig_iff h1).1 h2)
    · rw [min_eq_right h2, ratio_sig, Real.toNNReal_coe, min_eq_left]
      have h3 : (0 : ℝ) < 1 - u := sub_pos.2 h1
      have h4 : (0 : ℝ) < 1 + s := by positivity
      have h5 := (div_le_iff₀ h4).1 h2
      rw [Real.le_toNNReal_iff_coe_le (div_nonneg ((sig_nonneg s).trans h2) h3.le),
        le_div_iff₀ h3]
      nlinarith
  · subst h1
    simp only [Stage.fromTime, lt_irrefl, ↓reduceIte, stopped_endPoint,
      min_eq_right hσ.le, hσ, ratio_sig, Real.toNNReal_coe]

/-- A stopped stage with a continuous trace is good. -/
theorem stopped_good {a : Stage} (hη : Continuous a.η) (s : ℝ≥0) : RootData.stopped a s ∈ good := by
  have hc : Continuous (RootData.stopped a s).η := hη.comp (continuous_const.min continuous_id)
  refine ⟨hc, fun m => ⟨⌈(s : ℝ)⌉₊, fun q hq => ?_⟩⟩
  rw [endPt_eq hc, stopped_endPoint, stopped_eta]
  have hsq : s ≤ (q : ℝ).toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le ((Nat.cast_nonneg _).trans hq)]
    exact (Nat.le_ceil _).trans hq
  rw [min_eq_left hsq, dist_self]
  positivity

/-- The clock `min u (s/(1+s))` as a point of the unit interval. -/
def clockAt (σ : ℝ) (hσ0 : 0 ≤ σ) (u : I) : I :=
  ⟨min (u : ℝ) σ, le_min u.2.1 hσ0, (min_le_left _ _).trans u.2.2⟩

theorem raw_stopped {a : Stage} (ha : a ∈ good) (s : ℝ≥0) (u : I) :
    raw (RootData.stopped a s) u = raw a (clockAt (sig s) (sig_nonneg s) u) := by
  rw [raw_apply, if_pos (stopped_good ha.1 s), raw_apply, if_pos ha]
  exact fromTime_stopped a s u.2.2

/-! ### Convergence of the stopped paths -/

/-- The path clock of the lifetime. -/
def lifeSig (a : Stage) : ℝ := if a.life = ⊤ then 1 else sig a.life.toNNReal

theorem lifeSig_nonneg (a : Stage) : 0 ≤ lifeSig a := by
  unfold lifeSig
  split_ifs
  · exact zero_le_one
  · exact sig_nonneg _

/-- After a finite lifetime the trace is frozen, so the path does not see clocks above the clock
of the lifetime. -/
theorem fromTime_min_life {a : Stage}
    (hfz : ∀ t : ℝ≥0, a.life ≤ t → a.η t = a.η a.life.toNNReal) {u : ℝ} (hu : u ≤ 1) :
    a.fromTime (min u (lifeSig a)) = a.fromTime u := by
  by_cases hl : a.life = ⊤
  · simp only [lifeSig, hl, ↓reduceIte, min_eq_left hu]
  simp only [lifeSig, hl, ↓reduceIte]
  set L := a.life.toNNReal with hLdef
  have hLe : a.life = (L : ℝ≥0∞) := (ENNReal.coe_toNNReal hl).symm
  rcases le_total u (sig L) with h2 | h2
  · rw [min_eq_left h2]
  rw [min_eq_right h2]
  have hσ := sig_lt L
  have hleft : a.fromTime (sig L) = pt (a.η L) := by
    simp only [Stage.fromTime, hσ, ↓reduceIte, ratio_sig, Real.toNNReal_coe]
  rw [hleft]
  rcases hu.lt_or_eq with h1 | h1
  · simp only [Stage.fromTime, h1, ↓reduceIte]
    have h3 : (0 : ℝ) < 1 - u := sub_pos.2 h1
    have h4 : (0 : ℝ) < 1 + L := by positivity
    have h5 := (div_le_iff₀ h4).1 h2
    have hLt : L ≤ (u / (1 - u)).toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le (div_nonneg ((sig_nonneg L).trans h2) h3.le),
        le_div_iff₀ h3]
      nlinarith
    have hle : a.life ≤ ((u / (1 - u)).toNNReal : ℝ≥0∞) := by
      rw [hLe]
      exact ENNReal.coe_le_coe.2 hLt
    rw [hfz _ hle]
  · subst h1
    simp only [Stage.fromTime, lt_irrefl, ↓reduceIte, Stage.endPoint, hl]
    rfl

theorem tendsto_sig {a : Stage} {s : ℕ → ℝ≥0}
    (hs : Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 a.life)) :
    Tendsto (fun n => sig (s n)) atTop (𝓝 (lifeSig a)) := by
  by_cases hl : a.life = ⊤
  · simp only [lifeSig, hl, ↓reduceIte]
    rw [hl] at hs
    have h1 : Tendsto (fun n => ((s n : ℝ≥0) : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.2 (ENNReal.tendsto_coe_nhds_top.1 hs)
    have e : ∀ n, sig (s n) = 1 - 1 / (1 + (s n : ℝ)) := fun n => by
      have : (0 : ℝ) < 1 + s n := by positivity
      unfold sig
      field_simp
      ring
    simp only [e]
    have h2 : Tendsto (fun n => 1 / (1 + ((s n : ℝ≥0) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 h1)
    simpa using tendsto_const_nhds.sub h2
  · simp only [lifeSig, hl, ↓reduceIte]
    have h1 : Tendsto s atTop (𝓝 a.life.toNNReal) := by
      have := (ENNReal.tendsto_toNNReal hl).comp hs
      simpa [Function.comp_def] using this
    have hc : Continuous sig :=
      NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
        fun x => by positivity
    exact (hc.tendsto _).comp h1

/-- **The stopped raw paths converge uniformly to the raw path** as the stops increase to the
lifetime. -/
theorem tendsto_raw_stopped {a : Stage} (ha : a ∈ good)
    (hfz : ∀ t : ℝ≥0, a.life ≤ t → a.η t = a.η a.life.toNNReal) {s : ℕ → ℝ≥0}
    (hs : Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 a.life)) :
    Tendsto (fun n => raw (RootData.stopped a (s n))) atTop (𝓝 (raw a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous (raw a).continuous
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_sig hs) δ hδ
  refine ⟨N, fun n hn => lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun u => ?_)
    (half_lt_self hε)⟩
  have hL : raw a (clockAt (lifeSig a) (lifeSig_nonneg a) u) = raw a u := by
    rw [raw_apply, raw_apply, if_pos ha, if_pos ha]
    exact fromTime_min_life hfz u.2.2
  rw [raw_stopped ha, ← hL]
  refine (hδε ?_).le
  rw [Subtype.dist_eq, Real.dist_eq]
  refine lt_of_le_of_lt ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (hN n hn)
  rw [sub_self, abs_zero, Real.dist_eq]
  exact max_le (abs_nonneg _) le_rfl

/-! ### The path on the space of a coupling -/

/-- **The path is measurable for the limit σ-algebra of announcing stopping times.** -/
theorem exists_path_limit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word}
    {X : Ω → Stage} (r : RecordedDrive w X) {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (hgood : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧ (X ω).W 0 = 0) :
    ∃ Z : Ω → Curve, Measurable[⨆ n, (hS n).measurableSpace] Z ∧
      ∀ᵐ ω ∂P, Z ω = (X ω).path := by
  have hYm : ∀ n, Measurable[⨆ n, (hS n).measurableSpace] (N37_3.readStage w X (S n)) :=
    fun n => (N37_3.measurable_readStage (hS n)).mono
      (le_iSup (fun n => (hS n).measurableSpace) n) le_rfl
  have hlim : ∀ᵐ ω ∂P, True → Tendsto (fun n => Curve.ofRaw (raw (N37_3.readStage w X (S n) ω)))
      atTop (𝓝 (X ω).path) := by
    filter_upwards [hgood, ae_all_iff.2 hSl, hSt] with ω hω hl ht _
    have hfin : ∀ n, S n ω ≠ ⊤ := fun n => ((hl n).trans_le le_top).ne
    have hcoe : ∀ n, (((S n ω).untopD 0 : ℝ≥0) : ℝ≥0∞) = S n ω := fun n => by
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (hfin n)
      rw [← hx]
      rfl
    have e : ∀ n, N37_3.readStage w X (S n) ω = RootData.stopped (X ω) ((S n ω).untopD 0) :=
      fun n => N37_3.readStage_eq (hl n) hω.1 hω.2.1 hω.2.2
    have hg := good_of_generated hω.2.1
    simp only [e]
    rw [path_eq_raw hg]
    refine (continuous_ofRaw.tendsto _).comp (tendsto_raw_stopped hg hω.2.1.2.2.1 ?_)
    simpa only [hcoe] using ht
  obtain ⟨Z, hZ, hZe⟩ := @exists_limit_ae Ω Curve mΩ (⨆ n, (hS n).measurableSpace) _ _ _ _ _ _ P
    (fun n ω => Curve.ofRaw (raw (N37_3.readStage w X (S n) ω)))
    (fun n => measurable_path'.comp (hYm n)) (fun ω => (X ω).path) (fun _ => True) hlim
  exact ⟨Z, hZ, hZe.mono fun ω h => h trivial⟩

end IGBlueprint.Lib.PathLimitMeas
