import IGBlueprint.S02Path
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N2_9M
import IGBlueprint.Lib.N2_9G
import IGBlueprint.Lib.N2_7
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 15.6: the curve conjuncts of `landed` from the landing of the stage

* `Good`: a measurable set of curves (simple, ending on `realPt '' Iio (-1)`, in the closed
  half-plane, off the negative axis and `pole` before time `1`). It is measurable through the
  measurable representative `Curve.rep` (`measurableSet_Good`). Its curves satisfy the range
  conjunct (`range_of_good`).
* `Lands a`: a stage of finite positive lifetime, injective before it, whose tip at the lifetime is
  a real point `< -1` and which visits the real line before it only on `[0, ∞)`. Its path is the
  injective raw curve `u ↦ η (life * u)` (`path_eq`: reparametrization `φ`), hence lies in `Good`
  (`path_good`).
* `n15_6_of_stage`: node 15.6 from the stage landing statement for the outgoing word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_6P

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### The negative axis and `pole` -/

/-- The negative axis and `pole`. -/
def bad : Set Sph := realPt '' Iio 0 ∪ {pole}

/-- Closed pieces of `bad`. -/
def badN (n : ℕ) : Set Sph := rayF (-(1 / ((n : ℝ) + 1))) '' Icc 0 1

theorem isClosed_badN (n : ℕ) : IsClosed (badN n) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_rayF _)).isClosed

theorem badN_sub (n : ℕ) : badN n ⊆ bad := by
  rintro _ ⟨t, ht, rfl⟩
  unfold rayF
  split_ifs with h
  · refine Or.inl ⟨_, ?_, rfl⟩
    have h1 : 0 ≤ t / (1 - t) := div_nonneg ht.1 (by linarith)
    have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    show -(1 / ((n : ℝ) + 1)) - t / (1 - t) < 0
    linarith
  · exact Or.inr rfl

theorem bad_sub : bad ⊆ ⋃ n, badN n := by
  rintro _ (⟨x, hx, rfl⟩ | h)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (mem_Iio.1 hx))
    obtain ⟨d, hd0, rfl⟩ : ∃ d : ℝ, 0 < d ∧ x = -(1 / ((n : ℝ) + 1)) - d :=
      ⟨-x - 1 / ((n : ℝ) + 1), by linarith, by ring⟩
    have hne : (1 : ℝ) + d ≠ 0 := by linarith
    have h1 : d / (1 + d) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    refine mem_iUnion.2 ⟨n, d / (1 + d), ⟨by positivity, h1.le⟩, ?_⟩
    simp only [rayF, if_pos h1]
    rw [one_sub_div hne, add_sub_cancel_right, div_div_div_cancel_right₀ hne, div_one]
  · rw [mem_singleton_iff] at h
    subst h
    exact mem_iUnion.2 ⟨0, 1, ⟨zero_le_one, le_rfl⟩, by simp [rayF]⟩

/-! ### Closed sets of raw curves -/

/-- Raw curves taking one value at two times at least `1/(n+1)` apart. -/
def NS (n : ℕ) : Set RawCurve :=
  Prod.fst '' {x : RawCurve × (I × I) |
    (x.2.1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ x.2.2 ∧ x.1 x.2.1 = x.1 x.2.2}

theorem isClosed_NS (n : ℕ) : IsClosed (NS n) := by
  have he := N2_9.continuous_eval'
  have h1 : Continuous fun x : RawCurve × (I × I) => x.1 x.2.1 :=
    he.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun x : RawCurve × (I × I) => x.1 x.2.2 :=
    he.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h3 : Continuous fun x : RawCurve × (I × I) => (x.2.1 : ℝ) + 1 / ((n : ℝ) + 1) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add continuous_const
  have h4 : Continuous fun x : RawCurve × (I × I) => (x.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_le h3 h4).inter (isClosed_eq h1 h2))

/-- Raw curves meeting `badN n` by time `1 - 1/(m+1)`. -/
def RG (n m : ℕ) : Set RawCurve :=
  Prod.fst '' {x : RawCurve × I | (x.2 : ℝ) ≤ 1 - 1 / ((m : ℝ) + 1) ∧ x.1 x.2 ∈ badN n}

theorem isClosed_RG (n m : ℕ) : IsClosed (RG n m) :=
  isClosedMap_fst_of_compactSpace _ ((isClosed_le (continuous_subtype_val.comp continuous_snd)
    continuous_const).inter ((isClosed_badN n).preimage N2_9.continuous_eval'))

theorem simple_iff (c : Curve) : c.Simple ↔ c.rep ∉ ⋃ n, NS n := by
  constructor
  · intro hs hm
    obtain ⟨n, x, ⟨h1, h2⟩, hx⟩ := mem_iUnion.1 hm
    rw [hx] at h2
    have := hs x.2.1.2 x.2.2.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact h2)
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h
    have key : ∀ s ∈ I, ∀ t ∈ I, s < t → c.run s ≠ c.run t := by
      intro s hs t ht hst he
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hst)
      apply h
      refine mem_iUnion.2 ⟨n, (c.rep, (⟨s, hs⟩, ⟨t, ht⟩)), ⟨?_, ?_⟩, rfl⟩
      · show s + 1 / ((n : ℝ) + 1) ≤ t
        linarith
      · show c.rep ⟨s, hs⟩ = c.rep ⟨t, ht⟩
        rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
        exact he
    intro s hs t ht he
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd he (key s hs t ht hst)
    · exact hst
    · exact absurd he.symm (key t ht s hs hst)

/-- Off the negative axis and `pole` before time `1`. -/
def Off (c : Curve) : Prop := ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ bad

theorem off_iff (c : Curve) : Off c ↔ c.rep ∉ ⋃ n, ⋃ m, RG n m := by
  constructor
  · intro h hm
    obtain ⟨n, hn⟩ := mem_iUnion.1 hm
    obtain ⟨m, x, ⟨h1, h2⟩, hx⟩ := mem_iUnion.1 hn
    rw [hx] at h2
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    refine h x.2 ⟨x.2.2.1, by linarith⟩ ?_
    rw [N17_2Chart.run_coe]
    exact badN_sub n h2
  · intro h t ht hb
    obtain ⟨n, hn⟩ := mem_iUnion.1 (bad_sub hb)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    apply h
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, (c.rep, ⟨t, ht.1, ht.2.le⟩), ⟨?_, ?_⟩, rfl⟩⟩
    · show t ≤ 1 - 1 / ((m : ℝ) + 1)
      linarith
    · show c.rep ⟨t, ht.1, ht.2.le⟩ ∈ badN n
      rw [← N17_2Chart.run_coe]
      exact hn

theorem measurableSet_simple : MeasurableSet {c : Curve | c.Simple} := by
  have h : {c : Curve | c.Simple} = Curve.rep ⁻¹' (⋃ n, NS n)ᶜ := by
    ext c
    exact simple_iff c
  rw [h]
  exact CurveRepMeasurable.measurable_rep
    (MeasurableSet.iUnion fun n => (isClosed_NS n).measurableSet).compl

theorem measurableSet_off : MeasurableSet {c : Curve | Off c} := by
  have h : {c : Curve | Off c} = Curve.rep ⁻¹' (⋃ n, ⋃ m, RG n m)ᶜ := by
    ext c
    exact off_iff c
  rw [h]
  exact CurveRepMeasurable.measurable_rep (MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun m => (isClosed_RG n m).measurableSet).compl

theorem realPt_Iio_eq : realPt '' Iio (-1) =
    ⋃ n : ℕ, realPt '' Icc (-(n : ℝ) - 2) (-1 - 1 / ((n : ℝ) + 1)) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x < -1 := hx
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < -1 - x by linarith)
    refine mem_iUnion.2 ⟨n + m, x, ⟨?_, ?_⟩, rfl⟩
    · push_cast
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · have h1 : 1 / (((n + m : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
  · intro hq
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hq
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨x, show x < -1 by linarith [hx.2], rfl⟩

theorem measurableSet_finishSet :
    MeasurableSet {c : Curve | c.finish ∈ realPt '' Iio (-1)} := by
  have hB : MeasurableSet (realPt '' Iio (-1)) := by
    rw [realPt_Iio_eq]
    exact MeasurableSet.iUnion fun n =>
      (isCompact_Icc.image continuous_realPt).isClosed.measurableSet
  exact N1_1.measurable_run 1 hB

/-- The measurable set of curves used for the curve conjuncts of `landed`. -/
def Good : Set Curve :=
  {c | c.Simple} ∩ {c | c.finish ∈ realPt '' Iio (-1)} ∩ {c | c.trace ⊆ closure half} ∩
    {c | Off c}

theorem measurableSet_Good : MeasurableSet Good :=
  ((measurableSet_simple.inter measurableSet_finishSet).inter
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).inter measurableSet_off

theorem range_of_good {c : Curve} (hc : c ∈ Good) :
    c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0 := by
  obtain ⟨⟨-, htr⟩, hoff⟩ := hc
  rintro _ ⟨t, ht, rfl⟩
  have hcl : c.run t ∈ closure half := htr ⟨t, Ico_subset_Icc_self ht, rfl⟩
  have hb := hoff t ht
  rcases N1_1.mem_cl_cases hcl with h | ⟨z, hz, h⟩
  · exact absurd (Or.inr h) hb
  · rw [h]
    rcases hz.lt_or_eq with hz | hz
    · exact Or.inl ⟨z, hz, rfl⟩
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hz])
      have hpz : pt z = realPt z.re := by
        show pt z = pt ((z.re : ℝ) : ℂ)
        rw [← hzr]
      rw [hpz]
      rcases lt_or_ge z.re 0 with hn | hn
      · exact absurd (Or.inl ⟨z.re, hn, (h.trans hpz).symm⟩) hb
      · exact Or.inr ⟨z.re, hn, rfl⟩

/-! ### Landing stages -/

/-- The landing properties of a stage. -/
structure Lands (a : Stage) : Prop where
  cont : Continuous a.η
  inj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}
  fin : a.life < ⊤
  pos : 0 < a.life
  im : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → 0 ≤ (a.η t).im
  const : ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → a.η t = a.η a.life.toNNReal
  tipIm : (a.η a.life.toNNReal).im = 0
  tipRe : (a.η a.life.toNNReal).re < -1
  range : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (a.η t).im = 0 → 0 ≤ (a.η t).re

variable {a : Stage}

/-- The lifetime as a real number. -/
def lifeR (a : Stage) : ℝ := (a.life.toNNReal : ℝ)

theorem Lands.lifeR_pos (h : Lands a) : 0 < lifeR a := by
  unfold lifeR
  exact_mod_cast ENNReal.toNNReal_pos h.pos.ne' h.fin.ne

theorem Lands.life_eq (h : Lands a) : a.life = ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) :=
  (ENNReal.coe_toNNReal h.fin.ne).symm

theorem Lands.lt_life (h : Lands a) {t : ℝ≥0} : (t : ℝ≥0∞) < a.life ↔ (t : ℝ) < lifeR a := by
  constructor
  · intro ht
    rw [h.life_eq] at ht
    exact_mod_cast ENNReal.coe_lt_coe.1 ht
  · intro ht
    rw [h.life_eq]
    exact ENNReal.coe_lt_coe.2 (by exact_mod_cast ht)

theorem Lands.le_life (h : Lands a) {t : ℝ≥0} : (t : ℝ≥0∞) ≤ a.life ↔ (t : ℝ) ≤ lifeR a := by
  constructor
  · intro ht
    rw [h.life_eq] at ht
    exact_mod_cast ENNReal.coe_le_coe.1 ht
  · intro ht
    rw [h.life_eq]
    exact ENNReal.coe_le_coe.2 (by exact_mod_cast ht)

theorem Lands.life_le (h : Lands a) {t : ℝ≥0} : a.life ≤ (t : ℝ≥0∞) ↔ lifeR a ≤ (t : ℝ) := by
  constructor
  · intro ht
    rw [h.life_eq] at ht
    exact_mod_cast ENNReal.coe_le_coe.1 ht
  · intro ht
    rw [h.life_eq]
    exact ENNReal.coe_le_coe.2 (by exact_mod_cast ht)

theorem lifeR_toNNReal (a : Stage) : (lifeR a).toNNReal = a.life.toNNReal := Real.toNNReal_coe

/-- The path at constant lifetime speed. -/
def G (a : Stage) (u : ℝ) : Sph := pt (a.η (lifeR a * u).toNNReal)

theorem continuous_G (h : Lands a) : Continuous (G a) :=
  OnePoint.continuous_coe.comp
    (h.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))

/-- The path as a raw curve. -/
def landRaw (h : Lands a) : RawCurve :=
  ⟨fun u : I => G a u, (continuous_G h).comp continuous_subtype_val⟩

/-- The time of `φ` at which the lifetime is reached. -/
def u0 (a : Stage) : ℝ := lifeR a / (1 + lifeR a)

/-- The change of clock from `fromTime` to `G`. -/
def φ (a : Stage) (u : ℝ) : ℝ := min (u / (1 - min u (u0 a)) / lifeR a) 1

theorem Lands.u0_lt (h : Lands a) : u0 a < 1 := by
  have hL := h.lifeR_pos
  unfold u0
  rw [div_lt_one (by linarith)]
  linarith

theorem Lands.one_sub_u0 (h : Lands a) : 1 - u0 a = 1 / (1 + lifeR a) := by
  have hL := h.lifeR_pos
  have hne : (1 : ℝ) + lifeR a ≠ 0 := by linarith
  unfold u0
  rw [one_sub_div hne, add_sub_cancel_right]

theorem Lands.den_pos (h : Lands a) (u : ℝ) : 0 < 1 - min u (u0 a) := by
  have := min_le_right u (u0 a)
  linarith [h.u0_lt]

theorem Lands.continuous_φ (h : Lands a) : Continuous (φ a) := by
  unfold φ
  refine Continuous.min ?_ continuous_const
  refine Continuous.div_const ?_ _
  exact continuous_id.div (continuous_const.sub (continuous_id.min continuous_const))
    fun u => (h.den_pos u).ne'

theorem φ_zero (a : Stage) : φ a 0 = 0 := by
  simp [φ]

theorem Lands.φ_one (h : Lands a) : φ a 1 = 1 := by
  have hL := h.lifeR_pos
  unfold φ
  rw [min_eq_right h.u0_lt.le, h.one_sub_u0, one_div_one_div]
  apply min_eq_right
  rw [le_div_iff₀ hL]
  linarith

theorem Lands.φ_mem (h : Lands a) {u : ℝ} (hu : u ∈ I) : φ a u ∈ I := by
  have hL := h.lifeR_pos
  refine ⟨le_min (div_nonneg (div_nonneg hu.1 (h.den_pos u).le) hL.le) zero_le_one,
    min_le_right _ _⟩

theorem Lands.monotoneOn_φ (h : Lands a) : MonotoneOn (φ a) I := by
  have hL := h.lifeR_pos
  intro u hu v hv huv
  unfold φ
  refine min_le_min_right 1 (div_le_div_of_nonneg_right ?_ hL.le)
  have hd1 := h.den_pos v
  have hd2 : 1 - min v (u0 a) ≤ 1 - min u (u0 a) := by
    have := min_le_min_right (u0 a) huv
    linarith
  calc u / (1 - min u (u0 a)) ≤ v / (1 - min u (u0 a)) :=
        div_le_div_of_nonneg_right huv (h.den_pos u).le
    _ ≤ v / (1 - min v (u0 a)) := div_le_div_of_nonneg_left hv.1 hd1 hd2

theorem Lands.fromTime_eq (h : Lands a) {u : ℝ} (hu : u ∈ I) :
    a.fromTime u = G a (φ a u) := by
  have hL := h.lifeR_pos
  have hL0 : lifeR a ≠ 0 := hL.ne'
  unfold Stage.fromTime G
  split_ifs with h1
  · have h1u : (0 : ℝ) < 1 - u := by linarith
    have hpos : (0 : ℝ) < 1 + lifeR a := by linarith
    rcases le_or_gt u (u0 a) with h2 | h2
    · have hm : min u (u0 a) = u := min_eq_left h2
      have h2' := (le_div_iff₀ hpos).1 h2
      have hs : u / (1 - u) ≤ lifeR a := by
        rw [div_le_iff₀ h1u]
        nlinarith
      have hφ : φ a u = u / (1 - u) / lifeR a := by
        unfold φ
        rw [hm]
        exact min_eq_left ((div_le_one hL).2 hs)
      have e : lifeR a * (u / (1 - u) / lifeR a) = u / (1 - u) := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hL0
      rw [hφ, e]
    · have hm : min u (u0 a) = u0 a := min_eq_right h2.le
      have h2' := (div_lt_iff₀ hpos).1 h2
      have hφ : φ a u = 1 := by
        unfold φ
        rw [hm]
        apply min_eq_right
        rw [le_div_iff₀ hL, one_mul, le_div_iff₀ (by linarith [h.u0_lt]), h.one_sub_u0]
        have e : lifeR a * (1 / (1 + lifeR a)) = u0 a := by
          unfold u0
          ring
        rw [e]
        exact h2.le
      have hs : lifeR a ≤ u / (1 - u) := by
        rw [le_div_iff₀ h1u]
        nlinarith
      rw [hφ, mul_one, lifeR_toNNReal]
      congr 1
      apply h.const
      rw [h.life_le, Real.coe_toNNReal _ (div_nonneg hu.1 h1u.le)]
      exact hs
  · have hu1 : u = 1 := le_antisymm hu.2 (not_lt.1 h1)
    subst hu1
    rw [h.φ_one, mul_one, lifeR_toNNReal]
    unfold Stage.endPoint
    rw [if_neg h.fin.ne]

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u ∈ I, f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = (fun p => ∀ u : I, p u = g u) :=
    funext fun p => propext ⟨fun hp u => (hp u).trans (h u u.2),
      fun hp u => (hp u).trans (h u u.2).symm⟩
  unfold Curve.ofFun
  rw [e]

theorem Lands.path_eq (h : Lands a) : a.path = Curve.ofRaw (landRaw h) := by
  have h1 : a.path = Curve.ofFun (G a ∘ φ a) := ofFun_congr fun u hu => h.fromTime_eq hu
  rw [h1, N5_2.ofFun_comp (continuous_G h).continuousOn (fun u hu => h.φ_mem hu)
    h.continuous_φ.continuousOn h.monotoneOn_φ (φ_zero a) h.φ_one]
  exact N1_2.ofFun_eq_ofRaw fun u => rfl

theorem Lands.lt_of_lt_one (h : Lands a) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1) :
    ((lifeR a * u).toNNReal : ℝ≥0∞) < a.life := by
  have hL := h.lifeR_pos
  rw [h.lt_life, Real.coe_toNNReal _ (mul_nonneg hL.le hu0)]
  nlinarith

theorem Lands.le_of_mem (h : Lands a) {u : ℝ} (hu : u ∈ I) :
    ((lifeR a * u).toNNReal : ℝ≥0∞) ≤ a.life := by
  have hL := h.lifeR_pos
  rw [h.le_life, Real.coe_toNNReal _ (mul_nonneg hL.le hu.1)]
  nlinarith [hu.2]

theorem Lands.tip_ne (h : Lands a) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1) :
    a.η (lifeR a * u).toNNReal ≠ a.η a.life.toNNReal := by
  intro he
  have hr := h.range _ (h.lt_of_lt_one hu0 hu)
  rw [he] at hr
  have := hr h.tipIm
  linarith [h.tipRe]

theorem Lands.landRaw_inj (h : Lands a) : Function.Injective (landRaw h) := by
  have hL := h.lifeR_pos
  have hval1 : ∀ v : I, (v : ℝ) = 1 → (lifeR a * v).toNNReal = a.life.toNNReal := by
    intro v hv
    rw [hv, mul_one]
    exact lifeR_toNNReal a
  intro u v he
  have he' : a.η (lifeR a * u).toNNReal = a.η (lifeR a * v).toNNReal :=
    OnePoint.coe_injective (he : pt (a.η (lifeR a * u).toNNReal) = pt (a.η (lifeR a * v).toNNReal))
  rcases lt_or_eq_of_le u.2.2 with hu | hu <;> rcases lt_or_eq_of_le v.2.2 with hv | hv
  · have h1 := h.inj (h.lt_of_lt_one u.2.1 hu) (h.lt_of_lt_one v.2.1 hv) he'
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
    simp only [Real.coe_toNNReal _ (mul_nonneg hL.le u.2.1),
      Real.coe_toNNReal _ (mul_nonneg hL.le v.2.1)] at h2
    exact Subtype.ext (mul_left_cancel₀ hL.ne' h2)
  · rw [hval1 v hv] at he'
    exact absurd he' (h.tip_ne u.2.1 hu)
  · rw [hval1 u hu] at he'
    exact absurd he'.symm (h.tip_ne v.2.1 hv)
  · exact Subtype.ext (hu.trans hv.symm)

/-- **The path of a landing stage lies in `Good`.** -/
theorem Lands.path_good (h : Lands a) : a.path ∈ Good := by
  rw [h.path_eq]
  have hs : (Curve.ofRaw (landRaw h)).Simple := N4_5B.simple_ofRaw h.landRaw_inj
  have htr : (Curve.ofRaw (landRaw h)).trace = Set.range (landRaw h) := N37_3.trace_ofRaw _
  have hfin : (Curve.ofRaw (landRaw h)).finish = landRaw h 1 := N4_3Rep.finish_ofRaw _
  have h1 : landRaw h 1 = realPt (a.η a.life.toNNReal).re := by
    show pt (a.η (lifeR a * 1).toNNReal) = pt (((a.η a.life.toNNReal).re : ℝ) : ℂ)
    rw [mul_one, lifeR_toNNReal]
    congr 1
    exact Complex.ext (by simp) (by simp [h.tipIm])
  refine ⟨⟨⟨hs, ?_⟩, ?_⟩, ?_⟩
  · rw [Set.mem_setOf_eq, hfin, h1]
    exact ⟨_, h.tipRe, rfl⟩
  · rw [Set.mem_setOf_eq, htr]
    rintro _ ⟨u, rfl⟩
    exact N1_1.pt_mem_cl (h.im _ (h.le_of_mem u.2))
  · rw [Set.mem_setOf_eq]
    intro t ht hb
    have hmem : (Curve.ofRaw (landRaw h)).run t ∈ (Curve.ofRaw (landRaw h)).trace :=
      ⟨t, Ico_subset_Icc_self ht, rfl⟩
    rw [htr] at hmem
    obtain ⟨u, hu⟩ := hmem
    rcases lt_or_eq_of_le u.2.2 with hu1 | hu1
    · rw [← hu] at hb
      rcases hb with ⟨x, hx, hxe⟩ | hp
      · have hz : a.η (lifeR a * u).toNNReal = (x : ℂ) :=
          (OnePoint.coe_injective
            (hxe : pt (x : ℂ) = pt (a.η (lifeR a * u).toNNReal))).symm
        have hr := h.range _ (h.lt_of_lt_one u.2.1 hu1) (by rw [hz]; simp)
        rw [hz] at hr
        simp only [Complex.ofReal_re] at hr
        linarith [mem_Iio.1 hx]
      · exact pt_ne_pole _ (hp : pt (a.η (lifeR a * u).toNNReal) = pole)
    · have he : (Curve.ofRaw (landRaw h)).run t = (Curve.ofRaw (landRaw h)).run 1 := by
        rw [← hu, show u = 1 from Subtype.ext hu1]
        exact hfin.symm
      have := hs (Ico_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ he
      linarith [ht.2]

/-! ### The outgoing word -/

theorem dual_lt_four {K : ℝ} (hK : narrow K) : dual K < 4 := by
  unfold dual
  rw [div_lt_iff₀ (by linarith [hK.1])]
  linarith [hK.1]

theorem outgoing_ready {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : (outgoing k).ready := by
  refine N61_1.ready_of (N15_6.outgoing_ordered k) fun s => ?_
  cases s
  · show -2 < ∑ i : Fin 2, (if |([((0 : ℝ), avoid k), (-1, -k / 2)].get i).1| ≤ 0 then
      ([((0 : ℝ), avoid k), (-1, -k / 2)].get i).2 else 0)
    rw [Fin.sum_univ_two]
    show -2 < (if |(0 : ℝ)| ≤ 0 then avoid k else 0) + (if |(-1 : ℝ)| ≤ 0 then -k / 2 else 0)
    rw [abs_zero, if_pos le_rfl, if_neg (by norm_num), add_zero]
    exact N2_7.neg_two_lt_avoid hk
  · show -2 < ∑ i : Fin 1, (if |([((0 : ℝ), -k / 2)].get i).1| ≤ 0 then
      ([((0 : ℝ), -k / 2)].get i).2 else 0)
    rw [Fin.sum_univ_one]
    show -2 < (if |(0 : ℝ)| ≤ 0 then -k / 2 else 0)
    rw [abs_zero, if_pos le_rfl]
    linarith

/-- The stage landing statement for the outgoing word (IG.tex 7377-7383). -/
def StageLanding (K : ℝ) : Prop :=
  ∀ᵐ a ∂stageLaw (dual K) (outgoing (dual K)), a.life < ⊤ ∧ 0 < a.life ∧
    (a.η a.life.toNNReal).im = 0 ∧ (a.η a.life.toNNReal).re < -1 ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (a.η t).im = 0 → 0 ≤ (a.η t).re

theorem ae_good_of {K : ℝ} (hK : narrow K) (hS : StageLanding K) :
    ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), c ∈ Good := by
  have hk := N15_6.dual_pos hK
  have hk4 := dual_lt_four hK
  have hw := outgoing_ready hk hk4
  have hμ : IsStageLaw (dual K) (outgoing (dual K)) (stageLaw (dual K) (outgoing (dual K))) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  unfold chordal
  refine (ae_map_iff (p := fun c => c ∈ Good) (PathMeasurable.aemeasurable_path hk hw.1)
    measurableSet_Good).2 ?_
  filter_upwards [hS, IGBlueprint.n2_8 _ _ ⟨hk, hk4.le⟩ hw, N2_9.ae_mem_Egen hμ] with a hs hsimp hE
  have hg := N2_9.generated_of_mem hE
  obtain ⟨hfin, hpos, hti, htr, hra⟩ := hs
  exact Lands.path_good ⟨(PathMeasurable.good_of_generated hg).1, hsimp.1, hfin, hpos, hg.2.1,
    hg.2.2.1, hti, htr, hra⟩

/-- **The curve conjuncts of `landed`** from the stage landing statement. -/
theorem outgoing_curve_of {K : ℝ} (hK : narrow K) (hS : StageLanding K) :
    ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), c.Simple ∧ c.start = pt 0 ∧
      c.finish ∈ realPt '' Iio (-1) ∧ c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0 := by
  filter_upwards [ae_good_of hK hS, N15_1.ae_start_ready (N15_6.dual_pos hK)
    (outgoing_ready (N15_6.dual_pos hK) (dual_lt_four hK))] with c hc h0
  exact ⟨hc.1.1.1, h0, hc.1.1.2, range_of_good hc⟩

/-- **Node 15.6 from the stage landing statement.** -/
theorem n15_6_of_stage (K : ℝ) (hK : narrow K) (z : ℝ) (hS : StageLanding K) :
    HasLawOn (stripGff (dual K)) (stripFlow (dual K) z) (chordal (dual K) (outgoing (dual K))) ∧
      ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c :=
  N15_6.n15_6_of_landed K hK z (ae_landed_of (outgoing_curve_of hK hS))

end IGBlueprint.Lib.N15_6P
