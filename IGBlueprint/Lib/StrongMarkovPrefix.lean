import IGBlueprint.Lib.StrongMarkovStop
import IGBlueprint.Lib.N1_1Pass

/-!
# A prefix stop read on the stage

For a generated stage of infinite lifetime the segment up to `t` is the prefix of the path up to
the clock time `cl a t` (`segment_eq_part`), and `cl a` is continuous and nondecreasing. Hence the
times at which the segment lies in the hitting set of a valid prefix stop form a closed half-line
(`hit_up`, `hit_closed`), and its left end `hitTime S a` is read off the driver through countably
many past events (`hitTime_le_iff`), with the segment at that time equal to the cut
(`segment_hitTime`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

local notation "I" => unitInterval

/-! ### The segment as a prefix of the path -/

/-- The segment up to `t` as a curve of the raw path. -/
theorem segment_eq_raw {a : Stage} (hg : a.generated) (t : ℝ≥0) :
    a.segment t = Curve.ofFun fun s =>
      PathMeasurable.raw a (projIcc 0 1 zero_le_one (t / (1 + t) * s)) := by
  have hgood := PathMeasurable.good_of_generated hg
  set P := PathMeasurable.raw a
  set σ : ℝ := t / (1 + t) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set φ : ℝ → ℝ := fun u => (1 + t) * u / (1 + t * u) with hφ
  have hpos : ∀ u ∈ I, 0 < 1 + (t : ℝ) * u := fun u hu => by
    have : (0 : ℝ) ≤ t * u := mul_nonneg t.2 hu.1
    linarith
  have hσφ : ∀ u ∈ I, σ * φ u = t * u / (1 + t * u) := fun u hu => by
    simp only [hσ, hφ]
    have := hpos u hu
    have h1 : (0 : ℝ) < 1 + t := by positivity
    field_simp
  have hσφ1 : ∀ u ∈ I, σ * φ u < 1 := fun u hu => by
    rw [hσφ u hu, div_lt_one (hpos u hu)]
    linarith
  have hmap : ∀ u ∈ I, φ u ∈ I := fun u hu => by
    have := hpos u hu
    refine ⟨by simp only [hφ]; exact div_nonneg (mul_nonneg (by positivity) hu.1) this.le, ?_⟩
    simp only [hφ]
    rw [div_le_one this]
    nlinarith [hu.2]
  have hcont : ContinuousOn φ I := fun u hu =>
    ((continuous_const.mul continuous_id).continuousAt.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      (hpos u hu).ne').continuousWithinAt
  have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
    simp only [hφ]
    rw [div_le_div_iff₀ (hpos x hx) (hpos y hy)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + t) (sub_nonneg.2 hxy)]
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp only [hφ, mul_one]; exact div_self (by positivity)
  have hF : ContinuousOn (fun s => P (projIcc 0 1 zero_le_one (σ * s))) I :=
    (P.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))).continuousOn
  rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
  refine N6_3.ofFun_congr fun u hu => ?_
  show pt (a.η ((t : ℝ) * u).toNNReal) = P (projIcc 0 1 zero_le_one (σ * φ u))
  rw [raw_of_lt hgood (mul_nonneg hσ0 (hmap u hu).1) (hσφ1 u hu), hσφ u hu]
  congr 3
  have := hpos u hu
  field_simp
  ring

/-- The clock time of the end of the segment up to `t`. -/
def cl (a : Stage) (t : ℝ≥0) : ℝ := phr (PathMeasurable.raw a) (t / (1 + t))

theorem cl_mem (a : Stage) (t : ℝ≥0) : cl a t ∈ I := phr_mem _ _

theorem cl_mono (a : Stage) : Monotone (cl a) := fun s t hst => by
  refine monotone_phr _ ?_
  have hs : (0 : ℝ) < 1 + s := by positivity
  have ht : (0 : ℝ) < 1 + t := by positivity
  rw [div_le_div_iff₀ hs ht]
  have : (s : ℝ) ≤ t := hst
  nlinarith

theorem continuous_cl (a : Stage) : Continuous (cl a) :=
  (continuous_phr _).comp (NNReal.continuous_coe.div
    (continuous_const.add NNReal.continuous_coe) fun t => by positivity)

/-- **The segment is the prefix of the path up to its clock time.** -/
theorem segment_eq_part {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (t : ℝ≥0) :
    a.segment t = a.path.part 0 (cl a t) := by
  have hgood := PathMeasurable.good_of_generated hg
  have hL := clock_raw_pos hgood hl hg.1.1
  have hσ : (t : ℝ) / (1 + t) ∈ I := ⟨by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have h := part_ofRaw hL (α := 0) (β := t / (1 + t)) ⟨le_rfl, zero_le_one⟩ hσ hσ.1
  rw [phr_zero hL] at h
  rw [segment_eq_raw hg, PathMeasurable.path_eq_raw hgood, cl, h]
  refine N6_3.ofFun_congr fun s _ => ?_
  simp only [zero_add, sub_zero]

theorem Lc_path_pos {a : Stage} (hg : a.generated) (hl : a.life = ⊤) : 0 < N1_1.Lc a.path := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood]
  exact Lc_ofRaw_pos (clock_raw_pos hgood hl hg.1.1)

/-! ### Prefixes -/

theorem prefix_trans {a b c : Curve} (hab : a.Prefix b) (hbc : b.Prefix c) : a.Prefix c := by
  obtain ⟨s, hs, rfl⟩ := hab
  obtain ⟨t, ht, rfl⟩ := hbc
  exact ⟨t * s, unitInterval.mul_mem ht hs, (N1_1.part_part c ht hs).symm⟩

theorem prefix_part {c : Curve} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    (c.part 0 x).Prefix (c.part 0 y) := by
  rcases hy.1.eq_or_lt with h0 | h0
  · have hx0 : x = 0 := le_antisymm (h0 ▸ hxy) hx.1
    subst hx0
    rw [← h0]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [N1_1.part_part c ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, mul_zero]
  · refine ⟨x / y, ⟨div_nonneg hx.1 h0.le, (div_le_one h0).2 hxy⟩, ?_⟩
    rw [N1_1.part_part c hy ⟨div_nonneg hx.1 h0.le, (div_le_one h0).2 hxy⟩, mul_div_cancel₀ _ h0.ne']

theorem prefix_self_part {c : Curve} {x : ℝ} (hx : x ∈ I) : (c.part 0 x).Prefix c :=
  ⟨x, hx, rfl⟩

/-- A prefix of a prefix ends no later. -/
theorem le_of_prefix_part {c : Curve} (hc : 0 < N1_1.Lc c) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (h : (c.part 0 x).Prefix (c.part 0 y)) : x ≤ y := by
  obtain ⟨v, hv, e⟩ := h
  rw [N1_1.part_part c hy hv] at e
  have e2 := congrArg N1_1.Lc e
  rw [N1_1.Lc_part c (unitInterval.mul_mem hy hv), N1_1.Lc_part c hx] at e2
  have : y * v = x := mul_right_cancel₀ hc.ne' e2
  rw [← this]
  exact mul_le_of_le_one_right hy.1 hv.2

theorem part_zero_one' (c : Curve) : c.part 0 1 = c := by
  have : c.part 0 1 = Curve.ofFun c.run := N1_2.ofFun_congr fun u _ => by
    show c.run (0 + (1 - 0) * u) = c.run u
    rw [zero_add, sub_zero, one_mul]
  rw [this, N1_2.ofFun_run (N4_3Rep.hasRep c)]

/-! ### The hitting set of a prefix stop on a stage -/

section Hit

variable {S : PrefixStop} (hS : S.Valid) {a : Stage} (hg : a.generated) (hl : a.life = ⊤)
include hS hg hl

theorem segment_prefix_path (t : ℝ≥0) : (a.segment t).Prefix a.path := by
  rw [segment_eq_part hg hl]
  exact prefix_self_part (cl_mem a t)

/-- **The hitting set is an upper set.** -/
theorem hit_up {s t : ℝ≥0} (hst : s ≤ t) (hs : a.segment s ∈ S.hits) : a.segment t ∈ S.hits := by
  have h1 := (hS.2.2 _ hs).1
  have h2 : (a.segment s).Prefix (a.segment t) := by
    rw [segment_eq_part hg hl, segment_eq_part hg hl]
    exact prefix_part (cl_mem a s) (cl_mem a t) (cl_mono a hst)
  exact ((hS.2.2 _ hs).2 _ (prefix_trans h1 h2)).1

theorem cut_segment {t : ℝ≥0} (ht : a.segment t ∈ S.hits) :
    a.path ∈ S.hits ∧ S.cut a.path = S.cut (a.segment t) := by
  have h := (hS.2.2 _ ht).2 _ (prefix_trans (hS.2.2 _ ht).1 (segment_prefix_path hS hg hl t))
  exact ⟨h.1, h.2⟩

/-- **The hitting set is closed from the right.** -/
theorem hit_closed {t : ℝ≥0} (h : ∀ s, t < s → a.segment s ∈ S.hits) : a.segment t ∈ S.hits := by
  have hc := Lc_path_pos hg hl
  have h1 := h (t + 1) (by simp)
  obtain ⟨hp, hcut⟩ := cut_segment hS hg hl h1
  obtain ⟨τ₀, hτ₀, e₀⟩ := (hS.2.2 _ hp).1
  have hle : ∀ s, t < s → τ₀ ≤ cl a s := fun s hs => by
    obtain ⟨-, hcs⟩ := cut_segment hS hg hl (h s hs)
    have hpre := (hS.2.2 _ (h s hs)).1
    rw [← hcs, ← e₀, segment_eq_part hg hl] at hpre
    exact le_of_prefix_part hc hτ₀ (cl_mem a s) hpre
  have hτ : τ₀ ≤ cl a t := by
    have hlim : Tendsto (cl a) (𝓝[>] t) (𝓝 (cl a t)) :=
      ((continuous_cl a).tendsto t).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => hle s hs)
  have hpre : (S.cut (a.segment (t + 1))).Prefix (a.segment t) := by
    rw [← hcut, ← e₀, segment_eq_part hg hl]
    exact prefix_part hτ₀ (cl_mem a t) hτ
  exact ((hS.2.2 _ h1).2 _ hpre).1

/-- A hit path is hit by some segment, or the cut is the whole path. -/
theorem exists_hit (hp : a.path ∈ S.live) : ∃ t : ℝ≥0, a.segment t ∈ S.hits := by
  obtain ⟨τ₀, hτ₀, e₀⟩ := (hS.2.2 _ hp.1).1
  have hτ1 : τ₀ < 1 := by
    refine lt_of_le_of_ne hτ₀.2 fun h1 => hp.2 ?_
    rw [← e₀, h1, part_zero_one']
  -- the clock time of the segment tends to `1`
  have hgood := PathMeasurable.good_of_generated hg
  have hL := clock_raw_pos hgood hl hg.1.1
  have hlim : Tendsto (cl a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ) / (1 + t)) atTop (𝓝 1) := by
      have e : (fun t : ℝ≥0 => (t : ℝ) / (1 + t)) = fun t : ℝ≥0 => 1 - 1 / (1 + (t : ℝ)) :=
        funext fun t => by
          have : (0 : ℝ) < 1 + t := by positivity
          field_simp
          ring
      rw [e]
      have h2 : Tendsto (fun t : ℝ≥0 => 1 + (t : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
      have h3 : Tendsto (fun t : ℝ≥0 => 1 - 1 / (1 + (t : ℝ))) atTop (𝓝 (1 - 0)) := by
        refine (tendsto_const_nhds (x := (1 : ℝ))).sub ?_
        simp only [one_div]
        exact h2.inv_tendsto_atTop
      simpa using h3
    have h4 := ((continuous_phr (PathMeasurable.raw a)).tendsto 1).comp h1
    rw [show phr (PathMeasurable.raw a) 1 = 1 from phr_one hL] at h4
    exact h4
  obtain ⟨t, ht⟩ := (hlim.eventually (lt_mem_nhds hτ1)).exists
  refine ⟨t, ?_⟩
  have hpre : (S.cut a.path).Prefix (a.segment t) := by
    rw [← e₀, segment_eq_part hg hl]
    exact prefix_part hτ₀ (cl_mem a t) ht.le
  exact ((hS.2.2 _ hp.1).2 _ hpre).1

end Hit

/-! ### The hitting time -/

/-- The past events: the segment read off the driver lies in the hitting set. -/
def hitD (S : PrefixStop) (t : ℝ≥0) : Set Stage := {a | dseg t (N6_3.kpath a) ∈ S.hits}

/-- **The hitting time**, an infimum over positive rational times. -/
def hitE (S : PrefixStop) (a : Stage) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // 0 < q}, if a ∈ hitD S (q : ℝ).toNNReal then (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞)
    else ⊤

theorem measurable_hitE {S : PrefixStop} (hS : S.Valid) : Measurable (hitE S) :=
  Measurable.iInf fun q => Measurable.ite (measurable_dseg _ hS.1) measurable_const
    measurable_const

/-- The good stages. -/
def GoodSt : Set Stage := {a | a.generated ∧ a.life = ⊤ ∧ a ∈ ContStage ∧ a.W 0 = 0}

theorem mem_hitD {S : PrefixStop} {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    a ∈ hitD S t ↔ a.segment t ∈ S.hits := by
  show dseg t (N6_3.kpath a) ∈ S.hits ↔ _
  rw [dseg_eq ha.1 ha.2.1 ha.2.2.1.1 ha.2.2.2 ht]

/-- **The hitting time reads the hitting set.** -/
theorem hitE_le_iff {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt) (t : ℝ≥0) :
    hitE S a ≤ t ↔ a.segment t ∈ S.hits := by
  have hg := ha.1
  have hl := ha.2.1
  constructor
  · intro h
    refine hit_closed hS hg hl fun s hs => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < s from hs)
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (lt_of_le_of_lt t.2 hq1)
    have hlt : hitE S a < (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      refine lt_of_le_of_lt h ?_
      exact_mod_cast (Real.lt_toNNReal_iff_coe_lt.2 hq1)
    obtain ⟨q', hq'⟩ := iInf_lt_iff.1 hlt
    by_cases hD : a ∈ hitD S ((q' : ℚ) : ℝ).toNNReal
    · rw [if_pos hD] at hq'
      have hq'0 : (0 : ℝ) < ((q' : ℚ) : ℝ) := by exact_mod_cast q'.2
      have hpos : 0 < ((q' : ℚ) : ℝ).toNNReal := Real.toNNReal_pos.2 hq'0
      have h1 := (mem_hitD ha hpos).1 hD
      refine hit_up hS hg hl ?_ h1
      have h2 : ((q' : ℚ) : ℝ).toNNReal < (q : ℝ).toNNReal := by exact_mod_cast hq'
      have h3 : ((q : ℝ).toNNReal : ℝ) ≤ s := by
        rw [Real.coe_toNNReal _ (by exact_mod_cast hq0.le)]
        exact hq2.le
      exact (le_of_lt h2).trans h3
    · rw [if_neg hD] at hq'
      exact absurd hq' (not_lt.2 le_top)
  · intro h
    by_contra hlt
    push_neg at hlt
    obtain ⟨q, hq1a, hq1b, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    have hq1 : (0 : ℚ) ≤ q ∧ (t : ℝ≥0∞) < ((q : ℝ).toNNReal : ℝ≥0∞) ∧
        (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < hitE S a := ⟨hq1a, hq1b, hq2⟩
    have hq0 : (0 : ℚ) < q := by
      have : ((t : ℝ≥0) : ℝ≥0∞) < ((q : ℝ).toNNReal : ℝ≥0∞) := hq1.2.1
      have h' : (t : ℝ) < q := by
        have := ENNReal.coe_lt_coe.1 this
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hq1.1)] at this
        exact this
      exact_mod_cast lt_of_le_of_lt t.2 h'
    have htq : t ≤ (q : ℝ).toNNReal := (ENNReal.coe_lt_coe.1 hq1.2.1).le
    have hpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hq0)
    have hD : a ∈ hitD S (q : ℝ).toNNReal := (mem_hitD ha hpos).2 (hit_up hS hg hl htq h)
    have hle : hitE S a ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      refine (iInf_le _ ⟨q, hq0⟩).trans ?_
      show (if a ∈ hitD S ((q : ℚ) : ℝ).toNNReal then _ else _) ≤ _
      rw [if_pos hD]
    exact absurd (hle.trans_lt hq1.2.2) (lt_irrefl _)

theorem hitE_lt_top {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ S.live) : hitE S a < ⊤ := by
  obtain ⟨t, ht⟩ := exists_hit hS ha.1 ha.2.1 hp
  exact lt_of_le_of_lt ((hitE_le_iff hS ha t).2 ht) ENNReal.coe_lt_top

/-- **At the hitting time the segment is the cut.** -/
theorem segment_hitE {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ S.live) : a.segment (hitE S a).toNNReal = S.cut a.path := by
  have hg := ha.1
  have hl := ha.2.1
  have hfin := hitE_lt_top hS ha hp
  set T := (hitE S a).toNNReal with hT
  have hTe : hitE S a = T := (ENNReal.coe_toNNReal hfin.ne).symm
  have hhit : a.segment T ∈ S.hits := (hitE_le_iff hS ha T).1 hTe.le
  obtain ⟨-, hcut⟩ := cut_segment hS hg hl hhit
  obtain ⟨τ₀, hτ₀, e₀⟩ := (hS.2.2 _ hp.1).1
  have hc := Lc_path_pos hg hl
  have hτT : τ₀ ≤ cl a T := by
    have hpre := (hS.2.2 _ hhit).1
    rw [← hcut, ← e₀, segment_eq_part hg hl] at hpre
    exact le_of_prefix_part hc hτ₀ (cl_mem a T) hpre
  have hTτ : cl a T ≤ τ₀ := by
    by_contra hlt
    push_neg at hlt
    -- an earlier time whose clock time is `τ₀`
    have hcl0 : cl a 0 = 0 := by
      have hL := clock_raw_pos (PathMeasurable.good_of_generated hg) hl hg.1.1
      simp [cl, phr_zero hL]
    have hiv : τ₀ ∈ Icc (cl a 0) (cl a T) := ⟨hcl0 ▸ hτ₀.1, hτT⟩
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (by positivity : (0 : ℝ≥0) ≤ T) (continuous_cl a).continuousOn hiv
    have hsT : s < T := lt_of_le_of_ne hs.2 fun e => by rw [e] at hse; exact absurd hse hlt.ne'
    have hpre : (S.cut a.path).Prefix (a.segment s) := by
      rw [← e₀, segment_eq_part hg hl, hse]
      exact prefix_part hτ₀ hτ₀ le_rfl
    have hhs : a.segment s ∈ S.hits := ((hS.2.2 _ hp.1).2 _ hpre).1
    have := (hitE_le_iff hS ha s).2 hhs
    rw [hTe] at this
    exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hsT)
  rw [segment_eq_part hg hl, ← le_antisymm hτT hTτ, e₀]

/-! ### The past events of the hitting time -/

/-- The constant curve at the origin, the segment up to time `0`. -/
def c0 : Curve := Curve.ofFun fun _ => pt 0

theorem segment_zero {a : Stage} (hg : a.generated) : a.segment 0 = c0 := by
  unfold Stage.segment c0
  refine N6_3.ofFun_congr fun u _ => ?_
  simp [hg.1.1]

/-- The past event "the segment up to `s` is hit". -/
def hitEv (S : PrefixStop) (s : ℝ≥0) : Set Stage :=
  if s = 0 then {_a | c0 ∈ S.hits} else hitD S s

open IGBlueprint.Lib.StageMarkov in
theorem past_hitEv {S : PrefixStop} (hS : S.Valid) (w : Word) {s t : ℝ≥0} (hst : s ≤ t) :
    PastMeasurable w t (hitEv S s) := by
  unfold hitEv
  split_ifs
  · exact MeasurableSet.const _
  · exact measurable_dseg_past w hst hS.1

theorem mem_hitEv {S : PrefixStop} {a : Stage} (ha : a ∈ GoodSt) (s : ℝ≥0) :
    a ∈ hitEv S s ↔ a.segment s ∈ S.hits := by
  unfold hitEv
  split_ifs with h
  · subst h
    rw [segment_zero ha.1]
    rfl
  · exact mem_hitD ha (pos_iff_ne_zero.2 h)

/-- The hitting time capped at `N`. -/
def hitN (S : PrefixStop) (N : ℝ≥0) (a : Stage) : ℝ≥0 := (min (hitE S a) N).toNNReal

theorem coe_hitN (S : PrefixStop) (N : ℝ≥0) (a : Stage) :
    (hitN S N a : ℝ≥0∞) = min (hitE S a) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem measurable_hitN {S : PrefixStop} (hS : S.Valid) (N : ℝ≥0) : Measurable (hitN S N) :=
  ((measurable_hitE hS).min measurable_const).ennreal_toNNReal

theorem hitN_le_iff {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt) (N t : ℝ≥0) :
    hitN S N a ≤ t ↔ (N ≤ t ∨ a.segment t ∈ S.hits) := by
  rw [← ENNReal.coe_le_coe, coe_hitN, min_le_iff, hitE_le_iff hS ha, ENNReal.coe_le_coe, or_comm]

/-- The event of a restart at the hitting time, before `N`, with the cut in `A₁`. -/
def hitB (S : PrefixStop) (N : ℝ≥0) (A₁ : Set Curve) : Set Stage :=
  {a | a.life = ⊤ ∧ hitE S a ≤ N ∧ hitE S a ≠ 0 ∧
    S.cut (Curve.ofRaw (PathMeasurable.raw a)) ∈ A₁}

theorem measurableSet_hitB {S : PrefixStop} (hS : S.Valid) (N : ℝ≥0) {A₁ : Set Curve}
    (hA₁ : MeasurableSet A₁) : MeasurableSet (hitB S N A₁) := by
  refine (PathMeasurable.measurable_life (measurableSet_singleton ⊤)).inter
    ((measurableSet_le (measurable_hitE hS) measurable_const).inter
      (((measurable_hitE hS) (measurableSet_singleton 0)).compl.inter
        ((hS.2.1.comp PathMeasurable.measurable_path') hA₁)))

theorem hitN_eq {S : PrefixStop} {N : ℝ≥0} {A₁ : Set Curve} {a : Stage} (ha : a ∈ hitB S N A₁) :
    hitN S N a = (hitE S a).toNNReal := by
  rw [hitN, min_eq_left ha.2.1]

open IGBlueprint.Lib.StageMarkov in
/-- The capped hitting time is a stopping time of the past, almost surely. -/
theorem stop_hitN {K : ℝ} {w : Word} {S : PrefixStop} (hS : S.Valid)
    (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) (N t : ℝ≥0) :
    ∃ D, PastMeasurable w t D ∧ ∀ᵐ a ∂stageLaw K w, (hitN S N a ≤ t ↔ a ∈ D) := by
  refine ⟨if N ≤ t then univ else hitEv S t, ?_, ?_⟩
  · split_ifs
    · exact MeasurableSet.univ
    · exact past_hitEv hS w le_rfl
  · filter_upwards [hgood] with a ha
    rw [hitN_le_iff hS ha]
    split_ifs with h
    · simp [h]
    · rw [mem_hitEv ha]
      simp [h]

open IGBlueprint.Lib.StageMarkov in
/-- The restart event before `N` with the cut in `A₁` is an event of the past, almost surely. -/
theorem past_hitB {K : ℝ} {w : Word} {S : PrefixStop} (hS : S.Valid)
    (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) (N : ℝ≥0) {A₁ : Set Curve}
    (hA₁ : MeasurableSet A₁) (t : ℝ≥0) :
    ∃ D, PastMeasurable w t D ∧
      ∀ᵐ a ∂stageLaw K w, (a ∈ hitB S N A₁ ∧ hitN S N a ≤ t ↔ a ∈ D) := by
  refine ⟨hitEv S (min N t) ∩ (hitEv S 0)ᶜ ∩ {a | S.cut (dseg t (N6_3.kpath a)) ∈ A₁}, ?_, ?_⟩
  · refine ((past_hitEv hS w (min_le_right N t)).inter
      (past_hitEv hS w (zero_le : (0 : ℝ≥0) ≤ t)).compl).inter ?_
    exact measurable_dseg_past w le_rfl (hS.2.1 hA₁)
  · filter_upwards [hgood] with a ha
    have hg := ha.1
    have hl := ha.2.1
    have hpath : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
      (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)).symm
    simp only [hitB, mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_hitEv ha, hpath,
      hitN_le_iff hS ha]
    have h0 : hitE S a ≠ 0 ↔ ¬ a.segment 0 ∈ S.hits := by
      rw [← hitE_le_iff hS ha 0, ENNReal.coe_zero, nonpos_iff_eq_zero]
    have hmin : (hitE S a ≤ N ∧ (N ≤ t ∨ a.segment t ∈ S.hits)) ↔
        a.segment (min N t) ∈ S.hits := by
      rw [← hitE_le_iff hS ha, ← hitE_le_iff hS ha, ENNReal.coe_min, le_min_iff]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h1.trans (ENNReal.coe_le_coe.2 h2)⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr h2⟩
    rw [h0]
    constructor
    · rintro ⟨⟨-, h1, h2, h3⟩, h4⟩
      have hm := hmin.1 ⟨h1, h4⟩
      have ht : a.segment t ∈ S.hits := hit_up hS hg hl (min_le_right N t) hm
      have htp : 0 < t := by
        rcases (zero_le : (0 : ℝ≥0) ≤ t).lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, min_eq_right (zero_le : (0 : ℝ≥0) ≤ N)] at hm
          exact h2 hm
      refine ⟨⟨hm, h2⟩, ?_⟩
      show S.cut (dseg t (N6_3.kpath a)) ∈ A₁
      rw [dseg_eq hg hl ha.2.2.1.1 ha.2.2.2 htp, ← (cut_segment hS hg hl ht).2]
      exact h3
    · rintro ⟨⟨hm, h2⟩, h3⟩
      have h14 := hmin.2 hm
      have ht : a.segment t ∈ S.hits := hit_up hS hg hl (min_le_right N t) hm
      have htp : 0 < t := by
        rcases (zero_le : (0 : ℝ≥0) ≤ t).lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, min_eq_right (zero_le : (0 : ℝ≥0) ≤ N)] at hm
          exact h2 hm
      refine ⟨⟨hl, h14.1, h2, ?_⟩, h14.2⟩
      rw [(cut_segment hS hg hl ht).2, ← dseg_eq hg hl ha.2.2.1.1 ha.2.2.2 htp]
      exact h3

theorem hitB_time {S : PrefixStop} {N : ℝ≥0} (hN : 0 < N) {A₁ : Set Curve} {a : Stage}
    (ha : a ∈ hitB S N A₁) : 0 < hitN S N a ∧ (hitN S N a : ℝ≥0∞) < a.life := by
  obtain ⟨hl, -, h0, -⟩ := ha
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ≥0∞) < min (hitE S a) N :=
      lt_min (pos_iff_ne_zero.2 h0) (by exact_mod_cast hN)
    rw [← coe_hitN] at this
    exact_mod_cast this
  · rw [hl]
    exact ENNReal.coe_lt_top

open IGBlueprint.Lib.N2_1 IGBlueprint.Lib.StageMarkov in
/-- **The strong Markov property at a prefix stop**, jointly with the cut: on the event that the
hitting time is positive and at most `N`, the path restarted at the hitting time has the
conditional law `chordal K (a.reword w T)` given the past, in particular given the cut. -/
theorem prefix_markov {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) {N : ℝ≥0} (hN : 0 < N)
    {A₁ : Set Curve} (hA₁ : MeasurableSet A₁) {A : Set Curve} (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ hitB S N A₁ ∧ rpathAt w (hitN S N) a ∈ A} =
      ∫⁻ a in hitB S N A₁, chordal K (a.reword w (hitN S N a)) A ∂stageLaw K w := by
  exact stage_strong_markov_ae hK hw (measurable_hitN hS N) (stop_hitN hS hgood N)
    (measurableSet_hitB hS N hA₁) (past_hitB hS hgood N hA₁) (fun a ha => hitB_time hN ha) hA

/-- **The tail at a prefix stop is the restarted path in the zipping chart**, and the zipping
chart is a chord chart of the remaining domain. -/
theorem tail_hitE (w : Word) {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ S.live) (h0 : hitE S a ≠ 0) :
    let T := (hitE S a).toNNReal
    S.tail a.path = (rpathAt w (fun _ => T) a).map (a.zipChart T) ∧
      ∃ U, IsComp (half \ (S.cut a.path).trace) U ∧
        ChordChart (a.zipChart T) U (S.cut a.path).finish pole := by
  intro T
  have hseg := segment_hitE hS ha hp
  have hT : 0 < T := by
    have hfin := hitE_lt_top hS ha hp
    exact ENNReal.toNNReal_pos h0 hfin.ne
  refine ⟨?_, ?_⟩
  · show a.path.after (S.cut a.path) = _
    rw [← hseg]
    exact future_eq_map w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 hT
  · rw [← hseg]
    exact zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 hT

end IGBlueprint.Lib.StrongMarkov
