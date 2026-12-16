import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 1.1, step 1 without the measurability hypothesis (IG.tex 221-232)

`LiftSet` (pairs whose tail lifts through the hull map of the prefix) is replaced by a measurable
subset `LiftSet'`, given by countably many conditions on the values `g_x(y(q))` at rational times:
* `CondA`: the times at which the tail is in the domain `ℍ \ K_x` are dense;
* `CondB`: on them, `q ↦ g_x(y(q))` is uniformly continuous on each `[0, c_n]`;
* `CondC`: on `[0, c_n]`, the real accumulation points of `g_x(y(q))` are covered by few dyadic
  intervals (null real image).
These are measurable by `measurableSet_memD` and `measurable_gD`. They give a lift
(`tailLift_of_conds`: the continuous extension of `g_x ∘ y` from the rational times), and a lift
gives them (`conds_of_tailLift`: uniform continuity on compacts, and outer regularity of the null
compact real images). Hence `ae_lifts'`, `ae_driven'` and `ae_driven_family'`: step 1 with no
hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (H Hbar)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### The conditions -/

/-- At time `v` the tail is a finite point of the domain of the prefix. -/
def InT (p : Curve × Curve) (v : ℝ) : Prop := p.2.run v ≠ pole ∧ value (p.2.run v) ∈ Dom p.1

/-- The mapping-out function of the prefix at the tail. -/
def phi (p : Curve × Curve) (v : ℝ) : ℂ := gD (p.1, value (p.2.run v))

/-- The exhausting times `c_n = 1 - 1/(n+2)`. -/
def cn (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- Density of the domain times. -/
def CondA (p : Curve × Curve) : Prop :=
  ∀ a b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) < b → (b : ℝ) ≤ 1 →
    ∃ q : ℚ, (a : ℝ) < q ∧ (q : ℝ) < b ∧ InT p q

/-- Uniform continuity on the rational domain times of `[0, c_n]`. -/
def CondB (p : Curve × Curve) : Prop :=
  ∀ n k : ℕ, ∃ l : ℕ, ∀ q q' : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ cn n → 0 ≤ (q' : ℝ) → (q' : ℝ) ≤ cn n →
    InT p q → InT p q' → |(q : ℝ) - q'| < 1 / ((l : ℝ) + 1) →
      dist (phi p q) (phi p q') ≤ 1 / ((k : ℝ) + 1)

/-- The real accumulation points on `[0, c_n]` are covered by few dyadic intervals. -/
def CondC (p : Curve × Curve) : Prop :=
  ∀ n m : ℕ, ∃ N : ℕ, ∃ J : Finset ℤ, (J.card : ℝ) < 2 ^ N / ((m : ℝ) + 1) ∧
    ∃ δ : ℚ, 0 < (δ : ℝ) ∧ ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ cn n → InT p q →
      (phi p q).im < δ →
        ∃ j ∈ J, (j : ℝ) / 2 ^ N ≤ (phi p q).re ∧ (phi p q).re ≤ ((j : ℝ) + 1) / 2 ^ N

/-- The measurable set of lifting pairs. -/
def LiftSet' : Set (Curve × Curve) := {p | Pre p.1 → CondA p ∧ CondB p ∧ CondC p}

/-! ### Measurability -/

theorem measurable_tailVal (v : ℝ) : Measurable fun p : Curve × Curve => value (p.2.run v) :=
  (measurable_zx v).comp measurable_snd

theorem measurable_InT (v : ℝ) : Measurable fun p : Curve × Curve => InT p v := by
  have h1 : MeasurableSet {p : Curve × Curve | p.2.run v ≠ pole} :=
    ((measurable_run v).comp measurable_snd) (measurableSet_singleton pole).compl
  have h2 : MeasurableSet {p : Curve × Curve | value (p.2.run v) ∈ Dom p.1} :=
    (measurable_fst.prodMk (measurable_tailVal v)) measurableSet_memD
  have h : MeasurableSet {p : Curve × Curve | InT p v} := h1.inter h2
  exact measurableSet_setOfPred.1 h

theorem measurable_phi (v : ℝ) : Measurable fun p : Curve × Curve => phi p v :=
  measurable_gD.comp (measurable_fst.prodMk (measurable_tailVal v))

theorem mlt {f g : Curve × Curve → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p => f p < g p :=
  measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem mle {f g : Curve × Curve → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p => f p ≤ g p :=
  measurableSet_setOfPred.1 (measurableSet_le hf hg)

theorem measurable_condA : Measurable CondA := by
  unfold CondA
  exact Measurable.forall fun a => Measurable.forall fun b => measurable_const.imp
    (measurable_const.imp (measurable_const.imp (Measurable.exists fun q =>
      measurable_const.and (measurable_const.and (measurable_InT q)))))

theorem measurable_condB : Measurable CondB := by
  unfold CondB
  refine Measurable.forall fun n => Measurable.forall fun k => Measurable.exists fun l =>
    Measurable.forall fun q => Measurable.forall fun q' => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp
    ((measurable_InT q).imp ((measurable_InT q').imp (measurable_const.imp ?_))))))
  exact mle ((measurable_phi q).dist (measurable_phi q')) measurable_const

theorem measurable_condC : Measurable CondC := by
  unfold CondC
  refine Measurable.forall fun n => Measurable.forall fun m => Measurable.exists fun N =>
    Measurable.exists fun J => measurable_const.and (Measurable.exists fun δ =>
      measurable_const.and (Measurable.forall fun q => ?_))
  refine measurable_const.imp (measurable_const.imp ((measurable_InT q).imp
    ((mlt (Complex.measurable_im.comp (measurable_phi q)) measurable_const).imp ?_)))
  refine Measurable.exists fun j => measurable_const.and (Measurable.and ?_ ?_)
  · exact mle measurable_const (Complex.measurable_re.comp (measurable_phi q))
  · exact mle (Complex.measurable_re.comp (measurable_phi q)) measurable_const

theorem measurableSet_liftSet' : MeasurableSet LiftSet' := by
  have hpre : MeasurableSet {p : Curve × Curve | Pre p.1} := measurable_fst measurableSet_pre
  show MeasurableSet {p : Curve × Curve | Pre p.1 → CondA p ∧ CondB p ∧ CondC p}
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 hpre).imp
    (measurable_condA.and (measurable_condB.and measurable_condC)))

/-! ### Elementary facts -/

theorem cn_pos (n : ℕ) : 0 < cn n := by
  unfold cn
  have h : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith

theorem cn_lt_one (n : ℕ) : cn n < 1 := by
  unfold cn
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem exists_cn {v : ℝ} (hv : v < 1) : ∃ n, v < cn n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hv)
  refine ⟨n, ?_⟩
  unfold cn
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem hbar_of_h {z : ℂ} (h : z ∈ H) : z ∈ Hbar := by
  have h' : (0 : ℝ) < z.im := h
  show (0 : ℝ) ≤ z.im
  exact h'.le

theorem phi_eq {x y : Curve} {v : ℝ} (h : InT (x, y) v) :
    phi (x, y) v = ConformalImage.mapOut (fillH (Khat x)) (value (y.run v)) := by
  unfold phi gD
  exact if_pos h.2

/-- The hull map of a prefix and its inverse. -/
theorem inv_facts {x : Curve} (hx : Pre x) :
    ContinuousOn (invExt (Kx x)) Hbar ∧
    (∀ z ∈ Dom x, ConformalImage.mapOut (fillH (Khat x)) z ∈ H ∧
      invExt (Kx x) (ConformalImage.mapOut (fillH (Khat x)) z) = z) ∧
    (∀ w ∈ H, invExt (Kx x) w ∈ Dom x ∧
      ConformalImage.mapOut (fillH (Khat x)) (invExt (Kx x) w) = w) ∧
    (∀ t : ℝ, invExt (Kx x) t ∉ Dom x) := by
  obtain ⟨F, hF, hFeq⟩ := hx.bdryExt
  have hK : Kx x = fillH (Khat x) := Kx_of_pre hx
  have hD : Dom x = H \ Kx x := by rw [hK]; rfl
  have hg : IsMapOut (Kx x) (ConformalImage.mapOut (Kx x)) := hF.isMapOut
  rw [hD, ← hK]
  refine ⟨hF.continuousOn.congr hFeq, fun z hz => ?_, fun w hw => ?_, fun t ht => ?_⟩
  · have hw : ConformalImage.mapOut (Kx x) z ∈ H := hg.1.2.mapsTo hz
    refine ⟨hw, ?_⟩
    rw [hFeq (hbar_of_h hw)]
    exact hg.1.2.injOn (hF.mem _ hw).1 hz (hF.mem _ hw).2
  · rw [hFeq (hbar_of_h hw)]
    exact hF.mem w hw
  · have hr : ((t : ℂ)) ∈ Hbar := show (0 : ℝ) ≤ (t : ℂ).im by simp
    rw [hFeq hr] at ht
    have hfr := hF.frontier_mem t
    exact hfr.2 (by rw [hF.hull.2.2.1.interior_eq]; exact ht)

/-! ### The conditions give a lift -/

/-- The rational domain times in `[0, c_n]`. -/
def Qs (p : Curve × Curve) (n : ℕ) : Set ℝ :=
  {u | (∃ q : ℚ, (q : ℝ) = u) ∧ 0 ≤ u ∧ u ≤ cn n ∧ InT p u}

/-- The rational domain times in `[0, 1)`. -/
def Qall (p : Curve × Curve) : Set ℝ :=
  {u | (∃ q : ℚ, (q : ℝ) = u) ∧ 0 ≤ u ∧ u < 1 ∧ InT p u}

theorem dense_of_condA {p : Curve × Curve} (hA : CondA p) {n : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ cn n) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ cn n ∧ |(q : ℝ) - v| < ε ∧ InT p q := by
  have hlohi : max 0 (v - ε) < min (cn n) (v + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    have h1 := cn_pos n
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlohi
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  have hlo0 : 0 ≤ max 0 (v - ε) := le_max_left _ _
  have hlov : v - ε ≤ max 0 (v - ε) := le_max_right _ _
  have hhic : min (cn n) (v + ε) ≤ cn n := min_le_left _ _
  have hhiv : min (cn n) (v + ε) ≤ v + ε := min_le_right _ _
  have h1 := cn_lt_one n
  obtain ⟨q, hq1, hq2, hq⟩ := hA a b (by linarith) hb1 (by linarith)
  exact ⟨q, by linarith, by linarith, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩, hq⟩

theorem mem_closure_Qs {p : Curve × Curve} (hA : CondA p) {n : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ cn n) : v ∈ closure (Qs p n) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, h0, h1, h2, h3⟩ := dense_of_condA hA hv0 hv hε
  exact ⟨q, ⟨⟨q, rfl⟩, h0, h1, h3⟩, by rw [Real.dist_eq, abs_sub_comm]; exact h2⟩

theorem exists_lim {p : Curve × Curve} (hA : CondA p) (hB : CondB p) {n : ℕ} {v : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ cn n) : ∃ w, Tendsto (phi p) (𝓝[Qs p n] v) (𝓝 w) := by
  have : (𝓝[Qs p n] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_Qs hA hv0 hv)
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨map_neBot, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨l, hl⟩ := hB n k
  have hr : 0 < 1 / ((l : ℝ) + 1) / 2 := by positivity
  refine ⟨phi p '' (Qs p n ∩ ball v (1 / ((l : ℝ) + 1) / 2)),
    image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)), ?_⟩
  rintro _ ⟨_, ⟨⟨⟨q, rfl⟩, h0, h1, h2⟩, hb⟩, rfl⟩ _ ⟨_, ⟨⟨⟨q', rfl⟩, h0', h1', h2'⟩, hb'⟩, rfl⟩
  rw [mem_ball, Real.dist_eq, abs_lt] at hb hb'
  have hqq : |(q : ℝ) - q'| < 1 / ((l : ℝ) + 1) := by
    rw [abs_lt]
    constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]
  exact lt_of_le_of_lt (hl q q' h0 h1 h0' h1' h2 h2' hqq) hk

theorem nhds_Qall {p : Curve × Curve} {n : ℕ} {v : ℝ} (hv : v < cn n) :
    𝓝[Qall p] v = 𝓝[Qs p n] v := by
  rw [nhdsWithin_restrict (Qall p) (show v ∈ Iio (cn n) from hv) isOpen_Iio,
    nhdsWithin_restrict (Qs p n) (show v ∈ Iio (cn n) from hv) isOpen_Iio]
  congr 1
  ext u
  simp only [Qall, Qs, mem_inter_iff, mem_setOf_eq, mem_Iio]
  constructor
  · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h5.le, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h5.trans (cn_lt_one n), h4⟩, h5⟩

theorem exists_pt {c : Curve} {v : ℝ} (h : c.run v ≠ pole) : ∃ z : ℂ, c.run v = pt z := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact ⟨z, hz.symm⟩

/-- **The conditions give a lift.** -/
theorem tailLift_of_conds {x y : Curve} (hx : Pre x) (hA : CondA (x, y)) (hB : CondB (x, y))
    (hC : CondC (x, y)) : TailLift x y := by
  set p : Curve × Curve := (x, y) with hpdef
  obtain ⟨hinvc, hinv1, -, -⟩ := inv_facts hx
  set Ψ : ℝ → ℂ := extendFrom (Qall p) (phi p) with hΨdef
  -- the limits along the rational domain times
  have hlim : ∀ v ∈ Ico (0 : ℝ) 1,
      (𝓝[Qall p] v).NeBot ∧ Tendsto (phi p) (𝓝[Qall p] v) (𝓝 (Ψ v)) := by
    intro v hv
    obtain ⟨n, hn⟩ := exists_cn hv.2
    have hne : (𝓝[Qall p] v).NeBot := by
      rw [nhds_Qall hn]
      exact mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_Qs hA hv.1 hn.le)
    obtain ⟨w, hw⟩ := exists_lim hA hB hv.1 hn.le
    rw [← nhds_Qall hn] at hw
    have hΨv : Ψ v = w := extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 hne) hw
    exact ⟨hne, by rw [hΨv]; exact hw⟩
  have hΨc : ContinuousOn Ψ (Ico 0 1) :=
    continuousOn_extendFrom (fun v hv => mem_closure_iff_nhdsWithin_neBot.2 (hlim v hv).1)
      fun v hv => ⟨_, (hlim v hv).2⟩
  have hHbc : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  have hphiH : ∀ u ∈ Qall p, phi p u ∈ H := fun u hu => by
    rw [phi_eq hu.2.2.2]
    exact (hinv1 _ hu.2.2.2.2).1
  have hΨm : MapsTo Ψ (Ico 0 1) Hbar := fun v hv => by
    have := (hlim v hv).1
    exact hHbc.mem_of_tendsto (hlim v hv).2
      (eventually_nhdsWithin_of_forall fun u hu => hbar_of_h (hphiH u hu))
  -- continuity of `phi` along the rational domain times
  have hphic : ∀ u ∈ Qall p, ContinuousWithinAt (phi p) (Qall p) u := fun u hu => by
    have hrun : ContinuousWithinAt y.run (Qall p) u :=
      ((N1_2.continuousOn_run y) u ⟨hu.2.1, hu.2.2.1.le⟩).mono fun w hw => ⟨hw.2.1, hw.2.2.1.le⟩
    obtain ⟨z, hz⟩ := exists_pt hu.2.2.2.1
    have hval : ContinuousAt value (y.run u) := by rw [hz]; exact continuousAt_value z
    have hzD : value (y.run u) ∈ Dom x := hu.2.2.2.2
    have hg : ContinuousAt (ConformalImage.mapOut (fillH (Khat x))) (value (y.run u)) :=
      (continuousOn_mapOut x).continuousAt ((isOpen_Dom x).mem_nhds hzD)
    have h2 : ContinuousWithinAt (fun w => value (y.run w)) (Qall p) u :=
      hval.comp_continuousWithinAt hrun
    have h : ContinuousWithinAt (fun w => ConformalImage.mapOut (fillH (Khat x)) (value (y.run w)))
        (Qall p) u := ContinuousAt.comp_continuousWithinAt (f := fun w => value (y.run w)) hg h2
    exact h.congr (fun w hw => phi_eq hw.2.2.2) (phi_eq hu.2.2.2)
  -- the identity
  have hid : ∀ v ∈ Ico (0 : ℝ) 1, y.run v = pt (invExt (Kx x) (Ψ v)) := by
    have hEq : EqOn y.run (fun v => pt (invExt (Kx x) (Ψ v))) (Qall p) := fun u hu => by
      have hΨu : Ψ u = phi p u := extendFrom_eq (subset_closure hu) (hphic u hu)
      obtain ⟨z, hz⟩ := exists_pt hu.2.2.2.1
      show y.run u = pt (invExt (Kx x) (Ψ u))
      rw [hΨu, phi_eq hu.2.2.2, (hinv1 _ hu.2.2.2.2).2, hz]
      rfl
    intro v hv
    refine hEq.of_subset_closure (t := Ico 0 1) ?_ ?_ (fun u hu => ⟨hu.2.1, hu.2.2.1⟩)
      (fun v hv => mem_closure_iff_nhdsWithin_neBot.2 (hlim v hv).1) hv
    · exact (N1_2.continuousOn_run y).mono Ico_subset_Icc_self
    · exact OnePoint.continuous_coe.comp_continuousOn (hinvc.comp hΨc hΨm)
  -- the real image is null
  have hnull : volume {t : ℝ | (t : ℂ) ∈ Ψ '' Ico 0 1} = 0 := by
    have hsub : {t : ℝ | (t : ℂ) ∈ Ψ '' Ico 0 1} ⊆
        ⋃ n : ℕ, {t : ℝ | (t : ℂ) ∈ Ψ '' Icc 0 (cn n)} := by
      rintro t ⟨v, hv, hvt⟩
      obtain ⟨n, hn⟩ := exists_cn hv.2
      exact mem_iUnion.2 ⟨n, v, ⟨hv.1, hn.le⟩, hvt⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [ENNReal.ofReal_zero] at this
    refine le_antisymm (ge_of_tendsto' htend fun m => ?_) zero_le
    obtain ⟨N, J, hJ, δ, hδ, hcov⟩ := hC n m
    have hcover : {t : ℝ | (t : ℂ) ∈ Ψ '' Icc 0 (cn n)} ⊆
        ⋃ j ∈ J, Icc ((j : ℝ) / 2 ^ N) (((j : ℝ) + 1) / 2 ^ N) := by
      rintro t ⟨v, hv, hvt⟩
      have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (cn_lt_one n)⟩
      have : (𝓝[Qs p n] v).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_Qs hA hv.1 hv.2)
      have ht : Tendsto (phi p) (𝓝[Qs p n] v) (𝓝 (Ψ v)) :=
        (hlim v hvI).2.mono_left (nhdsWithin_mono _ fun u hu =>
          ⟨hu.1, hu.2.1, hu.2.2.1.trans_lt (cn_lt_one n), hu.2.2.2⟩)
      have hCl : IsClosed {z : ℂ | ∃ j ∈ J, (j : ℝ) / 2 ^ N ≤ z.re ∧ z.re ≤ ((j : ℝ) + 1) / 2 ^ N} := by
        have e : {z : ℂ | ∃ j ∈ J, (j : ℝ) / 2 ^ N ≤ z.re ∧ z.re ≤ ((j : ℝ) + 1) / 2 ^ N} =
            ⋃ j ∈ J, {z : ℂ | (j : ℝ) / 2 ^ N ≤ z.re ∧ z.re ≤ ((j : ℝ) + 1) / 2 ^ N} := by
          ext z
          simp only [mem_setOf_eq, mem_iUnion, exists_prop]
        rw [e]
        exact isClosed_biUnion_finset fun j _ =>
          (isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le Complex.continuous_re continuous_const)
      have him : (Ψ v).im = 0 := by rw [hvt]; simp
      have hev : ∀ᶠ u in 𝓝[Qs p n] v, (phi p u).im < δ :=
        ((Complex.continuous_im.tendsto (Ψ v)).comp ht).eventually_lt_const (by rw [him]; exact hδ)
      have hmem := hCl.mem_of_tendsto ht (by
        filter_upwards [hev, self_mem_nhdsWithin] with u hu hQ
        obtain ⟨⟨q, rfl⟩, h0, h1, h2⟩ := hQ
        exact hcov q h0 h1 h2 hu)
      obtain ⟨j, hj, h1, h2⟩ := hmem
      rw [hvt] at h1 h2
      simp only [Complex.ofReal_re] at h1 h2
      exact mem_iUnion₂.2 ⟨j, hj, h1, h2⟩
    calc volume {t : ℝ | (t : ℂ) ∈ Ψ '' Icc 0 (cn n)}
        ≤ volume (⋃ j ∈ J, Icc ((j : ℝ) / 2 ^ N) (((j : ℝ) + 1) / 2 ^ N)) := measure_mono hcover
      _ ≤ ∑ j ∈ J, volume (Icc ((j : ℝ) / 2 ^ N) (((j : ℝ) + 1) / 2 ^ N)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ J, ENNReal.ofReal (1 / 2 ^ N) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.volume_Icc]
          congr 1
          ring
      _ = ENNReal.ofReal ((J.card : ℝ) * (1 / 2 ^ N)) := by
          rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : (0 : ℝ) < 2 ^ N := by positivity
          rw [mul_one_div, div_le_div_iff₀ h2 (by positivity)]
          rw [lt_div_iff₀ (by positivity)] at hJ
          linarith
  exact ⟨Ψ, hΨc, hΨm, hid, hnull⟩

/-! ### A lift gives the conditions -/

/-- **A lift gives the conditions**, for a tail of positive length. -/
theorem conds_of_tailLift {x y : Curve} (hx : Pre x) (hT : TailLift x y) (hL : 0 < Lc y) :
    CondA (x, y) ∧ CondB (x, y) ∧ CondC (x, y) := by
  obtain ⟨ψ, hψc, hψm, hψe, hψn⟩ := hT
  obtain ⟨-, -, hinv2, hinv3⟩ := inv_facts hx
  have hrun : ∀ v ∈ Ico (0 : ℝ) 1, value (y.run v) = invExt (Kx x) (ψ v) := fun v hv => by
    rw [hψe v hv]
    rfl
  have hreal : ∀ v ∈ Ico (0 : ℝ) 1, ψ v ∉ H → ψ v = (((ψ v).re : ℝ) : ℂ) := fun v hv hn => by
    have hn' : ¬ (0 : ℝ) < (ψ v).im := hn
    have hm : (0 : ℝ) ≤ (ψ v).im := hψm hv
    have h0 : (ψ v).im = 0 := le_antisymm (not_lt.1 hn') hm
    exact Complex.ext (by simp) (by simp [h0])
  have hk : ∀ v ∈ Ico (0 : ℝ) 1, (InT (x, y) v ↔ ψ v ∈ H) := fun v hv => by
    constructor
    · intro h
      by_contra hn
      have h2 : value (y.run v) ∈ Dom x := h.2
      rw [hrun v hv, hreal v hv hn] at h2
      exact hinv3 _ h2
    · intro h
      refine ⟨?_, ?_⟩
      · show y.run v ≠ pole
        rw [hψe v hv]
        exact OnePoint.coe_ne_infty _
      · show value (y.run v) ∈ Dom x
        rw [hrun v hv]
        exact (hinv2 _ h).1
  have hk2 : ∀ v ∈ Ico (0 : ℝ) 1, InT (x, y) v → phi (x, y) v = ψ v := fun v hv h => by
    rw [phi_eq h, hrun v hv]
    exact (hinv2 _ ((hk v hv).1 h)).2
  have hsubn : ∀ n : ℕ, Icc 0 (cn n) ⊆ Ico (0 : ℝ) 1 := fun n v hv =>
    ⟨hv.1, hv.2.trans_lt (cn_lt_one n)⟩
  -- density
  have hA : CondA (x, y) := by
    intro a b ha hab hb
    by_contra hno
    push_neg at hno
    have hIoo : Ioo (a : ℝ) b ⊆ Ico 0 1 := fun v hv => ⟨ha.trans hv.1.le, hv.2.trans_le hb⟩
    have hnotH : ∀ v ∈ Ioo (a : ℝ) b, ψ v ∉ H := by
      intro v hv hvH
      have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
      have hopen : IsOpen (Ioo (a : ℝ) b ∩ ψ ⁻¹' H) :=
        (hψc.mono hIoo).isOpen_inter_preimage isOpen_Ioo hHo
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨v, hv, hvH⟩
      exact hno q hq.1.1 hq.1.2 ((hk q (hIoo hq.1)).2 hq.2)
    have him : ∀ v ∈ Ioo (a : ℝ) b, (ψ v).im = 0 := fun v hv => by
      rw [hreal v (hIoo hv) (hnotH v hv)]
      simp
    have hpc : IsPreconnected (Complex.re '' (ψ '' Ioo (a : ℝ) b)) :=
      (isPreconnected_Ioo.image _ (hψc.mono hIoo)).image _ Complex.continuous_re.continuousOn
    have hsubS : Complex.re '' (ψ '' Ioo (a : ℝ) b) ⊆ {t : ℝ | (t : ℂ) ∈ ψ '' Ico 0 1} := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hIoo hv, hreal v (hIoo hv) (hnotH v hv)⟩
    have hconst : ∀ v ∈ Ioo (a : ℝ) b, ∀ w ∈ Ioo (a : ℝ) b, ψ v = ψ w := by
      intro v hv w hw
      by_contra hne
      have hre : (ψ v).re ≠ (ψ w).re := fun h => hne (Complex.ext h (by rw [him v hv, him w hw]))
      have key : ∀ v ∈ Ioo (a : ℝ) b, ∀ w ∈ Ioo (a : ℝ) b, ¬ (ψ v).re < (ψ w).re := by
        intro v hv w hw h
        have hI := hpc.Icc_subset
          (show (ψ v).re ∈ Complex.re '' (ψ '' Ioo (a : ℝ) b) from ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
          (show (ψ w).re ∈ Complex.re '' (ψ '' Ioo (a : ℝ) b) from ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
        have hvol := measure_mono (μ := volume) (hI.trans hsubS)
        rw [hψn, Real.volume_Icc] at hvol
        exact absurd hvol (not_le.2 (ENNReal.ofReal_pos.2 (sub_pos.2 h)))
      rcases lt_or_gt_of_ne hre with h | h
      · exact key v hv w hw h
      · exact key w hw v hv h
    have hab' : (a : ℝ) < b := hab
    have ha1 : (2 * (a : ℝ) + b) / 3 ∈ Ioo (a : ℝ) b := ⟨by linarith, by linarith⟩
    have hb1 : ((a : ℝ) + 2 * b) / 3 ∈ Ioo (a : ℝ) b := ⟨by linarith, by linarith⟩
    have hI : ∀ v ∈ Ioo (a : ℝ) b, v ∈ I := fun v hv => ⟨(hIoo hv).1, (hIoo hv).2.le⟩
    obtain ⟨t, ht1, ht2, hne⟩ := rep_ne_on_interval y hL (a := ⟨_, hI _ ha1⟩)
      (b := ⟨_, hI _ hb1⟩) (by rw [Subtype.mk_lt_mk]; linarith)
    have ht1' : (2 * (a : ℝ) + b) / 3 ≤ (t : ℝ) := ht1
    have ht2' : (t : ℝ) ≤ ((a : ℝ) + 2 * b) / 3 := ht2
    have htI : (t : ℝ) ∈ Ioo (a : ℝ) b := ⟨by linarith, by linarith⟩
    apply hne
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    show y.run t = y.run ((2 * (a : ℝ) + b) / 3)
    rw [hψe _ (hIoo htI), hψe _ (hIoo ha1), hconst _ htI _ ha1]
  -- uniform continuity
  have hB : CondB (x, y) := by
    intro n k
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hψc.mono (hsubn n))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδu⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
    refine ⟨l, fun q q' h0 h1 h0' h1' hq hq' hqq => ?_⟩
    rw [hk2 _ (hsubn n ⟨h0, h1⟩) hq, hk2 _ (hsubn n ⟨h0', h1'⟩) hq']
    exact (hδu _ ⟨h0, h1⟩ _ ⟨h0', h1'⟩ (by rw [Real.dist_eq]; linarith)).le
  -- the dyadic covers
  have hC : CondC (x, y) := by
    intro n m
    set A : Set ℝ := {t : ℝ | (t : ℂ) ∈ ψ '' Icc 0 (cn n)} with hAdef
    have hψcn : ContinuousOn ψ (Icc 0 (cn n)) := hψc.mono (hsubn n)
    have hAc : IsCompact A :=
      Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage
        (isCompact_Icc.image_of_continuousOn hψcn)
    have hA0 : volume A = 0 :=
      measure_mono_null (show A ⊆ {t : ℝ | (t : ℂ) ∈ ψ '' Ico 0 1} from
        fun t ⟨v, hv, h⟩ => ⟨v, hsubn n hv, h⟩) hψn
    have htend : Tendsto (fun N : ℕ => volume (cthickening (2 / 2 ^ N) A)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hAc
      rw [hA0] at h1
      refine h1.comp ?_
      have h2 : Tendsto (fun N : ℕ => (2 : ℝ) * (1 / 2) ^ N) atTop (𝓝 (2 * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      rw [one_div_pow, mul_one_div]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := (htend.eventually_lt_const hpos).exists
    set ε : ℝ := 1 / 2 ^ N with hε
    have hεpos : 0 < ε := by positivity
    have h2ε : (2 : ℝ) / 2 ^ N = 2 * ε := by rw [hε]; ring
    obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ A, |t| ≤ R := by
      obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
      exact ⟨R, fun t ht => by simpa [Real.dist_eq] using hR ht⟩
    classical
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (R + 2 * ε) / ε ≤ M := exists_nat_ge _
    let P : ℤ → Prop := fun j => ∃ t ∈ A, (j : ℝ) * ε - ε ≤ t ∧ t ≤ (j : ℝ) * ε + 2 * ε
    let J : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).filter P
    have hJmem : ∀ j : ℤ, P j → j ∈ J := by
      rintro j ⟨t, ht, h1, h2⟩
      have hRt := abs_le.1 (hR t ht)
      have hjM : (j : ℝ) ≤ M := by
        have : (j : ℝ) ≤ (R + 2 * ε) / ε := by rw [le_div_iff₀ hεpos]; linarith
        linarith
      have hjM' : -(M : ℝ) ≤ j := by
        have : (-(R + 2 * ε)) / ε ≤ (j : ℝ) := by rw [div_le_iff₀ hεpos]; linarith
        rw [neg_div] at this
        linarith
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast hjM', by exact_mod_cast hjM⟩,
        t, ht, h1, h2⟩
    have hIco : ∀ j ∈ J, Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε) ⊆ cthickening (2 / 2 ^ N) A := by
      intro j hj s hs
      obtain ⟨t, ht, h1, h2⟩ := (Finset.mem_filter.1 hj).2
      have e1 : ((j : ℝ) + 1) * ε = j * ε + ε := by ring
      refine mem_cthickening_of_dist_le s t _ A ht ?_
      rw [Real.dist_eq, abs_le, h2ε]
      constructor <;> linarith [hs.1, hs.2]
    have hcard : (J.card : ℝ) * ε < 1 / ((m : ℝ) + 1) := by
      have hdisj : (J : Set ℤ).PairwiseDisjoint fun j => Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε) := by
        intro i _ j _ hij
        refine Set.disjoint_left.2 fun s hs1 hs2 => hij ?_
        have k1 : ⌊s / ε⌋ = i := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hεpos]; exact hs1.1
          · rw [div_lt_iff₀ hεpos]; exact hs1.2
        have k2 : ⌊s / ε⌋ = j := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hεpos]; exact hs2.1
          · rw [div_lt_iff₀ hεpos]; exact hs2.2
        rw [← k1, ← k2]
      have hvol := measure_biUnion_finset (μ := volume) hdisj (fun j _ => measurableSet_Ico)
      have hle : volume (⋃ j ∈ J, Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε)) ≤
          volume (cthickening (2 / 2 ^ N) A) := measure_mono (iUnion₂_subset hIco)
      rw [hvol] at hle
      have hsum : ∑ j ∈ J, volume (Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε)) =
          ENNReal.ofReal ((J.card : ℝ) * ε) := by
        have : ∀ j ∈ J, volume (Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε)) = ENNReal.ofReal ε :=
          fun j _ => by
            rw [Real.volume_Ico]
            congr 1
            ring
        rw [Finset.sum_congr rfl this, Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      rw [hsum] at hle
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (hle.trans_lt hN)
    have hJ : (J.card : ℝ) < 2 ^ N / ((m : ℝ) + 1) := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      rw [hε, mul_one_div, div_lt_div_iff₀ h2 (by positivity)] at hcard
      rw [lt_div_iff₀ (by positivity)]
      linarith
    -- the height below which the values are near `A`
    have hclo : IsClosed {s : ℝ | ∀ t ∈ A, ε ≤ |s - t|} := by
      have e : {s : ℝ | ∀ t ∈ A, ε ≤ |s - t|} = ⋂ t ∈ A, {s : ℝ | ε ≤ |s - t|} := by
        ext s
        simp
      rw [e]
      exact isClosed_biInter fun t _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    have hreC : ContinuousOn (fun v => (ψ v).re) (Icc 0 (cn n)) :=
      Complex.continuous_re.comp_continuousOn hψcn
    set K' : Set ℝ := Icc 0 (cn n) ∩ (fun v => (ψ v).re) ⁻¹' {s : ℝ | ∀ t ∈ A, ε ≤ |s - t|}
      with hK'def
    have hK'c : IsCompact K' :=
      isCompact_Icc.of_isClosed_subset (hreC.preimage_isClosed_of_isClosed isClosed_Icc hclo)
        inter_subset_left
    have hposK : ∀ v ∈ K', 0 < (ψ v).im := by
      intro v hv
      by_contra hn
      have hvI := hsubn n hv.1
      have hre := hreal v hvI hn
      have hmem : (ψ v).re ∈ A := ⟨v, hv.1, hre⟩
      have := hv.2 _ hmem
      simp only [sub_self, abs_zero] at this
      linarith
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℚ, 0 < (δ : ℝ) ∧ ∀ v ∈ K', (δ : ℝ) < (ψ v).im := by
      rcases K'.eq_empty_or_nonempty with he | hne
      · refine ⟨1, by norm_num, fun v hv => ?_⟩
        rw [he] at hv
        exact hv.elim
      · obtain ⟨v0, hv0, hmin⟩ := hK'c.exists_isMinOn hne
          (Complex.continuous_im.comp_continuousOn (hψcn.mono inter_subset_left))
        obtain ⟨δ, h1, h2⟩ := exists_rat_btwn (hposK v0 hv0)
        exact ⟨δ, h1, fun v hv => h2.trans_le (isMinOn_iff.1 hmin v hv)⟩
    refine ⟨N, J, hJ, δ, hδ0, fun q h0 h1 hq hqim => ?_⟩
    have hqI := hsubn n ⟨h0, h1⟩
    rw [hk2 _ hqI hq] at hqim ⊢
    have hqK : (q : ℝ) ∉ K' := fun hK => lt_irrefl _ ((hδ _ hK).trans hqim)
    have hex : ∃ t ∈ A, |(ψ q).re - t| < ε := by
      by_contra hno
      push_neg at hno
      exact hqK ⟨⟨h0, h1⟩, hno⟩
    obtain ⟨t, ht, hdist⟩ := hex
    have hj1 : (⌊(ψ q).re / ε⌋ : ℝ) ≤ (ψ q).re / ε := Int.floor_le _
    have hj2 : (ψ q).re / ε < ⌊(ψ q).re / ε⌋ + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hεpos] at hj1
    rw [div_lt_iff₀ hεpos] at hj2
    set j := ⌊(ψ q).re / ε⌋ with hjdef
    have e1 : ((j : ℝ) + 1) * ε = j * ε + ε := by ring
    rw [abs_lt] at hdist
    have c1 : (j : ℝ) / 2 ^ N = j * ε := by rw [hε]; ring
    have c2 : ((j : ℝ) + 1) / 2 ^ N = j * ε + ε := by rw [hε]; ring
    refine ⟨j, hJmem j ⟨t, ht, by linarith [hdist.1, hdist.2], by linarith [hdist.1, hdist.2]⟩,
      ?_, ?_⟩
    · rw [c1]; exact hj1
    · rw [c2]; linarith
  exact ⟨hA, hB, hC⟩

/-! ### Step 1 with no hypothesis -/

theorem liftSet'_sub : LiftSet' ⊆ LiftSet := fun p hp hpre => by
  obtain ⟨hA, hB, hC⟩ := hp hpre
  exact tailLift_of_conds (x := p.1) (y := p.2) hpre hA hB hC

theorem mem_liftSet'_of_chart {a d : Curve} {U : Region} {f : SphereMap} (hpre : Pre a)
    (hU : IsComp (half \ a.trace) U) (hf : ChordChart f U a.finish pole) (hd : Good d) :
    (a, d.map f) ∈ LiftSet' := fun _ => by
  obtain ⟨α, b, hα, hfw⟩ := hpre.chart hU hf
  have hT := tailLift_of_chart hpre hα hfw hf.2.2 hf.1.2 hd.1 hd.2.1 hd.2.2
  refine conds_of_tailLift hpre hT (Lc_pos_of_ne ?_)
  have hfc : ContinuousOn f (closure half) := hf.1.2
  have hdcl : ∀ s : I, d.rep s ∈ closure half := fun s =>
    hd.1.2.2 ⟨s, s.2, N1_2.run_eq_rep d s⟩
  let p : RawCurve := ⟨fun s => f (d.rep s), hfc.comp_continuous d.rep.continuous hdcl⟩
  have hy : d.map f = Curve.ofRaw p := by
    show Curve.ofFun (f ∘ d.run) = _
    exact N1_2.ofFun_eq_ofRaw fun u => by
      show f (d.rep u) = f (d.run u)
      rw [N1_2.run_eq_rep]
  rw [hy, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]
  show f (d.rep 0) ≠ f (d.rep 1)
  rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
  have h0 : d.run ((0 : I) : ℝ) = pt 0 := hd.1.1
  have h1 : d.run ((1 : I) : ℝ) = pole := hd.1.2.1
  rw [h0, h1, hf.2.2, show (pt 0 : Sph) = pt ((0 : ℂ)) from rfl, hfw 0 (le_refl _)]
  exact OnePoint.coe_ne_infty _

/-- **The tails at the clock-level stops lift, almost surely**, with no hypothesis. -/
theorem ae_lifts' {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) (hQ : ∀ c f ν', Q c f ν' → ∀ᵐ d ∂ν', Good d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ c ∂μ, c ∈ (clockStop ℓ).live → ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∈ LiftSet := by
  have := hR.1
  have hV := clockStop_valid hℓ
  have hlivem : MeasurableSet (clockStop ℓ).live :=
    hV.1.inter (measurableSet_eq_fun hV.2.1 measurable_id).compl
  have hE := measurableSet_liftSet'
  have h := ae_of_conditional (hR.2.2 _ hV) hE fun a ν hν => by
    obtain ⟨U, f, ν', hU, hf, hq, hlaw⟩ := hν
    by_cases hpre : Pre a
    · rw [← hlaw.2]
      have hsec : MeasurableSet {y : Curve | (a, y) ∈ LiftSet'} := measurable_prodMk_left hE
      rw [ae_map_iff hlaw.1 hsec]
      filter_upwards [hQ _ _ _ hq] with d hd
      exact mem_liftSet'_of_chart hpre hU hf hd
    · exact Eventually.of_forall fun y h => absurd h hpre
  filter_upwards [(ae_restrict_iff' hlivem).1 h] with c hc hlive
  exact liftSet'_sub (hc hlive)

/-- **Step 1: the driven curve, almost surely**, with no hypothesis. -/
theorem ae_driven' {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) (hQ : ∀ c f ν', Q c f ν' → ∀ᵐ d ∂ν', Good d) :
    ∀ᵐ c ∂μ, Good c ∧
      (∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom (cf c) r) ∧
      IsDrivenCurve (cf c) := by
  have hall : ∀ᵐ c ∂μ, ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → c ∈ (clockStop ℓ).live →
      ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∈ LiftSet := by
    rw [ae_all_iff]
    intro ℓ
    by_cases hℓ : 0 < (ℓ : ℝ)
    · filter_upwards [ae_lifts' hR hQ hℓ] with c hc
      exact fun _ => hc
    · exact Eventually.of_forall fun c h => absurd h hℓ
  filter_upwards [ae_good hR, hall] with c hc hl
  have hD := lifts_of_good hc hl
  obtain ⟨hcc, h0, hH, -⟩ := cf_props hc.1 hc.2.2
  exact ⟨hc, hD, isDrivenCurve_of_nullLifts hcc h0 hH hD
    fun r t hr hrt => cf_nonconst hc.1 hc.2.2 hr hrt⟩

/-- **Step 1 for a right family**, with no hypothesis. -/
theorem ae_driven_family' {G : ℝ → Measure Curve}
    (hG : ∀ x, 0 ≤ x → ∃ Q : Curve → SphereMap → Measure Curve → Prop, RestartU (G x) Q ∧
      ∀ c f ν, Q c f ν → ∃ v, 0 ≤ v ∧ ν = G v)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ c ∂G x, Good c ∧
      (∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ NullLiftFrom (cf c) r) ∧
      IsDrivenCurve (cf c) := by
  obtain ⟨Q, hR, hQ⟩ := hG x hx
  refine ae_driven' hR fun c f ν hq => ?_
  obtain ⟨v, hv, rfl⟩ := hQ c f ν hq
  obtain ⟨Q', hR', -⟩ := hG v hv
  exact ae_good hR'

end IGBlueprint.Lib.N1_1
