import MoT.Pf.S02_B3bL
import MoT.Pf.S02_Lap
import MoT.LevRegenDef

/-!
# 2.B3, second half, part 1: paths, laws, a fixed time, the next point

For a measurable process `T` which is a stable subordinator, strictly increasing, unbounded and with null closed range:
`t > 0` is a.s. not in the closed range, and the next point after `t` is the value at the passage time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B3b

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {T : ℝ≥0 → Ω → ℝ≥0}

structure Sub (β : ℝ) (P : Measure Ω) (T : ℝ≥0 → Ω → ℝ≥0) : Prop where
  meas : ∀ v, Measurable (T v)
  stable : IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P
  good : ∀ᵐ ω ∂P, StrictMono (fun v => T v ω) ∧ Tendsto (fun v => T v ω) atTop atTop
  null : ∀ᵐ ω ∂P, leb (closure (range fun v => T v ω)) = 0

/-- The properties of one path. -/
structure Path (x : ℝ≥0 → ℝ≥0) : Prop where
  mono : StrictMono x
  unbdd : Tendsto x atTop atTop
  rc : ∀ v, ContinuousWithinAt x (Ici v) v
  zero : x 0 = 0

theorem ae_path (h : Sub β P T) : ∀ᵐ ω ∂P, Path fun v => T v ω := by
  filter_upwards [h.good, h.stable.cadlag, h.stable.zero] with ω h1 h2 h3
  refine ⟨h1.1, h1.2, fun v => ?_, ?_⟩
  · have := continuousWithinAt_Ioi_iff_Ici.1 (h2.isRightContinuous v)
    exact NNReal.tendsto_coe.1 this
  · exact NNReal.coe_eq_zero.1 h3

/-! ## Dyadic points from above -/

/-- A countable dense set of times. -/
def dd (p : ℕ × ℕ) : ℝ≥0 := (p.1 : ℝ≥0) / 2 ^ p.2

def hh (n : ℕ) : ℝ≥0 := (2 ^ n : ℝ≥0)⁻¹

theorem hh_pos (n : ℕ) : 0 < hh n := by unfold hh; positivity

theorem tendsto_hh : Tendsto hh atTop (𝓝 0) := by
  have : hh = fun n => (2 : ℝ≥0)⁻¹ ^ n := by
    funext n; rw [hh, inv_pow]
  rw [this]
  exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_two)

def up (n : ℕ) (v : ℝ≥0) : ℝ≥0 := ((⌊v * 2 ^ n⌋₊ : ℝ≥0) + 1) * hh n

theorem lt_up (n : ℕ) (v : ℝ≥0) : v < up n v := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [up, hh, ← div_eq_mul_inv, lt_div_iff₀ h2]
  exact Nat.lt_floor_add_one _

theorem up_le (n : ℕ) (v : ℝ≥0) : up n v ≤ v + hh n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [up, add_mul, one_mul]
  refine add_le_add ?_ le_rfl
  rw [hh, ← div_eq_mul_inv, div_le_iff₀ h2]
  exact Nat.floor_le zero_le

theorem tendsto_of_between {v : ℝ≥0} {u : ℕ → ℝ≥0} (h1 : ∀ n, v ≤ u n) (h2 : ∀ n, u n ≤ v + hh n) :
    Tendsto u atTop (𝓝 v) := by
  have : Tendsto (fun n => v + hh n) atTop (𝓝 (v + 0)) := tendsto_const_nhds.add tendsto_hh
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this h1 h2

theorem up_eq (n : ℕ) (v : ℝ≥0) : up n v = dd (⌊v * 2 ^ n⌋₊ + 1, n) := by
  rw [up, dd, hh, ← div_eq_mul_inv]; push_cast; rfl

/-- Right continuity along a sequence from above. -/
theorem Path.tendsto {x : ℝ≥0 → ℝ≥0} (hx : Path x) {v : ℝ≥0} {u : ℕ → ℝ≥0} (h1 : ∀ n, v ≤ u n)
    (h2 : Tendsto u atTop (𝓝 v)) : Tendsto (fun n => x (u n)) atTop (𝓝 (x v)) :=
  (hx.rc v).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall h1⟩)

theorem closure_dd {x : ℝ≥0 → ℝ≥0} (hx : Path x) : closure (range x) = closure (range fun p => x (dd p)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono (range_comp_subset_range dd x))
  rintro _ ⟨v, rfl⟩
  refine mem_closure_of_tendsto (hx.tendsto (u := fun n => up n v) (fun n => (lt_up n v).le)
    (tendsto_of_between (fun n => (lt_up n v).le) (fun n => up_le n v))) (Eventually.of_forall fun n => ?_)
  exact ⟨(⌊v * 2 ^ n⌋₊ + 1, n), by simp only [up_eq]⟩

/-! ## The closed range as an event of countably many coordinates -/

def ev (t : ℝ≥0) : Set (ℝ≥0 → ℝ) := {x | ∀ n : ℕ, ∃ p : ℕ × ℕ, dist (x (dd p)) (t : ℝ) < 1 / (n + 1)}

theorem measurableSet_ev (t : ℝ≥0) : MeasurableSet (ev t) := by
  have : ev t = ⋂ n : ℕ, ⋃ p : ℕ × ℕ, {x : ℝ≥0 → ℝ | dist (x (dd p)) (t : ℝ) < 1 / (n + 1)} := by
    ext x; simp [ev]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p =>
    measurableSet_lt ((measurable_pi_apply _).dist measurable_const) measurable_const

theorem mem_ev_iff {x : ℝ≥0 → ℝ≥0} (hx : Path x) (t : ℝ≥0) :
    (fun v => (x v : ℝ)) ∈ ev t ↔ t ∈ closure (range x) := by
  rw [closure_dd hx, Metric.mem_closure_range_iff]
  constructor
  · intro h e he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    obtain ⟨p, hp⟩ := h n
    refine ⟨p, ?_⟩
    rw [dist_comm, NNReal.dist_eq, ← Real.dist_eq]
    exact hp.trans hn
  · intro h n
    obtain ⟨p, hp⟩ := h (1 / (n + 1)) (by positivity)
    refine ⟨p, ?_⟩
    rw [dist_comm, NNReal.dist_eq, ← Real.dist_eq] at hp
    exact hp

/-! ## Laplace transforms and laws -/

theorem lap (h : Sub β P T) (v : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, Real.exp (-(q * T v ω)) ∂P = Real.exp (-(v * q ^ β)) := by
  have := h.stable.laplace v q hq
  simpa only [neg_mul, one_mul] using this

theorem stat_lap (h : Sub β P T) {a b : ℝ≥0} (hab : a ≤ b) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, Real.exp (-(q * ((T b ω : ℝ) - T a ω))) ∂P = Real.exp (-(((b - a : ℝ≥0) : ℝ) * q ^ β)) := by
  have hm : Measurable fun x : ℝ => Real.exp (-(q * x)) := by fun_prop
  have := ((h.stable.stat a b hab).comp hm).integral_eq
  simp only [Function.comp_def] at this
  rw [this, lap h _ hq]

/-- The increments, as reals. -/
def inc (T : ℝ≥0 → Ω → ℝ≥0) (a w : ℝ≥0) (ω : Ω) : ℝ := (T (a + w) ω : ℝ) - T a ω

theorem meas_inc (h : Sub β P T) (a w : ℝ≥0) : Measurable (inc T a w) :=
  (measurable_coe_nnreal_real.comp (h.meas _)).sub (measurable_coe_nnreal_real.comp (h.meas _))

theorem meas_real (h : Sub β P T) (v : ℝ≥0) : Measurable fun ω => (T v ω : ℝ) :=
  measurable_coe_nnreal_real.comp (h.meas v)

/-- The process after time `a` has the law of the process. -/
theorem law_shift (h : Sub β P T) (a : ℝ≥0) :
    IdentDistrib (fun ω w => inc T a w ω) (fun ω w => (T w ω : ℝ)) P P := by
  refine MoT.Pf.S02_B3bL.identDistrib_of_increments (X := inc T a) (Y := fun w ω => (T w ω : ℝ))
    (meas_inc h a) (meas_real h) ?_ h.stable.indep (ae_of_all _ fun ω => ?_) h.stable.zero fun b c hbc => ?_
  · intro n t ht
    have := h.stable.indep n (fun i => a + t i) (fun i j hij => add_le_add le_rfl (ht hij))
    refine this.congr fun i => ae_of_all _ fun ω => ?_
    simp only [inc]
    ring
  · simp [inc]
  · have h1 := h.stable.stat (a + b) (a + c) (add_le_add le_rfl hbc)
    have h2 := h.stable.stat b c hbc
    rw [add_tsub_add_eq_tsub_left] at h1
    have e : (fun ω => inc T a c ω - inc T a b ω) = fun ω => (T (a + c) ω : ℝ) - T (a + b) ω := by
      funext ω; simp only [inc]; ring
    rw [e]
    exact h1.trans h2.symm

/-- Scaling: `v ↦ T (c^β v) / c` has the law of `T`. -/
theorem law_scale (h : Sub β P T) {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib (fun ω v => (T (c ^ β * v) ω : ℝ) / c) (fun ω v => (T v ω : ℝ)) P P := by
  set k : ℝ≥0 := c ^ β with hk
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have mZ : ∀ v, Measurable fun ω => (T (k * v) ω : ℝ) / c := fun v => (meas_real h _).div_const _
  refine MoT.Pf.S02_B3bL.identDistrib_of_increments (X := fun v ω => (T (k * v) ω : ℝ) / c)
    (Y := fun v ω => (T v ω : ℝ)) mZ (meas_real h) ?_ h.stable.indep ?_ h.stable.zero fun a b hab => ?_
  · intro n t ht
    have := h.stable.indep n (fun i => k * t i) (fun i j hij => mul_le_mul_right (ht hij) k)
    refine (this.comp (fun _ x => x / (c : ℝ)) fun _ => measurable_id.div_const _).congr fun i =>
      ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, sub_div]
  · filter_upwards [h.stable.zero] with ω h0
    rw [mul_zero, h0, zero_div]
  · have hkab : k * a ≤ k * b := mul_le_mul_right hab k
    have m1 : Measurable fun ω => T (k * b) ω / c - T (k * a) ω / c :=
      ((h.meas _).div_const _).sub ((h.meas _).div_const _)
    have m2 : Measurable fun ω => T b ω - T a ω := (h.meas _).sub (h.meas _)
    have mono := h.good
    have e1 : ∀ᵐ ω ∂P, ((T (k * b) ω / c - T (k * a) ω / c : ℝ≥0) : ℝ)
        = (T (k * b) ω : ℝ) / c - (T (k * a) ω : ℝ) / c := by
      filter_upwards [mono] with ω hω
      have : T (k * a) ω / c ≤ T (k * b) ω / c := by
        have := hω.1.monotone hkab
        gcongr
      rw [NNReal.coe_sub this, NNReal.coe_div, NNReal.coe_div]
    have e2 : ∀ᵐ ω ∂P, ((T b ω - T a ω : ℝ≥0) : ℝ) = (T b ω : ℝ) - T a ω := by
      filter_upwards [mono] with ω hω
      rw [NNReal.coe_sub (hω.1.monotone hab)]
    have law : P.map (fun ω => T (k * b) ω / c - T (k * a) ω / c) = P.map (fun ω => T b ω - T a ω) := by
      have := (Measure.isProbabilityMeasure_map_iff (μ := P) m1.aemeasurable).2 inferInstance
      have := (Measure.isProbabilityMeasure_map_iff (μ := P) m2.aemeasurable).2 inferInstance
      refine MoT.Pf.S02_Lap.ext_of_laplace fun s hs => ?_
      have hm : Measurable fun x : ℝ≥0 => Real.exp (-(s * x)) := by fun_prop
      rw [integral_map m1.aemeasurable hm.aestronglyMeasurable, integral_map m2.aemeasurable hm.aestronglyMeasurable]
      have l1 : ∫ ω, Real.exp (-(s * ((T (k * b) ω / c - T (k * a) ω / c : ℝ≥0) : ℝ))) ∂P
          = ∫ ω, Real.exp (-(s / c * ((T (k * b) ω : ℝ) - T (k * a) ω))) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [e1] with ω hω
        rw [hω]; congr 1; ring
      have l2 : ∫ ω, Real.exp (-(s * ((T b ω - T a ω : ℝ≥0) : ℝ))) ∂P
          = ∫ ω, Real.exp (-(s * ((T b ω : ℝ) - T a ω))) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [e2] with ω hω
        rw [hω]
      rw [l1, l2, stat_lap h hkab (div_pos hs hc').le, stat_lap h hab hs.le]
      congr 2
      rw [NNReal.coe_sub hkab, NNReal.coe_sub hab, Real.div_rpow hs.le hc'.le, NNReal.coe_mul, NNReal.coe_mul,
        hk, NNReal.coe_rpow]
      have : (c : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hc' β).ne'
      field_simp
    have id : IdentDistrib (fun ω => T (k * b) ω / c - T (k * a) ω / c) (fun ω => T b ω - T a ω) P P :=
      ⟨m1.aemeasurable, m2.aemeasurable, law⟩
    have id' := id.comp measurable_coe_nnreal_real
    exact (IdentDistrib.of_ae_eq id'.aemeasurable_fst e1).symm.trans
      (id'.trans (IdentDistrib.of_ae_eq id'.aemeasurable_snd e2))

/-! ## A fixed positive time is not in the closed range -/

theorem notMem (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ∉ closure (range fun v => T v ω) := by
  have mre : Measurable fun p : ℝ≥0 × Ω => ((p.1 : ℝ), p.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  set M : Set (ℝ≥0 × Ω) := {p | ∀ n : ℕ, ∃ q : ℕ × ℕ, dist (T (dd q) p.2 : ℝ) p.1 < 1 / (n + 1)} with hM
  have mM : MeasurableSet M := by
    have : M = ⋂ n : ℕ, ⋃ q : ℕ × ℕ, {p : ℝ≥0 × Ω | dist (T (dd q) p.2 : ℝ) p.1 < 1 / (n + 1)} := by
      ext p; simp [hM]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
      measurableSet_lt (((meas_real h _).comp measurable_snd).dist
        (measurable_coe_nnreal_real.comp measurable_fst)) measurable_const
  have : SFinite leb := by unfold leb; infer_instance
  have hM0 : (leb.prod P) M = 0 := by
    rw [Measure.prod_apply_symm mM]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_path h, h.null] with ω hω hnull
    refine measure_mono_null (fun s hs => ?_) hnull
    exact (mem_ev_iff hω s).1 hs
  have h1 : ∀ᵐ s ∂leb, P (Prod.mk s ⁻¹' M) = 0 := (Measure.measure_prod_null mM).1 hM0
  have hex : ∃ s : ℝ≥0, 0 < s ∧ P (Prod.mk s ⁻¹' M) = 0 := by
    by_contra hcon
    have hsub : Ioi (0 : ℝ≥0) ⊆ {s | ¬ P (Prod.mk s ⁻¹' M) = 0} := fun s hs h0 => hcon ⟨s, hs, h0⟩
    have h0 : leb (Ioi (0 : ℝ≥0)) = 0 := measure_mono_null hsub (ae_iff.1 h1)
    have h2 : volume (Ioi (0 : ℝ)) ≤ leb (Ioi (0 : ℝ≥0)) := by
      rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
        Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioi)]
      refine measure_mono fun x hx => ?_
      exact ⟨Real.toNNReal_pos.2 hx, le_of_lt (a := (0 : ℝ)) hx⟩
    rw [h0, Real.volume_Ioi] at h2
    simp at h2
  obtain ⟨s, hs, hs0⟩ := hex
  set c : ℝ≥0 := s / t with hc
  have hc0 : 0 < c := div_pos hs ht
  have hct : c * t = s := div_mul_cancel₀ s ht.ne'
  have hk : c ^ β ≠ 0 := (NNReal.rpow_pos hc0).ne'
  have hid := (law_scale h hc0).measure_mem_eq (measurableSet_ev t)
  have e2 : ((fun ω v => (T v ω : ℝ)) ⁻¹' ev t) =ᵐ[P] {ω | t ∈ closure (range fun v => T v ω)} := by
    filter_upwards [ae_path h] with ω hω
    exact propext (mem_ev_iff hω t)
  have e1 : ((fun ω v => (T (c ^ β * v) ω : ℝ) / c) ⁻¹' ev t) =ᵐ[P] (Prod.mk s ⁻¹' M) := by
    filter_upwards [ae_path h] with ω hω
    refine propext ?_
    set x : ℝ≥0 → ℝ≥0 := fun v => T (c ^ β * v) ω / c with hx
    have hk0 : 0 < c ^ β := pos_iff_ne_zero.2 hk
    have px : Path x := by
      refine ⟨fun a b hab => ?_, ?_, fun v => ?_, ?_⟩
      · exact div_lt_div_of_pos_right (hω.mono (mul_lt_mul_of_pos_left hab hk0)) hc0
      · simp only [hx, div_eq_mul_inv]
        have h1 : Tendsto (fun v => c ^ β * v) atTop atTop :=
          tendsto_atTop_atTop.2 fun b => ⟨b / c ^ β, fun a ha => by
            rw [div_le_iff₀ hk0] at ha; rwa [mul_comm]⟩
        have h2 : Tendsto (fun y : ℝ≥0 => y * c⁻¹) atTop atTop :=
          tendsto_atTop_atTop.2 fun b => ⟨b * c, fun a ha => by
            rw [← div_eq_mul_inv, le_div_iff₀ hc0]; exact ha⟩
        exact h2.comp (hω.unbdd.comp h1)
      · have h1 : ContinuousWithinAt (fun u => c ^ β * u) (Ici v) v := (continuous_const.mul continuous_id).continuousWithinAt
        have h2 := (hω.rc (c ^ β * v)).comp h1 (fun u hu => mul_le_mul_right (mem_Ici.1 hu) _)
        exact h2.div_const c
      · simp only [hx, mul_zero]
        rw [hω.zero, zero_div]
    have e3 : (fun v => (T (c ^ β * v) ω : ℝ) / c) = fun v => (x v : ℝ) := by
      funext v; simp only [hx, NNReal.coe_div]
    have e4 : range x = (fun y => c⁻¹ * y) '' range fun v => T v ω := by
      have hsurj : Function.Surjective fun v : ℝ≥0 => c ^ β * v := fun y => ⟨y / c ^ β, mul_div_cancel₀ y hk⟩
      have : x = (fun y => c⁻¹ * y) ∘ (fun v => T v ω) ∘ fun v => c ^ β * v := by
        funext v; simp only [hx, Function.comp_apply, div_eq_inv_mul]
      rw [this, range_comp, hsurj.range_comp]
    have e5 : closure (range x) = (fun y => c⁻¹ * y) '' closure (range fun v => T v ω) := by
      rw [e4]
      exact ((Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc0.ne')).image_closure _).symm
    show (fun v => (T (c ^ β * v) ω : ℝ) / c) ∈ ev t ↔ (s, ω) ∈ M
    rw [e3, mem_ev_iff px, e5]
    have hM' : (s, ω) ∈ M ↔ s ∈ closure (range fun v => T v ω) := mem_ev_iff hω s
    rw [hM']
    constructor
    · rintro ⟨y, hy, hyt⟩
      have : y = s := by
        rw [← hct, ← hyt, mul_inv_cancel_left₀ hc0.ne']
      exact this ▸ hy
    · intro hs'
      refine ⟨s, hs', ?_⟩
      show c⁻¹ * s = t
      rw [← hct, inv_mul_cancel_left₀ hc0.ne']
  rw [measure_congr e1, measure_congr e2, hs0] at hid
  exact measure_eq_zero_iff_ae_notMem.1 hid.symm

/-! ## The next point -/

theorem invR_lt {x : ℝ≥0 → ℝ≥0} (hx : Path x) {t v : ℝ≥0} (h : invR x t < v) : t < x v := by
  have hne : {u | t < x u}.Nonempty := (hx.unbdd.eventually_gt_atTop t).exists
  obtain ⟨u, hu, huv⟩ := exists_lt_of_csInf_lt hne h
  exact hu.trans (hx.mono huv)

theorem le_of_lt_invR {x : ℝ≥0 → ℝ≥0} {t v : ℝ≥0} (h : v < invR x t) : x v ≤ t :=
  not_lt.1 fun hv => absurd (csInf_le (OrderBot.bddBelow _) (show v ∈ {u | t < x u} from hv)) (not_le.2 h)

theorem le_at_invR {x : ℝ≥0 → ℝ≥0} (hx : Path x) (t : ℝ≥0) : t ≤ x (invR x t) := by
  have h1 : Tendsto (fun n => x (invR x t + hh n)) atTop (𝓝 (x (invR x t))) :=
    hx.tendsto (fun _ => le_self_add) (tendsto_of_between (fun _ => le_self_add) (fun _ => le_rfl))
  exact ge_of_tendsto' h1 fun n => (invR_lt hx (lt_add_of_pos_right _ (hh_pos n))).le

theorem next_eq {x : ℝ≥0 → ℝ≥0} (hx : Path x) {t : ℝ≥0} (ht : t ∉ closure (range x) ∨ t = 0) :
    next (closure (range x)) t = x (invR x t) := by
  set L := invR x t with hL
  have hmem : x L ∈ closure (range x) ∩ Ici t := ⟨subset_closure ⟨L, rfl⟩, le_at_invR hx t⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro y ⟨hy, hty⟩
  rcases ht with ht | ht
  · by_contra hcon
    have hlt : y < x L := not_le.1 hcon
    have h1 : y ∈ closure (Iio (x L) ∩ range x) := isOpen_Iio.inter_closure ⟨hlt, hy⟩
    have h2 : closure (Iio (x L) ∩ range x) ⊆ Iic t := by
      refine closure_minimal ?_ isClosed_Iic
      rintro _ ⟨hz, v, rfl⟩
      exact le_of_lt_invR (hx.mono.lt_iff_lt.1 hz)
    have : y = t := le_antisymm (h2 h1) hty
    exact ht (this ▸ hy)
  · have : L = 0 := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun v hv => ?_) zero_le
      rw [hL, ht]
      refine csInf_le (OrderBot.bddBelow _) ?_
      show (0 : ℝ≥0) < x v
      have := hx.mono hv
      rwa [hx.zero] at this
    rw [this, hx.zero]
    exact zero_le

theorem shift_eq {x : ℝ≥0 → ℝ≥0} (hx : Path x) (L : ℝ≥0) :
    shiftSet (closure (range x)) (x L) = closure (range fun u => x (L + u) - x L) := by
  set s := x L with hs
  have hle : ∀ u, s ≤ x (L + u) := fun u => hx.mono.monotone le_self_add
  have h1 : closure (range x) ∩ Ici s = closure (range fun u => x (L + u)) := by
    refine le_antisymm ?_ (closure_minimal ?_ (isClosed_closure.inter isClosed_Ici))
    · rintro y ⟨hy, hsy⟩
      rcases (mem_Ici.1 hsy).lt_or_eq with h | h
      · have h2 : y ∈ closure (Ioi s ∩ range x) := isOpen_Ioi.inter_closure ⟨h, hy⟩
        refine closure_mono ?_ h2
        rintro _ ⟨hz, v, rfl⟩
        have hLv : L ≤ v := (hx.mono.lt_iff_lt.1 hz).le
        exact ⟨v - L, by simp only [add_tsub_cancel_of_le hLv]⟩
      · refine subset_closure ⟨0, ?_⟩
        simp only [add_zero, ← hs, h]
    · rintro _ ⟨u, rfl⟩
      exact ⟨subset_closure ⟨_, rfl⟩, hle u⟩
  have hiso : Isometry fun y : ℝ≥0 => s + y := by
    refine Isometry.of_dist_eq fun a b => ?_
    simp only [NNReal.dist_eq, NNReal.coe_add, add_sub_add_left_eq_sub]
  have h2 : (range fun u => x (L + u)) = (fun y => s + y) '' range fun u => x (L + u) - s := by
    rw [← range_comp]
    congr 1
    funext u
    exact (add_tsub_cancel_of_le (hle u)).symm
  have h3 : shiftSet (closure (range x)) s = (fun y => s + y) ⁻¹' (closure (range x) ∩ Ici s) := by
    ext y
    show s + y ∈ closure (range x) ↔ s + y ∈ closure (range x) ∧ s ≤ s + y
    exact ⟨fun h => ⟨h, le_self_add⟩, fun h => h.1⟩
  rw [h3, h1, h2, hiso.isClosedEmbedding.closure_image_eq, hiso.injective.preimage_image]

/-! ## A measurable version of the passage time -/

def Lm (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (⨅ p : ℕ × ℕ, if t < T (dd p) ω then (dd p : ℝ≥0∞) else ⊤).toNNReal

theorem meas_Lm (h : Sub β P T) (t : ℝ≥0) : Measurable (Lm T t) := by
  refine Measurable.ennreal_toNNReal (Measurable.iInf fun p => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const (h.meas _)) measurable_const measurable_const

theorem Lm_eq {ω : Ω} (hx : Path fun v => T v ω) (t : ℝ≥0) : Lm T t ω = invR (fun v => T v ω) t := by
  set L := invR (fun v => T v ω) t with hL
  have : (⨅ p : ℕ × ℕ, if t < T (dd p) ω then (dd p : ℝ≥0∞) else ⊤) = (L : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_iInf fun p => ?_)
    · have hlim : Tendsto (fun n => (up n L : ℝ≥0∞)) atTop (𝓝 (L : ℝ≥0∞)) :=
        ENNReal.tendsto_coe.2 (tendsto_of_between (fun n => (lt_up n L).le) (fun n => up_le n L))
      refine ge_of_tendsto' hlim fun n => ?_
      have h1 : t < T (up n L) ω := invR_lt hx (lt_up n L)
      rw [up_eq] at h1 ⊢
      exact iInf_le_of_le (⌊L * 2 ^ n⌋₊ + 1, n) (by rw [if_pos h1])
    · split_ifs with hp
      · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hp)
      · exact le_top
  rw [Lm, this, ENNReal.toNNReal_coe]

/-- A process at a measurable dyadic time is measurable. -/
theorem meas_at (h : Sub β P T) {K : Ω → ℕ} (hK : Measurable K) (f : ℕ → ℝ≥0) :
    Measurable fun ω => T (f (K ω)) ω := by
  have h1 : Measurable fun p : ℕ × Ω => T (f p.1) p.2 :=
    measurable_from_prod_countable_right fun k => show Measurable (T (f k)) from h.meas _
  exact h1.comp (hK.prodMk measurable_id)

def fl (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℕ := ⌊Lm T t ω * 2 ^ n⌋₊

theorem meas_fl (h : Sub β P T) (t : ℝ≥0) (n : ℕ) : Measurable (fl T t n) :=
  Nat.measurable_floor.comp ((meas_Lm h t).mul_const _)

theorem next_thm (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) (t : ℝ≥0) :
    AEMeasurable (fun ω => next (closure (range fun v => T v ω)) t) P ∧
    ∀ᵐ ω ∂P, next (closure (range fun v => T v ω)) t = T (invR (fun v => T v ω) t) ω ∧
      shiftSet (closure (range fun v => T v ω)) (T (invR (fun v => T v ω) t) ω) =
        closure (range fun u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω) := by
  have hnm : ∀ᵐ ω ∂P, t ∉ closure (range fun v => T v ω) ∨ t = 0 := by
    rcases eq_or_ne t 0 with ht | ht
    · exact ae_of_all _ fun _ => Or.inr ht
    · filter_upwards [notMem h hβ (pos_iff_ne_zero.2 ht)] with ω hω
      exact Or.inl hω
  have key : ∀ᵐ ω ∂P, next (closure (range fun v => T v ω)) t = T (invR (fun v => T v ω) t) ω ∧
      shiftSet (closure (range fun v => T v ω)) (T (invR (fun v => T v ω) t) ω) =
        closure (range fun u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω) := by
    filter_upwards [ae_path h, hnm] with ω hω h2
    exact ⟨next_eq hω h2, shift_eq hω _⟩
  refine ⟨?_, key⟩
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω => T (((fl T t n ω : ℝ≥0) + 1) * hh n) ω)
    (fun n => (meas_at h (meas_fl h t n) fun k => ((k : ℝ≥0) + 1) * hh n).aemeasurable) ?_
  filter_upwards [ae_path h, key] with ω hω hk
  rw [hk.1, ← Lm_eq hω t]
  exact hω.tendsto (u := fun n => up n (Lm T t ω)) (fun n => (lt_up n _).le)
    (tendsto_of_between (fun n => (lt_up n _).le) (fun n => up_le n _))

end MoT.Pf.S02_B3b
