import IGBlueprint.Lib.N48_3FinClf
import IGBlueprint.Lib.N48_3FinCur

/-!
# Node 44.2, step `EdgeStep`: a clock which is read from the order of the visits

`rs g s`: the greatest value of `g` up to the time `s`. `kc a y`: a strictly increasing clock of the curve `a`, built from greatest values of functions
of the position (the modulus, and the closeness to each seed `y j`). At the visit of a seed it is a function of the set of the seeds which are visited
before (`Vst.kc_eq`). `hq a y`: the curve before the pole in this clock.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-! ### Running greatest values -/

/-- The greatest value up to `s`. -/
def rs (g : ℝ → ℝ) (s : ℝ) : ℝ := sSup (g '' Icc 0 s)

section
variable {g : ℝ → ℝ} (hg : ContinuousOn g (Ico 0 1))
include hg

theorem rs_bdd {s : ℝ} (hs : s < 1) : BddAbove (g '' Icc 0 s) :=
  (isCompact_Icc.image_of_continuousOn (hg.mono fun _ hu => ⟨hu.1, hu.2.trans_lt hs⟩)).bddAbove

theorem le_rs {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s < 1) : g u ≤ rs g s := le_csSup (rs_bdd hg hs) ⟨u, ⟨hu, hus⟩, rfl⟩

theorem rs_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) : rs g s ≤ rs g t :=
  csSup_le_csSup (rs_bdd hg ht) ⟨_, s, ⟨hs, le_rfl⟩, rfl⟩ (image_mono (Icc_subset_Icc_right hst))

theorem rs_cont : ContinuousOn (rs g) (Ico 0 1) := by
  intro v hv
  obtain ⟨V, h1, h2⟩ := exists_between hv.2
  have hV : 0 ≤ V := hv.1.trans h1.le
  set G := IccExtend hV (domRestrict (Icc 0 V) g) with hGd
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 (hg.mono fun _ hu => ⟨hu.1, hu.2.trans_lt h2⟩)).Icc_extend'
  have hGe : ∀ u ∈ Icc 0 V, G u = g u := fun u hu => IccExtend_of_mem hV _ hu
  have h3 := (isCompact_Icc (a := (0:ℝ)) (b := 1)).continuous_sSup (f := fun u q => G (u * q)) (hG.comp (continuous_fst.mul continuous_snd))
  have h4 : ∀ u ∈ Icc (0:ℝ) V, rs g u = sSup ((fun q => G (u * q)) '' Icc 0 1) := by
    intro u hu
    unfold rs
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hu.1.eq_or_lt with h0 | h0
      · refine ⟨0, by simp, ?_⟩
        have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
        simp only [mul_zero, this]
        exact hGe 0 ⟨le_rfl, hV⟩
      · refine ⟨s / u, ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hs.2⟩, ?_⟩
        simp only [mul_div_cancel₀ s h0.ne']
        exact hGe s ⟨hs.1, hs.2.trans hu.2⟩
    · rintro ⟨q, hq, rfl⟩
      have h5 : u * q ≤ u := mul_le_of_le_one_right hu.1 hq.2
      exact ⟨u * q, ⟨mul_nonneg hu.1 hq.1, h5⟩, (hGe _ ⟨mul_nonneg hu.1 hq.1, h5.trans hu.2⟩).symm⟩
  refine (h3.continuousAt.continuousWithinAt (s := Ico 0 1)).congr_of_eventuallyEq ?_ (h4 v ⟨hv.1, h1.le⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with u hu hu' using h4 u ⟨hu.1, le_of_lt hu'⟩

end

theorem rs_zero (g : ℝ → ℝ) : rs g 0 = g 0 := by unfold rs; rw [Icc_self, image_singleton, csSup_singleton]

theorem rs_le {g : ℝ → ℝ} {s C : ℝ} (hs : 0 ≤ s) (h : ∀ u ∈ Icc 0 s, g u ≤ C) : rs g s ≤ C :=
  csSup_le ⟨_, 0, ⟨le_rfl, hs⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

/-- The greatest value is attained. -/
theorem rs_att {g : ℝ → ℝ} (hg : ContinuousOn g (Ico 0 1)) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : ∃ u ∈ Icc 0 s, rs g s = g u := by
  obtain ⟨u, hu, h1⟩ := isCompact_Icc.exists_isMaxOn ⟨(0:ℝ), le_rfl, hs.1⟩ (hg.mono fun _ hu => ⟨hu.1, hu.2.trans_lt hs.2⟩)
  exact ⟨u, hu, le_antisymm (rs_le hs.1 fun v hv => h1 hv) (le_rs hg hu.1 hu.2 hs.2)⟩

/-! ### The closeness to a seed -/

/-- One at `w`, zero at the origin and less than one off `w`. -/
def nearTo (w p : ℂ) : ℝ := max 0 (1 - ‖p - w‖ / ‖w‖)

theorem nearTo_cont (w : ℂ) : Continuous (nearTo w) := by unfold nearTo; fun_prop

theorem nearTo_nonneg (w p : ℂ) : 0 ≤ nearTo w p := le_max_left _ _

theorem nearTo_le (w p : ℂ) : nearTo w p ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))

theorem nearTo_self (w : ℂ) : nearTo w w = 1 := by unfold nearTo; simp

theorem nearTo_zero {w : ℂ} (hw : w ≠ 0) : nearTo w 0 = 0 := by
  unfold nearTo
  rw [zero_sub, norm_neg, div_self (norm_ne_zero_iff.2 hw), sub_self, max_self]

theorem nearTo_lt {w p : ℂ} (hw : w ≠ 0) (h : p ≠ w) : nearTo w p < 1 := by
  refine max_lt zero_lt_one (sub_lt_self _ (div_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) (norm_pos_iff.2 hw)))

/-! ### The clock -/

/-- The position. -/
def pos (a : Curve) (s : ℝ) : ℂ := value (a.run s)

/-- The clock. -/
def kc (a : Curve) (y : ℕ → ℂ) (s : ℝ) : ℝ := rs (fun u => ‖pos a u‖) s + ∑' j, (1/2 : ℝ)^j * rs (fun u => nearTo (y j) (pos a u)) s

/-- The curve `a` visits the seeds `y j`, `j ∈ J`, at the times `t j`. -/
structure Vst (a : Curve) (J : Set ℕ) (y : ℕ → ℂ) (t : ℕ → ℝ) : Prop where
  cv : N48_3Fin.Cv a
  up : ∀ j, y j ∈ QuantumZipper.H
  mem : ∀ j ∈ J, t j ∈ Ico (0:ℝ) 1
  run : ∀ j ∈ J, a.run (t j) = pt (y j)
  first : ∀ j ∈ J, ∀ s ∈ Ico 0 (t j), a.run s ≠ pt (y j)
  dense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ j ∈ J, t j ∈ Ioo u v

section
variable {a : Curve} {J : Set ℕ} {y : ℕ → ℂ} {t : ℕ → ℝ} (h : Vst a J y t)
include h

theorem Vst.ne (j : ℕ) : y j ≠ 0 := fun h1 => by
  have h2 : 0 < (y j).im := h.up j
  rw [h1] at h2
  simp at h2

theorem Vst.posc : ContinuousOn (pos a) (Ico 0 1) := h.cv.contg

theorem Vst.pos_zero : pos a 0 = 0 := by unfold pos; rw [h.cv.zero_run]; rfl

theorem Vst.pos_at {j : ℕ} (hj : j ∈ J) : pos a (t j) = y j := by unfold pos; rw [h.run j hj]; rfl

theorem Vst.nc : ContinuousOn (fun u => ‖pos a u‖) (Ico 0 1) := h.posc.norm

theorem Vst.qc (j : ℕ) : ContinuousOn (fun u => nearTo (y j) (pos a u)) (Ico 0 1) := (nearTo_cont _).comp_continuousOn h.posc

omit h in
theorem q_nonneg (a : Curve) (y : ℕ → ℂ) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn (fun u => nearTo (y j) (pos a u)) (Ico 0 1)) (hs1 : s < 1) :
    0 ≤ rs (fun u => nearTo (y j) (pos a u)) s :=
  (nearTo_nonneg _ _).trans (le_rs (g := fun u => nearTo (y j) (pos a u)) hc hs le_rfl hs1)

omit h in
theorem q_le (a : Curve) (y : ℕ → ℂ) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : rs (fun u => nearTo (y j) (pos a u)) s ≤ 1 := rs_le hs fun _ _ => nearTo_le _ _

theorem Vst.bound (j : ℕ) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : ‖(1/2 : ℝ)^j * rs (fun u => nearTo (y j) (pos a u)) s‖ ≤ (1/2 : ℝ)^j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (q_nonneg a y j hs.1 (h.qc j) hs.2))]
  exact mul_le_of_le_one_right (by positivity) (q_le a y j hs.1)

theorem Vst.summ {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : Summable fun j => (1/2 : ℝ)^j * rs (fun u => nearTo (y j) (pos a u)) s :=
  Summable.of_norm_bounded summable_geometric_two fun j => h.bound j hs

theorem Vst.kc_cont : ContinuousOn (kc a y) (Ico 0 1) :=
  (rs_cont h.nc).add (continuousOn_tsum (fun j => continuousOn_const.mul (rs_cont (h.qc j))) summable_geometric_two fun j _ hs => h.bound j hs)

theorem Vst.kc_strict : StrictMonoOn (kc a y) (Ico 0 1) := by
  intro u hu v hv huv
  obtain ⟨j, hj, h1⟩ := h.dense u v hu.1 huv hv.2.le
  refine add_lt_add_of_le_of_lt (rs_mono h.nc hu.1 huv.le hv.2) ?_
  refine Summable.tsum_lt_tsum (i := j) (fun k => ?_) ?_ (h.summ hu) (h.summ hv)
  · exact mul_le_mul_of_nonneg_left (rs_mono (h.qc k) hu.1 huv.le hv.2) (by positivity)
  · refine mul_lt_mul_of_pos_left ?_ (by positivity)
    obtain ⟨w, hw, e⟩ := rs_att (h.qc j) hu
    have h2 : (1:ℝ) ≤ rs (fun u => nearTo (y j) (pos a u)) v := by
      have := le_rs (h.qc j) (h.mem j hj).1 h1.2.le hv.2
      rwa [h.pos_at hj, nearTo_self] at this
    rw [e]
    refine lt_of_lt_of_le (nearTo_lt (h.ne j) fun h3 => ?_) h2
    refine h.first j hj w ⟨hw.1, hw.2.trans_lt h1.1⟩ ?_
    rw [← h.cv.pt_run ⟨hw.1, hw.2.trans_lt hu.2⟩]
    exact congrArg pt h3

theorem Vst.kc_zero : kc a y 0 = 0 := by
  unfold kc
  rw [rs_zero, h.pos_zero, norm_zero, zero_add]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rw [rs_zero, h.pos_zero, nearTo_zero (h.ne j), mul_zero]

theorem Vst.kc_far {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ‖pos a v‖ ≤ kc a y v :=
  (le_rs h.nc hv.1 le_rfl hv.2).trans (le_add_of_nonneg_right (tsum_nonneg fun j => mul_nonneg (by positivity) (q_nonneg a y j hv.1 (h.qc j) hv.2)))

end

/-! ### The half path -/

/-- The inverse of the clock. -/
def tq (a : Curve) (y : ℕ → ℂ) (r : ℝ≥0) : ℝ := Function.invFunOn (kc a y) (Ico 0 1) r

/-- The curve before the pole in the clock. -/
def hq (a : Curve) (y : ℕ → ℂ) : HalfPath := ⟨fun r => pos a (tq a y r)⟩

section
variable {a : Curve} {J : Set ℕ} {y : ℕ → ℂ} {t : ℕ → ℝ} (h : Vst a J y t)
include h

theorem Vst.surj (r : ℝ≥0) : ∃ v ∈ Ico (0:ℝ) 1, kc a y v = r := by
  obtain ⟨δ, h1, h2, h3⟩ := h.cv.far r
  have h4 := (h3 δ ⟨le_rfl, h1⟩).trans_le (h.kc_far ⟨h2, h1⟩)
  obtain ⟨v, h7, h8⟩ := intermediate_value_Icc h2 (h.kc_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt h1⟩) (show (r:ℝ) ∈ Icc _ _ from
    ⟨by rw [h.kc_zero]; exact r.2, h4.le⟩)
  exact ⟨v, ⟨h7.1, h7.2.trans_lt h1⟩, h8⟩

theorem Vst.tq_mem (r : ℝ≥0) : tq a y r ∈ Ico (0:ℝ) 1 := Function.invFunOn_mem (h.surj r)

theorem Vst.tq_eq (r : ℝ≥0) : kc a y (tq a y r) = r := Function.invFunOn_eq (h.surj r)

theorem Vst.tq_kc {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) {r : ℝ≥0} (hr : kc a y v = r) : tq a y r = v :=
  h.kc_strict.injOn (h.tq_mem r) hv ((h.tq_eq r).trans hr.symm)

theorem Vst.tq_mono : StrictMono (tq a y) := fun r s hrs => by
  refine (h.kc_strict.lt_iff_lt (h.tq_mem r) (h.tq_mem s)).1 ?_
  rw [h.tq_eq, h.tq_eq]; exact_mod_cast hrs

theorem Vst.kc_nonneg {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : 0 ≤ kc a y v := (norm_nonneg _).trans (h.kc_far hv)

theorem Vst.tq_range : range (tq a y) = Ico 0 1 := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨r, rfl⟩; exact h.tq_mem r
  · exact ⟨⟨_, h.kc_nonneg hv⟩, h.tq_kc hv rfl⟩

theorem Vst.tq_cont : Continuous (tq a y) := by
  have h1 : Monotone fun r => (⟨tq a y r, h.tq_mem r⟩ : Ico (0:ℝ) 1) := fun s t hst => h.tq_mono.monotone hst
  have h2 : Function.Surjective fun r => (⟨tq a y r, h.tq_mem r⟩ : Ico (0:ℝ) 1) := fun v => by
    obtain ⟨t, ht⟩ : (v:ℝ) ∈ range (tq a y) := by rw [h.tq_range]; exact v.2
    exact ⟨t, Subtype.ext ht⟩
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- **The curve in this clock.** -/
theorem Vst.follows : N48_3Fin.Follows a (hq a y) (tq a y) := by
  have h0 : tq a y 0 = 0 := h.tq_kc ⟨le_rfl, zero_lt_one⟩ (by rw [h.kc_zero]; rfl)
  have hr : ∀ r, a.run (tq a y r) = pt ((hq a y).η r) := fun r => (h.cv.pt_run (h.tq_mem r)).symm
  refine ⟨⟨?_, ?_, fun r => ?_, ?_, ?_⟩, h.tq_mono, h.tq_cont, h0, h.tq_range, hr⟩
  · exact h.posc.comp_continuous h.tq_cont h.tq_mem
  · show pos a (tq a y 0) = 0
    rw [h0, h.pos_zero]
  · have h1 : pt ((hq a y).η r) ∈ closure half := h.cv.sub ⟨tq a y r, ⟨(h.tq_mem r).1, (h.tq_mem r).2.le⟩, hr r⟩
    exact N1_1.mem_closure_half h1
  · have h1 : Tendsto (tq a y) atTop (𝓝[I] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun r => ⟨(h.tq_mem r).1, (h.tq_mem r).2.le⟩⟩
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => .of_forall fun r => (h.tq_mem r).2.trans hx⟩
      obtain ⟨z, h1, h2⟩ := exists_between (max_lt hx zero_lt_one)
      have h3 : z ∈ range (tq a y) := by rw [h.tq_range]; exact ⟨(le_max_right _ _).trans h1.le, h2⟩
      obtain ⟨r, hr'⟩ := h3
      filter_upwards [eventually_ge_atTop r] with s hs
      exact ((le_max_left _ _).trans_lt h1).trans_le (hr' ▸ h.tq_mono.monotone hs)
    have h2 := (N1_2.continuousOn_run a 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1
    rw [show a.run 1 = IGBlueprint.pole from h.cv.finish] at h2
    exact h2.congr fun r => hr r
  · refine dense_iff_inter_open.2 fun O hO ⟨r, hr'⟩ => ?_
    obtain ⟨u, hu, h1⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds hr') ⟨r + 1, lt_add_one r⟩
    obtain ⟨j, hj, h2⟩ := h.dense _ _ (h.tq_mem r).1 (h.tq_mono hu) (h.tq_mem u).2.le
    obtain ⟨s, hs⟩ : t j ∈ range (tq a y) := by rw [h.tq_range]; exact h.mem j hj
    refine ⟨s, h1 ⟨(h.tq_mono.le_iff_le).1 (hs ▸ h2.1.le), (h.tq_mono.lt_iff_lt).1 (hs ▸ h2.2)⟩, ?_⟩
    show pos a (tq a y s) ∈ QuantumZipper.H
    rw [hs, h.pos_at hj]; exact h.up j

/-- The time of the seed `j` in the clock. -/
theorem Vst.at_seed {j : ℕ} (hj : j ∈ J) : tq a y (kc a y (t j)).toNNReal = t j ∧ (hq a y).η (kc a y (t j)).toNNReal = y j := by
  have h1 : tq a y (kc a y (t j)).toNNReal = t j := h.tq_kc (h.mem j hj) (Real.coe_toNNReal _ (h.kc_nonneg (h.mem j hj))).symm
  refine ⟨h1, ?_⟩
  show pos a (tq a y _) = y j
  rw [h1, h.pos_at hj]

theorem Vst.time_lt {i j : ℕ} (hi : i ∈ J) (hj : j ∈ J) : (kc a y (t i)).toNNReal < (kc a y (t j)).toNNReal ↔ t i < t j := by
  rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (h.kc_nonneg (h.mem i hi)), h.kc_strict.lt_iff_lt (h.mem i hi) (h.mem j hj)]

end

/-! ### The clock at a seed -/

open scoped Classical in
/-- The greatest value of `φ` at the seeds of the set `o`. -/
def mx (φ : ℂ → ℝ) (y : ℕ → ℂ) (o : Set ℕ) : ℝ := ⨆ j : ℕ, if j ∈ o then φ (y j) else 0

/-- The clock as a function of the set of the seeds before. -/
def ko (y : ℕ → ℂ) (o : Set ℕ) : ℝ := mx (fun p => ‖p‖) y o + ∑' j, (1/2 : ℝ)^j * mx (nearTo (y j)) y o

theorem measurable_mx (φ : ℂ → ℝ) (y : ℕ → ℂ) : Measurable (mx φ y) := by
  classical
  refine Measurable.iSup fun j => Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_set_iff.1 measurable_id j).setOf

theorem measurable_ko (y : ℕ → ℂ) : Measurable (ko y) := by
  refine (measurable_mx _ y).add ?_
  exact Measurable.tsum fun j => (measurable_mx _ y).const_mul _

section
variable {a : Curve} {J : Set ℕ} {y : ℕ → ℂ} {t : ℕ → ℝ} (h : Vst a J y t)
include h

/-- A greatest value up to the visit of a seed is taken at the seeds before. -/
theorem Vst.rs_eq {φ : ℂ → ℝ} (hφ : Continuous φ) (h0 : ∀ p, 0 ≤ φ p) {i : ℕ} (hi : i ∈ J) :
    rs (fun u => φ (pos a u)) (t i) = mx φ y {j | j ∈ J ∧ t j < t i} := by
  classical
  have hc : ContinuousOn (fun u => φ (pos a u)) (Ico 0 1) := hφ.comp_continuousOn h.posc
  have hm := h.mem i hi
  obtain ⟨o, ho⟩ : ∃ o, o = {j | j ∈ J ∧ t j < t i} := ⟨_, rfl⟩
  have ho' : ∀ j, j ∈ o ↔ j ∈ J ∧ t j < t i := fun j => by rw [ho]; rfl
  rw [← ho]
  have hval : ∀ j, (if j ∈ o then φ (y j) else 0) ≤ rs (fun u => φ (pos a u)) (t i) := fun j => by
    split_ifs with hj
    · rw [ho'] at hj
      have := le_rs hc (h.mem j hj.1).1 hj.2.le hm.2
      rwa [h.pos_at hj.1] at this
    · exact (h0 _).trans (le_rs hc le_rfl hm.1 hm.2)
  have hb : BddAbove (range fun j => if j ∈ o then φ (y j) else 0) :=
    ⟨_, by rintro _ ⟨j, rfl⟩; exact hval j⟩
  refine le_antisymm ?_ (ciSup_le hval)
  refine rs_le hm.1 fun s hs => ?_
  by_contra hn
  push Not at hn
  have h2 : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans_lt hm.2⟩
  have hpos : 0 < t i := lt_of_le_of_ne hm.1 fun e => h.ne i (by rw [← h.pos_at hi, ← e, h.pos_zero])
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hc s h2).eventually (lt_mem_nhds hn))
  obtain ⟨j, hj, h4⟩ := h.dense (max 0 (s - ε)) (min (t i) (s + ε)) (le_max_left _ _)
    (max_lt (lt_min hpos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))) ((min_le_left _ _).trans hm.2.le)
  have h5 : t j < t i := h4.2.trans_le (min_le_left _ _)
  have h6 : mx φ y o < φ (pos a (t j)) := h3 ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right 0 (s - ε)).trans_lt h4.1]
    · linarith [h4.2.trans_le (min_le_right (t i) (s + ε))], h.mem j hj⟩
  rw [h.pos_at hj] at h6
  refine absurd (le_ciSup hb j) (not_le.2 ?_)
  rw [ite_eq_left ((ho' j).2 ⟨hj, h5⟩)]
  exact h6

/-- **The clock at the visit of a seed is a function of the set of the seeds before.** -/
theorem Vst.kc_eq {i : ℕ} (hi : i ∈ J) : kc a y (t i) = ko y {j | j ∈ J ∧ t j < t i} := by
  unfold kc ko
  rw [h.rs_eq (φ := fun p => ‖p‖) continuous_norm (fun _ => norm_nonneg _) hi]
  congr 1
  refine tsum_congr fun j => ?_
  rw [h.rs_eq (nearTo_cont (y j)) (nearTo_nonneg _) hi]

/-- **The path before a seed is the limit of the seeds visited in short intervals.** -/
theorem Vst.path_lim {r : ℝ≥0} {k : ℕ → ℕ}
    (hk : ∀ n, k n ∈ J ∧ r < (kc a y (t (k n))).toNNReal ∧ ((kc a y (t (k n))).toNNReal : ℝ) < r + 1 / ((n:ℝ) + 1)) :
    Tendsto (fun n => y (k n)) atTop (𝓝 ((hq a y).η r)) := by
  have h1 : Tendsto (fun n => (kc a y (t (k n))).toNNReal) atTop (𝓝 r) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (NNReal.coe_lt_coe.2 (hk n).2.1).le) fun n => (hk n).2.2.le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ((h.follows.valid.1.tendsto r).comp h1).congr fun n => (h.at_seed (hk n).1).2

/-- There are such seeds. -/
theorem Vst.path_ex {i : ℕ} (hi : i ∈ J) {r : ℝ≥0} (hr : r < (kc a y (t i)).toNNReal) (n : ℕ) :
    ∃ j ∈ J, t j < t i ∧ r < (kc a y (t j)).toNNReal ∧ ((kc a y (t j)).toNNReal : ℝ) < r + 1 / ((n:ℝ) + 1) := by
  have hn : 0 < 1 / ((n:ℝ) + 1) := by positivity
  set v : ℝ≥0 := min (kc a y (t i)).toNNReal (r + ⟨1 / ((n:ℝ) + 1), hn.le⟩) with hv
  have h1 : r < v := lt_min hr (lt_add_of_pos_right _ (NNReal.coe_pos.1 hn))
  obtain ⟨j, hj, h2⟩ := h.dense _ _ (h.tq_mem r).1 (h.tq_mono h1) (h.tq_mem v).2.le
  have e := (h.at_seed hj).1
  have h3 : r < (kc a y (t j)).toNNReal := h.tq_mono.lt_iff_lt.1 (by rw [e]; exact h2.1)
  have h4 : (kc a y (t j)).toNNReal < v := h.tq_mono.lt_iff_lt.1 (by rw [e]; exact h2.2)
  refine ⟨j, hj, (h.time_lt hj hi).1 (h4.trans_le (min_le_left _ _)), h3, ?_⟩
  exact NNReal.coe_lt_coe.2 (h4.trans_le (min_le_right _ _))

end

end IGBlueprint.Lib.N44_2Fin
