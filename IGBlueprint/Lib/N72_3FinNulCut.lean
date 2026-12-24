import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N20_1T

/-!
# Node 72.3, `NullStep`: split points of a path

`Spl η T z`: the path `η` is at `z` at exactly one time `s` of `[0, T]`, `s < τ < T`, and near `s` the path before `s` and the path after
`s` do not meet. `Cut` is the same with rational times (`cut_iff`), so it is measurable (`measurableSet_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib

/-- A rational time. -/
def rn (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem rn_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ, a < rn q ∧ rn q < b := by
  obtain ⟨q, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  exact ⟨q, h1, h2⟩

/-- **A split point**, with real times. -/
def Spl (η : ℝ≥0 → ℂ) (T : ℝ≥0) (z : ℂ) : Prop := ∃ q s τ : ℝ≥0, q < s ∧ s < τ ∧ τ < T ∧ η s = z ∧ (∀ u ≤ T, η u = z → u = s) ∧
  ∀ u ∈ Ico q s, ∀ v ∈ Ioc s τ, η u ≠ η v

/-- The conditions on one rational window. -/
def Win (η : ℝ≥0 → ℂ) (T : ℝ≥0) (z : ℂ) (q τ a b : ℝ≥0) (n m : ℕ) (u v : ℝ≥0) : Prop :=
  (u ≤ a → 1 / ((m : ℝ) + 1) ≤ ‖η u - z‖) ∧ (b ≤ v → v ≤ T → 1 / ((m : ℝ) + 1) ≤ ‖η v - z‖) ∧
  (q ≤ u → u ≤ a → b ≤ v → v ≤ τ → 1 / ((m : ℝ) + 1) ≤ ‖η u - η v‖) ∧ (a ≤ u → u ≤ b → ‖η u - z‖ ≤ 1 / ((n : ℝ) + 1))

/-- **A split point**, with rational times. -/
def Cut (η : ℝ≥0 → ℂ) (T : ℝ≥0) (z : ℂ) : Prop := ∃ q τ : ℚ, rn q < rn τ ∧ rn τ < T ∧ ∀ n : ℕ, ∃ a b : ℚ, ∃ m : ℕ,
  (rn q < rn a ∧ rn a < rn b ∧ rn b < rn τ ∧ (rn b : ℝ) ≤ rn a + 1 / ((n : ℝ) + 1)) ∧ ∀ u v : ℚ, Win η T z (rn q) (rn τ) (rn a) (rn b) n m (rn u) (rn v)

/-- A closed condition on rational times holds on the interval. -/
theorem icc_of_rat {P : ℝ≥0 → Prop} (hP : IsClosed {u | P u}) {a b : ℝ≥0} (hab : a < b) (h : ∀ u : ℚ, a ≤ rn u → rn u ≤ b → P (rn u)) :
    ∀ u ∈ Icc a b, P u := by
  have h1 : Ioo a b ⊆ closure {u | u ∈ Icc a b ∧ P u} := by
    intro u hu
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨c, d, hcd, hN'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨a, hu.1⟩ ⟨b, hu.2⟩).1 hN
    obtain ⟨r, h1, h2⟩ := rn_btwn (show max a c < min b d from max_lt (lt_min hab (hu.1.trans hcd.2)) (lt_min (hcd.1.trans hu.2) (hcd.1.trans hcd.2)))
    have h3 := le_max_left a c
    have h4 := le_max_right a c
    have h5 := min_le_left b d
    have h6 := min_le_right b d
    exact ⟨rn r, hN' ⟨h4.trans_lt h1, h2.trans_le h6⟩, ⟨(h3.trans_lt h1).le, (h2.trans_le h5).le⟩, h r (h3.trans_lt h1).le (h2.trans_le h5).le⟩
  have h2 : closure {u | u ∈ Icc a b ∧ P u} ⊆ {u | P u} := closure_minimal (fun u hu => hu.2) hP
  have h3 : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  intro u hu
  rw [← h3] at hu
  exact h2 (closure_minimal h1 isClosed_closure hu)

theorem closed_far {f : ℝ≥0 → ℂ} (hf : Continuous f) (z : ℂ) (c : ℝ) : IsClosed {u | c ≤ ‖f u - z‖} :=
  isClosed_le continuous_const (hf.sub continuous_const).norm

theorem spl_of_cut {η : ℝ≥0 → ℂ} (hη : Continuous η) {T : ℝ≥0} {z : ℂ} (h : Cut η T z) : Spl η T z := by
  obtain ⟨q, τ, hqτ, hτT, h⟩ := h
  choose a b m h1 h2 using h
  have p0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have f1 : ∀ n, ∀ u ≤ rn (a n), 1 / ((m n : ℝ) + 1) ≤ ‖η u - z‖ := fun n u hu =>
    icc_of_rat (P := fun u => 1 / ((m n : ℝ) + 1) ≤ ‖η u - z‖) (closed_far hη z _) (a := 0) (zero_le.trans_lt (h1 n).1)
      (fun u _ hu => (h2 n u 0).1 hu) u ⟨zero_le, hu⟩
  have f2 : ∀ n, ∀ v ∈ Icc (rn (b n)) T, 1 / ((m n : ℝ) + 1) ≤ ‖η v - z‖ := fun n =>
    icc_of_rat (P := fun u => 1 / ((m n : ℝ) + 1) ≤ ‖η u - z‖) (closed_far hη z _) ((h1 n).2.2.1.trans hτT) (fun v hv hv' => (h2 n 0 v).2.1 hv hv')
  have f3 : ∀ n, ∀ u ∈ Icc (rn q) (rn (a n)), ∀ v ∈ Icc (rn (b n)) (rn τ), 1 / ((m n : ℝ) + 1) ≤ ‖η u - η v‖ := fun n u hu =>
    icc_of_rat (P := fun v => 1 / ((m n : ℝ) + 1) ≤ ‖η u - η v‖) (isClosed_le continuous_const (continuous_const.sub hη).norm) (h1 n).2.2.1
      fun v hv hv' => icc_of_rat (P := fun u => 1 / ((m n : ℝ) + 1) ≤ ‖η u - η (rn v)‖) (closed_far hη _ _) (h1 n).1
        (fun u hu hu' => (h2 n u v).2.2.1 hu hu' hv hv') u hu
  have f4 : ∀ n, ∀ u ∈ Icc (rn (a n)) (rn (b n)), ‖η u - z‖ ≤ 1 / ((n : ℝ) + 1) := fun n =>
    icc_of_rat (P := fun u => ‖η u - z‖ ≤ 1 / ((n : ℝ) + 1)) (isClosed_le (hη.sub continuous_const).norm continuous_const) (h1 n).2.1
      fun u hu hu' => (h2 n u 0).2.2.2 hu hu'
  obtain ⟨s, hs, φ, hφ, hl⟩ := (isCompact_Icc (a := rn q) (b := rn τ)).tendsto_subseq (x := fun n => rn (a n))
    fun n => ⟨(h1 n).1.le, ((h1 n).2.1.trans (h1 n).2.2.1).le⟩
  have hsz : η s = z := by
    have h3 : Tendsto (fun n => ‖η (rn (a (φ n))) - z‖) atTop (𝓝 ‖η s - z‖) := ((hη.tendsto s).comp hl).sub_const z |>.norm
    have h4 : Tendsto (fun n => ‖η (rn (a (φ n))) - z‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => f4 _ _ ⟨le_rfl, (h1 _).2.1.le⟩)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h3 h4))
  have key : ∀ n, ∀ u ≤ T, η u = z → rn (a n) < u ∧ u < rn (b n) := fun n u hu hz => by
    constructor
    · by_contra! h
      have := f1 n u h
      rw [hz, sub_self, norm_zero] at this
      linarith [p0 (m n)]
    · by_contra! h
      have := f2 n u ⟨h, hu⟩
      rw [hz, sub_self, norm_zero] at this
      linarith [p0 (m n)]
  have hk := fun n => key n s (hs.2.trans hτT.le) hsz
  refine ⟨rn q, s, rn τ, (h1 0).1.trans (hk 0).1, (hk 0).2.trans (h1 0).2.2.1, hτT, hsz, fun u hu hz => ?_, fun u hu v hv => ?_⟩
  · by_contra hne
    have h3 : 0 < |(u : ℝ) - s| := abs_pos.2 (sub_ne_zero.2 fun e => hne (NNReal.coe_injective e))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
    have h4 := key n u hu hz
    have h5 := hk n
    have h6 := (h1 n).2.2.2
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h4 h5
    refine absurd hn (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
  · have h3 : (0 : ℝ) < min ((s : ℝ) - u) (v - s) := lt_min (sub_pos.2 hu.2) (sub_pos.2 hv.1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
    have h4 := hn.trans_le (min_le_left _ _)
    have h4' := hn.trans_le (min_le_right _ _)
    have h5 := hk n
    have h6 := (h1 n).2.2.2
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h5
    have h7 := f3 n u ⟨hu.1, NNReal.coe_le_coe.1 (by linarith)⟩ v ⟨NNReal.coe_le_coe.1 (by linarith), hv.2⟩
    intro e
    rw [e, sub_self, norm_zero] at h7
    linarith [p0 (m n)]

/-- A positive continuous function on a compact set is bounded below. -/
theorem low_nat {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (h : ∀ x ∈ K, 0 < f x) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x ∈ K, 1 / ((m : ℝ) + 1) ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hf
  obtain ⟨m₀, h1⟩ := exists_nat_one_div_lt (h x hx)
  refine ⟨m₀, fun m hm' y hy => ((one_div_le_one_div_of_le (by positivity) ?_).trans h1.le).trans (hm hy)⟩
  have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm'
  linarith

theorem cut_of_spl {η : ℝ≥0 → ℂ} (hη : Continuous η) {T : ℝ≥0} {z : ℂ} (h : Spl η T z) : Cut η T z := by
  obtain ⟨q₀, s, τ₀, h1, h2, h3, hz, hu, hd⟩ := h
  obtain ⟨q, hq1, hq2⟩ := rn_btwn h1
  obtain ⟨τ, hτ1, hτ2⟩ := rn_btwn h2
  refine ⟨q, τ, hq2.trans hτ1, hτ2.trans h3, fun n => ?_⟩
  have p0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hη.continuousAt (x := s)) _ p0
  set e : ℝ≥0 := (min δ (1 / ((n : ℝ) + 1)) / 2).toNNReal with he
  have he0 : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ p0
  have hev : (e : ℝ) = min δ (1 / ((n : ℝ) + 1)) / 2 := Real.coe_toNNReal _ (by positivity)
  have hep : 0 < e := Real.toNNReal_pos.2 (by positivity)
  obtain ⟨a, ha1, ha2⟩ := rn_btwn (show max (rn q) (s - e) < s from max_lt hq2 (tsub_lt_self (pos_of_gt h1) hep))
  obtain ⟨b, hb1, hb2⟩ := rn_btwn (show s < min (rn τ) (s + e) from lt_min hτ1 (lt_add_of_pos_right _ hep))
  have ha3 := (le_max_left _ _).trans_lt ha1
  have ha4 : (s : ℝ) < rn a + e := by
    have := tsub_lt_iff_right (show e ≤ s + e from le_add_self) |>.1 (show s + e - e < s + e by rw [add_tsub_cancel_right]; exact lt_add_of_pos_right _ hep)
    have h5 : s < rn a + e := by
      by_contra! h5
      exact absurd ((le_max_right _ _).trans_lt ha1) (not_lt.2 (le_tsub_of_add_le_right h5))
    exact_mod_cast h5
  have hb3 := hb2.trans_le (min_le_left _ _)
  have hb4 : (rn b : ℝ) < s + e := by exact_mod_cast hb2.trans_le (min_le_right _ _)
  have g1 := min_le_left δ (1 / ((n : ℝ) + 1))
  have g2 := min_le_right δ (1 / ((n : ℝ) + 1))
  have ha2' : (rn a : ℝ) < s := by exact_mod_cast ha2
  have hb1' : (s : ℝ) < rn b := by exact_mod_cast hb1
  obtain ⟨m₁, hm₁⟩ := low_nat (isCompact_Icc (a := (0 : ℝ≥0)) (b := rn a)) (f := fun u => ‖η u - z‖) (by fun_prop) fun u hu' =>
    norm_pos_iff.2 (sub_ne_zero.2 fun e => absurd (hu u (hu'.2.trans ((ha2.trans h2).trans h3).le) e) (hu'.2.trans_lt ha2).ne)
  obtain ⟨m₂, hm₂⟩ := low_nat (isCompact_Icc (a := rn b) (b := T)) (f := fun u => ‖η u - z‖) (by fun_prop) fun u hu' =>
    norm_pos_iff.2 (sub_ne_zero.2 fun e => absurd (hu u hu'.2 e) (hb1.trans_le hu'.1).ne')
  obtain ⟨m₃, hm₃⟩ := low_nat ((isCompact_Icc (a := rn q) (b := rn a)).prod (isCompact_Icc (a := rn b) (b := rn τ)))
    (f := fun x : ℝ≥0 × ℝ≥0 => ‖η x.1 - η x.2‖) (by fun_prop) fun x hx =>
      norm_pos_iff.2 (sub_ne_zero.2 (hd x.1 ⟨hq1.le.trans hx.1.1, hx.1.2.trans_lt ha2⟩ x.2 ⟨hb1.trans_le hx.2.1, hx.2.2.trans hτ2.le⟩))
  refine ⟨a, b, max m₁ (max m₂ m₃), ⟨ha3, ha2.trans hb1, hb3, by linarith⟩, fun u v => ⟨fun h => ?_, fun h h' => ?_, fun h h' k k' => ?_, fun h h' => ?_⟩⟩
  · exact hm₁ _ (le_max_left _ _) _ ⟨zero_le, h⟩
  · exact hm₂ _ ((le_max_left _ _).trans (le_max_right _ _)) _ ⟨h, h'⟩
  · exact hm₃ _ ((le_max_right _ _).trans (le_max_right _ _)) (rn u, rn v) ⟨⟨h, h'⟩, ⟨k, k'⟩⟩
  · have h5 : dist (rn u) s < δ := by
      rw [NNReal.dist_eq, abs_lt]
      rw [← NNReal.coe_le_coe] at h h'
      constructor <;> linarith
    have h6 := hc h5
    rw [hz, dist_eq_norm] at h6
    exact h6.le

theorem cut_iff {η : ℝ≥0 → ℂ} (hη : Continuous η) {T : ℝ≥0} {z : ℂ} : Cut η T z ↔ Spl η T z := ⟨spl_of_cut hη, cut_of_spl hη⟩

theorem cut_congr {η η' : ℝ≥0 → ℂ} {T : ℝ≥0} (h : ∀ u ≤ T, η u = η' u) {z : ℂ} (hc : Cut η T z) : Cut η' T z := by
  obtain ⟨q, τ, h1, h2, h3⟩ := hc
  refine ⟨q, τ, h1, h2, fun n => ?_⟩
  obtain ⟨a, b, m, h4, h5⟩ := h3 n
  refine ⟨a, b, m, h4, fun u v => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h5 u v
  have haT : rn a ≤ T := ((h4.2.1.trans h4.2.2.1).trans h2).le
  have hbT : rn b ≤ T := (h4.2.2.1.trans h2).le
  refine ⟨fun h' => ?_, fun h' h'' => ?_, fun j1 j2 j3 j4 => ?_, fun h' h'' => ?_⟩
  · rw [← h _ (h'.trans haT)]; exact k1 h'
  · rw [← h _ h'']; exact k2 h' h''
  · rw [← h _ (j2.trans haT), ← h _ (j4.trans h2.le)]; exact k3 j1 j2 j3 j4
  · rw [← h _ (h''.trans hbT)]; exact k4 h' h''

/-- **The split points are measurable** in the path, the time and the point. -/
theorem measurableSet_cut {X : Type*} [MeasurableSpace X] {η : ℝ≥0 → X → ℂ} (hη : ∀ t, Measurable (η t)) {T : X → ℝ≥0} (hT : Measurable T)
    {z : X → ℂ} (hz : Measurable z) : MeasurableSet {x | Cut (fun t => η t x) (T x) (z x)} := by
  have h1 : ∀ (t : ℝ≥0) (c : ℝ), Measurable fun x => c ≤ ‖η t x - z x‖ := fun t c =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const ((hη t).sub hz).norm)
  have h2 : ∀ (t : ℝ≥0) (c : ℝ), Measurable fun x => ‖η t x - z x‖ ≤ c := fun t c =>
    measurableSet_setOfPred.1 (measurableSet_le ((hη t).sub hz).norm measurable_const)
  have h3 : ∀ (t t' : ℝ≥0) (c : ℝ), Measurable fun x => c ≤ ‖η t x - η t' x‖ := fun t t' c =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const ((hη t).sub (hη t')).norm)
  refine measurableSet_setOfPred.2 ?_
  unfold Cut Win
  refine Measurable.exists fun q => Measurable.exists fun τ => measurable_const.and (Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hT)) ?_)
  refine Measurable.forall fun n => Measurable.exists fun a => Measurable.exists fun b => Measurable.exists fun m => measurable_const.and ?_
  refine Measurable.forall fun u => Measurable.forall fun v => ?_
  exact (measurable_const.imp (h1 _ _)).and ((measurable_const.imp ((measurableSet_setOfPred.1 (measurableSet_le measurable_const hT)).imp (h1 _ _))).and
    ((measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp (h3 _ _ _))))).and
      (measurable_const.imp (measurable_const.imp (h2 _ _)))))

end IGBlueprint.Lib.N72_3Fin
