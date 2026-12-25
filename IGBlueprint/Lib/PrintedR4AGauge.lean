import InteractingSLE.Spec.Exist.StagedLaw2Flow
import InteractingSLE.Spec.Ito.FiltrationBasic
import InteractingSLE.Frozen.Spec.AdaptedBefore
import QuantumZipper.Proofs.Loewner.CoreArc1

/-!
# The exit times of the flow gauges

A window of the flow is left when a point of a given set comes near the hull, in the sense that its
height under the flow drops below a given fraction of its height at the start, or when an auxiliary
nonnegative process exceeds a given level. This file shows that the set of good times is a closed
initial interval and that its end is a stopping time. It also stops a process which is only defined
before a lifetime, at a stopping time before that lifetime, so as to get a process with continuous
paths everywhere.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open QuantumZipper InteractingSLE

/-! ### The condition at one time -/

/-- Every point of `S` has a solution of the flow up to time `r` and keeps the fraction `c` of its
height. -/
def Clear (w : ℝ → ℝ) (S : Set ℂ) (c r : ℝ) : Prop :=
  ∀ y ∈ S, (∃ u, IsForwardSol w y r u) ∧ c * y.im ≤ (fwdMap w r y).im

variable {w : ℝ → ℝ} {S D : Set ℂ} {c r s : ℝ}

theorem Clear.anti (h : Clear w S c r) (hw : Continuous w) (hS : S ⊆ H) (hs : 0 ≤ s) (hsr : s ≤ r) :
    Clear w S c s := by
  intro y hy
  obtain ⟨⟨u, hu⟩, hle⟩ := h y hy
  have hy0 : 0 < y.im := hS hy
  have hr : 0 ≤ r := hs.trans hsr
  have hsm : s ∈ Icc (0 : ℝ) r := ⟨hs, hsr⟩
  have hrm : r ∈ Icc (0 : ℝ) r := ⟨hr, le_rfl⟩
  refine ⟨⟨u, isForwardSol_restrict hu hs hsr⟩, hle.trans ?_⟩
  rw [fwdMap_eq hw hy0 hu hrm, fwdMap_eq hw hy0 hu hsm]
  exact (im_isForwardSol_le hw hy0 hu).1 hsm hrm hsr

theorem Clear.closed (hr : 0 < r) (hc : 0 < c) (hw : Continuous w) (hS : S ⊆ H)
    (h : ∀ s ∈ Ico (0 : ℝ) r, Clear w S c s) : Clear w S c r := by
  intro y hy
  have hy0 : 0 < y.im := hS hy
  have hm : 0 < c * y.im := mul_pos hc hy0
  have hbd : ∀ s ∈ Ico (0 : ℝ) r, c * y.im ≤ ‖fwdMap w s y‖ := fun s hs =>
    ((h s hs y hy).2.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
  obtain ⟨r', hr', u, hu⟩ :=
    CoreArc.exists_isForwardSol_beyond hw hy0 hr hm (fun s hs => (h s hs y hy).1) hbd
  have hur : IsForwardSol w y r u := isForwardSol_restrict hu hr.le hr'.le
  refine ⟨⟨u, hur⟩, ?_⟩
  rw [fwdMap_eq hw hy0 hur ⟨hr.le, le_rfl⟩]
  have hcont : ContinuousWithinAt (fun s => (u s).im) (Ico (0 : ℝ) r) r :=
    ((Complex.continuous_im.comp_continuousOn hur.1) r ⟨hr.le, le_rfl⟩).mono Ico_subset_Icc_self
  have : (𝓝[Ico (0 : ℝ) r] r).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hr.ne]
    exact ⟨hr.le, le_rfl⟩
  refine ge_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← fwdMap_eq hw hy0 hur ⟨hs.1, hs.2.le⟩]
  exact (h s hs y hy).2

/-- The condition on a dense subset gives the condition on the set. -/
theorem Clear.dense (h : Clear w D c r) (hDS : D ⊆ S) (hSD : S ⊆ closure D) (hS : S ⊆ H)
    (hc : 0 < c) (hr : 0 ≤ r) (hw : Continuous w) : Clear w S c r := by
  intro y hy
  have hy0 : 0 < y.im := hS hy
  obtain ⟨x, hxD, hxy⟩ := mem_closure_iff_seq_limit.1 (hSD hy)
  set δ : ℝ := c * y.im / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hE : 0 < Real.exp (2 / δ ^ 2 * r) := Real.exp_pos _
  have himx : Tendsto (fun n => (x n).im) atTop (𝓝 y.im) :=
    (Complex.continuous_im.tendsto y).comp hxy
  have hnear : ∀ᶠ n in atTop, ‖y - x n‖ * Real.exp (2 / δ ^ 2 * r) < δ ∧ y.im / 2 < (x n).im := by
    have h1 : Tendsto (fun n => ‖y - x n‖ * Real.exp (2 / δ ^ 2 * r)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := y)).sub hxy).norm.mul_const (Real.exp (2 / δ ^ 2 * r))
      simpa using this
    exact (h1.eventually_lt_const hδ0).and (himx.eventually_const_lt (by linarith))
  obtain ⟨n, hn, him⟩ := hnear.exists
  obtain ⟨⟨u, hu⟩, hle⟩ := h (x n) (hxD n)
  have hx0 : 0 < (x n).im := hS (hDS (hxD n))
  have hulow : ∀ t ∈ Icc (0 : ℝ) r, 2 * δ ≤ ‖u t‖ := by
    intro t ht
    have h1 : (fwdMap w r (x n)).im ≤ (u t).im := by
      rw [fwdMap_eq hw hx0 hu ⟨hr, le_rfl⟩]
      exact (im_isForwardSol_le hw hx0 hu).1 ht ⟨hr, le_rfl⟩ ht.2
    have h2 : 2 * δ ≤ c * (x n).im := by
      have := mul_le_mul_of_nonneg_left him.le hc.le
      rw [hδ]; linarith
    exact ((h2.trans hle).trans h1).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hynot : y ∉ fwdHull w r :=
    InteractingSLE.not_mem_fwdHull_of_isForwardSol hw hu hδ0 hulow hy0 hn
  have hysol : ∃ v, IsForwardSol w y r v := exists_isForwardSol_of_not_mem_fwdHull hr hy0 hynot
  refine ⟨hysol, ?_⟩
  obtain ⟨m, -, C, -, ε, hε, hloc⟩ := FwdHolo.fwdMap_local hw hr (z := y) ⟨hy0, hynot⟩
  have hf : ContinuousAt (fun z => fwdMap w r z) y := by
    refine Metric.continuousAt_iff.2 fun η hη => ?_
    have hC1 : 0 < |C| + 1 := by positivity
    refine ⟨min ε (η / (|C| + 1)), lt_min hε (div_pos hη hC1), fun z hz => ?_⟩
    have hz' : ‖z - y‖ < ε := by rw [← dist_eq_norm]; exact hz.trans_le (min_le_left _ _)
    have h1 := ((hloc z hz').2 r ⟨hr, le_rfl⟩).1
    rw [dist_eq_norm]
    refine h1.trans_lt ?_
    have h2 : ‖z - y‖ * (|C| + 1) < η := by
      rw [← lt_div_iff₀ hC1, ← dist_eq_norm]
      exact hz.trans_le (min_le_right _ _)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _)) h2
  have hlim : Tendsto (fun n => (fwdMap w r (x n)).im) atTop (𝓝 (fwdMap w r y).im) :=
    (Complex.continuous_im.tendsto _).comp (hf.tendsto.comp hxy)
  refine le_of_tendsto_of_tendsto' (himx.const_mul c) hlim fun k => ?_
  exact (h (x k) (hxD k)).2

theorem Clear.congr {w' : ℝ → ℝ} (h : EqOn w w' (Icc 0 r)) (hw : Continuous w)
    (hw' : Continuous w') (hS : S ⊆ H) (hr : 0 ≤ r) (hC : Clear w S c r) : Clear w' S c r := by
  intro y hy
  obtain ⟨⟨u, hu⟩, hle⟩ := hC y hy
  have hu' : IsForwardSol w' y r u := by
    refine ⟨hu.1, fun t ht => ⟨(hu.2 t ht).1, ?_⟩⟩
    rw [(hu.2 t ht).2, h ht]
  refine ⟨⟨u, hu'⟩, ?_⟩
  rw [fwdMap_eq hw' (hS hy) hu' ⟨hr, le_rfl⟩, ← fwdMap_eq hw (hS hy) hu ⟨hr, le_rfl⟩]
  exact hle

theorem Clear.mono_set (h : Clear w S c r) (hDS : D ⊆ S) : Clear w D c r :=
  fun y hy => h y (hDS hy)

theorem clear_zero (hw0 : w 0 = 0) (hS : S ⊆ H) (hc : c ≤ 1) (hw : Continuous w) :
    Clear w S c 0 := by
  intro y hy
  have hy0 : 0 < y.im := hS hy
  have hyne : y ≠ 0 := fun h => by simp [h] at hy0
  have hu : IsForwardSol w y 0 (fun _ => y) := by
    refine ⟨continuousOn_const, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨hyne, by simp [hw0]⟩
  refine ⟨⟨_, hu⟩, ?_⟩
  rw [fwdMap_eq hw hy0 hu ⟨le_rfl, le_rfl⟩]
  exact mul_le_of_le_one_left hy0.le hc

/-! ### The exit time -/

/-- The condition up to time `r`, with the bound on the auxiliary process. -/
def Good (w M : ℝ≥0 → ℝ) (S : Set ℂ) (c : ℝ) (L r : ℝ≥0) : Prop :=
  r ≤ L ∧ Clear (fun t => w t.toNNReal) S c r ∧ ∀ s ≤ r, M s ≤ L

/-- The end of the good times. -/
def exitT (w M : ℝ≥0 → ℝ) (S : Set ℂ) (c : ℝ) (L : ℝ≥0) : ℝ≥0 := sSup {r | Good w M S c L r}

variable {v M : ℝ≥0 → ℝ} {L q : ℝ≥0}

theorem continuous_toNNReal_path (hv : Continuous v) : Continuous fun t : ℝ => v t.toNNReal :=
  hv.comp continuous_real_toNNReal

theorem Good.anti (h : Good v M S c L q) (hv : Continuous v) (hS : S ⊆ H) {p : ℝ≥0} (hpq : p ≤ q) :
    Good v M S c L p :=
  ⟨hpq.trans h.1, h.2.1.anti (continuous_toNNReal_path hv) hS p.2 (NNReal.coe_le_coe.2 hpq),
    fun s hs => h.2.2 s (hs.trans hpq)⟩

theorem good_zero (hv : Continuous v) (hv0 : v 0 = 0) (hM0 : M 0 ≤ L) (hS : S ⊆ H) (hc : c ≤ 1) :
    Good v M S c L 0 := by
  refine ⟨zero_le, ?_, fun s hs => ?_⟩
  · rw [NNReal.coe_zero]
    exact clear_zero (by simpa using hv0) hS hc (continuous_toNNReal_path hv)
  · rw [le_antisymm hs zero_le]
    exact hM0

theorem bddAbove_good : BddAbove {r | Good v M S c L r} := ⟨L, fun _ h => h.1⟩

theorem exitT_le : exitT v M S c L ≤ L := by
  rcases eq_empty_or_nonempty {r | Good v M S c L r} with h | h
  · rw [exitT, h, csSup_empty]; exact bot_le
  · exact csSup_le h fun _ hr => hr.1

theorem good_exitT (hv : Continuous v) (hM : Continuous M) (hv0 : v 0 = 0) (hM0 : M 0 ≤ L)
    (hS : S ⊆ H) (hc : 0 < c) (hc1 : c ≤ 1) : Good v M S c L (exitT v M S c L) := by
  set E := exitT v M S c L with hE
  have h0 := good_zero (S := S) hv hv0 hM0 hS hc1
  rcases eq_zero_or_pos E with hz | hpos
  · rw [hz]; exact h0
  have hlt : ∀ p < E, Good v M S c L p := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hp
    exact Good.anti hq hv hS hpq.le
  refine ⟨exitT_le, ?_, ?_⟩
  · refine Clear.closed (by exact_mod_cast hpos) hc (continuous_toNNReal_path hv) hS fun s hs => ?_
    have hs' : s.toNNReal < E := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1]
      exact hs.2
    have := (hlt _ hs').2.1
    rwa [Real.coe_toNNReal _ hs.1] at this
  · intro s hs
    have hcl : IsClosed {t | M t ≤ (L : ℝ)} := isClosed_le hM continuous_const
    have hsub : Iio E ⊆ {t | M t ≤ (L : ℝ)} := fun t ht => (hlt t ht).2.2 t le_rfl
    have hmem : s ∈ closure (Iio E) := by
      rw [closure_Iio' (a := E) ⟨0, hpos⟩]; exact hs
    exact hcl.closure_subset_iff.2 hsub hmem

theorem le_exitT_iff (hv : Continuous v) (hM : Continuous M) (hv0 : v 0 = 0) (hM0 : M 0 ≤ L)
    (hS : S ⊆ H) (hc : 0 < c) (hc1 : c ≤ 1) : q ≤ exitT v M S c L ↔ Good v M S c L q :=
  ⟨fun h => (good_exitT hv hM hv0 hM0 hS hc hc1).anti hv hS h,
    fun h => le_csSup bddAbove_good h⟩

/-! ### The exit time is a stopping time -/

section Stopping

variable {Ω : Type*}

/-- The condition up to a fixed time is measurable for a σ-algebra which sees the two processes up
to that time. -/
theorem measurableSet_good {m : MeasurableSpace Ω} {W N : ℝ≥0 → Ω → ℝ} {S : Set ℂ} {c : ℝ}
    {L q : ℝ≥0} (hWm : ∀ t ≤ q, Measurable[m] (W t)) (hNm : ∀ t ≤ q, Measurable[m] (N t))
    (hWc : ∀ o, Continuous fun t => W t o) (hNc : ∀ o, Continuous fun t => N t o)
    (hW0 : ∀ o, W 0 o = 0) (hS : S ⊆ H) (hc : 0 < c) :
    MeasurableSet[m] {o | Good (fun t => W t o) (fun t => N t o) S c L q} := by
  let _ : MeasurableSpace Ω := m
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  set V : Ω → ℝ → ℝ := fun o t => W (min t.toNNReal q) o with hV
  have hVc : ∀ o, Continuous (V o) := fun o =>
    (hWc o).comp (continuous_real_toNNReal.min continuous_const)
  have hVm : ∀ t : ℝ, Measurable fun o => V o t := fun t => hWm _ (min_le_right _ _)
  have hV0 : ∀ o, V o 0 = 0 := fun o => by
    simp only [hV, Real.toNNReal_zero, min_eq_left (zero_le (a := q))]
    exact hW0 o
  have hEq : ∀ o, EqOn (fun t : ℝ => W t.toNNReal o) (V o) (Icc 0 (q : ℝ)) := fun o t ht => by
    have : t.toNNReal ≤ q := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2
    simp only [hV, min_eq_left this]
  have hClear : ∀ o, Clear (fun t : ℝ => W t.toNNReal o) S c q ↔ Clear (V o) D c q := by
    intro o
    have hWo := continuous_toNNReal_path (hWc o)
    constructor
    · intro h
      exact Clear.mono_set (Clear.congr (hEq o) hWo (hVc o) hS q.2 h) hDS
    · intro h
      have h' : Clear (V o) S c q := h.dense hDS hSD hS hc q.2 (hVc o)
      exact Clear.congr (hEq o).symm (hVc o) hWo hS q.2 h'
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hN : ∀ o, (∀ s ≤ q, N s o ≤ (L : ℝ)) ↔ ∀ s ∈ insert q (E ∩ Iio q), N s o ≤ (L : ℝ) := by
    intro o
    constructor
    · rintro h s (rfl | hs)
      · exact h _ le_rfl
      · exact h s (le_of_lt hs.2)
    · intro h s hs
      rcases hs.eq_or_lt with rfl | hlt
      · exact h _ (mem_insert _ _)
      have hcl : IsClosed {t | N t o ≤ (L : ℝ)} := isClosed_le (hNc o) continuous_const
      have hsub : E ∩ Iio q ⊆ {t | N t o ≤ (L : ℝ)} := fun t ht => h t (mem_insert_of_mem _ ht)
      refine hcl.closure_subset_iff.2 hsub ?_
      have : s ∈ closure (Iio q ∩ E) := hEd.open_subset_closure_inter isOpen_Iio hlt
      rwa [inter_comm] at this
  have heq : {o | Good (fun t => W t o) (fun t => N t o) S c L q} =
      {_o | q ≤ L} ∩ ((⋂ y ∈ D, {o | (∃ u, IsForwardSol (V o) y q u) ∧ c * y.im ≤ (fwdMap (V o) q y).im}) ∩
        ⋂ s ∈ insert q (E ∩ Iio q), {o | N s o ≤ (L : ℝ)}) := by
    ext o
    simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hClear o, hN o]
    rfl
  rw [heq]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.biInter hDc fun y _ => ?_
    have h := InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := V) hVc hVm hV0
      (τ := fun _ => (q : ℝ)) measurable_const (fun _ => q.2) (y := fun _ => y) measurable_const
    exact h.2.inter (measurableSet_le measurable_const (Complex.measurable_im.comp h.1))
  · refine MeasurableSet.biInter ((hEc.mono inter_subset_left).insert q) fun s hs => ?_
    have hsq : s ≤ q := by
      rcases hs with rfl | hs
      · exact le_rfl
      · exact le_of_lt hs.2
    exact measurableSet_le (hNm s hsq) measurable_const

variable {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}

/-- The exit time of a window is a stopping time. -/
theorem isStoppingTime_exitT [𝓖.IsRightContinuous] {W N : ℝ≥0 → Ω → ℝ} {S : Set ℂ} {c : ℝ}
    {L : ℝ≥0} (hWa : ∀ t, Measurable[𝓖 t] (W t)) (hNa : ∀ t, Measurable[𝓖 t] (N t))
    (hWc : ∀ o, Continuous fun t => W t o) (hNc : ∀ o, Continuous fun t => N t o)
    (hW0 : ∀ o, W 0 o = 0) (hN0 : ∀ o, N 0 o ≤ L) (hS : S ⊆ H) (hc : 0 < c) (hc1 : c ≤ 1) :
    IsStoppingTime 𝓖 fun o =>
      ((exitT (fun t => W t o) (fun t => N t o) S c L : ℝ≥0) : WithTop ℝ≥0) := by
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have heq : {o | ((exitT (fun t => W t o) (fun t => N t o) S c L : ℝ≥0) : WithTop ℝ≥0) <
      (t : WithTop ℝ≥0)} =
      ⋃ q ∈ E ∩ Iio t, {o | Good (fun t => W t o) (fun t => N t o) S c L q}ᶜ := by
    ext o
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, WithTop.coe_lt_coe, exists_prop]
    have hiff : ∀ q, Good (fun t => W t o) (fun t => N t o) S c L q ↔
        q ≤ exitT (fun t => W t o) (fun t => N t o) S c L := fun q =>
      (le_exitT_iff (hWc o) (hNc o) (hW0 o) (hN0 o) hS hc hc1).symm
    simp only [hiff, not_le]
    constructor
    · intro h
      obtain ⟨q, hqE, hq⟩ := hEd.exists_between h
      exact ⟨q, ⟨hqE, hq.2⟩, hq.1⟩
    · rintro ⟨q, ⟨-, hqt⟩, hq⟩
      exact hq.trans hqt
  rw [heq]
  refine MeasurableSet.biUnion (hEc.mono inter_subset_left) fun q hq => ?_
  exact (𝓖.mono (le_of_lt hq.2) _ (measurableSet_good (fun s hs => (hWa s).mono (𝓖.mono hs) le_rfl)
    (fun s hs => (hNa s).mono (𝓖.mono hs) le_rfl) hWc hNc hW0 hS hc)).compl

/-! ### Stopping a process which lives before a lifetime -/

theorem measurable_apply_nat {m : MeasurableSpace Ω} (F : ℕ → Ω → ℝ) (k : Ω → ℕ)
    (hF : ∀ j, Measurable (F j)) (hk : Measurable k) : Measurable fun o => F (k o) o := by
  have h : Measurable fun p : ℕ × Ω => F p.1 p.2 := measurable_from_prod_countable_right hF
  exact h.comp (hk.prodMk measurable_id)

theorem measurable_of_tendsto_real {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (h : ∀ o, Tendsto (fun n => f n o) atTop (𝓝 (g o))) :
    Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 h)

/-- A process which is adapted and continuous before `ζ`, stopped at a stopping time before `ζ`,
on an event which is known from the start: it is adapted, and continuous everywhere. -/
theorem stopped_before {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓖 ζ X)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓖 fun o => (T o : WithTop ℝ≥0)) {G : Set Ω}
    (hG : ∀ t, MeasurableSet[𝓖 t] G)
    (hGc : ∀ o ∈ G, ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o})
    (hGT : ∀ o ∈ G, (T o : ℝ≥0∞) < ζ o) :
    (∀ t, Measurable[𝓖 t] fun o => G.indicator (fun o => X (min t (T o)) o) o) ∧
      ∀ o, Continuous fun t => G.indicator (fun o => X (min t (T o)) o) o := by
  classical
  have hlt : ∀ o ∈ G, ∀ s ≤ T o, (s : ℝ≥0∞) < ζ o := fun o ho s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (hGT o ho)
  refine ⟨fun t => ?_, fun o => ?_⟩
  swap
  · by_cases ho : o ∈ G
    · simp only [indicator_of_mem ho]
      exact (hGc o ho).comp_continuous (continuous_id.min continuous_const)
        fun t => hlt o ho _ (min_le_right _ _)
    · simp only [indicator_of_notMem ho]
      exact continuous_const
  set τ : Ω → ℝ≥0 := fun o => min t (T o) with hτ
  have hτm : Measurable[𝓖 t] τ := by
    have h1 : IsStoppingTime 𝓖 fun o => (τ o : WithTop ℝ≥0) := by
      have h := (isStoppingTime_const 𝓖 t).min hT
      simpa only [hτ, WithTop.coe_min] using h
    have h2 := h1.measurable_of_le (i := t) fun o => WithTop.coe_le_coe.2 (min_le_left _ _)
    exact (WithTop.measurable_untopD (0 : ℝ≥0)).comp h2
  set k : ℕ → Ω → ℕ := fun n o => ⌊(2 : ℝ≥0) ^ n * τ o⌋₊ with hk
  set d : ℕ → ℕ → ℝ≥0 := fun n j => min ((j : ℝ≥0) / 2 ^ n) t with hd
  set F : ℕ → ℕ → Ω → ℝ := fun n j =>
    (G ∩ {o | (d n j : ℝ≥0∞) < ζ o}).indicator (X (d n j)) with hF
  have hFm : ∀ n j, Measurable[𝓖 t] (F n j) := by
    intro n j A hA
    have hle : d n j ≤ t := min_le_right _ _
    have h1 : MeasurableSet[𝓖 t] (G ∩ {o | (d n j : ℝ≥0∞) < ζ o ∧ X (d n j) o ∈ A}) :=
      (hG t).inter (𝓖.mono hle _ (hX (d n j) A hA))
    have h2 : MeasurableSet[𝓖 t] (G ∩ {o | (d n j : ℝ≥0∞) < ζ o}) := by
      refine (hG t).inter (𝓖.mono hle _ ?_)
      simpa using hX (d n j) univ MeasurableSet.univ
    have e : F n j ⁻¹' A = (G ∩ {o | (d n j : ℝ≥0∞) < ζ o ∧ X (d n j) o ∈ A}) ∪
        ((G ∩ {o | (d n j : ℝ≥0∞) < ζ o})ᶜ ∩ {_o | (0 : ℝ) ∈ A}) := by
      ext o
      by_cases ho : o ∈ G ∩ {o | (d n j : ℝ≥0∞) < ζ o}
      · have ho1 := ho.1
        have ho2 : (d n j : ℝ≥0∞) < ζ o := ho.2
        simp [hF, indicator_of_mem ho, ho1, ho2]
      · have h3 : ¬ (o ∈ G ∧ (d n j : ℝ≥0∞) < ζ o ∧ X (d n j) o ∈ A) := fun h => ho ⟨h.1, h.2.1⟩
        simp only [hF, mem_preimage, indicator_of_notMem ho, mem_union, mem_inter_iff, mem_compl_iff,
          mem_ofPred_eq]
        exact ⟨fun h => Or.inr ⟨ho, h⟩, fun h => h.elim (fun h => absurd h h3) fun h => h.2⟩
    rw [e]
    exact h1.union (h2.compl.inter (MeasurableSet.const _))
  have hkm : ∀ n, Measurable[𝓖 t] (k n) := fun n =>
    Nat.measurable_floor.comp (measurable_const.mul hτm)
  have happ : ∀ n, Measurable[𝓖 t] fun o => F n (k n o) o := fun n =>
    measurable_apply_nat (m := 𝓖 t) (F n) (k n) (hFm n) (hkm n)
  refine measurable_of_tendsto_real (m := 𝓖 t) happ fun o => ?_
  by_cases ho : o ∈ G
  swap
  · have : ∀ n, F n (k n o) o = 0 := fun n => indicator_of_notMem (fun h => ho h.1) _
    simp only [this, indicator_of_notMem ho]
    exact tendsto_const_nhds
  have hτT : τ o ≤ T o := min_le_right _ _
  have hτt : τ o ≤ t := min_le_left _ _
  have hfloor : ∀ n, (k n o : ℝ≥0) / 2 ^ n ≤ τ o := fun n => by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact Nat.floor_le zero_le
  have hdn : ∀ n, d n (k n o) = (k n o : ℝ≥0) / 2 ^ n := fun n =>
    min_eq_left ((hfloor n).trans hτt)
  have hdτ : ∀ n, d n (k n o) ≤ τ o := fun n => (hdn n).le.trans (hfloor n)
  have hdlt : ∀ n, (d n (k n o) : ℝ≥0∞) < ζ o := fun n => hlt o ho _ ((hdτ n).trans hτT)
  have hval : ∀ n, F n (k n o) o = X (d n (k n o)) o := fun n =>
    indicator_of_mem (show o ∈ G ∩ {o | (d n (k n o) : ℝ≥0∞) < ζ o} from ⟨ho, hdlt n⟩) _
  have hdt : Tendsto (fun n => d n (k n o)) atTop (𝓝 (τ o)) := by
    have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h3 : Tendsto (fun n : ℕ => τ o - (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (τ o)) := by
      have := (tendsto_const_nhds (x := τ o)).sub h2
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) hdτ
    rw [tsub_le_iff_right, hdn n, one_div, inv_pow]
    have h2n : (0 : ℝ≥0) < 2 ^ n := by positivity
    have h4 : (2 : ℝ≥0) ^ n * τ o < k n o + 1 := Nat.lt_floor_add_one _
    have h5 : τ o ≤ ((k n o : ℝ≥0) + 1) / 2 ^ n := by
      rw [le_div_iff₀ h2n, mul_comm]; exact h4.le
    rwa [add_div, one_div] at h5
  simp only [hval, indicator_of_mem ho]
  have hmem : ∀ n, d n (k n o) ∈ {s : ℝ≥0 | (s : ℝ≥0∞) < ζ o} := hdlt
  exact ((hGc o ho) (τ o) (hlt o ho _ hτT)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hdt, Eventually.of_forall hmem⟩)

end Stopping

end IGBlueprint.PrintedIV.R4A
