import IGBlueprint.Lib.N33_1FinHoDet
import InteractingSLE.Foundations.SLE.SpaceFilling
import QuantumZipper.Proofs.RS.TraceShift

/-!
# Node 33.1: area along a filling chord, pathwise

`Fine W q u`: the future of the chain of `W` after time `q`, read in the chart of time `q` and up to the duration `u`,
has a null boundary and contains a half-disc. `Local a`: near every time at which `a` is in the open half-plane, all
rational windows are fine. For a filling chord this gives: the points visited twice are null (`null_double`), and every
time interval covers positive area (`area_pos`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N33_1FinAr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N33_1FinHo
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero real_eta nice_trace)

local notation "ℍp" => QuantumZipper.H

/-- The boundary of the domain of the future after `q` at duration `u`. -/
def rim (W : ℝ → ℝ) (q u : ℝ) : Set ℂ :=
  closure (ℍp \ fwdHull (shiftDrive W q) u) \ (ℍp \ fwdHull (shiftDrive W q) u)

/-- The future after `q` looks like an ordinary chord at duration `u`. -/
def Fine (W : ℝ → ℝ) (q u : ℝ) : Prop :=
  volume (rim W q u) = 0 ∧ InteractingSLE.HullContainsHalfBall (shiftDrive W q) u

/-- Near an interior visit all rational windows are fine. -/
def Local (a : Stage) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < (gm a t).im → ∃ ε > 0, ∀ q u : ℚ, 0 ≤ (q : ℝ) → t - ε < q → 0 < (u : ℝ) →
    (q : ℝ) + u < t + ε → Fine a.realDriver q u

variable {a : Stage}

theorem null_image {f : ℂ → ℂ} {U A : Set ℂ} (hf : DifferentiableOn ℂ f U) (hA : A ⊆ U)
    (h : volume A = 0) : volume (f '' A) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hf.restrictScalars ℝ).mono hA) h

/-- After time `s` the path stays in the closure of the domain at time `s`. -/
theorem late (ha : Nice a) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    gm a t ∈ closure (ℍp \ fwdHull a.realDriver s) := by
  have ht : 0 < t := hs.trans_lt hst
  have htip := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT (nice_trace ha t) (real_cont ha)
    (real_zero ha) ht (real_eta ha).continuousOn
  have hne : (𝓝[ℍp] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, by show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith, ?_⟩
    rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine mem_closure_of_tendsto htip ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (real_cont ha) (real_zero ha) ht.le hz
  exact ⟨h1.1, fun h => h1.2 (InteractingSLE.fwdHull_mono' hst.le h)⟩

/-- A point outside `K_q` which is swallowed by time `q + u` and is a limit of points of the domain at time `q + u`
lies in the image of the rim. -/
theorem mem_rim (ha : Nice a) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) {z : ℂ} (hz : z ∈ ℍp \ fwdHull a.realDriver q)
    (h1 : z ∈ fwdHull a.realDriver (q + u)) (h2 : z ∈ closure (ℍp \ fwdHull a.realDriver (q + u))) :
    z ∈ fwdMapInv a.realDriver q '' (rim a.realDriver q u ∩ ℍp) := by
  have hW := real_cont ha
  have hW0 := real_zero ha
  have hd := QuantumZipper.fwdHull_add_diff hW hq hu
  have hmem : ∀ y ∈ ℍp \ fwdHull a.realDriver q,
      y ∈ fwdHull a.realDriver (q + u) ↔ fwdMap a.realDriver q y ∈ fwdHull (shiftDrive a.realDriver q) u := fun y hy => by
    constructor
    · intro h
      have : y ∈ fwdHull a.realDriver (q + u) \ fwdHull a.realDriver q := ⟨h, hy.2⟩
      rw [hd] at this; exact this.2
    · intro h
      have : y ∈ fwdHull a.realDriver (q + u) \ fwdHull a.realDriver q := by rw [hd]; exact ⟨hy, h⟩
      exact this.1
  have hH : fwdMap a.realDriver q z ∈ ℍp := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq hz
  refine ⟨fwdMap a.realDriver q z, ⟨⟨?_, fun h => h.2 ((hmem z hz).1 h1)⟩, hH⟩,
    QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hq hz⟩
  have hopen := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW hq
  have hc : ContinuousAt (fwdMap a.realDriver q) z :=
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hq).differentiableAt (hopen.mem_nhds hz)).continuousAt
  have hsub : ℍp \ fwdHull a.realDriver (q + u) ⊆ ℍp \ fwdHull a.realDriver q := fun y hy =>
    ⟨hy.1, fun h => hy.2 (InteractingSLE.fwdHull_mono' (by linarith) h)⟩
  have : (𝓝[ℍp \ fwdHull a.realDriver (q + u)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
  refine mem_closure_of_tendsto (b := 𝓝[ℍp \ fwdHull a.realDriver (q + u)] z) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun y hy => ?_)
  exact ⟨QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq (hsub hy), fun h => hy.2 ((hmem y (hsub hy)).2 h)⟩

/-- **The interior points visited twice are null.** -/
theorem null_double (h : Full a) (hl : Local a) :
    volume {z : ℂ | 0 < z.im ∧ ∃ s t, 0 ≤ s ∧ s < t ∧ gm a s = z ∧ gm a t = z} = 0 := by
  have ha := h.nice
  have hW := real_cont ha
  have hW0 := real_zero ha
  have hc : Continuous (gm a) := real_eta ha
  let N : ℚ × ℚ → Set ℂ := fun p => if 0 ≤ (p.1 : ℝ) ∧ Fine a.realDriver p.1 p.2 then
    fwdMapInv a.realDriver p.1 '' (rim a.realDriver p.1 p.2 ∩ ℍp) else ∅
  have hN : ∀ p, volume (N p) = 0 := fun p => by
    by_cases hp : 0 ≤ (p.1 : ℝ) ∧ Fine a.realDriver p.1 p.2
    · rw [show N p = _ from ite_eq_left hp]
      exact null_image (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hp.1)
        inter_subset_right (measure_mono_null inter_subset_left hp.2.1)
    · rw [show N p = _ from ite_eq_right hp]; exact measure_empty
  refine measure_mono_null ?_ (measure_iUnion_null hN)
  rintro z ⟨hz, s, t, hs, hst, h1, h2⟩
  obtain ⟨r, ⟨hr, hrz⟩, hmin⟩ : ∃ r, IsLeast (Icc 0 s ∩ gm a ⁻¹' {z}) r :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isLeast ⟨s, ⟨hs, le_rfl⟩, h1⟩
  have hrz : gm a r = z := hrz
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 fun h3 => ?_
    rw [← h3, gm_zero ha] at hrz
    rw [← hrz] at hz; simp at hz
  obtain ⟨ε, hε, hF⟩ := hl r hr0 (by rw [hrz]; exact hz)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (r - ε) 0 < r from max_lt (by linarith) hr0)
  have hq0 : (0 : ℝ) ≤ q := (le_max_right _ _).trans hq1.le
  have hqε : r - ε < q := (le_max_left _ _).trans_lt hq1
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show r - q < min (t - q) (r + ε - q) from
    lt_min (by linarith [hr.2]) (by linarith))
  have hu3 := hu2.trans_le (min_le_left _ _)
  have hu4 := hu2.trans_le (min_le_right _ _)
  have hu0 : (0 : ℝ) < u := by linarith
  refine mem_iUnion.2 ⟨(q, u), ?_⟩
  rw [show N (q, u) = _ from ite_eq_left ⟨hq0, hF q u hq0 hqε hu0 (by linarith)⟩]
  refine mem_rim ha hq0 hu0.le ⟨hz, fun h3 => ?_⟩ ?_ ?_
  · obtain ⟨v, hv, hvz⟩ := (h.hull_iff hq0 hz).1 h3
    have := hmin ⟨⟨hv.1, by linarith [hv.2, hr.2]⟩, hvz⟩
    linarith [hv.2]
  · exact (h.hull_iff (by linarith) hz).2 ⟨r, ⟨hr0.le, by linarith⟩, hrz⟩
  · have := late ha (show 0 ≤ (q : ℝ) + u by linarith) (show (q : ℝ) + u < t by linarith)
    rwa [h2] at this

/-- **Every time interval covers positive area.** -/
theorem area_pos (h : Full a) (hl : Local a) {p r : ℝ} (hp : 0 ≤ p) (hpr : p < r) :
    0 < volume ({z : ℂ | 0 < z.im} ∩ gm a '' Icc p r) := by
  have ha := h.nice
  have hW := real_cont ha
  have hW0 := real_zero ha
  obtain ⟨t, ht, htm⟩ := (nice_trace ha (r + 1)).exists_mem_diff hW hW0 hp hpr (by linarith)
  have htH : 0 < (gm a t).im := htm.1.1
  have ht0 : 0 < t := hp.trans_lt ht.1
  -- shrink the interval so that the interior visit is not at its end
  have hopen : ∀ᶠ s in 𝓝[<] t, 0 < (gm a s).im := by
    have h1 : ContinuousAt (fun s => (gm a s).im) t :=
      (Complex.continuous_im.comp (real_eta ha : Continuous (gm a))).continuousAt
    exact nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds htH))
  obtain ⟨t', h1, h2⟩ := (hopen.and (Ioo_mem_nhdsLT ht.1)).exists
  have ht0' : 0 < t' := hp.trans_lt h2.1
  obtain ⟨ε, hε, hF⟩ := hl t' ht0' h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t' - ε) p < t' from max_lt (by linarith) h2.1)
  have hq0 : (0 : ℝ) ≤ q := hp.trans ((le_max_right _ _).trans hq1.le)
  have hqp : p ≤ q := (le_max_right _ _).trans hq1.le
  have hqε : t' - ε < q := (le_max_left _ _).trans_lt hq1
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show (0 : ℝ) < t' - q by linarith)
  obtain ⟨-, ρ, hρ, hball⟩ := hF q u hq0 hqε hu1 (by linarith)
  set B : Set ℂ := ℍp ∩ Metric.ball 0 ρ with hB
  have hBH : B ⊆ ℍp := inter_subset_left
  have hBo : IsOpen B := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have hBne : B.Nonempty := by
    refine ⟨((ρ / 2 : ℝ) : ℂ) * Complex.I, by show 0 < (((ρ / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hsub : fwdMapInv a.realDriver q '' B ⊆ {z : ℂ | 0 < z.im} ∩ gm a '' Icc p r := by
    rintro _ ⟨y, hy, rfl⟩
    have hz := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hq0 (hBH hy)
    have hy2 : y ∈ fwdHull (shiftDrive a.realDriver q) u := hball y (hBH hy) (by simpa using hy.2)
    have h3 : fwdMapInv a.realDriver q y ∈ fwdHull a.realDriver (q + u) \ fwdHull a.realDriver q := by
      rw [QuantumZipper.fwdHull_add_diff hW hq0 hu1.le]
      refine ⟨hz, ?_⟩
      rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq0 (hBH hy)]
      exact hy2
    obtain ⟨s, hs, e⟩ := (h.hull_iff (by linarith) hz.1).1 h3.1
    refine ⟨hz.1, s, ⟨?_, by linarith [hs.2, h2.2, ht.2]⟩, e⟩
    by_contra h4
    exact h3.2 ((h.hull_iff hq0 hz.1).2 ⟨s, ⟨hs.1, by linarith⟩, e⟩)
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) (measure_mono hsub)
  have h3 : fwdMap a.realDriver q '' (fwdMapInv a.realDriver q '' B) = B := by
    rw [image_image]
    refine (image_congr fun y hy => ?_).trans (image_id' B)
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq0 (hBH hy)
  have h4 := null_image (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hq0) (A := fwdMapInv a.realDriver q '' B) (by
      rintro _ ⟨y, hy, rfl⟩
      exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hq0 (hBH hy)) h0
  rw [h3] at h4
  exact (hBo.measure_pos volume hBne).ne' h4

/-- The area grows along a filling chord with fine windows. -/
theorem grows (h : Full a) (hl : Local a) : N33_1Fin.Grows hWin a.path := by
  refine ⟨measure_mono_null ?_ (null_double h hl), fun s t hs hst ht => ?_⟩
  · rintro z ⟨hz, hm⟩
    exact ⟨hz, double h.nice hm⟩
  · obtain ⟨p, q, hp, hpq, hsub⟩ := window h.nice hs hst ht
    refine (area_pos h hl hp hpq).trans_le (measure_mono ?_)
    rintro z ⟨hz, v, hv, e⟩
    exact ⟨hz, hsub ⟨z, ⟨v, hv, e⟩, rfl⟩⟩

end IGBlueprint.Lib.N33_1FinAr
