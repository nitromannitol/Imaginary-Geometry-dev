import IGBlueprint.Lib.N33_1FinIHit
import IGBlueprint.Lib.N33_1FinDetFair

/-!
# Node 33.1: the hull of a filling chord is its past

`Full a`: the complete chord `a` visits every interior point. Then the points swallowed by time `t` are the points visited
by time `t` (`Full.hull_iff`). The other lemmas translate the clock of the curve `a.path` into capacity time: the past
(`past`), a time interval (`window`), a multiple point (`double`), the visits of the pole (`times_pole`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinHo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero visited_mem reach)

local notation "I" => unitInterval

variable {a : Stage}

/-- The trace in capacity time. -/
def gm (a : Stage) (t : ℝ) : ℂ := a.η t.toNNReal

theorem gm_zero (ha : Nice a) : gm a 0 = 0 := by
  unfold gm; rw [Real.toNNReal_zero]; exact ha.trace.1

/-- A complete chord that visits every interior point. -/
structure Full (a : Stage) : Prop where
  nice : Nice a
  fill : ∀ u : ℂ, 0 < u.im → ∃ t : ℝ, 0 ≤ t ∧ gm a t = u

theorem Full.of_trace (ha : Nice a) (h : a.path.trace = closure half) : Full a := by
  refine ⟨ha, fun u hu => ?_⟩
  have hm : pt u ∈ a.path.trace := h ▸ subset_closure ⟨u, hu, rfl⟩
  obtain ⟨t, -, e⟩ := N8_1Fin.mem_trace_path ha.1 hm (by
    rw [StrongMarkov.path_finish' ha.1 ha.2.1]
    exact fun h => OnePoint.infty_ne_coe _ h)
  exact ⟨t, t.coe_nonneg, by unfold gm; rw [Real.toNNReal_coe]; exact OnePoint.coe_injective e⟩

/-- **No holes**: the swallowed points are the visited points. -/
theorem Full.hull_iff (h : Full a) {t : ℝ} (ht : 0 ≤ t) {u : ℂ} (hu : 0 < u.im) :
    u ∈ fwdHull a.realDriver t ↔ ∃ s ∈ Icc 0 t, gm a s = u := by
  constructor
  · intro hm
    rcases ht.eq_or_lt with rfl | h0
    · rw [QuantumZipper.RS.fwdHull_zero_eq_empty (real_cont h.nice)] at hm
      exact absurd hm (notMem_empty u)
    obtain ⟨t₁, h1, h2⟩ := h.fill u hu
    refine reach h.nice hu (lt_of_le_of_ne h1 fun h3 => ?_) h2 h0 hm
    rw [← h3, gm_zero h.nice] at h2
    rw [← h2] at hu; simp at hu
  · rintro ⟨s, hs, e⟩
    exact InteractingSLE.fwdHull_mono' hs.2 (visited_mem h.nice hu hs.1 e)

/-- The domain at time `t` is what has not been visited. -/
theorem Full.compl_eq (h : Full a) {t : ℝ} (ht : 0 ≤ t) :
    QuantumZipper.H \ fwdHull a.realDriver t = QuantumZipper.H \ gm a '' Icc 0 t := by
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 ((h.hull_iff ht h1).2 h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 ((h.hull_iff ht h1).1 h3)⟩

/-- What has not been visited is connected. -/
theorem Full.connected (h : Full a) {t : ℝ} (ht : 0 ≤ t) : IsConnected (QuantumZipper.H \ gm a '' Icc 0 t) := by
  rw [← h.compl_eq ht, ← QuantumZipper.RS.image_fwdMapInv_H (real_cont h.nice) (real_zero h.nice) ht]
  refine IsConnected.image ?_ _ (QuantumZipper.RS.differentiableOn_fwdMapInv (real_cont h.nice) (real_zero h.nice)
    ht).continuousOn
  have hc : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  exact ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, hc.isPreconnected⟩

/-! ### The clock of the curve -/

theorem clocked (ha : Nice a) : ∃ φ, Clocked a.path a.fromTime φ :=
  clocked_fun (N4_3Start.fromTime_continuousOn ha.1)

theorem clock_zero {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : φ 0 = 0 := by
  obtain ⟨u, hu, e⟩ := h.surj (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  exact le_antisymm (e ▸ h.mono h0 hu hu.1) (h.maps h0).1

theorem clock_one {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : φ 1 = 1 := by
  obtain ⟨u, hu, e⟩ := h.surj (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)
  have h0 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  exact le_antisymm (h.maps h0).2 (e.symm.le.trans (h.mono hu h0 hu.2))

theorem from_lt {u : ℝ} (hu : u < 1) : a.fromTime u = pt (gm a (u / (1 - u))) := ite_eq_left hu

theorem from_one (ha : Nice a) : a.fromTime 1 = pole := by
  rw [N6_2.fromTime_one]; exact ite_eq_left ha.2.1

theorem tm_lt {u v : ℝ} (huv : u < v) (hv : v < 1) : u / (1 - u) < v / (1 - v) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem from_image {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    a.fromTime '' Icc u v = pt '' (gm a '' Icc (u / (1 - u)) (v / (1 - v))) := by
  have mono : ∀ {x y : ℝ}, x ≤ y → y < 1 → x / (1 - x) ≤ y / (1 - y) := fun {x y} hxy hy => by
    rcases hxy.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (tm_lt h hy).le
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r / (1 - r), ⟨mono hr.1 (hr.2.trans_lt hv), mono hr.2 hv⟩, rfl⟩, (from_lt (hr.2.trans_lt hv)).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have h0 : 0 ≤ r := (div_nonneg hu (by linarith)).trans hr.1
    have h1 : (0 : ℝ) < 1 + r := by linarith
    have e : r / (1 + r) / (1 - r / (1 + r)) = r := by field_simp; ring
    have h2 : r / (1 + r) < 1 := (div_lt_one h1).2 (by linarith)
    refine ⟨r / (1 + r), ⟨?_, ?_⟩, by rw [from_lt h2, e]⟩
    · by_contra h
      have := tm_lt (not_le.1 h) (huv.trans_lt hv)
      rw [e] at this; linarith [hr.1]
    · by_contra h
      have := tm_lt (not_le.1 h) h2
      rw [e] at this; linarith [hr.2]

/-- The past of the curve in capacity time. -/
theorem past (ha : Nice a) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ T, 0 ≤ T ∧ a.path.run '' Icc 0 s = pt '' (gm a '' Icc 0 T) := by
  obtain ⟨φ, h⟩ := clocked ha
  obtain ⟨u, hu, e⟩ := h.surj ⟨hs.1, hs.2.le⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => by
    rw [h1, clock_one h] at e
    exact absurd hs.2 (by rw [← e]; exact lt_irrefl _)
  refine ⟨u / (1 - u), div_nonneg hu.1 (by linarith), ?_⟩
  have h1 := h.image h0 hu hu.1
  have h2 := h.image' h0 hu
  rw [clock_zero h, e] at h1 h2
  rw [h1.antisymm h2, from_image le_rfl hu.1 hu1, zero_div]

/-- A time interval of the curve contains one in capacity time. -/
theorem window (ha : Nice a) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ p q, 0 ≤ p ∧ p < q ∧ pt '' (gm a '' Icc p q) ⊆ a.path.run '' Icc s t := by
  obtain ⟨φ, h⟩ := clocked ha
  obtain ⟨u, hu, e⟩ := h.surj ⟨hs, hst.le.trans ht⟩
  obtain ⟨v, hv, e'⟩ := h.surj ⟨hs.trans hst.le, ht⟩
  have huv : u < v := by
    by_contra h1
    have := h.mono hv hu (not_lt.1 h1)
    linarith
  have h2 := h.image' hu hv
  rw [e, e'] at h2
  have h3 : (u + v) / 2 < 1 := by linarith [hv.2]
  refine ⟨u / (1 - u), (u + v) / 2 / (1 - (u + v) / 2), div_nonneg hu.1 (by linarith [hv.2]), tm_lt (by linarith) h3, ?_⟩
  rw [← from_image hu.1 (by linarith) h3]
  exact (image_mono (Icc_subset_Icc_right (by linarith))).trans h2

/-- A multiple point is visited at two capacity times. -/
theorem double (ha : Nice a) {z : ℂ} (hz : pt z ∈ a.path.multiple) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ gm a s = z ∧ gm a t = z := by
  obtain ⟨φ, h⟩ := clocked ha
  obtain ⟨s, hs, t, ht, hst, h1, h2⟩ := N33_1FinDet.mem_multiple.1 hz
  obtain ⟨u, hu, rfl⟩ := h.surj hs
  obtain ⟨v, hv, rfl⟩ := h.surj ht
  have huv : u ≠ v := fun e => hst (by rw [e])
  rw [h.run u hu] at h1
  rw [h.run v hv] at h2
  have key : ∀ r ∈ I, a.fromTime r = pt z → r < 1 ∧ gm a (r / (1 - r)) = z := fun r hr e => by
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h1 => by
      rw [h1, from_one ha] at e
      exact OnePoint.infty_ne_coe _ e
    exact ⟨hr1, OnePoint.coe_injective ((from_lt hr1).symm.trans e)⟩
  obtain ⟨u1, u2⟩ := key u hu h1
  obtain ⟨v1, v2⟩ := key v hv h2
  rcases lt_or_gt_of_ne huv with h3 | h3
  · exact ⟨_, _, div_nonneg hu.1 (by linarith), tm_lt h3 v1, u2, v2⟩
  · exact ⟨_, _, div_nonneg hv.1 (by linarith), tm_lt h3 u1, v2, u2⟩

/-- The pole is visited only at the end. -/
theorem times_pole (ha : Nice a) : a.path.times pole = {1} := by
  obtain ⟨φ, h⟩ := clocked ha
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  ext t
  constructor
  · rintro ⟨ht, e⟩
    obtain ⟨u, hu, rfl⟩ := h.surj ht
    rw [h.run u hu] at e
    have hu1 : u = 1 := by
      by_contra h2
      rw [from_lt (lt_of_le_of_ne hu.2 h2)] at e
      exact OnePoint.infty_ne_coe _ e.symm
    rw [hu1]; exact clock_one h
  · rintro rfl
    refine ⟨h1, ?_⟩
    have := h.run 1 h1
    rwa [clock_one h, from_one ha] at this

/-- **A filling chord has no holes.** -/
theorem Full.noHoles (h : Full a) : a.path.noHoles := by
  intro s hs
  obtain ⟨T, hT, e⟩ := past h.nice hs
  rw [N15_1.trace_part _ le_rfl hs.1 hs.2.le, e]
  have hi : Function.Injective pt := OnePoint.coe_injective
  show IsConnected (pt '' QuantumZipper.H \ _)
  rw [← image_sdiff hi]
  exact (h.connected hT).image _ OnePoint.continuous_coe.continuousOn

end IGBlueprint.Lib.N33_1FinHo
