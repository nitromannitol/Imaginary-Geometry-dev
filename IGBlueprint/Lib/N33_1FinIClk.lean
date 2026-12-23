import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.SchrammWilson
import InteractingSLE.Spec.Ito.Loewner
import QuantumZipper.Proofs.Thm11.ForwardClock

/-!
# Node 33.1: the radial clock of an interior target

Along a chordal flow the log conformal radius at `u` decreases with speed `sp`. `ck` is its total decrease and `tm` the
inverse clock. When `ck` grows without bound before `u` is swallowed (`Blow`), `tm` is defined on all of `[0, ∞)`, is
strictly increasing and has the derivative `1/sp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd swallowTime)
open QuantumZipper.FwdClock (fwdLogCR)

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The decrease of the log conformal radius at `u`. -/
def ck (W : ℝ → ℝ) (u : ℂ) (t : ℝ) : ℝ := Real.log u.im - fwdLogCR W t u

/-- Its speed. -/
def sp (W : ℝ → ℝ) (u : ℂ) (t : ℝ) : ℝ := 4 * (fwdMap W t u).im ^ 2 / ‖fwdMap W t u‖ ^ 4

/-- The chordal time at which the log conformal radius has decreased by `s`. -/
def tm (W : ℝ → ℝ) (u : ℂ) (s : ℝ) : ℝ := sInf {t | 0 ≤ t ∧ (u ∈ fwdHull W t ∨ s ≤ ck W u t)}

/-- The conformal radius at `u` goes to zero before `u` is swallowed at `τ`. -/
structure Blow (W : ℝ → ℝ) (u : ℂ) (τ : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  mem : 0 < u.im
  live : ∀ t, 0 ≤ t → t < τ → u ∈ QuantumZipper.H \ fwdHull W t
  dead : ∀ t, τ ≤ t → u ∈ fwdHull W t
  big : ∀ M, ∃ t, 0 ≤ t ∧ t < τ ∧ M < ck W u t

variable {W : ℝ → ℝ} {u : ℂ} {τ : ℝ}

theorem ck_zero (hW : W 0 = 0) (h0 : u ∈ QuantumZipper.H \ fwdHull W 0) (hc : Continuous W) : ck W u 0 = 0 := by
  have h1 := InteractingSLE.Ito.fwdMap_eq_sub_add_integral hc le_rfl h0 (s := 0) ⟨le_rfl, le_rfl⟩
  have h2 : fwdMap W 0 u = u := by rw [h1, hW]; simp
  simp [ck, fwdLogCR, h2, logDerivFwd]

theorem ck_deriv (hc : Continuous W) {T : ℝ} (hT : 0 ≤ T) (hu : u ∈ QuantumZipper.H \ fwdHull W T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt (ck W u) (sp W u t) (Icc 0 T) t := by
  have h := QuantumZipper.FwdClock.hasDerivWithinAt_fwdLogCR hc hu.1
    (InteractingSLE.Ito.exists_isForwardSol_of_mem hT hu) ht
  refine (h.const_sub (Real.log u.im)).congr_deriv ?_
  unfold sp; ring

theorem sp_pos (hc : Continuous W) {T : ℝ} (hT : 0 ≤ T) (hu : u ∈ QuantumZipper.H \ fwdHull W T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : 0 < sp W u t := by
  have h1 := InteractingSLE.Ito.im_fwdMap_pos hc hT hu ht
  have h2 := InteractingSLE.Ito.fwdMap_ne_zero hc hT hu ht
  unfold sp
  have := norm_pos_iff.2 h2
  positivity

theorem ck_strict (hc : Continuous W) {T : ℝ} (hT : 0 ≤ T) (hu : u ∈ QuantumZipper.H \ fwdHull W T) :
    StrictMonoOn (ck W u) (Icc 0 T) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) (fun _ ht => (ck_deriv hc hT hu ht).continuousWithinAt)
    (fun _ ht => (ck_deriv hc hT hu (interior_subset ht)).mono interior_subset)
    (fun _ ht => sp_pos hc hT hu (interior_subset ht))

namespace Blow

variable (h : Blow W u τ)
include h

theorem pos : 0 < τ := by
  obtain ⟨t, h1, h2, -⟩ := h.big 0
  exact h1.trans_lt h2

theorem live_iff {t : ℝ} (ht : 0 ≤ t) : u ∉ fwdHull W t ↔ t < τ :=
  ⟨fun h1 => not_le.1 fun h2 => h1 (h.dead t h2), fun h1 => (h.live t ht h1).2⟩

theorem ck_zero : ck W u 0 = 0 := N33_1Fin.ck_zero h.zero (h.live 0 le_rfl h.pos) h.cont

theorem ck_strict {T : ℝ} (hT : 0 ≤ T) (hTτ : T < τ) : StrictMonoOn (ck W u) (Icc 0 T) :=
  N33_1Fin.ck_strict h.cont hT (h.live T hT hTτ)

theorem ck_cont {T : ℝ} (hT : 0 ≤ T) (hTτ : T < τ) : ContinuousOn (ck W u) (Icc 0 T) := fun _ ht =>
  (ck_deriv h.cont hT (h.live T hT hTτ) ht).continuousWithinAt

theorem ck_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < τ) : ck W u s < ck W u t :=
  h.ck_strict (hs.trans hst.le) ht ⟨hs, hst.le⟩ ⟨hs.trans hst.le, le_rfl⟩ hst

theorem exists_time {s : ℝ} (hs : 0 ≤ s) : ∃ t, 0 ≤ t ∧ t < τ ∧ ck W u t = s := by
  obtain ⟨T, h1, h2, h3⟩ := h.big s
  obtain ⟨t, ht, e⟩ := SW.surjOn_clock h1 (h.ck_cont h1 h2) h.ck_zero ⟨hs, h3.le⟩
  exact ⟨t, ht.1, ht.2.trans_lt h2, e⟩

theorem tm_ck {t : ℝ} (ht : 0 ≤ t) (htτ : t < τ) : tm W u (ck W u t) = t := by
  have e : {r | 0 ≤ r ∧ (u ∈ fwdHull W r ∨ ck W u t ≤ ck W u r)} = Ici t := by
    ext r
    constructor
    · rintro ⟨h0, h1⟩
      by_contra hn
      have hr : r < t := not_le.1 hn
      rcases h1 with h1 | h1
      · exact (h.live r h0 (hr.trans htτ)).2 h1
      · exact absurd h1 (not_le.2 (h.ck_lt h0 hr htτ))
    · intro (hr : t ≤ r)
      refine ⟨ht.trans hr, ?_⟩
      by_cases hrτ : r < τ
      · rcases hr.eq_or_lt with rfl | hr
        · exact Or.inr le_rfl
        · exact Or.inr (h.ck_lt ht hr hrτ).le
      · exact Or.inl (h.dead r (not_lt.1 hrτ))
  rw [tm, e, csInf_Ici]

theorem tm_spec {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tm W u s ∧ tm W u s < τ ∧ ck W u (tm W u s) = s := by
  obtain ⟨t, h1, h2, rfl⟩ := h.exists_time hs
  rw [h.tm_ck h1 h2]
  exact ⟨h1, h2, rfl⟩

theorem tm_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tm W u s := (h.tm_spec hs).1
theorem tm_lt {s : ℝ} (hs : 0 ≤ s) : tm W u s < τ := (h.tm_spec hs).2.1
theorem ck_tm {s : ℝ} (hs : 0 ≤ s) : ck W u (tm W u s) = s := (h.tm_spec hs).2.2

theorem tm_zero : tm W u 0 = 0 := by
  conv_lhs => rw [← h.ck_zero]
  exact h.tm_ck le_rfl h.pos

theorem alive {s : ℝ} (hs : 0 ≤ s) : u ∈ QuantumZipper.H \ fwdHull W (tm W u s) :=
  h.live _ (h.tm_nonneg hs) (h.tm_lt hs)

theorem tm_le_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : tm W u s ≤ t ↔ u ∈ fwdHull W t ∨ s ≤ ck W u t := by
  constructor
  · intro h1
    by_cases h2 : t < τ
    · right
      rcases h1.eq_or_lt with h1 | h1
      · rw [← h1, h.ck_tm hs]
      · have := h.ck_lt (h.tm_nonneg hs) h1 h2
        rw [h.ck_tm hs] at this
        exact this.le
    · exact Or.inl (h.dead t (not_lt.1 h2))
  · intro h1
    exact csInf_le ⟨0, fun r hr => hr.1⟩ ⟨ht, h1⟩

theorem tm_strict : StrictMonoOn (tm W u) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  by_contra hn
  have h1 := (h.ck_strict (h.tm_nonneg ha) (h.tm_lt ha)).monotoneOn
    ⟨h.tm_nonneg hb, not_lt.1 hn⟩ ⟨h.tm_nonneg ha, le_rfl⟩ (not_lt.1 hn)
  rw [h.ck_tm ha, h.ck_tm hb] at h1
  linarith

theorem tm_mem {S s : ℝ} (hs : s ∈ Icc 0 S) : tm W u s ∈ Icc 0 (tm W u S) :=
  ⟨h.tm_nonneg hs.1, h.tm_strict.monotoneOn hs.1 (hs.1.trans hs.2) hs.2⟩

theorem tm_cont : ContinuousOn (tm W u) (Ici 0) := by
  intro s (hs : 0 ≤ s)
  set S := s + 1
  have hS : 0 ≤ S := by linarith
  have h1 := SW.continuous_invClock (h.tm_nonneg hS) (h.ck_cont (h.tm_nonneg hS) (h.tm_lt hS))
    (h.ck_strict (h.tm_nonneg hS) (h.tm_lt hS)) h.ck_zero
  have e : ∀ r ∈ Icc 0 S, tm W u r = SW.invClock (ck W u) (tm W u S) r := fun r hr => by
    have := SW.invClock_clock (h.tm_nonneg hS) (h.ck_cont (h.tm_nonneg hS) (h.tm_lt hS))
      (h.ck_strict (h.tm_nonneg hS) (h.tm_lt hS)) h.ck_zero (h.tm_mem hr)
    rw [h.ck_tm hr.1] at this
    exact this.symm
  have h2 : ContinuousWithinAt (tm W u) (Icc 0 S) s :=
    h1.continuousWithinAt.congr e (e s ⟨hs, by linarith⟩)
  refine h2.mono_of_mem_nhdsWithin ?_
  have : Iio S ∈ 𝓝 s := Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with r h3 h4 using ⟨h3, h4.le⟩

theorem tm_deriv {S s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (tm W u) (sp W u (tm W u s))⁻¹ (Icc 0 S) s := by
  have hS : 0 ≤ S := hs.1.trans hs.2
  have hd := ck_deriv h.cont (h.tm_nonneg hS) (h.alive hS) (h.tm_mem hs)
  have hp := sp_pos h.cont (h.tm_nonneg hS) (h.alive hS) (h.tm_mem hs)
  have ht : Tendsto (tm W u) (𝓝[Icc 0 S] s) (𝓝[Icc 0 (tm W u S)] (tm W u s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(h.tm_cont s hs.1).mono fun _ hr => hr.1,
      eventually_mem_nhdsWithin.mono fun r hr => h.tm_mem hr⟩
  have h1 : HasFDerivWithinAt (ck W u)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hp.ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (Icc 0 (tm W u S)) (tm W u s) := by
    refine hd.hasFDerivWithinAt.congr_fderiv ?_
    ext; simp
  have h2 := h1.of_local_left_inverse ht hs (eventually_mem_nhdsWithin.mono fun r hr => h.ck_tm hr.1)
  refine h2.hasDerivWithinAt.congr_deriv ?_
  simp

end Blow

end IGBlueprint.Lib.N33_1Fin
