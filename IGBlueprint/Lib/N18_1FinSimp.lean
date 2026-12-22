import IGBlueprint.Lib.N18_1FinSweep
import IGBlueprint.Lib.N25_6FinHar
import InteractingSLE.Spec.Supplement.SB2WeOrig
import InteractingSLE.Spec.ZhanGT4.CollarBoundary

/-!
# Node 18.1: the flow of the tail of a simple trace

For a simple approximation, the hulls after the time `q`, in the chart of `q`, are the tail itself.
Real points other than the origin never die, and the angle of the flow seen from a real point has the
expected boundary values.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive cmpErr near_of_sol alive_H)

namespace IGBlueprint.Lib.N18_1Fin

/-- Boundary values of the angle of the flow at a living real point. -/
theorem flow_near {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) {y c : ℝ} (hy : Alive V (y : ℂ) t)
    (hc : c ≠ (fwdMap V t y).re) : Tendsto (fun ζ => arg (fwdMap V t ζ - c)) (𝓝[H] (y : ℂ))
      (𝓝 (if (fwdMap V t y).re < c then π else 0)) := by
  obtain ⟨v, hv⟩ := hy
  have e1 : v t = fwdMap V t y := (InteractingSLE.fwdMap_eq_of_isForwardSol hV hv ⟨ht, le_rfl⟩).symm
  have e2 : fwdMap V t y = ((fwdMap V t y).re : ℂ) :=
    Complex.ext (by simp) (by simp [GB7a.im_fwdMap_real_eq_zero hV hv ⟨ht, le_rfl⟩])
  have h1 := InteractingSLE.tendsto_fwdMap_of_isForwardSol hV ht hv
  rw [e1, e2] at h1
  have h2 : Tendsto (fwdMap V t) (𝓝[H] (y : ℂ)) (𝓝[H] ((fwdMap V t y).re : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, (InteractingSLE.ZhanGT4.eventually_not_mem_fwdHull hV ht hv).mono
      fun ζ hζ => QuantumZipper.FwdHolo.mapsTo_fwdMap hV ht hζ⟩
  exact (arg_near hc).comp h2

/-- The angle of the flow is harmonic off the hull. -/
theorem flow_harm {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) {ζ : ℂ} (hζ : ζ ∈ H \ fwdHull V t) :
    InnerProductSpace.HarmonicAt (fun v => arg (fwdMap V t v - c)) ζ := by
  refine arg_harm (f := fun v => fwdMap V t v - c) ?_ ?_
  · exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hV ht).analyticAt
      ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hV ht).mem_nhds hζ)).sub analyticAt_const
  · have : 0 < (fwdMap V t ζ).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hV ht hζ
    simpa using this

/-- Points close to an unswallowed point have close trajectories, for close drivers. -/
theorem sol_near {W : ℝ → ℝ} (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : z ∈ H \ fwdHull W q) {r : ℝ}
    (hr : 0 < r) : ∃ r₀, 0 < r₀ ∧ ∀ W' : ℝ → ℝ, Continuous W' → (∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ r₀) →
      ∀ y, dist y z < r₀ → y ∈ H \ fwdHull W' q ∧
        ∀ s ∈ Icc (0 : ℝ) q, dist (fwdMap W' s y) (fwdMap W s z) < r := by
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hq hz.1 hz.2
  obtain ⟨δ₀, hδ₀, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hq hv
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlow' : ∀ t ∈ Icc (0 : ℝ) q, 4 * δ ≤ ‖v t‖ := fun t ht => by
    have := hlow t ht; rw [hδ]; linarith
  have hcont : Continuous fun p : ℝ × ℝ => cmpErr δ q p.1 p.2 := by unfold cmpErr; fun_prop
  have h0 : cmpErr δ q 0 0 = 0 := by simp [cmpErr]
  have hev := (hcont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).eventually (gt_mem_nhds
    (show cmpErr δ q 0 0 < min (2 * δ) r by rw [h0]; positivity))
  obtain ⟨e₀, he₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨e₁, he₁, hH⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z hz.1
  refine ⟨min (min (e₀ / 2) δ) e₁, by positivity, fun W' hW' hWW y hy => ?_⟩
  set ε := min (min (e₀ / 2) δ) e₁ with hε
  have hε0 : 0 < ε := by positivity
  have hle1 : ε ≤ e₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : ε ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hyH : y ∈ H := hH (hy.trans_le (min_le_right _ _))
  have h3 : cmpErr δ q ‖z - y‖ ε < min (2 * δ) r := by
    refine hball (y := (‖z - y‖, ε)) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm, dist_comm]; linarith
    · rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith
  have hal := alive_H hW hW' hv hq hδ0 hlow' hWW hle2 (h3.trans_le (min_le_left _ _)) hyH
  obtain ⟨v', hv'⟩ := id hal
  refine ⟨⟨hyH, hal.notMem hW' hq⟩, fun s hs => ?_⟩
  have h4 := near_of_sol hv hv' hq le_rfl hδ0 hlow' hWW hle2 (h3.trans_le (min_le_left _ _)) s hs
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW' hv' hs,
    InteractingSLE.fwdMap_eq_of_isForwardSol hW hv hs, dist_comm, dist_eq_norm]
  exact h4.trans_lt (h3.trans_le (min_le_right _ _))

/-- Points close to an unswallowed point have close images, for close drivers. -/
theorem map_near {W : ℝ → ℝ} (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : z ∈ H \ fwdHull W q) {r : ℝ}
    (hr : 0 < r) : ∃ r₀, 0 < r₀ ∧ ∀ W' : ℝ → ℝ, Continuous W' → (∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ r₀) →
      ∀ y, dist y z < r₀ → y ∈ H \ fwdHull W' q ∧ dist (fwdMap W' q y) (fwdMap W q z) < r := by
  obtain ⟨r₀, hr₀, h⟩ := sol_near hW hq hz hr
  exact ⟨r₀, hr₀, fun W' hW' hWW y hy => ⟨(h W' hW' hWW y hy).1, (h W' hW' hWW y hy).2 q ⟨hq, le_rfl⟩⟩⟩

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

theorem shift_hull (n : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    fwdHull (shiftDrive (Wn n) q) t = tail (Wn n) q '' Ioc 0 t := by
  have hT := tail_trace (A.tr n) (A.hW n) (A.hW0 n) hq
  rw [hT.2.2 t ht]
  refine fillH_image_eq_of_le (S := t) (hT.2.1.mono Icc_subset_Ici_self) ?_ hT.1
    (fun u hu => A.tail_H n hq hu.1) ht le_rfl
  intro u hu u' hu' h
  have h1 := congrArg (bext (Wn n) q) h
  rw [tail_bext (A.tr n) (A.hW n) (A.hW0 n) hq hu.1, tail_bext (A.tr n) (A.hW n) (A.hW0 n) hq hu'.1] at h1
  have := A.inj n (show q + u ∈ Ici 0 from add_nonneg hq hu.1) (show q + u' ∈ Ici 0 from add_nonneg hq hu'.1) h1
  linarith

theorem shift_out (n : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) {ζ : ℂ} (hζ : ζ ∈ H)
    (h : ∀ u, 0 ≤ u → tail (Wn n) q u ≠ ζ) : ζ ∈ H \ fwdHull (shiftDrive (Wn n) q) t := by
  refine ⟨hζ, ?_⟩
  rw [A.shift_hull n hq ht]
  rintro ⟨u, hu, he⟩
  exact h u hu.1.le he

theorem shift_cont (n : ℕ) (q : ℝ) : Continuous (shiftDrive (Wn n) q) :=
  QuantumZipper.RS.continuous_shiftDrive (A.hW n) q

theorem shift_alive (n : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) {x : ℝ} (hx : x ≠ 0) :
    Alive (shiftDrive (Wn n) q) (x : ℂ) t := by
  have hT := tail_trace (A.tr n) (A.hW n) (A.hW0 n) hq
  refine Alive.of_real (A.shift_cont n q) (by rw [shiftDrive_zero]; exact hx) ht fun h => ?_
  rw [A.shift_hull n hq ht] at h
  have h1 := closure_minimal (image_mono Ioc_subset_Icc_self) (hT.isCompact_image t).isClosed h
  obtain ⟨u, hu, he⟩ := h1
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, tail_zero (Wn n) (A.hW n)] at he
    exact hx (by exact_mod_cast he.symm)
  · have h2 : 0 < (tail (Wn n) q u).im := A.tail_H n hq h0
    rw [he] at h2
    simp at h2

/-- The flow of the approximation splits at `q`. -/
theorem map_add (n : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) {y : ℂ} (hy : y ∈ H \ fwdHull (Wn n) (q + t)) :
    fwdMap (Wn n) (q + t) y = fwdMap (shiftDrive (Wn n) q) t (fwdMap (Wn n) q y) :=
  QuantumZipper.fwdMap_add (A.hW n) hy.1 hq ht
    (QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull (add_nonneg hq ht) hy.1 hy.2)

theorem map_out (n : ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) {y : ℂ} (hy : y ∈ H \ fwdHull (Wn n) q) :
    y ∈ H \ fwdHull (Wn n) (q + t) ↔ fwdMap (Wn n) q y ∈ H \ fwdHull (shiftDrive (Wn n) q) t := by
  have h1 := QuantumZipper.fwdHull_add_diff (A.hW n) (t := q) (s := t) hq ht
  have h2 := Set.ext_iff.1 h1 y
  have h3 := QuantumZipper.FwdHolo.mapsTo_fwdMap (A.hW n) hq hy
  constructor
  · intro h
    refine ⟨h3, fun hc => h.2 (h2.2 ⟨hy, hc⟩).1⟩
  · intro h
    exact ⟨hy.1, fun hc => h.2 (h2.1 ⟨hc, hy.2⟩).2⟩

end Appr

end IGBlueprint.Lib.N18_1Fin
