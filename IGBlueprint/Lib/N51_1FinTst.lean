import IGBlueprint.Lib.N51_1FinHar
import IGBlueprint.Lib.N11_1RepReadTst
import IGBlueprint.Lib.N9_5FinFib
import IGBlueprint.Lib.N24_2FinRest

/-!
# Node 51.1: tests in the disc and in the half-plane

`dt`, `ht` move the tests between the half-plane and the disc of the target `u`. `eq_tst`, `eq_dt`: two fields which agree on the tests
of the countable family `tst` with support in an open set agree on all tests with support there. `unsg_congr`: the unsigned field reads
the field in the domain of the target only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh)
open IGBlueprint.Lib.N11_1Rep (Tix tst exists_tst)
open IGBlueprint.Lib.N24_2Fin (exists_push rechart_congr)

variable {u : ℂ}

theorem hd_conf (hu : u ∈ H) : IsConformalBijection (hd u) hWin dWin := by
  have hD : ∀ {z}, z ∈ points dWin ↔ z ∈ D := fun {z} => by rw [N33_1Fin.points_dWin]
  refine ⟨fun z hz => (hasDerivAt_hd (sub_star hu hz)).differentiableAt.differentiableWithinAt,
    fun z hz => hD.2 (N33_1Fin.mem_D.2 (hd_lt hu hz)), fun a ha b hb h => ?_, fun y hy => ?_⟩
  · rw [← dh_hd hu (sub_star hu ha), h, dh_hd hu (sub_star hu hb)]
  · exact ⟨dh u y, N33_1Fin.dh_mem hu (hD.1 hy), hd_dh hu (N33_1Fin.one_sub_ne (hD.1 hy))⟩

theorem dh_conf (hu : u ∈ H) : IsConformalBijection (localCoord (diskToHalf u)) dWin hWin := by
  have hD : ∀ {z}, z ∈ points dWin ↔ z ∈ D := fun {z} => by rw [N33_1Fin.points_dWin]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun a ha b hb h => ?_, fun y hy => ?_⟩
  · exact ((N33_1Fin.hasDerivAt_dh (N33_1Fin.one_sub_ne (hD.1 hz))).congr_of_eventuallyEq
      (N33_1Fin.eventuallyEq_dh (hD.1 hz))).differentiableAt.differentiableWithinAt
  · rw [N33_1Fin.localCoord_diskToHalf (hD.1 hz)]; exact N33_1Fin.dh_mem hu (hD.1 hz)
  · rw [N33_1Fin.localCoord_diskToHalf (hD.1 ha), N33_1Fin.localCoord_diskToHalf (hD.1 hb)] at h
    exact N33_1Fin.injOn_dh hu (hD.1 ha) (hD.1 hb) h
  · have h1 : hd u y ∈ D := N33_1Fin.mem_D.2 (hd_lt hu hy)
    exact ⟨hd u y, hD.2 h1, by rw [N33_1Fin.localCoord_diskToHalf h1]; exact dh_hd hu (sub_star hu hy)⟩

/-- A test of the half-plane, moved to the disc of the target. -/
def dt (hu : u ∈ H) : HTest →L[ℝ] DiskTest := confPushTest (hd_conf hu)

/-- A test of the disc, moved to the half-plane. -/
def ht (hu : u ∈ H) : DiskTest →L[ℝ] HTest := confPushTest (dh_conf hu)

theorem supp_dt (hu : u ∈ H) (φ : HTest) : tsupport (dt hu φ : ℂ → ℝ) ⊆ hd u '' tsupport (φ : ℂ → ℝ) :=
  InteractingSLE.WangWu.tsupport_confPushTest_subset (hd_conf hu) φ

theorem supp_ht (hu : u ∈ H) (ψ : DiskTest) : tsupport (ht hu ψ : ℂ → ℝ) ⊆ dh u '' tsupport (ψ : ℂ → ℝ) := by
  refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (dh_conf hu) ψ).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have h : z ∈ D := N33_1Fin.points_dWin ▸ ψ.tsupport_subset hz
  exact ⟨z, hz, (N33_1Fin.localCoord_diskToHalf h).symm⟩

theorem in_H (φ : HTest) {z : ℂ} (h : z ∈ tsupport (φ : ℂ → ℝ)) : z ∈ H := φ.tsupport_subset h
theorem in_D (ψ : DiskTest) {z : ℂ} (h : z ∈ tsupport (ψ : ℂ → ℝ)) : z ∈ D := N33_1Fin.points_dWin ▸ ψ.tsupport_subset h

theorem chain_der (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) : deriv (localCoord (diskToHalf u)) (hd u z) * deriv (hd u) z = 1 := by
  have h1 : hd u z ∈ D := N33_1Fin.mem_D.2 (hd_lt hu hz)
  have h2 := (N33_1Fin.hasDerivAt_dh (u := u) (N33_1Fin.one_sub_ne h1)).congr_of_eventuallyEq (N33_1Fin.eventuallyEq_dh h1)
  have h3 := hasDerivAt_hd (sub_star hu hz)
  have h4 : (localCoord (diskToHalf u) ∘ hd u) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_H.mem_nhds hz] with y hy
    show localCoord (diskToHalf u) (hd u y) = y
    rw [N33_1Fin.localCoord_diskToHalf (N33_1Fin.mem_D.2 (hd_lt hu hy)), dh_hd hu (sub_star hu hy)]
  have h5 := (h2.comp z h3).unique ((hasDerivAt_id z).congr_of_eventuallyEq h4)
  rw [h2.deriv, h3.deriv]; exact h5

theorem ht_dt (hu : u ∈ H) (φ : HTest) : ht hu (dt hu φ) = φ := by
  refine DFunLike.ext _ _ fun z => ?_
  by_cases hz : z ∈ H
  · have h1 : hd u z ∈ points dWin := (hd_conf hu).2.mapsTo hz
    have h2 := N9_5Fin.confPush_val (dh_conf hu) (dt hu φ) h1
    have h3 := N9_5Fin.confPush_val (hd_conf hu) φ hz
    have e : localCoord (diskToHalf u) (hd u z) = z := by
      rw [N33_1Fin.localCoord_diskToHalf (N33_1Fin.mem_D.2 (hd_lt hu hz)), dh_hd hu (sub_star hu hz)]
    rw [e] at h2
    have h4 := congrArg (fun c => ‖c‖ ^ 2) (chain_der hu hz)
    simp only [norm_mul, mul_pow, norm_one, one_pow] at h4
    calc ht hu (dt hu φ) z = ht hu (dt hu φ) z * (‖deriv (localCoord (diskToHalf u)) (hd u z)‖ ^ 2 * ‖deriv (hd u) z‖ ^ 2) := by
          rw [h4, mul_one]
      _ = dt hu φ (hd u z) * ‖deriv (hd u) z‖ ^ 2 := by rw [← mul_assoc]; exact congrArg (· * _) h2
      _ = φ z := h3
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (in_H _ h), image_eq_zero_of_notMem_tsupport fun h => hz (in_H _ h)]

theorem dt_ht (hu : u ∈ H) (ψ : DiskTest) : dt hu (ht hu ψ) = ψ := by
  refine DFunLike.ext _ _ fun y => ?_
  by_cases hy : y ∈ D
  · have h0 : dh u y ∈ H := N33_1Fin.dh_mem hu hy
    have e1 : hd u (dh u y) = y := hd_dh hu (N33_1Fin.one_sub_ne hy)
    have h2 := N9_5Fin.confPush_val (hd_conf hu) (ht hu ψ) h0
    have h3 := N9_5Fin.confPush_val (dh_conf hu) ψ (N33_1Fin.points_dWin ▸ hy : y ∈ points dWin)
    rw [N33_1Fin.localCoord_diskToHalf hy] at h3
    rw [e1] at h2
    have h4 := congrArg (fun c => ‖c‖ ^ 2) (chain_der hu h0)
    rw [e1] at h4
    simp only [norm_mul, mul_pow, norm_one, one_pow] at h4
    calc dt hu (ht hu ψ) y = dt hu (ht hu ψ) y * (‖deriv (localCoord (diskToHalf u)) y‖ ^ 2 * ‖deriv (hd u) (dh u y)‖ ^ 2) := by
          rw [h4, mul_one]
      _ = (dt hu (ht hu ψ) y * ‖deriv (hd u) (dh u y)‖ ^ 2) * ‖deriv (localCoord (diskToHalf u)) y‖ ^ 2 := by ring
      _ = ht hu ψ (dh u y) * ‖deriv (localCoord (diskToHalf u)) y‖ ^ 2 := congrArg (· * _) h2
      _ = ψ y := h3
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (in_D _ h), image_eq_zero_of_notMem_tsupport fun h => hy (in_D _ h)]

/-- The constant of a test in the field of the target. -/
def tcs (K : ℝ) (ψ : DiskTest) : ℝ := ∫ z, -chi K * (π / 2 - 2 * (1 - z).arg) * ψ z

theorem read_disk (K : ℝ) (hu : u ∈ H) (g : HField) (ψ : DiskTest) : diskTargetField K u g ψ = g (ht hu ψ) + tcs K ψ :=
  N9_5Fin.pull_eq (dh_conf hu) (by rw [N33_1Fin.points_dWin]; exact continuousOn_const.mul N33_1Fin.continuousOn_turn) g ψ

theorem read_half (K : ℝ) (hu : u ∈ H) (g : HField) (φ : HTest) : diskTargetField K u g (dt hu φ) = g φ + tcs K (dt hu φ) := by
  rw [read_disk K hu, ht_dt]

/-! ### The countable family -/

/-- **Fields are determined on an open set by the countable family.** -/
theorem eq_tst {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ H) {g g' : HField}
    (h : ∀ i : Tix, tsupport (tst i) ⊆ U → g (tst i) = g' (tst i)) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ U) : g φ = g' φ := by
  obtain ⟨C, -, hCU, -, j, hj, ht⟩ := exists_tst hU hUH hφ
  have h1 := (g.continuous.tendsto φ).comp ht
  have h2 := (g'.continuous.tendsto φ).comp ht
  exact tendsto_nhds_unique (h1.congr fun i => h (j i) ((hj i).trans hCU)) h2

theorem eq_dt (hu : u ∈ H) {V : Set ℂ} (hV : IsOpen V) {h h' : DiskField}
    (he : ∀ i : Tix, tsupport (dt hu (tst i) : ℂ → ℝ) ⊆ V → h (dt hu (tst i)) = h' (dt hu (tst i))) {ψ : DiskTest}
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ V) : h ψ = h' ψ := by
  have hU : IsOpen (H ∩ hd u ⁻¹' V) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hasDerivAt_hd (sub_star hu hz)).continuousAt.continuousWithinAt) isOpen_H hV
  have h1 : tsupport (ht hu ψ : ℂ → ℝ) ⊆ H ∩ hd u ⁻¹' V := by
    refine (supp_ht hu ψ).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨N33_1Fin.dh_mem hu (in_D ψ hz), ?_⟩
    show hd u (dh u z) ∈ V
    rw [hd_dh hu (N33_1Fin.one_sub_ne (in_D ψ hz))]; exact hψ hz
  obtain ⟨C, -, hCU, -, j, hj, ht'⟩ := exists_tst hU inter_subset_left h1
  have h2 : Tendsto (fun i => dt hu (tst (j i))) atTop (𝓝 ψ) := by
    have := ((dt hu).continuous.tendsto _).comp ht'
    rwa [dt_ht hu ψ] at this
  have h3 := (h.continuous.tendsto ψ).comp h2
  have h4 := (h'.continuous.tendsto ψ).comp h2
  refine tendsto_nhds_unique (h3.congr fun i => he (j i) ((supp_dt hu _).trans ?_)) h4
  rintro _ ⟨z, hz, rfl⟩
  exact (hCU (hj i hz)).2

/-! ### The unsigned field reads the domain of the target only -/

theorem rechart_read {r r' : Radial} {t : ℝ≥0} (hr : r ∈ N21_3.Cset) (hi : r.inv t = r'.inv t) (σ : ℝ) {h h' : DiskField}
    (he : ∀ ψ : DiskTest, tsupport (ψ : ℂ → ℝ) ⊆ r.dom t → h ψ = h' ψ) : r.rechart 0 σ 0 t h = r'.rechart 0 σ 0 t h' := by
  rw [← rechart_congr hi 0 σ 0 h']
  obtain ⟨P, h1, h2, -⟩ := exists_push hr 0 σ 0 t
  refine N25_2.fld_ext fun φ => ?_
  rw [h2, h2, he (P φ)]
  have := h1 0 φ (fun z hz => (N24_2Fin.dom_zero (r.rest t).W).symm.subset (in_D φ hz))
  rwa [add_zero] at this

end IGBlueprint.Lib.N51_1Fin
