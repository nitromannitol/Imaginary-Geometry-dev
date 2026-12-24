import IGBlueprint.Lib.N51_1FinLaw
import IGBlueprint.Lib.N33_1FinISh
import IGBlueprint.Lib.N43_5FinDefs
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N30_2FinA2
import IGBlueprint.Lib.N40_4FinLoc
import IGBlueprint.Lib.N51_1FinCel
import IGBlueprint.Lib.N51_1FinTreLim
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N66_3FinTst

/-!
# Node 66.3: the kernel of the field given the radial past at a fixed time

`Ed`: from the field in the disc back to the field in the half-plane. `Rf`: the record of the radial past at the time `s` in the half-plane, with
the curve of the past and the mean. `kern_rad`: the field in the half-plane given this record.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin (dt ht tcs read_half Tame Ctx ctx hd_conf supp_dt res_cod trace_closed arc_stp)
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh dh_mem trn trn_harm)
open IGBlueprint.Lib.N43_5Fin (Kern harm_hvalue)
open IGBlueprint.Lib.N24_2Fin (cod measurable_cod decode_cod stp)
open IGBlueprint (radialTarget)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem mem_dW {z : ℂ} : z ∈ points dWin ↔ z ∈ D := by rw [N33_1Fin.points_dWin]

/-! ### From the disc to the half-plane -/

/-- The field in the half-plane from the field in the disc. -/
def Ed (K : ℝ) (hu : u ∈ H) (x : DiskField) : HField := (x - diskTargetField K u 0).comp (dt hu)

theorem ed_val (hu : u ∈ H) (x : DiskField) (φ : HTest) : Ed K hu x φ = x (dt hu φ) + -tcs K (dt hu φ) := by
  show x (dt hu φ) - diskTargetField K u 0 (dt hu φ) = _
  rw [read_half K hu]; show _ - (0 + _) = _; ring

theorem ed_inv (hu : u ∈ H) (g : HField) : Ed K hu (diskTargetField K u g) = g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [ed_val, read_half K hu]; ring

theorem ed_meas (hu : u ∈ H) : Measurable (Ed (K := K) hu) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun x : DiskField => Ed K hu x φ) = fun x => x (dt hu φ) + -tcs K (dt hu φ) := funext fun x => ed_val hu x φ
  rw [e]
  exact (LQGMetric.measurable_distOn_apply _).add_const _

theorem tcs_push (hu : u ∈ H) (φ : HTest) : tcs K (dt hu φ) = ∫ z, -(chi K * trn (hd u z)) * φ z := by
  have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (hd_conf hu) φ fun z => -chi K * trn z
  refine Eq.trans ?_ (h.trans (integral_congr_ae (ae_of_all _ fun z => by show -chi K * trn (hd u z) * φ z = _; ring)))
  rfl

theorem hd_diff (hu : u ∈ H) : DifferentiableOn ℂ (hd u) H := (hd_conf hu).1

theorem ed_open (hu : u ∈ H) {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) : IsOpen (dh u '' A) := by
  have e : dh u '' A = H ∩ hd u ⁻¹' A := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨dh_mem hu (hAD hp), by rw [mem_preimage, hd_dh hu (N33_1Fin.one_sub_ne (hAD hp))]; exact hp⟩
    · rintro ⟨hz, hz'⟩; exact ⟨_, hz', dh_hd hu (N51_1Fin.sub_star hu hz)⟩
  rw [e]; exact (hd_diff hu).continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA

/-- **Harmonic means.** -/
theorem ed_harm (hu : u ∈ H) {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) {x : DiskField} (h : HarmonicDist x A) :
    HarmonicDist (Ed K hu x) (dh u '' A) ∧ ∀ g, Harmonic A g → Represents x A g → ∀ p ∈ A, hvalue (Ed K hu x) (dh u p) = g p + chi K * trn p := by
  have hopen := ed_open hu hA hAD
  have hsub : dh u '' A ⊆ H := by rintro _ ⟨p, hp, rfl⟩; exact dh_mem hu (hAD hp)
  have hback : MapsTo (hd u) (dh u '' A) A := by
    rintro _ ⟨p, hp, rfl⟩; rw [hd_dh hu (N33_1Fin.one_sub_ne (hAD hp))]; exact hp
  have key : ∀ g, Harmonic A g → Represents x A g → Harmonic (dh u '' A) (fun z => g (hd u z) + chi K * trn (hd u z)) ∧
      Represents (Ed K hu x) (dh u '' A) fun z => g (hd u z) + chi K * trn (hd u z) := by
    intro g g1 g2
    have ha : ∀ z ∈ dh u '' A, AnalyticAt ℂ (hd u) z := fun z hz => (hd_diff hu).analyticAt (QuantumZipper.isOpen_H.mem_nhds (hsub hz))
    have b1 : Harmonic (dh u '' A) fun z => g (hd u z) := fun z hz => N4_1.harmonicAt_comp (g1 _ (hback hz)) (ha z hz)
    have b2 : Harmonic (dh u '' A) fun z => trn (hd u z) := fun z hz => N4_1.harmonicAt_comp (trn_harm _ (hAD (hback hz))) (ha z hz)
    refine ⟨b1.add (InteractingSLE.Impl.harmonicOnNhd_const_mul (chi K) b2), fun φ hφ => ?_⟩
    have hs : tsupport (dt hu φ : ℂ → ℝ) ⊆ A := by
      refine (supp_dt hu φ).trans ?_
      rintro _ ⟨z, hz, rfl⟩; exact hback (hφ hz)
    have i1 := int_on hopen hφ fun z hz => (b1 z hz).1.continuousAt.continuousWithinAt
    have i2 := int_on hopen hφ fun z hz => ((InteractingSLE.Impl.harmonicOnNhd_const_mul (chi K) b2) z hz).1.continuousAt.continuousWithinAt
    have e1 : ∫ z, g z * dt hu φ z = ∫ z, g (hd u z) * φ z := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (hd_conf hu) φ g
    have i3 : Integrable fun z => -(-(chi K * trn (hd u z)) * φ z) := by
      refine i2.congr (ae_of_all _ fun z => ?_)
      show chi K * trn (hd u z) * φ z = -(-(chi K * trn (hd u z)) * φ z); ring
    rw [ed_val, g2 _ hs, tcs_push hu, e1, ← integral_neg, ← integral_add i1 i3]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  obtain ⟨g, g1, g2⟩ := h
  refine ⟨⟨_, (key g g1 g2).1, (key g g1 g2).2⟩, fun g g1 g2 p hp => ?_⟩
  rw [N26_2.hvalue_eq (U := hWin) hopen hsub (key g g1 g2).1 (key g g1 g2).2 ⟨p, hp, rfl⟩, hd_dh hu (N33_1Fin.one_sub_ne (hAD hp))]

/-- The Green form. -/
theorem ed_cov (hu : u ∈ H) {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) (φ : HTest) :
    greenCov A (dt hu φ) (dt hu φ) = greenCov (dh u '' A) φ φ := by
  have hopen := ed_open hu hA hAD
  have hsub : dh u '' A ⊆ H := by rintro _ ⟨p, hp, rfl⟩; exact dh_mem hu (hAD hp)
  let O : TopologicalSpace.Opens ℂ := ⟨dh u '' A, hopen⟩
  let Q : TopologicalSpace.Opens ℂ := ⟨A, hA⟩
  have hb : IsConformalBijection (hd u) O Q := by
    refine ⟨(hd_diff hu).mono hsub, ?_, (hd_conf hu).2.injOn.mono hsub, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; show hd u _ ∈ A; rw [hd_dh hu (N33_1Fin.one_sub_ne (hAD hp))]; exact hp
    · intro p hp; exact ⟨_, ⟨p, hp, rfl⟩, hd_dh hu (N33_1Fin.one_sub_ne (hAD hp))⟩
  exact N21_1Pair.covariance_conformal_subdomain (hd_conf hu) (O := O) (Q := Q) hsub hb φ φ

end IGBlueprint.Lib.N66_3Fin
