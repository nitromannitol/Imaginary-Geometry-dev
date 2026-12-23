import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.Stm48_1
import IGBlueprint.Lib.N48_1FinGiv

/-!
# Node 48.1: reversal of a lower block

`n48_1_gen`: the statement for each filling which is measurable, from which the field is recovered, and which is the contour in the disks
of the future (`Filled`), from 34.4 alone. `dev48_1_of`: the statement from 34.4 and 36.2; of 36.2 only the
first clause is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin (wls Open34_4)

variable {K : ℝ} {z : ℂ}

/-- The event that the open side contains `w`. -/
theorem open_null {k : ℝ} (hk : flowing k) {L R : PlaneField → Ray} (h : N36_2Fin.Two k z L R) (e : Side) (w : ℂ) :
    NullMeasurableSet {g | w ∈ points ((ctr k g).openSide z e)} (plaw (sd k)) := by
  obtain ⟨h1, ψ, hψ, hψe⟩ := (N32_3Fin.n32_3 k (plaw (sd k)) z id L R hk (isProb_plaw (good hk)) h.1 h.2).2.2.2.2.1 e
  have hm : MeasurableSet {V : Window | w ∈ points V} := by
    simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := w))
  refine (h1.nullMeasurableSet_preimage (hψ hm)).congr ?_
  filter_upwards [hψe] with h hh
  refine propext ?_
  show w ∈ points (ψ (wls (L h) (R h))) ↔ w ∈ points ((ctr k h).openSide z e)
  exact iff_of_eq (congrArg (fun V => w ∈ points V) hh)

/-- **Clean disks occur.** -/
theorem cleanStep : CleanStep := by
  intro h4 Ω _ K P z h L R hK hP hl hr
  have hk := N36_2Fin.flw hK.1
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have hc := (h4 (dual K) P z h L R (dual_wide hK) hk.2 hP hl hr).1.mono fun _ h => h.2 .left
  rw [N36_2Fin.per hk] at hl hr
  exact clean_pos hk (dual_wide hK) hF hl hr hc

/-- **The assembly**: from the space of the plane fields to each sample space. -/
theorem lower_of (h4 : Open34_4) (s2 : BlockStep) (s3 : GivenStep) (s4 : CleanStep) {G : HGraph} (hK : narrow K) (hG : Filled K G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hP : IsProbabilityMeasure P) {h : Ω → PlaneField} {L R : Ω → Ray}
    (hl : ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L)
    (hr : ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R) :
    lowerG K G P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h) := by
  have hk := N36_2Fin.flw hK.1
  obtain ⟨L₀, a1, hh, a2⟩ := N36_2Fin.exists_pull hk hl
  obtain ⟨R₀, b1, -, b2⟩ := N36_2Fin.exists_pull hk hr
  have eZ : ∀ᵐ x ∂P, wallData L₀ R₀ (h x) = wallData L R x := by
    filter_upwards [a2, b2] with x e1 e2
    show wls (L₀ (h x)) (R₀ (h x)) = wls (L x) (R x)
    rw [e1, e2]
  have eS : ∀ᵐ x ∂P, wallSection (dual K) L₀ id (h x) = wallSection (dual K) L h x := by
    filter_upwards [a2] with x e1
    show (L₀ (h x)).groundField _ (h x) = (L x).groundField _ (h x)
    rw [e1]
  refine ⟨?_, fun w => ?_, s4 h4 K P z h L R hK hP hl hr⟩
  · filter_upwards [pull_ae hh (s2 h4 K G hK hG z L₀ R₀ ⟨a1, b1⟩), eZ, eS] with x H e1 e2
    rw [e1, e2] at H
    exact H
  · obtain ⟨H1, H2⟩ := s3 h4 K G hK hG z L₀ R₀ ⟨a1, b1⟩ w
    have hQ : (P.restrict {x | w ∈ points (((ordinaryContour (dual K) ∘ h) x).openSide z .left)}).map h =
        (plaw (sd (dual K))).restrict {g | w ∈ points ((ctr (dual K) g).openSide z .left)} :=
      N30_2FinA2.restrict_pull hh.1 hh.2 (open_null hk ⟨a1, b1⟩ .left w) (ae_of_all _ fun _ => Iff.rfl)
    have eZ' := ae_restrict_of_ae (s := {x | w ∈ points (((ordinaryContour (dual K) ∘ h) x).openSide z .left)}) eZ
    have eS' := ae_restrict_of_ae (s := {x | w ∈ points (((ordinaryContour (dual K) ∘ h) x).openSide z .left)}) eS
    refine ⟨N30_2FinA2.recovers_pull hh.1.restrict hQ H1 eZ' ?_, ?_⟩
    · filter_upwards [eZ'] with x e1
      rw [e1]
    · rw [← hQ] at H2
      refine RMk.given_congr (N73_1Fin.given_pull hh.1.restrict H2) ?_ ?_
      · filter_upwards [eZ', eS'] with x e1 e2
        simp only [Function.comp_apply]
        rw [e1, e2]; rfl
      · filter_upwards [eZ', eS'] with x e1 e2
        simp only [Function.comp_apply]
        rw [e1, e2]; rfl

/-- **48.1 for each filling**, from 34.4. -/
theorem n48_1_gen (h4 : Open34_4) (G : ℝ → HGraph) (hG : ∀ K, narrow K → Filled K (G K)) : For48_1 G :=
  fun K _ _ _ _ _ hK hP hl hr => ⟨realStep K _ hK (hG K hK), lower_of h4 blockStep givenStep cleanStep hK (hG K hK) hP hl hr⟩

/-- **Node 48.1**, from 34.4 and 36.2. -/
theorem dev48_1_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Dev48_1 :=
  n48_1_gen h34 N36_2Fin.plainFill fun K hK => by
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h36 K hK.1
    exact ⟨h1.1, h1.2.1, h2⟩

end IGBlueprint.Lib.N48_1Fin
