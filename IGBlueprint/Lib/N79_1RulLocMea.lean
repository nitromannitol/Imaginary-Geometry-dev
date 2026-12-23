import IGBlueprint.Lib.N79_1RulLawPts
import IGBlueprint.Lib.N79_1RulLawOff
import IGBlueprint.Lib.N79_1GwgInv
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.GaTransport79

/-!
# `LocStep`: the window off a curve is a Borel function of the curve

`strip_of_region`: only points of the open strip are read in the region of the cut. `measurable_offWindow`, `measurable_seenOff`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law LQGMetric
open IGBlueprint.Lib.N79_1PosSta (E map_facts)

variable {I : AnnularCut}

theorem strip_of_region (hI : I.marked) {w : ℂ} (hw : I.logPoint w ∈ I.region) : w ∈ I.openStrip := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  by_contra hn
  have hn' : ¬ (0 < w.re ∧ w.re < I.modulus) := hn
  by_cases h0 : w.re = 0
  · refine hw.2 fun h => connectedComponentIn_subset _ _ h ((QGrow.strip_facts I hI).edge w h0)
  by_cases h1 : w.re = I.modulus
  · exact N79_1Gwg.outer_off hI h1 hw.1
  refine N78_Member.pole_notMem_region I hI (?_ : pole ∈ I.outer.region)
  have hfit := hI.2.2.2.2.2.2.2.2.2.1
  have hcl : closure (pt '' AnnularCut.ring I.modulus) ⊆ pt '' {z : ℂ | Real.exp (-I.modulus) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    have hc : IsCompact {z : ℂ | Real.exp (-I.modulus) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩) (hc.image OnePoint.continuous_coe).isClosed
  have h2 : pt (Complex.exp (w - (I.modulus : ℂ))) ∉ closure (pt '' AnnularCut.ring I.modulus) := fun h => by
    obtain ⟨z, hz, e⟩ := hcl h
    rw [OnePoint.coe_injective e] at hz
    obtain ⟨h3, h4⟩ := hz
    have e1 : (w - (I.modulus : ℂ)).re = w.re - I.modulus := by simp
    rw [Complex.norm_exp, e1] at h3 h4
    rw [Real.exp_le_exp] at h3
    rw [Real.exp_le_one_iff] at h4
    exact hn' ⟨lt_of_le_of_ne (by linarith) (Ne.symm h0), lt_of_le_of_ne (by linarith) h1⟩
  have h5 : I.logPoint w = pole := hfit _ h2
  rw [← h5]; exact hw.1

/-- An open part of the window is off the curve when the curve does not meet the points which are read there. -/
theorem sub_off {G : Set ℂ} (hG : IsOpen G) (hGU : G ⊆ points I.window) (A : Curve) :
    G ⊆ points (off I A) ↔ ∀ v ∈ A.trace, I.logPoint (value v) ∉ pt '' G := by
  constructor
  · rintro h v hv ⟨z, hz, e⟩
    exact (interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' A.trace)) (h hz) : pt z ∈ I.region \ (I.logPoint ∘ value) '' A.trace).2 ⟨v, hv, e.symm⟩
  · refine fun h => interior_maximal (fun z hz => ⟨interior_subset (s := pt ⁻¹' I.region) (hGU hz), ?_⟩) hG
    rintro ⟨v, hv, e⟩
    exact h v hv ⟨z, hz, e.symm⟩

theorem measurable_offWindow (hI : I.marked) : Measurable (off I) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  by_cases hGU : G ⊆ points I.window
  swap
  · convert MeasurableSet.univ using 1
    refine eq_univ_of_forall fun A => ?_
    obtain ⟨z, hz, hz'⟩ := not_subset.1 hGU
    exact ⟨z, hz, fun h => hz' (off_le I A h)⟩
  have hW : IsOpen (I.openStrip ∩ E I ⁻¹' G) :=
    (map_facts hI).1.continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage Complex.continuous_re) hG
  let W : Window := ⟨I.openStrip ∩ E I ⁻¹' G, hW⟩
  have e : off I ⁻¹' {V | (G \ (V : Set ℂ)).Nonempty} = ⋃ n : ℕ, {A : Curve | (A.trace ∩ pt '' (exhaustK W n : Set ℂ)).Nonempty} := by
    ext A
    have h1 : A ∈ off I ⁻¹' {V | (G \ (V : Set ℂ)).Nonempty} ↔ ¬ G ⊆ points (off I A) := sdiff_nonempty
    rw [h1, sub_off hG hGU, mem_iUnion]
    push Not
    constructor
    · rintro ⟨v, hv, z, hz, e⟩
      have h2 : I.logPoint (value v) ∈ I.region := by rw [← e]; exact interior_subset (s := pt ⁻¹' I.region) (hGU hz)
      have h3 := strip_of_region hI h2
      have h4 : v = pt (value v) := by
        induction v using OnePoint.rec with
        | infty =>
          have : (0 : ℝ) < (value pole).re := h3.1
          have h0 : value pole = 0 := rfl
          rw [h0] at this; exact absurd this (lt_irrefl _)
        | coe z => rfl
      have h5 : value v ∈ (W : Set ℂ) := ⟨h3, by
        show value (I.logPoint (value v)) ∈ G
        rw [← e]; exact hz⟩
      obtain ⟨n, hn⟩ := exists_exhaustK_superset W (isCompact_singleton (x := value v)) (singleton_subset_iff.2 h5)
      exact ⟨n, v, hv, value v, hn rfl, h4.symm⟩
    · rintro ⟨n, v, hv, w, hw, rfl⟩
      obtain ⟨h2, h3⟩ : w ∈ I.openStrip ∩ E I ⁻¹' G := exhaustK_subset W n hw
      exact ⟨_, hv, E I w, h3, (I.logPoint_read hI).1 w h2⟩
  change MeasurableSet (off I ⁻¹' {V | (G \ (V : Set ℂ)).Nonempty})
  rw [e]
  exact MeasurableSet.iUnion fun n => _root_.IGBlueprint.Lib.N43_3Fin.Cho.measurableSet_meets ((exhaustK W n).isCompact.image OnePoint.continuous_coe).isClosed

theorem measurableSet_lands (hI : I.marked) (second : Bool) : MeasurableSet (Law.lands I second) :=
  N1_1.measurable_finish (receiveStep I hI (!second))

theorem measurable_seenOff (hI : I.marked) (second : Bool) {E : Set Curve} (hE : MeasurableSet E) : Measurable (seenOff I second E) :=
  Measurable.ite (hE.inter (measurableSet_lands hI second)) (measurable_offWindow hI) measurable_const

end IGBlueprint.Lib.N79_1Rul.Loc
