import MoTWeld.BankTimes
import MoTWeld.ConeField
import MoTWeld.PieceGeometry
import MoTWeld.PlaneLengths
import MoTWeld.ReversedSeam
import MoTWeld.SeamLaw
import MoTWeld.SeamQuotient
import MoTWeld.WedgeLengths

/-!
# Statements 76.2 and 76.3: the welding of quantum surfaces along a whole-plane curve

* `n76_2`: a whole-plane field with a logarithmic insertion is cut by an independent whole-plane curve of weight `W`. The beads exist, both shores
  have the same length on the time line, and the times of repeated points have length zero.
* `n76_3`: the readings of the disk and of the thin wedge of weight `W`; and a thin cone which is cut by an independent whole-plane curve is a thin
  wedge whose shores are welded along the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

open MoT.Anc

/-! ## The field off the origin -/

/-- A test function with support off the origin is a test function of the punctured plane. -/
theorem eq_of_restrict {h k : PlaneField} (e : restrictField deletedPlane h = restrictField deletedPlane k) (ψ : PlaneTest)
    (hs : tsupport ψ ⊆ points deletedPlane) : h ψ = k ψ := by
  have h1 : asTest ⊤ (asTest deletedPlane ψ) = ψ := by
    ext z
    rw [S03F1.asTest_apply le_top, S10.asTest_coe ψ.contDiff ψ.hasCompactSupport hs]
  rw [← h1, ← Lib.N2_3R.restrictField_apply le_top h, ← Lib.N2_3R.restrictField_apply le_top k, e]

/-- The chart of a bead does not meet the origin. -/
theorem strip_ne {B : QuantumBead} {A : Curve} (g : B.geometry A) {z : ℂ} (hz : z ∈ points quantumStrip) :
    localCoord B.strip z ≠ 0 := by
  obtain ⟨-, p, a, b, U, F, -, -, -, -, h⟩ := g
  have h1 := h.2.2.2.2.2.2.1 z (subset_closure (by rwa [points_strip] at hz))
  show value (B.strip (pt z)) ≠ 0
  rw [h1]
  exact Complex.exp_ne_zero _

theorem pullsField_congr {γ : ℝ} {B : QuantumBead} {A : Curve} {h k : PlaneField}
    (e : restrictField deletedPlane h = restrictField deletedPlane k) (H : B.pullsField γ A h) : B.pullsField γ A k := by
  refine ⟨H.1, fun φ => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := H.2 φ
  refine ⟨ψ, h1, h2, ?_⟩
  rw [← eq_of_restrict e ψ ?_]
  · exact h3
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := h1 hw
    have : IsOpen (({0} : Set ℂ)ᶜ) := isOpen_compl_singleton
    show localCoord B.strip z ∈ interior _
    rw [this.interior_eq]
    exact strip_ne H.1 hz

/-! ## 76.3 -/

/-- The sample of 76.3 is a cone with an independent curve. -/
theorem coneCurve {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {P : Measure (C(ℝ, ℝ) × PlaneField)} [IsProbabilityMeasure P]
    {H : C(ℝ, ℝ) × PlaneField → PlaneField} (hH : Measurable H)
    (hc : HasLawOn P (fun a => DSphere.mk γ (H a, (Fin.elim0 : Fin 0 → Curve))) (cone γ W)) :
    ConeCurve γ W ((wpTrace (γ ^ 2) (W - 2) 0).prod P) (fun x => H x.2) fun x => x.1 := by
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e2 : ((wpTrace (γ ^ 2) (W - 2) 0).prod P).map Prod.snd = P := by simp
  refine ⟨inferInstance, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact AEMeasurable.comp_measurable (g := fun a => DSphere.mk γ (H a, (Fin.elim0 : Fin 0 → Curve))) (by rw [e2]; exact hc.1)
      measurable_snd
  · have a := AEMeasurable.map_map_of_aemeasurable (μ := (wpTrace (γ ^ 2) (W - 2) 0).prod P) (f := Prod.snd)
      (g := fun a => DSphere.mk γ (H a, (Fin.elim0 : Fin 0 → Curve))) (by rw [e2]; exact hc.1) measurable_snd.aemeasurable
    rw [e2, hc.2] at a
    exact a.symm
  · exact ((hH.comp measurable_snd).prodMk (m1.comp measurable_fst)).aemeasurable
  · have e3 : ((wpTrace (γ ^ 2) (W - 2) 0).prod P).map (fun x => H x.2) = P.map H := by
      rw [← e2, Measure.map_map hH measurable_snd, e2]; rfl
    rw [e3]
    unfold oneCurve
    rw [Measure.map_prod_map _ _ hH m1, show P.prod (wpTrace (γ ^ 2) (W - 2) 0) = ((wpTrace (γ ^ 2) (W - 2) 0).prod P).map Prod.swap from
      Measure.prod_swap.symm]
    exact (Measure.map_map (hH.prodMap m1) measurable_swap).symm

/-- **Statement 76.3.** The disk of weight `W` has all readings; the beads of the thin wedge have all readings and their two total lengths have a
good density; and a thin cone, cut by an independent whole-plane curve, is a thin wedge whose shores are welded along the curve. -/
theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) :
    DiskReadings γ W ∧
    (∀ M : Measure BeadSequence, quantumWedge γ W M →
      wedgeReadings γ M ∧ ∃ q, hasBeadDensities γ M q) ∧
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂(R), weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z) := by
  have hr : Rng γ W := ⟨hγ, hW⟩
  refine ⟨Readings.disk_readings γ W hr, fun M hM => ⟨Wedge.wedge_readings γ W M hr hM, Wedge.wedge_densities γ W M hr hM⟩, ?_⟩
  obtain ⟨hp, H, hH, h0, hc⟩ := ThinCone.coneRep γ W hr P hP
  rw [zipper_law hγ hW.1]
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW.1
  obtain ⟨d, e, τ, l, h1, h2, h3⟩ := Labelled.seamLaw γ W hr _ _ _ _ _ (coneCurve hγ hW.1 hH hc)
  refine ⟨_, h1, h2, ?_⟩
  have h4 : ∀ᵐ x ∂(wpTrace (γ ^ 2) (W - 2) 0).prod P, restrictField deletedPlane (H x.2) = restrictField deletedPlane x.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [h3, h4] with x ⟨S, hx⟩ hr
  obtain ⟨a, b⟩ := Seam.seamDet γ _ (d x) (e x) (τ x) (l x) S
  refine ⟨a, fun n => ⟨pullsField_congr hr ?_, hx n⟩, fun n k hnk s y z _ _ => b n k hnk s y z⟩
  have hs : ((d x).out (e x n)).isSome := S.enum.mapsTo (mem_univ n)
  exact PieceChart.pieceGeometry γ _ (d x) (τ x n) S.cut S.geo S.start S.finish (e x n) hs (S.ends _ hs)

/-! ## 76.2 -/

/-- **Statement 76.2.** A whole-plane field with a logarithmic insertion, cut by an independent whole-plane curve: the beads exist, and for all beads
with diffuse limits the two shores have the same length on the time line, with no length on repeated times. That these limits exist is not claimed. -/
theorem n76_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure PlaneField) (hP : planeUnitPinned γ W P) :
    ∀ᵐ x ∂(thinInwardLaw γ W).prod P,
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧
      ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D → DiffuseLimits γ D →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  have hP' : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW.1
  have hv : Measurable Curve.rev := Sk16.measurable_curveRev
  have e1 : (wpTrace (γ ^ 2) (W - 2) 0).map Curve.rev = thinInwardLaw γ W := by
    rw [← zipper_law hγ hW.1]
    unfold zipperOrientedLaw
    rw [Measure.map_map hv hv]
    have : Curve.rev ∘ Curve.rev = id := funext Lib.N14_1.rev_rev_curve
    rw [this, Measure.map_id]
  have e2 : ((wpTrace (γ ^ 2) (W - 2) 0).prod P).map (Prod.map Curve.rev id) = ((thinInwardLaw γ W).prod P).map id := by
    rw [Measure.map_id, ← e1, ← Measure.map_prod_map _ _ hv measurable_id, Measure.map_id]
  refine ae_transfer (hv.prodMap measurable_id) measurable_id.aemeasurable e2 (p := fun x : Curve × PlaneField =>
    (∃ D, resolvesBeads γ x.1 x.2 D) ∧ ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D → DiffuseLimits γ D →
        alongShore γ D .left = alongShore γ D .right ∧ ∀ s, alongShore γ D s (repeatedTimes x.1) = 0) ?_
  filter_upwards [PlaneLengths.forwardLengths γ W ⟨hγ, hW⟩ P hP] with x ⟨ho, hs, hf, ⟨D, hD⟩, hall⟩
  obtain ⟨ho', _, -, -, -, -, -, hm⟩ := Reversal.reversal γ x.1 x.2 ho (.inl ⟨hs, hf⟩)
  obtain ⟨D₁, hD₁, -⟩ := hm D hD
  refine ⟨⟨D₁, hD₁⟩, fun D' hD' hdiff => ?_⟩
  have hs' : x.1.rev.start = pole := (Lib.N7_4.start_rev_curve _).trans hf
  have hf' : x.1.rev.finish = pt 0 := (Lib.N7_4.finish_rev_curve _).trans hs
  obtain ⟨-, θ, hθ, hi, -, -, hrep, hm'⟩ := Reversal.reversal γ x.1.rev x.2 ho' (.inr ⟨hs', hf'⟩)
  obtain ⟨D₂, hD₂, hd, hlen⟩ := hm' D' hD'
  rw [Lib.N14_1.rev_rev_curve] at hD₂ hrep
  obtain ⟨h1, h2⟩ := hall D₂ hD₂ (hd hdiff)
  refine ⟨?_, fun s => ?_⟩
  · refine eq_of_map_eq hθ hi (alongShore_carried hD' _) (alongShore_carried hD' _) ?_
    have a := hlen .right
    have b := hlen .left
    exact a.symm.trans (h1.symm.trans b)
  · have a := h2 s.opp
    rw [hlen s.opp] at a
    have b : s.opp.opp = s := by cases s <;> rfl
    rw [b] at a
    refine measure_mono_null ?_ (Measure.preimage_null_of_map_null hθ.aemeasurable a)
    exact fun t ht => (hrep.symm ▸ ht : t ∈ θ ⁻¹' _ ∩ unitInterval).1

end MoT.Weld
