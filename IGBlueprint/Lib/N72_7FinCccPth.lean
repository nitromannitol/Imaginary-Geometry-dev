import IGBlueprint.Lib.N72_7FinCccLim
import IGBlueprint.Lib.N72_7FinCcgAsm
import IGBlueprint.Lib.N72_7FinCcbCrv
import IGBlueprint.Lib.N72_7FinAcs
import IGBlueprint.Lib.N72_2FinLegJun

/-!
# Node 72.7, `CcpCut`: the path from `v` to the collision

`live_cor`: until the collision the last mark is alive and not visited, and at the collision the path is at the last mark. `End`: the chord is at its target only at the end.
`whole_of`: so the initial part of the chord which is the path from `v` to the collision is the whole chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good all_offset)

open IGBlueprint.Lib.N23_1Fin (AllGen coverStep)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N72_7Fin.Acn (Live)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {ρ K τ y : ℝ} {w : Word}

/-! ### The path -/

/-- **The last mark until the collision.** -/
theorem live_cor (hG : Good p x.1) (hv : v < T p x.1) (hA : ArcAt p x v ρ) (hk : Kept p x v ρ)
    (hl : ∀ v₀ < T p x.1, ∃ q, v₀ < q ∧ q < T p x.1 ∧ coverStep x.1.W q (T p x.1) (x.1.W (T p x.1)) = ((x.1.V (lst p) q : ℝ) : ℂ)) :
    Live (x.1.rest v) (x.1.W v) (corA p x v) ρ (T p x.1 - v) ∧ (∀ s < T p x.1 - v, cis (corA p x v) ∉ (x.1.rest v).trace s) ∧
      (x.1.rest v).tip (T p x.1 - v) = cis (corA p x v) := by
  have hGen := hG.sound.gen
  have hAs := N28_1Fin.allGen_shift hGen v
  have hM := good_marks hG
  have hline : ∀ q, v ≤ q → q < T p x.1 → N48_5Fin.Ext.Line (shiftW x.1.W v) ((q - v : ℝ≥0) : ℝ) (x.1.V (lst p) (v + (0 : ℝ).toNNReal)) (fun t => x.1.V (lst p) (v + t.toNNReal)) := fun q q1 q2 =>
    Ccg.line_of hAs.cont (Ccg.last_flow hG q1) fun t ht => by
      have b1 : v + t.toNNReal ≤ q := by
        rw [← add_tsub_cancel_of_le q1]; exact add_le_add_right (Real.toNNReal_le_iff_le_coe.2 ht.2) v
      have b2 : x.1.V (lst p) (v + t.toNNReal) < x.1.W (v + t.toNNReal) + 2 * π := hk.mark _ ⟨le_self_add, b1.trans_lt q2⟩
      have b3 := good_apart hG (b1.trans_lt q2)
      have b4 := hM.low (v + t.toNNReal)
      exact ⟨by show 0 < x.1.V (lst p) (v + t.toNNReal) - x.1.W (v + t.toNNReal); linarith, by show x.1.V (lst p) (v + t.toNNReal) - x.1.W (v + t.toNNReal) < _; linarith⟩
  have h0 : x.1.V (lst p) (v + (0 : ℝ).toNNReal) = corA p x v := by rw [Real.toNNReal_zero, add_zero]; rfl
  have hfree : ∀ s < T p x.1 - v, N49_3Fin.Free (shiftW x.1.W v) s (corA p x v) := fun s hs => by
    have h1 := (hline (v + s) le_self_add (lt_tsub_iff_left.1 hs)).free hAs
    rw [h0, add_tsub_cancel_left] at h1
    exact h1
  refine ⟨⟨fun s hs => (hfree s hs).2, hk.way⟩, fun s hs => ?_, ?_⟩
  · rintro ⟨u, hu, e⟩
    exact (hfree s hs).1 u hu.2 e
  · obtain ⟨q, q1, q2, q3⟩ := hl v hv
    have hc := Ccg.line_cover hAs (hline q q1.le q2)
    simp only [Real.toNNReal_coe, h0, add_tsub_cancel_of_le q1.le] at hc
    have h1 : coverStep x.1.W v (T p x.1) (x.1.W (T p x.1)) = ((corA p x v : ℝ) : ℂ) := by
      rw [N23_1Fin.coverStep_comp hGen q1.le q2.le (by simp), q3]; exact hc
    have h2 := N23_1.radialCoverTip_exp hAs.cont (hAs.gen0 (T p x.1 - v))
    have h3 : N23_1.radialCoverTip (shiftW x.1.W v) (T p x.1 - v) = ((corA p x v : ℝ) : ℂ) := by
      rw [← h1]
      unfold N23_1.radialCoverTip N23_1Fin.coverStep
      rw [show shiftW x.1.W v (T p x.1 - v) = x.1.W (T p x.1) by unfold RadSew.shiftW; rw [add_tsub_cancel_of_le hv.le]]
    rw [h3] at h2
    show radialTip (shiftW x.1.W v) (T p x.1 - v) = _
    rw [← h2, N23_1Fin.cis_eq_exp]

/-! ### The chord is at its target only at the end -/

/-- The set of words and fields. -/
def End (K : ℝ) : Set ((Word × ℝ) × HField) := {q | ∀ t ∈ Ico (0 : ℝ) 1, (crd K q.1.1 q.2).run t ∉ ({pole} : Set Sph)}

theorem end_meas (K : ℝ) : MeasurableSet (End K) :=
  (meas_crd K) (N72_2Fin.Leg.measurableSet_avoid_beforeEnd (F := {pole}) isClosed_singleton)

theorem end_full (hK : 4 < K) (hw : w.legal) : ∀ᵐ g ∂w.field K, ((w, τ), g) ∈ End K := by
  have hK0 : 0 < K := by linarith
  have h1 := N72_2Fin.Leg.chordal_sites hK hw
  have h2 : ∀ᵐ g ∂w.field K, ∀ t ∈ Ico (0 : ℝ) 1, (graphPath K w g).run t ≠ pole :=
    N5_2Fin.ae_graph hK0 hw.1 (Q := fun q => ∀ t ∈ Ico (0 : ℝ) 1, q.1.run t ≠ pole) (ae_of_ae_map measurable_fst.aemeasurable (by
      rw [N15_6.paired_fst hK0 hw.1]; exact h1.mono fun c hc => hc.2.2.1))
  filter_upwards [Acs.crd_ae hK0 hw.1, h2] with g a1 a2
  show ∀ t ∈ Ico (0 : ℝ) 1, (crd K w g).run t ∉ ({pole} : Set Sph)
  rw [a1]; exact a2

/-- **The whole chord.** -/
theorem whole_of {r : Radial} (hr : N47_2Fin.Whole r) {s : ℝ≥0} {C : Curve} (hC : C.trace ⊆ closure half) (hE : ∀ t ∈ Ico (0 : ℝ) 1, C.run t ∉ ({pole} : Set Sph))
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (h : r.arc s = (C.part 0 σ).map (circ y τ ∘ exchange)) (ht : r.tip s = cis y) : r.arc s = C.map (circ y τ ∘ exchange) := by
  have hF : ContinuousOn (circ y τ ∘ exchange) (closure half) := (Ccb.circ_cont y τ).comp N17_2Rev.continuous_exchange.continuousOn fun q hq => N3_2.mapsTo_exchange hq
  have h1 : (C.part 0 σ).trace ⊆ closure half := (N72_2Fin.Leg.trace_mono ⟨σ, hσ, rfl⟩).trans hC
  have h2 := hr.arc_finish s
  rw [h, ht, N63_6Fin.finish_mapK (hF.mono h1), (N1_1J.part_finish _ _ _)] at h2
  have h3 : C.run σ ∈ closure half := hC ⟨σ, hσ, rfl⟩
  have h4 : circ y τ (exchange (C.run σ)) = circ y τ (pt 0) := by
    refine (show _ = pt (cis y) from h2).trans ?_
    rw [Ccb.circ_mb, Ccb.mb_zero, mul_one]
  have h5 := Ccb.circ_inj (N3_2.mapsTo_exchange h3) (by simp) h4
  have h6 : C.run σ = pole := by
    have := congrArg exchange h5
    rwa [N3_2.exchange_exchange, show exchange (pt 0) = pole by rw [← N33_1Fin.exchange_pole, N3_2.exchange_exchange]] at this
  have h7 : σ = 1 := le_antisymm hσ.2 (not_lt.1 fun hlt => hE σ ⟨hσ.1, hlt⟩ h6)
  rw [h, h7, N1_1.part_zero_one]

end IGBlueprint.Lib.N72_7Fin.Ccc
