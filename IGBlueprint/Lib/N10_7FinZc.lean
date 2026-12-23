import IGBlueprint.Lib.N10_7FinCmp
import IGBlueprint.Lib.N7_3FinZip
import IGBlueprint.Lib.N7_3FinRem
import IGBlueprint.Lib.N10_7FinZip

/-!
# Node 10.7: the chart after a cut is a function of the cut

`exists_zipcut`: at the alive cuts of a valid stop the chart of the rest is a Borel function of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N10_6Fin
open QuantumZipper (fwdMapInv)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N7_3Fin (exists_approx exists_ext_on)
open IGBlueprint.Lib.N8_1Fin (bk evals_embedding fill_bk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {S : PrefixStop}

/-- **The chart after an alive cut is a Borel function of the cut.** -/
theorem exists_zipcut (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a) :
    ∃ Z : Curve → BankMap, Measurable Z ∧
      ∀ a ∈ ES S, EqOn (fillChart (Z (cutM S a))) (a.zipChart (Tm S a)) (closure half) := by
  have := N2_3.standardBorelSpace_stageCode
  have : Nonempty BankMap := ⟨bk id⟩
  have hEm := measurableSet_ES hS
  have hgeo : ∀ a ∈ ES S, ContinuousOn (a.zipChart (Tm S a)) (closure half) ∧
      ∀ z ∈ H, a.zipChart (Tm S a) (pt z) = pt (fwdMapInv a.toDrive.realDriver (Tm S a) z) := by
    intro a ha
    have hg := Gd.gst ha.1
    obtain ⟨h1, -, h3, -⟩ := N4_6PostPhys.zipChart_geom hg.1 hg.2.1 hg.2.2 (hpos a ha) (ES_spec hS ha).1
    exact ⟨h1, h3⟩
  -- the chart as a measurable function of the stage
  have hat : ∀ p ∈ closure half, Measurable fun a : ES S => a.1.zipChart (Tm S a.1) p := by
    intro p hp
    obtain ⟨z, hz, hl⟩ := exists_approx hp
    have h1 : ∀ n, Measurable fun a : ES S =>
        pt (fwdMapInv (fun s : ℝ => a.1.W s.toNNReal) (Tm S a.1) (z n)) := fun n =>
      PathMeasurable.measurable_pt.comp (N4_6HistoryInverse.measurable_inv_at_time
        (W := fun a : ES S => a.1.W) (T := fun a : ES S => Tm S a.1)
        (fun t => ((N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive).comp
          measurable_subtype_coe)
        (fun a => (Gd.gst a.2.1).2.1) (fun a => (Gd.gst a.2.1).2.2)
        ((measurable_Tm hS).comp measurable_subtype_coe) (hz n))
    refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun a => ?_)
    have h3 := ((hgeo a.1 a.2).1 p hp).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl, Eventually.of_forall fun n => subset_closure ⟨z n, hz n, rfl⟩⟩)
    refine h3.congr fun n => ?_
    exact (hgeo a.1 a.2).2 (z n) (hz n)
  obtain ⟨φ, hφm, hφ⟩ := exists_ext_on hEm (f := fun a => bk (a.zipChart (Tm S a)))
    (evals_embedding.measurable_invFun.comp (Measurable.of_eval fun n => hat _ (Subtype.coe_prop _)))
  have hdet : ∀ a ∈ ES S, ∀ a' ∈ ES S, cutM S a = cutM S a' → φ a = φ a' := by
    intro a ha a' ha' h
    rw [cutM_eq ha.1, cutM_eq ha'.1] at h
    obtain ⟨ht, -, hs, -⟩ := ES_spec hS ha
    obtain ⟨ht', -, hs', -⟩ := ES_spec hS ha'
    obtain ⟨hT, hW⟩ := seg_det (Gd.gst ha.1) (Gd.gst ha'.1) ht ht' (by rw [hs, hs', h])
    rw [hφ a ha, hφ a' ha', ← hT]
    congr 1
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext f
    refine propext (and_congr_right fun _ => forall₂_congr fun z hz => ?_)
    have h5 : a.unzip (Tm S a) z = a'.unzip (Tm S a) z :=
      QuantumZipper.RegCont.fwdMapInv_congr (contRD (Gd.gst ha.1)) (zeroRD (Gd.gst ha.1))
        (contRD (Gd.gst ha'.1)) (zeroRD (Gd.gst ha'.1)) (fun s hs => hW hs)
        ⟨(Tm S a).coe_nonneg, le_rfl⟩ hz
    rw [h5]
  obtain ⟨g, hg, hfac⟩ := AeFactor.exists_factor (π := cutM S ∘ N2_3.decode)
    ((measurable_cutM hS).comp N2_3.measurable_decode) (hφm.comp N2_3.measurable_decode)
    (hEm.preimage N2_3.measurable_decode)
    (ψ := fun c => if h : ∃ a ∈ ES S, cutM S a = c then φ h.choose else bk id)
    (fun ω hω => by
      have h : ∃ a ∈ ES S, cutM S a = (cutM S ∘ N2_3.decode) ω := ⟨N2_3.decode ω, hω, rfl⟩
      rw [dite_eq_left h]
      exact hdet _ hω _ h.choose_spec.1 h.choose_spec.2.symm)
  refine ⟨g, hg, fun a ha => ?_⟩
  have hd : N2_3.decode (N2_3.code a) = a := N2_3.decode_code ha.1.2
  have h := hfac (N2_3.code a) (by rw [mem_preimage, hd]; exact ha)
  simp only [Function.comp_apply, hd] at h
  rw [← h, hφ a ha]
  exact fill_bk (hgeo a ha).1

end IGBlueprint.Lib.N10_7Fin
