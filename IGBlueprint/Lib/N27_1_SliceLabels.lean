import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N22_1AeMapSigmaFinite

/-! The countably many kernels of the physical slices, moved to the conditional
law given the record (Node 27.1, piece 12d). The kernel of one label is fixed
before the disintegration; the label link itself enters as a hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Transfer

private theorem countable_rationalWindow : {V : Window | rationalWindow V}.Countable := by
  refine Set.Countable.mono
    (s₂ := ⋃ S : Finset (ℚ × ℚ × ℚ), {V : Window | points V =
      ⋃ q ∈ S, ball ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) (q.2.2 : ℝ)}) ?_
    (countable_iUnion fun S => Set.Subsingleton.countable ?_)
  · rintro V ⟨S, hS⟩
    exact mem_iUnion.2 ⟨S, hS⟩
  · intro V hV W hW
    exact TopologicalSpace.Opens.ext (hV.trans hW.symm)

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

/-- An almost sure property of the field holds for almost every record, almost
surely under the conditional law of the input. -/
private theorem ae_record (hv : d.valid k) (hp : d.prepared k j p) {Q : Fld d.b.U → Prop}
    (h : ∀ᵐ H ∂d.P.map d.h, Q H) :
    ∀ᵐ r ∂d.P.map d.rc, ∀ᵐ x ∂p.R r, Q x.1 := by
  obtain ⟨-, hfits, hPP, -⟩ := hv.1
  have := hPP
  obtain ⟨hR, hG, -⟩ := hp.2.2.2.2.2.2.2
  have := hR
  have hrc : AEMeasurable d.rc d.P := hG.1
  have hraw : AEMeasurable d.raw d.P := hG.2.1
  have hhm : AEMeasurable d.h d.P := hp.2.1.1
  obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hB : MeasurableSet ((Prod.fst : Input d.b → Fld d.b.U) ⁻¹' T) := measurable_fst hTm
  have h1 := hG.2.2.2.2 univ _ MeasurableSet.univ hB
  have h0 : d.P {ω | d.rc ω ∈ (univ : Set Rc) ∧ d.raw ω ∈ Prod.fst ⁻¹' T} = 0 := by
    have h2 : d.P (d.h ⁻¹' T) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hhm hTm]
      exact hT0
    refine measure_mono_null (fun ω hω => ?_) h2
    exact hω.2
  rw [h0, preimage_univ, Measure.restrict_univ,
    ← lintegral_map' (p.R.measurable_coe hB).aemeasurable hrc] at h1
  have h3 := (lintegral_eq_zero_iff (p.R.measurable_coe hB)).1 h1.symm
  refine h3.mono fun r hr => ?_
  have h4 : ∀ᵐ x ∂p.R r, x ∉ (Prod.fst : Input d.b → Fld d.b.U) ⁻¹' T :=
    measure_eq_zero_iff_ae_notMem.1 hr
  exact h4.mono fun x hx => by_contra fun hq => hx (hTs hq)

-- 12d, from the label link.
theorem sliceLabels_of_link (hv : d.valid k) (hp : d.prepared k j p)
    (hlink : ∀ (l : ℕ) (B O : Window), exitWindow B O →
      insideCompactly O (around d.b.U (d.z l)) →
      ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
        ∀ᵐ H ∂d.P.map d.h, linked d.b.U (d.z l) ((p.K H).map (fun v => v l)) B
          (K (moveField O (d.z l) (d.θ * (Seed.flow k 0 0).σ) H))) :
    ∀ᵐ r ∂d.P.map d.rc, allLabels d p k r := by
  refine ae_all_iff.2 fun l => ?_
  suffices h : ∀ᵐ r ∂d.P.map d.rc, ∀ V ∈ {V : Window | rationalWindow V},
      ∀ W ∈ {W : Window | rationalWindow W},
        exitWindow (around V (d.z l)) (around W (d.z l)) →
        insideCompactly (around W (d.z l)) (around d.b.U (d.z l)) →
        ∃ K : Kernel (Fld (around W (d.z l))) PlaneRay,
          seam k (around V (d.z l)) (around W (d.z l)) K ∧
          ∀ᵐ x ∂p.R r, linked d.b.U (d.z l) ((p.K x.1).map (fun v => v l)) (around V (d.z l))
            (K (moveField (around W (d.z l)) (d.z l) (d.θ * (Seed.flow k 0 0).σ) x.1)) by
    exact h.mono fun r hr V W hV hW => hr V hV W hW
  refine (ae_ball_iff countable_rationalWindow).2 fun V _ =>
    (ae_ball_iff countable_rationalWindow).2 fun W _ => ?_
  by_cases h : exitWindow (around V (d.z l)) (around W (d.z l)) ∧
      insideCompactly (around W (d.z l)) (around d.b.U (d.z l))
  · obtain ⟨K, hK, hae⟩ := hlink l _ _ h.1 h.2
    exact (ae_record hv hp hae).mono fun r hr _ _ => ⟨K, hK, hr⟩
  · exact ae_of_all _ fun r h1 h2 => (h ⟨h1, h2⟩).elim

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
