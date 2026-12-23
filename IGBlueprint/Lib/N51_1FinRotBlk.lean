import IGBlueprint.Lib.N51_1FinRotBas

/-!
# Node 51.1: the rooted fillings

`rootStep`: the rooted filling of a cell is measurable, and with the code of the cell it determines the field in the cell (the chart is
injective on the fillings). `blockStep`: the rooted filling does not depend on the target. The affine map between the two charts is read
from the record of the cut, so that it is fixed for the conditional law, and 49.2 gives the change of the chart for a fixed map.
Both steps use `LawStep`, `MarkStep`, `CodeStep`; `blockStep` also uses `SameStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (recovers_std)

variable {K : ℝ} {w : Word} {q : ℂ}

theorem fill_meas (h49 : Stm49_2) (hK : narrow K) : Measurable fun p : Side × HField => rootFill K p.1 p.2 :=
  meas_side fun s => ((h49 K s hK).2.1).1

theorem fill_full (h49 : Stm49_2) (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, Full (rootFill K s h) :=
  full_ae (h49 K s hK).2.1

/-- A property of the rooted fields holds for the field in the cell of `q`. -/
theorem cell_law (h35 : Open35_3) (sL : LawStep) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) {p : Side → HField → Prop}
    (hp : ∀ s, ∀ᵐ h ∂Side.rootLaw s K, p s h) :
    ∀ᵐ g ∂w.field K, p (Fusion.side (fusedAt K w g q)) (Fusion.unsigned (fusedAt K w g q)) := by
  have hP := N7_1F.isProb_word K w
  obtain ⟨Z, _, _, ζ, σ, D, hσ, hG, hD, h⟩ := sL h35 K w hK hw q hq
  filter_upwards [law_ae hσ hG hp, hD] with g h1 h2
  rwa [(h g h2).1] at h1

/-- The code is measurable. -/
theorem code_meas (h35 : Open35_3) (sC : CodeStep) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    AEMeasurable (fun g => Fusion.code (fusedAt K w g q)) (w.field K) := by
  obtain ⟨h1, f, hf, h2⟩ := sC h35 K w hK hw q hq
  exact (hf.comp_aemeasurable h1).congr h2

theorem side_meas (h35 : Open35_3) (sC : CodeStep) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    AEMeasurable (fun g => Fusion.side (fusedAt K w g q)) (w.field K) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable (code_meas h35 sC hK hw hq)

theorem chart_meas (h35 : Open35_3) (sC : CodeStep) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    ∀ p ∈ closure half, AEMeasurable (fun g => Fusion.chart (fusedAt K w g q) p) (w.field K) := fun p hp => by
  have h1 : Measurable fun c : Curve × ℝ≥0 × Side × ℝ × (Sph → Sph) => c.2.2.2.2 p :=
    (measurable_pi_apply p).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine (h1.comp_aemeasurable (code_meas h35 sC hK hw hq)).congr (ae_of_all _ fun g => ?_)
  exact ite_eq_left hp

/-- Equal codes have equal charts. -/
theorem chart_of_code {d e : Fusion} (h : Fusion.code d = Fusion.code e) : EqOn (Fusion.chart d) (Fusion.chart e) (closure half) := fun p hp => by
  have h1 : (if p ∈ closure half then Fusion.chart d p else pole) = if p ∈ closure half then Fusion.chart e p else pole :=
    congrFun (congrArg (fun c : Curve × ℝ≥0 × Side × ℝ × (Sph → Sph) => c.2.2.2.2) h) p
  rwa [ite_eq_left hp, ite_eq_left hp] at h1

theorem side_of_code {d e : Fusion} (h : Fusion.code d = Fusion.code e) : Fusion.side d = Fusion.side e :=
  congrArg (fun c : Curve × ℝ≥0 × Side × ℝ × (Sph → Sph) => c.2.2.1) h

theorem ext_ae (h35 : Open35_3) (sM : MarkStep) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, Extended (Fusion.chart (fusedAt K w g q)) half (Fusion.cell (fusedAt K w g q)) :=
  (sM h35 K w hK hw q hq).mono fun _ h => h.2.1

/-- **The rooted filling of a cell determines the field in the cell.** -/
theorem rootStep (sL : LawStep) (sM : MarkStep) (sC : CodeStep) : RootStep := by
  intro h35 h49 K w hK hw q hq
  have hfull := cell_law h35 sL hK hw hq (fill_full h49 hK)
  have hX : AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g q)) (w.field K) := by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := sL h35 K w hK hw q hq
    exact hG.2.1
  refine ⟨?_, ?_⟩
  · have h1 := (fill_meas h49 hK).comp_aemeasurable ((side_meas h35 sC hK hw hq).prodMk hX)
    have h2 := N42_1Fin.aemeasurable_mapCurve (F := fun g => Fusion.chart (fusedAt K w g q)) ((ext_ae h35 sM hK hw hq).mono fun g h => h.2)
      (chart_meas h35 sC hK hw hq) h1 (hfull.mono fun g h => h.trace.subset)
    exact h2
  · have hR : ∀ s : Side, ∃ f : Curve → HField, Measurable f ∧ ∀ᵐ h ∂s.rootLaw K, f (rootFill K s h) = h := fun s =>
      ((h49 K s hK).2.1).2.1.2
    choose f _ hf using hR
    refine ⟨{g | Full (rootFill K (Fusion.side (fusedAt K w g q)) (Fusion.unsigned (fusedAt K w g q))) ∧
      f (Fusion.side (fusedAt K w g q)) (rootFill K (Fusion.side (fusedAt K w g q)) (Fusion.unsigned (fusedAt K w g q))) = Fusion.unsigned (fusedAt K w g q) ∧
      Extended (Fusion.chart (fusedAt K w g q)) half (Fusion.cell (fusedAt K w g q))}, ?_, ?_⟩
    · filter_upwards [hfull, cell_law h35 sL hK hw hq hf, ext_ae h35 sM hK hw hq] with g h1 h2 h3 using ⟨h1, h2, h3⟩
    · rintro g ⟨a1, a2, a3⟩ g' ⟨b1, b2, b3⟩ hc hb
      have hs := side_of_code hc
      have h1 : (rootFill K (Fusion.side (fusedAt K w g q)) (Fusion.unsigned (fusedAt K w g q))).map (Fusion.chart (fusedAt K w g q)) =
          (rootFill K (Fusion.side (fusedAt K w g' q)) (Fusion.unsigned (fusedAt K w g' q))).map (Fusion.chart (fusedAt K w g q)) :=
        hb.trans (N17_2Chart.map_congr b1.trace.subset (chart_of_code hc).symm)
      have h2 := N49_2Fin.map_inj a1.trace a1.sparse b1.trace b1.sparse a3 h1
      rw [← a2, ← b2, h2, hs]

section Aff

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The change of the chart for a map which is read from the record.** -/
theorem affine_ae {Z : Type} [MeasurableSpace Z] (h49 : Stm49_2) (hK : narrow K) {ζ : HField → Z} {σ : Z → Side} (hσ : Measurable σ)
    {X : HField → HField} (hG : Given (w.field K) ζ X fun z => (σ z).rootLaw K) {ψ : Z → ℂ} (hψ : Measurable ψ) :
    ∀ᵐ g ∂w.field K, (rootFill K (σ (ζ g)) (pullAdd hWin (localCoord (Taf (ψ (ζ g)))) 0 (X g))).map (Taf (ψ (ζ g))) =
      rootFill K (σ (ζ g)) (X g) := by
  have hP := N7_1F.isProb_word K w
  let E : Set (Z × HField) := {p | (rootFill K (σ p.1) (pullAdd hWin (localCoord (Taf (ψ p.1))) 0 p.2)).map (Taf (ψ p.1)) =
    rootFill K (σ p.1) p.2}
  have hE : MeasurableSet E := by
    have h0 : Measurable fun p : Z × HField => ψ p.1 := hψ.comp measurable_fst
    have hs : Measurable fun p : Z × HField => σ p.1 := hσ.comp measurable_fst
    have h1 := meas_pull.comp (measurable_snd.prodMk h0)
    have h2 := (fill_meas h49 hK).comp (hs.prodMk h1)
    have h3 := meas_push.comp (h0.prodMk h2)
    have h4 := (fill_meas h49 hK).comp (hs.prodMk (measurable_snd (α := Z) (β := HField)))
    have h5 := measurableSet_eq_fun h3 h4
    exact h5
  have h1 := N8_1Fin.ae_of_given_on hG (R := univ) hE fun z _ =>
    (h49 K (σ z) hK).2.1.2.2.2.2.2.2.2.2 (fh (ψ z)).re (fh (ψ z)).im (fh_mem (ψ z))
  exact h1.mono fun g h => h (mem_univ _)

end Aff

/-- **The rooted filling of a cell does not depend on the target.** -/
theorem blockStep (sL : LawStep) (sS : SameStep) (sM : MarkStep) (sC : CodeStep) : BlockStep := by
  intro h35 h49 K w hK hw u hu v hv
  have hP := N7_1F.isProb_word K w
  have hEv := ext_ae h35 sM hK hw hv
  obtain ⟨Z, _, _, ζ, σ, D, hσ, hG, hD, h⟩ := sL h35 K w hK hw v hv
  obtain ⟨-, f, -, hfe⟩ := sC h35 K w hK hw v hv
  -- the point of the chart of `v` over `u` is read from the record
  have hY : AEMeasurable (fun g => sol (Fusion.chart (fusedAt K w g v)) (pt u)) (w.field K) :=
    aemeas_sol (hEv.mono fun g h => h.2) (chart_meas h35 sC hK hw hv) (hEv.mono fun g h => h.1.2.2.1.injOn) (pt u)
  have hR : Recovers (w.field K) ζ fun g => sol (Fusion.chart (fusedAt K w g v)) (pt u) := by
    refine recovers_std stdAe_word hG.1 hY (D := D ∩ {g | f (Fusion.past (fusedAt K w g v)) = Fusion.code (fusedAt K w g v)}) (hD.and hfe) ?_
    rintro g ⟨a1, a2⟩ g' ⟨b1, b2⟩ e
    refine sol_congr (chart_of_code ?_) _
    rw [← a2, ← b2, ((h g a1).2 g' b1 e).1]
  obtain ⟨-, ψ, hψ, hψe⟩ := hR
  filter_upwards [affine_ae h49 hK hσ hG hψ, hψe, hD, sS h35 K w hK hw u hu v hv, sM h35 K w hK hw u hu, hEv,
    cell_law h35 sL hK hw hu (fill_full h49 hK)] with g h1 h2 h3 h4 h5 h6 h7 hv'
  obtain ⟨-, -, hs, a, b, ha, hT, hU⟩ := h4 hv'
  have hy : (a * Complex.I + b : ℂ) ∈ H := by show 0 < (a * Complex.I + b : ℂ).im; simpa using ha
  have h8 : Fusion.chart (fusedAt K w g v) (pt (a * Complex.I + b)) = pt u := by
    have h9 := hT (subset_closure ⟨_, I_H, rfl⟩)
    exact h9.symm.trans h5.2.2.2.1
  have h9 : ψ (ζ g) = a * Complex.I + b := h2.trans (sol_eq h6.1.2.2.1.injOn hy h8)
  rw [h9, Taf_eq ha, (h g h3).1] at h1
  have hm := N49_2Fin.mov_aff b ha
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  show (rootFill K _ _).map _ = (rootFill K _ _).map _
  rw [← h1, N17_2Chart.map_congr h7.trace.subset hT, hs, hU]
  rw [hs, hU] at h7
  exact (N17_2Chart.map_map hcl hcl h7.trace.subset hm.cont.continuousOn (mapsTo_iff_image_subset.2 hm.clos.subset) h6.2).symm

end IGBlueprint.Lib.N51_1Fin
