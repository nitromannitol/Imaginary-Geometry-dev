import IGBlueprint.Lib.PrintedP4LineLocal

/-!
# The history of the boundary flow line at its entrance into an open set

`line_history`: for every open set `U` of the half plane, the capped boundary flow line, stopped when
it first enters `U`, is a function of the part of the field away from `U`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.LineLocal
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn CondIndepEv)

theorem line_history {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (u₀ : ℂ → ℝ)
    (hu₀ : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes u₀)
    (U : TopologicalSpace.Opens ℂ) (hUH : (U : Set ℂ) ⊆ QuantumZipper.H)
    (G : HField → HField) (hGm : Measurable G)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition U InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P)
    (m : ℕ) :
    ∃ (ηc : Ω → ℝ≥0 → ℂ) (F : HField → KHist), Measurable F ∧ (∀ ω, Continuous (ηc ω)) ∧
      (∀ t, Measurable fun ω => ηc ω t) ∧ (∀ ω, ηc ω 0 = x) ∧
      (∀ᵐ ω ∂P, ∀ s, ηc ω s = η ω (capTime m (ζ ω) s)) ∧
      ∀ᵐ ω ∂P, khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω))) =
        F (InteractingSLE.LocalSets.markovCompl G
          (InteractingSLE.WholeField.centredField h u₀ ω)) := by
  set h₀ : Ω → HField := InteractingSLE.WholeField.centredField h u₀ with hh₀
  have hz : LQGMetric.IsZeroBoundaryGFF hWin h₀ P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hh₀m : Measurable h₀ := hz.measurable
  have hcomplm : Measurable fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω) :=
    (InteractingSLE.LocalSets.measurable_markovCompl hGm).comp hh₀m
  obtain ⟨ηc, hc, hm, h0, -, hae, hcoord, hlife⟩ := exists_capped_version IGBlueprint.Lib.N14_3Strict.lemma75_closed
    hk.1 hk.2 hb hh hη u₀ (m : ℝ≥0)
  set Hm : Ω → KHist := fun ω =>
    khistOf (pathCoord (ηc ω)) (cutLife (ζ ω) m) (firstEntrance U (pathCoord (ηc ω)))
  have hloc := InteractingSLE.WholeField.retainedRangeEntranceStatement k hk.1 hk.2 b.value b.changes hb x φ P h
    hh η ζ hη u₀ hu₀ (m : ℝ≥0) ηc hc hm hae U G hUH hGm hd
  have havoid : ∀ ω, AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U := by
    intro ω s hs hsU
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [h0] at hsU
      have := hUH hsU
      change 0 < (x : ℂ).im at this
      simp at this
    have hopen : IsOpen (ηc ω ⁻¹' U) := U.isOpen.preimage (hc ω)
    obtain ⟨l, hl, hlu⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hsU) ⟨0, pos_iff_ne_zero.2 hs0⟩
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, l < (q : ℝ≥0) ∧ (q : ℝ≥0) < s := by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dyad ((l + s) / 2))).1 l
        (left_lt_add_div_two.2 hl)).exists
      exact ⟨_, hn, (dyad_le _ _).trans_lt (add_div_two_lt_right.2 hl)⟩
    have h1 : firstEntrance U (pathCoord (ηc ω)) ≤ ((q : ℝ≥0) : ℝ≥0∞) :=
      iInf₂_le q (show ηc ω q ∈ U from hlu ⟨hq1, hq2.le⟩)
    exact absurd (hs.trans h1) (not_le.2 (ENNReal.coe_lt_coe.2 hq2))
  -- the history is a measurable function of the centred field
  choose f hf hfe using fun q : ℚ≥0 => hcoord q
  obtain ⟨fl, hfl, hfle⟩ := hlife
  set Φ : HField → KHist := fun g =>
    khistOf (fun q => f q g) (fl g) (firstEntrance U fun q => f q g)
  have hΦ : Measurable Φ := by
    have h1 : Measurable fun g : HField => fun q => f q g := measurable_pi_iff.2 hf
    have h2 : Measurable fun g : HField => firstEntrance U fun q => f q g :=
      (measurable_firstEntrance U.isOpen.measurableSet).comp h1
    exact (measurable_histOf.comp (h2.prodMk h1)).prodMk (measurable_lifeRec.comp (hfl.prodMk h2))
  have hHΦ : ∀ᵐ ω ∂P, Hm ω = Φ (h₀ ω) := by
    filter_upwards [ae_all_iff.2 hfe, hfle] with ω h1 h2
    have h3 : pathCoord (ηc ω) = fun q => f q (h₀ ω) := funext h1
    simp only [Hm, Φ]
    rw [h3, h2]
  have hknown : ∀ B, MeasurableSet B → Known P (observed (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))) (Hm ⁻¹' B) := by
    intro B hB
    have hsplit : MeasurableSet[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
        inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] (h₀ ⁻¹' (Φ ⁻¹' B)) := by
      refine (show Measurable[MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω))
          inferInstance ⊔ MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] h₀ from ?_) (hΦ hB)
      refine (@LQGMetric.measurable_distOn_iff _ Ω (MeasurableSpace.comap
        (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance ⊔
        MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance) _).2 fun ψ => ?_
      have e : (fun ω => h₀ ω ψ) = fun ω =>
          InteractingSLE.LocalSets.markovCompl G (h₀ ω) ψ + G (h₀ ω) ψ := by
        funext ω
        show h₀ ω ψ = (h₀ ω ψ - G (h₀ ω) ψ) + G (h₀ ω) ψ
        ring
      rw [e]
      refine Measurable.add ?_ ?_
      · exact (LQGMetric.measurable_distOn_apply ψ).comp
          ((comap_measurable _).mono le_sup_left le_rfl)
      · exact (LQGMetric.measurable_distOn_apply ψ).comp
          ((comap_measurable _).mono le_sup_right le_rfl)
    have ha : MeasurableSet[markedHistSigma {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U} Hm]
        (Hm ⁻¹' B) := by
      refine MeasurableSpace.measurableSet_generateFrom ⟨B, hB, ?_⟩
      rw [eq_univ_of_forall (s := {ω | AvoidsUpTo (ηc ω) (firstEntrance U (pathCoord (ηc ω))) U}) havoid,
        univ_inter]
    have hae' : (Hm ⁻¹' B) =ᵐ[P] h₀ ⁻¹' (Φ ⁻¹' B) := by
      filter_upwards [hHΦ] with ω h1
      show (Hm ω ∈ B) = (Φ (h₀ ω) ∈ B)
      rw [h1]
    have hci : ∀ b, MeasurableSet[MeasurableSpace.comap (fun ω => G (h₀ ω)) inferInstance] b →
        P[(h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance] =ᵐ[P]
          fun x => (P[(h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x *
            (P[b.indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω)) inferInstance]) x := by
      intro b hb
      have e1 : (Hm ⁻¹' B ∩ b).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
          (h₀ ⁻¹' (Φ ⁻¹' B) ∩ b).indicator (fun _ => (1 : ℝ)) :=
        indicator_ae_eq_of_ae_eq_set (hae'.inter (Filter.EventuallyEq.refl _ b))
      have e2 : (Hm ⁻¹' B).indicator (fun _ => (1 : ℝ)) =ᵐ[P]
          (h₀ ⁻¹' (Φ ⁻¹' B)).indicator (fun _ => (1 : ℝ)) := indicator_ae_eq_of_ae_eq_set hae'
      filter_upwards [hloc _ b ha hb, condExp_congr_ae e1, condExp_congr_ae e2] with x h1 h2 h3
      rw [← h2, ← h3]
      exact h1
    obtain ⟨g, hg, hge⟩ := known_of_condIndep hcomplm.comap_le (hGm.comp hh₀m).comap_le hci hsplit
    refine ⟨_, hg, ?_⟩
    filter_upwards [hae', hge] with ω h1 h2
    exact (iff_of_eq h1).trans h2
  obtain ⟨F, hF, hFe⟩ := exists_factor hknown
  exact ⟨ηc, F, hF, hc, hm, h0, hae, hFe⟩

end IGBlueprint.PrintedIV
