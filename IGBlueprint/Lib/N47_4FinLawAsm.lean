import IGBlueprint.Lib.N47_4FinLawDefs
import IGBlueprint.Lib.N47_2FinLawEnv
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 47.4, `LawStep`: the assembly of the first split

`lawStep_of : FieldStep → DrawStep → LawStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (meas_joint graph_half indep_map)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The graph of the field together with the field has the coupled law. -/
theorem map_joint (hK : 0 < K) {v : Word} (hv : v.legal) :
    (v.field K).map (fun g => (jointGraph ((K, v), g), g)) = paired K v := by
  have hJ := N47_2Fin.Wal.jointGraph_spec.2 K v hK hv.1
  have mP : Measurable fun g : HField => (jointGraph ((K, v), g), g) := (meas_joint (K := K) v).prodMk measurable_id
  rw [← N37_3.paired_snd hK hv.1, Measure.map_map mP measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hJ.2] with p h1
  show (jointGraph ((K, v), p.2), p.2) = p
  rw [show jointGraph ((K, v), p.2) = p.1 from h1]

/-- The drawn piece gives back the graph. -/
theorem piece_back {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {J : Curve}
    (h2 : J.trace ⊆ closure half) : (J.map (f ∘ exchange)).map (exchange ∘ InverseOn f (closure half)) = J := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hL : IsCompact (f '' closure half) := hK.image_of_continuousOn hc
  have hci := N17_2Rev.continuous_exchange
  have hmx : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
  rw [N17_2Chart.map_map hK hL h2 (hc.comp hci.continuousOn hmx) (fun x hx => mem_image_of_mem _ (hmx hx))
    (hci.comp_continuousOn (N14_1.continuousOn_inverseOn hK hc hi))]
  refine (N17_2Chart.map_congr h2 fun x hx => ?_).trans (N1_1.map_id J)
  show exchange (InverseOn f (closure half) (f (exchange x))) = x
  rw [N6_4Fin.inverseOn_eq hi (hmx hx), N3_2.exchange_exchange]

theorem strip_cont {f : SphereMap} {U : Region} {a b : Sph} (h : StripChart f U a b) : ContinuousOn f (closure half) := h.1.1.2
theorem strip_inj {f : SphereMap} {U : Region} {a b : Sph} (h : StripChart f U a b) : InjOn f (closure half) := h.2

/-- **The cells under one law**: fields and drawn pieces give the graph laws. -/
theorem graphs_of (hK : 0 < K) {z : BankPair} {ν : Measure HField} {X : HField → Curve} (hF : FieldsAt K w u z ν)
    (hD : ∀ C ∈ z.disks, ∀ c : RoundCell, c.valid K w u z C → ∀ᵐ g ∂ν, drawn c K u C (X g) g) (hdc : z.disks.Countable) :
    componentGraphs K w u z X ν := by
  classical
  have : Nonempty RoundCell := ⟨⟨id, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
  choose! d hd using hF.ex
  have key : ∀ C ∈ z.disks, ∀ᵐ g ∂ν, (d C).actual K u C (X g) g =
      (jointGraph ((K, (d C).b.innerWord K), (d C).field K u g), (d C).field K u g) := fun C hC => by
    have hv := hd C hC
    have hl : ((d C).b.innerWord K).legal := hv.2.2.2.2.1
    have h1 := graph_half hK hl
    obtain ⟨h2, h3⟩ := hF.law C hC _ hv
    rw [← h3] at h1
    filter_upwards [ae_of_ae_map h2 h1, hD C hC _ hv] with g h4 h5
    refine Prod.ext ?_ rfl
    show (C.piece (X g)).map _ = _
    rw [h5.1]
    exact piece_back (strip_cont hv.1.1) (strip_inj hv.1.1) h4
  refine ⟨d, fun C hC => ⟨hd C hC, ?_⟩, ?_, ?_⟩
  · have hl : ((d C).b.innerWord K).legal := (hd C hC).2.2.2.2.1
    obtain ⟨h2, h3⟩ := hF.law C hC _ (hd C hC)
    have mP : Measurable fun g : HField => (jointGraph ((K, (d C).b.innerWord K), g), g) := (meas_joint (K := K) _).prodMk measurable_id
    refine ⟨(mP.comp_aemeasurable h2).congr ((key C hC).mono fun g hg => hg.symm), ?_⟩
    rw [Measure.map_congr (key C hC), ← map_joint hK hl, ← h3]
    exact (AEMeasurable.map_map_of_aemeasurable mP.aemeasurable h2).symm
  · exact (ae_ball_iff hdc).2 fun C hC => hD C hC _ (hd C hC)
  · have h1 := (hF.ind d hd).comp (fun (C : z.disks) (h : HField) => (jointGraph ((K, (d C.val).b.innerWord K), h), h))
      fun C => (meas_joint (K := K) _).prodMk measurable_id
    exact h1.congr fun C => (key C.val C.2).mono fun g hg => hg.symm

/-- The conditional law of the field given an observation. -/
theorem exists_given {X : Type} [MeasurableSpace X] {P : Measure HField} [IsProbabilityMeasure P] {F : HField → X} (hF : AEMeasurable F P) :
    ∃ κ : X → Measure HField, Given P F id κ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  refine ⟨condDistrib id (hF.mk F) P, hF, aemeasurable_id, (condDistrib id (hF.mk F) P).measurable.aemeasurable,
    Eventually.of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  have e1 : (hF.mk F ⁻¹' A : Set HField) =ᵐ[P] F ⁻¹' A := by
    filter_upwards [hF.ae_eq_mk] with g hg
    refine propext ?_
    show hF.mk F g ∈ A ↔ F g ∈ A
    rw [hg]
  have h1 := setLIntegral_preimage_condDistrib (μ := P) (X := hF.mk F) (Y := id) (s := B) hF.measurable_mk aemeasurable_id hB hA
  have h2 : P {ω | F ω ∈ A ∧ id ω ∈ B} = P (hF.mk F ⁻¹' A ∩ id ⁻¹' B) := measure_congr (e1.symm.inter (ae_eq_refl _))
  rw [h2, ← h1, ← Measure.restrict_congr_set e1]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF.ae_eq_mk] with g hg
  rw [← hg]

theorem ordered_countable {z : BankPair} {X : Curve} (h : z.ordered X) : z.disks.Countable := by
  have hU : ∀ C ∈ z.disks, IsOpen C.U ∧ C.U.Nonempty := fun C hC => by
    obtain ⟨-, -, -, f, hf, -⟩ := hC
    exact ⟨hf.1.1.1.2.1.1, hf.1.1.1.2.1.2.nonempty⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  exact Set.PairwiseDisjoint.countable_of_isOpen (s := fun C : Chamber => C.U) (fun C hC B hB hne => h.2.2.2.2.1 C hC B hB hne)
    (fun C hC => (hU C hC).1) fun C hC => (hU C hC).2

/-- **`LawStep` from the two steps.** -/
theorem lawStep_of (h1 : FieldStep) (h2 : DrawStep) : LawStep := by
  intro h35 h42 K w u Z B hK hw hu hcmp hdis hZ hae hah
  have hK0 : 0 < K := by linarith
  have := N7_1F.isProb_word K w
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have S : Setup K w u Z B := ⟨hK, hw, hu, hcmp, hdis, hZ, hae, hah⟩
  obtain ⟨κ, hκ⟩ := exists_given hZ
  refine ⟨κ, hκ, ?_⟩
  have h3 : ∀ᵐ z ∂(w.field K).map Z, z.disks.Countable :=
    N47_2FinLaw.ae_map_of_ae' hZ (hae.mono fun g hg => ordered_countable hg.1.1)
  filter_upwards [h1 h35 h42 K w u Z B S κ hκ, h2 h35 h42 K w u Z B S κ hκ, h3] with z a1 a2 a3
  exact graphs_of hK0 a1 a2 a3

end IGBlueprint.Lib.N47_4Fin
