import IGBlueprint.Lib.N63_5FinTim
import IGBlueprint.Lib.N63_5FinDefs
import IGBlueprint.Lib.N49_5FinAsm
import IGBlueprint.Lib.N60_1FinPlc

/-!
# Node 63.5: the stops at a random target which is independent of the field

`law_prod`: for a word with the stopped profile, the law of the stops holds almost surely at the random target. `stp_prod`: so does the exchange for the word without marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_9Fin (Ban ban_of arm_eq stopSet)

variable {K : ℝ} {w : Word}

theorem simple_of {u : ℂ} {g : HField} (hZ : properShape K w u g (geometricBanks K w u g)) (s : Side) : (geometricBanks K w u g s).Simple :=
  (hZ.2.2.2.2.1.1.1 s).1

theorem law_iff' {u : ℂ} {g : HField} (hu : u ∈ H) (hZ : properShape K w u g (geometricBanks K w u g)) :
    stoppingLaw K w u g ↔ Att w u (geometricBanks K w u g) := law_iff hu (ban_of hZ hu) (simple_of hZ)

theorem shape_ex (h66 : Used66_3) (hK : narrow K) (hw : w.branching K) {u : ℂ} (hu : u ∈ H) : ∀ᵐ g ∂w.field K, ∃ Z, properShape K w u g Z := by
  filter_upwards [(h66 K w u hK hw hu).1.2.2] with g h using ⟨_, h.1⟩

/-- **The law of the stops at a random target.** -/
theorem law_prod (h35 : N51_1Fin.Open35_3) (h66 : Used66_3) (h67 : Open67_1) (hK : narrow K) (hw : w.branching K) (hw' : w.stoppedProfile K)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) :
    ∀ᵐ p ∂ν.prod (w.field K), p.1 ∈ H ∧ properShape K w p.1 p.2 (geometricBanks K w p.1 p.2) ∧ stoppingLaw K w p.1 p.2 := by
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨hm, hs⟩ := shape_prod h35 hK hw (fun u hu => shape_ex h66 hK hw hu) hν
  have hN : NullMeasurableSet {p : ℂ × HField | Att w p.1 (geometricBanks K w p.1 p.2)} (ν.prod (w.field K)) := att_null measurable_fst.aemeasurable hm
  have h1 : ∀ᵐ p ∂ν.prod (w.field K), Att w p.1 (geometricBanks K w p.1 p.2) := by
    refine ae_prod_null (p := fun p : ℂ × HField => Att w p.1 (geometricBanks K w p.1 p.2)) hN ?_
    filter_upwards [hν, Measure.ae_ae_of_ae_prod hs] with v hv hv'
    filter_upwards [(h67 K w v hK hw' hv).2.2, hv'] with g h3 h4
    exact (law_iff' hv h4.2).1 h3.1
  filter_upwards [hs, h1] with p a b
  exact ⟨a.1, a.2, (law_iff' a.1 a.2).2 b⟩

/-- The arms at a random target are measurable. -/
theorem arm_prod (h35 : N51_1Fin.Open35_3) (h66 : Used66_3) (hK : narrow K) (hw : w.branching K)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) (s : Side) :
    AEMeasurable (fun p : ℂ × HField => armOf w s.opp (s.select 0 (-1)) p.1 (geometricBanks K w p.1 p.2 s)) (ν.prod (w.field K)) := by
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨hm, hs⟩ := shape_prod h35 hK hw (fun u hu => shape_ex h66 hK hw hu) hν
  exact arm_aem measurable_fst.aemeasurable ((measurable_pi_apply s).comp_aemeasurable hm) (hs.mono fun p h => ban_of h.2 h.1 s)

/-! ### The exchange -/

theorem meas_exch : Measurable (localCoord exchange) :=
  N1_1.measurable_value.comp (N17_2Rev.continuous_exchange.measurable.comp PathMeasurable.measurable_pt)

theorem exch_H {u : ℂ} (hu : u ∈ H) : localCoord exchange u ∈ H := by
  have h0 : u ≠ 0 := fun h => by have h1 : 0 < u.im := hu; rw [h] at h1; exact lt_irrefl _ h1
  have e : localCoord exchange u = -u⁻¹ := by
    show value (exchange (pt u)) = _
    rw [N59_2Fin.exchange_of_ne h0]; rfl
  show 0 < (localCoord exchange u).im
  rw [e, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hu (Complex.normSq_pos.2 h0)

/-- The random target and the field, exchanged. -/
theorem exch_ae {J J' : Measure HField} [IsProbabilityMeasure J] [IsProbabilityMeasure J'] (hJ : HasLawOn J (exchangeSigned K) J')
    {ν : Measure ℂ} [IsFiniteMeasure ν] :
    AEMeasurable (fun p : ℂ × HField => (localCoord exchange p.1, exchangeSigned K p.2)) (ν.prod J) ∧
      (ν.prod J).map (fun p : ℂ × HField => (localCoord exchange p.1, exchangeSigned K p.2)) = (ν.map (localCoord exchange)).prod J' := by
  obtain ⟨h1, h2⟩ := hJ
  have h3 : ∀ᵐ p ∂ν.prod J, exchangeSigned K p.2 = h1.mk _ p.2 := Measure.quasiMeasurePreserving_snd.ae h1.ae_eq_mk
  have hF : Measurable (Prod.map (localCoord exchange) (h1.mk (exchangeSigned K))) := meas_exch.prodMap h1.measurable_mk
  have h4 : (fun p : ℂ × HField => (localCoord exchange p.1, exchangeSigned K p.2)) =ᵐ[ν.prod J] Prod.map (localCoord exchange) (h1.mk (exchangeSigned K)) :=
    h3.mono fun p h => Prod.ext rfl h
  refine ⟨⟨_, hF, h4⟩, ?_⟩
  rw [Measure.map_congr h4, ← Measure.map_prod_map ν J meas_exch h1.measurable_mk, ← Measure.map_congr h1.ae_eq_mk, h2]

theorem curve_eq_null {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → Curve} (ha : AEMeasurable a P) (hb : AEMeasurable b P) :
    NullMeasurableSet {ω | a ω = b ω} P := by
  have h1 := nullMeasurableSet_eq_fun (CurveRepMeasurable.measurable_rep.comp_aemeasurable ha) (CurveRepMeasurable.measurable_rep.comp_aemeasurable hb)
  refine (congrArg (NullMeasurableSet · P) (Set.ext fun ω => ?_)).mpr h1
  exact ⟨fun h => congrArg Curve.rep h, fun h => by show a ω = b ω; rw [← N17_2Chart.ofRaw_rep (a ω), ← N17_2Chart.ofRaw_rep (b ω)]; exact congrArg Curve.ofRaw h⟩

/-- **The stops at a random target.** -/
theorem stp_prod (h35 : N51_1Fin.Open35_3) (h66 : Used66_3) (h67 : Open67_1) (hK : narrow K) {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) :
    ∀ᵐ p ∂ν.prod (Word.bare.field K), Stp K p.1 p.2 := by
  have hc : Word.bare.complement K = criticalPair K := N36_2Fin.bare_compl K
  have hb : Word.bare.stoppedProfile K := by
    refine ⟨N36_2Fin.bare_legal, fun e r _ => ?_⟩
    rw [N36_2Fin.bare_cum']
    exact ⟨by norm_num, by unfold avoid; linarith [hK.1]⟩
  have hu0 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨p1, p2, -⟩ := h67 K .bare Complex.I hK hb hu0
  rw [hc] at p1 p2
  have b1 : Word.bare.branching K := N49_5Fin.branching_of hK (Or.inl rfl)
  have b2 : (criticalPair K).branching K := N49_5Fin.branching_of hK (Or.inr rfl)
  have i1 : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have i2 : IsProbabilityMeasure ((criticalPair K).field K) := N7_1F.isProb_word K _
  have hν' : ∀ᵐ v ∂ν.map (localCoord exchange), v ∈ H :=
    (ae_map_iff meas_exch.aemeasurable (isOpen_lt continuous_const Complex.continuous_im).measurableSet).2 (hν.mono fun v => exch_H)
  obtain ⟨e1, e2⟩ := exch_ae (K := K) p2 (ν := ν)
  have l1 := law_prod h35 h66 h67 hK b1 hb hν
  have l2 := law_prod h35 h66 h67 hK b2 p1 hν'
  rw [← e2] at l2
  have l3 := ae_of_ae_map e1 l2
  have a1 : ∀ s : Side, AEMeasurable (fun p : ℂ × HField => (armOf .bare s.opp (s.select 0 (-1)) p.1 (geometricBanks K .bare p.1 p.2 s)).map exchange) (ν.prod (Word.bare.field K)) := fun s =>
    N56_9Fin.aem_map N17_2Rev.continuous_exchange.measurable (arm_prod h35 h66 hK b1 hν s) (Eventually.of_forall fun p => N17_2Rev.continuous_exchange.continuousOn)
  have a2 : ∀ s : Side, AEMeasurable (fun p : ℂ × HField => armOf (criticalPair K) s.opp.opp (s.opp.select 0 (-1)) (localCoord exchange p.1)
      (geometricBanks K (criticalPair K) (localCoord exchange p.1) (exchangeSigned K p.2) s.opp)) (ν.prod (Word.bare.field K)) := fun s => by
    have h := arm_prod h35 h66 hK b2 hν' s.opp
    rw [← e2] at h
    exact h.comp_aemeasurable e1
  -- the arms are those of the banks
  have q : ∀ v ∈ H, ∀ g, stoppingLaw K .bare v g → properShape K .bare v g (geometricBanks K .bare v g) →
      stoppingLaw K (criticalPair K) (localCoord exchange v) (exchangeSigned K g) →
      properShape K (criticalPair K) (localCoord exchange v) (exchangeSigned K g) (geometricBanks K (criticalPair K) (localCoord exchange v) (exchangeSigned K g)) →
      (stopsExchange K .bare v g ↔ ∀ s : Side, armOf (criticalPair K) s.opp.opp (s.opp.select 0 (-1)) (localCoord exchange v)
        (geometricBanks K (criticalPair K) (localCoord exchange v) (exchangeSigned K g) s.opp) =
          (armOf .bare s.opp (s.select 0 (-1)) v (geometricBanks K .bare v g s)).map exchange) := by
    intro v hv g h1 h2 h3 h4
    show (∀ s : Side, stoppedArm K (Word.bare.complement K) _ _ s.opp = _) ↔ _
    rw [hc]
    refine forall_congr' fun s => ?_
    rw [arm_eq (exch_H hv) (ban_of h4 (exch_H hv) s.opp) h3, arm_eq hv (ban_of h2 hv s) h1]
    rfl
  have hN := NullMeasurableSet.iInter fun s => curve_eq_null (a2 s) (a1 s)
  have h5 : ∀ᵐ p ∂ν.prod (Word.bare.field K), p ∈ ⋂ s : Side, {p : ℂ × HField | armOf (criticalPair K) s.opp.opp (s.opp.select 0 (-1)) (localCoord exchange p.1)
      (geometricBanks K (criticalPair K) (localCoord exchange p.1) (exchangeSigned K p.2) s.opp) =
        (armOf .bare s.opp (s.select 0 (-1)) p.1 (geometricBanks K .bare p.1 p.2 s)).map exchange} := by
    refine ae_prod_null hN ?_
    filter_upwards [hν, Measure.ae_ae_of_ae_prod l1, Measure.ae_ae_of_ae_prod l3] with v hv h1 h3
    filter_upwards [(h67 K .bare v hK hb hv).2.2, h1, h3] with g k1 k2 k3
    exact mem_iInter.2 ((q v hv g k2.2.2 k2.2.1 k3.2.2 k3.2.1).1 k1.2)
  filter_upwards [l1, l3, h5] with p k1 k2 k3
  exact ⟨k1.2.1, k1.2.2, (q p.1 k1.1 p.2 k1.2.2 k1.2.1 k2.2.2 k2.2.1).2 (mem_iInter.1 k3)⟩

end IGBlueprint.Lib.N63_5Fin
