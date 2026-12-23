import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N66_3FinSpl

/-!
# Node 72.6: the assembly

`law_of`: the law of the disks given the banks, from the parts. `statement_of_parts`: 72.6 from the parts and the inputs of the first half.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N66_1Fin (Heights)

attribute [-instance] curveTopology

variable {p : ConeProfile} {Z : BankPair}

theorem K0 (hp : Fit p) : 0 < p.K := by linarith [hp.1.1]

/-- The joint law of the graph path and the field. -/
theorem paired_path {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    Measurable (fun h => (graphPath K w h, h)) ∧ (w.field K).map (fun h => (graphPath K w h, h)) = paired K w := by
  have h0 := N15_6.fieldGraph_graphPath hK hw
  have hm : Measurable fun h : HField => (graphPath K w h, h) := h0.1.prodMk measurable_id
  refine ⟨hm, ?_⟩
  rw [← N37_3.paired_snd hK hw, Measure.map_map hm measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h0.2] with q hq
  exact Prod.ext hq rfl

/-- **From the fields and the graphs to the law of the disks.** -/
theorem comp_of (hp : Fit p) {d : Chamber → RoundCell} {J : Measure DiskPair} (hd : ∀ C ∈ Z.disks, Cell p Z C (d C)) (hF : FieldLaw p Z d J)
    (hG : ∀ C ∈ Z.disks, ∀ᵐ x ∂J, C.piece (p.lift x) = (graphPath p.K ((d C).b.innerWord p.K) (cellField p (d C) x)).map ((d C).f ∘ exchange)) :
    (∀ C ∈ Z.disks, HasLawOn J (fun x => ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)), cellField p (d C) x))
      (paired p.K ((d C).b.innerWord p.K))) ∧
    iIndepFun (fun C : Z.disks => fun x => ((C.val.piece (p.lift x)).map (exchange ∘ InverseOn (d C.val).f (closure half)), cellField p (d C.val) x)) J := by
  have hK := K0 hp
  have hq : ∀ C ∈ Z.disks, ∀ᵐ x ∂J, ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)), cellField p (d C) x) =
      (graphPath p.K ((d C).b.innerWord p.K) (cellField p (d C) x), cellField p (d C) x) := fun C hC => by
    have h1 : ∀ᵐ g ∂((d C).b.innerWord p.K).field p.K, (graphPath p.K ((d C).b.innerWord p.K) g).trace ⊆ closure half := by
      filter_upwards [N66_3Fin.graph_joint hK (hd C hC).legal, N47_2FinLaw.graph_half hK (hd C hC).legal] with g a1 a2
      rw [a1]; exact a2
    rw [← (hF.1 C hC).2] at h1
    filter_upwards [ae_of_ae_map (hF.1 C hC).1 h1, hG C hC] with x a1 a2
    refine Prod.ext ?_ rfl
    show (C.piece (p.lift x)).map _ = _
    rw [a2]
    exact N57_2Fin.undo (hd C hC).fits.1.1.1.2 (hd C hC).fits.1.2 a1
  refine ⟨fun C hC => ?_, ?_⟩
  · have h1 := paired_path hK (hd C hC).legal.1
    exact N57_2Fin.law_comp (hF.1 C hC) h1.1 h1.2 (hq C hC)
  · exact (hF.2.comp (fun C => fun g : HField => (graphPath p.K ((d C.1).b.innerWord p.K) g, g)) fun C =>
      (paired_path hK (hd C.1 C.2).legal.1).1).congr fun C => (hq C.1 C.2).mono fun x hx => hx.symm

/-- The law of the field from the law of the pair. -/
theorem given_snd {S : Type} [MeasurableSpace S] {P : Measure DiskPair} {F : DiskPair → S} {ν : S → Measure DiskPair} (h : Given P F id ν) :
    Given P F (fun x => x.2) (fun s => (ν s).map Prod.snd) := by
  refine ⟨h.1, measurable_snd.aemeasurable, (Measure.measurable_map _ measurable_snd).comp_aemeasurable h.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1] with s hs
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hs
  · refine (h.2.2.2.2 A (Prod.snd ⁻¹' B) hA (measurable_snd hB)).trans (lintegral_congr fun x => ?_)
    exact (Measure.map_apply measurable_snd hB).symm

/-- **The law of the disks given the banks**, with what holds almost surely for the pair. -/
theorem law_of (hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hM : MeasStep) (hL : LocalStep) (hC : CellStep) (hR : ReadStep)
    (hF : FibreStep) (hG : GraphStep) (p : ConeProfile) (hp : Fit p) :
    ∃ κ, Given (markedLaw p) (banks p) id κ ∧ ∀ᵐ z ∂(markedLaw p).map (banks p), componentLaw p z (κ z) := by
  have hprob := N72_4Fin.prob_marked hp
  have hne : Nonempty (N21_1Pair.RadialCode × DiskField) := ⟨N24_2Fin.pc (default, 0)⟩
  have hbp : Nonempty BankPair := ⟨banks p (default, 0)⟩
  have hdf : Nonempty DiskField := ⟨0⟩
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  set P := markedLaw p with hP
  have hcode : ∀ᵐ x ∂P, N24_2Fin.pd (N24_2Fin.pc x) = x := by
    obtain ⟨ε, -, -, hg⟩ := N72_4Fin.ae_goodW hp
    rw [← N72_3Fin.marginal hp] at hg
    filter_upwards [ae_of_ae_map (N72_3Fin.ae_fst hp) hg] with x hx
    exact N24_2Fin.pd_pc ⟨hx.contW, hx.contV⟩
  have hZ := hM p hp
  obtain ⟨T, hT⟩ := hL p hp hZ
  obtain ⟨κ, ν, g1, g2, pκ, pν, tow⟩ := two_level N24_2Fin.measurable_pc N24_2Fin.measurable_pd hcode hZ hT.green.1
  have hchar : ∀ᵐ x ∂P, ∀ φ : DiskTest, ∫ y, cis (y.2 φ) ∂ν (banks p x, T x) = charGaussian (T x φ) (greenCov (D \ ctr (banks p x)) φ φ) := by
    have hopen : ∀ᵐ x ∂P, IsOpen (D \ ctr (banks p x)) ∧ D \ ctr (banks p x) ⊆ points dWin := by
      filter_upwards [hS p hp] with x hx
      exact ⟨ctr_open hx, by rw [pts_disc]; exact sdiff_subset⟩
    filter_upwards [N27_3K1.fib_char (U := dWin) N31_1Fin.dwin_adm (given_snd g2) hopen hT.green] with x hx φ
    rw [← hx φ]
    exact (integral_map (μ := ν (banks p x, T x)) measurable_snd.aemeasurable
      ((show Continuous cis by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable).symm
  have hfib : ∀ᵐ x ∂P, ∀ d : Chamber → RoundCell, (∀ C ∈ (banks p x).disks, Cell p (banks p x) C (d C)) →
      FieldLaw p (banks p x) d (ν (banks p x, T x)) := by
    have h1 := ae_of_ae_map g2.1 (N72_4Fin.fibre_map g2 (hR p hp))
    have h2 := ae_of_ae_map g2.1 (N72_4Fin.fibre_code g2 (measurable_fst (α := BankPair) (β := DiskField)))
    filter_upwards [hS p hp, hchar, hT.harm, hT.grows, h1, h2] with x a1 a2 a3 a4 a5 a6 d hd
    refine hF p hp x (banks p x) (T x) d _ (pν _) a1 a3 a4 a2 hd ?_
    filter_upwards [a5, a6] with y b1 b2 C hC
    have e : banks p y = banks p x := b2
    rw [e] at b1
    exact b1 C hC _ (hd C hC)
  refine ⟨κ, g1, ?_⟩
  filter_upwards [N72_4Fin.fibre_map g1 (hS p hp), N72_4Fin.fibre_map g1 (hC p hp), N72_4Fin.fibre_map g1 hfib,
    N72_4Fin.fibre_code g1 (measurable_id (α := BankPair)), tow, hG p hp ⟨T, hT⟩ κ g1] with z a1 a2 a3 a4 a5 a6
  have := pκ z
  have a4' : ∀ᵐ y ∂κ z, banks p y = z := a4
  obtain ⟨y, ⟨b1, b2⟩, b3⟩ := ((a1.and a2).and a4').exists
  rw [b3] at b1 b2
  have hnr : Nonempty RoundCell := ⟨⟨fun _ => pole, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
  choose! d hd using b2
  have hFL : FieldLaw p z d (κ z) := by
    refine mix (ρ := κ z) (N := fun y => ν (banks p y, T y)) (fun C hC => meas_cell b1 hC (hd C hC).fits (hd C hC).ground) ?_ a5
    filter_upwards [a3, a4'] with y c1 c2
    have := c1 d (by rw [c2]; exact hd)
    rwa [show FieldLaw p (banks p y) d = FieldLaw p z d by rw [c2]] at this
  have hGr := fun C hC => a6 C hC (d C) (hd C hC) (hFL.1 C hC)
  have h9 := comp_of hp hd hFL hGr
  exact ⟨d, fun C hC => ⟨(hd C hC).fits, (hd C hC).ground, (hd C hC).genuine, (hd C hC).critical, h9.1 C hC, hGr C hC⟩, h9.2⟩

/-- **The second half from the parts.** -/
theorem second_of (hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hM : MeasStep) (hL : LocalStep) (hC : CellStep) (hR : ReadStep)
    (hF : FibreStep) (hG : GraphStep) (hK : CritStep) (p : ConeProfile) (hp : Fit p) : Second p := by
  have hprob := N72_4Fin.prob_marked hp
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨κ, g1, h1⟩ := law_of hS hM hL hC hR hF hG p hp
  refine ⟨κ, g1, ?_⟩
  filter_upwards [h1, N72_4Fin.fibre_map g1 (hK p hp), N72_4Fin.fibre_code g1 (measurable_id (α := BankPair))] with z a1 a2 a3
  refine ⟨a1, ?_⟩
  obtain ⟨d, hd, -⟩ := a1
  filter_upwards [a2, a3] with x b1 b2 B hB C hC hBC
  have e : banks p x = z := b2
  obtain ⟨c1, -, -, c4, c5, -⟩ := hd C hC
  have h2 := c4 (b1 B hB C (by rw [e]; exact hC) hBC (d C) (by rw [e]; exact c1))
  exact ⟨d C, c1, h2, by rw [← h2.2]; exact c5⟩

/-- **72.6 from the parts**, and from the inputs of the first half. -/
theorem statement_of_parts (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (hM : MeasStep) (hL : LocalStep) (hC : CellStep) (hR : ReadStep) (hF : FibreStep) (hG : GraphStep) (hK : CritStep) : Statement := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hRo := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  have hS : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, shape p x (banks p x) := fun p hp =>
    (seamed (N72_2Fin.legal_of_42 h42) N72_3Fin.used72 hO hRo p hp).mono fun x hx => hx.1
  exact fun p hp hr hc => ⟨first_of_inputs hs h2 h3 h4 h25 h35 h42 h46 p hp hr hc, second_of hS hM hL hC hR hF hG hK p ⟨hp, hr, hc⟩⟩

end IGBlueprint.Lib.N72_6Fin
