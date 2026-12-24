import IGBlueprint.Lib.N78_MokGlu
import IGBlueprint.Lib.N78_MokFld
import IGBlueprint.Lib.N78_MokAsm
import IGBlueprint.Lib.N78_CcdFinCrs

/-!
# Node 78.1, one cut: `JoinStep` from its two parts

`joinStep_of : GlueStep → ChordStep → JoinStep`. The pieces and the rest are drawn independently; the glued line is a measurable choice in the
relation "the line has these pieces and this rest and is an ordered partner".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N77_1Fin (Ana)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Lk Ord lk_ex lk_meas ord_iff ord_meas)
open IGBlueprint.Lib.N79_1Rul (indep_map indep_map_two measurable_piece measurable_rest measurable_upto measurable_edge last_law chart_cont)
open IGBlueprint.Lib.N17_2Layout (mapK measurable_mapK)

attribute [-instance] IGBlueprint.curveTopology

/-- For a fixed held line, the ordered partners are a projection of a Borel set. -/
theorem ordered_ana {I : AnnularCut} (hm : 0 < I.modulus) (A : Curve) (s : Bool) :
    Ana fun B : Curve => I.ordered (if s then (A, B) else (B, A)) := by
  have hstd : StandardBorelSpace (N78_CcdFin.Pth × N78_CcdFin.Pth) := inferInstance
  have hP : Measurable fun B : Curve => (if s then (A, B) else (B, A) : DirectedPair) := by
    cases s
    · exact measurable_id.prodMk measurable_const
    · exact measurable_const.prodMk measurable_id
  refine (Ana.ex (Z := N78_CcdFin.Pth × N78_CcdFin.Pth) (P := fun z : Curve × (N78_CcdFin.Pth × N78_CcdFin.Pth) =>
    (Lk z.2.1 (if s then (A, z.1) else (z.1, A) : DirectedPair).1 ∧ Lk z.2.2 (if s then (A, z.1) else (z.1, A) : DirectedPair).2) ∧ Ord I z.2.1 z.2.2)
    (.of_meas (measurableSet_setOfPred.1 (((lk_meas measurable_snd.fst (hP.comp measurable_fst).fst).inter
      (lk_meas measurable_snd.snd (hP.comp measurable_fst).snd)).inter
        (ord_meas measurable_const measurable_snd.fst measurable_snd.snd))))).congr fun B => ?_
  constructor
  · rintro ⟨⟨β, β'⟩, ⟨h1, h2⟩, h3⟩
    exact (ord_iff hm h1 h2).2 h3
  · intro h
    have hp := Root782.ordered_no_pole I _ h
    obtain ⟨β, h1⟩ := lk_ex (h.1 false).1 hp.1
    obtain ⟨β', h2⟩ := lk_ex (h.1 true).1 hp.2
    exact ⟨(β, β'), ⟨h1, h2⟩, (ord_iff hm h1 h2).1 h⟩

/-- **The gluing in law.** -/
theorem glue_law {S Y : Type} [Countable S] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (μ : S → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {f : S → Y → Y} (hf : ∀ i, Measurable (f i)) {g h : Y → Y} (hg : Measurable g) (hh : Measurable h)
    {O : Y → Prop} (hO : Ana O) (h1 : ∀ᵐ x ∂(Measure.infinitePi μ).prod ρ, ∃ y, O y ∧ (∀ i, f i y = x.1 i) ∧ g y = x.2)
    (h2 : ∀ y y', O y → O y' → (∀ i, f i y = f i y') → h y = h y') :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, O y) ∧ (∀ i, ν.map (f i) = μ i) ∧ iIndepFun f ν ∧
      IndepFun (fun y i => f i y) g ν ∧ IndepFun h g ν ∧ ν.map g = ρ := by
  set Θ := (Measure.infinitePi μ).prod ρ with hT
  have hall : Measurable fun (y : Y) (i : S) => f i y := Measurable.of_eval hf
  have hR : Ana fun z : ((S → Y) × Y) × Y => O z.2 ∧ ((fun i => f i z.2) = z.1.1 ∧ g z.2 = z.1.2) := by
    let _ := upgradeStandardBorel Y
    let _ := upgradeStandardBorel (S → Y)
    exact (hO.comp measurable_snd).and (.of_meas (measurableSet_setOfPred.1
      ((measurableSet_eq_fun (hall.comp measurable_snd) measurable_fst.fst).inter (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst.snd))))
  -- the measurable choice
  obtain ⟨G, hG, hG'⟩ : ∃ G : (S → Y) × Y → Y, Measurable G ∧
      ∀ᵐ x ∂Θ, O (G x) ∧ (fun i => f i (G x)) = x.1 ∧ g (G x) = x.2 := by
    obtain ⟨Z, i1, i2, B, hB, hP⟩ := hR
    let _i := upgradeStandardBorel ((S → Y) × Y)
    let _j := upgradeStandardBorel Y
    have h3 : AnalyticSet {z : ((S → Y) × Y) × Y | O z.2 ∧ ((fun i => f i z.2) = z.1.1 ∧ g z.2 = z.1.2)} := by
      have e : {z : ((S → Y) × Y) × Y | O z.2 ∧ ((fun i => f i z.2) = z.1.1 ∧ g z.2 = z.1.2)} = Prod.fst '' {w : (((S → Y) × Y) × Y) × Z | B w} := by
        ext z
        constructor
        · intro h; obtain ⟨y, hy⟩ := (hP z).1 h; exact ⟨(z, y), hy, rfl⟩
        · rintro ⟨⟨z', y⟩, hy, rfl⟩; exact (hP z').2 ⟨y, hy⟩
      rw [e]; exact (measurableSet_setOfPred.2 hB).analyticSet_image measurable_fst
    obtain ⟨G, hG, h4⟩ := N29_12Fin.exists_selection h3 Θ
    refine ⟨G, hG, ?_⟩
    filter_upwards [h4, h1] with x h5 ⟨y, a1, a2, a3⟩
    exact h5 ⟨y, a1, funext a2, a3⟩
  have ep : (fun x => fun i => f i (G x)) =ᵐ[Θ] Prod.fst := hG'.mono fun x hx => hx.2.1
  have eg : (fun x => g (G x)) =ᵐ[Θ] Prod.snd := hG'.mono fun x hx => hx.2.2
  have hfst : Θ.map Prod.fst = Measure.infinitePi μ := by rw [hT, ← Measure.fst, Measure.fst_prod]
  have hsnd : Θ.map Prod.snd = ρ := by rw [hT, ← Measure.snd, Measure.snd_prod]
  have hind : IndepFun (Prod.fst : (S → Y) × Y → _) Prod.snd Θ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable, hfst, hsnd]
    exact Measure.map_id
  -- the part before the last chamber is a function of the pieces
  obtain ⟨k, hk, hk'⟩ : ∃ k : (S → Y) → Y, Measurable k ∧ (fun x => h (G x)) =ᵐ[Θ] fun x => k x.1 := by
    have h3 : ∀ᵐ x ∂ρ.prod (Measure.infinitePi μ), O (G x.swap) ∧ (fun i => f i (G x.swap)) = x.2 := by
      have : ρ.prod (Measure.infinitePi μ) = Θ.map Prod.swap := Measure.prod_swap.symm
      have h4 : MeasurePreserving Prod.swap (ρ.prod (Measure.infinitePi μ)) Θ := Measure.measurePreserving_swap
      exact (h4.quasiMeasurePreserving.ae hG').mono fun x hx => ⟨hx.1, hx.2.1⟩
    obtain ⟨r, hr⟩ := (Measure.ae_ae_of_ae_prod h3).exists
    refine ⟨fun c => h (G (c, r)), hh.comp (hG.comp (measurable_id.prodMk measurable_const)), ?_⟩
    have h5 : ∀ᵐ x ∂Θ, O (G (x.1, r)) ∧ (fun i => f i (G (x.1, r))) = x.1 := by
      rw [← hfst] at hr
      exact ae_of_ae_map measurable_fst.aemeasurable hr
    filter_upwards [hG', h5] with x a1 a2
    exact h2 _ _ a1.1 a2.1 fun i => congrFun (a1.2.1.trans a2.2.symm) i
  have hν : IsProbabilityMeasure (Θ.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hone : ∀ i, Θ.map (fun x => f i (G x)) = μ i := fun i => by
    have e : (fun x => f i (G x)) =ᵐ[Θ] fun x => x.1 i := ep.mono fun x hx => congrFun hx i
    rw [Measure.map_congr e, ← Measure.infinitePi_map_eval μ i, ← hfst, Measure.map_map (measurable_pi_apply i) measurable_fst]
    rfl
  refine ⟨Θ.map G, hν, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : NullMeasurableSet {y | O y} (Θ.map G) := hO.null _
    show (Θ.map G) {y | O y}ᶜ = 0
    rw [Measure.map_apply₀ hG.aemeasurable h3.compl]
    exact ae_iff.1 (hG'.mono fun x hx => hx.1)
  · rw [Measure.map_map (hf i) hG]; exact hone i
  · refine indep_map hG.aemeasurable hf ?_
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i x => f i (G x)) fun i => (hf i).comp hG).2 ?_
    rw [Measure.map_congr ep, hfst]
    exact congrArg Measure.infinitePi (funext fun i => (hone i).symm)
  · exact indep_map_two hG.aemeasurable hall hg (hind.congr ep.symm eg.symm)
  · refine indep_map_two hG.aemeasurable hh hg ?_
    exact (hind.comp hk measurable_id).congr hk'.symm eg.symm
  · rw [Measure.map_map hg hG, ← hsnd]; exact Measure.map_congr eg

theorem joinStep_of (hG : GlueStep) (hC : ChordStep) : JoinStep := by
  intro p hp j w ⟨hI, hs, hma, ⟨P, hP, hPj⟩, hlast⟩
  have hq : 0 < p.q := hp.1.1
  obtain ⟨X, hX⟩ : ∃ X : Curve, w.1.crossing (if (!j) then (w.2, X) else (X, w.2)) := by
    cases j
    · exact ⟨P.2, by rw [← hPj]; exact hP⟩
    · exact ⟨P.1, by rw [← hPj]; exact hP⟩
  obtain ⟨h1, D₀, hD₀, he, w₀, hw₀, h2⟩ := hC p hp w.1 hI hs hma w.2 X (!j) hX hlast
  obtain ⟨g1, g2, g3⟩ := hG w.1 hI hs w.2 X (!j) hX D₀ hD₀ he
  have hc : Countable (full w.1 w.2 (!j)) := (full_countable hI hs hX.1).to_subtype
  have hBo : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hNe : Nonempty Curve := ⟨Curve.const pole⟩
  have hp1 : ∀ D : full w.1 w.2 (!j), IsProbabilityMeasure (inChart D.1.chart (chordal p.q (w.1.word p (!j) w.2 D.1))) := fun D => by
    have := raw_prob hq (h1 D.1 D.2).1 D.2.1.2.1
    rw [← raw_fst hq (h1 D.1 D.2).1 D.2.1.2.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hm₀ : D₀.marked := hD₀.2.1
  have hpole : pole ∉ closure D₀.U := (Piece.chamberPart w.1 hI hs w.2 X (!j) hX D₀ hD₀ he).2.2.2
  have hp2 : IsProbabilityMeasure ((inChart D₀.chart (chordal p.q w₀)).map (fun B => B.through w.1.oneEdge)) := by
    have hch : IsProbabilityMeasure (chordal p.q w₀) := by
      have := N4_1.isProbabilityMeasure_paired hq hw₀.1.1
      rw [← N15_6.paired_fst hq hw₀.1.1]
      exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    rw [last_law hm₀ hpole hq hw₀.1.1]
    exact (Measure.isProbabilityMeasure_map_iff ((measurable_edge w.1).comp (measurable_mapK (chart_cont hm₀))).aemeasurable).2 inferInstance
  have key : ∀ᵐ x ∂(Measure.infinitePi fun D : full w.1 w.2 (!j) => inChart D.1.chart (chordal p.q (w.1.word p (!j) w.2 D.1))).prod
      ((inChart D₀.chart (chordal p.q w₀)).map (fun B => B.through w.1.oneEdge)),
      ∃ B, w.1.ordered (if (!j) then (w.2, B) else (B, w.2)) ∧ (∀ D : full w.1 w.2 (!j), D.1.piece B = x.1 D) ∧
        B.after (B.through {D₀.enter}) = x.2 := by
    have a1 : ∀ᵐ c ∂(Measure.infinitePi fun D : full w.1 w.2 (!j) => inChart D.1.chart (chordal p.q (w.1.word p (!j) w.2 D.1))),
        ∀ D : full w.1 w.2 (!j), GoodPiece w.1 (!j) D.1 (c D) := ae_all_iff.2 fun D =>
      (measurePreserving_eval_infinitePi _ D).quasiMeasurePreserving.ae (h1 D.1 D.2).2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a1, Measure.quasiMeasurePreserving_snd.ae h2] with x b1 b2
    exact g1 x.1 b1 x.2 b2
  obtain ⟨ν, hν, c1, c2, c3, c4, c5, c6⟩ := glue_law _ _ (f := fun (D : full w.1 w.2 (!j)) (B : Curve) => D.1.piece B)
    (fun D => measurable_piece D.1) (measurable_rest D₀.enter) (measurable_upto D₀.enter) (ordered_ana hI.2.2.2.1 w.2 (!j)) key
    fun B B' b1 b2 b3 => g3 B B' b1 b2 fun D hD => b3 ⟨D, hD⟩
  refine ⟨ν, hν, fun D hD => ⟨(h1 D hD).1, (measurable_piece D).aemeasurable, c2 ⟨D, hD⟩⟩, c3, ⟨D₀, hD₀, he, w₀, hw₀, c4, ?_⟩,
    c1.mono fun B hB => g2 B hB, c1⟩
  refine ⟨(measurable_upto _).aemeasurable, (measurable_rest _).aemeasurable, aemeasurable_const, Eventually.of_forall fun _ => hp2, fun E F hE hF => ?_⟩
  have := (indepFun_iff_measure_inter_preimage_eq_mul.1 c5) E F hE hF
  rw [setLIntegral_const, ← c6, Measure.map_apply (measurable_rest _) hF, mul_comm]
  exact this

end IGBlueprint.Lib.N78_Mok

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib

/-- **`flow_kernel` from the three open parts**, in the words of the statement. -/
theorem flow_kernel_of_parts (hG : N78_Mok.GlueStep) (hC : N78_Mok.ChordStep) (hD : N78_Mok.CodeStep) (p : PairParameters) (hp : p.good) (j : Bool)
    (σ : Measure (AnnularCut × Curve)) [IsFiniteMeasure σ] :
    ∃ κ : AnnularCut × Curve → Measure Curve,
      (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ σ ∧
        ∀ᵐ w ∂σ, CutHeld p j w → FlowPart w.1 p w.2 (!j) (κ w) :=
  N78_Mok.flow_kernel_of (N78_Mok.joinStep_of hG hC) hD N78_Mok.fieldStep p hp j σ

end IGBlueprint.E3
