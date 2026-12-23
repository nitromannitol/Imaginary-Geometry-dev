import IGBlueprint.Lib.N46_1DiskRep
import IGBlueprint.Lib.N46_1ChartCodes
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N43_4FinJrt
import IGBlueprint.Lib.N19_1RepComp
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N29_8Lens
import IGBlueprint.Lib.N7_1Field

/-!
# 46.1: the chart codes lie on the two arms of the disk picture

At the point of the chart over `u` the disk picture of 44.3 holds together with the inclusion of the line codes of
the chart field in its two arms. Only the property as a whole is measurable there, so it is transported as one
analytic set.
-/

set_option autoImplicit false

attribute [-instance] IGBlueprint.curveTopology
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (codeO Pair)

/-! ### The codes before they are moved -/

/-- The chart code before it is moved by the affine map. -/
def preCode (K : ℝ) (s : Side) (z : ℂ) (W O : Window) (g : HField) : Curve :=
  codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) W O
    (restrictField O (pullAdd hWin (affH z) (fun _ => 0) (-g)))

/-- The pairs of codes of a family of windows. -/
def chartCodeSeq (K : ℝ) (U : ℕ → Window × Window) (z : ℂ) (g : HField) : ℕ → Curve × Curve :=
  fun j => (preCode K .left z (U j).1 (U j).2 g, preCode K .right z (U j).1 (U j).2 g)

private def baseH (z : ℂ) : ℂ := if z ∈ H then z else Complex.I

private theorem baseH_mem (z : ℂ) : baseH z ∈ H := by
  unfold baseH
  split
  · assumption
  · show 0 < Complex.I.im
    simp

private theorem measurableSet_H : MeasurableSet H :=
  (isOpen_lt continuous_const Complex.continuous_im).measurableSet

private theorem measurable_baseH : Measurable baseH :=
  Measurable.ite measurableSet_H measurable_id measurable_const

private theorem measurable_pull_aff :
    Measurable fun p : HField × ℂ => pullAdd hWin (affH (baseH p.2)) (fun _ => 0) p.1 := by
  refine IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
    (fun w => affH (baseH w)) (fun _ _ => 0) ?_ ?_ ?_ ?_ (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)
  · intro w
    unfold affH
    exact ((differentiable_id.const_mul _).add_const _).differentiableOn
  · intro w a _ b _ h
    have hw : (0 : ℝ) < (baseH w).im := baseH_mem w
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hw.ne') (add_right_cancel h)
  · intro w v hv
    have hw : (0 : ℝ) < (baseH w).im := baseH_mem w
    have hv' : (0 : ℝ) < v.im := hv
    show 0 < (affH (baseH w) v).im
    simpa [affH] using mul_pos hw hv'
  · intro v _
    unfold affH
    exact ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp measurable_baseH)).mul_const v).add
      (Complex.measurable_ofReal.comp (Complex.measurable_re.comp measurable_baseH))

private theorem measurable_moved {O : Window} (hle : O ≤ hWin) :
    Measurable fun q : ℂ × HField => restrictField O
      (pullAdd hWin (affH (baseH q.1)) (fun _ => 0) (-q.2)) := by
  have h1 : Measurable fun q : ℂ × HField => pullAdd hWin (affH (baseH q.1)) (fun _ => 0) (-q.2) :=
    Measurable.comp (f := fun q : ℂ × HField => (-q.2, q.1)) measurable_pull_aff
      (((IGBlueprint.Lib.N7_1F.measurable_neg_fld).comp measurable_snd).prodMk measurable_fst)
  exact Measurable.comp (g := fun h : HField => restrictField O h)
    (IGBlueprint.Lib.N25_2.measurable_restrictField hle) h1

private theorem measurable_preCode (K : ℝ) (hK : 8 ≤ K) (s : Side) (W O : Window)
    (hO : Pair H (W, O)) (hI : Complex.I ∈ points W) :
    Measurable fun q : ℂ × HField => preCode K s (baseH q.1) W O q.2 := by
  have hk := (N43_3Fin.dual_flowing hK).1
  have hcm : Measurable (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) W O) :=
    N43_1Fin.measurable_codeO (N43_1Fin.flow_good hk)
      (N43_1Fin.version_of N43_2Fin.frozen28_3 hk) hI hO.ins _
  have hle : O ≤ hWin := fun v hv => hO.sub (subset_closure hv)
  exact Measurable.comp hcm (measurable_moved hle)

private theorem measurable_codes (K : ℝ) (hK : 8 ≤ K) (U : ℕ → Window × Window)
    (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1) :
    Measurable fun q : ℂ × HField => chartCodeSeq K U (baseH q.1) q.2 :=
  measurable_pi_iff.2 fun j =>
    (measurable_preCode K hK .left _ _ (hU j).1 (hU j).2).prodMk
      (measurable_preCode K hK .right _ _ (hU j).1 (hU j).2)

/-! ### The analytic set -/

/-- The disk picture whose two arms carry the codes, moved by the affine map. -/
def CodedSet : Set (ℂ × Curve × (ℕ → Curve × Curve)) :=
  {x | ∃ L R : Curve, ChartPicture x.1 x.2.1 L R ∧ ∀ j n : ℕ,
    atInfinity (affH x.1) ((x.2.2 j).1.rep (denseSeq unitInterval n)) ∈ L.trace ∧
      atInfinity (affH x.1) ((x.2.2 j).2.rep (denseSeq unitInterval n)) ∈ R.trace}

private theorem measurable_act : Measurable fun p : ℂ × Sph => atInfinity (affH p.1) p.2 := by
  have e : (fun p : ℂ × Sph => atInfinity (affH p.1) p.2) =
      fun p => if p.2 = OnePoint.infty then OnePoint.infty else pt (affH p.1 (value p.2)) := by
    funext ⟨z, x⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [if_pos rfl]
      rfl
    | coe w =>
      rw [if_neg (OnePoint.coe_ne_infty w)]
      rfl
  rw [e]
  refine Measurable.ite (measurable_snd (measurableSet_singleton _)) measurable_const ?_
  refine continuous_pt.measurable.comp ?_
  unfold affH
  exact (((Complex.measurable_ofReal.comp (Complex.measurable_im.comp measurable_fst)).mul
    (IGBlueprint.Lib.N1_1.measurable_value.comp measurable_snd))).add
    (Complex.measurable_ofReal.comp (Complex.measurable_re.comp measurable_fst))

theorem analyticSet_coded : AnalyticSet CodedSet := by
  set τ := denseSeq unitInterval with hτ
  set S : Set (Data × (ℕ → Curve × Curve)) := {y | Good y.1} ∩
    ((⋂ (j : ℕ) (n : ℕ), {y | atInfinity (affH y.1.1) ((y.2 j).1.rep (τ n)) ∈ y.1.2.2.1.trace}) ∩
      (⋂ (j : ℕ) (n : ℕ), {y | atInfinity (affH y.1.1) ((y.2 j).2.rep (τ n)) ∈ y.1.2.2.2.1.trace}))
    with hS
  have e : CodedSet = (fun y : Data × (ℕ → Curve × Curve) => (y.1.1, y.1.2.1, y.2)) '' S := by
    ext ⟨z, c, d⟩
    constructor
    · rintro ⟨L, R, h, hd⟩
      obtain ⟨F, t, hg⟩ := good_of_chartPicture h
      refine ⟨((z, c, L, R, F, t), d), ⟨hg, ?_, ?_⟩, rfl⟩
      · exact mem_iInter₂.2 fun j n => (hd j n).1
      · exact mem_iInter₂.2 fun j n => (hd j n).2
    · rintro ⟨y, ⟨hy, h1, h2⟩, e⟩
      cases e
      exact ⟨_, _, chartPicture_of_good hy,
        fun j n => ⟨mem_iInter₂.1 h1 j n, mem_iInter₂.1 h2 j n⟩⟩
  have hrep := IGBlueprint.Lib.CurveRepMeasurable.measurable_rep
  have hz : Measurable fun y : Data × (ℕ → Curve × Curve) => y.1.1 := measurable_fst.comp measurable_fst
  have hL : Measurable fun y : Data × (ℕ → Curve × Curve) => y.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hR : Measurable fun y : Data × (ℕ → Curve × Curve) => y.1.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hd : ∀ j : ℕ, Measurable fun y : Data × (ℕ → Curve × Curve) => y.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  have hpt : ∀ (n : ℕ) {c : Data × (ℕ → Curve × Curve) → Curve}, Measurable c →
      Measurable fun y => atInfinity (affH y.1.1) ((c y).rep (τ n)) := fun n c hc =>
    measurable_act.comp (hz.prodMk ((continuous_eval_const (τ n)).measurable.comp (hrep.comp hc)))
  have hS' : MeasurableSet S := by
    refine (measurableSet_good.preimage measurable_fst).inter ((MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun n => ?_))
    · exact ((hpt n (measurable_fst.comp (hd j))).prodMk hL) N43_4Fin.measurableSet_mem_trace
    · exact ((hpt n (measurable_snd.comp (hd j))).prodMk hR) N43_4Fin.measurableSet_mem_trace
  rw [e]
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  haveI : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  exact hS'.analyticSet_image (hz.prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))

/-! ### The inclusions from dense times -/

private theorem continuous_act {z : ℂ} (hz : z ∈ H) : Continuous (atInfinity (affH z)) := by
  have ha : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (show (0 : ℝ) < z.im from hz))
  have e : affH z = ((Homeomorph.mulLeft₀ (z.im : ℂ) ha).trans (Homeomorph.addRight (z.re : ℂ))) := rfl
  rw [e]
  exact N59_2Fin.continuous_atInfinity (Homeomorph.continuous _) (Homeomorph.map_cocompact _).le

private theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by simp only [Curve.run, dif_pos ht]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, t.2, by simp only [Curve.run, dif_pos t.2, Subtype.coe_eta]⟩

private theorem map_subset_iff {z : ℂ} (hz : z ∈ H) (c L : Curve) :
    (c.map (atInfinity (affH z))).trace ⊆ L.trace ↔
      ∀ n : ℕ, atInfinity (affH z) (c.rep (denseSeq unitInterval n)) ∈ L.trace := by
  have hc := continuous_act hz
  rw [N7_3Base.curve_trace_map isCompact_univ hc.continuousOn (subset_univ _), trace_eq_range,
    image_subset_iff, range_subset_iff]
  refine ⟨fun h n => h _, fun h t => ?_⟩
  have hcl : IsClosed {t : unitInterval | atInfinity (affH z) (c.rep t) ∈ L.trace} :=
    (N19_1Rep.trace_closed L).preimage (hc.comp (map_continuous c.rep))
  have hsub : range (denseSeq unitInterval) ⊆
      {t : unitInterval | atInfinity (affH z) (c.rep t) ∈ L.trace} := by
    rintro _ ⟨n, rfl⟩
    exact h n
  exact closure_minimal hsub hcl (denseRange_denseSeq unitInterval t)

private theorem coded_iff (K : ℝ) (U : ℕ → Window × Window) {z : ℂ} (hz : z ∈ H) (g : HField) (c : Curve) :
    CodedPicture K U z g c ↔ (z, c, chartCodeSeq K U z g) ∈ CodedSet := by
  refine exists_congr fun L => exists_congr fun R => and_congr_right fun _ => ?_
  have h : ∀ (s : Side) (j : ℕ) (M : Curve),
      (chartCode K s z (U j).1 (U j).2 g).trace ⊆ M.trace ↔ ∀ n : ℕ,
        atInfinity (affH z) ((preCode K s z (U j).1 (U j).2 g).rep (denseSeq unitInterval n)) ∈ M.trace :=
    fun s j M => map_subset_iff hz _ M
  constructor
  · intro hc j n
    exact ⟨(h .left j L).1 (hc j).1 n, (h .right j R).1 (hc j).2 n⟩
  · intro hc j
    exact ⟨(h .left j L).2 fun n => (hc j n).1, (h .right j R).2 fun n => (hc j n).2⟩

/-! ### At a fixed point, and at an independent point -/

/-- The disk picture carrying the codes. -/
def Coded (K : ℝ) (U : ℕ → Window × Window) (z : ℂ) (g : HField) : Prop :=
  (graphPath K (criticalPair K) g).trace = closure half ∧
    CodedPicture K U z g (graphPath K (criticalPair K) g)

private theorem coded_fixed (K : ℝ) (hK : 8 ≤ K)
    (h434 : type_of% @IGBlueprint.n43_4) (h44 : type_of% @IGBlueprint.n44_3)
    (U : ℕ → Window × Window) (z : ℂ) (hz : z ∈ H)
    (h3 : ∀ᵐ g ∂(criticalPair K).field K, ∀ (s : Side) (j : ℕ),
      (chartCode K s z (U j).1 (U j).2 g).trace ⊆ (armPath K s z g).trace) :
    ∀ᵐ g ∂(criticalPair K).field K, Coded K U z g := by
  filter_upwards [disk_fixed K hK h434 h44 z hz, h3] with g h1 h2
  refine ⟨h1.1, _, _, h1.2, fun j => ⟨?_, ?_⟩⟩
  · simpa [armPath, Side.select] using h2 .left j
  · simpa [armPath, Side.select] using h2 .right j

private theorem ae_of_indep {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω → X) (g : Ω → Y) (hz : Measurable z) (hg : Measurable g)
    (hind : IndepFun z g P) (S : Set (X × Y)) (hS : NullMeasurableSet S ((P.map z).prod (P.map g)))
    (hfix : ∀ w, ∀ᵐ γ ∂P.map g, (w, γ) ∈ S) : ∀ᵐ x ∂P, (z x, g x) ∈ S := by
  have hprod : P.map (fun x => (z x, g x)) = (P.map z).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable hg.aemeasurable).1 hind
  haveI : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hae : ∀ᵐ p ∂(P.map z).prod (P.map g), p ∈ S := by
    obtain ⟨B, hBs, hBm, hBae⟩ := hS.compl.exists_measurable_subset_ae_eq
    have h0 : (P.map z).prod (P.map g) B = 0 := by
      rw [Measure.prod_apply hBm]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w => ?_)
      exact measure_eq_zero_iff_ae_notMem.2 ((hfix w).mono fun γ h hγ => hBs hγ h)
    rw [ae_iff]
    exact (measure_congr hBae).symm.trans h0
  rw [← hprod] at hae
  exact ae_of_ae_map (hz.prodMk hg).aemeasurable hae

private theorem coded_law (K : ℝ) (hK : 8 ≤ K)
    (h434 : type_of% @IGBlueprint.n43_4) (h44 : type_of% @IGBlueprint.n44_3)
    (U : ℕ → Window × Window) (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1)
    (h3 : ∀ z ∈ H, ∀ᵐ g ∂(criticalPair K).field K, ∀ (s : Side) (j : ℕ),
      (chartCode K s z (U j).1 (U j).2 g).trace ⊆ (armPath K s z g).trace)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → HField) (z : Ω → ℂ)
    (hg : Measurable g) (hz : Measurable z) (hlaw : P.map g = (criticalPair K).field K)
    (hind : IndepFun z g P) : ∀ᵐ x ∂P, z x ∈ H → Coded K U (z x) (g x) := by
  obtain ⟨hfill, hnn, htwo⟩ := critical_adjacent_filling hK
  obtain ⟨f, a, b, hf⟩ := IGBlueprint.Lib.N43_3Fin.exists_strip
  have hb : Bornology.IsBounded (points dWin) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    show interior D ⊆ Metric.ball 0 1
    exact interior_subset
  obtain ⟨⟨hconc, hproj, -⟩, -⟩ := h44 K (criticalPair K) dWin a b f hK hfill hnn hb hf
  have hc : Measurable (highFill K (criticalPair K)) := hconc.1.1
  have heq := (hproj.2.2.2 hfill).1
  set F := (criticalPair K).field K with hF
  set c := highFill K (criticalPair K) with hcdef
  haveI : IsProbabilityMeasure F := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map z) := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  set S : Set (ℂ × HField) := {p | p.1 ∈ H → Coded K U p.1 p.2} with hS
  have hSm : NullMeasurableSet S ((P.map z).prod F) := by
    set Φ : ℂ × HField → ℂ × Curve × (ℕ → Curve × Curve) :=
      fun p => (p.1, c p.2, chartCodeSeq K U (baseH p.1) p.2) with hΦ
    have hΦm : Measurable Φ :=
      measurable_fst.prodMk ((hc.comp measurable_snd).prodMk (measurable_codes K hK U hU))
    have h1 : NullMeasurableSet (Φ ⁻¹' CodedSet) ((P.map z).prod F) :=
      (IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic (((P.map z).prod F).map Φ)
        analyticSet_coded).preimage ⟨hΦm, Measure.AbsolutelyContinuous.rfl⟩
    refine ((measurable_fst measurableSet_H).compl.nullMeasurableSet.union h1).congr ?_
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    have hg1 : ∀ᵐ γ ∂F, (graphPath K (criticalPair K) γ).trace = closure half ∧
        c γ = graphPath K (criticalPair K) γ := by
      filter_upwards [disk_fixed K hK h434 h44 Complex.I hI, heq] with γ g1 ge
      exact ⟨g1.1, ge⟩
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P.map z) (ν := F)).ae hg1] with p hp
    refine propext ?_
    change (p.1 ∉ H ∨ Φ p ∈ CodedSet) ↔ (p.1 ∈ H → Coded K U p.1 p.2)
    rw [imp_iff_not_or]
    refine or_congr_right' fun hn => ?_
    have hw : p.1 ∈ H := not_not.1 hn
    have hb' : baseH p.1 = p.1 := if_pos hw
    change (p.1, c p.2, chartCodeSeq K U (baseH p.1) p.2) ∈ CodedSet ↔ Coded K U p.1 p.2
    rw [hb', hp.2, ← coded_iff K U hw]
    exact ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩
  have h := ae_of_indep P z g hz hg hind S (hlaw.symm ▸ hSm) (fun w => by
    rw [hlaw]
    by_cases hw : w ∈ H
    · filter_upwards [coded_fixed K hK h434 h44 U w hw (h3 w hw)] with γ hγ
      exact fun _ => hγ
    · exact Eventually.of_forall fun γ h => absurd h hw)
  exact h

/-! ### The piece -/

private theorem lensMap_injOn (K : ℝ) (p : Seed) (d : Walls) (hs : sectorShape K p d) :
    InjOn (lensMap (occupiedStrip p d)) H := by
  obtain ⟨-, -, hne, hexp, hlens, -⟩ := hs
  obtain ⟨w, hw⟩ := hne
  obtain ⟨l₁, ho, hsc, -⟩ := hlens _ ⟨w, hw, rfl⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled :=
    Classical.epsilon_spec (p := fun l : Lens => l.occupied p d ∧ l.scaled) ⟨l₁, ho, hsc⟩
  have hv : (occupiedStrip p d).valid := hsp.1.1.1
  have hsub : points (occupiedStrip p d).dom ⊆ sectorInterior p d := by
    obtain ⟨a, -, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
    rw [he]
    exact connectedComponentIn_subset _ _
  set l := occupiedStrip p d with hl
  have hmaps : MapsTo l.liftMap H (points l.dom) := fun v hvH =>
    (N29_8Lens.dom_image hv).subset (mem_image_of_mem _ hvH)
  have hinjL : InjOn l.liftMap H := fun v hvH w' hw' h => by
    have := hv.1.2.2.1.injOn (x₁ := pt v) ⟨v, hvH, rfl⟩ (x₂ := pt w') ⟨w', hw', rfl⟩
      (congrArg pt h)
    exact OnePoint.coe_injective this
  have hneg : ∀ z ∈ H, -z⁻¹ ∈ H := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      exact lt_irrefl (0 : ℝ) (by simpa [H, QuantumZipper.H] using hz)
    change 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  intro a ha b hb h
  have h1 : l.liftMap (-a⁻¹) = l.liftMap (-b⁻¹) :=
    hexp (hsub (hmaps (hneg a ha))) (hsub (hmaps (hneg b hb))) h
  exact inv_injective (neg_injective (hinjL (hneg a ha) (hneg b hb) h1))

/-- The piece `disk_codes`. -/
theorem disk_codes (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (U : ℕ → Window × Window) (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1)
    (h3 : type_of% @chart_codes_arm)
    (_h19 : type_of% @IGBlueprint.n19_2) (_h29 : type_of% @IGBlueprint.n29_12)
    (_h27 : type_of% @IGBlueprint.n27_3) (_h275 : type_of% @IGBlueprint.n27_5)
    (_h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧ ∀ z ∈ H,
        ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
          z = chartPoint (stripLens p x.rep) u ∧
            CodedPicture K U z (chartField K p x.rep) (chartChord K p x.rep) := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  have hat := at_rep K p hK hp u h40 hc2 (Coded K U) (fun g z hg hz hlaw hind =>
    coded_law K hK h434 h44 U hU (fun w hw => h3 K hK w hw U hU) (wpField p.r) g z hg hz hlaw hind)
  have hshape := ae_sectorShape_rep K p hK hp h40
  filter_upwards [hat, hshape] with x ⟨z0, _, ⟨htr, hpic⟩, huniq⟩ hs _
  refine ⟨htr, fun z hz he => ?_⟩
  obtain ⟨e, hlu⟩ := huniq z hz he
  refine ⟨?_, e ▸ hpic⟩
  have hinj := lensMap_injOn K p (sectorWalls p x.rep) hs
  have e1 : lensMap (stripLens p x.rep) z = Complex.exp u := by
    change Complex.exp ((stripLens p x.rep).liftMap (-z⁻¹)) = _
    rw [hlu]
  unfold chartPoint
  rw [← e1]
  exact (hinj.leftInvOn_invFunOn hz).symm

end IGBlueprint.Lib.N46_1
