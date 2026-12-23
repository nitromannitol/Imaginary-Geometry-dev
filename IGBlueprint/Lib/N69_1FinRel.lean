import IGBlueprint.Lib.N69_1FinCod
import IGBlueprint.Lib.N64_2FinSlG
import IGBlueprint.Lib.N64_2FinSlJ

/-!
# Node 69.1: the codes of the gaps form a Borel relation

`meas_crl`: the relation `Crl` is Borel. `exists_code_choice`: a measurable choice of the code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Cod ChtRel chtStep)
open IGBlueprint.Lib.N77_3Fin (HP Maps)
open IGBlueprint.Lib.N64_2Fin (ret cf_ret meas_ev select)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

abbrev Pq : Type := (Curve × Curve) × Cx

theorem mapq (p : HP) : Measurable fun x : Pq => x.2.2 p :=
  have _hbs : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun g : Maps => g p := (continuous_eval_const p).measurable
  h.comp measurable_snd.snd

theorem spq (p : HP) : Measurable fun x : Pq => x.2.1.1.sp p.1 := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun g : C(N47_2FinLaw.Cp, Sph) => g p := (continuous_eval_const p).measurable
  have e : (fun x : Pq => x.2.1.1.sp p.1) = fun x : Pq => x.2.1.1.1.1 p := funext fun x => N47_2FinLaw.Cod.sp_mk _ p.2
  rw [e]
  exact h.comp measurable_snd.fst.fst.fst.fst

theorem meas_cdisk (u : ℂ) : Measurable (coverDisk u) := by
  unfold coverDisk coverTurn
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_exp.comp (measurable_const.div N1_1.measurable_value)).const_mul _)

theorem cdisk_cont (u : ℂ) : ContinuousOn (coverDisk u) half := by
  have h1 : ContinuousOn (fun z : ℂ => pt (cis (2 * u.arg) * Complex.exp (coverTurn z))) H := by
    refine OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn ?_))
    unfold coverTurn
    exact continuousOn_const.div continuousOn_id fun z hz e => by
      have h2 : z = 0 := e
      rw [h2] at hz; exact lt_irrefl (0:ℝ) hz
  rintro _ ⟨z, hz, rfl⟩
  have h2 : ContinuousAt (coverDisk u ∘ pt) z := by
    refine (h1.continuousAt (N1_1.isOpen_H.mem_nhds hz)).congr ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
    show _ = coverDisk u (pt w)
    unfold coverDisk
    rw [ite_eq_right (fun e => by rw [OnePoint.coe_injective e] at hw; exact lt_irrefl (0:ℝ) hw)]; rfl
  exact ((OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 h2).continuousWithinAt

theorem inj_set : MeasurableSet {x : Pq | ∀ p r : HP, p.1 ∈ half → x.2.2 p = x.2.2 r → p = r} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have h := N77_3Fin.Sup.meas_offp (P := Pq) (X := HP × HP) (Φ := fun x y => edist (x.2.2 y.1) (x.2.2 y.2))
    (φ := fun y => infEDist y.1.1 (halfᶜ : Set Sph) ⊓ edist y.1.1 y.2.1)
    ((continuous_infEDist.comp (continuous_subtype_val.comp continuous_fst)).min
      ((continuous_subtype_val.comp continuous_fst).edist (continuous_subtype_val.comp continuous_snd)))
    (fun y => (mapq y.1).edist (mapq y.2)) fun x => (x.2.2.continuous.comp continuous_fst).edist (x.2.2.continuous.comp continuous_snd)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, lt_inf_iff, pos_iff_ne_zero, ne_eq, edist_eq_zero, Prod.forall]
  exact ⟨fun h p r ⟨a, c⟩ e => c (congrArg Subtype.val (h p r (N77_3Fin.Sup.half_pos.1 (pos_iff_ne_zero.2 a)) e)), fun h p r a e => by
    by_contra c; exact h p r ⟨(N77_3Fin.Sup.half_pos.2 a).ne', fun h' => c (Subtype.ext h')⟩ e⟩

/-- **The relation is Borel.** -/
theorem meas_crl (u : ℂ) (n : ℕ) : MeasurableSet {x : Pq | Crl u x.1.1 x.1.2 n x.2} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hne : ({p : HP | p.1 ∈ half} : Set HP).Nonempty := ⟨⟨pt Complex.I, subset_closure ⟨_, by show 0 < Complex.I.im; simp, rfl⟩⟩, _, by show 0 < Complex.I.im; simp, rfl⟩
  obtain ⟨d, h1, h2⟩ := N77_3Fin.Sup.exists_dense hne
  have e : {x : Pq | Crl u x.1.1 x.1.2 n x.2} = ({x : Pq | ChtRel x.1.1 x.1.2 n x.2.1.1} ∩ ({x : Pq | x.2.1.2 ∈ H} ∩
      ({x : Pq | x.2.1.1.1.2 (ret x.2.1.2) = planeList n} ∩ {x : Pq | ‖x.2.1.2‖ = 1}))) ∩ ((⋂ i, {x : Pq | x.2.2 (d i) = coverDisk u (x.2.1.1.sp (d i).1)}) ∩
      {x : Pq | ∀ p r : HP, p.1 ∈ half → x.2.2 p = x.2.2 r → p = r}) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨h.rel, h.h0, (cf_ret (subset_closure h.h0)).symm.trans h.e0, h.one⟩, fun i => h.cov _ (h1 i), h.inj⟩
    · rintro ⟨⟨a1, a2, a3, a6⟩, a4, a5⟩
      refine ⟨a1, a2, (cf_ret (subset_closure a2)).trans a3, a6, fun p hp => ?_, a5⟩
      have hup : ∀ q ∈ half, x.2.1.1.sp q ∈ half := by
        rintro _ ⟨z, hz, rfl⟩; rw [a1.val z (subset_closure hz)]; exact ⟨_, a1.up z hz, rfl⟩
      have hc : ContinuousOn (fun q : HP => coverDisk u (x.2.1.1.sp q.1)) {p : HP | p.1 ∈ half} :=
        (cdisk_cont u).comp ((N47_2FinLaw.sp_cont _).comp continuous_subtype_val.continuousOn fun q _ => q.2) fun q hq => hup _ hq
      have hs : range d ⊆ {p : HP | p.1 ∈ half} := by rintro _ ⟨i, rfl⟩; exact h1 i
      have h3 : EqOn (fun q : HP => x.2.2 q) (fun q : HP => coverDisk u (x.2.1.1.sp q.1)) (range d) := by rintro _ ⟨i, rfl⟩; exact a4 i
      exact h3.of_subset_closure x.2.2.continuous.continuousOn hc hs h2 hp
  rw [e]
  have mc : Measurable fun x : Pq => x.2.1.1 := measurable_snd.fst.fst
  have mz : Measurable fun x : Pq => x.2.1.2 := measurable_snd.fst.snd
  refine (((chtStep n).preimage (measurable_fst.prodMk mc)).inter ((N1_1.isOpen_H.measurableSet.preimage mz).inter
    ((measurableSet_eq_fun (meas_ev mc mz) measurable_const).inter (measurableSet_eq_fun mz.norm measurable_const)))).inter ((MeasurableSet.iInter fun i => ?_).inter inj_set)
  have h4 : Measurable fun x : Pq => coverDisk u (x.2.1.1.sp (d i).1) := (meas_cdisk u).comp (spq (d i))
  have e4 : {x : Pq | x.2.2 (d i) = coverDisk u (x.2.1.1.sp (d i).1)} = {x : Pq | edist (x.2.2 (d i)) (coverDisk u (x.2.1.1.sp (d i).1)) = 0} := by ext x; simp
  rw [e4]
  exact measurableSet_eq_fun ((mapq (d i)).edist h4) measurable_const

/-- **A measurable choice of the code.** -/
theorem exists_code_choice (u : ℂ) (n : ℕ) (μ : Measure (Curve × Curve)) [IsFiniteMeasure μ] :
    ∃ G : Curve × Curve → Cx, Measurable G ∧ ∀ᵐ x ∂μ, (∃ y, Crl u x.1 x.2 n y) → Crl u x.1 x.2 n (G x) := by
  have : Nonempty Maps := ⟨⟨fun p => p.1, continuous_subtype_val⟩⟩
  exact select (meas_crl u n) μ

end IGBlueprint.Lib.N69_1Fin
