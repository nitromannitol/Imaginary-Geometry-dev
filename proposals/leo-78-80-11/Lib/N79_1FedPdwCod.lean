import IGBlueprint.Lib.N79_1FedBev
import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N40_2CorGlue
import IGBlueprint.Lib.N26_1FinRead

/-!
# `WallCode` of node 79.1

`past_congr`: two good radial paths with the same driver up to `s` have the same past up to `s`. `code_ae`: the code of the wall is measurable up to null sets.
`wallCode`: so it is a measurable function of the code of the path stopped at `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPdw

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedBev IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd stdAe_std stdAe_pair pd_pc cod measurable_cod decode_cod)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {s : ℝ≥0}

/-- A path up to an earlier time, for another driver which agrees up to this time. -/
theorem rp_other {r r' : Radial} (h : EqOn r.W r'.W (Iic s)) {A : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} (hP : Rp I x r A τ Pt) (hs : 0 < s) :
    ∃ A', Rp I x r' A' (min τ s) Pt := by
  have hle : ∀ {u : ℝ≥0}, u ≤ min τ s → u ≤ τ ∧ u ≤ s := fun hu => le_min_iff.1 hu
  have h1 : ∀ {u : ℝ≥0}, u ≤ s → radialTip r.W u = radialTip r'.W u := fun hu => N27_1.DiskCongr.radialTip_congr h hu
  have h2 : ∀ {u : ℝ≥0}, u ≤ s → radialCoverTip r.W u = radialCoverTip r'.W u := fun hu => N40_2Cor.coverTip_congr (h.mono (Iic_subset_Iic.2 hu))
  refine ⟨_, lt_min hP.pos hs, hP.cont.mono (Icc_subset_Icc_right (min_le_left _ _)), hP.inj.mono (Icc_subset_Icc_right (min_le_left _ _)),
    fun u hu => hP.re u (hle hu).1, fun u hu h0 => ?_, fun u hu h0 => ?_, rfl⟩
  · rw [← h1 (hle hu).2, ← h2 (hle hu).2]; exact hP.ins u (hle hu).1 h0
  · rw [← h1 (hle hu).2] at h0; exact hP.bd u (hle hu).1 h0

/-- All paths of a cut start at one point. -/
theorem start_same (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rn p I r) (hr' : Rn p I r') (h0 : r.W 0 = r'.W 0) {A A' : Curve} {τ τ' : ℝ≥0}
    {Pt Pt' : ℝ≥0 → ℂ} (hP : Rp I x r A τ Pt) (hP' : Rp I x r' A' τ' Pt') : Pt 0 = Pt' 0 := by
  obtain ⟨α, -, ha, -, -, -, h3⟩ := ref_edge I hI ht
  obtain ⟨-, hlt, -⟩ := ref_read I hI ht
  have key : ∀ {r : Radial} {A : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ}, Rn p I r → Rp I x r A τ Pt → (Pt 0).re = 0 ∧ α (Pt 0).im = r.W 0 := fun {r A τ Pt} hr hP => by
    have hA := hr.run.gen
    have hW0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) := N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)
    have hb : (Pt 0).re = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (hP.re 0 zero_le).1
      obtain ⟨a, b, -⟩ := hP.ins 0 zero_le h
      have := hlt _ a
      rw [b, tip_norm hr.exp, hW0] at this
      simp at this
    refine ⟨hb, ?_⟩
    have := edge_val hA hr.cont hr.exp h3 hP zero_le hb
    rw [hW0] at this
    exact_mod_cast this.symm
  obtain ⟨a, b⟩ := key hr hP
  obtain ⟨a', b'⟩ := key hr' hP'
  exact Complex.ext (a.trans a'.symm) (ha.injective (b.trans (h0.trans b'.symm)))

/-- **The past up to `s` depends only on the driver up to `s`.** -/
theorem past_sub (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rn p I r) (hr' : Rn p I r') (h : EqOn r.W r'.W (Iic s))
    (hl' : ∃ A τ Pt, Rp I x r' A τ Pt) : Past I x r s ⊆ Past I x r' s := by
  rintro w ⟨A, τ, Pt, hP, u, hus, huτ, rfl⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with h0 | h0
  · obtain ⟨A', τ', Pt', hP'⟩ := hl'
    have hu : u = 0 := le_antisymm (hus.trans h0.ge) zero_le
    refine ⟨A', τ', Pt', hP', 0, zero_le, zero_le, ?_⟩
    rw [hu, start_same hI ht hr hr' (h (mem_Iic.2 zero_le)) hP hP']
  · obtain ⟨A', hP'⟩ := rp_other h hP h0
    exact ⟨A', _, Pt, hP', u, hus, le_min huτ hus, rfl⟩

theorem past_congr (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rn p I r) (hr' : Rn p I r') (h : EqOn r.W r'.W (Iic s))
    (hl : ∃ A τ Pt, Rp I x r A τ Pt) (hl' : ∃ A τ Pt, Rp I x r' A τ Pt) : Past I x r s = Past I x r' s :=
  (past_sub hI ht hr hr' h hl').antisymm (past_sub hI ht hr' hr h.symm hl)

/-- The wall by the paths of the family. -/
def wq (F : Fm) (k : ℤ) (o ρ : ℝ) (z : Cod) : Set ℂ := {ζ | ζ ∈ closedBall (o : ℂ) ρ ∧ InP F z (N79_1FedPsd.lift k ζ)}

theorem wq_eq {F : Fm} {z : Cod} (h : Is F I x s z) (k : ℤ) (o ρ : ℝ) : N79_1FedPsd.pastWall I x (pd z).1 s k o ρ = wq F k o ρ z := by
  ext ζ; exact and_congr_right fun _ => h _

theorem wq_meas (F : Fm) (k : ℤ) (o ρ : ℝ) : MeasurableSet {q : Cod × ℂ | q.2 ∈ wq F k o ρ q.1} :=
  (measurableSet_le (measurable_snd.dist measurable_const) measurable_const).inter (inP_meas measurable_fst ((lift_cont k).measurable.comp measurable_snd))

/-- The code of the wall is measurable up to null sets. -/
theorem code_ae (F : Fm) (k : ℤ) (o ρ : ℝ) (Q : Measure Cod) [IsFiniteMeasure Q] : AEMeasurable (fun z => code (wq F k o ρ z)) Q := by
  refine aemeasurable_pi_iff.2 fun n => NullMeasurable.aemeasurable ?_
  refine measurable_of_Iio (mδ := NullMeasurableSpace.instMeasurableSpace (μ := Q)) (f := fun z => code (wq F k o ρ z) n) fun a => ?_
  show NullMeasurableSet {z | infDist (TopologicalSpace.denseSeq ℂ n) (wq F k o ρ z) < a} Q
  set c := TopologicalSpace.denseSeq ℂ n
  rcases le_or_gt a 0 with ha | ha
  · have : {z | infDist c (wq F k o ρ z) < a} = ∅ := eq_empty_of_forall_notMem fun z hz => (ha.trans infDist_nonneg).not_gt hz
    rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  have h1 := N27_1Fin.proj_null (stdAe_std Q) (wq_meas F k o ρ)
  have h2 := N27_1Fin.proj_null (stdAe_std Q) ((wq_meas F k o ρ).inter
    (measurableSet_lt ((measurable_const (a := c)).dist (measurable_snd (α := Cod) (β := ℂ))) (measurable_const (a := a))))
  convert h1.compl.union h2 using 1
  ext z
  by_cases h0 : (wq F k o ρ z).Nonempty
  · constructor
    · intro h
      obtain ⟨w, hw, h3⟩ := (infDist_lt_iff h0).1 h
      exact .inr ⟨w, hw, h3⟩
    · rintro (h | ⟨w, hw, h3⟩)
      · exact absurd h0 h
      · exact (infDist_lt_iff h0).2 ⟨w, hw, h3⟩
  · refine ⟨fun _ => .inl h0, fun _ => ?_⟩
    show infDist c (wq F k o ρ z) < a
    rw [not_nonempty_iff_eq_empty.1 h0, infDist_empty]; exact ha

/-- What holds for almost every code, and the measurable data. -/
theorem data_cod (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : IsProbabilityMeasure (L (refWord p I)) ∧
      ∃ G : Radial → Curve, Measurable G ∧ (∀ᵐ y ∂L (refWord p I), Rn p I y.1 ∧ RefLine I x y.1 (G y.1)) ∧
      (∀ᵐ z ∂(L (refWord p I)).map pc, Rn p I (pd z).1 ∧ RefLine I x (pd z).1 (G (pd z).1)) ∧
      ∀ s : ℚ≥0, ∃ F : Fm, ∀ᵐ z ∂(L (refWord p I)).map pc, Is F I x s z := by
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  obtain ⟨G, hG, hGl⟩ := ref_line p I hp hI hs ht x hx
  have h0 : ∀ᵐ y ∂L (refWord p I), Rn p I y.1 ∧ RefLine I x y.1 (G y.1) := (nice_ae hp hI hs ht hL hGl).mono fun y hy => ⟨hy.rn, hy.line⟩
  have h1 : ∀ᵐ z ∂(L (refWord p I)).map pc, Rn p I (pd z).1 ∧ RefLine I x (pd z).1 (G (pd z).1) :=
    ae_code (Q := fun y => Rn p I y.1 ∧ RefLine I x y.1 (G y.1)) (cset_ae hp hI hs ht hL) h0
  refine ⟨hPr, G, hG, h0, h1, fun s => ?_⟩
  obtain ⟨α, hα, -, -, -, h2, h3⟩ := ref_edge I hI ht
  obtain ⟨E, f, e1, e2, e3⟩ := past_family (Q := (L (refWord p I)).map pc) ⟨hI, ht, hx, hα, h3, h2⟩ (h1.mono fun z hz => hz.1) s
  refine ⟨⟨E, f, e1, e2⟩, e3.mono fun z hz w => (hz w).trans ?_⟩
  exact exists_congr fun n => and_congr_right fun _ => exists_congr fun v => dist_eq_zero.symm

/-- **The wall is read from the past.** -/
theorem wallCode : WallCode := by
  intro p I hp hI hs ht x hx L hL s k o ρ
  obtain ⟨hPr, G, hG, h0, h1, hF⟩ := data_cod hp hI hs ht hx hL
  obtain ⟨F, h2⟩ := hF s
  have hcs := cset_ae hp hI hs ht hL
  have hm : AEMeasurable (fun y : DiskPair => code (N79_1FedPsd.pastWall I x y.1 s k o ρ)) (L (refWord p I)) := by
    refine ((code_ae F k o ρ _).comp_measurable measurable_pc).congr ?_
    filter_upwards [hcs, ae_of_ae_map measurable_pc.aemeasurable h2] with y a b
    have := wq_eq b k o ρ
    rw [pd_pc a] at this
    exact congrArg code this.symm
  refine N26_1Fin.inj_factor (c := id) (d := id) (stdAe_pair hcs) ((measurable_cod (s : ℝ≥0)).comp measurable_fst).aemeasurable hm measurable_id measurable_id
    (.of_forall fun _ => rfl) h0 fun y hy y' hy' e => ?_
  have e1 : N24_2Fin.stp (s : ℝ≥0) y.1 = N24_2Fin.stp (s : ℝ≥0) y'.1 := by
    rw [← decode_cod hy.1.gp.cset hy.1.gp.life, ← decode_cod hy'.1.gp.cset hy'.1.gp.life]
    exact congrArg _ e
  have hW : EqOn y.1.W y'.1.W (Iic (s : ℝ≥0)) := fun u hu => by
    have := congrFun (congrArg Radial.W e1) u
    simpa [N24_2Fin.stp, min_eq_right (mem_Iic.1 hu), min_eq_left (mem_Iic.1 hu)] using this
  obtain ⟨τ, Pt, hP⟩ := RefLine.path hy.2
  obtain ⟨τ', Pt', hP'⟩ := RefLine.path hy'.2
  show code (N79_1FedPsd.pastWall I x y.1 s k o ρ) = code (N79_1FedPsd.pastWall I x y'.1 s k o ρ)
  unfold N79_1FedPsd.pastWall
  rw [past_congr hI ht hy.1 hy'.1 hW ⟨_, _, _, hP⟩ ⟨_, _, _, hP'⟩]

end IGBlueprint.Lib.N79_1FedPdw
