import IGBlueprint.Lib.N37_4FinBnkTwB
import IGBlueprint.Lib.N40_4FinTwn
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N7_4FinY2
import IGBlueprint.Lib.N62_4CorLau
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N31_1FinN2Mo
import IGBlueprint.Lib.N47_2FinLawDis
import IGBlueprint.Lib.N60_3FinNea

/-!
# Node 37.4, `FairStep`: properties of the opening curve

`Offl c`: between any two rational times the curve `c` is in the open half-plane at a rational time. `path_offl`: almost surely the chord of a
ready word is a simple curve with this property. `flat_bare`: the field of a word minus the difference of the means has the law without forces.
`fairStep : FairStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-- The curve is not on the line during an interval. -/
def Offl (c : Curve) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ s : ℚ, (a < s ∧ s < b) ∧ c.run s ∈ half

theorem measurableSet_offl : MeasurableSet {c : Curve | Offl c} := by
  have := PathMeasurable.sph_borel
  have e : {c : Curve | Offl c} = ⋂ (a : ℚ) (b : ℚ) (_ : 0 ≤ a) (_ : a < b) (_ : b ≤ 1),
      ⋃ (s : ℚ) (_ : a < s ∧ s < b), {c : Curve | c.run s ∈ half} := by
    ext c; simp only [Offl, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      N10_9Fin.measurable_run s N60_3Fin.half_open.measurableSet

/-- A regular stage is on the line only for a set of times without interior; so is its path. -/
theorem offl_of_reg {w : Word} {a : Stage} (hr : N42_1Fin.Reg w a) (hs : N2_8.SimpleStage a) (hl : 0 < a.life) :
    a.path.Simple ∧ Offl a.path := by
  have hP : a.path.Simple := N7_3Fin.path_simple hr.gen hs hl fun hT u hu he => by
    have h1 : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hT
    have h2 : (u : ℝ≥0∞) ≤ a.life := by rw [← h1]; exact ENNReal.coe_le_coe.2 hu.le
    exact hu.ne (hr.inj h2 h1.le he)
  refine ⟨hP, fun x y hx hxy hy => ?_⟩
  obtain ⟨⟨φ, hφ⟩, -⟩ := N43_4Fin.timed_map (f := id) hr.gen hs hl hP continuousOn_id (injOn_id _)
  rw [N7_4Fin.map_ident] at hφ
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (y : ℝ) ≤ 1 := by exact_mod_cast hy
  have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
  obtain ⟨p, hp, hpy⟩ := exists_between hxy'
  obtain ⟨p', hp', hpp⟩ := exists_between hp
  obtain ⟨t, ht, et⟩ := hφ.surj p ⟨hx'.trans_lt hp, hpy.trans_le hy'⟩
  obtain ⟨t', ht', et'⟩ := hφ.surj p' ⟨hx'.trans_lt hp', (hpp.trans hpy).trans_le hy'⟩
  have htt : t' < t := (hφ.mono.lt_iff_lt ht' ht).1 (by rw [et, et']; exact hpp)
  obtain ⟨r, hr1, hr2⟩ := N42_4Fin.strand_int hr htt ht.le
  have hrl : (r : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hr1.2).trans ht
  have h1 : p' < φ r := by rw [← et']; exact hφ.mono ht' hrl hr1.1
  have h2 : φ r < p := by rw [← et]; exact hφ.mono hrl ht hr1.2
  have h3 : a.path.run (φ r) ∈ half := by
    rw [hφ.run r hrl ⟨hx'.trans_lt (hp'.trans h1), (h2.trans hpy).trans_le hy'⟩]
    exact ⟨_, hr2, rfl⟩
  have h4 : IsOpen (a.path.run ⁻¹' half ∩ Ioo (x : ℝ) y) :=
    (N60_3Fin.half_open.preimage (N17_2Window.continuous_run _)).inter isOpen_Ioo
  obtain ⟨s, hs⟩ := Rat.denseRange_cast.exists_mem_open h4 ⟨φ r, h3, hp'.trans h1, h2.trans hpy⟩
  exact ⟨s, ⟨by exact_mod_cast hs.2.1, by exact_mod_cast hs.2.2⟩, hs.1⟩

/-- **The chord of a ready word** is simple and is not on the line during an interval. -/
theorem path_offl {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) : ∀ᵐ x ∂paired k w, x.1.Simple ∧ Offl x.1 := by
  have h1 : ∀ᵐ c ∂chordal k w, c.Simple ∧ Offl c := by
    refine (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) (N4_5I.measurableSet_simple.inter measurableSet_offl)).2 ?_
    filter_upwards [N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hw, N40_1Fin.ae_reg hk hw] with a h1 h2
    exact offl_of_reg h2.1 h1.2.2.1 h2.2
  rw [← N15_6.paired_fst hk.1 hw.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- An initial part of such a curve. -/
theorem Offl.cut {c : Curve} (h : Offl c) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    Icc (0 : ℝ) 1 ⊆ closure {s | s ∈ Icc (0 : ℝ) 1 ∧ (∃ x : ℚ, (x : ℝ) = s) ∧ (c.part 0 τ).run s ∈ half} := by
  refine (closure_Ioo (zero_ne_one' ℝ)).symm.subset.trans (closure_minimal (fun s hs => mem_closure_iff.2 fun O hO hsO => ?_) isClosed_closure)
  obtain ⟨a, b, hab, hO'⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioo).mem_nhds ⟨hsO, hs⟩)
  have k1 : τ * a < τ * s := mul_lt_mul_of_pos_left hab.1 h0
  have k2 : τ * s < τ * b := mul_lt_mul_of_pos_left hab.2 h0
  have k0 : 0 < τ * s := mul_pos h0 hs.1
  have k3 : τ * s < 1 := (mul_le_of_le_one_left hs.1.le h1).trans_lt hs.2
  obtain ⟨x, hx, hx'⟩ := exists_rat_btwn (max_lt k1 k0)
  obtain ⟨y, hy, hy'⟩ := exists_rat_btwn (lt_min k2 k3)
  have hx0 : (0 : ℝ) < x := (le_max_right _ _).trans_lt hx
  obtain ⟨r, hr, hr'⟩ := h x y (by exact_mod_cast hx0.le) (by exact_mod_cast hx'.trans hy)
    (by exact_mod_cast (hy'.trans_le (min_le_right _ _)).le)
  have r1 : (x : ℝ) < r := by exact_mod_cast hr.1
  have r2 : (r : ℝ) < y := by exact_mod_cast hr.2
  have g1 : a < r / τ := (lt_div_iff₀ h0).2 (by rw [mul_comm]; exact ((le_max_left _ _).trans_lt hx).trans r1)
  have g2 : r / τ < b := (div_lt_iff₀ h0).2 (by rw [mul_comm]; exact r2.trans (hy'.trans_le (min_le_left _ _)))
  have g3 : r / τ ∈ (fun u : ℝ => τ * u) ⁻¹' (c.run ⁻¹' half) := by
    show c.run (τ * (r / τ)) ∈ half
    rw [mul_div_cancel₀ _ h0.ne']; exact hr'
  have h4 : IsOpen ((fun u : ℝ => τ * u) ⁻¹' (c.run ⁻¹' half) ∩ Ioo a b) :=
    ((N60_3Fin.half_open.preimage (N17_2Window.continuous_run _)).preimage (continuous_const.mul continuous_id)).inter isOpen_Ioo
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open h4 ⟨r / τ, g3, g1, g2⟩
  have hq' := hO' hq.2
  have hqI : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq'.2.1.le, hq'.2.2.le⟩
  exact ⟨q, hq'.1, hqI, ⟨q, rfl⟩, by rw [N17_1Fin.part_run c ⟨h0.le, h1⟩ hqI]; exact hq.1⟩

/-! ### The field -/

theorem adjD_cont (q l r : ℝ) : ContinuousOn (adjD q l r) (points hWin) := by
  rw [N4_1.points_hWin]
  exact (N30_4Fin.HD.cont (N4_1.mean_spec' q _).1).sub (N30_4Fin.HD.cont (bare_harm q))

/-- **The field of the word minus the difference of the means** has the law without forces. -/
theorem flat_bare {q : ℝ} (hq : 0 < q) {l r : ℝ} (hw : (Word.adjacent l r).ready) :
    ((paired q (Word.adjacent l r)).map Prod.snd).map (fun h => h - regular hWin (adjD q l r)) = (paired q Word.bare).map Prod.snd := by
  have hg : LocallyIntegrableOn (adjD q l r) (points hWin) := (adjD_cont q l r).locallyIntegrableOn hWin.isOpen.measurableSet
  rw [N4_1.paired_snd' hq hw.1, N4_1.paired_snd' hq N1_3.ordered_bare]
  have e : (Word.adjacent l r).mean q = Word.bare.mean q + adjD q l r := funext fun z => by
    show _ = Word.bare.mean q z + ((Word.adjacent l r).mean q z - Word.bare.mean q z); ring
  show (gffLaw hWin _).map _ = gffLaw hWin _
  rw [e, ← N37_3Kr.gffLaw_map_add (N4_1.locInt_mean' q Word.bare) hg, Measure.map_map (N25_2.measurable_sub_fld _) (N25_2.measurable_add_fld _)]
  have : (fun h : HField => h - regular hWin (adjD q l r)) ∘ (fun h => h + regular hWin (adjD q l r)) = id := funext fun h => add_sub_cancel_right _ _
  rw [this, Measure.map_id]

theorem flat_ae {q : ℝ} (hq : 0 < q) {l r : ℝ} (hw : (Word.adjacent l r).ready) {A : Window} (hA : A ≤ hWin) :
    ∀ᵐ x ∂paired q (Word.adjacent l r), restrictField A x.2 - regular A (adjD q l r) ∈ Vn q A := by
  have hr : Measurable fun h : HField => restrictField A h := N2_3R.measurable_restrictField hA
  have h1 : ∀ᵐ h ∂(paired q Word.bare).map Prod.snd, restrictField A h ∈ Vn q A :=
    (ae_map_iff measurable_snd.aemeasurable (hr (measurableSet_vn q A))).2 (vn_ae hq hA)
  rw [← flat_bare hq hw] at h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map (N25_2.measurable_sub_fld _).aemeasurable h1)] with x hx
  have e : restrictField A x.2 = restrictField A (x.2 - regular hWin (adjD q l r)) + regular A (adjD q l r) := by
    rw [← N31_1Fin.restr_reg hA (adjD_cont q l r), ← N31_1Fin.restr_add hA, sub_add_cancel]
  rw [e, add_sub_cancel_right]; exact hx

/-- **Almost surely the field is fair.** -/
theorem fairStep : FairStep := by
  intro q l r hq hq4 hw N hN G hG
  have hr : Measurable fun h : HField => restrictField N.middle.inside h := N37_3.measurable_restrict_middle hN
  have : IsProbabilityMeasure (paired q (Word.adjacent l r)) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  refine N47_2FinLaw.ae_map_of_ae' (hr.comp measurable_snd).aemeasurable ?_
  filter_upwards [hG.2, N4_1.ae_paired_geom hq.1 hw.1, path_offl hq hw, flat_ae hq.1 hw (N4_1.inside_le_hWin hN.2.1)] with x h1 h2 h3 h4
  have hT := N4_1.firstTime_mem x.1 N.inner.edge.trace
  have hT0 : 0 < x.1.firstTime N.inner.edge.trace := N62_4Cor.firstTime_pos (N37_3.isCompact_trace _).isClosed (by
    rw [show x.1.run 0 = pt 0 from h2.1]; exact N6_3.zero_not_mem_edge hN.1)
  have hs : ((x.1.through N.inner.edge.trace)).Simple := N43_4Fin.part_simple h3.1 hT0 hT.2
  show Fair q l r N G (restrictField N.middle.inside x.2)
  exact ⟨h4, by rw [h1]; exact through_start.trans h2.1, by rw [h1]; exact N37_3.through_trace_subset hN.1 h2.1 h2.2,
    by rw [h1]; exact hs, by rw [h1]; exact h3.2.cut hT0 hT.2⟩

end IGBlueprint.Lib.N37_4Fin
