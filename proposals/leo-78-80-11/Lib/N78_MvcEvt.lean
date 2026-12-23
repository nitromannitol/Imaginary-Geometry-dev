import IGBlueprint.Lib.N78_MocMea
import IGBlueprint.Lib.N79_1RulMrkWrd
import IGBlueprint.Lib.N78_MvcNul

/-!
# Node 78.1, `ContSidesStep`: events of the chord of the slit

`ae_ev`: an event of the pair (word of the slit, chord) and the two offsets which has probability one for the line of each word of a slit, is almost sure
at the seed line. `meas_far`, `meas_near`, `meas_inn`: three such events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q : ℝ} {w : Word} {z : ℂ}

theorem cont_real : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-! ### Measurable events -/

theorem meas_on : MeasurableSet {p : Curve × ℝ | realPt p.2 ∈ p.1.trace} := by
  have e : {p : Curve × ℝ | realPt p.2 ∈ p.1.trace} = ⋂ n : ℕ, ⋃ a : ℚ, ⋃ b : ℚ, ⋃ _ : (b : ℝ) - a < 1 / ((n : ℝ) + 1),
      {p : Curve × ℝ | p.2 ∈ Icc (a : ℝ) b ∧ (p.1.trace ∩ realPt '' Icc (a : ℝ) b).Nonempty} := by
    ext ⟨c, o⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show o - 1 / ((n : ℝ) + 1) / 2 < o by linarith)
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show o < o + 1 / ((n : ℝ) + 1) / 2 by linarith)
      exact ⟨a, b, by linarith, ⟨a2.le, b1.le⟩, _, h, o, ⟨a2.le, b1.le⟩, rfl⟩
    · intro h
      have hcl : IsClosed (realPt ⁻¹' c.trace) := (N19_2.isCompact_trace c).isClosed.preimage cont_real
      refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨a, b, h1, h2, _, h3, y, h4, rfl⟩ := h n
      refine ⟨y, h3, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => ?_
  exact (measurable_snd measurableSet_Icc).inter (measurable_fst (N43_3Fin.Cho.measurableSet_meets ((isCompact_Icc.image cont_real).isClosed)))

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem meas_far : MeasurableSet {p : Curve × ℝ | realPt p.2 ∈ p.1.trace → p.1.finish = realPt p.2} := by
  have h1 : MeasurableSet {p : Curve × ℝ | p.1.finish = realPt p.2} :=
    measurableSet_eq_fun (N43_3Fin.measurable_finish.comp measurable_fst) (cont_real.measurable.comp measurable_snd)
  convert meas_on.compl.union h1 using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  tauto

theorem meas_near : MeasurableSet {p : Curve × ℝ | ∀ t ∈ uIoo p.2 0, realPt t ∉ p.1.trace} := by
  have e : {p : Curve × ℝ | ∀ t ∈ uIoo p.2 0, realPt t ∉ p.1.trace} = ⋂ a : ℚ, ⋂ b : ℚ,
      ({p : Curve × ℝ | min p.2 0 < a ∧ (b : ℝ) < max p.2 0}ᶜ ∪ {p : Curve × ℝ | (p.1.trace ∩ realPt '' Icc (a : ℝ) b).Nonempty}ᶜ) := by
    ext ⟨c, m⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h a b
      refine or_iff_not_imp_left.2 fun h1 => ?_
      obtain ⟨h1, h2⟩ := not_not.1 h1
      rintro ⟨_, h3, t, h4, rfl⟩
      exact h t ⟨h1.trans_le h4.1, h4.2.trans_lt h2⟩ h3
    · intro h t ht h1
      obtain ⟨a, a1, a2⟩ := exists_rat_btwn ht.1
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn ht.2
      rcases h a b with h2 | h2
      · exact h2 ⟨a1, b2⟩
      · exact h2 ⟨_, h1, t, ⟨a2.le, b1.le⟩, rfl⟩
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.union (MeasurableSet.compl ?_) (MeasurableSet.compl ?_)
  · exact (measurableSet_lt (measurable_snd.min measurable_const) measurable_const).inter (measurableSet_lt measurable_const (measurable_snd.max measurable_const))
  · exact measurable_fst (N43_3Fin.Cho.measurableSet_meets ((isCompact_Icc.image cont_real).isClosed))

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem meas_inn : MeasurableSet {c : Curve | Inn c} := by
  have hh : IsOpen half := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H
  have e : {c : Curve | Inn c} = {c : Curve | c.Simple} ∩ ({c : Curve | c.run 0 = pt 0} ∩
      ⋂ t : ℚ, ⋂ _ : (t : ℝ) ∈ Icc (0 : ℝ) 1, ⋂ n : ℕ, ⋃ s : ℚ, ⋃ _ : (s : ℝ) ∈ Icc (0 : ℝ) 1,
        {c : Curve | c.run s ∈ half ∧ dist (c.run t) (c.run s) < 1 / ((n : ℝ) + 1)}) := by
    ext c
    have hr := N62_6Fin.run_c c
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      simp only [mem_iInter, mem_iUnion]
      intro t ht n
      have h4 := h3 ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨⟨s, hs, rfl⟩, h5⟩, h6⟩ := Metric.mem_closure_iff.1 h4 (1 / ((n : ℝ) + 1)) (by positivity)
      have ho : IsOpen {s : ℝ | c.run s ∈ half ∧ dist (c.run t) (c.run s) < 1 / ((n : ℝ) + 1)} :=
        (hh.preimage hr).inter (isOpen_lt (continuous_const.dist hr) continuous_const)
      have hcl : s ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hs
      obtain ⟨s', h7, h8⟩ := mem_closure_iff.1 hcl _ ho ⟨h5, h6⟩
      obtain ⟨u, v, ⟨h9, h10⟩, h11⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((ho.inter isOpen_Ioo).mem_nhds ⟨h7, h8⟩)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (h9.trans h10)
      have h12 := h11 ⟨r1, r2⟩
      exact ⟨r, Ioo_subset_Icc_self h12.2, h12.1⟩
    · rintro ⟨h1, h2, h3⟩
      simp only [mem_iInter, mem_iUnion] at h3
      refine ⟨h1, h2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcl : IsClosed (c.run ⁻¹' closure (c.trace ∩ half)) := isClosed_closure.preimage hr
      have hd : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
      refine hcl.closure_subset (closure_minimal (fun r hr' => ?_) isClosed_closure hd)
      refine _root_.mem_closure_iff.2 fun O hO hrO => ?_
      obtain ⟨u, v, ⟨h9, h10⟩, h11⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioo).mem_nhds ⟨hrO, hr'⟩)
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn (h9.trans h10)
      have h12 := h11 ⟨p1, p2⟩
      refine ⟨p, h12.1, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, hs, h13, h14⟩ := h3 p (Ioo_subset_Icc_self h12.2) n
      exact ⟨_, ⟨⟨s, hs, rfl⟩, h13⟩, h14.trans hn⟩
  rw [e]
  refine N4_5I.measurableSet_simple.inter ((N1_1.measurable_run 0 (measurableSet_singleton _)).inter ?_)
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  exact (N1_1.measurable_run s hh.measurableSet).inter
    (measurableSet_lt ((N1_1.measurable_run t).dist (N1_1.measurable_run s)) measurable_const)

/-! ### Glueing over the fibres -/

/-- The seam and the other corner, seen from the chosen corner. -/
def off (q : ℝ) (w : Word) (z : ℂ) (h : HField) : ℝ × ℝ :=
  ((arr q w z h).seam - cor q w z h, (arr q w z h).port (arr q w z h).chosen.opp - cor q w z h)

theorem port_opp (a : Arrival) (s : Side) : a.port s.opp = a.port .left + a.port .right - a.port s := by
  cases s
  · show a.port .right = _; ring
  · show a.port .left = _; ring

theorem aem_off (hq : flowing q) (hz : z ∈ H) : AEMeasurable (off q w z) ((w.field q).restrict (GoesSet q w z)) := by
  obtain ⟨d1, d2, -, d4⟩ := goes_data (w := w) hq hz
  obtain ⟨G, hG0, hGm, hGs⟩ := (d4.and d1.ae_eq_mk).exists_measurable_mem
  have hrm := d1.measurable_mk
  obtain ⟨l, r, hl, hr, hlr, -⟩ := N62_7Fin.rnd_slit (k := q) (θ := 0) (b := N7_1H.stepsOf q w) (z := z) (h := fun g => g) (N7_1H.stepsOf_valid q w) hGm
    (measurable_fst.comp hrm) ((measurable_snd.comp measurable_snd).comp hrm) (n := fun g => (d1.mk _ g).2.1) fun g hg => by
      obtain ⟨h1, h2⟩ := hGs g hg
      have h2 : (arr q w z g).record = d1.mk _ g := h2
      exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hs : AEMeasurable (fun h => (arr q w z h).seam) ((w.field q).restrict (GoesSet q w z)) := (measurable_snd.comp measurable_snd).comp_aemeasurable d1
  have ho : AEMeasurable (fun h => (arr q w z h).port (arr q w z h).chosen.opp) ((w.field q).restrict (GoesSet q w z)) := by
    refine ((hl.add hr).aemeasurable.sub d2).congr ?_
    filter_upwards [hG0] with g hg
    rw [port_opp]
    show l g + r g - _ = _
    rw [← (hlr g hg).1, ← (hlr g hg).2]; rfl
  exact (hs.sub d2).prodMk (ho.sub d2)

/-- A property of the event of a continuation, null measurable on it. -/
theorem null_imp (hq : flowing q) (hz : z ∈ H) {p : HField → Prop} (hp : NullMeasurableSet {h | p h} ((w.field q).restrict (GoesSet q w z))) :
    NullMeasurableSet {h | Goes (arr q w z h) → p h} (w.field q) := by
  have h1 := (nullMeasurableSet_restrict (null_goes (w := w) hq hz)).1 hp
  refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union h1)
  constructor
  · rintro (h | h)
    · exact fun h' => absurd h' h
    · exact fun _ => h.1
  · intro h'
    by_cases h3 : Goes (arr q w z h)
    · exact .inr ⟨h' h3, h3⟩
    · exact .inl h3

/-- The offsets are the same in a fibre. -/
theorem off_same {h h₀ : HField} (h1 : (arr q w z h).stem = (arr q w z h₀).stem) (h2 : cor q w z h = cor q w z h₀) : off q w z h = off q w z h₀ := by
  have h3 : ∀ s, (arr q w z h).port s = (arr q w z h₀).port s := fun s => by
    have e : (arr q w z h).corners = (arr q w z h₀).corners := by
      show N62_5Fin.cornersC _ = N62_5Fin.cornersC _
      rw [h1]
    unfold Arrival.port; rw [e]
  unfold off
  rw [port_opp, port_opp, N62_5Fin.seam_eq, N62_5Fin.seam_eq, h1, h2, h3, h3]
  exact Prod.ext rfl (by
    show _ - cor q w z h - _ = _ - cor q w z h₀ - _
    rw [h2])

theorem aem_dat (hq : flowing q) (hz : z ∈ H) :
    AEMeasurable (fun h => ((contWord q w z h, chd q w z h), off q w z h)) ((w.field q).restrict (GoesSet q w z)) := by
  obtain ⟨a1, a2, a3⟩ := hit_data (w := w) hq hz
  have hle : (w.field q).restrict (GoesSet q w z) ≤ (w.field q).restrict (Hits q w z) := Measure.restrict_mono goes_sub le_rfl
  obtain ⟨-, b2, -⟩ := cont_meas (a1.mono_measure hle) (a2.mono_measure hle) (hle.absolutelyContinuous.ae_le a3)
  exact (b2.prodMk (goes_data hq hz).2.2.1).prodMk (aem_off hq hz)

/-- **From the words of the slits to the seed line.** -/
theorem ae_ev (hq : flowing q) (hw : w.legal) (hz : z ∈ H) {B : Set ((Word × Curve) × (ℝ × ℝ))} (hB : UMeas B)
    (h : ∀ h₀, Goes (arr q w z h₀) → Slit (arr q w z h₀).stem z (arr q w z h₀).x (arr q w z h₀).port (arr q w z h₀).seam →
      ∀ᵐ h' ∂(contWord q w z h₀).field q, ((contWord q w z h₀, graphPath q (contWord q w z h₀) h'), off q w z h₀) ∈ B) :
    ∀ᵐ h ∂w.field q, Goes (arr q w z h) → ((contWord q w z h, chd q w z h), off q w z h) ∈ B := by
  have : IsProbabilityMeasure (w.field q) := (N78_Mco.gff_word q w).1
  refine N43_5Fin.ae_of_fib (d := cod q w z) (null_imp hq hz (hB.aem (aem_dat hq hz))) ?_
  filter_upwards [fibres (w := w) hq hz] with h₀ F
  by_cases hG : Goes (arr q w z h₀)
  · obtain ⟨S, hc, hl, hs⟩ := F.goes hG
    have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
    have h1 := h h₀ hG S
    rw [← hl] at h1
    filter_upwards [F.same, hs, chord_fib hq hw F hG, ae_of_ae_map hY.aemeasurable h1] with g ⟨_, a1, _⟩ ⟨b1, b2, _⟩ ⟨c1, _⟩ d1 _
    rw [b2, c1, off_same a1 b1]
    exact d1
  · filter_upwards [F.same] with g a h' using absurd (a.2.2.1 h') hG

end IGBlueprint.Lib.N78_Mvc
