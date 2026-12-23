import IGBlueprint.Lib.N63_6FinAft
import IGBlueprint.Lib.N7_3FinLaws
import IGBlueprint.Lib.N43_4FinJrt
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N62_8FinStMea

/-!
# Node 63.6: the Borel set of samples for the chords to the far corner

`Good`: what is used about one sample. `exists_samples`: a Borel set, full for all legal words and widths, all members of which are good.
The stage is read by the measurable sampler `smp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N62_4
open IGBlueprint.Lib.N62_8Fin (Reads Carrier)
open IGBlueprint.Lib.N7_3Fin (smp smp_law WK WK_eq measurable_smp)

/-- What is used about one sample. -/
structure Good (k : ℝ) (V : Set (Word × (Curve × HField))) (w : Word) (r : ℝ) (a : Stage) (g : HField) : Prop where
  reg : Reg w a
  life : a.life = ⊤
  mem : (w, (a.path, g)) ∈ V
  rest : ∀ e v t, a.landingEnd w e v t → ∃ b, Rest k V w a g t b
  far : realPt r ∉ a.path.trace
  mark : ∀ x > 0, x ∈ w.marks → realPt x ∉ a.path.trace

theorem ae_avoid {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ a ∂stageLaw k w, realPt x ∉ a.path.trace := by
  refine N43_3Fin.Cho.ae_miss_pt hk (N5_2.ready_of_legal hw) (fun s y _ => ?_) hx
  have h := hw.2 s |y| (abs_nonneg _)
  unfold crit; linarith [hk.2]

theorem exists_samples {k : ℝ} (hk : flowing k) {V : Set (Word × (Curve × HField))} (hV : MeasurableSet V)
    (hVf : ∀ w, w.ready → ∀ᵐ x ∂paired k w, (w,x) ∈ V) :
    ∃ U : Set ((Word × ℝ) × (Curve × HField)), MeasurableSet U ∧
      (∀ w, w.legal → ∀ r > 0, ∀ᵐ x ∂paired k w, ((w,r),x) ∈ U) ∧
      ∀ p ∈ U, ∃ a : Stage, p.2.1 = a.path ∧ Good k V p.1.1 p.1.2 a p.2.2 := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨S, ⟨hS, hSr, hSf⟩, hSR⟩ := N62_8Fin.exists_read_carrier hk.1
  let E := V ∩ S
  have hE : MeasurableSet E := hV.inter hS
  have hEf : ∀ w, w.ready → ∀ᵐ x ∂paired k w, (w,x) ∈ E := fun w hw => by
    filter_upwards [hVf w hw, hSf w hw] with x h1 h2 using ⟨h1, h2⟩
  let X := (Word × ℝ) × (Curve × HField)
  let A : X → Stage := fun p => smp k (p.1.1, p.2.2)
  have hw : Measurable fun p : X => p.1.1 := measurable_fst.comp measurable_fst
  have hr : Measurable fun p : X => p.1.2 := measurable_snd.comp measurable_fst
  have hc : Measurable fun p : X => p.2.1 := measurable_fst.comp measurable_snd
  have hg : Measurable fun p : X => p.2.2 := measurable_snd.comp measurable_snd
  have hA : Measurable A := (measurable_smp k).comp (hw.prodMk hg)
  let U : Set X := {p | (p.1.1, A p) ∈ N62_8Fin.CoreSet} ∩ {p | (A p).life = ⊤} ∩ {p | p.2.1 = Curve.ofRaw (PathMeasurable.raw (A p))} ∩
    {p | (p.1.1, (A p, p.2.2)) ∈ restartCarrier k E} ∩ {p | (p.1.1, p.2) ∈ V} ∩ {p | realPt p.1.2 ∉ p.2.1.trace} ∩
    {p | ∀ i : ℕ, 0 < ((p.1.1.atSide .right).getD i (0,0)).1 → realPt ((p.1.1.atSide .right).getD i (0,0)).1 ∉ p.2.1.trace}
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hU : MeasurableSet U := by
    refine ((((((?_ : MeasurableSet _).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact (hw.prodMk hA) N62_8Fin.measurableSet_coreSet
    · exact (PathMeasurable.measurable_life.comp hA) (measurableSet_singleton _)
    · exact measurableSet_eq_fun hc (PathMeasurable.measurable_path'.comp hA)
    · exact (hw.prodMk (hA.prodMk hg)) (measurableSet_restartCarrier k hE)
    · exact (hw.prodMk measurable_snd) hV
    · exact (((hreal.comp hr).prodMk hc) N43_4Fin.measurableSet_mem_trace).compl
    · have he : {p : X | ∀ i : ℕ, 0 < ((p.1.1.atSide .right).getD i (0,0)).1 → realPt ((p.1.1.atSide .right).getD i (0,0)).1 ∉ p.2.1.trace} =
          ⋂ i : ℕ, ({p : X | 0 < ((p.1.1.atSide .right).getD i (0,0)).1}ᶜ ∪
            {p : X | realPt ((p.1.1.atSide .right).getD i (0,0)).1 ∈ p.2.1.trace}ᶜ) := by
        ext p
        simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [he]
      refine MeasurableSet.iInter fun i => ?_
      have h1 : Measurable fun p : X => ((p.1.1.atSide .right).getD i (0,0)).1 :=
        measurable_fst.comp ((N42_1WordReads.measurable_getD .right i).comp hw)
      exact (measurableSet_lt measurable_const h1).compl.union
        (((hreal.comp h1).prodMk hc) N43_4Fin.measurableSet_mem_trace).compl
  refine ⟨U, hU, fun w hwl r hr0 => ?_, ?_⟩
  · have hwr := N5_2.ready_of_legal hwl
    have hSm : Measurable fun h : HField => smp k (w,h) := (measurable_smp k).comp (measurable_const.prodMk measurable_id)
    have hfst := N15_6.coupled_fst hk.1 hwr.1
    have a1 : ∀ᵐ x ∂coupled k w, (w, x.1) ∈ N62_8Fin.CoreSet ∧ x.1.life = ⊤ ∧ realPt r ∉ x.1.path.trace ∧
        ∀ i : ℕ, 0 < ((w.atSide .right).getD i (0,0)).1 → realPt ((w.atSide .right).getD i (0,0)).1 ∉ x.1.path.trace := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun a : Stage => (w, a) ∈ N62_8Fin.CoreSet ∧ a.life = ⊤ ∧ realPt r ∉ a.path.trace ∧
        ∀ i : ℕ, 0 < ((w.atSide .right).getD i (0,0)).1 → realPt ((w.atSide .right).getD i (0,0)).1 ∉ a.path.trace)
        measurable_fst.aemeasurable ?_
      rw [hfst]
      filter_upwards [N62_8Fin.ae_coreSet hk hwr, N6_3.ae_life_legal hk.1 hwl, ae_avoid hk hwl hr0.ne',
        ae_all_iff.2 fun i : ℕ => (show ∀ᵐ a ∂stageLaw k w, 0 < ((w.atSide .right).getD i (0,0)).1 →
          realPt ((w.atSide .right).getD i (0,0)).1 ∉ a.path.trace by
            by_cases h : 0 < ((w.atSide .right).getD i (0,0)).1
            · filter_upwards [ae_avoid hk hwl h.ne'] with a ha _ using ha
            · exact Eventually.of_forall fun _ h1 => absurd h1 h)] with a h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    have hpm : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
      have h1 : AEMeasurable (fun a : Stage => a.path) ((coupled k w).map Prod.fst) := by
        rw [hfst]; exact PathMeasurable.aemeasurable_path hk.1 hwr.1
      exact (h1.comp_aemeasurable measurable_fst.aemeasurable).prodMk measurable_snd.aemeasurable
    have a2 := ae_of_ae_map hpm (hVf w hwr)
    have a3 := ae_restartCarrier hk.1 hwr.1 hE hEf
    have a4 : ∀ᵐ x ∂coupled k w, (((w,r),(x.1.path,x.2)) : X) ∈ U := by
      have hlaw := smp_law hk' hwr
      have hm : Measurable fun h : HField => (smp k (w,h), h) := hSm.prodMk measurable_id
      have a5 := (a1.and (a2.and a3))
      rw [← hlaw] at a5
      have a6 := ae_of_ae_map hm.aemeasurable a5
      have a7 : ∀ᵐ h ∂w.field k, (((w,r),(Curve.ofRaw (PathMeasurable.raw (smp k (w,h))),h)) : X) ∈ U := by
        filter_upwards [a6] with h ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
        have hp := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts h1).2.1.gen)
        have hp' : (smp k (w,h)).path = Curve.ofRaw (PathMeasurable.raw (smp k (w,h))) := hp
        refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, rfl⟩, h6⟩, ?_⟩, ?_⟩, ?_⟩
        · show (w, (Curve.ofRaw (PathMeasurable.raw (smp k (w,h))), h)) ∈ V
          rw [← hp']; exact h5
        · show realPt r ∉ (Curve.ofRaw (PathMeasurable.raw (smp k (w,h)))).trace
          rw [← hp']; exact h3
        · show ∀ i : ℕ, _ → _ ∉ (Curve.ofRaw (PathMeasurable.raw (smp k (w,h)))).trace
          rw [← hp']; exact h4
      have hmU : MeasurableSet {x : Stage × HField | (((w,r),(Curve.ofRaw (PathMeasurable.raw x.1),x.2)) : X) ∈ U} :=
        (measurable_const.prodMk ((PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd)) hU
      have a8 : ∀ᵐ x ∂coupled k w, (((w,r),(Curve.ofRaw (PathMeasurable.raw x.1),x.2)) : X) ∈ U := by
        rw [← hlaw]; exact (ae_map_iff hm.aemeasurable hmU).2 a7
      filter_upwards [a8, a1] with x h1 h2
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts h2.1).2.1.gen)]
      exact h1
    exact (ae_map_iff hpm ((measurable_const.prodMk measurable_id) hU)).2 a4
  · rintro ⟨⟨w, r⟩, c, g⟩ ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    obtain ⟨hwr, hreg, -, -⟩ := N62_8Fin.core_facts h1
    have hp := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hreg.gen)
    have hcp : c = (A ((w,r),(c,g))).path := Eq.trans h3 hp.symm
    refine ⟨A ((w,r),(c,g)), hcp, hreg, h2, ?_, fun e v t ht => ?_, ?_, fun x hx hm => ?_⟩
    · rw [← hcp]; exact h5
    · exact rest_of (E := E) inter_subset_left (fun p hp => (hSr p hp.2).1) (fun p hp => hSR p hp.2) h4 hreg h2 ht
    · rw [← hcp]; exact h6
    · rw [← hcp]
      obtain ⟨b, hb⟩ := site_of_mark (s := .right) hwr.1 (by simpa [Side.ray, Side.sign] using hx) hm
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hb
      have h8 := h7 i
      have h9 : ((w.atSide .right).getD i (0,0)) = (x,b) := by rw [List.getD_eq_getElem _ _ hi, he]
      show realPt x ∉ c.trace
      have h10 : 0 < ((w.atSide .right).getD i (0,0)).1 → realPt ((w.atSide .right).getD i (0,0)).1 ∉ c.trace := h8
      rw [h9] at h10
      exact h10 hx

end IGBlueprint.Lib.N63_6Fin
