import IGBlueprint.S77Support
import IGBlueprint.Lib.N77_5FinPrdMea
import IGBlueprint.Lib.N77_5FinPrdMix
import IGBlueprint.Lib.N77_3FinHld
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N14_2FinTest
import IGBlueprint.Lib.N14_2Null

/-!
# 77.5, the product clause: the reference law of a ribbon in a larger disk

`refStep`: 77.3, third clause, with the receiving set `{B.exit}`. Almost every chord visits the exit only at its end, so the stopped
chord is the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem first_one {c : Curve} {z : Sph} (h : ∀ t ∈ unitInterval, c.run t = z → t = 1) : c.firstTime {z} = 1 := by
  have e : insert 1 {t ∈ unitInterval | c.run t ∈ ({z} : Set Sph)} = {1} := by
    ext t
    simp only [mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h1 => h1.elim id fun h1 => h t h1.1 h1.2, Or.inl⟩
  unfold Curve.firstTime
  rw [e, csInf_singleton]

variable {q : ℝ} {w : Word} {B : Ribbon} {G : Region} {g : SphereMap}

/-- One chord in one chart: it is at the exit only at its end, and it is confined exactly if it is in the core. -/
theorem chord_facts (hB : B.valid) (hg : ChordChart g G B.entry B.exit) (hin : B.inner ⊆ G) (hd : Disjoint B.endFlanks G) {c : Curve}
    (hc : c.Simple) (hch : IsChord half (pt 0) pole c) (h0 : volume c.realTrace = 0)
    (hx : ∀ x : ℝ, x ≠ 0 → g (realPt x) = B.exit → x ∉ c.realTrace) :
    (c.map g).start = B.entry ∧ (c.map g).finish = B.exit ∧ (∀ t ∈ unitInterval, (c.map g).run t = B.exit → t = 1) ∧
      ((c.map g).openTrace ⊆ B.inner ∪ B.endFlanks ↔ c.map g ∈ core B) := by
  obtain ⟨e0, e1, e2⟩ := N7_3Fin.map_facts hch.2.2 hg.1.2
  have s0 : (c.map g).start = B.entry := by rw [e0, hch.1, hg.2.1]
  have s1 : (c.map g).finish = B.exit := by rw [e1, hch.2.1, hg.2.2]
  have hne : B.entry ≠ B.exit := fun h => by
    obtain ⟨m0, m1, m2⟩ := hB.2.2.2.2
    have := m0 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (show B.model.start = B.model.finish by rw [m1, m2.1, h])
    exact zero_ne_one this
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hc (hg.1.2.mono hch.2.2)
  have hn0 : B.entry ∉ G := by rw [← hg.2.1]; exact N77_3Fin.Sup.ext_out hg.1 pt_zero_mem N77_3Fin.Sup.pt0_not
  have hn1 : B.exit ∉ G := by rw [← hg.2.2]; exact N77_3Fin.Sup.ext_out hg.1 pole_mem N17_2Comp.pole_not_mem_half
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ c.trace := fun u hu => ⟨u, hu, rfl⟩
  have hlast : ∀ u ∈ Icc (0 : ℝ) 1, g (c.run u) = B.exit → u = 1 := by
    intro u hu h
    refine hc hu ⟨zero_le_one, le_rfl⟩ (Eq.trans ?_ hch.2.1.symm)
    rcases N7_3Fin.closed_cases (hch.2.2 (hrun u hu)) with h1 | h1 | ⟨x, h1⟩
    · exact absurd (h ▸ hg.1.1.2.2.1.mapsTo h1) hn1
    · exact h1
    · by_cases hx0 : x = 0
      · rw [h1, hx0] at h
        exact absurd (hg.2.1.symm.trans h) hne
      · rw [h1] at h
        have h2 : realPt x ∈ c.trace := by rw [← h1]; exact hrun u hu
        exact absurd h2 (hx x hx0 h)
  refine ⟨s0, s1, fun t ht h => ?_, fun h => ⟨s0, s1, ?_⟩, fun h => h.2.2.trans (union_subset_union_right _ fun p hp => ?_)⟩
  · obtain ⟨u, hu, rfl⟩ := hφ.surj ht
    rw [hr u hu] at h
    rw [hlast u hu h, hφ.one]
  · -- the path is in the closed inner part
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ half → g (c.run u) ∈ B.inner := by
      intro u hu hh
      have h3 : g (c.run u) ∈ G := hg.1.1.2.2.1.mapsTo hh
      have h4 : g (c.run u) ∈ (c.map g).openTrace := by
        have h5 := hφ.maps hu
        refine ⟨φ u, ⟨lt_of_le_of_ne h5.1 fun e => ?_, lt_of_le_of_ne h5.2 fun e => ?_⟩, hr u hu⟩
        · rw [← hr u hu, ← e] at h3; exact hn0 (s0 ▸ h3)
        · rw [← hr u hu, e] at h3; exact hn1 (s1 ▸ h3)
      exact (h h4).resolve_right fun h5 => disjoint_left.1 hd h5 h3
    have h3 : ∀ u ∈ Icc (0 : ℝ) 1, g (c.run u) ∈ closure B.inner := by
      intro u hu
      refine _root_.mem_closure_iff.2 fun O hO hO' => ?_
      obtain ⟨V, hV, hV'⟩ := (hg.1.2.comp (N17_2Window.continuous_run c).continuousOn
        (fun s (hs : s ∈ Icc (0 : ℝ) 1) => hch.2.2 (hrun s hs))) |> continuousOn_iff'.1 |> fun h => h O hO
      have huV : u ∈ V := (hV'.le ⟨hO', hu⟩).1
      obtain ⟨s, hs, hs'⟩ := N14_2Fin.dense_half hc ⟨hch.1, hch.2.1, hch.2.2⟩ h0 hu hV huV
      have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs.2
      exact ⟨g (c.run s), (hV'.ge ⟨hs.1, hsI⟩).1, h2 s hsI hs'⟩
    intro p hp
    refine (h hp).imp id fun hf => ⟨?_, fun ho => ?_⟩
    · have : p ∈ (c.map g).trace := by
        obtain ⟨t, ht, e⟩ := hp
        exact ⟨t, Ioo_subset_Icc_self ht, e⟩
      rw [e2] at this
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := this
      exact h3 u hu
    · have := hB.2.2.2.1 hf
      rw [hB.1.1.1.2.1.1.frontier_eq] at this
      exact this.2 ho
  · by_contra hf
    exact hp.2 (hB.2.2.1 ⟨hp.1, hf⟩)

/-- The stopped law and the full law. -/
theorem stopped_eq (hq : q ∈ Ioo (0 : ℝ) 4) (hw : w.legal) (hB : B.valid) (hg : ChordChart g G B.entry B.exit) (hin : B.inner ⊆ G)
    (hd : Disjoint B.endFlanks G) (hx : {x : ℝ | g (realPt x) = B.exit}.Countable) {I : Region} (hI : I ⊆ {B.exit}) (hI' : B.exit ∈ I) :
    B.stopped {B.exit} I g q w = (inChart g (chordal q w)).restrict (core B) ∧
      (inChart g (chordal q w)).restrict {A | B.confined A} = (inChart g (chordal q w)).restrict (core B) := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hP : IsProbabilityMeasure (chordal q w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hm : AEMeasurable (fun c : Curve => c.map g) (chordal q w) := N14_1.aemeasurable_map_chordal hq.1 hw.1 hg.1.2
  have hx' : ∀ᵐ c ∂chordal q w, ∀ x ∈ {x : ℝ | x ≠ 0 ∧ g (realPt x) = B.exit}, x ∉ c.realTrace :=
    (ae_ball_iff (hx.mono fun x h => h.2)).2 fun x h => N14_2.ordinary_polar hk hw h.1
  have hf : ∀ᵐ c ∂chordal q w, (c.map g).start = B.entry ∧ (c.map g).finish = B.exit ∧
      (∀ t ∈ unitInterval, (c.map g).run t = B.exit → t = 1) ∧
        ((c.map g).openTrace ⊆ B.inner ∪ B.endFlanks ↔ c.map g ∈ core B) := by
    filter_upwards [N5_3Fin.legal_good hk hw, N14_2.ordinary_null hk hw, hx'] with c h1 h2 h3
    exact chord_facts hB hg hin hd h1.1 ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩ h2 fun x a b => h3 x ⟨a, b⟩
  have hF := ae_down' hm (p := fun A : Curve => A.start = B.entry ∧ A.finish = B.exit ∧ (∀ t ∈ unitInterval, A.run t = B.exit → t = 1) ∧
        (A.openTrace ⊆ B.inner ∪ B.endFlanks ↔ A ∈ core B)) hf
  constructor
  · unfold Ribbon.stopped
    have hT : Measurable fun A : Curve => A.through {B.exit} := N37_3.measurable_through isClosed_singleton
    have e : (inChart g (chordal q w)).map (fun A => A.through {B.exit}) = inChart g (chordal q w) := by
      unfold inChart
      rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hm]
      refine Measure.map_congr ?_
      filter_upwards [hf] with c h
      show (c.map g).through {B.exit} = c.map g
      unfold Curve.through
      rw [first_one h.2.2.1, N1_1.part_zero_one]
    rw [e]
    refine Measure.restrict_congr_set ?_
    filter_upwards [hF] with A h
    refine propext ⟨fun h1 => h.2.2.2.1 h1.2.1, fun h1 => ⟨h.1, h.2.2.2.2 h1, ?_, hI, first_one h.2.2.1⟩⟩
    rw [h.2.1]; exact hI'
  · refine Measure.restrict_congr_set ?_
    filter_upwards [hF] with A h
    exact propext ⟨fun h1 => h.2.2.2.1 h1.2.2, fun h1 => ⟨h.1, h.2.1, h.2.2.2.2 h1⟩⟩

/-- **The reference law in a larger disk.** -/
theorem refStep : RefStep := by
  intro q hq w hw hflat B G f hB he hs hcnt
  obtain ⟨φ, H, -⟩ := N77_3Fin.Sup.hold_of hB he hs
  have hout : B.exit ∉ G := by
    rw [← hs.1.2.2]; exact N77_3Fin.Sup.ext_out hs.1.1 pole_mem N17_2Comp.pole_not_mem_half
  have hfr : B.exit ∈ frontier G := by
    rw [← hs.1.2.2]; exact N77_3Fin.Sup.ext_front hs.1.1 pole_mem N17_2Comp.pole_not_mem_half
  have hdo : Disjoint B.endFlanks B.outer := disjoint_left.2 fun p hp ho => by
    have := hB.2.2.2.1 hp
    rw [hB.1.1.1.2.1.1.frontier_eq] at this
    exact this.2 ho
  have hdG : Disjoint B.endFlanks G := disjoint_left.2 fun p hp hG => by
    have h1 := hB.2.2.2.1 hp
    rw [hB.1.1.1.2.1.1.frontier_eq] at h1
    rw [N77_3Fin.closure_eq hB.1.1] at h1
    obtain ⟨⟨u, hu, rfl⟩, h2⟩ := h1
    have hn : u ∉ half := fun h => h2 (hB.1.1.1.2.2.1.mapsTo h)
    have h3 := (H.good ⟨hu, hn, hp⟩).2.1
    rw [← H.fac u hu] at hG
    exact N77_3Fin.Sup.ext_out hs.1.1 (H.sem.maps hu) h3 hG
  have c2 : {x : ℝ | f (realPt x) = B.exit}.Countable :=
    (Set.Countable.preimage hcnt (fun x y h => N7_3Fin.realPt_inj h : Function.Injective realPt)).mono
      fun x hx => (⟨N7_3Fin.realPt_mem x, hx⟩ : realPt x ∈ closure half ∧ f (realPt x) = B.exit)
  have hpf : B.exit ∈ B.endFlanks := by
    have := H.flp.2.2
    rwa [hB.1.2.2] at this
  have c1 : {x : ℝ | B.chart (realPt x) = B.exit}.Countable := by
    refine (hcnt.preimage_of_injOn (f := fun x : ℝ => φ (realPt x)) (s := {z ∈ closure half | f z = B.exit}) ?_).mono fun x hx => ?_
    · intro x hx y hy e
      have hF : ∀ z : ℝ, f (φ (realPt z)) = B.exit → realPt z ∈ N77_3Fin.Sup.Flk B := fun z hz =>
        ⟨N7_3Fin.realPt_mem z, N7_3Fin.realPt_not_half z, by rw [← H.fac _ (N7_3Fin.realPt_mem z), hz]; exact hpf⟩
      exact N7_3Fin.realPt_inj (H.fibre (H.good (hF y hy.2)) (N7_3Fin.realPt_mem y) (N7_3Fin.realPt_mem x) e)
    · exact ⟨H.sem.maps (N7_3Fin.realPt_mem x), (H.fac _ (N7_3Fin.realPt_mem x)).trans hx⟩
  set I : Region := univ ∩ {B.exit} ∩ frontier G with hI
  have hIs : I ⊆ {B.exit} := fun p hp => hp.1.2
  have hIm : B.exit ∈ I := ⟨⟨mem_univ _, rfl⟩, hfr⟩
  have hcr : ∀ s r, 0 ≤ r → -2 < w.cum s r := fun s r hr => hw.2 s r hr
  have key := ((n77_3 q 0 0 hq (by norm_num) (by norm_num)).2.2 B G {B.exit} I f w w hB he hs (N5_2.ready_of_legal hw)
    (N5_2.ready_of_legal hw) isClosed_singleton (disjoint_singleton_left.2 hout) ⟨univ, isOpen_univ, rfl⟩
    ⟨by rw [hB.2.2.2.2.2.2.1]; exact hIm, hIs, first_one fun t ht h => hB.2.2.2.2.1 ht ⟨zero_le_one, le_rfl⟩
      (h.trans hB.2.2.2.2.2.2.1.symm)⟩
    ((eventually_ge_atTop 0).mono fun r hr s => .inr (hcr s r hr))
    fun s r t hr ht _ _ => ⟨by have := hcr s r hr; unfold crit; linarith [hq.2], hflat s r t hr ht⟩).2
  obtain ⟨k1, k2⟩ := stopped_eq hq hw hB hB.1 hB.2.1 hdo c1 hIs hIm
  obtain ⟨k3, -⟩ := stopped_eq hq hw hB hs.1 (hB.2.1.trans hs.2.1) hdG c2 hIs hIm
  rw [k1, k3] at key
  show Equivalent ((inChart B.chart (chordal q w)).restrict {A | B.confined A}) _
  rw [k2]
  exact key

end IGBlueprint.Lib.N77_5FinPrd
