import IGBlueprint.Lib.N78_MufPla
import IGBlueprint.Lib.N78_MxtPrt
import IGBlueprint.Lib.N7_4FinMKC
import IGBlueprint.Lib.N7_4FinMKB
import IGBlueprint.Lib.N8_1FinGiv

/-!
# Node 78.1, `LawStep`, part (a): the law in the lens of the tip is measurable in the pair

`exists_stage`: almost every chord is the path of a good stage, which is a measurable function of the chord. `chord_ae`: what holds for almost every chord of the
chordal law holds for the chord of almost every pair in the lens `n`. `head_ae`: the head of the chord is a proper initial part. So the word and the chart of the head
are the word and the chart of a random stage at a measurable time (`N7_4FinMK.Fam`). **`tipLawMeas`**, **`lensStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM segChart segWord hitT)

attribute [-instance] IGBlueprint.curveTopology

/-- What is used of the stage `a` of the chord `c`. -/
structure Stg (w : Word) (a : Stage) (c : Curve) : Prop where
  good : a ∈ GoodSt
  wm : a ∈ wordM w
  reg : N42_1Fin.Reg w a
  life : 0 < a.life
  ready : ∀ t : ℝ≥0, (a.reword w t).ready
  path : a.path = c

theorem exists_stage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∃ X : Curve → Stage, Measurable X ∧ ∀ᵐ c ∂chordal k w, Stg w (X c) c := by
  obtain ⟨r1, r2, r3, -⟩ := N8_1Fin.rdr_spec hk hw
  have h4 : ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt ∧ a ∈ wordM w ∧ (N42_1Fin.Reg w a ∧ 0 < a.life) ∧ ∀ t : ℝ≥0, (a.reword w t).ready := by
    filter_upwards [StrongMarkov.ae_goodSt hk.1 hw.1 hL hR, StrongMarkov.ae_wordM hk.1 hw.1 hL hR, N7_4FinMK.ae_regpos hk hw, N10_6.ae_fine hk hw] with a a1 a2 a3 a4
    exact ⟨a1, a2, a3, fun t => a4.ready t (by rw [a1.2.1]; exact ENNReal.coe_lt_top)⟩
  rw [← r2] at h4
  refine ⟨_, r1, ?_⟩
  filter_upwards [ae_of_ae_map r1.aemeasurable h4, r3] with c a2 a3
  exact ⟨a2.1, a2.2.1, a2.2.2.1.1, a2.2.2.1.2, a2.2.2.2, a3.1⟩

variable {p : PairParameters} {P : Measure DirectedPair} [IsProbabilityMeasure P]

theorem chord_ae (hR : OrderedResampling p P) {S : Set Curve} (hS : ∀ᵐ c ∂chordal p.q p.swap.word, c ∈ S) (n : ℕ) :
    ∀ᵐ x ∂P, n ∈ lensIdx x.2 → allT x.2 x.1 n ∈ S := by
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  obtain ⟨m1, m2, -⟩ := joint_chart hR true n
  have mQ : NullMeasurableSet {x : DirectedPair | n ∈ lensIdx x.2 → allT x.2 x.1 n ∉ t} P := by
    refine (m1.compl.union (m2.nullMeasurable h2).compl).congr (ae_of_all _ fun x => propext ?_)
    exact (imp_iff_not_or (a := n ∈ lensIdx x.2) (b := allT x.2 x.1 n ∉ t)).symm
  obtain ⟨K, hK, hPK, hc⟩ := held_law hR true
  have hμ : IsProbabilityMeasure (P.map fun x => pr x true) := (Measure.isProbabilityMeasure_map_iff (measurable_pr true).aemeasurable).2 inferInstance
  have key := from_fibre (meas_ta true) (meas_sg true) (sg_ta true) hPK mQ (by
    filter_upwards [hc] with A hA
    have hA : pairComponents p.swap A (K A) := hA
    by_cases hz : n ∈ lensIdx A
    · have hw := hA.2.1 _ (lensAt_spec hz).1
      have h4 : ∀ᵐ c ∂chordal p.swap.q p.swap.word, c ∉ t := by
        rw [ae_iff]; simp only [not_not]; exact h3
      rw [← hw.2] at h4
      refine (ae_of_ae_map hw.1 h4).mono fun b hb _ => ?_
      show allT A b n ∉ t
      rw [allT, ite_eq_left hz]; exact hb
    · exact ae_of_all _ fun b hb => absurd hb hz)
  filter_upwards [key] with x hx hx1
  by_contra h
  exact hx hx1 (h1 h)

theorem hit_of_ne {c : Curve} {z : Sph} (h : c.through {z} ≠ c) : z ∈ c.trace := by
  by_contra hz
  refine h ?_
  have e : {t ∈ unitInterval | c.run t ∈ ({z} : Set Sph)} = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => hz ?_
    exact ⟨t, ht.1, ht.2⟩
  have h1 : c.firstTime {z} = 1 := by
    unfold Curve.firstTime
    rw [e, insert_empty_eq, csInf_singleton]
  unfold Curve.through
  rw [h1]
  exact N60_4Fin.part_all c

theorem head_ae (hp : p.good) (hR : OrderedResampling p P) (s : ℝ) (m₀ : ℕ) :
    ∀ᵐ x ∂P, m₀ ∈ lensIdx x.2 → TipIn x.2 m₀ (orderedPrefix x.1 s) →
      headT x.2 m₀ (orderedPrefix x.1 s) x.1 ≠ allT x.2 x.1 m₀ ∧ tipAt x.2 m₀ (orderedPrefix x.1 s) ∈ half := by
  obtain ⟨K, hK, hPK, hc⟩ := held_law hR true
  have hfull : ∀ᵐ x ∂P, N78_Mxt.Full x.2 := (ae_of_ae_map (measurable_pr true).aemeasurable hc).mono fun x hx => hx.1
  filter_upwards [hfull, good_ta hR true, hR.2.1, N78_TrlFin.geometryAe p P hp hR] with x a1 a2 a3 a4 hm hT
  have G : N78_Mxt.Good x.2 x.1 := ⟨a2, a3.1, a4.2⟩
  obtain ⟨τ, φ, ψ, T⟩ := N78_Mxt.exists_tp G s
  obtain ⟨a, c, χ, H⟩ := N78_Mxt.exists_hd G a1 T (i := ⟨m₀, hm⟩) hT
  obtain ⟨-, h1, -⟩ := N78_Mxt.tip_eq G.ov T.mem H.dom T.fin
  refine ⟨?_, h1⟩
  rw [allT, ite_eq_left hm]
  exact (H.facts G a1).2.1

theorem hits_meas : MeasurableSet {z : Sph × Curve | z.2 ∈ (N4_6ClosedHit.closedHit {z.1}).hits} := by
  have h : Measurable fun z : Sph × Curve => (z.2.through {z.1}).finish :=
    N17_2Ends.continuous_finish.measurable.comp (N78_Mhg.upto_meas measurable_snd measurable_fst)
  have e : {z : Sph × Curve | z.2 ∈ (N4_6ClosedHit.closedHit {z.1}).hits} = {z | (z.2.through {z.1}).finish = z.1} := by
    ext ⟨z, c⟩
    show ¬ Disjoint c.trace {z} ↔ (c.through {z}).finish = z
    have e1 : (c.through {z}).finish = c.run (c.firstTime {z}) := N60_4Fin.part_finish _ _ _
    rw [e1]
    constructor
    · intro hd; exact N4_6ClosedHit.first_hits isClosed_singleton hd
    · intro hd
      rw [not_disjoint_iff]
      exact ⟨z, ⟨_, N4_1.firstTime_mem c {z}, hd⟩, rfl⟩
  rw [e]
  exact measurableSet_eq_fun h measurable_fst

/-- The law of the rest, in the words of a stage at a time. -/
theorem law_of_stage {k : ℝ} (hk : 0 < k) {w : Word} {a : Stage} {c y : Curve} (h : Stg w a c) {t : ℝ≥0} (ht : 0 < t) (e : a.segment t = y) :
    chordIn (segChart y) k (segWord w y) =
      (chordal k (N78_Mhg.ow (a.reword w t))).map fun c => N8_1Fin.imgB (N8_1Fin.bk (a.zipChart t), c) := by
  subst e
  have ho : (a.reword w t).ordered := (h.ready t).1
  rw [N78_Mhg.ow_eq ho, chordIn, inChart, ← StrongMarkov.reword_eq_segWord w h.good h.wm ht]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk ho] with c hc
  have h1 := StrongMarkov.segChart_spec h.good ht
  have h2 := N8_1Fin.fill_bk (N7_4FinMK.zc h.reg ht).1
  rw [N8_1Fin.imgB, ite_eq_left hc]
  exact StrongMarkov.map_congr_half (h1.trans h2.symm) hc

/-- The law of the rest is measurable, for a random stage at a random time. -/
theorem law_meas {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {k : ℝ} (hk : 0 < k) {w : Word} {X : Ω → Stage} (mX : AEMeasurable X ν) {T : Ω → ℝ≥0} (mT : AEMeasurable T ν)
    {c y : Ω → Curve} (h : ∀ᵐ x ∂ν, Stg w (X x) (c x) ∧ 0 < T x ∧ (X x).segment (T x) = y x) :
    AEMeasurable (fun x => chordIn (segChart (y x)) k (segWord w (y x))) ν := by
  have F : N7_4FinMK.Fam ν (fun _ => w) X := ⟨mX, h.mono fun x h => ⟨h.1.reg, h.1.life⟩⟩
  have mW := F.reword mT (aemeasurable_const (b := w))
  have mZ : AEMeasurable (fun x => N8_1Fin.bk ((X x).zipChart (T x))) ν :=
    N7_4FinMK.aemeas_bk fun q hq => F.zip mT (h.mono fun x h => ⟨h.2.1, by rw [h.1.good.2.1]; exact ENNReal.coe_lt_top⟩) hq
  have hpr : ∀ v : N3_2.BankMap × Word, IsProbabilityMeasure (chordal k (N78_Mhg.ow v.2)) := fun v =>
    StageLaw.isProbabilityMeasure_chordal hk (N78_Mhg.ow_ord v.2)
  have mG : Measurable fun v : N3_2.BankMap × Word => (chordal k (N78_Mhg.ow v.2)).map fun c => N8_1Fin.imgB (v.1, c) :=
    N78_Mhg.map_meas (ν := fun v : N3_2.BankMap × Word => chordal k (N78_Mhg.ow v.2)) (N79_1Kernel.measurable_chordal hk (N78_Mhg.ow_meas measurable_snd) fun v => N78_Mhg.ow_ord v.2)
      (g := fun y : (N3_2.BankMap × Word) × Curve => N8_1Fin.imgB (y.1.1, y.2)) (N8_1Fin.measurable_imgB.comp (measurable_fst.fst.prodMk measurable_snd))
  refine (mG.comp_aemeasurable (mZ.prodMk mW)).congr ?_
  filter_upwards [h] with x h
  exact (law_of_stage hk h.1 h.2.1 h.2.2).symm

/-- A proper initial part of a chord up to a point of `half` is a segment of its stage. -/
theorem seg_head {w : Word} {a : Stage} {c : Curve} (h : Stg w a c) {z : Sph} (hz : z ∈ half) (hne : c.through {z} ≠ c) :
    0 < hitT (N4_6ClosedHit.closedHit {z}) a ∧ a.segment (hitT (N4_6ClosedHit.closedHit {z}) a) = c.through {z} := by
  have hv := N4_6ClosedHit.closedHit_valid (E := {z}) isClosed_singleton
  have hl : a.path ∈ (N4_6ClosedHit.closedHit {z}).live := by
    rw [h.path]
    exact ⟨not_disjoint_iff.2 ⟨z, hit_of_ne hne, rfl⟩, hne⟩
  have h0 : StrongMarkov.c0 ∉ (N4_6ClosedHit.closedHit {z}).hits := by
    intro h
    obtain ⟨y, hy, hyz⟩ := not_disjoint_iff.1 h
    rw [StrongMarkov.trace_c0, mem_singleton_iff] at hy
    rw [mem_singleton_iff] at hyz
    rw [← hyz, hy] at hz
    exact StrongMarkov.pt_zero_not_mem_half hz
  refine ⟨ENNReal.toNNReal_pos (StrongMarkov.hitE_ne_zero hv h0 h.good) (StrongMarkov.hitE_lt_top hv h.good hl).ne, ?_⟩
  have := StrongMarkov.segment_hitE hv h.good hl
  rw [h.path] at this
  exact this

/-- **The law in the lens of the tip is measurable in the pair.** -/
theorem tipLawMeas : TipLawMeas := by
  intro p P _ hp hR u hu k m₀
  generalize u - (k : ℝ) = s
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  obtain ⟨w1, w2⟩ := N78_Mxt.swap_weights hp
  obtain ⟨X, mX, hX⟩ := exists_stage hk (w := p.swap.word) (N37_3.adjacent_ready w1 w2) (N78_Mxt.adj_sumL w1) (N78_Mxt.adj_sumR w2)
  have hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 s) P := (N78_TrlFin.prefixMeas p P hp hR s).1
  obtain ⟨mE, mt⟩ := tip_joint hR true m₀ hS
  have mE : NullMeasurableSet {x : DirectedPair | m₀ ∈ lensIdx x.2 ∧ TipIn x.2 m₀ (orderedPrefix x.1 s)} P := mE
  have mt : AEMeasurable (fun x : DirectedPair => tipAt x.2 m₀ (orderedPrefix x.1 s))
    (P.restrict {x : DirectedPair | m₀ ∈ lensIdx x.2 ∧ TipIn x.2 m₀ (orderedPrefix x.1 s)}) := mt
  have mR : AEMeasurable (fun x : DirectedPair => allT x.2 x.1 m₀) (P.restrict {x : DirectedPair | m₀ ∈ lensIdx x.2 ∧ TipIn x.2 m₀ (orderedPrefix x.1 s)}) :=
    (joint_chart hR true m₀).2.1.mono_measure Measure.restrict_le_self
  have mXs := mX.comp_aemeasurable mR
  have mT := (N78_Mxt.meas_hitT (S := fun z : Sph => N4_6ClosedHit.closedHit {z}) hits_meas).comp_aemeasurable (mt.prodMk mXs)
  refine law_meas hk.1 mXs mT (c := fun x => allT x.2 x.1 m₀) ?_
  rw [ae_restrict_iff'₀ mE]
  filter_upwards [chord_ae hR hX m₀, head_ae hp hR s m₀] with x a1 a2 hx
  have b1 : Stg p.swap.word (X (allT x.2 x.1 m₀)) (allT x.2 x.1 m₀) := a1 hx.1
  obtain ⟨b2, b3⟩ := a2 hx.1 hx.2
  have e : headT x.2 m₀ (orderedPrefix x.1 s) x.1 = (allT x.2 x.1 m₀).through {tipAt x.2 m₀ (orderedPrefix x.1 s)} := by
    rw [allT, ite_eq_left hx.1]; rfl
  rw [e] at b2 ⊢
  exact ⟨b1, seg_head b1 b3 b2⟩

/-- **Part (a) of `LawStep`.** -/
theorem lensStep : LensStep := lensStep_of tipLawMeas

end IGBlueprint.Lib.N78_Muf
