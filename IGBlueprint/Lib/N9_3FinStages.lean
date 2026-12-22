import IGBlueprint.Lib.N9_3FinPass
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N10_6FinState
import IGBlueprint.Lib.N7_2FinDens

/-!
# Node 9.3: almost every stage of a fresh pass is regular

`FitSet s`: a Borel set of pairs of a word and a stage on which the stage fits the word. The stage sampled
from the free field lies in it almost surely, so a pass with fresh fields is regular (`ae_regular`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N30_2Rec (entry)
open IGBlueprint.Lib.N8_1Fin (Reg measurableSet_reg const_after aeFit ae_reg ae_of_given_on)
open IGBlueprint.Lib.N10_6Fin (Wr continuous_Wr Wr_eq measurable_imR measurable_imL)
open InteractingSLE.MartChar.RealFlow

/-! ### Images of moving points at moving times -/

section Img
variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} {T : Ω → ℝ≥0} {x : Ω → ℝ}

theorem rightImg_iio {w : ℝ → ℝ} (hw : Continuous w) {x t c : ℝ} (ht : 0 ≤ t) :
    rightImg w x t < c ↔ ∃ q : ℚ, x < q ∧ rightImg w q t < c := by
  constructor
  · intro h
    obtain ⟨y, h1, h2, h3⟩ := exists_lt_of_rightImg_lt hw ht h
    obtain ⟨q, h4, h5⟩ := exists_rat_btwn h1
    exact ⟨q, h4, (rightImg_le_gImg hw ht h5 h2).trans_lt h3⟩
  · rintro ⟨q, h1, h2⟩
    exact (rightImg_mono_index hw ht h1.le).trans_lt h2

theorem measurable_imgR (hX : Measurable X) (hT : Measurable T) (hx : Measurable x) :
    Measurable fun ω => rightImg (Wr (X ω)) (x ω) (T ω) := by
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => rightImg (Wr (X ω)) (x ω) (T ω)) ⁻¹' Iio c =
      ⋃ q : ℚ, {ω | x ω < q} ∩ {ω | rightImg (Wr (X ω)) q (T ω) < c} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact rightImg_iio (continuous_Wr _) (T ω).2
  rw [e]
  refine MeasurableSet.iUnion fun q => (measurableSet_lt hx measurable_const).inter ?_
  have h : Measurable fun ω => Function.uncurry (fun (t : ℝ≥0) (a : Stage) => rightImg (Wr a) q t)
      (T ω, X ω) := (measurable_imR (q : ℝ)).comp (hT.prodMk hX)
  exact h measurableSet_Iio

theorem measurable_imgL (hX : Measurable X) (hT : Measurable T) (hx : Measurable x) :
    Measurable fun ω => rightImg (fun r => -Wr (X ω) r) (x ω) (T ω) := by
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => rightImg (fun r => -Wr (X ω) r) (x ω) (T ω)) ⁻¹' Iio c =
      ⋃ q : ℚ, {ω | x ω < q} ∩ {ω | rightImg (fun r => -Wr (X ω) r) q (T ω) < c} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact rightImg_iio (continuous_Wr _).neg (T ω).2
  rw [e]
  refine MeasurableSet.iUnion fun q => (measurableSet_lt hx measurable_const).inter ?_
  have h : Measurable fun ω => Function.uncurry (fun (t : ℝ≥0) (a : Stage) =>
      rightImg (fun r => -Wr a r) q t) (T ω, X ω) := (measurable_imL (q : ℝ)).comp (hT.prodMk hX)
  exact h measurableSet_Iio

end Img

/-! ### The conditions on the path -/

/-- The path does not contain a real interval. -/
def ThinC (c : Curve) : Prop := ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ c.trace

theorem measurableSet_thin : MeasurableSet {c : Curve | ThinC c} := by
  have e : {c : Curve | ThinC c} = ⋂ x : ℚ, ⋂ y : ℚ, {c : Curve | (x : ℝ) < y →
      ∃ z : ℚ, (z : ℝ) ∈ Icc (x : ℝ) y ∧ Disjoint c.trace {realPt z}} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h x y hxy
      by_contra hc
      push Not at hc
      obtain ⟨z, hz, hz'⟩ := h x y hxy
      refine hz' ?_
      have hC : IsClosed {t : ℝ | realPt t ∈ c.trace} :=
        (N9_8.isClosed_trace c).preimage N6_6.isEmbedding_realPt.continuous
      have hsub : Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | realPt t ∈ c.trace} := by
        rintro _ ⟨h1, q, rfl⟩
        have := hc q ⟨h1.1.le, h1.2.le⟩
        rw [disjoint_singleton_right, not_not] at this
        exact this
      have h3 : Ioo (x : ℝ) y ⊆ closure (Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ)) :=
        (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo
      have h4 : Icc (x : ℝ) y ⊆ {t : ℝ | realPt t ∈ c.trace} := by
        rw [← closure_Ioo hxy.ne]
        exact closure_minimal (h3.trans (closure_minimal hsub hC)) hC
      exact h4 hz
    · intro h x y hxy
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
      obtain ⟨r, h3, h4⟩ := exists_rat_btwn h2
      obtain ⟨z, hz, hz'⟩ := h q r h3
      exact ⟨z, ⟨h1.le.trans hz.1, hz.2.trans h4.le⟩, disjoint_singleton_right.1 hz'⟩
  rw [e]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  by_cases hxy : (x : ℝ) < y
  · simp only [hxy, true_imp_iff, ofPred_exists]
    refine MeasurableSet.iUnion fun z => ?_
    exact (MeasurableSet.const _).inter (N4_1.measurableSet_disjoint_trace isCompact_singleton)
  · simp only [hxy, false_imp_iff, ofPred_true]
    exact MeasurableSet.univ

/-- The conditions on the path of a stage. -/
def PathSet (s : Side) : Set Curve :=
  {c | c.Simple ∧ Disjoint c.trace s.opp.physicalRay ∧ ThinC c}

theorem measurableSet_pathSet (s : Side) : MeasurableSet (PathSet s) :=
  N4_5I.measurableSet_simple.inter ((N7_2Fin.measurableSet_av s.opp).inter measurableSet_thin)

/-! ### Regular stages -/

/-- The stage, replaced by a constant one when it is not regular. -/
def nrm (a : Stage) : Stage := if a ∈ Reg then a else default

theorem measurable_nrm : Measurable nrm := Measurable.ite measurableSet_reg measurable_id measurable_const

theorem cont_nrm (a : Stage) : N42_1Fin.Cont (nrm a) := by
  unfold nrm
  split_ifs with h
  · exact ⟨h.1.1, h.2.1.1⟩
  · exact ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

/-- The lifetime as a real time. -/
def fin (a : Stage) : ℝ≥0 := a.life.toNNReal

/-- The conditions at the end of a stage, for a word. -/
def EndSet (s : Side) : Set (Word × Stage) :=
  {z | ((nrm z.2).η (fin z.2)).im = 0 ∧ 0 < s.sign * ((nrm z.2).η (fin z.2)).re ∧
    (∀ j : ℕ, j < z.1.right.length → (nrm z.2).V .right j (fin z.2) =
      rightImg (Wr (nrm z.2)) (entry z.1.right j).1 (fin z.2)) ∧
    (∀ i : ℕ, i < z.1.left.length → (nrm z.2).V .left i (fin z.2) =
      -rightImg (fun r => -Wr (nrm z.2) r) (-(entry z.1.left i).1) (fin z.2)) ∧
    ¬ ((nrm z.2).reword z.1 (fin z.2)).ready}

theorem measurableSet_endSet (s : Side) : MeasurableSet (EndSet s) := by
  have hw : Measurable fun z : Word × Stage => z.1 := measurable_fst
  have hX : Measurable fun z : Word × Stage => nrm z.2 := measurable_nrm.comp measurable_snd
  have hT : Measurable fun z : Word × Stage => fin z.2 :=
    (PathMeasurable.measurable_life.comp measurable_snd).ennreal_toNNReal
  have hc : ∀ z : Word × Stage, N42_1Fin.Cont (nrm z.2) := fun z => cont_nrm z.2
  have hη := N42_1Fin.meas_eta_at hX hc hT
  have hV := fun s i => N42_1Fin.meas_V_at hX hc hT s i
  have hl : ∀ s : Side, Measurable fun z : Word × Stage => z.1.atSide s := fun s =>
    N42_1Fin.measurable_atSide hw s
  have hlen : ∀ (s : Side) (j : ℕ), MeasurableSet {z : Word × Stage | j < (z.1.atSide s).length} :=
    fun s j => measurableSet_lt measurable_const (N42_1Fin.measurable_length.comp (hl s))
  have hent : ∀ (s : Side) (j : ℕ), Measurable fun z : Word × Stage => (entry (z.1.atSide s) j).1 :=
    fun s j => measurable_fst.comp (N42_1Fin.measurable_getD (hl s) j)
  refine (measurableSet_eq_fun (Complex.measurable_im.comp hη) measurable_const).inter
    ((measurableSet_lt measurable_const ((Complex.measurable_re.comp hη).const_mul _)).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (N42_1Fin.measurableSet_ready (N42_1Fin.measurable_reword hX hc hT hw)).compl)))
  · refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.imp
      (measurableSet_setOfPred.1 (hlen .right j)) (measurableSet_setOfPred.1 ?_))
    exact measurableSet_eq_fun (hV _ _) (measurable_imgR hX hT (hent .right j))
  · refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.imp
      (measurableSet_setOfPred.1 (hlen .left j)) (measurableSet_setOfPred.1 ?_))
    exact measurableSet_eq_fun (hV _ _) (measurable_imgL hX hT (hent .left j).neg).neg

/-- **The Borel set of fitting pairs.** -/
def FitSet (s : Side) : Set (Word × Stage) :=
  {z | z.2 ∈ Reg ∧ Curve.ofRaw (PathMeasurable.raw z.2) ∈ PathSet s ∧ (z.2.life < ⊤ → z ∈ EndSet s)}

theorem measurableSet_fitSet (s : Side) : MeasurableSet (FitSet s) := by
  refine (measurable_snd measurableSet_reg).inter (MeasurableSet.inter
    ((PathMeasurable.measurable_path'.comp measurable_snd) (measurableSet_pathSet s)) ?_)
  refine measurableSet_setOfPred.2 (Measurable.imp (measurableSet_setOfPred.1
    (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_snd) measurable_const))
    (measurableSet_setOfPred.1 (measurableSet_endSet s)))

theorem entry_get (l : Marks) (i : Fin l.length) : entry l i = l.get i := by
  unfold entry
  rw [List.getElem?_eq_getElem i.2]
  rfl

theorem mem_endSet {s : Side} {w : Word} {a : Stage} (ha : a ∈ Reg) (h : Dies s w a) :
    (w, a) ∈ EndSet s := by
  have e : nrm a = a := ite_eq_left ha
  have eW : Wr a = a.toDrive.realDriver := Wr_eq ha.1.1
  obtain ⟨x, hx, hηx⟩ := h.land
  show _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [e, eW, fin]
  rw [hηx]
  refine ⟨Complex.ofReal_im x, by rwa [Complex.ofReal_re], fun j hj => ?_, fun i hi => ?_, h.thr⟩
  · rw [show entry w.right j = w.right.get ⟨j, hj⟩ from entry_get _ ⟨j, hj⟩]
    exact h.right ⟨j, hj⟩
  · rw [show entry w.left i = w.left.get ⟨i, hi⟩ from entry_get _ ⟨i, hi⟩]
    exact h.left ⟨i, hi⟩

theorem mem_fitSet {s : Side} {w : Word} {a : Stage} (ha : a ∈ Reg) (h : Fit s w a) :
    (w, a) ∈ FitSet s := by
  refine ⟨ha, ?_, fun hl => mem_endSet ha (h.dies hl)⟩
  show Curve.ofRaw (PathMeasurable.raw a) ∈ PathSet s
  rw [← PathMeasurable.path_eq_raw ha.2.1]
  exact ⟨h.simple, h.off, h.thin⟩

/-- **A pair of the Borel set fits.** -/
theorem fit_of_mem {s : Side} {w : Word} {a : Stage} (h : (w, a) ∈ FitSet s) : Fit s w a := by
  obtain ⟨ha, hp, he⟩ := h
  change a ∈ Reg at ha
  change Curve.ofRaw (PathMeasurable.raw a) ∈ PathSet s at hp
  rw [← PathMeasurable.path_eq_raw ha.2.1] at hp
  obtain ⟨hd, hg, hgen, hpos, him, hfr⟩ := id ha
  have hη : Continuous a.η := hg.1
  have e1 : (fun t => StrongMarkov.wP t a) = a.W := by
    funext t
    simp only [StrongMarkov.wP, ite_eq_left hd]
  have e2 : StrongMarkov.ηP a = a.η := by simp only [StrongMarkov.ηP, ite_eq_left hη]
  rw [e1, e2] at hgen
  have hG : a.generated := by
    refine ⟨hgen, fun t _ => StrongMarkov.im_nonneg_of_rat hη him t, fun t ht => ?_, fun hl => ?_⟩
    · have hl : a.life ≠ ⊤ := fun e => by rw [e] at ht; exact absurd ht (by simp)
      have hlT := ENNReal.coe_toNNReal hl
      refine const_after hη (fun q r h1 h2 => (hfr q r ?_ ?_).2) ?_
      · rw [← hlT]; exact_mod_cast h1
      · rw [← hlT]; exact_mod_cast h2
      · rw [← hlT] at ht; exact_mod_cast ht
    · have h := PathMeasurable.tendsto_of_good hg
      have hp : a.endPoint = pole := by simp [Stage.endPoint, hl]
      rw [hp] at h
      exact h
  refine ⟨hd.1.1, hd.2, hG, hp.1, hp.2.1, hp.2.2, fun hl => ?_⟩
  have hlT : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
  have hE := he hl
  change _ ∧ _ ∧ _ ∧ _ ∧ _ at hE
  have e : nrm a = a := ite_eq_left ha
  simp only [e, fin, Wr_eq hd.1] at hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := hE
  have hland : a.η a.life.toNNReal = (((a.η a.life.toNNReal).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [h1, Complex.ofReal_im])
  refine ⟨ENNReal.toNNReal_pos hpos.ne' hl.ne, fun t ht => ?_, ⟨_, h2, hland⟩, fun u hu hee => ?_,
    fun j => ?_, fun i => ?_, h5⟩
  · exact const_after hd.1.1 (fun q r h1 h2 => (hfr q r (by rw [← hlT]; exact_mod_cast h1)
      (by rw [← hlT]; exact_mod_cast h2)).1) ht
  · obtain ⟨φ, hmono, -, hrun⟩ := N5_2Fin.exists_clock (N4_3Start.fromTime_continuousOn hG)
    set T := a.life.toNNReal with hTdef
    obtain ⟨t, hut, htT, him'⟩ := interior_time' hG hd.1.1 hd.2 hu hlT.le
    have hI : ∀ v : ℝ≥0, (v : ℝ) / (1 + v) ∈ unitInterval := fun v =>
      ⟨div_nonneg v.2 (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    have hfrom : ∀ v : ℝ≥0, a.fromTime ((v : ℝ) / (1 + v)) = pt (a.η v) := fun v => by
      have hlt : (v : ℝ) / (1 + v) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      unfold Stage.fromTime
      have e : (v : ℝ) / (1 + v) / (1 - v / (1 + v)) = v := by
        have h1 : (1 + (v : ℝ)) ≠ 0 := by positivity
        field_simp
        ring
      rw [ite_eq_left hlt, e, Real.toNNReal_coe]
    have hle : ∀ {v v' : ℝ≥0}, v ≤ v' → (⟨_, hI v⟩ : unitInterval) ≤ ⟨_, hI v'⟩ := by
      intro v v' h
      show (v : ℝ) / (1 + v) ≤ v' / (1 + v')
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (v : ℝ) ≤ v' := NNReal.coe_le_coe.2 h
      nlinarith
    have h6 : φ ⟨_, hI u⟩ = φ ⟨_, hI T⟩ := by
      refine Subtype.ext (hp.1 (φ ⟨_, hI u⟩).2 (φ ⟨_, hI T⟩).2 ?_)
      show (Curve.ofFun a.fromTime).run _ = (Curve.ofFun a.fromTime).run _
      rw [hrun ⟨_, hI u⟩, hrun ⟨_, hI T⟩]
      show a.fromTime _ = a.fromTime _
      rw [hfrom, hfrom, hee]
    have h7 : φ ⟨_, hI t⟩ = φ ⟨_, hI T⟩ :=
      le_antisymm (hmono (hle htT.le)) (h6 ▸ hmono (hle hut.le))
    have h8 := hrun ⟨_, hI t⟩
    rw [h7, hrun ⟨_, hI T⟩] at h8
    change a.fromTime _ = a.fromTime _ at h8
    rw [hfrom, hfrom] at h8
    rw [← OnePoint.coe_injective h8, h1] at him'
    exact lt_irrefl _ him'
  · have := h3 j.1 j.2
    rw [entry_get] at this
    exact this
  · have := h4 i.1 i.2
    rw [entry_get] at this
    exact this

/-- **The sampled stage fits.** -/
theorem ae_mem_fitSet {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : w.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) :
    ∀ᵐ y ∂w.field k, (w, sampleStage (k, w, y)) ∈ FitSet s := by
  have hS := N42_1Fin.sampler
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  have h2 : (coupled k w).map Prod.snd = w.field k := N37_3.coupled_snd hk.1 hw.1
  have h3 : ∀ᵐ a ∂stageLaw k w, (w, a) ∈ FitSet s := by
    filter_upwards [ae_reg hk hw, aeFit hk s w hw hc] with a h4 h5 using mem_fitSet h4 h5
  rw [← h1] at h3
  have h4 := ae_of_ae_map measurable_fst.aemeasurable h3
  have hm : MeasurableSet {y : HField | (w, sampleStage (k, w, y)) ∈ FitSet s} :=
    (measurable_const.prodMk (hS.1.comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id)))) (measurableSet_fitSet s)
  rw [← h2, ae_map_iff measurable_snd.aemeasurable hm]
  filter_upwards [h4, hS.2 k hk w hw] with p h5 h6
  rw [h6]
  exact h5

/-- **Almost every pass with fresh fields is regular.** -/
theorem ae_regular {Ω X₀ : Type} [MeasurableSpace Ω] [MeasurableSpace X₀] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℝ} (hk : ordinary k) {s : Side} {prior : Ω → X₀} {F : Ω → Pass}
    (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hv : ∀ᵐ ω ∂P, (F ω).data.valid) : ∀ᵐ ω ∂P, Regular (F ω) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have hS := N42_1Fin.sampler
  have h1 : ∀ n, ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
      (∀ r, 0 ≤ r → avoid k ≤ ((F ω).cursor n).w.cum s.opp r) →
      Fit s ((F ω).cursor n).w (sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)) := by
    intro n
    have hG := hF.1 n
    have hE : MeasurableSet {z : (X₀ × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField |
        (z.1.2.2, sampleStage (k, z.1.2.2, z.2)) ∈ FitSet s} := by
      have hw : Measurable fun z : (X₀ × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
      exact (hw.prodMk (hS.1.comp (measurable_const.prodMk (hw.prodMk measurable_snd))))
        (measurableSet_fitSet s)
    have h2 := ae_of_given_on hG (R := {z | z.2.2.ready ∧ ∀ r, 0 ≤ r → avoid k ≤ z.2.2.cum s.opp r}) hE
      (fun z hz => ae_mem_fitSet hk hz.1 hz.2)
    have hm : NullMeasurableSet {ω | ((F ω).cursor n).done = false} P := by
      have h3 : AEMeasurable (fun ω => (F ω).endHistory) P :=
        measurable_fst.comp_aemeasurable (measurable_snd.comp_aemeasurable hF.2.1)
      have h4 : Measurable fun H : ℕ → Curve × Word × Bool × (Sph → Sph) => (H n).2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))
      exact (h4.comp_aemeasurable h3).nullMeasurableSet_preimage (measurableSet_singleton false)
    rw [ae_restrict_iff'₀ hm] at h2
    filter_upwards [h2] with ω h3 h4 h5 h6
    exact fit_of_mem (h3 h4 ⟨h5, h6⟩)
  filter_upwards [ae_all_iff.2 h1, hv] with ω h2 h3
  have hk' : ordinary (F ω).k := by rw [hFk]; exact hk
  have key : ∀ n, ((F ω).cursor n).done = false →
      St (F ω).k (F ω).side (F ω).data (F ω).field ((F ω).cursor n) := by
    intro n
    induction n with
    | zero => exact fun _ => st_begin h3
    | succ n ih =>
      intro h
      have h0 := not_done_of_succ h
      have h4 := ih h0
      have h5 := (st_step hk' h4 (fun hr => ?_) (not_last h)).1
      · rw [← cursor_succ] at h5
        exact h5
      · have h6 := h2 n h0 hr fun r hr' => ?_
        · rw [hFk, hFs]
          exact h6
        · have := h4.hgt.cum_opp hk' h4.ord hr'
          rwa [hFk, hFs] at this
  intro n h0 hr
  have h4 := key n h0
  have h6 := h2 n h0 hr fun r hr' => ?_
  · rw [hFk, hFs]
    exact h6
  · have := h4.hgt.cum_opp hk' h4.ord hr'
    rwa [hFk, hFs] at this

end IGBlueprint.Lib.N9_3Fin
