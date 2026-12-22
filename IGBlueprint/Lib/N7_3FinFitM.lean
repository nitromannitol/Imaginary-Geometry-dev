import IGBlueprint.Lib.N7_3FinZip
import IGBlueprint.Lib.N7_2FinDens

/-!
# Node 7.3: the stages that fit a word form a measurable set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N8_1Fin (Reg reg_facts measurableSet_reg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The path of a stage, as a measurable map. -/
def pth (a : Stage) : Curve := Curve.ofRaw (PathMeasurable.raw a)

theorem measurable_pth : Measurable pth := PathMeasurable.measurable_path'

theorem pth_eq {a : Stage} (h : a ∈ Reg) : pth a = a.path := (PathMeasurable.path_eq_raw h.2.1).symm

/-- The time at which a stage ends. -/
def tm (p : Word × Stage) : ℝ≥0 := p.2.life.toNNReal

theorem measurable_tm : Measurable tm :=
  ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_snd)

theorem measurable_cv2 : Measurable fun p : Word × Stage => cv p.2 := measurable_cv.comp measurable_snd

theorem measurable_dies_eta : Measurable fun p : Word × Stage => (cv p.2).η (tm p) :=
  N42_1Fin.meas_eta_at measurable_cv2 (fun p => cont_cv p.2) measurable_tm

/-- The conditions of `Dies` read on the measurable versions. -/
def D1 (s : Side) : Set (Word × Stage) := {p | ((cv p.2).η (tm p)).im = 0 ∧ 0 < s.sign * ((cv p.2).η (tm p)).re}

theorem measurableSet_D1 (s : Side) : MeasurableSet (D1 s) := by
  have h := measurable_dies_eta
  exact ((Complex.measurable_im.comp h) (measurableSet_singleton 0)).inter
    (((Complex.measurable_re.comp h).const_mul _) measurableSet_Ioi)

def D2 : Set (Word × Stage) := {p | ∀ u : ℝ≥0, u < tm p → (cv p.2).η u ≠ (cv p.2).η (tm p)}

theorem D2_iff (p : Word × Stage) : p ∈ D2 ↔ ∀ q : ℚ, ((q : ℝ).toNNReal < tm p → ∃ n : ℕ, ∀ r : ℚ,
    (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal →
      1 / ((n : ℝ) + 1) ≤ dist ((cv p.2).η (r : ℝ).toNNReal) ((cv p.2).η (tm p))) := by
  have hη := (cont_cv p.2).2
  constructor
  · intro h q hq
    set Q := (q : ℝ).toNNReal
    have hc : ContinuousOn (fun u => dist ((cv p.2).η u) ((cv p.2).η (tm p))) (Icc 0 Q) :=
      (hη.dist continuous_const).continuousOn
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le⟩⟩ hc
    have hpos : 0 < dist ((cv p.2).η u) ((cv p.2).η (tm p)) := dist_pos.2 (h u (hu.2.trans_lt hq))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, fun r hr => hn.le.trans (hmin ⟨zero_le, hr⟩)⟩
  · intro h u hu he
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hu)
    have hq0 : (0 : ℝ) ≤ q := u.2.trans hq1.le
    have hQ : (q : ℝ).toNNReal < tm p := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2
    obtain ⟨n, hn⟩ := h q hQ
    have hcl : IsClosed {x : ℝ | 1 / ((n : ℝ) + 1) ≤
        dist ((cv p.2).η (min x q).toNNReal) ((cv p.2).η (tm p))} :=
      isClosed_le continuous_const ((hη.comp (continuous_real_toNNReal.comp
        (continuous_id.min continuous_const))).dist continuous_const)
    have hall : ∀ x : ℝ, 1 / ((n : ℝ) + 1) ≤
        dist ((cv p.2).η (min x q).toNNReal) ((cv p.2).η (tm p)) := by
      have hsub : closure (range ((↑) : ℚ → ℝ)) ⊆ _ := hcl.closure_subset_iff.2 (by
        rintro _ ⟨r, rfl⟩
        have h1 := hn (min r q) (Real.toNNReal_le_toNNReal (by exact_mod_cast min_le_right r q))
        rw [Rat.cast_min] at h1
        exact h1)
      intro x
      exact hsub (Rat.denseRange_cast x)
    have h2 := hall u
    rw [min_eq_left hq1.le, Real.toNNReal_coe, he, dist_self] at h2
    exact absurd h2 (not_le.2 (by positivity))

theorem measurableSet_D2 : MeasurableSet D2 := by
  have e : D2 = ⋂ q : ℚ, ({p | (q : ℝ).toNNReal < tm p}ᶜ ∪ ⋃ n : ℕ, ⋂ r : ℚ,
      ({_p | (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal}ᶜ ∪
        {p | 1 / ((n : ℝ) + 1) ≤ dist ((cv p.2).η (r : ℝ).toNNReal) ((cv p.2).η (tm p))})) := by
    ext p
    rw [D2_iff]
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun q => (measurableSet_lt measurable_const measurable_tm).compl.union
    (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r => (MeasurableSet.const _).compl.union ?_)
  exact measurableSet_le measurable_const
    ((N42_1Fin.meas_eta measurable_cv2 _).dist measurable_dies_eta)

def D3 : Set (Word × Stage) := {p | ∀ i : ℕ, i < p.1.right.length →
  (cv p.2).V .right i (tm p) = rightImg (fun r : ℝ => (cv p.2).W r.toNNReal) (p.1.right.getD i (0, 0)).1 (tm p)}

def D4 : Set (Word × Stage) := {p | ∀ i : ℕ, i < p.1.left.length →
  (cv p.2).V .left i (tm p) = -rightImg (fun r : ℝ => -(cv p.2).W r.toNNReal) (-(p.1.left.getD i (0, 0)).1) (tm p)}

theorem meas_img_r (i : ℕ) : Measurable fun p : Word × Stage =>
    rightImg (fun r : ℝ => (cv p.2).W r.toNNReal) (p.1.right.getD i (0, 0)).1 (tm p) := by
  have hl : Measurable fun p : Word × Stage => p.1.right := measurable_right.comp measurable_fst
  have hx : Measurable fun p : Word × Stage => (p.1.right.getD i (0, 0)).1 :=
    measurable_fst.comp (measurable_get hl i)
  have hW : ∀ t : ℝ≥0, Measurable fun p : Word × Stage => (cv p.2).W t := N42_1Fin.meas_W measurable_cv2
  exact InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at
    (W := fun (t : ℝ≥0) (p : Word × Stage) => (cv p.2).W t) hW (fun p => (cont_cv p.2).1.1) hx measurable_tm

theorem meas_img_l (i : ℕ) : Measurable fun p : Word × Stage =>
    rightImg (fun r : ℝ => -(cv p.2).W r.toNNReal) (-(p.1.left.getD i (0, 0)).1) (tm p) := by
  have hl : Measurable fun p : Word × Stage => p.1.left := measurable_left.comp measurable_fst
  have hx : Measurable fun p : Word × Stage => -(p.1.left.getD i (0, 0)).1 :=
    (measurable_fst.comp (measurable_get hl i)).neg
  have hW : ∀ t : ℝ≥0, Measurable fun p : Word × Stage => -(cv p.2).W t := fun t =>
    (N42_1Fin.meas_W measurable_cv2 t).neg
  exact InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at
    (W := fun (t : ℝ≥0) (p : Word × Stage) => -(cv p.2).W t) hW (fun p => (cont_cv p.2).1.1.neg) hx
    measurable_tm

theorem meas_V_tm (s : Side) (i : ℕ) : Measurable fun p : Word × Stage => (cv p.2).V s i (tm p) :=
  N42_1Fin.meas_V_at measurable_cv2 (fun p => cont_cv p.2) measurable_tm s i

theorem measurableSet_D3 : MeasurableSet D3 := by
  have hl : Measurable fun p : Word × Stage => p.1.right.length :=
    measurable_len (measurable_right.comp measurable_fst)
  have e : D3 = ⋂ i : ℕ, ({p | i < p.1.right.length}ᶜ ∪ {p | (cv p.2).V .right i (tm p) =
      rightImg (fun r : ℝ => (cv p.2).W r.toNNReal) (p.1.right.getD i (0, 0)).1 (tm p)}) := by
    ext p
    simp only [D3, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const hl).compl.union
    (measurableSet_eq_fun (meas_V_tm _ _) (meas_img_r i))

theorem measurableSet_D4 : MeasurableSet D4 := by
  have hl : Measurable fun p : Word × Stage => p.1.left.length :=
    measurable_len (measurable_left.comp measurable_fst)
  have e : D4 = ⋂ i : ℕ, ({p | i < p.1.left.length}ᶜ ∪ {p | (cv p.2).V .left i (tm p) =
      -rightImg (fun r : ℝ => -(cv p.2).W r.toNNReal) (-(p.1.left.getD i (0, 0)).1) (tm p)}) := by
    ext p
    simp only [D4, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const hl).compl.union
    (measurableSet_eq_fun (meas_V_tm _ _) (meas_img_l i).neg)

def D5 : Set (Word × Stage) := {p | ¬ ((cv p.2).reword p.1 (tm p)).ready}

theorem measurable_rew : Measurable fun p : Word × Stage => (cv p.2).reword p.1 (tm p) :=
  N42_1Fin.measurable_reword measurable_cv2 (fun p => cont_cv p.2) measurable_tm measurable_fst

theorem measurableSet_D5 : MeasurableSet D5 := (N42_1Fin.measurableSet_ready measurable_rew).compl

/-- The conditions of `Fit` read on the path. -/
def P1 (s : Side) : Set Curve := {c | c.Simple ∧ Disjoint c.trace s.opp.physicalRay ∧
  ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ c.trace}

theorem measurableSet_P1 (s : Side) : MeasurableSet (P1 s) :=
  N4_5I.measurableSet_simple.inter ((N7_2Fin.measurableSet_av s.opp).inter measurableSet_thin)

theorem fit_iff {s : Side} {p : Word × Stage} (h : p.2 ∈ Reg) : Fit s p.1 p.2 ↔
    pth p.2 ∈ P1 s ∧ (p.2.life < ⊤ → p ∈ D1 s ∧ p ∈ D2 ∧ p ∈ D3 ∧ p ∈ D4 ∧ p ∈ D5) := by
  obtain ⟨w, a⟩ := p
  obtain ⟨h1, h2, h3, h4, h5⟩ := reg_more h
  have hc : cv a = a := cv_eq h
  simp only [D1, D2, D3, D4, D5, tm, mem_ofPred_eq, hc, pth_eq h, P1]
  constructor
  · intro hF
    refine ⟨⟨hF.simple, hF.off, hF.thin⟩, fun hl => ?_⟩
    obtain ⟨g1, g2, ⟨x, hx, g3⟩, g4, g5, g6, g7⟩ := hF.dies hl
    refine ⟨by rw [g3]; exact ⟨Complex.ofReal_im x, hx⟩, g4, fun i hi => ?_, fun i hi => ?_, g7⟩
    · rw [List.getD_eq_getElem _ _ hi]
      exact g5 ⟨i, hi⟩
    · rw [List.getD_eq_getElem _ _ hi]
      exact g6 ⟨i, hi⟩
  · rintro ⟨⟨g1, g2, g3⟩, g4⟩
    refine ⟨h1.1.1, h2, h3, g1, g2, g3, fun hl => ?_⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := g4 hl
    obtain ⟨f1, f2, -⟩ := h5 hl.ne
    refine ⟨f1, f2, ⟨_, e1.2, Complex.ext rfl (by rw [Complex.ofReal_im]; exact e1.1)⟩, e2,
      fun j => ?_, fun i => ?_, e5⟩
    · have := e3 j.1 j.2
      rw [List.getD_eq_getElem _ _ j.2] at this
      exact this
    · have := e4 i.1 i.2
      rw [List.getD_eq_getElem _ _ i.2] at this
      exact this

/-- **The stages that fit a word form a measurable set.** -/
theorem measurableSet_fitSet (s : Side) : MeasurableSet (fitSet s) := by
  have hR : MeasurableSet {p : Word × Stage | p.2 ∈ Reg} := measurable_snd measurableSet_reg
  have hl : MeasurableSet {p : Word × Stage | p.2.life < ⊤} :=
    measurableSet_lt (PathMeasurable.measurable_life.comp measurable_snd) measurable_const
  have e : fitSet s = {p : Word × Stage | p.2 ∈ Reg} ∩ ((fun p => pth p.2) ⁻¹' P1 s ∩
      ({p | p.2.life < ⊤}ᶜ ∪ (D1 s ∩ (D2 ∩ (D3 ∩ (D4 ∩ D5)))))) := by
    ext p
    simp only [fitSet, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
    refine and_congr_right fun h => (fit_iff h).trans (and_congr_right fun _ => ?_)
    rw [imp_iff_not_or]
  rw [e]
  exact hR.inter (((measurable_pth.comp measurable_snd) (measurableSet_P1 s)).inter
    (hl.compl.union ((measurableSet_D1 s).inter (measurableSet_D2.inter
      (measurableSet_D3.inter (measurableSet_D4.inter measurableSet_D5))))))

end IGBlueprint.Lib.N7_3Fin
