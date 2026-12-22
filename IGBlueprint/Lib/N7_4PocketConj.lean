import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4PocketCursor
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 7.4: Pockets and words conjugated by one step
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

theorem pocket_inPocket_shift {q : Pocket} {U : Curve} (hq : q.ofChord U) (k : ℝ) (h : HField) (c : ℝ) :
    q.inPocket k (shift h c) = shift (q.inPocket k h) c :=
  N14_1.inPocket_shift hq k c h

theorem mem_marks_iff_map_fst {w : Word} {x : ℝ} (hx : x ≠ 0) :
    x ∈ w.marks ↔ x ∈ w.left.map Prod.fst ∨ x ∈ w.right.map Prod.fst := by
  have key : ∀ l : List (ℝ × ℝ), x ∈ l.map Prod.fst ↔ ∃ j : Fin l.length, (l.get j).1 = x := by
    intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨j, hj⟩
      exact ⟨l.get j, List.get_mem _ _, hj⟩
  rw [key, key]
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range, hx, false_or]
  exact Iff.rfl

theorem passWord_mem_marks_iff (k : ℝ) (s : Side) (u : Wall) {x : ℝ} (hx0 : x ≠ 0) :
    x ∈ (passWord k s u).marks ↔ ∃ m ∈ u.steps, s.sign * m.1 = x := by
  have hl : x ∈ ((u.change fun y => -2 + y).marks s).map Prod.fst ↔ ∃ m ∈ u.steps, s.sign * m.1 = x := by
    simp [Wall.marks, Wall.change, List.map_map, Function.comp_def, hx0]
  have ho : x ∉ ([(0, avoid k)] : List (ℝ × ℝ)).map Prod.fst := by simp [hx0]
  rw [mem_marks_iff_map_fst hx0]
  cases s with
  | left => exact (or_iff_left ho).trans hl
  | right => exact (or_iff_right ho).trans hl

theorem actual_mem_marks_iff {p : Profile} (k : ℝ) {s : Side} (hp : p.valid) (hreq : p.required s)
    {x : ℝ} (hx : x ∈ s.ray) :
    x ∈ (p.actual k).marks ↔ ∃ m ∈ (p.wall s).steps, s.sign * m.1 = x := by
  have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  have hs : (p.actual k).atSide s = ((p.wall s).change (fun y => avoid k + id y)).marks s := by
    cases s <;> simp [Word.atSide, Side.select, Profile.actual, Profile.wordFor, Profile.wallWeights, hreq]
  have hl : x ∈ (((p.wall s).change (fun y => avoid k + id y)).marks s).map Prod.fst ↔
      ∃ m ∈ (p.wall s).steps, s.sign * m.1 = x := by
    simp [Wall.marks, Wall.change, List.map_map, Function.comp_def, hx0]
  rw [mem_marks_iff_map_fst hx0]
  cases s with
  | left =>
    have ho : x ∉ (p.actual k).right.map Prod.fst := by
      intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
      have h1 : 0 ≤ (p.actual k).xR j := (Profile.wordFor_ordered hp k id).2.2.2 j
      have h2 : (p.actual k).xR j = a.1 := by rw [← hj]; rfl
      have h3 : a.1 < 0 := by simpa [Side.ray, Side.sign] using hx
      linarith
    change (p.actual k).left = _ at hs
    rw [or_iff_left ho, hs]
    exact hl
  | right =>
    have ho : x ∉ (p.actual k).left.map Prod.fst := by
      intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
      have h1 : (p.actual k).xL j ≤ 0 := (Profile.wordFor_ordered hp k id).2.1 j
      have h2 : (p.actual k).xL j = a.1 := by rw [← hj]; rfl
      have h3 : 0 < a.1 := by simpa [Side.ray, Side.sign] using hx
      linarith
    change (p.actual k).right = _ at hs
    rw [or_iff_right ho, hs]
    exact hl

theorem passWord_inSide_marks_iff_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    ∀ x ∈ s.ray, x ∈ (passWord k s ((p.wall s).inSide q_M)).marks ↔ q_M.atReal x ∈ (ambientWord p k s).marks := by
  intro q_M x hx
  obtain ⟨-, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
  have hprop := atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1
  have hqy_r : q_M.atReal x ∈ s.ray := (hprop.1 x hx).1
  have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  have hside : q_M.side = s := hqM_s
  have hu_steps : ((p.wall s).inSide q_M).steps =
      (p.wall s).steps.map (fun m => (|q_M.realInv (s.sign * m.1)|, m.2)) := by
    simp [Wall.inSide, hside]
  have hsr : ∀ m ∈ (p.wall s).steps, s.sign * m.1 ∈ s.ray := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    have hpos : 0 < ((p.wall s).steps.get i).1 := (hp.1 s).2 i
    cases s <;> simpa [Side.ray, Side.sign] using hpos
  have hri : ∀ m ∈ (p.wall s).steps,
      s.sign * |q_M.realInv (s.sign * m.1)| = q_M.realInv (s.sign * m.1) := by
    intro m hm
    have h1 := (hprop.2.2.1 _ (hsr m hm)).1
    cases s with
    | left =>
      have h2 : q_M.realInv (Side.left.sign * m.1) < 0 := by
        simp [Side.ray, Side.sign] at h1 ⊢; exact h1
      rw [abs_of_neg h2]; simp [Side.sign]
    | right =>
      have h2 : 0 < q_M.realInv (Side.right.sign * m.1) := by
        simp [Side.ray, Side.sign] at h1 ⊢; exact h1
      rw [abs_of_pos h2]; simp [Side.sign]
  rw [passWord_mem_marks_iff k s _ hx0, ambientWord_marks_eq_of_req k hreq,
    actual_mem_marks_iff k hp hreq hqy_r, hu_steps]
  constructor
  · rintro ⟨m', hm', hmx⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
    dsimp only at hmx
    rw [hri m hm] at hmx
    exact ⟨m, hm, by rw [← hmx, (hprop.2.2.1 _ (hsr m hm)).2]⟩
  · rintro ⟨m, hm, hmx⟩
    refine ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, ?_⟩
    dsimp only
    rw [hri m hm, hmx]
    exact hprop.2.2.2 x hx

theorem passWord_inSide_cum_eq_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    ∀ x ∈ s.ray, (passWord k s ((p.wall s).inSide q_M)).cum s |x| = (ambientWord p k s).cum s |q_M.atReal x| := by
  intro q_M x hx
  have hval : ((p.wall s).inSide (incident M s.sign)).valid ∧
      ∀ x ∈ s.ray, ((p.wall s).inSide (incident M s.sign)).val |x| = (p.wall s).val |(incident M s.sign).atReal x| := by
    obtain ⟨-, hqM', hqM_s', -, -, hqM0', hqM1', hqM_b', -⟩ := incident_side_of_free hMs hMh hMf
    exact inSide_valid_and_val (hp.1 s) hqM' hqM_s' hqM_b' hqM0' hqM1'
  rw [passWord_cum_side hval.1 (abs_nonneg x), ambientWord_cum_side hp k s (abs_nonneg _)]
  congr 1
  exact hval.2 x hx

theorem passWord_inSide_cum_zero_eq_ambientWord {k : ℝ} {p : Profile} {s : Side} {M : Curve}
    (hp : p.valid) (hreq : p.required s)
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    let q_M := incident M s.sign
    (passWord k s ((p.wall s).inSide q_M)).cum s 0 = (ambientWord p k s).cum s 0 := by
  intro q_M
  have hval : ((p.wall s).inSide (incident M s.sign)).valid ∧
      ∀ x ∈ s.ray, ((p.wall s).inSide (incident M s.sign)).val |x| = (p.wall s).val |(incident M s.sign).atReal x| := by
    obtain ⟨-, hqM', hqM_s', -, -, hqM0', hqM1', hqM_b', -⟩ := incident_side_of_free hMs hMh hMf
    exact inSide_valid_and_val (hp.1 s) hqM' hqM_s' hqM_b' hqM0' hqM1'
  rw [passWord_cum_side hval.1 le_rfl, ambientWord_cum_side hp k s le_rfl,
    Wall.val_zero hval.1, Wall.val_zero (hp.1 s)]
  rfl

/-- `atReal` preserves strict order of absolute values on the side ray. -/
theorem atReal_abs_lt {M : Curve} {q_n : Pocket} {s : Side}
    (hqn : q_n.ofChord M) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (h : |a| < |b|) :
    |q_n.atReal a| < |q_n.atReal b| := by
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hsa : ∀ a ∈ s.ray, |a| = s.sign * a := fun a ha => by
    have h : 0 < s.sign * a := ha
    cases s with
    | left => simp [Side.sign] at h ⊢; linarith
    | right => simp [Side.sign] at h ⊢; linarith
  rw [hsa _ ha, hsa _ hb] at h
  rw [hsa _ (hprop.1 a ha).1, hsa _ (hprop.1 b hb).1]
  cases s with
  | left =>
    have h' : b < a := by simp [Side.sign] at h; linarith
    have := hprop.2.1 hb ha h'
    simp [Side.sign]; linarith
  | right =>
    have h' : a < b := by simp [Side.sign] at h; linarith
    have := hprop.2.1 ha hb h'
    simp [Side.sign]; linarith

/-- `realInv` preserves strict order of absolute values on the side ray. -/
theorem realInv_abs_lt {M : Curve} {q_n : Pocket} {s : Side}
    (hqn : q_n.ofChord M) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (h : |a| < |b|) :
    |q_n.realInv a| < |q_n.realInv b| := by
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hsa : ∀ a ∈ s.ray, |a| = s.sign * a := fun a ha => by
    have h : 0 < s.sign * a := ha
    cases s with
    | left => simp [Side.sign] at h ⊢; linarith
    | right => simp [Side.sign] at h ⊢; linarith
  rw [hsa _ ha, hsa _ hb] at h
  rw [hsa _ (hprop.2.2.1 a ha).1, hsa _ (hprop.2.2.1 b hb).1]
  cases s with
  | left =>
    have h' : b < a := by simp [Side.sign] at h; linarith
    have := (hprop.2.1.lt_iff_lt (hprop.2.2.1 b hb).1 (hprop.2.2.1 a ha).1).1
      (by rw [(hprop.2.2.1 b hb).2, (hprop.2.2.1 a ha).2]; exact h')
    simp [Side.sign]; linarith
  | right =>
    have h' : a < b := by simp [Side.sign] at h; linarith
    have := (hprop.2.1.lt_iff_lt (hprop.2.2.1 a ha).1 (hprop.2.2.1 b hb).1).1
      (by rw [(hprop.2.2.1 a ha).2, (hprop.2.2.1 b hb).2]; exact h')
    simp [Side.sign]; linarith

theorem translate_neg_realPt (a x : ℝ) : translate (-(a : ℂ)) (realPt x) = realPt (x - a) := by
  rw [← Complex.ofReal_neg, translate_realPt, sub_eq_add_neg]

/-- Translated conjugate pocket base equals `s.physicalRay`! -/
theorem pocket_ofChord_translate_conj_base {s : Side} {M_n : Curve} {q_n : Pocket} {x_P x_A : ℝ}
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hxP : x_P ∈ s.ray) (hxA : x_A ∈ s.ray) (hq_xP : q_n.chart (realPt x_P) = realPt x_A) :
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    q_next.base = s.physicalRay := by
  intro dom_next q_next
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have habs_mono : ∀ a ∈ s.ray, ∀ b ∈ s.ray, |a| < |b| → |q_n.atReal a| < |q_n.atReal b| :=
    fun a ha b hb h => atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1 ha hb h
  have habs_inv : ∀ a ∈ s.ray, ∀ b ∈ s.ray, |a| < |b| → |q_n.realInv a| < |q_n.realInv b| :=
    fun a ha b hb h => realInv_abs_lt hqn hqn_s hqn_b hqn0 hqn1 ha hb h
  have hq_at : q_n.atReal x_P = x_A :=
    N61_1.realPt_injective ((hprop.1 x_P hxP).2.symm.trans hq_xP)
  ext z; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hxP
    have hlt : |x_A| < |q_n.atReal (x + x_P)| := by
      rw [← hq_at]
      refine habs_mono _ hxP _ hxp ?_
      have h1 : 0 < s.sign * x := hx; have h2 : 0 < s.sign * x_P := hxP
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h2, abs_of_pos (by linarith)]; linarith
    refine ⟨q_n.atReal (x + x_P) - x_A, ?_, ?_⟩
    · have h1 : 0 < s.sign * x_A := hxA; have h2 : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp).1
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt; show 0 < (-1 : ℝ) * _; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt; show 0 < (1 : ℝ) * _; linarith
    · change realPt (q_n.atReal (x + x_P) - x_A) = translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt x)))
      rw [translate_realPt, (hprop.1 _ hxp).2, translate_neg_realPt]
  · rintro ⟨y, hy, rfl⟩
    have hyx : y + x_A ∈ s.ray := by show 0 < s.sign * (y + x_A); rw [mul_add]; exact add_pos hy hxA
    set u := q_n.realInv (y + x_A)
    have hur : u ∈ s.ray := (hprop.2.2.1 _ hyx).1
    have hlt_u : |x_P| < |u| := by
      have h1 : |x_A| < |y + x_A| := by
        have h1' : 0 < s.sign * y := hy; have h2' : 0 < s.sign * x_A := hxA
        cases s with
        | left => simp [Side.sign] at h1' h2'; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        | right => simp [Side.sign] at h1' h2'; rw [abs_of_pos h2', abs_of_pos (by linarith)]; linarith
      have e : q_n.realInv x_A = x_P := by rw [← hq_at]; exact hprop.2.2.2 x_P hxP
      have := habs_inv _ hxA _ hyx h1
      rwa [e] at this
    have hux_r : u - x_P ∈ s.ray := by
      have h1 : 0 < s.sign * x_P := hxP; have h2 : 0 < s.sign * u := hur
      cases s with
      | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt_u; show 0 < (-1 : ℝ) * _; linarith
      | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt_u; show 0 < (1 : ℝ) * _; linarith
    refine ⟨realPt (u - x_P), ⟨u - x_P, hux_r, rfl⟩, ?_⟩
    change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = realPt y
    rw [translate_realPt, show u - x_P + x_P = u by ring, (hprop.1 u hur).2, (hprop.2.2.1 _ hyx).2,
      translate_neg_realPt, add_sub_cancel_right]

/-- Translated conjugate pocket satisfies `q_next.ofChord M_next`! -/
theorem pocket_ofChord_translate_conj {s : Side} {M_n M_next : Curve} {q_n : Pocket} {x_P x_A : ℝ}
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay)
    (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hxP : x_P ∈ s.ray) (hxA : x_A ∈ s.ray) (hq_xP : q_n.chart (realPt x_P) = realPt x_A)
    (hMns : M_n.Simple) (hMnh : halfChord M_n) (hMnf : Disjoint M_n.realTrace s.ray)
    (hMnext_def : M_next = (linePiece 0 (-x_A)).join (M_n.map (translate (-x_A : ℂ))))
    (hMnext_s : M_next.Simple) (hMnext_h : halfChord M_next) (hMnext_f : Disjoint M_next.realTrace s.ray) :
    let dom_next : Window := ⟨(fun z : ℂ => z - (x_A : ℂ)) '' points q_n.dom,
      (Homeomorph.subRight (x_A : ℂ)).isOpenMap _ q_n.dom.isOpen⟩
    let q_next : Pocket :=
      ⟨s, 0, 1, dom_next, translate (-x_A : ℂ) ∘ q_n.chart ∘ translate (x_P : ℂ),
        fun z => q_n.arg (z + (x_P : ℂ))⟩
    q_next.ofChord M_next := by
  intro dom_next q_next
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hbase := pocket_ofChord_translate_conj_base hqn hqn_s hqn_b hqn0 hqn1 hxP hxA hq_xP
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hq_at : q_n.atReal x_P = x_A := N61_1.realPt_injective ((hprop.1 x_P hxP).2.symm.trans hq_xP)
  have hjoin_st : (linePiece 0 (-x_A)).finish = (M_n.map (translate (-x_A : ℂ))).start := by
    rw [linePiece_finish, start_map_of_continuousOn hK hMnh.2.2 (N30_2Trace.continuous_translate _).continuousOn, hMnh.1]
    simp [translate, atInfinity, realPt, pt]
  -- `H \ M_next.finiteTrace = (fun z => z - x_A) '' (H \ M_n.finiteTrace)` since `linePiece 0 (-x_A) ⊆ ℝ`!
  have hH_diff : H \ M_next.finiteTrace = (fun z : ℂ => z - (x_A : ℂ)) '' (H \ M_n.finiteTrace) := by
    ext w; constructor
    · rintro ⟨hwH, hwM⟩
      refine ⟨w + (x_A : ℂ), ⟨show 0 < (w + (x_A : ℂ)).im by
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hwH, fun hmem => hwM ?_⟩, by ring⟩
      change pt w ∈ M_next.trace; rw [hMnext_def, N42_1JoinGeometry.trace_join hjoin_st]
      right; rw [N4_1.trace_map_compact hK hMnh.2.2 (N30_2Trace.continuous_translate _).continuousOn]
      exact ⟨pt (w + (x_A : ℂ)), hmem, by show pt ((w + (x_A : ℂ)) + (-x_A : ℂ)) = pt w; congr 1; try ring⟩
    · rintro ⟨z, ⟨hzH, hzM⟩, rfl⟩
      refine ⟨show 0 < (z - (x_A : ℂ)).im by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hzH, fun hmem => ?_⟩
      change pt (z - (x_A : ℂ)) ∈ M_next.trace at hmem
      rw [hMnext_def, N42_1JoinGeometry.trace_join hjoin_st] at hmem
      rcases hmem with hlin | htrM
      · rw [linePiece_trace] at hlin
        obtain ⟨t, -, htp⟩ := hlin
        have this := congrArg Complex.im (OnePoint.coe_injective htp)
        have : z.im = 0 := by simp at this; linarith
        exact (show 0 < z.im from hzH).ne' this
      · rw [N4_1.trace_map_compact hK hMnh.2.2 (N30_2Trace.continuous_translate _).continuousOn] at htrM
        obtain ⟨p, hpM, hpe⟩ := htrM
        have hp_eq : p = pt z := by
          have := congrArg (translate (x_A : ℂ)) hpe
          rw [translate_comp_neg_apply] at this
          rw [this]; show pt ((z - (x_A : ℂ)) + (x_A : ℂ)) = pt z; congr 1; ring
        exact hzM (show pt z ∈ M_n.trace from hp_eq ▸ hpM)
  have hcomp : IsComp (H \ M_next.finiteTrace) (points dom_next) := by
    rw [hH_diff]
    obtain ⟨z, hz, hU⟩ := hqn.2.2.2.1
    refine ⟨z - (x_A : ℂ), mem_image_of_mem _ hz, ?_⟩
    change (fun w : ℂ => w - (x_A : ℂ)) '' points q_n.dom = _
    rw [hU]
    exact (Homeomorph.subRight (x_A : ℂ)).image_connectedComponentIn hz
  have htr_dom : onSphere dom_next = translate (-x_A : ℂ) '' onSphere q_n.dom := by
    ext p; constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, by show pt (z + (-x_A : ℂ)) = pt (z - (x_A : ℂ)); congr 1; try ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z - (x_A : ℂ), ⟨z, hz, rfl⟩, by show pt (z - (x_A : ℂ)) = pt (z + (-x_A : ℂ)); congr 1; try ring⟩
  have hsc : StripChart q_next.chart (onSphere dom_next) (M_next.run 0) (M_next.run 1) := by
    rw [← curve_start_eq_run_zero, ← curve_finish_eq_run_one, hMnext_h.1, hMnext_h.2.1, htr_dom]
    have h1 := stripChart_comp_translate_right hqn.2.2.2.2.1 x_P
    have h2 := stripChart_comp_translate_left h1
      (show pole ∉ onSphere q_n.dom by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h) (-x_A)
    rw [Complex.ofReal_neg] at h2
    have h0' : translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (pt 0))) = pt 0 := by
      rw [show translate (x_P : ℂ) (pt 0) = realPt x_P by simp [translate, atInfinity, realPt, pt], hq_xP]; simp [translate, atInfinity, realPt, pt]
    have h1' : translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) pole)) = pole := by
      rw [show translate (x_P : ℂ) pole = pole from rfl, hqn1]; rfl
    rwa [h0', h1'] at h2
  have hbank_opp : bank q_next.chart s.opp = M_next.openTrace := by
    -- `q_next.chart` maps `s.opp.physicalRay` onto `(0, -x_A) ∪ (translate (-x_A) '' M_n.openTrace) ∪ {-x_A}` = `M_next.openTrace`!
    have hbank_n : q_n.chart '' s.opp.physicalRay = M_n.openTrace := by
      have := hqn.2.2.2.2.2.2.2.1; unfold Pocket.arc at this
      rw [hqn_s] at this
      -- Actually `q_n.first = 0, q_n.last = 1`? Check `hqn.2.2.2.2.1`: `q_n.chart (pt 0) = pt 0 = M_n.run 0` and `q_n.chart pole = pole = M_n.run 1`!
      have hf0 : q_n.first = 0 := hMns ⟨hqn.1, hqn.2.1.le.trans hqn.2.2.1⟩ unitInterval.zero_mem
        (hqn.2.2.2.2.1.1.2.1.symm.trans (hqn0.trans (curve_start_eq_run_zero _ ▸ hMnh.1).symm))
      have hl1 : q_n.last = 1 := hMns ⟨hqn.1.trans hqn.2.1.le, hqn.2.2.1⟩ unitInterval.one_mem
        (hqn.2.2.2.2.1.1.2.2.symm.trans (hqn1.trans (curve_finish_eq_run_one _ ▸ hMnh.2.1).symm))
      simpa [Pocket.arc, hf0, hl1, N1_1.part_zero_one, hqn_s, bank] using hqn.2.2.2.2.2.2.2.1
    -- Both sides equal `M_next.trace \ {pt 0, pole}`!
    have htr_Mnext : M_next.openTrace = M_next.trace \ {pt 0, pole} := by
      rw [trace_eq_ends_union_openTrace M_next, hMnext_h.1, hMnext_h.2.1]
      ext p; simp only [mem_diff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · intro h; refine ⟨Or.inr h, fun h0 => ?_, fun h1 => ?_⟩
        · obtain ⟨t, ht, ht0⟩ := h; exact ht.1.ne' (hMnext_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (ht0.trans (h0.trans (curve_start_eq_run_zero _ ▸ hMnext_h.1).symm)))
        · obtain ⟨t, ht, ht1⟩ := h; exact ht.2.ne (hMnext_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (ht1.trans (h1.trans (curve_finish_eq_run_one _ ▸ hMnext_h.2.1).symm)))
      · rintro ⟨(h0 | h1) | h, hn0, hn1⟩
        · exact (hn0 h0).elim
        · exact (hn1 h1).elim
        · exact h
    rw [htr_Mnext, hMnext_def, N42_1JoinGeometry.trace_join hjoin_st, N4_1.trace_map_compact hK hMnh.2.2 (N30_2Trace.continuous_translate _).continuousOn]
    ext p; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt x))) ∈ _
      rw [translate_realPt]
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
      by_cases hxp0 : x + x_P = 0
      · rw [hxp0, show realPt 0 = pt 0 by rfl, hqn0]
        refine ⟨Or.inl (by rw [linePiece_trace]; exact ⟨1, unitInterval.one_mem, by simp [translate, atInfinity, realPt, pt]⟩), fun h => ?_⟩
        rcases h with h0 | h1
        · have h3 : ((0 : ℂ) + -(x_A : ℂ)) = 0 := OnePoint.coe_injective h0
          rw [zero_add, neg_eq_zero, Complex.ofReal_eq_zero] at h3
          rw [h3] at hxA; simp [Side.ray] at hxA
        · exact OnePoint.coe_ne_infty _ h1
      · by_cases hxp_s : x + x_P ∈ s.ray
        · have hlt : |q_n.atReal (x + x_P)| < |x_A| := by
            rw [← hq_at]
            refine atReal_abs_lt hqn hqn_s hqn_b hqn0 hqn1 hxp_s hxP ?_
            have h1 : 0 < s.sign * x_P := hxP; have h2 : 0 < s.opp.sign * x := hx
            cases s with
            | left =>
              simp [Side.opp, Side.sign, Side.ray] at h1 h2
              have h3 : x + x_P < 0 := by simpa [Side.ray, Side.sign] using hxp_s
              rw [abs_of_neg h3, abs_of_neg (show x_P < 0 by linarith)]; linarith
            | right =>
              simp [Side.opp, Side.sign, Side.ray] at h1 h2
              have h3 : 0 < x + x_P := by simpa [Side.ray, Side.sign] using hxp_s
              rw [abs_of_pos h3, abs_of_pos (show 0 < x_P by linarith)]; linarith
          rw [(hprop.1 _ hxp_s).2, translate_neg_realPt]
          have hmem_seg : realPt (q_n.atReal (x + x_P) - x_A) ∈ (linePiece 0 (-x_A)).trace := by
            have h1 : 0 < s.sign * x_A := hxA; have h2 : 0 < s.sign * q_n.atReal (x + x_P) := (hprop.1 _ hxp_s).1
            have ht : (x_A - q_n.atReal (x + x_P)) / x_A ∈ unitInterval := by
              cases s with
              | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt
                        exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
              | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2] at hlt
                         exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩
            rw [linePiece_trace]
            refine ⟨_, ht, ?_⟩
            have hxA0 : x_A ≠ 0 := fun h0 => by rw [h0] at hxA; simp [Side.ray] at hxA
            refine congrArg realPt ?_; field_simp [hxA0]; ring
          refine ⟨Or.inl hmem_seg, fun h => ?_⟩
          rcases h with h0 | h1
          swap
          · exact OnePoint.coe_ne_infty _ h1
          have h2 : q_n.atReal (x + x_P) = x_A := by
            have h3 : ((q_n.atReal (x + x_P) - x_A : ℝ) : ℂ) = 0 := OnePoint.coe_injective h0
            have h4 : q_n.atReal (x + x_P) - x_A = 0 := by exact_mod_cast h3
            linarith
          rw [h2] at hlt; exact lt_irrefl _ hlt
        · have hxp_opp : x + x_P ∈ s.opp.ray := by
            have h1 : x + x_P ≠ 0 := hxp0
            cases s with
            | left => simp [Side.ray, Side.opp, Side.sign] at hxp_s ⊢; exact lt_of_le_of_ne hxp_s h1.symm
            | right => simp [Side.ray, Side.opp, Side.sign] at hxp_s ⊢; exact lt_of_le_of_ne hxp_s h1
          have hm_op : q_n.chart (realPt (x + x_P)) ∈ M_n.openTrace :=
            hbank_n ▸ ⟨realPt (x + x_P), ⟨x + x_P, hxp_opp, rfl⟩, rfl⟩
          refine ⟨Or.inr (Set.mem_image_of_mem _ (Set.image_mono Set.Ioo_subset_Icc_self hm_op)), fun h => ?_⟩
          rcases h with h0 | h1
          · have h2 : q_n.chart (realPt (x + x_P)) = realPt x_A := by
              have := congrArg (translate (x_A : ℂ)) h0
              rw [translate_comp_neg_apply] at this
              refine this.trans ?_
              change OnePoint.some ((0 : ℂ) + (x_A : ℂ)) = OnePoint.some (x_A : ℂ)
              rw [zero_add]
            have h3 : realPt x_A ∈ M_n.trace := by
              have h := hm_op
              rw [h2] at h
              obtain ⟨t, ht, ht'⟩ := h
              exact ⟨t, Set.Ioo_subset_Icc_self ht, ht'⟩
            exact Set.disjoint_left.1 hMnf h3 hxA
          · have h2 : q_n.chart (realPt (x + x_P)) = pole := by
              have := congrArg (translate (x_A : ℂ)) h1
              rw [translate_comp_neg_apply] at this
              exact this.trans (show translate (x_A : ℂ) pole = pole from rfl)
            obtain ⟨t, ht, ht1⟩ := hm_op
            exact ht.2.ne (hMns (Ioo_subset_Icc_self ht) unitInterval.one_mem (ht1.trans (h2.trans (curve_finish_eq_run_one _ ▸ hMnh.2.1).symm)))
    · rintro ⟨hL | hR, hp⟩
      all_goals have hp0 : p ≠ pt 0 := fun h => hp (Or.inl h)
      all_goals have hp1 : p ≠ pole := fun h => hp (Or.inr h)
      · rw [linePiece_trace] at hL
        obtain ⟨t, ht, rfl⟩ := hL
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => hp0 (by simp [← h0, realPt, pt])
        by_cases ht1 : t = 1
        · subst ht1
          refine ⟨realPt (-x_P), ⟨-x_P, by show 0 < s.opp.sign * (-x_P); cases s <;> simp [Side.opp, Side.sign, Side.ray] at hxP ⊢ <;> linarith, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (-x_P)))) = _
          rw [translate_realPt, neg_add_cancel, show realPt 0 = pt 0 by rfl, hqn0]
          simp [translate, atInfinity, realPt, pt]
        · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hy_r : (1 - t) * x_A ∈ s.ray := by
            show 0 < s.sign * ((1 - t) * x_A); rw [mul_left_comm]; exact mul_pos (sub_pos.2 ht_lt1) hxA
          set u := q_n.realInv ((1 - t) * x_A)
          have hur : u ∈ s.ray := (hprop.2.2.1 _ hy_r).1
          have hlt_u : |u| < |x_P| := by
            have h1 : |(1 - t) * x_A| < |x_A| := by
              rw [abs_mul, abs_of_pos (sub_pos.2 ht_lt1)]
              exact mul_lt_of_lt_one_left (abs_pos.2 fun h0 => by rw [h0] at hxA; simp [Side.ray] at hxA) (by linarith)
            have := realInv_abs_lt hqn hqn_s hqn_b hqn0 hqn1 hy_r hxA h1
            have e : q_n.realInv x_A = x_P := by rw [← hq_at]; exact hprop.2.2.2 x_P hxP
            rwa [e] at this
          have hux_opp : u - x_P ∈ s.opp.ray := by
            have h1 : 0 < s.sign * u := hur; have h2 : 0 < s.sign * x_P := hxP
            cases s with
            | left => simp [Side.opp, Side.sign, Side.ray] at h1 h2 ⊢; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt_u; linarith
            | right => simp [Side.opp, Side.sign, Side.ray] at h1 h2 ⊢; rw [abs_of_pos h1, abs_of_pos h2] at hlt_u; linarith
          refine ⟨realPt (u - x_P), ⟨u - x_P, hux_opp, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = _
          rw [translate_realPt, show u - x_P + x_P = u by ring, (hprop.1 u hur).2, (hprop.2.2.1 _ hy_r).2,
            translate_neg_realPt]
          try (congr 1; ring)
      · obtain ⟨q, hqM, rfl⟩ := hR
        by_cases hq0 : q = pt 0
        · subst hq0
          refine ⟨realPt (-x_P), ⟨-x_P, by show 0 < s.opp.sign * (-x_P); cases s <;> simp [Side.opp, Side.sign, Side.ray] at hxP ⊢ <;> linarith, rfl⟩, ?_⟩
          change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (-x_P)))) = _
          rw [translate_realPt, neg_add_cancel, show realPt 0 = pt 0 by rfl, hqn0]
        · by_cases hq1 : q = pole
          · subst hq1; exact (hp1 rfl).elim
          · have hq_op : q ∈ M_n.openTrace := by
              rw [trace_eq_ends_union_openTrace M_n, hMnh.1, hMnh.2.1] at hqM
              rcases hqM with (rfl | rfl) | h <;> [exact (hq0 rfl).elim; exact (hq1 rfl).elim; exact h]
            rw [← hbank_n] at hq_op
            obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hq_op
            have hux_opp : u - x_P ∈ s.opp.ray := by
              have h1 : 0 < s.opp.sign * u := hu; have h2 : 0 < s.sign * x_P := hxP
              cases s with
              | left => simp [Side.opp, Side.sign, Side.ray] at h1 h2 ⊢; linarith
              | right => simp [Side.opp, Side.sign, Side.ray] at h1 h2 ⊢; linarith
            refine ⟨realPt (u - x_P), ⟨u - x_P, hux_opp, rfl⟩, ?_⟩
            change translate (-x_A : ℂ) (q_n.chart (translate (x_P : ℂ) (realPt (u - x_P)))) = _
            rw [translate_realPt, show u - x_P + x_P = u by ring]
  have hcal : q_next.calibrated := by
    have hpf := N4_5J.pocket_facts hqn
    refine ⟨⟨hpf.2.2.2.2.comp (continuousOn_id.add continuousOn_const) (fun z hz => show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz), fun z hz => ?_⟩,
      fun x hx => ?_⟩
    · have h1 := hqn.2.2.2.2.2.2.2.2.2.1.2 (z + (x_P : ℂ)) (show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz)
      have hder : deriv (localCoord q_next.chart) z = deriv (localCoord q_n.chart) (z + (x_P : ℂ)) := by
        have heq : EqOn (localCoord q_next.chart) (fun w => localCoord q_n.chart (w + (x_P : ℂ)) - (x_A : ℂ)) H := fun w hw => by
          have hne : q_n.chart (pt (w + (x_P : ℂ))) ≠ pole := fun hp => by
            obtain ⟨u, -, hu⟩ := hqn.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w + (x_P : ℂ), show 0 < (w + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
          change value (translate (-x_A : ℂ) (q_n.chart (pt (w + (x_P : ℂ))))) = _
          rw [← N17_2Chart.pt_value hne]; simp [translate, value, pt, sub_eq_add_neg, atInfinity, localCoord]
        rw [heq.deriv QuantumZipper.isOpen_H hz]
        have hd1 : HasDerivAt (fun w : ℂ => localCoord q_n.chart (w + (x_P : ℂ)) - (x_A : ℂ))
            (deriv (localCoord q_n.chart) (z + (x_P : ℂ)) * 1) z := by
          have hd0 := (hpf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz))).hasDerivAt
          exact (hd0.comp z ((hasDerivAt_id z).add_const (x_P : ℂ))).sub_const (x_A : ℂ)
        exact hd1.deriv.trans (mul_one _)
      rw [hder]; exact h1
    · have hxp : x + x_P ∈ s.ray := by show 0 < s.sign * (x + x_P); rw [mul_add]; exact add_pos hx hxP
      have hcal_n := hqn.2.2.2.2.2.2.2.2.2.2 (x + x_P) (hqn_s ▸ hxp)
      have hconv : Tendsto (fun z : ℂ => z + (x_P : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + x_P : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa [Complex.ofReal_add] using (show Continuous (fun z : ℂ => z + (x_P : ℂ)) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz => show 0 < (z + (x_P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz⟩
      exact hcal_n.comp hconv
  refine ⟨le_rfl, zero_lt_one, le_rfl, hcomp, hsc, hbase.le,
    by
      rw [hbase]
      exact disjoint_left.2 fun p hp hm => by
        obtain ⟨y, hy, rfl⟩ := hp
        exact Set.disjoint_left.1 hMnext_f hm hy,
    by
      show bank q_next.chart s.opp = (M_next.part 0 1).openTrace
      rw [N1_1.part_zero_one]; exact hbank_opp,
    by
      show (M_next.part 0 1).Simple
      rw [N1_1.part_zero_one]; exact hMnext_s, hcal⟩

/-- Every cursor iterated by `Cursor.step k s` from `.const (pt 0)` keeps `past.trace ⊆ closure half`
whenever all intermediate charts map `closure half` continuously into `closure half`. -/
theorem cursor_past_sub_closure_half {k : ℝ} {s : Side} {c₀ : Cursor}
    (hp0 : c₀.past.trace ⊆ closure half)
    (hstep_ok : ∀ m : ℕ,
      let c := (fun c : Cursor => c.step k s)^[m] c₀
      ContinuousOn c.chart (closure half) ∧ MapsTo c.chart (closure half) (closure half) ∧
      (c.done = false → c.past.finish = c.chart (pt 0)) ∧
      (c.done = false → c.w.ready → sampleStage (k, c.w, c.h) ∈ N4_6Gen.Gen)) :
    ∀ n : ℕ, ((fun c : Cursor => c.step k s)^[n] c₀).past.trace ⊆ closure half := by
  intro n; induction n with
  | zero => exact hp0
  | succ n ih =>
    set c := (fun c : Cursor => c.step k s)^[n] c₀
    obtain ⟨hcc, hcm, hcf, hcg⟩ := hstep_ok n
    rw [Function.iterate_succ_apply' _ n _, Cursor.step]
    by_cases hdn : c.done = true
    · rw [if_pos hdn]; exact ih
    · have hdf : c.done = false := Bool.eq_false_iff.2 hdn
      rw [if_neg (by rw [hdf]; decide)]
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hjoin_sub : ∀ d : Curve, d.trace ⊆ closure half → d.start = pt 0 →
          (c.past.join (d.map c.chart)).trace ⊆ closure half := fun d hd hd0 => by
        refine (trace_join_subset (by
          rw [hcf hdf, start_map_of_continuousOn hK hd hcc, hd0])).trans (union_subset ih ?_)
        exact (N4_1.trace_map_compact hK hd hcc).subset.trans (image_subset_iff.2 fun p hp => hcm (hd hp))
      by_cases hrdy : c.w.ready
      · rw [if_pos hrdy]; unfold Cursor.activeStep; dsimp only; split_ifs <;>
          exact hjoin_sub _ (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem (hcg hdf hrdy)))
            (stage_path_start_eq_zero (N4_6Gen.generated_of_mem (hcg hdf hrdy)))
      · rw [if_neg hrdy]; unfold Cursor.connect; dsimp only; split_ifs
        · exact hjoin_sub _ (alongRay_trace_sub_closure_half s) (alongRay_start s)
        · exact hjoin_sub _ (linePiece_trace_sub_closure_half 0 _) ((linePiece_start 0 _).trans (by simp [realPt]))

/-- Every step chart of `ambCursor` is injective on `closure half` (`id`, `translate`, `a.zipChart`). -/
theorem ambCursor_chart_injOn_all {k : ℝ} {p : Profile} {s : Side} {h : HField} (hk : ordinary k)
    (hinv : ∀ n : ℕ, (ambCursor p k s h n).w.ordered ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s h n).w.cum s.opp r) ∧
      ((ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
        let a := sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)
        a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray ∧
          ZipConj.Lands a (ambCursor p k s h n).w)) :
    ∀ n : ℕ, InjOn (ambCursor p k s h n).chart (closure half) := by
  intro n; induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    set c := ambCursor p k s h n
    have hstep_e : ambCursor p k s h (n + 1) = c.step k s := Function.iterate_succ_apply' _ n _
    rw [hstep_e, Cursor.step]
    by_cases hdn : c.done = true
    · rw [if_pos hdn]; exact ih
    · have hdf : c.done = false := Bool.eq_false_iff.2 hdn
      rw [if_neg (by rw [hdf]; decide)]
      by_cases hrdy : c.w.ready
      · rw [if_pos hrdy]; unfold Cursor.activeStep
        by_cases htop : (sampleStage (k, c.w, c.h)).life = ⊤
        · rw [if_pos htop]; exact ih
        · rw [if_neg htop]
          obtain ⟨hga, hsa, hpos, hopp_a, hla⟩ := (hinv n).2.2 hdf hrdy
          have hopp_gt : ∀ r : ℝ, 0 ≤ r → -2 < c.w.cum s.opp r := fun r hr => by
            have := (hinv n).2.1 r hr; unfold avoid at this; linarith [hk.1]
          have hr := (ZipConj.recStage_of_gen hga hsa hpos hopp_a (hinv n).1 hopp_gt hla htop).1
          exact ih.comp hr.injOn hr.toLiveStage.closed.2.1
      · rw [if_neg hrdy]; unfold Cursor.connect
        by_cases hemp : c.w.sites s ∩ s.ray = ∅
        · rw [if_pos hemp]; exact ih
        · rw [if_neg hemp]
          exact ih.comp (N5_2L.translate_injective _).injOn (mapsTo_translate_closure_half _)

/-- At any `NewRecord a s T` (`0 < T ≤ a.life`), immediately on the `s.opp`-side of `0` the
reworded curve lies on the newly created active flank, so `(a.reword w T).cum s.opp 0 = 0`! -/
theorem reword_cum_opp_zero_of_newRecord {w : Word} {s : Side} {a : Stage} {T : ℝ≥0}
    (hw : w.ordered) (hord : (a.reword w T).ordered)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T)
    (hrec : N2_8.NewRecord a s T) :
    (a.reword w T).cum s.opp 0 = 0 := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 hT) hηc
  have hzc := N42_1ClosedChart.zipChart_closed hg hW hW0 hT hTl
  have hext0 : extendFrom H (a.unzip T) (0 : ℂ) = a.η T := by
    have h1 := hzc.2.2.2.2.2 (N6_6.pt_zero_mem_closure_half)
    rw [hzc.2.2.2.1, N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0 : ℂ) ∈ Hbar)] at h1
    exact OnePoint.coe_injective h1.symm
  cases s with
  | left =>
    have he_pos : 0 < InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T := by
      have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc (0 : ℝ) T.coe_nonneg
      refine lt_of_le_of_ne (sub_nonneg.2 (by simpa [Drive.realDriver] using h1)) fun h0 => ?_
      have heq : InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T = a.W T := by linarith
      have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
        rw [← hext0]
        refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => by simp [Hbar]))
        have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Complex.ofReal_zero] at h
        exact h
      have hnonneg : ∀ n : ℕ, 0 ≤ (extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re := fun n => by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc T.coe_nonneg
          (M := 1 / ((n : ℝ) + 1) + a.W T) (by rw [heq]; linarith)
        have hsol := InteractingSLE.WangWu.isForwardSol_of_alive hWc hAlive
        have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
          (show (y : ℂ) ∈ Hbar by simp [Hbar]) hsol
        have hcflow : (InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver y T : ℂ) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
          apply congrArg Complex.ofReal
          unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
          have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
          linarith
        rw [hcflow] at he
        change extendFrom H (a.unzip T) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = (y : ℂ) at he
        rw [he]; simpa using hy.le
      have hge0 : 0 ≤ (a.η T).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hnonneg)
      have hneg : (a.η T).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
      linarith
    change (∑ j : Fin (a.reword w T).right.length, if |(a.reword w T).xR j| ≤ 0 then (a.reword w T).ρR j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonneg (hord.2.2.2 j), N15_1M.xR_rw, hR (Fin.cast N15_1M.length_right_rw j)]
    have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (hw.2.2.2 (Fin.cast N15_1M.length_right_rw j))
    linarith
  | right =>
    have he_pos : 0 < InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T + a.W T := by
      have h1 := InteractingSLE.MartChar.RealFlow.le_rightImg hWc.neg (0 : ℝ) T.coe_nonneg
      refine lt_of_le_of_ne (by
        have hWT : (-a.toDrive.realDriver) T = -a.W T := by simp [Drive.realDriver]
        rw [show (fun r => -a.toDrive.realDriver r) = -a.toDrive.realDriver from rfl]
        linarith [h1, hWT]) fun h0 => ?_
      have heq : InteractingSLE.MartChar.RealFlow.rightImg (-a.toDrive.realDriver) 0 T = -a.W T := by
        rw [show (fun r => -a.toDrive.realDriver r) = -a.toDrive.realDriver from rfl] at h0
        linarith
      have hlim : Tendsto (fun n : ℕ => extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))) atTop (𝓝 (a.η T)) := by
        rw [← hext0]
        refine (hb.continuousOn (0 : ℂ) (by simp [Hbar])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => by simp [Hbar]))
        have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        rw [neg_zero, Complex.ofReal_zero] at h
        exact h
      have hnonpos : ∀ n : ℕ, (extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ))).re ≤ 0 := fun n => by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨y, hy, hAlive, hgImg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc.neg T.coe_nonneg
          (M := 1 / ((n : ℝ) + 1) - a.W T) (by rw [heq]; linarith)
        have hsol := InteractingSLE.WangWu.isForwardSol_neg_of_alive hWc hAlive
        have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0' T.coe_nonneg
          (show -(y : ℂ) ∈ Hbar by simp [Hbar]) hsol
        have hcflow : -(InteractingSLE.MartChar.RealFlow.cflow (fun r => -a.toDrive.realDriver r) y T : ℂ) =
            ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg]; apply congrArg Complex.ofReal
          unfold InteractingSLE.MartChar.RealFlow.gImg at hgImg
          have hWT : (-a.toDrive.realDriver) T = -a.W T := by simp [Drive.realDriver]
          rw [hWT] at hgImg
          rw [show (fun r => -a.toDrive.realDriver r) = -a.toDrive.realDriver from rfl]
          linarith
        rw [hcflow] at he
        change extendFrom H (a.unzip T) (((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) = -(y : ℂ) at he
        rw [he]; simpa using hy.le
      have hle0 : (a.η T).re ≤ 0 := le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hnonpos)
      have hpos : 0 < (a.η T).re := by simpa [Side.ray, Side.sign] using hrec.2.1
      linarith
    change (∑ i : Fin (a.reword w T).left.length, if |(a.reword w T).xL i| ≤ 0 then (a.reword w T).ρL i else 0) = 0
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rw [abs_of_nonpos (hord.2.1 i), N15_1M.xL_rw, hL (Fin.cast N15_1M.length_left_rw i)]
    have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
      (neg_nonneg.2 (hw.2.1 (Fin.cast N15_1M.length_left_rw i)))
    have hmono' : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.realDriver r) 0 T ≤
        InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.realDriver r)
          (-w.xL (Fin.cast N15_1M.length_left_rw i)) T := hmono
    have he' : 0 < InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.realDriver r) 0 T + a.W T := he_pos
    linarith

/-- Exact mark correspondence on `s.ray` after an active step `b.path.map q_n.chart = a.path`. -/
theorem reword_marks_iff_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        ((∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b)) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        ((∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b)))
    (x : ℝ) (hx : x ∈ s.ray) :
    x ∈ (b.reword w_P T_b).marks ↔ q_next.atReal x ∈ (a.reword w_A T_a).marks := by
  have hprop := atReal_realInv_props hqn hqn_s hqn_b hqn0 hqn1
  have hprop' := atReal_realInv_props hqn' hqn'_s hqn'_b hqn'0 hqn'1
  have hqx_r : q_next.atReal x ∈ s.ray := (hprop'.1 x hx).1
  obtain ⟨y_b, hyb_r, hyb_ext, hyb_off, hya_ext, hya_off, huniq_b, huniq_a⟩ := hreal_step x hx
  have hya_r : q_n.atReal y_b ∈ s.ray := (hprop.1 y_b hyb_r).1
  have hreword_iff : ∀ {w : Word} {c : Stage} {T : ℝ≥0} {x' y' : ℝ},
      w.ordered → (c.reword w T).ordered → c.generated → Continuous c.W → c.W 0 = 0 →
      0 < T → (T : ℝ≥0∞) ≤ c.life →
      (∀ i : Fin w.left.length, c.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i) T) →
      (∀ j : Fin w.right.length, c.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg c.toDrive.realDriver (w.xR j) T) →
      x' ∈ s.ray → y' ∈ s.ray → (y' : ℂ) ∉ c.track T →
      (∃ u, QuantumZipper.IsForwardSol c.toDrive.realDriver (y' : ℂ) T u ∧ u T = (x' : ℂ)) →
      (x' ∈ (c.reword w T).marks ↔ y' ∈ w.marks) := fun {w c T x' y'} hw hord' hgc hWc0 hW0c hTc hTcl hLc hRc hx' hy' hy'off ⟨u, hu, huT⟩ => by
    let W := c.toDrive.realDriver
    have hWc : Continuous W := hWc0.comp continuous_real_toNNReal
    have h0 : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0c
    have hWT : W T = c.W T := by simp [W, Drive.realDriver]
    have hx'0 : x' ≠ 0 := fun h => by rw [h] at hx'; simp [Side.ray] at hx'
    have hy'0 : y' ≠ 0 := fun h => by rw [h] at hy'; simp [Side.ray] at hy'
    have hmap : QuantumZipper.fwdMap W T (y' : ℂ) = (x' : ℂ) :=
      (InteractingSLE.fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg, le_rfl⟩).trans huT
    rw [N4_1.reword_boundary_marks]
    unfold Word.marks InteractingSLE.forceJumpSet
    simp only [mem_insert_iff, mem_union, mem_range, hx'0, hy'0, false_or]
    cases s with
    | right =>
      have hxpos : 0 < x' := by simpa [Side.ray, Side.sign] using hx'
      have hypos : W 0 < y' := by rw [h0]; simpa [Side.ray, Side.sign] using hy'
      have halive : InteractingSLE.MartChar.RealFlow.Alive W y' T :=
        (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc hypos).1 ⟨u, hu⟩
      have hx_cflow : x' = InteractingSLE.MartChar.RealFlow.cflow W y' T := by
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc hypos T.coe_nonneg ⟨u, hu⟩
        rw [hmap] at h; simpa using h
      have hg_y : InteractingSLE.MartChar.RealFlow.rightImg W y' T = c.W T + x' := by
        rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg halive,
            InteractingSLE.MartChar.RealFlow.gImg, hWT, hx_cflow]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exfalso
          have hle : (c.reword w T).xL (Fin.cast N15_1M.length_left_rw.symm i) ≤ 0 := hord'.2.1 (Fin.cast N15_1M.length_left_rw.symm i)
          rw [N15_1M.xL_rw] at hle; change c.toDrive.left w i T - c.W T ≤ 0 at hle; linarith
        · right; refine ⟨j, ?_⟩
          have hrj : InteractingSLE.MartChar.RealFlow.rightImg W (w.xR j) T = InteractingSLE.MartChar.RealFlow.rightImg W y' T := by
            rw [hg_y, ← hRc j]; linarith
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hstrict := rightImg_strictMono_of_alive_local hWc T.coe_nonneg halive hlt
            linarith
          · have halive_j := halive.of_le hWc hgt.le T.coe_nonneg
            have hstrict := rightImg_strictMono_of_alive_local hWc T.coe_nonneg halive_j hgt
            linarith
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exfalso; have := hw.2.1 i; linarith [show 0 < y' by simpa [Side.ray, Side.sign] using hy']
        · right; refine ⟨j, ?_⟩
          change c.toDrive.right w j T - c.W T = x'
          rw [hRc j, hj, hg_y]; ring
    | left =>
      have hxneg : x' < 0 := by simpa [Side.ray, Side.sign] using hx'
      have hyneg : y' < W 0 := by rw [h0]; simpa [Side.ray, Side.sign] using hy'
      have hypos : (fun r => -W r) 0 < -y' := by dsimp; linarith
      have halive : InteractingSLE.MartChar.RealFlow.Alive (fun r => -W r) (-y') T :=
        (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hypos).1
          ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u, hu⟩)
      have hx_cflow : x' = -InteractingSLE.MartChar.RealFlow.cflow (fun r => -W r) (-y') T := by
        have h := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc hyneg T.coe_nonneg ⟨u, hu⟩
        rw [hmap] at h; simpa using h
      have hg_y : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-y') T = -c.W T - x' := by
        rw [show (fun r => -W r) = -W from rfl,
            InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg halive,
            InteractingSLE.MartChar.RealFlow.gImg]
        change -W T + InteractingSLE.MartChar.RealFlow.cflow (fun r => -W r) (-y') T = -c.W T - x'
        rw [hWT]; linarith
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · left; refine ⟨i, ?_⟩
          have hri : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-w.xL i) T =
              InteractingSLE.MartChar.RealFlow.rightImg (fun r => -W r) (-y') T := by
            rw [hg_y]; have := hLc i; linarith
          by_contra hne
          rw [show (fun r => -W r) = -W from rfl] at hri
          rcases lt_or_gt_of_ne (show -w.xL i ≠ -y' from fun h => hne (neg_inj.1 h)) with hlt | hgt
          · have hstrict := rightImg_strictMono_of_alive_local hWc.neg T.coe_nonneg halive hlt
            linarith
          · have halive_i := halive.of_le hWc.neg hgt.le T.coe_nonneg
            have hstrict := rightImg_strictMono_of_alive_local hWc.neg T.coe_nonneg halive_i hgt
            linarith
        · exfalso
          have hge : 0 ≤ (c.reword w T).xR (Fin.cast N15_1M.length_right_rw.symm j) := hord'.2.2.2 (Fin.cast N15_1M.length_right_rw.symm j)
          rw [N15_1M.xR_rw] at hge; change 0 ≤ c.toDrive.right w j T - c.W T at hge; linarith
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · left; refine ⟨i, ?_⟩
          change c.toDrive.left w i T - c.W T = x'
          rw [hLc i, hi, hg_y]; ring
        · exfalso; have := hw.2.2.2 j; linarith [show y' < 0 by simpa [Side.ray, Side.sign] using hy']
  have hiff_b : x ∈ (b.reword w_P T_b).marks ↔ y_b ∈ w_P.marks :=
    hreword_iff hordP hordP' hgb hWb hWb0 hTb hTbl hLb hRb hx hyb_r hyb_off ((huniq_b y_b hyb_r hyb_off).2 rfl)
  have hiff_a : q_next.atReal x ∈ (a.reword w_A T_a).marks ↔ q_n.atReal y_b ∈ w_A.marks :=
    hreword_iff hordA hordA' hga hWa hWa0 hTa hTal hLa hRa hqx_r hya_r hya_off ((huniq_a (q_n.atReal y_b) hya_r hya_off).2 rfl)
  rw [hiff_b, hiff_a]; exact hmk y_b hyb_r

/-- Exact cumulative-weight equality on `s.ray` after an active step `b.path.map q_n.chart = a.path`. -/
theorem reword_cum_eq_of_zip_conj {w_A w_P : Word} {s : Side} {a b : Stage} {T_a T_b : ℝ≥0}
    {q_n q_next : Pocket} {M_n M_next : Curve}
    (hordA : w_A.ordered) (hordA' : (a.reword w_A T_a).ordered)
    (hordP : w_P.ordered) (hordP' : (b.reword w_P T_b).ordered)
    (hga : a.generated) (hWa : Continuous a.W) (hWa0 : a.W 0 = 0) (hTa : 0 < T_a) (hTal : (T_a : ℝ≥0∞) ≤ a.life)
    (hLa : ∀ i : Fin w_A.left.length, a.toDrive.left w_A i T_a = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w_A.xL i) T_a)
    (hRa : ∀ j : Fin w_A.right.length, a.toDrive.right w_A j T_a = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w_A.xR j) T_a)
    (hgb : b.generated) (hWb : Continuous b.W) (hWb0 : b.W 0 = 0) (hTb : 0 < T_b) (hTbl : (T_b : ℝ≥0∞) ≤ b.life)
    (hLb : ∀ i : Fin w_P.left.length, b.toDrive.left w_P i T_b = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-w_P.xL i) T_b)
    (hRb : ∀ j : Fin w_P.right.length, b.toDrive.right w_P j T_b = InteractingSLE.MartChar.RealFlow.rightImg b.toDrive.realDriver (w_P.xR j) T_b)
    (hqn : q_n.ofChord M_n) (hqn_s : q_n.side = s) (hqn_b : q_n.base = s.physicalRay) (hqn0 : q_n.chart (pt 0) = pt 0) (hqn1 : q_n.chart pole = pole)
    (hqn' : q_next.ofChord M_next) (hqn'_s : q_next.side = s) (hqn'_b : q_next.base = s.physicalRay) (hqn'0 : q_next.chart (pt 0) = pt 0) (hqn'1 : q_next.chart pole = pole)
    (hmk : ∀ y ∈ s.ray, y ∈ w_P.marks ↔ q_n.atReal y ∈ w_A.marks)
    (hcum : ∀ y ∈ s.ray, w_P.cum s |y| = w_A.cum s |q_n.atReal y|)
    (hreal_step : ∀ x ∈ s.ray, ∃ y_b ∈ s.ray,
      extendFrom H (b.unzip T_b) (x : ℂ) = (y_b : ℂ) ∧ (y_b : ℂ) ∉ b.track T_b ∧
      extendFrom H (a.unzip T_a) ((q_next.atReal x : ℝ) : ℂ) = ((q_n.atReal y_b : ℝ) : ℂ) ∧
      ((q_n.atReal y_b : ℝ) : ℂ) ∉ a.track T_a ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ b.track T_b →
        ((∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) T_b u ∧ u T_b = (x : ℂ)) ↔ y = y_b)) ∧
      (∀ y ∈ s.ray, (y : ℂ) ∉ a.track T_a →
        ((∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) T_a u ∧ u T_a = ((q_next.atReal x : ℝ) : ℂ)) ↔ y = q_n.atReal y_b)))
    (x : ℝ) (hx : x ∈ s.ray) :
    (b.reword w_P T_b).cum s |x| = (a.reword w_A T_a).cum s |q_next.atReal x| := by
  have hprop' := atReal_realInv_props hqn' hqn'_s hqn'_b hqn'0 hqn'1
  -- First prove equality for every unmarked `x' ∈ s.ray` via `reword_readings_of_force_eq`, then extend to ALL `x ∈ s.ray` by right-continuity of `Word.cum`!
  have heq_unmarked : ∀ x' ∈ s.ray, x' ∉ (b.reword w_P T_b).marks →
      (b.reword w_P T_b).cum s |x'| = (a.reword w_A T_a).cum s |q_next.atReal x'| := fun x' hx' hnm' => by
    have hqx'_r : q_next.atReal x' ∈ s.ray := (hprop'.1 x' hx').1
    have hnmA' : q_next.atReal x' ∉ (a.reword w_A T_a).marks := mt (reword_marks_iff_of_zip_conj hordA hordA' hordP hordP'
      hga hWa hWa0 hTa hTal hLa hRa hgb hWb hWb0 hTb hTbl hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
      hmk hreal_step x' hx').2 hnm'
    obtain ⟨y_b, hyb_r, hyb_ext, hyb_off, hya_ext, hya_off, -, -⟩ := hreal_step x' hx'
    rcases reword_readings_of_force_eq hordP hordP' hgb hWb hWb0 hTb hTbl hLb hRb hx' hnm' with ⟨hmb, -⟩ | ⟨-, y1, -, -, hy1e, hcb, -⟩
    · exact (hyb_off (hyb_ext ▸ hmb)).elim
    · rcases reword_readings_of_force_eq hordA hordA' hga hWa hWa0 hTa hTal hLa hRa hqx'_r hnmA' with ⟨hma, -⟩ | ⟨-, y2, -, -, hy2e, hca, -⟩
      · exact (hya_off (hya_ext ▸ hma)).elim
      · have hy1_eq : y1 = y_b := Complex.ofReal_injective (hy1e.symm.trans hyb_ext)
        have hy2_eq : y2 = q_n.atReal y_b := Complex.ofReal_injective (hy2e.symm.trans hya_ext)
        rw [hcb, hca, hy1_eq, hy2_eq, hcum y_b hyb_r]
  -- Pick `x' ∈ s.ray` slightly further out than `x` (`|x| < |x'|`) with NO marks of `b.reword` in `(|x|, |x'|]` (hence NO marks of `a.reword` in `(|q_next.atReal x|, |q_next.atReal x'|]`)!
  have hfin_b : ((b.reword w_P T_b).marks \ {x}).Finite := (N4_1.marks_finite _).subset diff_subset
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.isOpen_iff.1 hfin_b.isClosed.isOpen_compl x (by simp)
  set x' := x + s.sign * (δ / 2)
  have hx'_r : x' ∈ s.ray := by show 0 < s.sign * (x + s.sign * (δ / 2)); rw [mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul]; exact add_pos hx (half_pos hδ)
  have hlt_x : |x| < |x'| := by
    have h1 : 0 < s.sign * x := hx; have h2 : 0 < s.sign * x' := hx'_r
    cases s with
    | left => simp [Side.sign] at h1 h2; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; dsimp [x']; simp [Side.sign]; linarith
    | right => simp [Side.sign] at h1 h2; rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign]; linarith
  have hnm_seg : ∀ u ∈ s.ray, |x| < |u| → |u| ≤ |x'| → u ∉ (b.reword w_P T_b).marks := fun u hu h1 h2 hm => by
    have hd : dist u x < δ := by
      rw [Real.dist_eq]
      have hs1 : 0 < s.sign * x := hx; have hs2 : 0 < s.sign * u := hu; have hs3 : 0 < s.sign * x' := hx'_r
      cases s with
      | left => simp [Side.sign] at hs1 hs2 hs3; rw [abs_of_neg (by linarith)] at h1 h2; rw [abs_of_neg (by linarith)] at h1; rw [abs_of_neg (by linarith)] at h2
                dsimp [x'] at h2; simp [Side.sign] at h2; rw [abs_of_neg (by linarith)]; linarith
      | right => simp [Side.sign] at hs1 hs2 hs3; rw [abs_of_pos hs1, abs_of_pos hs2] at h1; rw [abs_of_pos hs2, abs_of_pos hs3] at h2
                 dsimp [x'] at h2; simp [Side.sign] at h2; rw [abs_of_pos (by linarith)]; linarith
    exact hδ_b hd ⟨hm, fun hux => by rw [hux] at h1; exact lt_irrefl _ h1⟩
  have hc_b : (b.reword w_P T_b).cum s |x| = (b.reword w_P T_b).cum s |x'| := by
    refine cum_const_of_noMarks_Ioc hordP' s (abs_nonneg x) hlt_x.le fun y hy1 hy2 hm =>
      hnm_seg (s.sign * y) (by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact lt_of_le_of_lt (abs_nonneg x) hy1)
        (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hy1)])
        (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg x) hy1)]) hm
  have hc_a : (a.reword w_A T_a).cum s |q_next.atReal x| = (a.reword w_A T_a).cum s |q_next.atReal x'| := by
    have hlt_q : |q_next.atReal x| < |q_next.atReal x'| := atReal_abs_lt hqn' hqn'_s hqn'_b hqn'0 hqn'1 hx hx'_r hlt_x
    refine cum_const_of_noMarks_Ioc hordA' s (abs_nonneg _) hlt_q.le fun y hy1 hy2 hm => ?_
    have hyr : s.sign * y ∈ s.ray := by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact lt_of_le_of_lt (abs_nonneg _) hy1
    set u := q_next.realInv (s.sign * y)
    have hur : u ∈ s.ray := (hprop'.2.2.1 _ hyr).1
    have hqu : q_next.atReal u = s.sign * y := (hprop'.2.2.1 _ hyr).2
    have hu_gt : |x| < |u| := by
      have := realInv_abs_lt hqn' hqn'_s hqn'_b hqn'0 hqn'1 (hprop'.1 x hx).1 hyr (by rwa [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hy1)])
      rwa [hprop'.2.2.2 x hx] at this
    have hu_le : |u| ≤ |x'| := by
      by_contra hgt; push_neg at hgt
      have := atReal_abs_lt hqn' hqn'_s hqn'_b hqn'0 hqn'1 hx'_r hur hgt
      rw [hqu, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hy1)] at this; linarith
    exact hnm_seg u hur hu_gt hu_le ((reword_marks_iff_of_zip_conj hordA hordA' hordP hordP'
      hga hWa hWa0 hTa hTal hLa hRa hgb hWb hWb0 hTb hTbl hLb hRb hqn hqn_s hqn_b hqn0 hqn1 hqn' hqn'_s hqn'_b hqn'0 hqn'1
      hmk hreal_step u hur).2 (hqu.symm ▸ hm))
  rw [hc_b, hc_a]
  exact heq_unmarked x' hx'_r (hnm_seg x' hx'_r hlt_x le_rfl)

end IGBlueprint.Lib.N7_4
