import IGBlueprint.Lib.N72_8FinTlgCon
import IGBlueprint.Lib.N72_8FinTcsBnk
import IGBlueprint.Lib.N72_7FinFplTip

/-!
# Node 72.8, `RestStep`: the word of the restart

`Cut`: a sample and an inner time `s` with the tip in the half-plane. `Cut.slit`: the chart of the past is a slit chart. `Cut.word_up`: at the points of the line which the
chart sends into the half-plane there is no mark, and the height is the one of the flank. `Cut.word_free`: at the points sent to the line off the past the word is the old one.
`hgt_const`: the heights are constant on an interval without marks. `above`: at a visit of the line the height is above the threshold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Trs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (Drv mem_locs atSide_pushed)
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N27_4Fin (Plate zipMap zipArg zip_plate pt_zip trace_eta zip_tame)
open IGBlueprint.Lib.N59_1Fin (Slit real_mem)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_8Fin.Tlg (Smp)
open QuantumZipper (Hbar)

/-- A sample and an inner time with the tip in the half-plane. -/
structure Cut (w : Word) (X : Stage) (s : ℝ≥0) : Prop where
  reg : Reg w X
  ord : w.ordered
  pos : 0 < s
  lt : (s : ℝ≥0∞) < X.life
  up : X.η s ∈ H

namespace Cut

variable {k : ℝ} {w : Word} {X : Stage} {s : ℝ≥0} (C : Cut w X s)
include C

theorem geo : Geo (X.zipChart s) (X.segment s) := C.reg.geo C.pos C.lt.le
theorem plate : Plate (zipMap X s) (zipArg X s) := zip_plate C.reg C.pos C.lt.le
theorem pt_zip' {z : ℂ} (hz : z ∈ Hbar) : pt (zipMap X s z) = X.zipChart s (pt z) := pt_zip C.geo hz
theorem tip : zipMap X s 0 = X.η s := Rid.zip_tip C.reg C.pos C.lt.le

/-- The chart of the past is a slit chart. -/
theorem slit : Slit 0 (X.η '' Icc 0 s) (X.η s) (zipMap X s) (zipArg X s) := by
  have h1 : N59_1Fin.Chart 0 (X.zipChart s) (X.segment s) (zipMap X s) (zipArg X s) (X.η '' Icc 0 s) :=
    { geo := C.geo
      eq := fun z hz => by
        rw [C.pt_zip' hz]
        generalize X.zipChart s (pt z) = p
        induction p using OnePoint.rec with
        | infty => rfl
        | coe y => show _ = pt (y + ((0 : ℝ) : ℂ)); rw [Complex.ofReal_zero, add_zero]; rfl
      plate := C.plate
      tame := fun e => zip_tame C.reg C.pos C.lt.le e
      same := fun z => by rw [Complex.ofReal_zero, sub_zero, trace_eta C.reg C.pos] }
  have h2 := h1.slit
  rwa [C.tip] at h2

theorem opening : openingWord (X.reword w s) = Word.adjacent 0 0 := by
  obtain ⟨a, ha, -, haη, -, -, har⟩ := C.reg.exists_fine C.pos C.lt.le
  have h1 : 0 < (a.η s).im := by rw [haη s le_rfl]; exact C.up
  unfold openingWord
  rw [← har, N77_3Fin.Sup.tip_cum ha h1, N77_3Fin.Sup.tip_cum ha h1]

/-- **The word at the sides of the past.** -/
theorem word_up {x : ℝ} (hx : x ≠ 0) (hG : zipMap X s x ∈ H) :
    x ∉ (X.reword w s).marks ∧ (X.reword w s).heights k x = if x < 0 then -lam k else lam k := by
  obtain ⟨W, -, hd, -, -, h3, h4, h5⟩ := C.reg.alive C.pos C.lt.le
  obtain ⟨e, he⟩ := N42_1Fin.exists_side hx
  have hm : x ∉ (X.reword w s).marks := fun hm => by
    obtain ⟨m, h6, h7⟩ := mark_side (h5 C.ord) he hm
    have h8 := Rid.mark_real C.reg C.pos C.lt (s := e) (y := x) ⟨m.2, by rw [← h7]; exact h6⟩
    exact (show 0 < (zipMap X s x).im from hG).ne' h8
  refine ⟨hm, ?_⟩
  have hm' : ∀ m ∈ (X.reword w s).atSide e, m.1 ≠ x := fun m h6 h7 => hm <| by
    rw [N7_1H.mem_marks]
    cases e
    · exact Or.inr (Or.inl ⟨m, h6, h7⟩)
    · exact Or.inr (Or.inr ⟨m, h6, h7⟩)
  have h6 : (X.reword w s).heights k x = e.sign * lam k := by
    rw [N7_3Fin.heights_side e _ he hm']
    have h7 : (((X.reword w s).atSide e).map fun m => if e.sign * m.1 ≤ e.sign * x then m.2 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨m, hm1, rfl⟩ := List.mem_map.1 hy
      refine ite_eq_right fun hle => ?_
      have hlt : e.sign * m.1 < e.sign * x := lt_of_le_of_ne hle fun h => hm' m hm1 (mul_left_cancel₀ (N7_3Fin.sign_ne e) h)
      rw [h4, atSide_pushed] at hm1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm1
      obtain ⟨z, -, h8, h9⟩ := hd.surj (ordered_side C.ord hp) hlt
      have h10 := h3 z h8
      rw [h9, show realPt x = pt (x : ℂ) from rfl, ← C.pt_zip' (real_mem x)] at h10
      have h11 : zipMap X s x = (z : ℂ) := OnePoint.coe_injective h10
      have h12 : 0 < (zipMap X s x).im := hG
      rw [h11, Complex.ofReal_im] at h12
      exact absurd h12 (lt_irrefl _)
    rw [h7, add_zero, mul_one]
  rw [h6]
  have he' : 0 < e.sign * x := he
  cases e <;> simp only [Side.sign] at he' ⊢
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith)]; ring

/-- **The word at the free points of the line.** -/
theorem word_free {x z : ℝ} (hx : x ≠ 0) (hG : zipMap X s x = z) (hn : (z : ℂ) ∉ X.η '' Icc 0 s) (hz : z ∉ w.marks) :
    (∃ e : Side, x ∈ e.ray ∧ z ∈ e.ray) ∧ x ∉ (X.reword w s).marks ∧ (X.reword w s).heights k x = w.heights k z := by
  obtain ⟨W, -, hd, h1, -, -, h4, h5⟩ := C.reg.alive C.pos C.lt.le
  obtain ⟨e, he⟩ := N42_1Fin.exists_side hx
  have hG' : X.zipChart s (realPt x) = realPt z := by
    show X.zipChart s (pt x) = pt z
    rw [← C.pt_zip' (real_mem x), hG]
  have hn' : realPt z ∉ (X.segment s).trace := fun h => hn ((trace_eta C.reg C.pos).1 h)
  obtain ⟨hze, ha, hi⟩ : z ∈ e.ray ∧ N6_4Fin.Al W s z ∧ N6_4Fin.img W s z = x := by
    rcases h1 e x he with h6 | ⟨y, hy, h6, h7, h8⟩
    · exact absurd (hG' ▸ h6) hn'
    · obtain rfl : y = z := N7_3Fin.realPt_inj (h6.symm.trans hG')
      exact ⟨hy, h7, h8⟩
  have hz' : ∀ m ∈ w.atSide e, m.1 ≠ z := fun m h6 h7 => hz <| by
    rw [N7_1H.mem_marks]
    cases e
    · exact Or.inr (Or.inl ⟨m, h6, h7⟩)
    · exact Or.inr (Or.inr ⟨m, h6, h7⟩)
  have hloc : ∀ m ∈ w.atSide e, N7_3Fin.loc e W s m.1 ≠ x := fun m hm h6 => hz' m hm (eq_of_loc hd hze ha (h6.trans hi.symm))
  have hm : x ∉ (X.reword w s).marks := fun hm => by
    obtain ⟨m, h6, h7⟩ := mark_side (h5 C.ord) he hm
    rw [h4, atSide_pushed] at h6
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h6
    exact hloc p hp h7
  refine ⟨⟨e, he, hze⟩, hm, ?_⟩
  have h6 : ∀ m ∈ (N7_3Fin.pushed w W s).atSide e, m.1 ≠ x := fun m h7 h8 => by
    rw [atSide_pushed] at h7
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h7
    exact hloc p hp h8
  rw [h4, N7_3Fin.heights_side e _ he h6, N7_3Fin.heights_side e _ hze hz', atSide_pushed, List.map_map]
  congr 3
  refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
  show e.sign * N7_3Fin.loc e W s m.1 ≤ e.sign * x ↔ _
  rw [← hi, hd.order hze ha (hz' m hm)]
  exact ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 fun h => hz' m hm (mul_left_cancel₀ (N7_3Fin.sign_ne e) h)⟩

end Cut

/-- **The heights are constant on an interval without marks.** -/
theorem hgt_const {k : ℝ} {w : Word} {a b : ℝ} (h : ∀ x ∈ Ioo a b, x ∉ w.marks) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : w.heights k x = w.heights k y := by
  have hl : IsLocallyConstant fun z : Ioo a b => w.heights k z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.eventually (heights_near k w (h z z.2))
  have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **The height at a visit is above the threshold.** -/
theorem above {k : ℝ} {C : Set Sample} {w : Word} {X : Stage} {g : HField} (hk : flowing k) (hX : Smp C k w X g) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) < X.life)
    {x₀ ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < |x₀|) (he : X.η T = x₀) (hm : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), x ∉ w.marks) :
    (x₀ < 0 → w.heights k x₀ < lam k) ∧ (0 < x₀ → -lam k < w.heights k x₀) := by
  have reg := hX.base.reg
  have hm0 : x₀ ∈ Ioo (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff_ball.1 (reg.cont.continuousAt.eventually (isOpen_ball.mem_nhds (show X.η T ∈ ball (x₀ : ℂ) ρ by rw [he]; exact mem_ball_self hρ)))
  obtain ⟨r₀, h2, h3⟩ : ∃ r₀ < T, ∀ q ∈ Icc r₀ T, X.η q ∈ ball (x₀ : ℂ) ρ := by
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt (show (0 : ℝ) < T from h0) (show (T : ℝ) - d < T by linarith))
    have hb0 : 0 < b := (le_max_left _ _).trans_lt hb1
    refine ⟨b.toNNReal, (Real.toNNReal_lt_iff_lt_coe hb0.le).2 hb2, fun q hq => h1 q ?_⟩
    have h4 : b ≤ q := (Real.toNNReal_le_iff_le_coe).1 hq.1
    have h5 : (q : ℝ) ≤ T := hq.2
    rw [mem_ball, NNReal.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 ((T : ℝ) - d)]
  obtain ⟨r, u, i1, i2, i3, i4, i5⟩ := Tlg.exists_landing hX h2 hT (by rw [he, Complex.ofReal_im])
  have j1 : X.η r = ((X.η r).re : ℂ) := Complex.ext (by simp) (by simp [i4])
  have j2 := h3 r ⟨(i1.trans i2).le, i3⟩
  set y := (X.η r).re with hy
  rw [j1, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at j2
  have hyI : y ∈ Ioo (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  have hrl : (r : ℝ≥0∞) < X.life := (ENNReal.coe_le_coe.2 i3).trans_lt hT
  have key : ∀ e : Side, y ∈ e.ray → e.sign * (w.heights k x₀) > -lam k := fun e hye => by
    have hl : X.landingEnd w e (w.cum e |y|) r := ⟨hrl, N59_1Fin.new_record reg hrl.le hye j1, hm _ hyI, rfl, u, i2, i5⟩
    obtain ⟨-, -, h4, -⟩ := hX.base.land e _ r hl
    have h5 := (N72_7Fin.Fpl.ready_tip reg hX.base.ready.1 (bot_le.trans_lt i2) hrl.le hye j1).1 h4
    rw [hgt_const hm hm0 hyI, heights_cum hX.base.ready.1 hye (hm _ hyI)]
    have h6 := N7_3Fin.sign_sq e
    have h7 := lam_pos hk.1
    have h8 : e.sign * (e.sign * lam k * (1 + w.cum e |y|)) = lam k * (1 + w.cum e |y|) := by linear_combination (lam k * (1 + w.cum e |y|)) * h6
    rw [h8]; nlinarith
  constructor
  · intro h0
    rw [abs_of_neg h0] at hr
    have h6 := key .left (by show 0 < (-1 : ℝ) * y; linarith [hyI.2])
    simp only [Side.sign] at h6; linarith
  · intro h0
    rw [abs_of_pos h0] at hr
    have h6 := key .right (by show 0 < (1 : ℝ) * y; linarith [hyI.1])
    simp only [Side.sign] at h6; linarith

end IGBlueprint.Lib.N72_8Fin.Trs
