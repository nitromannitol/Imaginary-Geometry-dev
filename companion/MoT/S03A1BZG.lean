import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S03A1BZF
import MoT.S03A1AP
import MoT.S03F1
import MoT.S03A1BZD

/-!
# A1b, part ZG: the fields of the text

The covariances of the zero boundary field, the mixed field and the pinned free fields are in the class: `-log|z-w| + g` in the interior,
`-log|z-w| - log|z-w̄| + g` at the edge, `g` locally Lipschitz, at the edge up to the edge.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1 MoT.S03F2 MoT.S03A1A

/-! ## Locally Lipschitz functions -/

variable {A : Set ℂ} {f g : ℂ → ℂ → ℝ}

theorem LipOn2.add (hf : LipOn2 f A) (hg : LipOn2 g A) : LipOn2 (fun z w => f z w + g z w) A := fun K hK hKc => by
  obtain ⟨L, h1⟩ := hf K hK hKc
  obtain ⟨M, h2⟩ := hg K hK hKc
  refine ⟨L + M, fun z hz z' hz' w hw w' hw' => ?_⟩
  have a := abs_le.1 (h1 z hz z' hz' w hw w' hw'); have b := abs_le.1 (h2 z hz z' hz' w hw w' hw')
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem LipOn2.mul (hf : LipOn2 f A) (c : ℝ) : LipOn2 (fun z w => c * f z w) A := fun K hK hKc => by
  obtain ⟨L, h1⟩ := hf K hK hKc
  refine ⟨|c| * L, fun z hz z' hz' w hw w' hw' => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 z hz z' hz' w hw w' hw') (abs_nonneg c)

theorem lip_const (c : ℝ) : LipOn2 (fun _ _ => c) A := fun _ _ _ => ⟨0, by simp⟩

theorem lip_log {F : ℂ × ℂ → ℂ} (hF : ContDiff ℝ 1 F) (h : ∀ z ∈ A, ∀ w ∈ A, F (z, w) ≠ 0) : LipOn2 (fun z w => Real.log ‖F (z, w)‖) A := by
  intro K hK hKc
  have h1 : LocallyLipschitzOn (K ×ˢ K) fun p => Real.log ‖F p‖ := by
    intro p hp
    have h0 : F p ≠ 0 := h p.1 (hK hp.1) p.2 (hK hp.2)
    obtain ⟨C, t, ht, hC⟩ := ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) ((hF.contDiffAt.norm ℝ h0).log (norm_ne_zero_iff.2 h0))
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := h1.exists_lipschitzOnWith_of_compact (hKc.prod hKc)
  refine ⟨C, fun z hz z' hz' w hw w' hw' => ?_⟩
  have h2 := hC.dist_le_mul (z, w) ⟨hz, hw⟩ (z', w') ⟨hz', hw'⟩
  rw [Real.dist_eq, Prod.dist_eq] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) C.2) <;> rw [dist_eq_norm]
  · linarith [norm_nonneg (w - w')]
  · linarith [norm_nonneg (z - z')]

theorem posLog_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.posLog a - Real.posLog b| ≤ |a - b| := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → Real.posLog y - Real.posLog x ≤ y - x := fun x y hx hy h => by
    rw [Real.posLog_eq_log_max_one hx, Real.posLog_eq_log_max_one hy]
    have h1 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max 1 y := le_max_left _ _
    have h3 : max 1 y - max 1 x ≤ y - x := by
      rcases le_total 1 x with q | q
      · rw [max_eq_right q, max_eq_right (q.trans h)]
      · rw [max_eq_left q]
        rcases le_total 1 y with q' | q'
        · rw [max_eq_right q']; linarith
        · rw [max_eq_left q']; linarith
    have h4 : max 1 x ≤ max 1 y := max_le_max le_rfl h
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by linarith)]
    exact (div_le_self (by linarith) h1).trans h3
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (Real.posLog_le_posLog (by linarith) h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key a b ha hb h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.posLog_le_posLog (by linarith) h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a hb ha h

theorem lip_posLog : LipOn2 (fun z w => Real.posLog ‖z‖ + Real.posLog ‖w‖) A := fun _ _ _ => by
  refine ⟨1, fun z _ z' _ w _ w' _ => ?_⟩
  have h : ∀ x y : ℂ, |Real.posLog ‖x‖ - Real.posLog ‖y‖| ≤ ‖x - y‖ := fun x y =>
    (posLog_lip (norm_nonneg _) (norm_nonneg _)).trans (abs_norm_sub_norm_le _ _)
  have a := abs_le.1 (h z z'); have b := abs_le.1 (h w w')
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem cd_star : ContDiff ℝ 1 fun w : ℂ => star w := Complex.conjCLE.contDiff

theorem lip_zbg {z₀ : ℂ} {r : ℝ} (hA : ∀ z ∈ A, ‖z - z₀‖ < r) : LipOn2 (zbg z₀ r) A := by
  have h := (lip_log (A := A) (F := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - z₀) * star (p.2 - z₀))
    (contDiff_const.sub ((contDiff_fst.sub contDiff_const).mul (cd_star.comp (contDiff_snd.sub contDiff_const))))
    fun z hz w hw => ball_ne (hA z hz) (hA w hw)).mul (-1)
  have h2 := h.add (lip_const (Real.log r))
  have e : zbg z₀ r = fun z w => -1 * Real.log ‖(r : ℂ) ^ 2 - (z - z₀) * star (w - z₀)‖ + Real.log r := by
    funext z w; unfold zbg; ring
  rw [e]; exact h2

theorem lip_zbg_star {x r : ℝ} (hA : ∀ z ∈ A, ‖z - x‖ < r) : LipOn2 (fun z w => zbg x r z (star w)) A := by
  have h := (lip_log (A := A) (F := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - x) * star (star p.2 - x))
    (contDiff_const.sub ((contDiff_fst.sub contDiff_const).mul (cd_star.comp ((cd_star.comp contDiff_snd).sub contDiff_const))))
    fun z hz w hw => ball_ne (hA z hz) (by rw [norm_star_sub_real]; exact hA w hw)).mul (-1)
  have h2 := h.add (lip_const (Real.log r))
  have e : (fun z w : ℂ => zbg x r z (star w)) = fun z w : ℂ => -1 * Real.log ‖(r : ℂ) ^ 2 - (z - x) * star (star w - x)‖ + Real.log r := by
    funext z w; unfold zbg; ring
  rw [e]; exact h2

theorem lip_refl (hA : ∀ z ∈ A, 0 < z.im) : LipOn2 (fun z w => -1 * Real.log ‖z - star w‖) A :=
  (lip_log (A := A) (F := fun p : ℂ × ℂ => p.1 - star p.2) (contDiff_fst.sub (cd_star.comp contDiff_snd)) fun z hz w hw h => by
    have h1 := congrArg Complex.im h
    have h2 : (z - star w).im = z.im + w.im := by
      rw [Complex.sub_im, show (star w).im = -w.im from Complex.conj_im w]; ring
    beta_reduce at h1
    rw [h2, Complex.zero_im] at h1
    linarith [hA z hz, hA w hw]).mul (-1)

/-! ## The kernels -/

/-- The function `g` of the mixed field. -/
def gMix (x r : ℝ) (z w : ℂ) : ℝ := -1 * zbg x r z w + -1 * zbg x r z (star w)

theorem mix_edge (x r : ℝ) : (fun z w => zbK x r z w + zbK x r z (star w)) = edgeKer (gMix x r) := by
  funext z w; rw [zbK_eq, zbK_eq]; unfold edgeKer kerH gMix; ring

theorem mix_bulk (x r : ℝ) : (fun z w => zbK x r z w + zbK x r z (star w)) = bulkKer fun z w => -1 * Real.log ‖z - star w‖ + gMix x r z w := by
  funext z w; rw [zbK_eq, zbK_eq]; unfold bulkKer gMix; ring

theorem lip_gMix {x r : ℝ} (hA : ∀ z ∈ A, ‖z - x‖ < r) : LipOn2 (gMix x r) A := ((lip_zbg hA).mul (-1)).add ((lip_zbg_star hA).mul (-1))

theorem flat_cell (x r : ℝ) : FlatEdge (Cell.half x r).dom (Ioo (x - r) (x + r)) := by
  refine ⟨isOpen_Ioo, fun t ht => ⟨r - |t - x|, ?_, ?_⟩⟩
  · have : |t - x| < r := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  · ext z
    rw [mem_inter_iff, mem_inter_iff, S03A1A.mem_half]
    refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
    have h1 := mem_ball_iff_norm.1 h.1
    have h2 : ‖(t : ℂ) - x‖ = |t - x| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z - x‖ = ‖(z - t) + ((t : ℂ) - x)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < r := by rw [h2]; linarith

theorem near_line {x r : ℝ} : ∀ z ∈ onLine (Ioo (x - r) (x + r)), ‖z - x‖ < r := by
  rintro z ⟨t, ht, rfl⟩
  show ‖(t : ℂ) - x‖ < r
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem shift_back {U : Window} (h : Fld U) (c : ℝ) : shift (shift h (-c)) c = h := by
  ext φ; rw [shift_eval, shift_eval]; ring

/-- **The fields of the text, area**: `fields_area`. -/
theorem fields_area_aux {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ (z : ℂ) (r : ℝ) (Z : Ω → Fld (S03F2.ballWin z r)), LQGMetric.IsZeroBoundaryGFF (S03F2.ballWin z r) Z P →
      ∀ᵐ ω ∂P, AreaEvent γ (Z ω)) ∧
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (h : Ω → Fld U), Flat U K → IsFree U K P h → ∀ᵐ ω ∂P, AreaEvent γ (h ω)) ∧
    ∀ (x r : ℝ) (Y : Ω → Fld (Cell.half x r).dom), IsMixed x r P Y → ∀ᵐ ω ∂P, AreaEvent γ (Y ω) := by
  obtain ⟨β, -, H⟩ := area_ker hγ
  refine ⟨fun z r Z hZ => ?_, fun U K h hK hh => ?_, fun x r Y hY => ?_⟩
  · have hG := zb_gauss hZ
    have e : zbK z r = bulkKer fun z' w => -1 * zbg z r z' w := by
      funext z' w; rw [zbK_eq]; unfold bulkKer; ring
    rw [e] at hG
    exact (H Ω _ P _ _ Z ((lip_zbg fun w hw => mem_ballWin.1 hw).mul (-1)) hG).1
  · cases hK with
    | plane =>
      obtain ⟨-, X, -, hG⟩ := free_pin .plane circ_pin.1 hh
      have e : pinKer kerC circ = bulkKer fun z w => Real.posLog ‖z‖ + Real.posLog ‖w‖ := by
        funext z w; rw [circ_pin.2]; unfold bulkKer kerC; ring
      rw [e] at hG
      filter_upwards [(H Ω _ P _ _ _ lip_posLog hG).1] with ω hω
      have := shift_area hω (X ω)
      rwa [shift_back] at this
    | half =>
      obtain ⟨-, X, -, hG⟩ := free_pin .half semi_pin.1 hh
      have e : pinKer kerH semi = bulkKer fun z w => -1 * Real.log ‖z - star w‖ + 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) := by
        funext z w; rw [semi_pin.2]; unfold bulkKer kerH; ring
      rw [e] at hG
      filter_upwards [(H Ω _ P _ _ _ ((lip_refl fun z hz => hz).add (lip_posLog.mul 2)) hG).1] with ω hω
      have := shift_area hω (X ω)
      rwa [shift_back] at this
  · have hG := mixed_gauss hY
    rw [mix_bulk] at hG
    exact (H Ω _ P _ _ Y ((lip_refl fun z hz => (S03A1A.mem_half.1 hz).2).add (lip_gMix fun z hz => (S03A1A.mem_half.1 hz).1)) hG).1

theorem even_restrict {U V W : Window} (hU : MapsTo star (points U) (points U)) (hV : V ≤ U) (hW : W ≤ V) (h : Fld U) :
    restrictField W (evenFld V h) = evenFld W h := by
  ext φ
  rw [restrict_eval hW, evenFld_eval hU hV, evenFld_eval hU (hW.trans hV)]
  congr 1
  ext z
  show (√2)⁻¹ * (asTest U (asTest V φ) z + asTest U (fun z => asTest V φ (star z)) z) = (√2)⁻¹ * (asTest U φ z + asTest U (fun z => φ (star z)) z)
  rw [asTest_apply hV, exists_flip hU hV, asTest_apply hW, asTest_apply hW, asTest_apply (hW.trans hV), exists_flip hU (hW.trans hV)]

/-- **The fields of the text, length**: `fields_edge`. -/
theorem fields_edge_aux {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ h : Ω → HField, IsFree hWin kerH P h → ∀ᵐ ω ∂P, EdgeEvent γ univ (h ω)) ∧
    (∀ (x r : ℝ) (Y : Ω → Fld (Cell.half x r).dom), IsMixed x r P Y →
      (∀ᵐ ω ∂P, EdgeEvent γ (Ioo (x - r) (x + r)) (Y ω)) ∧ ∃ β > 0, EdgeConv γ β P (Ioo (x - r) (x + r)) Y) ∧
    ∀ (x r : ℝ), 0 < r → ∀ Z : Ω → Fld (ballW x r), GFF P Z (fun _ => 0) →
      ∀ᵐ ω ∂P, edgeLen γ (Ioo (x - r) (x + r)) (evenFld (halfBallW x r) (Z ω)) =
        lengthLimit γ (Ioo (x - r) (x + r)) (evenFld (ballW x r) (Z ω)) := by
  obtain ⟨β, hβ, H⟩ := length_ker hγ
  refine ⟨fun h hh => ?_, fun x r Y hY => ?_, fun x r _ Z hZ => ?_⟩
  · obtain ⟨-, X, -, hG⟩ := free_pin .half semi_pin.1 hh
    have e : pinKer kerH semi = edgeKer fun z w => 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) := by
      funext z w; rw [semi_pin.2]; rfl
    rw [e] at hG
    have hJ : FlatEdge hWin univ := ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩
    filter_upwards [(H Ω _ P _ _ _ _ hJ (lip_posLog.mul 2) hG).1] with ω hω
    have := shift_edge hω (X ω)
    rwa [shift_back] at this
  · have hG := mixed_gauss hY
    rw [mix_edge] at hG
    have h1 := H Ω _ P _ _ _ Y (flat_cell x r) (lip_gMix fun z hz => hz.elim (fun hz => (S03A1A.mem_half.1 hz).1) (near_line z)) hG
    exact ⟨h1.1, β, hβ, h1.2⟩
  · have hz : LQGMetric.IsZeroBoundaryGFF (ballW x r) Z P := by
      have := Lib.N25_2.gff_iff (P := P) (h := Z) (m := fun _ => (0 : ℝ)) locallyIntegrableOn_zero
      simp only [Lib.N25_2.regular_zero, sub_zero] at this
      exact (this.1 hZ).2.2
    have hU : MapsTo star (points (ballW x r)) (points (ballW x r)) := fun z hz => by
      have h1 : ‖z - x‖ < r := mem_ball_iff_norm.1 hz
      exact mem_ball_iff_norm.2 (by rwa [norm_star_sub_real])
    have hG := IsGauss.even hU le_rfl (split_zb x r).ker (zbK_star x r) (zb_gauss hz)
    rw [mix_edge] at hG
    have hle : halfBallW x r ≤ ballW x r := inf_le_left
    have h1 := length_circle_aux hγ (U := halfBallW x r) (V := ballW x r) (J := Ioo (x - r) (x + r)) hle (flat_cell x r)
      (fun z hz => mem_ball_iff_norm.2 (near_line z hz)) (lip_gMix fun z hz => mem_ball_iff_norm.1 hz) hG
    filter_upwards [h1] with ω hω
    rw [even_restrict hU le_rfl hle] at hω
    exact (Lib.N76_1Fin.dyadicMeasure_eq isOpen_Ioo hω).symm

end MoT.S03A1B
