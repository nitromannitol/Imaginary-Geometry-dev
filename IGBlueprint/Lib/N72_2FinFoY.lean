import IGBlueprint.Lib.N72_2FinFoX
import IGBlueprint.Lib.N72_2FinFoT

/-!
# Node 72.2, FollowStep: the frames

`frm_good`: the frame of a wide opening which belongs to the profile satisfies `Frame.Good`. `tie_wp`: the polygonal windows give such openings.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

variable {p : ConeProfile} {e : ℝ} {o : Wop}

theorem circ_total (p : ConeProfile) : p.circular.total = p.c := by
  have h : ∀ a : CircleWord, a.total = (a.data.map fun d => d.2.1).sum := fun a =>
    Fin.sum_univ_fun_getElem a.data fun d => d.2.1
  rw [← marked_total p, h, h]
  simp [markedWord]

/-- **The frame of an opening.** -/
def frm (p : ConeProfile) (e : ℝ) {o : Wop} (g : Geo o) : Frame where
  e := e
  O := pt '' Ow o
  overlap := ovw o
  chart := chS o
  θ := thw o
  word := o.word
  field := XF g p.K (-p.b) p.C

theorem tie_legal (hp : p.good) (hc : -2 < p.c) (T : Tie p e o) : o.word.legal :=
  word_legal T.geo.z_pos T.geo.marks (by rw [T.word]; exact marked_legal hp hc)

theorem tie_follow (hp : p.good) (hc : -2 < p.c) (T : Tie p e o) :
    ((markedLaw p).map fun x => (frm p e T.geo).field x.2) ≪ o.word.field p.K ∧
    ∀ᵐ x ∂markedLaw p, Reg o x.1 ∧ ∀ t ≤ o.time x.1, ∃ τ ∈ Icc (0 : ℝ) 1,
      x.1.arc t = (((frm p e T.geo).path p.K x.2).part 0 τ).map (chS o) := by
  have h := follow_wide (q := p.K) (b := -p.b) (C := p.C) (by linarith [hp.1]) T.geo (by rw [T.word]; exact marked_legal hp hc)
    (tie_legal hp hc T)
  rw [T.word] at h
  exact h

/-- **The frame is good.** -/
theorem frm_good (hp : p.good) (hc : -2 < p.c) (T : Tie p e o) : (frm p e T.geo).Good p := by
  have g := T.geo
  have hz := g.z_pos
  have hw : o.a.w = 0 := by rw [T.word]; rfl
  have hord : o.a.ordered := g.ordered
  constructor
  · exact T.mem
  · exact T.mark
  · exact chS_chart hz hw T.pole
  · exact chS_cont hz
  · exact chS_inj hz
  · exact OnePoint.isOpenMap_coe _ (isOpen_Ow g)
  · rintro ⟨v, hv, h⟩
    exact zero_notMem g (by rw [← OnePoint.coe_injective h]; exact hv)
  · exact on_sphere g
  · show points (ovw o) ⊆ points dWin
    rw [points_ovw g, N36_2Fin.Rad.points_dWin]; exact inter_subset_left
  · exact win_bij g
  · exact win_hol g
  · exact win_start g hw
  · exact tie_legal hp hc T
  · intro s y hy a ha hya
    have hya' : o.f y = cis a := OnePoint.coe_injective hya
    have hi : (∃ i, o.a.gap i = a) ↔ circleMark p a := by rw [T.word]; exact gap_iff ha
    cases s
    · have hy' : y < 0 := by
        have : 0 < Side.left.sign * y := hy
        simp [Side.sign] at this; linarith
      obtain ⟨-, h1, h2⟩ := side_left hz g.marks hord hw hy' ha hya'
      refine ⟨h1.trans hi, fun hm => ?_⟩
      show o.word.cum .left |y| = p.c - p.clockwiseSum a
      rw [h2, T.word]; exact sum_ge hp ha hm
    · have hy' : 0 < y := by
        have : 0 < Side.right.sign * y := hy
        simp [Side.sign] at this; linarith
      obtain ⟨-, h1, h2⟩ := side_right hz g.marks hord hw hy' ha hya'
      refine ⟨h1.trans hi, fun hm => ?_⟩
      show o.word.cum .right |y| = p.clockwiseSum a
      rw [h2, T.word]; exact sum_le hp hm
  · obtain ⟨ω, h1, h2, h3, h4⟩ := win_read g hw (q := p.K) (b := -p.b) (C := p.C) (tie_const hp T)
    refine ⟨ω, h1, h2, h3, fun h => (h4 h).trans ?_⟩
    have hs : o.a.strength p.K = p.circular.strength p.K := by
      unfold CircleWord.strength
      rw [circ_total, T.word, marked_total]
    rw [hs]
    show _ = restrictField (ovw o) h + regular (ovw o) _
    congr 2
    funext v
    ring
  · exact ((measurable_XF g _ _ _).comp measurable_snd).aemeasurable
  · exact (tie_follow hp hc T).1

/-! ### The polygonal windows of a pole -/

/-- The pole in the half-plane for the angle `e`. -/
def ze (e : ℝ) : ℂ := -cis (-(e / 2))

theorem ze_im (he : e ∈ Ioo 0 (2 * Real.pi)) : 0 < (ze e).im := by
  unfold ze cis
  rw [Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [he.1]) (by linarith [he.2])

theorem ze_pole (e : ℝ) (l : List ℂ) (M c : ℝ) : (wp (markedWord p) (ze e) l M c).poleImage = cis e := by
  have h1 : star (cis (-(e / 2))) = cis (e / 2) := by
    unfold cis
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  show cis 0 * star (ze e) / ze e = cis e
  unfold ze
  rw [star_neg, h1, show cis 0 = 1 by simp [cis], one_mul, neg_div_neg_eq]
  unfold cis
  rw [← Complex.exp_sub]
  congr 1
  push_cast; ring

/-- **The windows of the profile.** -/
theorem tie_wp (hp : p.good) (he : e ∈ Ioo 0 (2 * Real.pi)) (hm : ¬circleMark p e) {l : List ℂ} {M c : ℝ} (h : Pw (ze e) l M c) :
    Tie p e (wp (markedWord p) (ze e) l M c) := by
  refine ⟨geo_wp h (marked_ordered hp) fun i => ?_, rfl, he, (ze_pole e l M c).symm, hm⟩
  rw [ze_pole]
  exact tie_marks hp he hm i

end IGBlueprint.Lib.N72_2Fin.Fo
