import IGBlueprint.Lib.N79_1FedSnfNea
import IGBlueprint.Lib.N79_1FedSnfRdr
import IGBlueprint.Lib.N79_1FedZst

/-!
# Second line of node 79.1: the data at the start

`start_fit`: as in `N79_1FedZst`; the first cap reads its point 0 to the force `I.force`, and there the data are `-λ(1 + left)` and `λ(1 + right)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N79_1FedCon (stepsOf stepsOf_valid steps_word ready_flat)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {r₁ δ : ℝ} {r : Radial} {Υ : ℂ → ℂ}

/-- The data at the start. -/
structure FitZ (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (r : Radial) (o : Opening) (Υ : ℂ → ℂ) (δ : ℝ) (c ε : ℚ) : Prop where
  cht : IsChS p I r 0 o Υ (0 : ℝ) δ
  ok : OkS p I r₁ c ε I.force
  cov : ∀ ζ : ℂ, ‖ζ + (c : ℝ)‖ < 2 * (ε : ℝ) → ζ ∈ Υ '' ball ((0 : ℝ) : ℂ) δ
  zero : Υ ((0 : ℝ) : ℂ) = ((-I.force : ℝ) : ℂ)
  word : ∀ x : ℝ, |x| < δ → x ≠ 0 → x ∉ o.word.marks ∧ o.word.heights p.q x = if x < 0 then (-(lam p.q * (1 + p.left))) else (lam p.q * (1 + p.right))
  edge : ∀ x ∉ (stp p I c ε).changes, (x < -I.force → (stp p I c ε).value x = -(lam p.q * (1 + p.left))) ∧
    (-I.force < x → (stp p I c ε).value x = lam p.q * (1 + p.right))

theorem start_fit (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hr : Rs p I r) (hv : o.valid)
    (ha : o.a = r.atCut (foreWord p I) 0) (hr₁ : 0 < r₁) (hc : IsChS p I r 0 o Υ (0 : ℝ) δ) :
    ∃ (δ' : ℝ) (c ε : ℚ), FitZ p I r₁ r o Υ δ' c ε := by
  obtain ⟨α, hαc, hanti, hper, hdr, hfo, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hA := hr.gen
  have hR := hv.2.1
  rw [cut_word] at ha
  have haw : o.a.w = r.W 0 := by rw [ha]
  have hw0 : r.W 0 = refForce I := hr.zero
  have hgap := gap_mem' hI hs ht
  have hg1 := hgap.1
  have hg2 := hgap.2
  have hδ := hc.cht.pos
  -- the value of the chart
  have hzero : Υ ((0 : ℝ) : ℂ) = ((-I.force : ℝ) : ℂ) := by
    have h1 := cht_valS hI ht hA hv hc hα (x := 0) (by simpa using hδ)
    rw [Complex.ofReal_zero, capT_zero hv, haw, N23_1.radialCoverInv_zero hA.cont (hA.gen0 0) (by simp), hw0, hfo] at h1
    have h2 : I.force = -(Υ 0).re := hanti.injective (by exact_mod_cast h1)
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re, Complex.ofReal_zero]; linarith
    · rw [Complex.ofReal_im]; exact hc.cht.real 0 (by simpa using hδ)
  -- the word
  set β : ℝ → ℝ := fun x => (o.lift x).im with hβ
  have hβ0 : β 0 = refForce I := by
    have h1 := capT_zero hv
    have h2 := capT_real hv (x := 0) (by simpa using mul_pos three_pos hR)
    rw [Complex.ofReal_zero, h1, haw, hw0] at h2
    have h3 : refForce I = (o.lift 0).im := by exact_mod_cast h2
    show (o.lift ((0 : ℝ) : ℂ)).im = _
    rw [Complex.ofReal_zero, h3]
  have hβc : ContinuousAt β 0 := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift ((0 : ℝ) : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [Complex.ofReal_zero]; exact mem_ball_self (by linarith)))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, |x| < 3 * o.R ∧ (x ≠ 0 → x ∉ o.word.marks) ∧ β x < (refRay I).w I.time ∧ (refRay I).w I.time - 2 * π < β x := by
    refine ((continuous_abs.continuousAt).eventually_lt_const (by rw [abs_zero]; linarith)).and
      ((off_marks_zero _).and ((hβc.eventually_lt_const ?_).and (hβc.eventually_const_lt ?_))) <;> rw [hβ0] <;> linarith [hgap.1, hgap.2]
  obtain ⟨δ₁, d1, d2⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨hP, hS⟩ := three_marks ha
  have hword : ∀ x : ℝ, |x| < δ₁ → x ≠ 0 → x ∉ o.word.marks ∧ o.word.heights p.q x = if x < 0 then -(lam p.q * (1 + p.left)) else lam p.q * (1 + p.right) := fun x hx hx0 => by
    obtain ⟨e1, e2, e3, e4⟩ := d2 (y := x) (by rw [Real.dist_eq, sub_zero]; exact hx)
    have e3' : (o.lift x).im < (refRay I).w I.time := e3
    have e4' : (refRay I).w I.time - 2 * π < (o.lift x).im := e4
    refine ⟨e2 hx0, ?_⟩
    obtain ⟨c1, c2⟩ := cap_sum (q := p.q) hv e1 (e2 hx0)
    obtain ⟨-, s1, s2⟩ := cap_side hR hv.2.2.1 e1
    rw [haw, hw0] at c1 c2 s1 s2
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_left h, (c1 h).2, hS fun g ρ => if (o.lift x).im - refForce I + 2 * π < g then ρ else 0, hw0, hr.m0, hr.m1, hr.m2]
      have := s1 h
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
    · rw [ite_eq_right (not_lt.2 h.le), (c2 h).2, hS fun g ρ => if g < (o.lift x).im - refForce I then ρ else 0, hw0, hr.m0, hr.m1, hr.m2]
      have := s2 h
      rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  -- the edge
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 ((hαc.continuousAt (x := I.force)).eventually
    (Ioo_mem_nhds (a := (refRay I).w I.time - 2 * π) (b := (refRay I).w I.time) (by rw [← hfo]; linarith [hgap.2]) (by rw [← hfo]; linarith [hgap.1])))
  have hD := edge_two (I := I) (p := p) hp hs hanti hper
  rw [← hfo, hdr] at hD
  set δ' := min δ₁ δ with hδ'
  have hδ0 : 0 < δ' := lt_min d1 hδ
  have hc' : IsChS p I r 0 o Υ (0 : ℝ) δ' := hc.shrink hδ0 (by rw [sub_self, abs_zero, zero_add]; exact min_le_right _ _)
  have hop : IsOpen (Υ '' ball ((0 : ℝ) : ℂ) δ') := N24_3Fin.isOpen_image isOpen_ball hc'.cht.diff hc'.cht.inj
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 hop _ (mem_image_of_mem Υ (mem_ball_self hδ0))
  have hmod : 0 < min π I.modulus := lt_min Real.pi_pos hI.2.2.2.1
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (min (ρ / 4) (η / 4)) (min r₁ (min π I.modulus / 2)) from
    lt_min (lt_min (by linarith) (by linarith)) (lt_min hr₁ (by linarith)))
  have e3 : (ε : ℝ) < ρ / 4 := e2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e4 : (ε : ℝ) < η / 4 := e2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e5 : (ε : ℝ) < r₁ := e2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : (ε : ℝ) < min π I.modulus / 2 := e2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, f1, f2⟩ := exists_rat_btwn (show I.force - ε < I.force by linarith)
  have hval : ∀ x ∉ (stp p I c ε).changes, (x < -I.force → (stp p I c ε).value x = -(lam p.q * (1 + p.left))) ∧
      (-I.force < x → (stp p I c ε).value x = lam p.q * (1 + p.right)) := fun x hx => by
    rw [stp_value p I c ε hx]
    set y := max ((c:ℝ) - 2 * ε) (min (c + 2 * ε) (-x)) with hy
    have g1 : y ∈ Icc ((c:ℝ) - 2 * ε) (c + 2 * ε) := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have g2 := hη' (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [g1.1, g1.2])
    refine ⟨fun h => (hD y).2.1 ⟨g2.1, ?_⟩, fun h => (hD y).1 ⟨?_, g2.2⟩⟩
    · rw [hfo]; refine hanti ?_
      exact (lt_min (by linarith) (by linarith)).trans_le (le_max_right _ _)
    · rw [hfo]; refine hanti ?_
      exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))
  -- the word at the driver
  have hbv := (stp_valid p I c ε)
  have hsv := stepsOf_valid p.q o.word
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, |x| < δ₁ := (continuous_abs.continuousAt).eventually_lt_const (by rw [abs_zero]; exact d1)
  have l1 : N5_2Fin.limL (stepsOf p.q o.word).value 0 = -(lam p.q * (1 + p.left)) := by
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((N5_2Fin.eventually_limL hsv 0).and ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    have h4 : x < 0 := h3.2
    rw [← h2]; exact (hword x h3.1 h4.ne).2.trans (ite_eq_left h4)
  have l2 : N5_2Fin.limR (stepsOf p.q o.word).value 0 = lam p.q * (1 + p.right) := by
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((N5_2Fin.eventually_limR hsv 0).and ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    have h4 : 0 < x := h3.2
    rw [← h2]; exact (hword x h3.1 h4.ne').2.trans (ite_eq_right (not_lt.2 h4.le))
  have l3 : N5_2Fin.limL (stp p I c ε).value (-I.force) = -(lam p.q * (1 + p.left)) := by
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((N5_2Fin.eventually_limL hbv (-I.force)).and self_mem_nhdsWithin).exists
    rw [← h2]; exact (hval x h1).1 h3
  have l4 : N5_2Fin.limR (stp p I c ε).value (-I.force) = lam p.q * (1 + p.right) := by
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((N5_2Fin.eventually_limR hbv (-I.force)).and self_mem_nhdsWithin).exists
    rw [← h2]; exact (hval x h1).2 h3
  refine ⟨δ', c, ε, hc', ⟨by exact_mod_cast e1, by linarith, e5, by rw [abs_lt]; constructor <;> linarith, ?_⟩, fun ζ hζ => hρ' ?_, hzero,
    fun x hx => hword x (hx.trans_le (min_le_left _ _)), hval⟩
  · exact ready_flat hp.1.1 hsv hbv (l1.trans l3.symm) (l2.trans l4.symm) (steps_word hp.1 (N24_1.opening_word_legal hv)).1
  · rw [mem_ball, dist_eq_norm, hzero, show ζ - ((-I.force : ℝ) : ℂ) = (ζ + (c : ℝ)) - (((c : ℝ) - I.force : ℝ) : ℂ) by push_cast; ring]
    have h1 := norm_sub_le (ζ + ((c : ℝ) : ℂ)) ((((c : ℝ) - I.force : ℝ) : ℂ))
    have h2 : ‖(((c : ℝ) - I.force : ℝ) : ℂ)‖ < ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    linarith

end IGBlueprint.Lib.N79_1FedSnf
