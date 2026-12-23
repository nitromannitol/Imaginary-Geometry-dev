import IGBlueprint.Lib.N72_7FinAcvFld

/-!
# Node 72.7, `WinStep`: the map of one window is measurable in the word and the field together

`mpF`: on the words with `Far` the strength is constant, so the cut function of the window does not depend on the word, and the added function is explicit in the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb mE)
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N24_1Fin hiding Geo cH XF

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} {l : List ℂ} {M c : ℝ}

/-- The added function. -/
def tmF (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c w₀ : ℝ) (w : ℂ) : ℝ :=
  ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).f w - 2 * p.circular.strength p.K * (poleLog (conj (ze e)) w).im -
    chi p.K * (w₀ + π / 2 - 2 * (poleLog (conj (ze e)) w).im) + p.circular.strength p.K * w₀ -
    (p.C + π / √p.K - (2 + p.c) / (2 * √p.K) * (w₀ + e + 2 * (1 - ze e / conj (ze e)).arg) + p.circular.strength p.K * w₀ - chi p.K * (w₀ + π / 2))

/-- The map of the window. -/
def mpF (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (q : CircleWord × DiskField) : HField :=
  pullAdd hWin (opb q.1 e).f (tmF p e l M c q.1.w) q.2

theorem tmF_cont (he : e ∈ Ioo 0 (2 * π)) (w₀ : ℝ) : ContinuousOn (tmF p e l M c w₀) (points hWin) := by
  have hz : 0 < (ze e).im := ze_im he
  have hpl : ContinuousOn (fun w => (poleLog (conj (ze e)) w).im) (points hWin) := fun w hw => by
    have h2 : ContinuousAt (poleLog (conj (ze e))) w := by
      unfold poleLog
      exact (continuousAt_const.sub (continuousAt_id.div_const _)).clog (slit_conj (a := ze e) hz (le_of_lt (show 0 < w.im from hw)))
    exact (Complex.continuous_im.continuousAt.comp h2).continuousWithinAt
  have hF : Continuous ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).f := ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).smooth.continuous
  exact (((hF.continuousOn.sub (continuousOn_const.mul hpl)).sub (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hpl)))).add continuousOn_const).sub continuousOn_const

theorem tmF_meas (w : ℂ) : Measurable fun b : CircleWord => tmF p e l M c b.w w := by
  have mw : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  unfold tmF
  generalize ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).f w = A
  generalize (poleLog (conj (ze e)) w).im = B
  generalize (1 - ze e / conj (ze e)).arg = E
  fun_prop

theorem of_meas (z : ℂ) : Measurable fun b : CircleWord => (opb b e).f z := by
  have mw : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have mc : Measurable cis := Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const _)
  show Measurable fun b : CircleWord => cis b.w * star (ze e) / ze e * (z - ze e) / (z - star (ze e))
  exact ((((mc.comp mw).mul_const _).div_const _).mul_const _).div_const _

theorem mpF_meas (he : e ∈ Ioo 0 (2 * π)) : Measurable (mpF p e l M c) := by
  have hb : ∀ b : CircleWord, SupercriticalConformalCovariance.IsConformalBijection (opb b e).f hWin dWin := fun b => fbij (ze_im he)
  have h1 := N21_2Fin.measurable_pullAdd_chartFamily (U := dWin) (V := hWin) (fun b : CircleWord => (opb b e).f) (fun b => tmF p e l M c b.w)
    (fun b => (hb b).1) (fun b => (hb b).2.injOn) (fun b => (hb b).2.mapsTo) (fun z _ => of_meas z) (fun b => tmF_cont he b.w) fun z _ => tmF_meas z
  have h2 : Measurable fun q : CircleWord × Fld dWin => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  have h3 := h1.comp h2
  exact h3

/-- **The map is the field of the window.** -/
theorem mpF_eq (h0 : 0 < ρ) (h : Far p y ρ e b) (g : Geo (wn b e l M c)) (x : DiskField) : mpF p e l M c (b, x) = XF g p.K (-p.b) p.C x := by
  rw [XF_pull]
  refine N14_1.pullAdd_congrOn (fun z _ => rfl) (fun w hw => ?_) x
  have hwi : 0 < w.im := hw
  have e3 : (wn b e l M c).a.strength p.K = p.circular.strength p.K := strength_eq h.wd.tot p.K
  have e4 : (wn b e l M c).word.mean p.K w = lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w := word_mean_eq (gb g) p.K hwi
  have ep : (wn b e l M c).pivot = e := by
    obtain ⟨a1, a2⟩ := pivot_spec (wn b e l M c).toOpening g.z_pos
    have a3 : cis (b.w + (wn b e l M c).pivot) = cis (b.w + e) := by
      rw [← pole_opb b e, ← show th0 (wn b e l M c).toOpening = b.w + (wn b e l M c).pivot from rfl]; exact a2
    have h2 := h.ioo h0
    have := cis_inj a3 (abs_lt.2 ⟨by linarith [a1.1, h2.2], by linarith [a1.2, h2.1]⟩)
    linarith
  have eo : ∀ i, b.offset i = 0 := fun i => by
    unfold CircleWord.offset; rw [h.wd.trn i]; simp
  have ec : calC (wn b e l M c).toOpening p.K p.C 0 = p.C + π / √p.K - (2 + p.c) / (2 * √p.K) * (b.w + e + 2 * (1 - ze e / conj (ze e)).arg) +
      p.circular.strength p.K * b.w - chi p.K * (b.w + π / 2) := by
    have e5 : th0 (wn b e l M c).toOpening = b.w + e := by rw [th0, ep]; rfl
    have e6 : ∑ i, b.ρ i * b.offset i = 0 := Finset.sum_eq_zero fun i _ => by rw [eo i, mul_zero]
    have e7 : ∑ i, b.ρ i = p.c := h.wd.tot
    unfold calC
    rw [e5, e3]
    show p.C + (π + (∑ i, b.ρ i * b.offset i) / 2) / √p.K - (2 + ∑ i, b.ρ i) / _ * _ + _ - _ + _ = _
    rw [e6, e7]
    simp only [zero_div, add_zero, mul_zero]
    rfl
  show tmF p e l M c b.w w = _
  rw [cH, e4, harm_full g.z_pos g.ordered g.marks p.K p.C hwi, ec, e3]
  have e8 : (cF g p.K (-p.b)).f w = ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).f w := by
    unfold cF; rw [e3]; rfl
  rw [e8]
  unfold tmF
  show _ = lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w + _ - (lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w + _ * (poleLog (conj (ze e)) w).im +
    chi p.K * (b.w + π / 2 - 2 * (poleLog (conj (ze e)) w).im) - _ * b.w + _)
  ring

end IGBlueprint.Lib.N72_7Fin.Acn
