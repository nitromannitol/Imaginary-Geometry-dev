import IGBlueprint.Lib.N46_2FinLocA
import IGBlueprint.Lib.N29_12FinShift
import IGBlueprint.Lib.N29_12FinOne

/-!
# Node 46.2: a period of the field turns the sheet of a continuation

`beg_of_cont`: a continuation begins with the ordinary ray. `cont_deck`: a continuation for `h`, moved by `m` decks, is a
continuation for `h` plus `m` periods. This is an identity of the frozen readings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

theorem beg_of_cont (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hw : Complex.exp u₀ = w)
    (hU : w ∈ points U) {a : OffRay} (ha : a.continuation p u₀ v h) : Beg hk hG F φ w h u₀ a.u := by
  subst hw
  have hr := reg_of_cont (hk := hk) (hG := hG) hv hh ha
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel hU (c := u₀) rfl
  obtain ⟨s, hs, h1⟩ := ha.2.1 d hd hin l hl0 hl hlog
  obtain ⟨L, g, hL, hg, hf, hwin, hlogs, hread⟩ := reading (hk := hk) (hG := hG) hv hh hd hl0 hl
  obtain ⟨T, H⟩ := hread 0 hin
  have hwc : Complex.exp u₀ ∈ points d.collar := inside_sub_collar d hd.1 (subset_closure hin)
  have hR : Ridge (ln F φ (Complex.exp u₀) g) (Complex.exp u₀) := (hg.rd 0).ridge
  have he : arc (ini (Complex.exp u₀) (ln F φ (Complex.exp u₀) g) T) 0 1 =
      arc (fun r => Complex.exp (a.u r)) 0 s := H.read.symm.trans h1.symm
  obtain ⟨σ, h2, -, hσ⟩ := fol_of_arcs zero_lt_one hs (ini_continuous hR T).continuousOn
    (fun q hq => ini_arc hR hq.1) hr.pos_cont.continuousOn (fun q hq => (hr.fl q hq.1).locArc) he
  refine ⟨L, g, T, hL, hg, hf, by rw [hwin]; exact hwc, (hlogs hwc).symm.trans hlog, 1, one_pos, σ, h2, hσ⟩

/-! ### Decks -/

theorem deck_add' (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by
  simp only [deck]; push_cast; ring

theorem exp_deck (m : ℤ) (z : ℂ) : Complex.exp (deck m z) = Complex.exp z := N29_1.exp_deck m z

/-- The sheet moved by decks. -/
def lift (m : ℤ) (l : Sheet) : Sheet := ⟨l.z, fun z => deck m (l.log z)⟩

theorem lift_over {l : Sheet} {O : Window} (hl : l.over O) (m : ℤ) : (lift m l).over O :=
  ⟨hl.1.add_const _, fun w hw => (exp_deck m _).trans (hl.2 w hw)⟩

theorem lift_lift (m n : ℤ) (l : Sheet) : lift m (lift n l) = lift (m + n) l := by
  unfold lift; simp only [deck_add']

theorem lift_zero (l : Sheet) : lift 0 l = l := by
  unfold lift; simp [deck]

theorem r_eq (p : Seed) : p.r = fullTurn * (p.A + p.σ) := by
  unfold Seed.A fullTurn; field_simp; ring

/-- The field on the sheet, after a period. -/
theorem field_lift {l : Sheet} {O : Window} (hO : O ≤ U) (hl : l.over O) (m : ℤ) :
    (lift m l).field O p (shift h (m * p.r)) = shift (l.field O p h) (m * (fullTurn * p.σ)) := by
  have hc : ContinuousOn (l.insertion p) (points O) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl.1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl.1.continuousOn))
  have hc' : ContinuousOn ((lift m l).insertion p) (points O) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (lift_over hl m).1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (lift_over hl m).1.continuousOn))
  have e : ∀ z, (lift m l).insertion p z = l.insertion p z + -(p.A * (fullTurn * m)) := fun z => by
    show -p.A * (deck m (l.log z)).im - p.b * (deck m (l.log z)).re = -p.A * (l.log z).im - p.b * (l.log z).re + _
    simp [deck, Complex.mul_im, Complex.mul_re]; ring
  have hi : LocallyIntegrableOn (l.insertion p) (points O) := hc.locallyIntegrableOn O.isOpen.measurableSet
  have hi' : LocallyIntegrableOn ((lift m l).insertion p) (points O) :=
    hc'.locallyIntegrableOn O.isOpen.measurableSet
  have e2 : regular O ((lift m l).insertion p) = shift (regular O (l.insertion p)) (-(p.A * (fullTurn * m))) := by
    refine N25_2.fld_ext fun ξ => ?_
    rw [N25_2Pin.shift_apply, N25_2.regular_apply hi, N25_2.regular_apply hi', mass, ← integral_const_mul,
      ← integral_add (N25_2.integrable_mul_test hc ξ)
        ((ξ.continuous.integrable_of_hasCompactSupport ξ.hasCompactSupport).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [e]; ring)
  unfold Sheet.field
  rw [e2, N29_12Fin.restrict_shift hO]
  refine N25_2.fld_ext fun ξ => ?_
  show shift (restrictField O h) (m * p.r) ξ + shift (regular O (l.insertion p)) _ ξ = _
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply, r_eq p]
  show _ = restrictField O h ξ + regular O (l.insertion p) ξ + _
  ring

theorem read_lift (hk : flowing p.q) {d : TravelDisk} (hO : d.collar ≤ U) {l : Sheet} (hl : l.over d.collar)
    (m : ℤ) (w : ℂ) : d.read p w v (lift m l) (shift h (m * p.r)) = d.read p w v l h := by
  unfold TravelDisk.read
  dsimp only
  rw [field_lift hO hl, move_shift around_maps]
  congr 2
  rw [N25_2Pin.reduce_eq_iff]
  refine ⟨-m, ?_⟩
  rw [N25_2Pin.shift_shift]
  have : (Seed.flow p.q 0 0).r = fullTurn * p.σ := sd_r hk
  rw [this]
  conv_lhs => rw [← N25_2Pin.shift_zero (moveField _ _ _ _)]
  congr 1; push_cast; ring

theorem passage_eq {a b : OffRay} (hab : a.pos = b.pos) : a.passage = b.passage := by
  unfold OffRay.passage; rw [hab]

theorem translated_pos (a : OffRay) (m : ℤ) : (a.translated m).pos = a.pos := funext fun _ => exp_deck m _

/-- **A period of the field turns the sheet.** -/
theorem cont_deck (hk : flowing p.q) {a : OffRay} (ha : a.continuation p u₀ v h) (m : ℤ) :
    (a.translated m).continuation p (deck m u₀) v (shift h (m * p.r)) := by
  have hpos := translated_pos a m
  have hpas := passage_eq hpos
  have hcol : ∀ d : TravelDisk, d.allowed U → d.collar ≤ U := fun d hd x hx => by
    refine (hd.2.2.2 (subset_closure ?_)).1
    have h4 : x ∈ points (ballWin d.z (2 * d.r)) := hx
    show x ∈ points (ballWin d.z (3 * d.r))
    rw [points_ball] at h4 ⊢
    exact Metric.ball_subset_ball (by linarith [hd.1]) h4
  have hpc : ∀ s r, (a.translated m).piece s r = a.piece s r := fun s r => by unfold OffRay.piece; rw [hpas]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := ha
  refine ⟨⟨?_, fun t ht => congrArg (deck m) (h2 t ht), by rw [hpos]; exact h3, by rw [hpas]; exact h4,
    by rw [hpos]; exact h5⟩, ?_, ?_⟩
  · show Continuous fun t => a.u t + _
    exact h1.add continuous_const
  · intro d hd hin l hl0 hl hlog
    rw [exp_deck] at hin hlog
    obtain ⟨t, ht, h8⟩ := h6 d hd hin (lift (-m) l) hl0 (lift_over hl _) (by
      show deck (-m) (l.log _) = _
      rw [hlog, deck_add', neg_add_cancel]; simp [deck])
    refine ⟨t, ht, ?_⟩
    have h9 := read_lift (h := h) (v := v) hk (hcol d hd) (lift_over hl (-m)) m (Complex.exp u₀)
    rw [lift_lift, add_neg_cancel, lift_zero] at h9
    show (a.translated m).piece 0 t = _
    rw [hpc, exp_deck, h9]; exact h8
  · intro t ht
    obtain ⟨d, l, z, hd, hz, hzd, hl0, hl, s, r, i, j, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h7 t ht
    refine ⟨d, lift m l, z, hd, hz, hzd, hl0, lift_over hl m, s, r, i, j, h8, h9, h10, fun q hq => ?_, h12, h13, h14, ?_⟩
    · rw [hpos]; exact ⟨(h11 q hq).1, congrArg (deck m) (h11 q hq).2⟩
    · rw [hpc, read_lift hk (hcol d hd) hl]; exact h15

end IGBlueprint.Lib.N46_2Fin
