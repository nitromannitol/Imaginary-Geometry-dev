import IGBlueprint.Lib.N72_8FinDrcFib
import IGBlueprint.Lib.N72_8FinWryLif
import IGBlueprint.Lib.N24_3FinStrip

/-!
# Node 72.8, `PastChart`: inverse charts of a measurable family of charts

`exists_inv`: `f y` is a family of charts of the ball `B`, measurable in `y`, conformal for `y ∈ G`. There are countably many discs and inverse charts `F n y`, measurable in `y`, defined for `y` in a
measurable set `E n`, such that each point of the ball is in the image of one of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin)
open IGBlueprint.Lib.N72_8Fin.Dry
open IGBlueprint.Lib.N72_8Fin.Wry (lift_meas argOf_turn argOf_arg argOf_eq)

/-- A chart of a disc has a lift of the argument of its derivative. -/
theorem exists_lift {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F uC) (hi : InjOn F uC) : ∃ A : ℂ → ℝ, Lift uC F A := by
  obtain ⟨g, g1, g2⟩ := N24_3Fin.log_on_convex (O := uC) isOpen_ball (convex_ball _ _) ⟨_, mem_ball_self (by norm_num)⟩ (hd.deriv isOpen_ball) fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  refine ⟨fun z => (g z).im, Complex.continuous_im.comp_continuousOn g1.continuousOn, fun z hz => ?_⟩
  rw [← g2 z hz]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- Rational discs of the sheets with a margin. -/
abbrev Ix := (Fin 2 × ℤ) × (ℚ × ℚ) × ℚ × ℕ

def Ix.ctr (i : Ix) : ℂ := ((i.2.1.1 : ℝ) : ℂ) + ((i.2.1.2 : ℝ) : ℂ) * Complex.I
def Ix.dsc (i : Ix) : Dsc := (i.1, i.ctr, ((i.2.2.1 : ℚ) : ℝ))

/-- The disc of twice the radius is in the window of the sheet. -/
def Ix.good (i : Ix) : Prop := 0 < ((i.2.2.1 : ℚ) : ℝ) ∧ closedBall i.ctr (2 * ((i.2.2.1 : ℚ) : ℝ)) ⊆ points (sheetWin i.1.1)

theorem Ix.good.ok {i : Ix} (h : i.good) : i.dsc.ok := ⟨h.1, (closedBall_subset_closedBall (by have := h.1; show ((i.2.2.1 : ℚ) : ℝ) ≤ _; linarith)).trans h.2⟩

theorem exists_ctr (q : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ a : ℚ × ℚ, dist q (((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I) < δ := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show q.re - δ/2 < q.re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show q.im - δ/2 < q.im by linarith)
  refine ⟨(a, b), ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have e1 : (q - (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)).re = q.re - a := by simp
  have e2 : (q - (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)).im = q.im - b := by simp
  show |(q - (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)).re| + |(q - (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I)).im| < δ
  rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

/-- A small good disc about a point of the punctured plane. -/
theorem exists_ix {q : ℂ} (hq : q ≠ 0) {O : Set ℂ} (hO : IsOpen O) (hqO : q ∈ O) (m : ℕ) :
    ∃ i : Ix, i.good ∧ i.2.2.2 = m ∧ q ∈ ball i.dsc.2.1 i.dsc.2.2 ∧ closedBall i.ctr (2 * ((i.2.2.1 : ℚ) : ℝ)) ⊆ O := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, q ∈ points (sheetWin b) := by
    by_cases h : q ∈ Complex.slitPlane
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      show -q ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      rw [Complex.neg_re]
      refine neg_pos.2 (lt_of_le_of_ne h.1 fun h0 => hq (Complex.ext h0 h.2))
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hO.inter (sheetWin b).isOpen) q ⟨hqO, hb⟩
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 3 by linarith)
  obtain ⟨a, ha⟩ := exists_ctr q e1
  have h2 : closedBall (((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I) (2 * (ε : ℝ)) ⊆ O ∩ points (sheetWin b) := fun z hz => h1 (by
    have := dist_triangle_right z q (((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I)
    exact mem_ball.2 (by linarith [mem_closedBall.1 hz]))
  exact ⟨((b, 0), a, ε, m), ⟨e1, h2.trans inter_subset_right⟩, rfl, ha, h2.trans inter_subset_left⟩

theorem uC_to {i : Ix} (h : i.good) {w : ℂ} (hw : w ∈ uC) : i.dsc.to w ∈ ball i.ctr (3/2 * ((i.2.2.1 : ℚ) : ℝ)) := by
  unfold Dsc.to
  rw [mem_ball_iff_norm]
  show ‖i.ctr + (((i.2.2.1 : ℚ) : ℝ) : ℂ) * (w - 2 * Complex.I) - i.ctr‖ < _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1.le, mul_comm]
  exact mul_lt_mul_of_pos_right (mem_ball_iff_norm.1 hw) h.1

/-- What the family of inverse charts has to satisfy at one index. -/
structure Inv {X : Type} [MeasurableSpace X] (G : Set X) (z₀ : ℂ) (r : ℝ) (f : X → ℂ → ℂ) (J : Dsc) (E : Set X) (F : X → ℂ → ℂ) (A : X → ℂ → ℝ) : Prop where
  ok : J.ok
  meas : MeasurableSet E
  sub : E ⊆ G
  mF : ∀ w ∈ uC, Measurable fun y => F y w
  mA : ∀ w ∈ uC, Measurable fun y => A y w
  diff : ∀ y ∈ E, DifferentiableOn ℂ (F y) uC
  inj : ∀ y ∈ E, InjOn (F y) uC
  maps : ∀ y ∈ E, MapsTo (F y) uC (ball z₀ r)
  lift : ∀ y ∈ E, Lift uC (F y) (A y)
  right : ∀ y ∈ E, ∀ w ∈ uC, f y (F y w) = J.to w

/-- **One disc.** -/
theorem exists_one {X : Type} [MeasurableSpace X] {G : Set X} (hG : MeasurableSet G) {z₀ : ℂ} {r : ℝ} {f : X → ℂ → ℂ} (hm : ∀ w ∈ ball z₀ r, Measurable fun y => f y w)
    (hd : ∀ y ∈ G, DifferentiableOn ℂ (f y) (ball z₀ r)) (hi : ∀ y ∈ G, InjOn (f y) (ball z₀ r)) {i : Ix} (h : i.good) :
    ∃ (E : Set X) (F : X → ℂ → ℂ) (A : X → ℂ → ℝ), Inv G z₀ r f i.dsc E F A ∧
      ∀ y ∈ G, closedBall i.ctr (2 * ((i.2.2.1 : ℚ) : ℝ)) ⊆ f y '' (ball z₀ r ∩ closedBall z₀ (r - 1 / ((i.2.2.2 : ℝ) + 1))) → y ∈ E := by
  set V := win (ball z₀ r) with hV
  have hVp : points V = ball z₀ r := Rid.ball_pts _ _
  let f' : X → ℂ → ℂ := fun y => if y ∈ G then f y else id
  have f1 : ∀ y ∈ G, f' y = f y := fun y hy => ite_eq_left hy
  have mf : ∀ w ∈ points V, Measurable fun y => f' y w := fun w hw => by
    rw [hVp] at hw
    have : (fun y => f' y w) = fun y => if y ∈ G then f y w else w := by
      funext y; by_cases hy : y ∈ G
      · simp only [f', ite_eq_left hy]
      · simp only [f', ite_eq_right hy, id]
    rw [this]; exact Measurable.ite hG (hm w hw) measurable_const
  have df : ∀ y, DifferentiableOn ℂ (f' y) (points V) := fun y => by
    rw [hVp]; by_cases hy : y ∈ G
    · rw [f1 y hy]; exact hd y hy
    · simp only [f', ite_eq_right hy]; exact differentiableOn_id
  have jf : ∀ y, InjOn (f' y) (points V) := fun y => by
    rw [hVp]; by_cases hy : y ∈ G
    · rw [f1 y hy]; exact hi y hy
    · simp only [f', ite_eq_right hy]; exact injOn_id _
  set C := closedBall z₀ (r - 1 / ((i.2.2.2 : ℝ) + 1)) with hC
  set R := ball i.ctr (3/2 * ((i.2.2.1 : ℚ) : ℝ)) with hR
  let D : Set (ℚ × ℚ) := {a | ((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I ∈ R}
  let E : Set X := G ∩ ⋂ a : D, {y | ((a.1.1 : ℝ) : ℂ) + ((a.1.2 : ℝ) : ℂ) * Complex.I ∈ f' y '' (points V ∩ C)}
  have mE : MeasurableSet E := hG.inter (MeasurableSet.iInter fun a => N29_2.measurableSet_mem_chartImage_inter_closed (fun y => (df y).continuousOn) mf isClosed_closedBall _)
  have hCB : C ⊆ ball z₀ r := closedBall_subset_ball (by have : 0 < 1 / ((i.2.2.2 : ℝ) + 1) := by positivity
                                                         linarith)
  have eC : points V ∩ C = C := by rw [hVp]; exact inter_eq_right.2 hCB
  have hsub : ∀ y ∈ E, R ⊆ f y '' ball z₀ r := fun y hy z hz => by
    have k1 : IsClosed (f' y '' C) := ((isCompact_closedBall _ _).image_of_continuousOn ((df y).continuousOn.mono (by rw [hVp]; exact hCB))).isClosed
    have k2 : z ∈ closure (f' y '' C) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
      obtain ⟨a, ha⟩ := exists_ctr z (lt_min hε hδ)
      have h4 := mem_iInter.1 hy.2 ⟨a, h3 (by rw [mem_ball, dist_comm]; exact ha.trans_le (min_le_right _ _))⟩
      refine ⟨_, ?_, ha.trans_le (min_le_left _ _)⟩
      have h5 : ((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I ∈ f' y '' (points V ∩ C) := h4
      rwa [eC] at h5
    rw [k1.closure_eq, f1 y hy.1] at k2
    exact image_mono hCB k2
  let F : X → ℂ → ℂ := fun y w => Function.invFunOn (f' y) (points V) (i.dsc.to w)
  have hF : ∀ y ∈ E, ∀ w ∈ uC, F y w ∈ ball z₀ r ∧ f y (F y w) = i.dsc.to w := fun y hy w hw => by
    obtain ⟨v, hv, hv'⟩ := hsub y hy (uC_to h hw)
    have hex : ∃ v ∈ points V, f' y v = i.dsc.to w := ⟨v, by rw [hVp]; exact hv, by rw [f1 y hy.1]; exact hv'⟩
    have k1 := Function.invFunOn_mem hex
    have k2 := Function.invFunOn_eq hex
    rw [f1 y hy.1] at k2
    refine ⟨(Set.ext_iff.1 hVp _).1 k1, ?_⟩
    show f y (Function.invFunOn (f' y) (points V) (i.dsc.to w)) = _
    rw [f1 y hy.1]; exact k2
  have dF : ∀ y ∈ E, DifferentiableOn ℂ (F y) uC := fun y hy w hw => by
    obtain ⟨v, hv, hv'⟩ := hsub y hy (uC_to h hw)
    have k1 := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen (df y) (jf y) (fun z hz => (jf y).leftInvOn_invFunOn hz) (y := i.dsc.to w) ⟨v, by rw [← hVp] at hv; exact hv, by rw [f1 y hy.1]; exact hv'⟩
    have k2 : DifferentiableAt ℂ i.dsc.to w := by unfold Dsc.to; fun_prop
    exact (k1.differentiableAt.comp w k2).differentiableWithinAt
  have iF : ∀ y ∈ E, InjOn (F y) uC := fun y hy v hv w hw e => by
    have e1 := (hF y hy v hv).2.symm.trans ((congrArg (f y) e).trans (hF y hy w hw).2)
    rw [← back_to h.ok v, ← back_to h.ok w, e1]
  have mF : ∀ w ∈ uC, Measurable fun y => F y w := fun w _ => N29_2.measurable_invFunOn_chart (fun y => (df y).continuousOn) jf mf _
  choose A₀ hA₀ using fun y : E => exists_lift (dF y.1 y.2) (iF y.1 y.2)
  let A : X → ℂ → ℝ := fun y w => if hy : y ∈ E then A₀ ⟨y, hy⟩ w - A₀ ⟨y, hy⟩ (2 * Complex.I) + (deriv (F y) (2 * Complex.I)).arg else 0
  have h2 : (2 * Complex.I) ∈ uC := mem_ball_self (by norm_num)
  refine ⟨E, F, A, ⟨h.ok, mE, inter_subset_left, mF, fun w hw => ?_, dF, iF, fun y hy w hw => (hF y hy w hw).1, fun y hy => ?_, fun y hy w hw => (hF y hy w hw).2⟩, fun y hy hs => ⟨hy, mem_iInter.2 fun a => ?_⟩⟩
  · have k1 : Measurable fun y : E => A₀ y w - A₀ y (2 * Complex.I) + (deriv (F y.1) (2 * Complex.I)).arg :=
      lift_meas (c := 2 * Complex.I) (r := 3/2) (F := fun y : E => F y.1) (by norm_num) (fun w hw => (mF w hw).comp measurable_subtype_coe) (fun y => dF y.1 y.2) hA₀ hw
    exact Measurable.dite (s := E) (f := fun y : E => A₀ y w - A₀ y (2 * Complex.I) + (deriv (F y.1) (2 * Complex.I)).arg) (g := fun _ => 0) k1 measurable_const mE
  · obtain ⟨l1, l2⟩ := hA₀ ⟨y, hy⟩
    obtain ⟨m, hm⟩ := argOf_eq (l2 _ h2) (argOf_arg (l2 _ h2).1)
    have e : A y = fun w => A₀ ⟨y, hy⟩ w - A₀ ⟨y, hy⟩ (2 * Complex.I) + (deriv (F y) (2 * Complex.I)).arg := funext fun w => dite_eq_left hy
    rw [e]
    refine ⟨(l1.sub continuousOn_const).add continuousOn_const, fun w hw => ?_⟩
    have := argOf_turn (l2 w hw) (-m)
    convert this using 1
    rw [hm]; push_cast; ring
  · show _ ∈ f' y '' (points V ∩ C)
    rw [f1 y hy, hVp]
    exact hs ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.1]))) a.2)

/-- **Inverse charts.** -/
theorem exists_inv {X : Type} [MeasurableSpace X] {G : Set X} (hG : MeasurableSet G) {z₀ : ℂ} {r : ℝ} {f : X → ℂ → ℂ} (hm : ∀ w ∈ ball z₀ r, Measurable fun y => f y w)
    (hd : ∀ y ∈ G, DifferentiableOn ℂ (f y) (ball z₀ r)) (hi : ∀ y ∈ G, InjOn (f y) (ball z₀ r)) (h0 : ∀ y ∈ G, ∀ w ∈ ball z₀ r, f y w ≠ 0) :
    ∃ (J : ℕ → Dsc) (E : ℕ → Set X) (F : ℕ → X → ℂ → ℂ) (A : ℕ → X → ℂ → ℝ), (∀ n, Inv G z₀ r f (J n) (E n) (F n) (A n)) ∧
      ∀ y ∈ G, ∀ w ∈ ball z₀ r, ∃ n, y ∈ E n ∧ ∃ w' ∈ uB, F n y w' = w := by
  have : Nonempty {i : Ix // i.good} := by
    obtain ⟨i, hi, -⟩ := exists_ix one_ne_zero isOpen_univ (mem_univ (1 : ℂ)) 0
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {i : Ix // i.good}
  choose E F A h1 h2 using fun n => exists_one hG hm hd hi (e n).2
  refine ⟨fun n => (e n).1.dsc, E, F, A, h1, fun y hy w hw => ?_⟩
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (show 0 < r - dist w z₀ by linarith [mem_ball.1 hw])
  have hr' : r - 1 / ((m : ℝ) + 1) < r := by have : 0 < 1 / ((m : ℝ) + 1) := by positivity
                                             linarith
  have hO : IsOpen (f y '' ball z₀ (r - 1 / ((m : ℝ) + 1))) :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball ((hd y hy).mono (ball_subset_ball hr'.le)) ((hi y hy).mono (ball_subset_ball hr'.le))
  obtain ⟨i, i1, i2, i3, i4⟩ := exists_ix (h0 y hy w hw) hO ⟨w, by rw [mem_ball]; linarith, rfl⟩ m
  obtain ⟨n, hn⟩ := he ⟨i, i1⟩
  have hi' : (e n).1 = i := congrArg Subtype.val hn
  have hE : y ∈ E n := h2 n y hy (by
    rw [hi', i2]
    exact i4.trans (image_mono fun z hz => ⟨ball_subset_ball hr'.le hz, ball_subset_closedBall hz⟩))
  refine ⟨n, hE, i.dsc.back (f y w), back_mem i1.ok i3, ?_⟩
  have hb : i.dsc.back (f y w) ∈ uC := uB_uC (back_mem i1.ok i3)
  refine hi y hy ((h1 n).maps y hE hb) hw ?_
  rw [(h1 n).right y hE _ hb]
  show (e n).1.dsc.to _ = _
  rw [hi']
  have : (i.dsc.2.2 : ℂ) ≠ 0 := by exact_mod_cast i1.ok.1.ne'
  unfold Dsc.to Dsc.back; field_simp; ring

end IGBlueprint.Lib.N72_8Fin.Drc
