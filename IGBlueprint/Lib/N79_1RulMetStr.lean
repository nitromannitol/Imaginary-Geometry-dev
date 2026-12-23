import IGBlueprint.Lib.N79_1RulMetCou
import IGBlueprint.Lib.N79_1RulOrdCal
import IGBlueprint.Lib.N79_1RulOrdDck
import IGBlueprint.Lib.N79_1PosInsRng

/-!
# Node 79.1, `MeetStep`: a plane field beside the field of the strip

`exists_beside`: near two small discs with a common point there is one plane field which is there the angular field of the strip.
`Beside.move`: the same plane field, moved by `j` turns and raised by `j * p.r`, is the angular field near the disc `j` turns below.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMet

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr inj_near im_near)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window turn_facts greenian_window harmonic_mean E)
open IGBlueprint.Lib.N79_1 (points_disc)

variable {p : PairParameters} {I : AnnularCut} {c c' : ℂ} {η ε η' ε' : ℝ}

theorem corr_cont (p : PairParameters) (hI : I.marked) : ContinuousOn (corr p I) I.openStrip :=
  N25_2.continuousOn_of_harmonic (harmonic_corr p hI)

theorem deck_strip {w : ℂ} (j : ℤ) : deck j w ∈ I.openStrip ↔ w ∈ I.openStrip := by
  show (deck j w).re ∈ Ioo 0 I.modulus ↔ w.re ∈ Ioo 0 I.modulus
  rw [deck_eq]; simp

theorem corr_deck (p : PairParameters) (hI : I.marked) (j : ℤ) : ∀ w ∈ I.openStrip, corr p I (deck j w) = corr p I w - j * p.r := by
  obtain ⟨h1, -, -, h4⟩ := turn_facts hI
  have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have one : ∀ w ∈ I.openStrip, corr p I (deck 1 w) = corr p I w - p.r := fun w hw => by
    unfold corr
    have e : (deck 1 (I.diskLift w)).im = (I.diskLift w).im + fullTurn := by rw [deck_eq]; simp
    rw [h1 w hw, h4 w hw, e]
    have : AnnularCut.γ p * fullTurn = p.r := by unfold AnnularCut.γ; field_simp
    linear_combination -this
  induction j using Int.induction_on with
  | zero => intro w _; rw [deck_zero]; simp
  | succ n ih =>
    intro w hw
    have h := one _ ((deck_strip (n : ℤ)).2 hw)
    rw [deck_deck, ih w hw] at h
    rw [h]; push_cast; ring
  | pred n ih =>
    intro w hw
    have h := one _ ((deck_strip (-(n : ℤ) - 1)).2 hw)
    rw [deck_deck, show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by ring, ih w hw] at h
    push_cast at h ⊢; linarith

theorem E_deck (I : AnnularCut) (j : ℤ) (w : ℂ) : E I (deck j w) = E I w := by
  have h : Complex.exp (deck j w - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    unfold deck fullTurn; push_cast; ring
  show value (I.logPoint (deck j w)) = value (I.logPoint w)
  unfold AnnularCut.logPoint
  rw [h]

/-- A small disc of the strip goes into the window without overlap. -/
theorem inj_disc (hI : I.marked) (hε : 2 * ε < π) (h : ball c ε ⊆ I.openStrip) : InjOn (E I) (ball c ε) := by
  refine inj_near hI h fun x hx y hy => ?_
  have h4 := im_near (x := x) (y := y)
  have h5 := dist_triangle_right x y c
  have h6 := mem_ball.1 hx
  have h7 := mem_ball.1 hy
  linarith [Real.pi_pos]

/-- The angular field on a smaller window. -/
theorem angular_restrict (hI : I.marked) {O X : Window} (hOX : O ≤ X) (hX : points X ⊆ I.openStrip) (hi : InjOn (E I) (points X)) (h : Fld I.window) :
    restrictField O (I.angularField p h X) = I.angularField p h O :=
  N21_2.restrictField_pullAdd hOX ((map_facts hI).1.mono hX) hi ((maps_window hI).mono_left hX) ((corr_cont p hI).mono hX) h

theorem _root_.IGBlueprint.Lib.N79_1RulOrd.Beside.mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld I.window} {G : Ω → PlaneField} (hI : I.marked) {O X : Window}
    (b : Beside p I X P h G) (hOX : O ≤ X) (hX : points X ⊆ I.openStrip) (hi : InjOn (E I) (points X)) : Beside p I O P h G := by
  refine ⟨b.law, b.meas, b.ac, ?_⟩
  filter_upwards [b.eq] with ω e
  rw [← angular_restrict hI hOX hX hi, ← e, N21_2Fin.restrict_restrict hOX le_top]

/-- **One plane field beside the strip field on two discs.** -/
theorem exists_beside (hp : p.good) (hI : I.marked) (hη : 0 < η) (h1 : η < ε) (hε : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hη' : 0 < η')
    (h1' : η' < ε') (hε' : 2 * ε' < π) (hU' : ball c' ε' ⊆ I.openStrip) (hov : (ball c ε ∩ ball c' ε').Nonempty) :
    ∃ (ρ : Measure (Fld I.window × PlaneField)) (G : Fld I.window × PlaneField → PlaneField), IsProbabilityMeasure ρ ∧
      Beside p I (win (ball c η)) ρ Prod.fst G ∧ Beside p I (win (ball c' η')) ρ Prod.fst G := by
  have hq : flowing p.q := hp.1
  have hN := greenian_window hI
  have hm := harmonic_mean p hI
  have hPr : IsProbabilityMeasure (I.gaussian p) :=
    N25_2.isProbabilityMeasure_gffLaw hN.2 ((N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn I.window.isOpen.measurableSet)
  obtain ⟨f, hf, hf'⟩ := exists_between h1
  obtain ⟨g, hg, hg'⟩ := exists_between h1'
  have hU2 : ball c ε ∪ ball c' ε' ⊆ I.openStrip := union_subset hU hU'
  have hi : InjOn (E I) (ball c ε ∪ ball c' ε') := by
    obtain ⟨u, hu, hu'⟩ := hov
    have hx : ∀ x ∈ ball c ε ∪ ball c' ε', dist x u < π := by
      have hu := mem_ball.1 hu
      have hu' := mem_ball.1 hu'
      rintro x (hx | hx)
      · linarith [dist_triangle_right x u c, mem_ball.1 hx]
      · linarith [dist_triangle_right x u c', mem_ball.1 hx]
    intro x hx1 y hy1
    refine inj_near hI hU2 (fun x hx1 y hy1 => ?_) hx1 hy1
    linarith [hx x hx1, hx y hy1, im_near (x := x) (y := y), dist_triangle_right x y u]
  have pt2 : ∀ r s : ℝ, points (win (ball c r ∪ ball c' s)) = ball c r ∪ ball c' s := fun r s => (isOpen_ball.union isOpen_ball).interior_eq
  have hcomp : ∀ r r' s s' : ℝ, 0 < r → 0 < r' → r < s → r' < s' →
      insideCompactly (win (ball c r ∪ ball c' r')) (win (ball c s ∪ ball c' s')) := by
    intro r r' s s' hr hr' hrs hrs'
    unfold insideCompactly
    rw [pt2, pt2, closure_union, closure_ball c hr.ne', closure_ball c' hr'.ne']
    exact ⟨(isCompact_closedBall c r).union (isCompact_closedBall c' r'),
      union_subset_union (closedBall_subset_ball hrs) (closedBall_subset_ball hrs')⟩
  have hX := hcomp η η' f g hη hη' hf hg
  have hX' := hcomp f g ε ε' (hη.trans hf) (hη'.trans hg) hf' hg'
  have hB : LQGMetric.ZBAdmissible (win (ball c ε ∪ ball c' ε')) := by
    have hsub : ball c ε ∪ ball c' ε' ⊆ ball c (ε + ε' + dist c' c) :=
      union_subset (ball_subset_ball (by linarith [dist_nonneg (x := c') (y := c)])) (ball_subset_ball' (by linarith))
    refine N22_1.zbAdmissible_of_disjoint_ball (c := c + ((ε + ε' + dist c' c + 1 : ℝ) : ℂ)) one_pos ?_
    rw [pt2]
    refine Disjoint.mono_left hsub (ball_disjoint_ball ?_)
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith [dist_nonneg (x := c') (y := c), hη.trans h1, hη'.trans h1'])]
  have hXne : (points (win (ball c η ∪ ball c' η'))).Nonempty := ⟨c, by rw [pt2]; exact Or.inl (mem_ball_self hη)⟩
  have hred := N79_1Angle.red_ac (sd p.q) (good hq) rfl hN.2 hB hm hX hX' hXne (φ := E I) (β := corr p I) (by rw [pt2]; exact (map_facts hI).1.mono hU2)
    (by rw [pt2]; exact hi) (by rw [pt2]; exact (maps_window hI).mono_left hU2) (by rw [pt2]; exact fun x hx => harmonic_corr p hI x (hU2 hx))
  have hle : win (ball c η ∪ ball c' η') ≤ win (ball c ε ∪ ball c' ε') := by
    change points _ ⊆ points _
    rw [pt2, pt2]; exact union_subset_union (ball_subset_ball h1.le) (ball_subset_ball h1'.le)
  have hsX : points (win (ball c η ∪ ball c' η')) ⊆ I.openStrip := by
    rw [pt2]; exact (union_subset_union (ball_subset_ball h1.le) (ball_subset_ball h1'.le)).trans hU2
  have hiX : InjOn (E I) (points (win (ball c η ∪ ball c' η'))) := by
    rw [pt2]; exact hi.mono (union_subset_union (ball_subset_ball h1.le) (ball_subset_ball h1'.le))
  have hTe : ∀ h : Fld I.window, restrictField (win (ball c η ∪ ball c' η')) (pullAdd (win (ball c ε ∪ ball c' ε')) (E I) (corr p I) h) =
      I.angularField p h (win (ball c η ∪ ball c' η')) := fun h =>
    angular_restrict hI hle (by rw [pt2]; exact hU2) (by rw [pt2]; exact hi) h
  simp only [hTe] at hred
  have hTm : Measurable fun h : Fld I.window => I.angularField p h (win (ball c η ∪ ball c' η')) := by
    have hs : points (win (ball c f ∪ ball c' g)) ⊆ ball c ε ∪ ball c' ε' := by
      rw [pt2]; exact union_subset_union (ball_subset_ball hf'.le) (ball_subset_ball hg'.le)
    exact N79_1Angle.measurable_pull hX ((map_facts hI).1.mono (hs.trans hU2)) (hi.mono hs) ((maps_window hI).mono_left (hs.trans hU2))
      ((corr_cont p hI).mono hsX)
  obtain ⟨ρ, G, r1, r2, r3, r4, r5⟩ := exists_couple (good hq) hXne (μ := I.gaussian p) hTm hred.2
  have b : Beside p I (win (ball c η ∪ ball c' η')) ρ Prod.fst G := ⟨⟨measurable_fst.aemeasurable, r2⟩, r3, r4, r5⟩
  refine ⟨ρ, G, r1, b.mono hI ?_ hsX hiX, b.mono hI ?_ hsX hiX⟩
  · change points _ ⊆ points _; rw [pt2, points_disc]; exact subset_union_left
  · change points _ ⊆ points _; rw [pt2, points_disc]; exact subset_union_right

/-- **The next copies.** The plane field beside the disc `j` turns above, seen from the disc itself. -/
theorem _root_.IGBlueprint.Lib.N79_1RulOrd.Beside.move {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld I.window} {G : Ω → PlaneField} (hp : p.good) (hI : I.marked)
    (j : ℤ) (hε : 2 * η < π) (hU : ball c η ⊆ I.openStrip) (b : Beside p I (win (ball (deck j c) η)) P h G) :
    Beside p I (win (ball c η)) P h fun ω => moveField ⊤ (deck j 0) (j * p.r) (G ω) := by
  have hr := N21_2.seed_r_pos (good (show flowing p.q from hp.1))
  have hd : ∀ w, w + deck j 0 = deck j w := fun w => by unfold deck; ring
  have hball : ∀ w, w ∈ ball c η ↔ deck j w ∈ ball (deck j c) η := fun w => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]; congr! 2; unfold deck; ring
  have hU2 : ball (deck j c) η ⊆ I.openStrip := fun w hw => by
    have h1 : deck j (deck (-j) w) = w := by rw [deck_deck, neg_add_cancel, deck_zero]
    rw [← h1] at hw ⊢
    exact (deck_strip j).2 (hU ((hball _).2 hw))
  have hmaps : MapsTo (fun w => w + deck j 0) (points (win (ball c η))) (points (win (ball (deck j c) η))) := fun w hw => by
    rw [points_disc] at hw ⊢; show w + deck j 0 ∈ _; rw [hd]; exact (hball w).1 hw
  have hm : Measurable (moveField ⊤ (deck j 0) (j * p.r) : PlaneField → PlaneField) := measurable_moveField (maps_top _)
  refine ⟨b.law, hm.comp_aemeasurable b.meas, ?_, ?_⟩
  · have e1 : ∀ g : PlaneField, reduceField (sd p.q).r (moveField ⊤ (deck j 0) (j * p.r) g) =
        nf (sd p.q).r (deck j 0) (j * p.r) (reduceField (sd p.q).r g).rep := fun g => by
      obtain ⟨m, hm⟩ := N21_2Fin.reduce_eq_iff.1 (N21_2Fin.reduce_rep hr (reduceField (sd p.q).r g))
      conv_lhs => rw [hm]
      rw [N29_12Fin.move_shift (U := ⊤) (W := ⊤) (fun _ _ => trivial), reduce_shift_int]
      rfl
    simp only [e1]
    have hn : Measurable fun y : WPField (sd p.q).r => nf (sd p.q).r (deck j 0) (j * p.r) y.rep := (measurable_nf _ _ _).comp (N21_2.measurable_rep hr)
    have h1 := b.ac.map hn
    rw [map_nf hr] at h1
    have h2 := AEMeasurable.map_map_of_aemeasurable (μ := P) (f := fun ω => reduceField (sd p.q).r (G ω)) hn.aemeasurable
      ((N21_2.measurable_reduce _).comp_aemeasurable b.meas)
    exact h2 ▸ h1
  · filter_upwards [b.eq] with ω e
    rw [N29_12Fin.restrict_moveField (U := ⊤) (V := ⊤) le_top (fun _ _ => trivial)]
    have h1 : moveField (win (ball c η)) (deck j 0) (j * p.r) (restrictField (win (ball (deck j c) η)) (G ω)) =
        moveField (win (ball c η)) (deck j 0) (j * p.r) (G ω) :=
      N27_5.pullAdd_restrict_left le_top (by fun_prop) (add_left_injective _).injOn hmaps continuousOn_const _
    rw [← h1, e]
    have hs : points (win (ball (deck j c) η)) ⊆ I.openStrip := by rw [points_disc]; exact hU2
    have hi : InjOn (E I) (points (win (ball (deck j c) η))) := by rw [points_disc]; exact inj_disc hI hε hU2
    refine (N4_6FieldCompose.pullAdd_comp ((map_facts hI).1.mono hs) hi ((maps_window hI).mono_left hs) ((corr_cont p hI).mono hs) (by fun_prop)
      (add_left_injective _).injOn hmaps continuousOn_const (h ω)).trans ?_
    refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => ?_) fun w hw => ?_
    · show E I (w + deck j 0) = E I w
      rw [hd, E_deck]
    · rw [points_disc] at hw
      show corr p I (w + deck j 0) + j * p.r = corr p I w
      rw [hd, corr_deck p hI j w (hU hw)]; ring

end IGBlueprint.Lib.N79_1RulMet
