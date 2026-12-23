import IGBlueprint.Lib.N36_2FinReaMov
import IGBlueprint.Lib.N34_5FinPinBk

/-!
# Node 36.2, step `LawStep`: the calibration of the disks

`lens_code`: two scaled disks of the future of one mark with the same window have the same coded chart, with the same argument: the
logarithmic charts agree, since two lifts of the left wall have no common arc, and the turns agree on the left wall by `Lens.calibrated`.
`uns_same`: the two fields are equal, not only up to the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N34_5Fin.Pin (phs phs_eq walls_of)
open IGBlueprint.Lib.N29_7Fin (LiftOK H_sub mem_clH)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l l' : Lens}

/-- The open half-plane with the open left half line. -/
def Lq : Set ℂ := {z | 0 ≤ z.im ∧ (0 < z.im ∨ z.re < 0)}

theorem lq_convex : Convex ℝ Lq := by
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
  have e1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have e2 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  show 0 ≤ _ ∧ (0 < _ ∨ _ < 0)
  rw [e1, e2]
  refine ⟨by positivity, ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using h4
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simpa using h2
  rcases h2 with h2 | h2
  · exact Or.inl (by have := mul_pos ha h2; have := mul_nonneg hb.le h3; linarith)
  rcases h4 with h4 | h4
  · exact Or.inl (by have := mul_pos hb h4; have := mul_nonneg ha.le h1; linarith)
  · exact Or.inr (by have := mul_neg_of_pos_of_neg ha h2; have := mul_neg_of_pos_of_neg hb h4; linarith)

theorem lq_sub : Lq ⊆ closure H \ {0} := fun z h => ⟨mem_clH.2 h.1, fun h0 => by
  rw [mem_singleton_iff.1 h0] at h
  rcases h.2 with h | h <;> simp at h⟩

theorem lq_H {z : ℂ} (h : z ∈ H) : z ∈ Lq := ⟨le_of_lt h, Or.inl h⟩

theorem lq_left {z : ℂ} (h : z ∈ Lq) {d : ℝ} (hd : 0 < d) : z - d ∈ Lq :=
  ⟨by simpa using h.1, by rcases h.2 with h | h
                          · exact Or.inl (by simpa using h)
                          · exact Or.inr (by simp; linarith)⟩

/-- The turn tends to the argument on the diagonal. -/
theorem arg_tend (hv : l.valid) {z : ℂ} (hz : z ∈ H) : Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (l.argument z)) := by
  obtain ⟨hd, hi⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨Θ, h1, h2, h3⟩ := N29_7Fin.turn_diag hd hi
    ⟨hv.2.2.2.2.1.mono fun p hp => ⟨H_sub hp.1, H_sub hp.2.1, hp.2.2⟩,
      fun z hz w hw h => hv.2.2.2.2.2 z (H_sub hz) w (H_sub hw) h⟩
  have he : l.argument z = Θ (z, z) := N29_7Fin.argument_eq rfl ⟨h1, h2, h3⟩ hz
  have h4 : Tendsto (fun w => Θ (z, w)) (𝓝 z) (𝓝 (Θ (z, z))) :=
    ((h1.continuousAt ((hWin.isOpen.prod hWin.isOpen).mem_nhds (show ((z, z) : ℂ × ℂ) ∈ points hWin ×ˢ points hWin from ⟨hz, hz⟩))).comp
      (Continuous.prodMk_right z).continuousAt).tendsto
  rw [he]
  refine (h4.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hWin.isOpen.mem_nhds hz)] with w hw hw'
    using (h3 (z, w) ⟨hz, hw'⟩ (Ne.symm hw)).symm

/-- **The logarithmic charts agree.** -/
theorem lens_lift (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l') (hw : l.window (q i) = l'.window (q i)) :
    EqOn l.liftMap l'.liftMap (closure H \ {0}) ∧ EqOn l.argument l'.argument H := by
  obtain ⟨-, hch, -⟩ := lens_same G h h' hw
  have hv := fit_valid h
  have hv' := fit_valid h'
  obtain ⟨e, e', W, -, hL, hR⟩ := G.world
  obtain ⟨a, ha⟩ := hL i
  obtain ⟨b, hb⟩ := hR i
  have Hb := W.hub (mem_range_self i)
  have N1 := W.nL _ (mem_range_self i)
  have N2 := W.nR _ (mem_range_self i)
  have ew : wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex (b - a)).sequence) := by
    rw [ha, hb]; exact N34_5Fin.wls_eq N1 a b
  have w1 := h.1
  have w2 := h'.1
  rw [ew] at w1 w2
  obtain ⟨ok, τ, s₁, wa⟩ := walls_of N1 N2 w1
  obtain ⟨ok', τ', s₂, wa'⟩ := walls_of N1 N2 w2
  -- the lifts differ by a multiple of the full turn
  have hexp : ∀ z ∈ Lq, Complex.exp (l.liftMap z) = Complex.exp (l'.liftMap z) := fun z hz => by
    have h1 := N34_5Fin.chart_lift ok (q i) (lq_sub hz)
    have h2 := N34_5Fin.chart_lift ok' (q i) (lq_sub hz)
    have h3 : pt z ∈ closure half := N1_1.pt_mem_cl hz.1
    rw [hch h3, h2] at h1
    exact (add_right_cancel (OnePoint.coe_injective h1)).symm
  have hle : IsPreconnected Lq := lq_convex.isPreconnected
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ z ∈ Lq, l'.liftMap z = l.liftMap z + N31_6Fin.turn m := by
    obtain ⟨m, hm⟩ := N29_7Fin.arg_const hle (Complex.continuous_im.comp_continuousOn (ok'.cont.mono lq_sub))
      (Complex.continuous_im.comp_continuousOn (ok.cont.mono lq_sub)) (z := fun z => Complex.exp (l.liftMap z))
      (fun z hz => by rw [hexp z hz]; exact N34_5FinDsk.argOf_exp _) (fun z _ => N34_5FinDsk.argOf_exp _)
    refine ⟨m, fun z hz => ?_⟩
    have h1 := congrArg norm (hexp z hz)
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h1
    have h2 : (l'.liftMap z).im = (l.liftMap z).im + m * (2 * π) := hm z hz
    refine Complex.ext ?_ ?_
    · rw [← h1]; simp [N31_6Fin.turn]
    · rw [h2]; simp [N31_6Fin.turn, fullTurn]; ring
  have hneg : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ Lq := fun x hx => ⟨by simp, Or.inr (by simpa using hx)⟩
  have hm0 : m = 0 := by
    by_contra hne
    have hst : s₁ (-1) < s₁ (-2) := wa.la (by norm_num : (-2 : ℝ) ∈ Iio 0) (by norm_num : (-1 : ℝ) ∈ Iio 0) (by norm_num)
    refine N31_6Fin.no_run Hb (m := m) (m' := 0) hne hst ?_
    rintro _ ⟨s, hs, rfl⟩
    have hc : ContinuousOn s₁ (Icc (-2) (-1)) := wa.lc.mono fun x hx => by
      show x < 0
      linarith [hx.2]
    obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hc hs
    have hx0 : x < 0 := by linarith [hx.2]
    refine ⟨s₂ x, ?_⟩
    rw [← wa'.left x hx0, hm _ (hneg x hx0), wa.left x hx0, hxs, ← N31_6Fin.line_turn, zero_add]
  subst hm0
  have hm1 : ∀ z ∈ Lq, l'.liftMap z = l.liftMap z := fun z hz => by rw [hm z hz]; simp [N31_6Fin.turn]
  have hdiff : closure H \ {0} ⊆ closure Lq := fun z hz => closure_mono (fun _ h => lq_H h) hz.1
  refine ⟨EqOn.of_subset_closure (fun z hz => (hm1 z hz).symm) ok.cont ok'.cont lq_sub hdiff, fun z hz => ?_⟩
  -- the turns
  have hfd : ∀ p ∈ Lq ×ˢ Ioi (0 : ℝ), p.1 ∈ Lq ∧ p.1 - (p.2 : ℂ) ∈ Lq ∧ p.1 ≠ p.1 - (p.2 : ℂ) := fun p hp =>
    ⟨hp.1, lq_left hp.1 hp.2, fun h => by
      have h1 : (p.2 : ℂ) = 0 := by rw [← sub_sub_self p.1 (p.2 : ℂ), ← h, sub_self]
      exact (ne_of_gt hp.2) (Complex.ofReal_eq_zero.1 h1)⟩
  have hcd : ContinuousOn (fun p : ℂ × ℝ => (p.1, p.1 - (p.2 : ℂ))) (Lq ×ˢ Ioi (0 : ℝ)) := by fun_prop
  have hT : ∀ {l : Lens}, l.valid → ContinuousOn (fun p : ℂ × ℝ => l.turn p.1 (p.1 - (p.2 : ℂ))) (Lq ×ˢ Ioi (0 : ℝ)) := fun hv =>
    hv.2.2.2.2.1.comp hcd fun p hp => ⟨lq_sub (hfd p hp).1, lq_sub (hfd p hp).2.1, (hfd p hp).2.2⟩
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (lq_convex.prod (convex_Ioi (0 : ℝ))).isPreconnected (hT hv) (hT hv')
    (z := fun p => (l.liftMap (p.1 - (p.2 : ℂ)) - l.liftMap p.1) / ((p.1 - (p.2 : ℂ)) - p.1))
    (fun p hp => (hv.2.2.2.2.2 _ (lq_sub (hfd p hp).1) _ (lq_sub (hfd p hp).2.1) (hfd p hp).2.2).1)
    (fun p hp => by
      rw [← hm1 _ (hfd p hp).1, ← hm1 _ (hfd p hp).2.1]
      exact (hv'.2.2.2.2.2 _ (lq_sub (hfd p hp).1) _ (lq_sub (hfd p hp).2.1) (hfd p hp).2.2).1)
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    have hst : s₁ (-1) < s₁ (-2) := wa.la (by norm_num : (-2 : ℝ) ∈ Iio 0) (by norm_num : (-1 : ℝ) ∈ Iio 0) (by norm_num)
    have g1 := w1.2.2
    have g2 := w2.2.2
    have r1 : (-1 : ℝ) ∈ Side.left.ray := N29_7Fin.mem_ray.2.2 (by norm_num)
    have r2 : (-2 : ℝ) ∈ Side.left.ray := N29_7Fin.mem_ray.2.2 (by norm_num)
    have q1 := wa.left (-1) (by norm_num)
    have q2 := wa.left (-2) (by norm_num)
    have p1 := phs_eq N1 0 0 0 0 0 (π / 2) (l := l) (e := .left) (by rw [N26_1Fin.addIndex_zero]; exact g1) r1 r2 hst q1 q2
    have p2 := phs_eq N1 0 0 0 0 0 (π / 2) (l := l') (e := .left) (by rw [N26_1Fin.addIndex_zero]; exact g2) r1 r2 hst
      (by rw [hm1 _ (hneg _ (by norm_num))]; exact q1) (by rw [hm1 _ (hneg _ (by norm_num))]; exact q2)
    rw [← p2] at p1
    unfold phs at p1
    rw [hm1 _ (hneg _ (by norm_num)), hm1 _ (hneg _ (by norm_num))] at p1
    have p3 := hj (((-1 : ℝ) : ℂ), 1) ⟨hneg _ (by norm_num), (one_pos : (0 : ℝ) < 1)⟩
    have e2 : ((-1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; ring
    simp only [e2] at p3
    linarith
  have t0 : Tendsto (fun d : ℝ => z - (d : ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun d : ℝ => z - (d : ℂ)) (𝓝 0) (𝓝 (z - ((0 : ℝ) : ℂ))) := (by fun_prop : Continuous fun d : ℝ => z - (d : ℂ)).tendsto 0
      rw [Complex.ofReal_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact fun h => (hfd (z, d) ⟨lq_H hz, hd⟩).2.2 h.symm
  refine tendsto_nhds_unique ((arg_tend hv hz).comp t0) (((arg_tend hv' hz).comp t0).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  have := hj (z, d) ⟨lq_H hz, hd⟩
  rw [hj0, add_zero] at this
  exact this.symm

/-- **The coded charts of two scaled disks with the same window agree.** -/
theorem lens_code (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l') (hw : l.window (q i) = l'.window (q i)) :
    l.chartCode = l'.chartCode := by
  obtain ⟨h1, h2⟩ := lens_lift G h h' hw
  have hv := fit_valid h
  have hv' := fit_valid h'
  obtain ⟨e, e', W, -, hL, hR⟩ := G.world
  obtain ⟨a, ha⟩ := hL i
  obtain ⟨b, hb⟩ := hR i
  have N1 := W.nL _ (mem_range_self i)
  have N2 := W.nR _ (mem_range_self i)
  have ew : wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex (b - a)).sequence) := by
    rw [ha, hb]; exact N34_5Fin.wls_eq N1 a b
  have w1 := h.1
  have w2 := h'.1
  rw [ew] at w1 w2
  have ok := (walls_of N1 N2 w1).1
  have ok' := (walls_of N1 N2 w2).1
  have e1 : l.dom = l'.dom := by
    refine TopologicalSpace.Opens.ext ?_
    have g1 : l.liftMap '' H = points l.dom := (image_subset_iff.2 ok.maps).antisymm ok.surj
    have g2 : l'.liftMap '' H = points l'.dom := (image_subset_iff.2 ok'.maps).antisymm ok'.surj
    show points l.dom = points l'.dom
    rw [← g1, ← g2]
    exact image_congr fun z hz => h1 (H_sub hz)
  have e2 : EqOn l.chart l'.chart half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ok.chart z (H_sub hz), ok'.chart z (H_sub hz), h1 (H_sub hz)]
  have e3 : EqOn l.chart l'.chart (closure half) := e2.of_subset_closure hv.2.2.1 hv'.2.2.1 subset_closure subset_rfl
  have e4 : l.argument Complex.I = l'.argument Complex.I := h2 (show Complex.I ∈ H by show 0 < Complex.I.im; simp)
  unfold Lens.chartCode
  rw [e1, e4]
  congr 2
  funext x
  by_cases hx : x ∈ closure half
  · simp only [hx, ite_true]; exact e3 hx
  · simp only [hx, ite_false]

/-- **The fields of two scaled disks with the same window agree.** -/
theorem uns_same (hk : flowing k) (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l')
    (hw : l.window (q i) = l'.window (q i)) (s : PlaneField) : l.unsigned k (q i) s = l'.unsigned k (q i) s := by
  obtain ⟨h1, h2⟩ := lens_lift G h h' hw
  rw [uns_eq hk.1 (fit_valid h) (prj_bij G h).injOn, uns_eq hk.1 (fit_valid h') (prj_bij G h').injOn]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ?_) (fun z hz => ?_) s
  · show Complex.exp (l.liftMap z) + q i = Complex.exp (l'.liftMap z) + q i
    rw [h1 (H_sub hz)]
  · show -chi k * ((l.liftMap z).im + l.argument z) = -chi k * ((l'.liftMap z).im + l'.argument z)
    rw [h1 (H_sub hz), h2 hz]

end IGBlueprint.Lib.N36_2Fin
