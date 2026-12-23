import IGBlueprint.Lib.N13_4FinZer
import IGBlueprint.Lib.N13_4FinCha
import IGBlueprint.Lib.N10_9Fin

/-!
# Node 13.4: a stationary path keeps away from the real line at a given low scale

`band_all`: for every stationary law, up to a small probability and for every `n` beyond a constant, no point of the path
after its tip at level `-n` comes close to the real line at the scale `exp (-n)`. The bound is that of node 10.9, in the
two-sided chain of the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical Real

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N10_9Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- First above level `-n - 1`, then close to the real line at the scale `exp (-n)`. -/
def Cl (κ n : ℝ) : Set Tr :=
  {y | high (-n - 1) y.1 ∧ y.2.2 ∈ pt '' {w : ℂ | ‖w‖ < 529 * Real.exp (-n) ∧ w.im < κ * Real.exp (-n)}}

theorem isOpen_cl (κ n : ℝ) : IsOpen (Cl κ n) := by
  refine ((N14_1.isOpen_high _).preimage continuous_fst).inter
    ((OnePoint.isOpenMap_coe _ ?_).preimage (continuous_snd.comp continuous_snd))
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)

/-- After the tip at level `-n` the path keeps a distance `κ exp (-n)` from the real line. -/
def Ev (κ n : ℝ) (x : Curve) : Prop := ¬ Occ x.rep (Cl κ n)

theorem measurableSet_ev (κ n : ℝ) : MeasurableSet {x | ¬ Ev κ n x} := by
  simp only [Ev, not_not]
  exact measurableSet_occ_rep (isOpen_cl κ n)

theorem Ev.far {κ n : ℝ} {x : Curve} (h : Ev κ n x) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hl : ¬ low (-n) (x.run u)) {w : ℂ} (hw : x.run v = pt w) (hwn : ‖w‖ ≤ 528 * Real.exp (-n)) : κ * Real.exp (-n) ≤ w.im := by
  by_contra hcon
  push Not at hcon
  refine h ⟨⟨u, hu, huv.trans hv⟩, ⟨u, hu, huv.trans hv⟩, ⟨v, hu.trans huv, hv⟩, le_rfl, huv, ?_, w,
    ⟨hwn.trans_lt (by have := Real.exp_pos (-n); linarith), hcon⟩, ?_⟩
  · show high (-n - 1) (x.rep _)
    rw [← N17_2Chart.run_coe]
    show high (-n - 1) (x.run u)
    by_cases h4 : x.run u = pole
    · exact .inl h4
    · refine .inr ⟨fun h5 => hl (.inl h5), ?_⟩
      by_contra h6
      exact hl (.inr ⟨h4, by push Not at h6; linarith⟩)
  · exact (hw.symm.trans (N17_2Chart.run_coe x ⟨v, hu.trans huv, hv⟩))

theorem half_move {c : Curve} (h : ℝ) (hc : halfChord c) : halfChord (moveHeight h c) := by
  have hE : N7_3Fin.Emb (dl h) := emb_dl h
  obtain ⟨h1, h2, h3⟩ := N7_3Fin.map_facts (c := c) (f := dl h) hc.2.2 hE.cont
  refine ⟨h1.trans (by rw [hc.1, dl_zero]), h2.trans (by rw [hc.2.1, dl_pole]), ?_⟩
  show (c.map (dl h)).trace ⊆ _
  rw [h3]
  rintro _ ⟨p, hp, rfl⟩
  exact hE.maps (hc.2.2 hp)

/-- **From the test to the distance.** -/
theorem ev_of_test {x : Curve} (hx : Middle x) {n L δ : ℝ} (hL : 10 ≤ L) (hL2 : 529 ≤ Real.exp L) (hδ : 0 < δ)
    (hr : noReturn (-(L / 2)) (L / 10) (moveHeight (-n) x))
    (hb : ∀ z ∈ inBand (1 * L) (moveHeight (-n) x), δ ≤ z.im ∧ z.im ≤ π - δ) :
    Ev (Real.exp (-(6 / 10 * L)) * Real.sin (min δ (π / 2))) n x := by
  rintro ⟨⟨u, hu, hu1⟩, ⟨m, hm, hm1⟩, ⟨v, hv0, hv⟩, h1, h2, hlow, w, ⟨hwn, hwi⟩, hw⟩
  have huv : u ≤ v := h1.trans h2
  have hw : x.run v = pt w := (N17_2Chart.run_coe x ⟨v, hv0, hv⟩).trans hw.symm
  have hlow : high (-n - 1) (x.rep ⟨u, hu, hu1⟩) := hlow
  rw [← N17_2Chart.run_coe] at hlow
  have hlow : high (-n - 1) (x.run u) := hlow
  refine absurd hwi (not_lt.2 ?_)
  have hn : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
  have hen := Real.exp_pos n
  have hw0 : w ≠ 0 := fun h => by
    rw [h] at hw
    have h1 : x.run v = x.start := by rw [hw, hx.1.1]
    rcases (hu.trans huv).eq_or_lt with h0 | h0
    · have hu0 : u = 0 := le_antisymm (by linarith) hu
      rw [hu0, show x.run 0 = pt 0 from hx.1.1] at hlow
      rcases hlow with h | h
      · exact OnePoint.coe_ne_infty _ h
      · exact h.1 rfl
    · have h2 := hx.2.1 ⟨h0.le, hv⟩ ⟨le_rfl, zero_le_one⟩ h1
      linarith
  have hwb : w ∈ QuantumZipper.Hbar := mem_hbar (hx.1.2.2 ⟨v, ⟨hu.trans huv, hv⟩, hw⟩)
  -- the point in the moved picture
  set W : ℂ := ((Real.exp n : ℝ) : ℂ) * w with hW
  have hW0 : W ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hen.ne') hw0
  have hWn : ‖W‖ = Real.exp n * ‖w‖ := by rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg hen.le]
  have hWb : W ∈ QuantumZipper.Hbar := by
    show 0 ≤ W.im
    rw [hW, Complex.im_ofReal_mul]; exact mul_nonneg hen.le hwb
  have hdl : dl (-n) (pt w) = pt W := by
    show pt (((Real.exp (- -n) : ℝ) : ℂ) * w) = _
    rw [neg_neg]
  set ζ := Complex.log W with hζ
  have hζe : Complex.exp ζ = W := Complex.exp_log hW0
  have hζl : logPoint ζ = pt W := congrArg pt hζe
  have hζr : ζ.re = Real.log ‖W‖ := Complex.log_re W
  have hζi : ζ.im = W.arg := Complex.log_im W
  have hζS : ζ ∈ Sclosed := by
    show ζ.im ∈ Icc 0 π
    rw [hζi]; exact ⟨Complex.arg_nonneg_iff.2 hWb, Complex.arg_le_pi W⟩
  -- no return
  have hret : ¬ low (-(L / 2) - L / 10) (pt W) := by
    intro h1
    have huI : u ∈ I := ⟨hu, huv.trans hv⟩
    have hvI : v ∈ I := ⟨hu.trans huv, hv⟩
    have ho : Occ (dl (-n) ∘ x.rep) {y : Tr | high (-(L / 2) + L / 10) y.1 ∧ low (-(L / 2) - L / 10) y.2.2} := by
      refine ⟨⟨u, huI⟩, ⟨u, huI⟩, ⟨v, hvI⟩, le_rfl, huv, ?_, ?_⟩
      · show high _ (dl (-n) (x.rep ⟨u, huI⟩))
        rw [← N17_2Chart.run_coe, high_dl]
        exact N10_8Fin.high_mono (by linarith) hlow
      · show low _ (dl (-n) (x.rep ⟨v, hvI⟩))
        rw [← N17_2Chart.run_coe]
        show low _ (dl (-n) (x.run v))
        rw [hw, hdl]; exact h1
    rw [← Ts.occ_image (show Continuous (dl (-n)) from N17_2Rev.continuous_dilation (Real.exp_pos _)) x] at ho
    obtain ⟨s, m, t, h1, h2, h3, h4⟩ := ho
    have h5 : (s : ℝ) < t := by
      rcases ((h1.trans h2 : s ≤ t) : (s : ℝ) ≤ t).eq_or_lt with h | h
      · exfalso
        have h6 : s = t := h
        have h3' : high (-(L / 2) + L / 10) ((moveHeight (-n) x).rep s) := h3
        have h4' : low (-(L / 2) - L / 10) ((moveHeight (-n) x).rep t) := h4
        rw [← h6] at h4'
        exact N10_8Fin.high_not_low (N10_8Fin.high_mono (by linarith) h3') h4'
      · exact h
    refine hr s t s.2.1 h5 t.2.2 ?_ ?_
    · rw [N17_2Chart.run_coe]; exact h3
    · rw [N17_2Chart.run_coe]; exact h4
  rw [← hζl, low_log] at hret
  push Not at hret
  have hlo : -(6 / 10 * L) ≤ ζ.re := by linarith
  have hhi : ζ.re ≤ L := by
    rw [hζr, Real.log_le_iff_le_exp (norm_pos_iff.2 hW0), hWn]
    calc Real.exp n * ‖w‖ ≤ Real.exp n * (529 * Real.exp (-n)) := mul_le_mul_of_nonneg_left hwn.le hen.le
      _ = 529 := by rw [mul_left_comm, hn, mul_one]
      _ ≤ _ := hL2
  obtain ⟨b1, b2⟩ := hb ζ ⟨⟨hζS, by
    show logPoint ζ ∈ (x.map (dl (-n))).trace
    rw [(N7_3Fin.map_facts (c := x) (f := dl (-n)) hx.1.2.2 (emb_dl (-n)).cont).2.2, hζl, ← hdl]
    exact ⟨pt w, ⟨v, ⟨hu.trans huv, hv⟩, hw⟩, rfl⟩⟩, by
    show |ζ.re| ≤ 1 * L
    rw [abs_le]; constructor <;> linarith⟩
  set δ' := min δ (π / 2) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by positivity)
  have hs : Real.sin δ' ≤ Real.sin ζ.im := by
    have c1 : δ' ≤ ζ.im := (min_le_left _ _).trans b1
    have c2 : ζ.im ≤ π - δ' := b2.trans (by linarith [min_le_left δ (π / 2)])
    have c3 : δ' ≤ π / 2 := min_le_right _ _
    rcases le_total ζ.im (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h c1
    · rw [← Real.sin_pi_sub ζ.im]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sin δ' := Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [min_le_right δ (π / 2), Real.pi_pos])
  have hWi : W.im = Real.exp ζ.re * Real.sin ζ.im := by rw [← hζe, Complex.exp_im]
  have h1 : Real.exp (-(6 / 10 * L)) * Real.sin δ' ≤ W.im := by
    rw [hWi]
    exact mul_le_mul (Real.exp_le_exp.2 hlo) hs hs0 (Real.exp_pos _).le
  have h2 : W.im = Real.exp n * w.im := by rw [hW, Complex.im_ofReal_mul]
  calc _ ≤ W.im * Real.exp (-n) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = w.im := by rw [h2, mul_right_comm, hn, one_mul]

/-- **A stationary path keeps away from the real line at a given low scale.** -/
theorem band_all {p : Profile} {k : ℝ} (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {q : ℝ} (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ ν, p.stationary k ν → ν {x | ¬ Ev κ n x} ≤ ENNReal.ofReal q := by
  obtain ⟨L₀, R, hL₀, -, H⟩ := N10_9Fin.n10_9 p k hp hw hk .bottom 1 q one_pos hq 1 1 one_pos
  set L := L₀ + 528 with hL
  have hLp : 0 < L := by linarith
  have hL2 : 529 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  obtain ⟨T, -, hTv, C, c, D₀, -, -, -, HD⟩ := H L (by linarith) (fun _ => -(L / 2)) fun _ => by
    rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have hδ : 0 < T.margin := hTv.1
  have hacc := hTv.2.2.2.2.2.2.2.2
  refine ⟨Real.exp (-(6 / 10 * L)) * Real.sin (min T.margin (π / 2)), ?_, D₀, fun n hn ν hν => ?_⟩
  · refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (lt_min hδ (by positivity)) ?_)
    exact (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨P, hP, hPν⟩ := exists_chain hk hp hw hν
  have hPp := hP.1
  have hold : Measurable fun X : Chain => X.old 0 := measurable_fst.comp (measurable_pi_apply 0)
  have hsp := (HD n hn P hP).1 1 (fun _ => ((0 : ℤ), 0)) (fun _ _ _ => Subsingleton.elim _ _)
  rw [pow_one] at hsp
  have hgood : ∀ᵐ X ∂P, ¬ Ev (Real.exp (-(6 / 10 * L)) * Real.sin (min T.margin (π / 2))) n (X.old 0) →
      T.bad p k .bottom L n ((0 : ℤ), 0) X := by
    filter_upwards [row_gp hp hw hk hP 0, mid_gp hp hw hk hP 0, (hP.2 0).2.1] with X h1 h2 hm hE
    by_contra hbad
    unfold BandTests.bad at hbad
    push Not at hbad
    refine hE ?_
    have h3 : (X.visible p k 0).localView (-n) T.view ∈ T.accept := by
      have h4 := hbad.1
      unfold BandTests.shown at h4
      simpa [End.sign] using h4
    have hv := view_half h1 h2
    have h5 := hacc ((X.visible p k 0).map (moveHeight (-n))) (fun c hc => ?_) ?_
    · refine ev_of_test hm (by linarith) hL2 hδ ?_ ?_
      · exact h5.2.2.2.2.2 0 _ (by simp [Visible.map, Chain.visible])
      · exact (h5.1.2 _ (by simp [Visible.map, Chain.visible])).2
    · simp only [Visible.map, mem_insert_iff, mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact half_move _ (hv _ (by simp [Chain.visible]))
    · have e : ((X.visible p k 0).map (moveHeight (-n))).localView 0 T.view = (X.visible p k 0).localView (-n) T.view := by
        simp only [Visible.localView, Visible.map, Ts.moveHeight_zero]
      rw [e]; exact h3
  rw [← hPν, Measure.map_apply hold (measurableSet_ev _ _)]
  refine (measure_mono_ae (hgood.mono fun X hX => ?_) : _ ≤ P {ω | ∀ _ : Fin 1, T.bad p k .bottom L n ((0 : ℤ), 0) ω}).trans ?_
  · exact fun h _ => hX h
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hsp

end IGBlueprint.Lib.N13_4Fin
