import IGBlueprint.Lib.N72_4FinUseSta

/-!
# Node 72.4, the restarts: the path before a landing

A restart shortly before the landing, in the excursion. The restarted path lands strictly beyond the mark on the left, so the weight at its end is `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Carrier Sample later)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N63_6Fin (hd)
open IGBlueprint.Lib.N72_4Fin.Prb
open IGBlueprint.Lib.N72_5Fin (ee)

theorem tw_legal {h h' a b : ℝ} (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (hb : 0 ≤ b) : (tw h h' a b).legal := by
  refine ⟨tw_ordered ha hb, fun s x _ => ?_⟩
  cases s
  · rw [tw_cum_left]; split_ifs <;> linarith
  · rw [tw_cum_right]; split_ifs <;> linarith

theorem le_real (x : ℝ) : le ((2*x : ℝ) : ℂ) = ((ee x : ℝ) : ℂ) := by
  rw [le_jh]; unfold jh ee; push_cast
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]

/-- The end of the graph of the partner. -/
theorem lands_of {h h' r a β x : ℝ} (hr : 0 < r) (hx : x < a) (hxr : |x| < r) (ha : a < 0) (hβ : 0 ≤ β) {y : ℂ} (e : ((x:ℝ):ℂ) = ln r y) :
    le y = ((ee (x/r) : ℝ) : ℂ) ∧ ee (x/r) < 0 ∧ ee (x/r) ∉ (nw h h' r a β).marks ∧ (nw h h' r a β).cum .left |ee (x/r)| = h := by
  have hx0 : x < 0 := hx.trans ha
  have ey : y = ((2*(x/r) : ℝ) : ℂ) := by
    have h1 : ((r/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    refine mul_left_cancel₀ h1 ?_
    have : ((r/2 : ℝ) : ℂ) * y = ((x:ℝ):ℂ) := e.symm
    rw [this, ← Complex.ofReal_mul]; congr 1; field_simp
  have b := abs_lt.1 hxr
  have mx : x/r ∈ Ioo (-1:ℝ) 1 := ⟨by rw [lt_div_iff₀ hr]; linarith, by rw [div_lt_one hr]; linarith⟩
  have ma : a/r ∈ Ioo (-1:ℝ) 1 := ⟨by rw [lt_div_iff₀ hr]; linarith, by rw [div_lt_one hr]; linarith⟩
  have h1 : ee (x/r) < ee (a/r) := ee_mono mx ma (div_lt_div_of_pos_right hx hr)
  have h2 : ee (a/r) ≤ 0 := ee_nonpos (div_nonpos_of_nonpos_of_nonneg ha.le hr.le)
  refine ⟨by rw [ey, le_real], h1.trans_le h2, ?_, ?_⟩
  · rw [← (nw_match (h := h) (h' := h') hr ha.le (by linarith) hβ 1 mx).1, mul_div_cancel₀ _ hr.ne', tw_marks]
    rintro (c | c | c) <;> linarith
  · rw [nw_eq, tw_cum_left, abs_of_nonpos h2, abs_of_neg (h1.trans_le h2), ite_eq_left (by linarith)]

namespace Dat

variable {k h h' : ℝ} {U S : Set Sample} {X : Stage} {G : HField} {θ : ℝ≥0 → ℝ} (D : Dat k h h' U S X G θ)
include D

/-- The tip of the restarted path at the landing. -/
theorem tip_beyond {q u : ℝ≥0} (R : N43_1Fin.Rst X (later X (.adjacent h h') q) q) {a β : ℝ} (hbr : Reg (tw h h' a β) (later X (.adjacent h h') q))
    (hm : (tw h h' a β, ((later X (.adjacent h h') q).path, X.active k G q)) ∈ S) (ha : a < 0) (hβ : 0 ≤ β)
    (hV : X.V .left 0 (q + u) = X.W (q + u)) : ∃ x < a, (later X (.adjacent h h') q).η u = (x : ℂ) := by
  have hbl : (later X (.adjacent h h') q).life = ⊤ := by show X.life - q = ⊤; rw [D.life]; exact ENNReal.top_sub_coe
  have h1 := (tip_marks hbr (t := u) (by rw [hbl]; exact ENNReal.coe_lt_top)).1 ⟨0, by simp [tw]⟩ (by
    show (if 0 < ((Word.adjacent h h').atSide .left).length then X.V .left 0 (q + u) - X.W q else 0) = X.W (q + u) - X.W q
    rw [hV, ite_eq_left (by simp [Word.adjacent, Word.atSide, Side.select])])
  have h2 : ((later X (.adjacent h h') q).η u).re ≤ a := h1.2
  have h3 : (later X (.adjacent h h') q).η u = ((((later X (.adjacent h h') q).η u).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1.1])
  refine ⟨_, lt_of_le_of_ne h2 fun e => ?_, h3⟩
  have h4 := (D.cln _ hm (tw_legal D.hh D.hh' ha.le hβ)).2 .left a ⟨h, by simp [tw, Word.atSide, Side.select]⟩ ha.ne
  refine h4 ?_
  have h5 := N42_1Fin.mem_path hbr.gen u
  rw [h3, e] at h5
  exact h5

/-- **The path before a landing.** -/
theorem rise {z Q : ℝ} {f : Fld (hb z Q)} (hQ : 0 < Q)
    (hf : restrictField (N6_3Nest.semiCap Q).inside G = coordField (N6_3Nest.semiCap Q).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hld : LandsNeg X.path t) (hs : (X.path.part 0 t).trace ⊆ pt '' ball 0 (Q/1000)) {a₁ : ℝ} (ha₁ : a₁ < t) :
    ∃ a ∈ Ioo (max a₁ 0) t, ∃ W : Word, Rg k S f W ((X.path.part a t).map (translate (z : ℂ))) (Lands W h (translate (z : ℂ) (X.path.run t))) := by
  obtain ⟨T, rfl⟩ := D.clk.surj t ⟨ht.1.le, ht.2⟩
  have hsm := D.small ht.2 rfl hs
  obtain ⟨T0, n1, n2, -, T₀, hT₀, hup⟩ := D.land_facts hld
  have hV := D.left_zero n1 n2
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show Q/2 < 3*Q/4 by linarith)
  have hr : (0:ℝ) < r := by linarith
  obtain ⟨T₁, hT₁⟩ := D.clk.surj (max a₁ 0) ⟨le_max_right _ _, (max_lt ha₁ ht.1).trans ht.2⟩
  have hT₁T : T₁ < T := D.clk.mono.lt_iff_lt.1 (by rw [hT₁]; exact max_lt ha₁ ht.1)
  have hev : ∀ᶠ s in 𝓝 T, -(r:ℝ) < X.V .left 0 s - X.W s := by
    refine (D.cont_v .left).tendsto T |>.eventually (lt_mem_nhds ?_)
    show -(r:ℝ) < X.V .left 0 T - X.W T
    rw [hV, sub_self]; linarith
  obtain ⟨l, hl, hl1⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, T0⟩
  obtain ⟨j, hj1, hj2⟩ := N62_8Fin.rat_between (max_lt (max_lt hT₀ hT₁T) hl)
  set q : ℝ≥0 := (j : ℝ).toNNReal with hq
  have q1 : T₀ < q := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hj1
  have q2 : T₁ < q := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hj1
  have q3 : l < q := (le_max_right _ _).trans_lt hj1
  have q0 : 0 < q := zero_le.trans_lt q1
  have hqH := hup q ⟨q1, hj2⟩
  have e2 : q + (T - q) = T := add_tsub_cancel_of_le hj2.le
  have u0 : 0 < T - q := tsub_pos_of_lt hj2
  have hmem := N62_8Fin.timeCarrier_at D.good.time hq.symm q0 (D.lt q)
  have hG : N62_4.futureStage X q ∈ N4_6Gen.Gen := by
    have h := D.good.time.2 j
    exact (h q0 (D.lt q)).1
  have hrd := D.mark.car.2.1 _ (D.sub hmem)
  obtain ⟨R, hbr⟩ := later_ok D.reg hG hrd.1 q0 (D.lt q)
  have e1 : X.reword (.adjacent h h') q = _ := reword_tw X q
  set a := X.V .left 0 q - X.W q with had
  set β := X.V .right 0 q - X.W q with hβd
  have ho := hrd.1
  have ho' : (tw h h' a β).ordered := by rw [← e1]; exact ho
  have ha0 : a ≤ 0 := ho'.2.1 ⟨0, by simp [tw]⟩
  have hβ0 : 0 ≤ β := ho'.2.2.2 ⟨0, by simp [tw]⟩
  have ha : a < 0 := lt_of_le_of_ne ha0 fun e => by
    have := ((tip_marks D.reg (D.lt q)).1 ⟨0, by simp [Word.adjacent]⟩ (sub_eq_zero.1 e)).1
    exact (show (0:ℝ) < (X.η q).im from hqH).ne' this
  have har : -(r:ℝ) < a := hl1 ⟨q3, hj2.le⟩
  have hL := D.good.timeL j q hq.symm q0 (D.lt q) r hr a β e1 har
  obtain ⟨w1, w2⟩ := small_drive D.reg (D.lt T) (by positivity : 0 < Q/1000) hsm
  have hbs : ∀ p ≤ T - q, ‖(later X (.adjacent h h') q).η p‖ < (r:ℝ)/4 := fun p hp => by
    have h3 := later_small R (m := 14 * (Q/1000)) (u := T - q) (D.lt _) (fun p hp => ?_) ?_ hp
    · refine h3.trans_lt ?_; linarith
    · have h4 := w1 (q + p) ((add_le_add_right hp q).trans e2.le)
      have h5 := w1 q hj2.le
      rw [abs_le] at h4 h5 ⊢
      exact ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
    · refine (Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 (tsub_le_self : T - q ≤ T))).trans (w2.trans ?_)
      linarith
  have H := go (z := z) D.mark D.sub D.cln D.hh D.hh' D.reg D.life D.clk R hbr hmem ha0 hβ0 hr hL
    (fun y hy hy1 => by
      have := unzip_le D.reg (D.lt T) (by positivity : 0 < Q/1000) hsm hj2.le hy
      linarith) hf u0 hbs
  have hp : X.liftedFuture q = (later X (.adjacent h h') q).path := N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  rw [hp, e1] at hmem
  rw [e1] at hbr
  obtain ⟨x, hx, ex⟩ := D.tip_beyond R (u := T - q) hbr hmem ha hβ0 (by rw [e2]; exact hV)
  have hxr : |x| < r := by
    have := hbs (T - q) le_rfl
    rw [ex, Complex.norm_real, Real.norm_eq_abs] at this; linarith
  rw [e2] at H
  refine ⟨θ q, ⟨by rw [← hT₁]; exact D.clk.mono q2, D.clk.mono hj2⟩, nw h h' r a β, H.mono le_rfl fun N F C v hJ => ?_⟩
  obtain ⟨y, hy, j1, j2, j3⟩ := hJ
  rw [ex] at j1
  obtain ⟨l1, l2, l3, l4⟩ := lands_of (h := h) (h' := h') hr hx hxr ha hβ0 (OnePoint.coe_injective j1)
  rw [l1] at j2 j3
  exact ⟨_, l2, l3, l4, j2, by rw [D.clk.run]; exact j3⟩

end Dat

end IGBlueprint.Lib.N72_4Fin.Use
