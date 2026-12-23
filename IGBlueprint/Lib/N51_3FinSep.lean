import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N59_2FinCover

/-!
# Node 51.3: separation of two boundary points

`no_cross`: a connected compact set in the closed upper half-plane without zero which contains a positive and a negative number separates
zero from infinity in the upper half-plane. `collar`: two boundary points which bound an interval without points of a closed set lie at one
component off this set. `crossing`: a connected closed set with the start and with a point between two boundary points separates them.
The coordinate of a boundary point `v` is `sg v`, minus its inverse; the closing has the coordinate zero, the start the coordinate infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo

/-! ### In the plane -/

theorem log_upper : ContinuousOn Complex.log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases h : z ∈ Complex.slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h1 : z.re < 0 := lt_of_le_of_ne h.1 fun e => hz.2 (Complex.ext e h.2)
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero h1 h.2).mono fun w hw => hw.1

theorem no_cross {B W : Set ℂ} (hB : IsCompact B) (hpre : IsPreconnected B) (hsub : B ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}) {p n : ℝ} (hp : 0 < p)
    (hpB : (p : ℂ) ∈ B) (hn : n < 0) (hnB : (n : ℂ) ∈ B) (hW : IsPreconnected W) (hWB : ∀ z ∈ W, 0 < z.im ∧ z ∉ B) (h0 : (0:ℂ) ∈ closure W)
    (hinf : ∀ R : ℝ, ∃ z ∈ W, R < ‖z‖) : False := by
  -- the arc in the lower half-plane
  set r : ℝ → ℝ := fun t => p + t * (-n - p) with hr
  have hrpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < r t := by
    intro t ht
    have : r t = (1 - t) * p + t * (-n) := by simp only [hr]; ring
    rw [this]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; linarith
    · have h1 := mul_pos h (neg_pos.2 hn)
      have h2 := mul_nonneg (sub_nonneg.2 ht.2) hp.le
      linarith
  set γ : ℝ → ℂ := fun t => (r t : ℂ) * Complex.exp (-(Real.pi * t : ℝ) * Complex.I) with hγ
  have hγc : Continuous γ := by simp only [hγ, hr]; fun_prop
  have hγ0 : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 0 := fun t ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hrpos t ht).ne') (Complex.exp_ne_zero _)
  have hγim : ∀ t ∈ Icc (0:ℝ) 1, (γ t).im ≤ 0 := by
    intro t ht
    have e : γ t = (r t : ℂ) * Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) := by simp only [hγ]; push_cast; rfl
    rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2)
    nlinarith [hrpos t ht]
  have g0 : γ 0 = p := by simp [hγ, hr]
  have g1 : γ 1 = n := by
    have e : γ 1 = ((-n : ℝ) : ℂ) * Complex.exp (-(Real.pi * Complex.I)) := by simp only [hγ, hr]; push_cast; ring_nf
    rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]; push_cast; ring
  set Λ := γ '' Icc 0 1 with hΛ
  have hΛc : IsCompact Λ := isCompact_Icc.image hγc
  set K := B ∪ Λ with hK
  have hKc : IsCompact K := hB.union hΛc
  have h0K : (0:ℂ) ∉ K := by
    rintro (h | ⟨t, ht, h⟩)
    · exact (hsub h).2 rfl
    · exact hγ0 t ht h
  have hWK : ∀ z ∈ W, z ∉ K := by
    rintro z hz (h | ⟨t, ht, rfl⟩)
    · exact (hWB z hz).2 h
    · linarith [(hWB _ hz).1, hγim t ht]
  -- zero and a far point are at one component off `K`
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨b, hbW, hb⟩ := hinf R
  have hab : b ∈ connectedComponentIn Kᶜ 0 := by
    have h1 : IsPreconnected (insert 0 W) := hW.subset_closure (subset_insert _ _) (insert_subset h0 subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert _ _) (insert_subset h0K fun z hz => hWK z hz) (mem_insert_of_mem _ hbW)
  obtain ⟨L1, hL1, e1⟩ := hasLogOn_of_not_separates hKc hab
  obtain ⟨L2, hL2, e2⟩ := N49_3Fin.log_far (Q := K) (b := b) fun z hz => (hR z hz).trans_lt hb
  have hbK := hWK b hbW
  set L : ℂ → ℂ := fun z => L1 z + L2 z with hLdef
  have hL : ContinuousOn L K := hL1.add hL2
  have eL : ∀ z ∈ K, Complex.exp (L z) = z := by
    intro z hz
    have : z - b ≠ 0 := sub_ne_zero.2 fun e => hbK (e ▸ hz)
    simp only [hLdef]
    rw [Complex.exp_add, e1 z hz, e2 z hz]
    show (z - 0) / (z - b) * (z - b) = z
    rw [sub_zero, div_mul_cancel₀ _ this]
  -- on `B`
  have c1 := N29_5Fin.const_of_exp_one hpre (d := fun z => L z - Complex.log z) ((hL.mono subset_union_left).sub (log_upper.mono hsub))
    (fun z hz => by rw [Complex.exp_sub, eL z (Or.inl hz), Complex.exp_log (hsub hz).2, div_self (hsub hz).2]) hpB hnB
  -- on the arc
  have c2 := N29_5Fin.const_of_exp_one (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    (d := fun t => L (γ t) - ((Real.log (r t) : ℝ) + -(Real.pi * t : ℝ) * Complex.I))
    ((hL.comp hγc.continuousOn fun t ht => Or.inr (mem_image_of_mem _ ht)).sub
      (((Complex.continuous_ofReal.comp_continuousOn (Continuous.continuousOn (by fun_prop) |>.log fun t ht => (hrpos t ht).ne'))).add
        (Continuous.continuousOn (by fun_prop))))
    (fun t ht => by
      rw [Complex.exp_sub, eL _ (Or.inr (mem_image_of_mem _ ht)), Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hrpos t ht)]
      exact div_self (hγ0 t ht)) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [g0, g1] at c2
  have r0 : r 0 = p := by simp [hr]
  have r1 : r 1 = -n := by simp only [hr]; ring
  have l1 : Complex.log (p : ℂ) = (Real.log p : ℝ) := (Complex.ofReal_log hp.le).symm
  have l2 : Complex.log (n : ℂ) = (Real.log (-n) : ℝ) + Real.pi * Complex.I := by
    rw [Complex.log, Complex.arg_ofReal_of_neg hn, Complex.norm_real, Real.norm_of_nonpos hn.le]
  rw [r0, r1] at c2
  simp only [l1, l2] at c1
  have h3 : (Real.pi : ℂ) * Complex.I = 0 := by
    push_cast at c1 c2
    linear_combination (1/2 : ℂ) * c1 - (1/2 : ℂ) * c2
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero h3

/-! ### On the sphere -/

/-- The boundary point with the coordinate `x`. -/
def bd (x : ℝ) : Sph := exchange (realPt x)

/-- The coordinate of a boundary point. -/
def sg (v : Sph) : ℝ := (N59_2Fin.wc v).re

theorem bd_ne (x : ℝ) : bd x ≠ pt 0 := fun h => by
  have h1 : realPt x = pole := (N10_8Fin.exch_eq_zero (p := realPt x)).1 h
  exact OnePoint.coe_ne_infty _ h1

theorem exch_bd (x : ℝ) : exchange (bd x) = realPt x := N3_2.exchange_exchange _

theorem sg_bd (x : ℝ) : sg (bd x) = x := by
  unfold sg N59_2Fin.wc
  rw [exch_bd]; exact Complex.ofReal_re x

theorem cont_bd : Continuous bd :=
  N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem bd_inj : Function.Injective bd := fun x y h => by rw [← sg_bd x, h, sg_bd]

theorem bd_zero : bd 0 = pole := N17_2Ends.exchange_pt_zero

theorem bd_mem (x : ℝ) : bd x ∈ frontier half := by
  rw [N17_2Far.isOpen_half.frontier_eq]
  refine ⟨N16_1Fin.mob_exchange.closed (N9_8.realPt_mem_closure_half x), fun h => ?_⟩
  have := N16_1Fin.mob_exchange.half.mapsTo h
  rw [exch_bd] at this
  exact N7_3Fin.realPt_not_half x this

theorem bd_sg {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) : bd (sg v) = v := by
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨r, rfl⟩
  · unfold sg; rw [N59_2Fin.wc_pole]; exact bd_zero
  · have hr : r ≠ 0 := by rintro rfl; exact h0 rfl
    have e : pt (r : ℂ) = bd (-r⁻¹) := by
      unfold bd
      rw [DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hr)), inv_neg, neg_neg, inv_inv]; rfl
    rw [e, sg_bd]

theorem sg_pole : sg pole = 0 := by rw [← bd_zero, sg_bd]

theorem sg_eq_zero {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) : sg v = 0 ↔ v = pole := by
  constructor
  · intro h; rw [← bd_sg hv h0, h, bd_zero]
  · rintro rfl; exact sg_pole

/-- **The collar.** -/
theorem collar {F : Set Sph} (hF : IsClosed F) {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, bd x ∉ F) :
    ∃ W ⊆ half \ F, IsPreconnected W ∧ W.Nonempty ∧ ∀ x ∈ Icc a b, bd x ∈ closure W := by
  set G : Set ℂ := {z | exchange (pt z) ∈ F} with hG
  have hce : Continuous fun z : ℂ => exchange (pt z) := N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe
  have hGo : IsOpen Gᶜ := (hF.preimage hce).isOpen_compl
  set J : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc a b with hJ
  have hJc : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hJG : J ⊆ Gᶜ := by rintro _ ⟨x, hx, rfl⟩ hx'; exact h x hx hx'
  obtain ⟨δ, hδ, hd⟩ := hJc.exists_cthickening_subset_open hGo hJG
  set V : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) '' (Icc a b ×ˢ Ioo 0 δ) with hV
  have hVsub : ∀ z ∈ V, 0 < z.im ∧ z ∉ G := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨by simpa using hy.1, hd ?_⟩
    refine mem_cthickening_of_dist_le _ (x : ℂ) _ _ (mem_image_of_mem _ hx) ?_
    simp only [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
    exact hy.2.le
  refine ⟨(fun z : ℂ => exchange (pt z)) '' V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨N16_1Fin.mob_exchange.half.mapsTo (N6_6.pt_mem_half (hVsub z hz).1), (hVsub z hz).2⟩
  · refine IsPreconnected.image ?_ _ hce.continuousOn
    exact ((isPreconnected_Icc).prod isPreconnected_Ioo).image _ (Continuous.continuousOn (by fun_prop))
  · refine Nonempty.image _ (Nonempty.image _ ?_)
    exact (nonempty_Icc.2 hab).prod (nonempty_Ioo.2 hδ)
  · intro x hx
    have h1 : (x : ℂ) ∈ closure V := by
      have h2 : Continuous fun y : ℝ => (x : ℂ) + y * Complex.I := by fun_prop
      have h3 : (0:ℝ) ∈ closure (Ioo 0 δ) := by rw [closure_Ioo hδ.ne]; exact left_mem_Icc.2 hδ.le
      have h4 := map_mem_closure h2 h3 (t := V) fun y hy => ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      simpa using h4
    exact map_mem_closure (f := fun z : ℂ => exchange (pt z)) hce h1 (mapsTo_image _ _)

/-- The chart which sends `bd a` to zero and `bd b` to the closing. -/
def swing (a b : ℝ) : SphereMap := translate ((-1 : ℝ) : ℂ) ∘ dilation (b - a) ∘ exchange ∘ translate ((-b : ℝ) : ℂ) ∘ exchange

theorem mob_swing {a b : ℝ} (hab : a < b) : N16_1Fin.Mob (swing a b) :=
  (N16_1Fin.mob_translate _).comp ((N16_1Fin.mob_dilation (sub_pos.2 hab)).comp
    (N16_1Fin.mob_exchange.comp ((N16_1Fin.mob_translate _).comp N16_1Fin.mob_exchange)))

theorem swing_zero (a b : ℝ) : swing a b (pt 0) = pt ((-1 : ℝ) : ℂ) := by
  simp only [swing, Function.comp_apply]
  rw [N17_2Ends.exchange_pt_zero, N16_1Fin.translate_pole, N17_2Ends.exchange_pole, N16_1Fin.dilation_pt', N16_1Fin.translate_pt]
  congr 1; ring

theorem swing_b (a b : ℝ) : swing a b (bd b) = pole := by
  simp only [swing, Function.comp_apply]
  have e : translate ((-b : ℝ) : ℂ) (realPt b) = pt 0 := by
    unfold realPt; rw [N16_1Fin.translate_pt]; congr 1; push_cast; ring
  rw [exch_bd, e, N17_2Ends.exchange_pt_zero]; rfl

theorem swing_bd {a b x : ℝ} (hx : x ≠ b) : swing a b (bd x) = pt (((x - a) / (b - x) : ℝ) : ℂ) := by
  simp only [swing, Function.comp_apply]
  have e : translate ((-b : ℝ) : ℂ) (realPt x) = realPt (x - b) := by
    unfold realPt; rw [N16_1Fin.translate_pt]; congr 1; push_cast; ring
  have h1 : b - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h2 : x - b ≠ 0 := sub_ne_zero.2 hx
  rw [exch_bd, e, DefectA03.exchange_realPt h2]
  unfold realPt
  rw [N16_1Fin.dilation_pt', N16_1Fin.translate_pt, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 2
  rw [show x - b = -(b - x) by ring, inv_neg, neg_neg]
  field_simp; ring

/-- **The crossing.** A connected closed set with the start and with a point between two boundary points separates them. -/
theorem crossing {B W : Set Sph} (hB : IsClosed B) (hpre : IsPreconnected B) (hsub : B ⊆ closure half) {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (h0 : pt 0 ∈ B) (hx : bd x ∈ B) (ha : bd a ∉ B) (hb : bd b ∉ B) (hW : IsPreconnected W) (hWB : W ⊆ half \ B)
    (haW : bd a ∈ closure W) (hbW : bd b ∈ closure W) : False := by
  have hab := hax.trans hxb
  have hm := mob_swing hab
  set Ψ := swing a b with hΨ
  have hsa : Ψ (bd a) = pt 0 := by rw [hΨ, swing_bd hab.ne]; simp
  have hsb : Ψ (bd b) = pole := swing_b a b
  have hpB : ∀ q ∈ B, Ψ q ≠ pole := fun q hq e => hb (hm.bij.1 (e.trans hsb.symm) ▸ hq)
  have hv : ∀ q, Ψ q ≠ pole → pt (value (Ψ q)) = Ψ q := fun q h => N4_5.pt_value' h
  have hcv : ContinuousOn (fun q => value (Ψ q)) {q | Ψ q ≠ pole} := fun q hq =>
    ((N4_5.continuousAt_value hq).comp hm.cont.continuousAt).continuousWithinAt
  have hpW : ∀ q ∈ W, Ψ q ≠ pole := fun q hq => N16_1Fin.half_ne_pole (hm.half.mapsTo (hWB hq).1)
  refine no_cross (B := (fun q => value (Ψ q)) '' B) (W := (fun q => value (Ψ q)) '' W) (p := (x - a) / (b - x)) (n := -1)
    (hB.isCompact.image_of_continuousOn (hcv.mono hpB)) (hpre.image _ (hcv.mono hpB)) ?_ (div_pos (by linarith) (by linarith))
    ⟨bd x, hx, ?_⟩ (by norm_num) ⟨pt 0, h0, ?_⟩ (hW.image _ (hcv.mono hpW)) ?_ ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨N6_3Fin.closure_half_coe ?_, fun e => ?_⟩
    · rw [hv q (hpB q hq)]; exact hm.closed (hsub hq)
    · have h1 := hv q (hpB q hq)
      have e : value (Ψ q) = 0 := e
      rw [e, ← hsa] at h1
      exact ha (hm.bij.1 h1 ▸ hq)
  · show value (Ψ (bd x)) = _
    rw [hΨ, swing_bd hxb.ne]; rfl
  · show value (Ψ (pt 0)) = _
    rw [hΨ, swing_zero]; rfl
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨N6_6.mem_of_pt_mem_half (by rw [hv q (hpW q hq)]; exact hm.half.mapsTo (hWB hq).1), ?_⟩
    rintro ⟨q', hq', e⟩
    have h1 := hv q (hpW q hq)
    have e : value (Ψ q') = value (Ψ q) := e
    rw [← e, hv q' (hpB q' hq')] at h1
    exact (hWB hq).2 (hm.bij.1 h1 ▸ hq')
  · have h1 : ContinuousAt (fun q => value (Ψ q)) (bd a) :=
      (N4_5.continuousAt_value (by rw [hsa]; exact OnePoint.coe_ne_infty _)).comp hm.cont.continuousAt
    have h2 := h1.continuousWithinAt.mem_closure_image haW
    rw [hsa] at h2; exact h2
  · intro R
    set V : Set Sph := (pt '' closedBall 0 R)ᶜ with hV
    have hVo : IsOpen V := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have h1 : bd b ∈ Ψ ⁻¹' V := by
      rw [mem_preimage, hsb]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h
    obtain ⟨q, hq, hqW⟩ := mem_closure_iff.1 hbW _ (hVo.preimage hm.cont) h1
    refine ⟨_, mem_image_of_mem _ hqW, ?_⟩
    by_contra! h2
    exact hq ⟨value (Ψ q), mem_closedBall_zero_iff.2 h2, hv q (hpW q hqW)⟩

end IGBlueprint.Lib.N51_3Fin
