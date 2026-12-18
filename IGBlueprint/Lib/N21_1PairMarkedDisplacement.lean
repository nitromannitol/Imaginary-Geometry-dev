import IGBlueprint.Lib.N21_1PairReciprocalBounds

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- A single initial-width-independent modulus for the extended marked
state, expressed in terms of the oscillation of the scaled driving
noise and the elapsed original clock. -/
def markedDisplacementBound {ι : Type*} [Fintype ι] (q μ l r : ℝ)
    (dr : MarkedPairDrifts ι) (D t : ℝ) : ℝ :=
  let p := r+2
  let q' := l+2
  let c := max (l/q') 0
  let d := max (r/p) 0
  let C := |1+r/2|+|r/2|+|1+l/2|+|l/2|
  let M := D+(|q*μ|+(dr.Mdriver:ℝ)+5*C)*t
  let L := M+Real.sqrt (2*p*t)
  let S := M+Real.sqrt (2*q'*t)
  let A := (L+c*S)/(1-c*d)
  let B := (S+d*L)/(1-c*d)
  M+C*(2/p*A+2/q'*B)+(dr.Mmarks:ℝ)*t

theorem continuous_markedDisplacementBound {ι : Type*} [Fintype ι] (q μ l r : ℝ)
    (dr : MarkedPairDrifts ι) : Continuous (fun x : ℝ × ℝ => markedDisplacementBound q μ l r dr x.1 x.2) := by
  unfold markedDisplacementBound
  fun_prop

theorem markedDisplacementBound_zero {ι : Type*} [Fintype ι] (q μ l r : ℝ)
    (dr : MarkedPairDrifts ι) : markedDisplacementBound q μ l r dr 0 0=0 := by
  simp [markedDisplacementBound]

set_option maxHeartbeats 600000 in
/-- Uniform control of every gap, the driver and the additional force
angles on a finite window, even for vanishing initial width. -/
theorem marked_path_displacement {ι : Type*} [Fintype ι] {q μ l r D : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hD : 0 ≤ D)
    {R : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r R dr B V T) (hV : Continuous V) (hRc : Continuous R)
    (hRb : ∀ x, |R x| ≤ 5) (hB : ∀ s ≤ T, |Real.sqrt q*B s| ≤ D) :
    ‖V T-V 0‖ ≤ markedDisplacementBound q μ l r dr D T := by
  let p := r+2
  let q' := l+2
  let c := max (l/q') 0
  let d := max (r/p) 0
  let C := |1+r/2|+|r/2|+|1+l/2|+|l/2|
  let M := D+(|q*μ|+(dr.Mdriver:ℝ)+5*C)*(T:ℝ)
  let L := M+Real.sqrt (2*p*(T:ℝ))
  let S := M+Real.sqrt (2*q'*(T:ℝ))
  let A := (L+c*S)/(1-c*d)
  let J := (S+d*L)/(1-c*d)
  let X (s : ℝ≥0) := (V s).1
  let Y (s : ℝ≥0) := (V s).2.1
  let K (s : ℝ≥0) := ∫ u in (0:ℝ)..s, dr.driver (V u.toNNReal)
  have hp : 0 < p := by dsimp [p]; linarith
  have hq' : 0 < q' := by dsimp [q']; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := add_nonneg hM (Real.sqrt_nonneg _)
  have hS : 0 ≤ S := add_nonneg hM (Real.sqrt_nonneg _)
  have hc : 0 ≤ c := le_max_right _ _
  have hd : 0 ≤ d := le_max_right _ _
  have hcd : 0 < 1-c*d := sub_pos.2 (radial_cross_product_lt_one hl hr)
  have hA : 0 ≤ A := div_nonneg (add_nonneg hL (mul_nonneg hc hS)) hcd.le
  have hJ : 0 ≤ J := div_nonneg (add_nonneg hS (mul_nonneg hd hL)) hcd.le
  have hRint (Z : Angle) (s : ℝ≥0) :
      |∫ u in (0:ℝ)..s, R (Z u.toNNReal)| ≤ 5*(s:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s:ℝ))
      (f := fun u => R (Z u.toNNReal)) (C := 5) (fun u _ => by simpa only [Real.norm_eq_abs] using hRb (Z u.toNNReal))
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0 ≤ (s:ℝ) from s.2)] using h
  have hKint (s : ℝ≥0) : |K s| ≤ (dr.Mdriver:ℝ)*(s:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s:ℝ))
      (f := fun u => dr.driver (V u.toNNReal)) (C := dr.Mdriver)
      (fun u _ => by simpa only [Real.norm_eq_abs] using dr.driver_bound (V u.toNNReal))
    simpa only [K,Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0 ≤ (s:ℝ) from s.2)] using h
  have hNoise (s : ℝ≥0) (hs : s ≤ T) :
      |Real.sqrt q*B s+q*μ*s+K s| ≤ D+(|q*μ|+(dr.Mdriver:ℝ))*(T:ℝ) := by
    calc
      _ ≤ |Real.sqrt q*B s|+|q*μ*s|+|K s| := by
        linarith [abs_add_le (Real.sqrt q*B s+q*μ*s) (K s),abs_add_le (Real.sqrt q*B s) (q*μ*s)]
      _ ≤ D+(|q*μ|+(dr.Mdriver:ℝ))*(s:ℝ) := by
        rw [abs_mul (q*μ),abs_of_nonneg (show 0 ≤ (s:ℝ) from s.2)]
        nlinarith [hB s hs,hKint s]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs)
          (show 0 ≤ |q*μ|+(dr.Mdriver:ℝ) by positivity)
        linarith
  have hreg (s : ℝ≥0) (hs : s ≤ T) {a b : ℝ} (hab : |a|+|b| ≤ C) :
      |a*(∫ u in (0:ℝ)..s, R (X u.toNNReal))+b*(∫ u in (0:ℝ)..s, R (Y u.toNNReal))| ≤ 5*C*(T:ℝ) := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hRint X s) (abs_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left (hRint Y s) (abs_nonneg b)
    have h3 := mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ 5*(s:ℝ))
    have h4 := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (by positivity : 0 ≤ 5*C)
    nlinarith
  have hInput := h.toExtendedPairPath hq
  have hnoiseEq (s : ℝ≥0) : Real.sqrt q*(B s+K s/Real.sqrt q)=Real.sqrt q*B s+K s := by
    rw [mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne']
  have hN (s : ℝ≥0) (hs : s ≤ T) :
      -M ≤ Real.sqrt q*(B s+K s/Real.sqrt q)+q*μ*s+(1+r/2)*(∫ u in (0:ℝ)..s, R (X u.toNNReal))-
        l/2*(∫ u in (0:ℝ)..s, R (Y u.toNNReal)) := by
    rw [hnoiseEq]
    have hn := (abs_le.1 (hNoise s hs)).1
    have hr' := (abs_le.1 (hreg s hs (a := 1+r/2) (b := -(l/2))
      (by dsimp [C]; rw [abs_neg]; linarith [abs_nonneg (r/2),abs_nonneg (1+l/2)]))).1
    rw [neg_mul] at hr'
    dsimp [M]; linarith
  have hE (s : ℝ≥0) (hs : s ≤ T) :
      -M ≤ -Real.sqrt q*(B s+K s/Real.sqrt q)-q*μ*s+(1+l/2)*(∫ u in (0:ℝ)..s, R (Y u.toNNReal))-
        r/2*(∫ u in (0:ℝ)..s, R (X u.toNNReal)) := by
    rw [neg_mul,hnoiseEq]
    have hn := (abs_le.1 (hNoise s hs)).2
    have hr' := (abs_le.1 (hreg s hs (a := -(r/2)) (b := 1+l/2)
      (by dsimp [C]; rw [abs_neg]; linarith [abs_nonneg (1+r/2),abs_nonneg (l/2)]))).1
    rw [neg_mul] at hr'
    dsimp [M]; linarith
  have hrec : (∫ u in (0:ℝ)..T, p/X u.toNNReal) ≤ A ∧
      (∫ u in (0:ℝ)..T, q'/Y u.toNNReal) ≤ J :=
    extended_reciprocal_bound hl hr hM hInput hV.fst hV.snd.fst hRc hN hE
  let I₁ := ∫ u in (0:ℝ)..T, 2/X u.toNNReal+R (X u.toNNReal)
  let I₂ := ∫ u in (0:ℝ)..T, 2/Y u.toNNReal+R (Y u.toNNReal)
  have hI₁ : |I₁| ≤ 2/p*A+5*(T:ℝ) := by
    have he : I₁=2/p*(∫ u in (0:ℝ)..T, p/X u.toNNReal)+∫ u in (0:ℝ)..T, R (X u.toNNReal) := by
      unfold I₁
      have hxi : IntervalIntegrable (fun u : ℝ => 2*(X u.toNNReal)⁻¹) volume 0 T := h.intX.const_mul 2
      have hri : IntervalIntegrable (fun u : ℝ => R (X u.toNNReal)) volume 0 T :=
        (hRc.comp (hV.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
      rw [show (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal))=fun u => 2*(X u.toNNReal)⁻¹+R (X u.toNNReal) from funext fun u => by rw [div_eq_mul_inv],
        intervalIntegral.integral_add hxi hri]
      simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
      field_simp [hp.ne']
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/p),
      abs_of_nonneg (reciprocal_primitive_nonneg hp.le le_rfl (h.pos.mono fun _ h => h.1))]
    exact add_le_add (mul_le_mul_of_nonneg_left hrec.1 (by positivity)) (hRint X T)
  have hI₂ : |I₂| ≤ 2/q'*J+5*(T:ℝ) := by
    have he : I₂=2/q'*(∫ u in (0:ℝ)..T, q'/Y u.toNNReal)+∫ u in (0:ℝ)..T, R (Y u.toNNReal) := by
      unfold I₂
      have hyi : IntervalIntegrable (fun u : ℝ => 2*(Y u.toNNReal)⁻¹) volume 0 T := h.intY.const_mul 2
      have hri : IntervalIntegrable (fun u : ℝ => R (Y u.toNNReal)) volume 0 T :=
        (hRc.comp (hV.snd.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
      rw [show (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal))=fun u => 2*(Y u.toNNReal)⁻¹+R (Y u.toNNReal) from funext fun u => by rw [div_eq_mul_inv],
        intervalIntegral.integral_add hyi hri]
      simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
      field_simp [hq'.ne']
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/q'),
      abs_of_nonneg (reciprocal_primitive_nonneg hq'.le le_rfl (h.pos.mono fun _ h => h.2))]
    exact add_le_add (mul_le_mul_of_nonneg_left hrec.2 (by positivity)) (hRint Y T)
  let U := D+(|q*μ|+(dr.Mdriver:ℝ))*(T:ℝ)
  let E := C*(2/p*A+2/q'*J)+5*C*(T:ℝ)
  have hscalar {N a b : ℝ} (hn : |N| ≤ U) (ha : |a|+|b| ≤ C) :
      |N+a*I₁+b*I₂| ≤ U+E := by
    refine (abs_add_le _ _).trans ?_
    have h0 := abs_add_le N (a*I₁)
    simp only [abs_mul] at h0 ⊢
    have ha' : |a| ≤ C := (le_add_of_nonneg_right (abs_nonneg b)).trans ha
    have hb' : |b| ≤ C := (le_add_of_nonneg_left (abs_nonneg a)).trans ha
    have h1 := mul_le_mul_of_nonneg_left hI₁ (abs_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hI₂ (abs_nonneg b)
    have h3 := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ 2/p*A)
    have h4 := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 2/q'*J)
    have h5 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 5*(T:ℝ))
    dsimp [E]
    nlinarith
  have hNM : U+E+(dr.Mmarks:ℝ)*(T:ℝ)=markedDisplacementBound q μ l r dr D T := by
    dsimp [U,E,markedDisplacementBound,A,J,L,S,M,C,p,q',c,d]
    ring
  obtain ⟨hx,hy,hw,hz⟩ := h.eq T le_rfl
  change (V T).1=(V 0).1+Real.sqrt q*B T+q*μ*T+(1+r/2)*I₁-l/2*I₂+K T at hx
  change (V T).2.1=(V 0).2.1-Real.sqrt q*B T-q*μ*T+(1+l/2)*I₂-r/2*I₁-K T at hy
  change (V T).2.2.1=(V 0).2.2.1+Real.sqrt q*B T+q*μ*T+r/2*I₁-l/2*I₂+K T at hw
  have hMmark : ‖(V T).2.2.2-(V 0).2.2.2‖ ≤ (dr.Mmarks:ℝ)*(T:ℝ) := by
    rw [hz]
    simp only [add_sub_cancel_left]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (T:ℝ))
      (f := fun u => dr.marks (V u.toNNReal)) (C := dr.Mmarks) (fun u _ => dr.marks_bound _)
    simpa only [sub_zero,abs_of_nonneg (show 0 ≤ (T:ℝ) from T.2)] using h
  rw [← hNM]
  simp only [Prod.norm_def,Prod.sub_def,Real.norm_eq_abs,max_le_iff]
  have hU : 0 ≤ U := add_nonneg hD (mul_nonneg (add_nonneg (abs_nonneg _) dr.Mdriver.2) T.2)
  have hE : 0 ≤ E := add_nonneg (mul_nonneg hC (add_nonneg
    (mul_nonneg (div_nonneg (by norm_num) hp.le) hA)
    (mul_nonneg (div_nonneg (by norm_num) hq'.le) hJ)))
    (mul_nonneg (mul_nonneg (by norm_num) hC) T.2)
  have hpos : 0 ≤ U+E := add_nonneg hU hE
  refine ⟨?_,?_,?_,(hMmark.trans (le_add_of_nonneg_left hpos))⟩
  · have h := hscalar (N := Real.sqrt q*B T+q*μ*T+K T) (a := 1+r/2) (b := -(l/2))
      (hNoise T le_rfl) (by dsimp [C]; rw [abs_neg]; linarith [abs_nonneg (r/2),abs_nonneg (1+l/2)])
    have he : (V T).1-(V 0).1=Real.sqrt q*B T+q*μ*T+K T+(1+r/2)*I₁+(-(l/2))*I₂ := by
      rw [hx]; ring
    rw [he]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg dr.Mmarks.2 T.2))
  · have hn : |-(Real.sqrt q*B T+q*μ*T+K T)| ≤ U := by rw [abs_neg]; exact hNoise T le_rfl
    have h := hscalar (a := -(r/2)) (b := 1+l/2) hn
      (by dsimp [C]; rw [abs_neg]; linarith [abs_nonneg (1+r/2),abs_nonneg (l/2)])
    have he : (V T).2.1-(V 0).2.1=-(Real.sqrt q*B T+q*μ*T+K T)+(-(r/2))*I₁+(1+l/2)*I₂ := by
      rw [hy]; ring
    rw [he]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg dr.Mmarks.2 T.2))
  · have h := hscalar (N := Real.sqrt q*B T+q*μ*T+K T) (a := r/2) (b := -(l/2))
      (hNoise T le_rfl) (by dsimp [C]; rw [abs_neg]; linarith [abs_nonneg (1+r/2),abs_nonneg (1+l/2)])
    have he : (V T).2.2.1-(V 0).2.2.1=Real.sqrt q*B T+q*μ*T+K T+r/2*I₁+(-(l/2))*I₂ := by
      rw [hw]; ring
    rw [he]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg dr.Mmarks.2 T.2))

end IGBlueprint.Lib.N21_1Pair
