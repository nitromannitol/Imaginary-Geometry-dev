import IGBlueprint.Lib.N21_1PairMarkedPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

set_option maxHeartbeats 500000 in
/-- In the marked system, common initial angles and zero adjacent gaps
control the full state difference by the sum of the widths. The driver
minus the first gap is an integrated adjacent force coordinate, while
each additional angle has uniformly bounded speed. -/
theorem marked_corner_geometry {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {R : ℝ → ℝ} (hRc : Continuous R) (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) (dr : MarkedPairDrifts ι)
    {B : Angle} {V W : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r R dr B V T) (h' : MarkedPairPath q μ l r R dr B W T)
    (hV : Continuous V) (hW : Continuous W) (h0 : V 0=W 0)
    (hx0 : (V 0).1=0) (hy0 : (V 0).2.1=0) (t : ℝ≥0) (ht : t ≤ T) :
    Real.sqrt (8*(t:ℝ)) ≤ (V t).1+(V t).2.1 ∧
    Real.sqrt (8*(t:ℝ)) ≤ (W t).1+(W t).2.1 ∧
    ‖V t-W t‖ ≤ (1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*((V t).1+(V t).2.1+((W t).1+(W t).2.1)) := by
  let v := V t
  let w := W t
  let s := v.1+v.2.1
  let s' := w.1+w.2.1
  have hn := h.nonneg t ht
  have hn' := h'.nonneg t ht
  have hs : 0 ≤ s := add_nonneg hn.1 hn.2
  have hs' : 0 ≤ s' := add_nonneg hn'.1 hn'.2
  have hg := (h.width_growth hq hV hRc hRp t ht).1
  have hg' := (h'.width_growth hq hW hRc hRp t ht).1
  rw [← h0,hx0,hy0,add_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add] at hg'
  rw [hx0,hy0,add_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add] at hg
  have htS : Real.sqrt (8*(t:ℝ)) ≤ s := Real.sqrt_le_iff.2 ⟨hs,hg⟩
  have htS' : Real.sqrt (8*(t:ℝ)) ≤ s' := Real.sqrt_le_iff.2 ⟨hs',hg'⟩
  refine ⟨htS,htS',?_⟩
  let I (U : ℝ≥0 → MarkedPairState ι) := ∫ u in (0:ℝ)..t, 2/(U u.toNNReal).1+R (U u.toNNReal).1
  let J (U : ℝ≥0 → MarkedPairState ι) := ∫ u in (0:ℝ)..t, 2/(U u.toNNReal).2.1+R (U u.toNNReal).2.1
  have hIJ (U : ℝ≥0 → MarkedPairState ι) (hu : MarkedPairPath q μ l r R dr B U T) :
      0 ≤ I U ∧ 0 ≤ J U := by
    constructor
    · apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
      filter_upwards [(hu.restrict ht).pos] with u hu'
      exact (one_div_nonneg.2 hu'.1.le).trans (hRp _ hu'.1)
    · apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
      filter_upwards [(hu.restrict ht).pos] with u hu'
      exact (one_div_nonneg.2 hu'.2.le).trans (hRp _ hu'.2)
  have hin := hIJ V h
  have hin' := hIJ W h'
  have he (U : ℝ≥0 → MarkedPairState ι) (hu : MarkedPairPath q μ l r R dr B U T)
      (hU : (U 0).1=0 ∧ (U 0).2.1=0) :
      (U t).1+(U t).2.1=I U+J U ∧ (U t).2.2.1=(U 0).2.2.1+(U t).1-I U := by
    obtain ⟨hx,hy,hw,-⟩ := hu.eq t ht
    change (U t).1=(U 0).1+Real.sqrt q*B t+q*μ*t+(1+r/2)*I U-l/2*J U+∫ u in (0:ℝ)..t, dr.driver (U u.toNNReal) at hx
    change (U t).2.1=(U 0).2.1-Real.sqrt q*B t-q*μ*t+(1+l/2)*J U-r/2*I U-∫ u in (0:ℝ)..t, dr.driver (U u.toNNReal) at hy
    change (U t).2.2.1=(U 0).2.2.1+Real.sqrt q*B t+q*μ*t+r/2*I U-l/2*J U+∫ u in (0:ℝ)..t, dr.driver (U u.toNNReal) at hw
    rw [hU.1] at hx
    rw [hU.2] at hy
    exact ⟨by linarith,by linarith⟩
  have h1 := he V h ⟨hx0,hy0⟩
  have h2 := he W h' ⟨by rw [← h0,hx0],by rw [← h0,hy0]⟩
  have hangle : |v.2.2.1-w.2.2.1| ≤ s+s' := by
    dsimp [v,w,s,s']
    rw [h1.2,h2.2,h0]
    apply abs_le.2
    constructor <;> linarith [hin.1,hin.2,hin'.1,hin'.2,h1.1,h2.1,hn.1,hn.2,hn'.1,hn'.2]
  have hgapX : |v.1-w.1| ≤ s+s' := by
    apply abs_le.2
    dsimp [v,w,s,s']
    constructor <;> linarith [hn.1,hn.2,hn'.1,hn'.2]
  have hgapY : |v.2.1-w.2.1| ≤ s+s' := by
    apply abs_le.2
    dsimp [v,w,s,s']
    constructor <;> linarith [hn.1,hn.2,hn'.1,hn'.2]
  have hmarkIntegral (U : ℝ≥0 → MarkedPairState ι) :
      ‖∫ u in (0:ℝ)..t, dr.marks (U u.toNNReal)‖ ≤ (dr.Mmarks:ℝ)*t := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (f := fun u => dr.marks (U u.toNNReal)) (C := (dr.Mmarks:ℝ)) (fun u _ => dr.marks_bound (U u.toNNReal))
    simpa only [sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)] using hh
  have hmarks : ‖v.2.2.2-w.2.2.2‖ ≤ 2*(dr.Mmarks:ℝ)*t := by
    dsimp [v,w]
    rw [(h.eq t ht).2.2.2,(h'.eq t ht).2.2.2,h0,add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith [hmarkIntegral V,hmarkIntegral W])
  have htd : (t:ℝ) ≤ (1+(T:ℝ))*(s+s') := by
    have hq' : (t:ℝ)^2 ≤ (1+(T:ℝ))^2*s^2 := by
      calc
        _ ≤ (T:ℝ)*(t:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht) t.2]
        _ ≤ (8*(1+(T:ℝ))^2)*(t:ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (T:ℝ),T.2]) t.2
        _ = (1+(T:ℝ))^2*(8*(t:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    have hh : (t:ℝ) ≤ (1+(T:ℝ))*s := by
      apply le_of_sq_le_sq
      · simpa only [mul_pow] using hq'
      · positivity
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs') (by positivity))
  have hcoef : 0 ≤ 2*(dr.Mmarks:ℝ)*(1+(T:ℝ)) := by positivity
  have hsmall : s+s' ≤ (1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*(s+s') := by nlinarith [mul_nonneg hcoef (add_nonneg hs hs')]
  apply norm_prod_le_iff.2
  refine ⟨hgapX.trans hsmall,norm_prod_le_iff.2 ⟨hgapY.trans hsmall,norm_prod_le_iff.2 ⟨hangle.trans hsmall,?_⟩⟩⟩
  exact hmarks.trans ((mul_le_mul_of_nonneg_left htd (by positivity : 0 ≤ 2*(dr.Mmarks:ℝ))).trans (by nlinarith))

end IGBlueprint.Lib.N21_1Pair
