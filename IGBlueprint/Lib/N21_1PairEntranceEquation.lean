import IGBlueprint.Lib.N21_1PairEntranceIntegrals

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- Once the reciprocal primitives are integrable on the full finite
clock, the exact positive-cut equations extend to the initial corner
by continuity of their integrated primitives. -/
theorem marked_pair_of_positive_cuts {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι}
    (hV : Continuous V) (hB : Continuous B) (hB0 : B 0=0)
    (hRc : Continuous R) (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {T : ℝ≥0} {a : ℕ → ℝ≥0} (haT : ∀ n, a n ≤ T)
    (hanti : Antitone a) (halim : Tendsto a atTop (𝓝 0))
    (h0 : 0 ≤ (V 0).1 ∧ 0 ≤ (V 0).2.1)
    (h : ∀ n, MarkedPairPath q μ l r R dr (fun s => B (a n+s)-B (a n))
      (fun s => V (a n+s)) (T-a n)) :
    MarkedPairPath q μ l r R dr B V T := by
  obtain ⟨hn,hpos,hxi,hyi⟩ := marked_positive_cuts_integrable hV hRc hRp haT hanti halim h0 h
  let f (t : ℝ≥0) := 2/(V t).1+R (V t).1
  let g (t : ℝ≥0) := 2/(V t).2.1+R (V t).2.1
  let k (t : ℝ≥0) := dr.driver (V t)
  let v (t : ℝ≥0) := dr.marks (V t)
  let I (t : ℝ≥0) := ∫ u in (0:ℝ)..min t T, f u.toNNReal
  let J (t : ℝ≥0) := ∫ u in (0:ℝ)..min t T, g u.toNNReal
  let K (t : ℝ≥0) := ∫ u in (0:ℝ)..t, k u.toNNReal
  let L (t : ℝ≥0) := ∫ u in (0:ℝ)..t, v u.toNNReal
  have hf : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 T := by
    simp only [f,div_eq_mul_inv]
    have hr : IntervalIntegrable (fun u : ℝ => R (V u.toNNReal).1) volume 0 T :=
      (hRc.comp (hV.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
    exact (hxi.const_mul 2).add hr
  have hg : IntervalIntegrable (fun u : ℝ => g u.toNNReal) volume 0 T := by
    simp only [g,div_eq_mul_inv]
    have hr : IntervalIntegrable (fun u : ℝ => R (V u.toNNReal).2.1) volume 0 T :=
      (hRc.comp (hV.snd.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
    exact (hyi.const_mul 2).add hr
  have hprimF : IsPrim (fun u : ℝ => ∫ t in (0:ℝ)..min u.toNNReal T,f t.toNNReal)
      (cutAt T (posDens fun u => f u.toNNReal)) := by
    apply isPrim_stopPath_local (F := fun t => ∫ u in (0:ℝ)..t,f u.toNNReal) hf
    intro t _; simp
  have hprimG : IsPrim (fun u : ℝ => ∫ t in (0:ℝ)..min u.toNNReal T,g t.toNNReal)
      (cutAt T (posDens fun u => g u.toNNReal)) := by
    apply isPrim_stopPath_local (F := fun t => ∫ u in (0:ℝ)..t,g u.toNNReal) hg
    intro t _; simp
  have hIc : Continuous I := by
    have he : I=(fun u : ℝ => ∫ t in (0:ℝ)..min u.toNNReal T,f t.toNNReal) ∘ NNReal.toReal := by
      funext t; simp only [I,Function.comp_apply,Real.toNNReal_coe]
    rw [he]
    exact hprimF.continuous.comp NNReal.continuous_coe
  have hJc : Continuous J := by
    have he : J=(fun u : ℝ => ∫ t in (0:ℝ)..min u.toNNReal T,g t.toNNReal) ∘ NNReal.toReal := by
      funext t; simp only [J,Function.comp_apply,Real.toNNReal_coe]
    rw [he]
    exact hprimG.continuous.comp NNReal.continuous_coe
  have hkc : Continuous k := dr.driver_lip.continuous.comp hV
  have hvc : Continuous v := dr.marks_lip.continuous.comp hV
  have hKc : Continuous K := (intervalIntegral.continuous_primitive
    (fun a b => (hkc.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hLc : Continuous L := (intervalIntegral.continuous_primitive
    (fun a b => (hvc.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe
  let M (t : ℝ≥0) := Real.sqrt q*B t+q*μ*t+K t
  let G (t : ℝ≥0) : MarkedPairState ι :=
    (M t+(1+r/2)*I t-l/2*J t,(-M t+(1+l/2)*J t-r/2*I t,
      (M t+r/2*I t-l/2*J t,L t)))
  have hMc : Continuous M := ((continuous_const.mul hB).add (continuous_const.mul NNReal.continuous_coe)).add hKc
  have hGc : Continuous G :=
    ((hMc.add (continuous_const.mul hIc)).sub (continuous_const.mul hJc)).prodMk
      (((hMc.neg.add (continuous_const.mul hJc)).sub (continuous_const.mul hIc)).prodMk
        (((hMc.add (continuous_const.mul hIc)).sub (continuous_const.mul hJc)).prodMk hLc))
  let E (t : ℝ≥0) := V t-G t
  have hEc : Continuous E := hV.sub hGc
  have hE0 : E 0=V 0 := by
    simp [E,G,M,I,J,K,L,hB0]
  have hsplit (z : ℝ≥0 → ℝ) (hi : IntervalIntegrable (fun u : ℝ => z u.toNNReal) volume 0 T)
      (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) :
      (∫ u in (0:ℝ)..(t-s:ℝ≥0), z (s+u.toNNReal)) =
        (∫ u in (0:ℝ)..t, z u.toNNReal)-∫ u in (0:ℝ)..s, z u.toNNReal := by
    have hi' : IntervalIntegrable (fun u : ℝ => z u.toNNReal) volume 0 (s+(t-s):ℝ≥0) := by
      rw [add_tsub_cancel_of_le hst]
      apply hi.mono_set
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
    have hh := integral_split_shift (a := s) (s := t-s) hi'
    rw [add_tsub_cancel_of_le hst] at hh
    linarith
  have hcutEq (t : ℝ≥0) (ht : t ≤ T) (n : ℕ) (hn : a n ≤ t) : E t=E (a n) := by
    let s := a n
    let b := t-s
    have hs : s+b=t := add_tsub_cancel_of_le hn
    have hb : b ≤ T-s := tsub_le_tsub_right ht s
    have hsT : s ≤ T := haT n
    have hIeq : (∫ u in (0:ℝ)..b, f (s+u.toNNReal))=I t-I s := by
      simp only [I,min_eq_left (NNReal.coe_le_coe.2 ht),min_eq_left (NNReal.coe_le_coe.2 hsT)]
      exact hsplit f hf s t hn ht
    have hJeq : (∫ u in (0:ℝ)..b, g (s+u.toNNReal))=J t-J s := by
      simp only [J,min_eq_left (NNReal.coe_le_coe.2 ht),min_eq_left (NNReal.coe_le_coe.2 hsT)]
      exact hsplit g hg s t hn ht
    have hKeq : (∫ u in (0:ℝ)..b, k (s+u.toNNReal))=K t-K s := by
      have hh := continuous_vector_integral_split hkc s b
      rw [hs] at hh
      change K t=K s+_ at hh
      linarith
    have hLeq : (∫ u in (0:ℝ)..b, v (s+u.toNNReal))=L t-L s := by
      have hh := continuous_vector_integral_split hvc s b
      rw [hs] at hh
      change L t=L s+_ at hh
      rw [hh]
      abel
    obtain ⟨hx,hy,hw,hz⟩ := (h n).eq b hb
    change (V (s+b)).1=(V (s+0)).1+Real.sqrt q*(B (s+b)-B s)+q*μ*b+
      (1+r/2)*(∫ u in (0:ℝ)..b, f (s+u.toNNReal))-l/2*(∫ u in (0:ℝ)..b, g (s+u.toNNReal))+
        ∫ u in (0:ℝ)..b, k (s+u.toNNReal) at hx
    change (V (s+b)).2.1=(V (s+0)).2.1-Real.sqrt q*(B (s+b)-B s)-q*μ*b+
      (1+l/2)*(∫ u in (0:ℝ)..b, g (s+u.toNNReal))-r/2*(∫ u in (0:ℝ)..b, f (s+u.toNNReal))-
        ∫ u in (0:ℝ)..b, k (s+u.toNNReal) at hy
    change (V (s+b)).2.2.1=(V (s+0)).2.2.1+Real.sqrt q*(B (s+b)-B s)+q*μ*b+
      r/2*(∫ u in (0:ℝ)..b, f (s+u.toNNReal))-l/2*(∫ u in (0:ℝ)..b, g (s+u.toNNReal))+
        ∫ u in (0:ℝ)..b, k (s+u.toNNReal) at hw
    change (V (s+b)).2.2.2=(V (s+0)).2.2.2+∫ u in (0:ℝ)..b, v (s+u.toNNReal) at hz
    rw [hs,add_zero,hIeq,hJeq,hKeq] at hx hy hw
    rw [hs,add_zero,hLeq] at hz
    have hbcoe : (b:ℝ)=(t:ℝ)-s := NNReal.coe_sub hn
    rw [hbcoe] at hx hy hw
    apply Prod.ext
    · change (V t).1-(G t).1=(V s).1-(G s).1
      dsimp only [G,M]
      rw [hx]; ring
    · apply Prod.ext
      · change (V t).2.1-(G t).2.1=(V s).2.1-(G s).2.1
        dsimp only [G,M]
        rw [hy]; ring
      · apply Prod.ext
        · change (V t).2.2.1-(G t).2.2.1=(V s).2.2.1-(G s).2.2.1
          dsimp only [G,M]
          rw [hw]; ring
        · change (V t).2.2.2-L t=(V s).2.2.2-L s
          rw [hz]; abel
  have hEq (t : ℝ≥0) (ht : t ≤ T) : V t=V 0+G t := by
    have hE : E t=E 0 := by
      by_cases hzero : t=0
      · rw [hzero]
      · have hlim := (hEc.continuousAt (x := 0)).tendsto.comp halim
        have he : ∀ᶠ n in atTop, E (a n)=E t :=
          (halim.eventually_lt_const (pos_iff_ne_zero.2 hzero)).mono fun n hn => (hcutEq t ht n hn.le).symm
        exact (tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds).symm
    rw [hE0] at hE
    exact sub_eq_iff_eq_add.1 hE
  refine ⟨hn,hpos,hxi,hyi,fun t ht => ?_⟩
  have he := hEq t ht
  refine ⟨?_,?_,?_,?_⟩
  · have hh := congrArg Prod.fst he
    simp only [Prod.fst_add,G,M,I,J,K,min_eq_left (NNReal.coe_le_coe.2 ht),f,g,k] at hh
    rw [hh]; ring
  · have hh := congrArg (fun v : MarkedPairState ι => v.2.1) he
    simp only [Prod.snd_add,Prod.fst_add,G,M,I,J,K,min_eq_left (NNReal.coe_le_coe.2 ht),f,g,k] at hh
    rw [hh]; ring
  · have hh := congrArg (fun v : MarkedPairState ι => v.2.2.1) he
    simp only [Prod.snd_add,Prod.fst_add,G,M,I,J,K,min_eq_left (NNReal.coe_le_coe.2 ht),f,g,k] at hh
    rw [hh]; ring
  · simpa only [Prod.snd_add,G,L,v] using congrArg (fun w : MarkedPairState ι => w.2.2.2) he

end IGBlueprint.Lib.N21_1Pair
