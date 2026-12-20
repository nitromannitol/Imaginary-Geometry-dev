import IGBlueprint.Lib.N21_1PairMarkedWindowRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Read a one-sided marked vector solution as an actual extended pair
when the initially large gap remains above its truncation level. -/
theorem markedPairPath_of_left_window {ι : Type*} [Fintype ι] {q μ l r : ℝ} {T : ℝ≥0}
    {rem c : ℝ → ℝ} (dr : MarkedPairDrifts ι) {ε : ℝ} (hε : 0 < ε)
    (hRc : Continuous rem) (hcc : Continuous c) (hc : ∀ y ≥ ε, c y=2/y+rem y)
    {B : Angle} {V : ℝ≥0 → MarkedPairState ι} (hV : Continuous V)
    (hX : ∀ t ≤ T, 0 ≤ (V t).1) (hY : ∀ t ≤ T, ε ≤ (V t).2.1)
    (hXi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T)
    (hXp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).1)
    (he : ∀ t ≤ T,
      (V t).1 = (V 0).1+Real.sqrt q*B t+(r+2)*(∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹)+
        ∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal) ∧
      (V t).2 = (V 0).2+B t • markedLeftNoise ι q+
        (∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹) • markedLeftSingular ι r+
        ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal)) :
    MarkedPairPath q μ l r rem dr B V T := by
  have hYp (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : 0 < (V u.toNNReal).2.1 :=
    hε.trans_le (hY _ (Real.toNNReal_le_iff_le_coe.2 hu.2))
  have hYi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).2.1)⁻¹) volume 0 T :=
    (((hV.snd.fst.comp continuous_real_toNNReal).continuousOn).inv₀
      (fun u hu => (hYp u hu).ne')).intervalIntegrable_of_Icc T.2
  refine ⟨fun t ht => ⟨hX t ht,hε.le.trans (hY t ht)⟩,?_,hXi,hYi,?_⟩
  · filter_upwards [hXp,ae_restrict_mem measurableSet_Icc] with u hp hu
    exact ⟨hp,hYp u hu⟩
  · intro t ht
    have hI : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 t := hXi.mono_set (by
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
    have hh := (marked_left_equations_iff dr hRc hcc hV hI (B t)).1 (he t ht)
    have hJ : (∫ u in (0:ℝ)..t, c (V u.toNNReal).2.1) = ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact hc _ (hY _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
    dsimp only at hh ⊢
    rwa [hJ] at hh

/-- Every actual marked pair satisfying the large-gap window obeys the
raw singular-vector equation with the same truncation. -/
theorem MarkedPairPath.left_window_raw {ι : Type*} [Fintype ι] {q μ l r : ℝ} {T : ℝ≥0}
    {rem c : ℝ → ℝ} {dr : MarkedPairDrifts ι} {ε : ℝ}
    (hRc : Continuous rem) (hcc : Continuous c) (hc : ∀ y ≥ ε, c y=2/y+rem y)
    {B : Angle} {V : ℝ≥0 → MarkedPairState ι} (hV : Continuous V)
    (h : MarkedPairPath q μ l r rem dr B V T) (hY : ∀ t ≤ T, ε ≤ (V t).2.1) :
    ∀ t ≤ T,
      (V t).1 = (V 0).1+Real.sqrt q*B t+(r+2)*(∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹)+
        ∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal) ∧
      (V t).2 = (V 0).2+B t • markedLeftNoise ι q+
        (∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹) • markedLeftSingular ι r+
        ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal) := by
  intro t ht
  have hh := h.eq t ht
  have hJ : (∫ u in (0:ℝ)..t, c (V u.toNNReal).2.1) = ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    exact hc _ (hY _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
  apply (marked_left_equations_iff dr hRc hcc hV (h.restrict ht).intX (B t)).2
  dsimp only at hh ⊢
  rw [hJ]
  exact hh

/-- Uniform deterministic dependence in a marked one-sided window,
independent of the initial states and of the singular contact times. -/
theorem marked_left_comparison {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hr : -2 < r)
    {rem c : ℝ → ℝ} {dr : MarkedPairDrifts ι} {ε : ℝ} {L M : ℝ≥0}
    (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5) (hc : LipschitzWith L c)
    (hcb : ∀ y, |c y| ≤ (M:ℝ)) (hce : ∀ y ≥ ε, c y=2/y+rem y) (T : ℝ≥0) :
    ∃ C > 0, ∀ {B : Angle} {V V' : ℝ≥0 → MarkedPairState ι},
      MarkedPairPath q μ l r rem dr B V T → MarkedPairPath q μ l r rem dr B V' T →
      Continuous V → Continuous V' → (∀ t ≤ T, ε ≤ (V t).2.1) → (∀ t ≤ T, ε ≤ (V' t).2.1) →
      ∀ t ≤ T, ‖V t-V' t‖ ≤ C*‖V 0-V' 0‖ := by
  classical
  obtain ⟨LG,LH,C,hC,hG,hGb,hH⟩ := marked_left_lipschitz (q := q) (μ := μ) (l := l) (r := r) dr hR hRb hc hcb
  -- The cancellation lemma gives constants depending only on the
  -- singular coefficient and the fixed Lipschitz constants.
  let p := r+2
  have hp : 0 < p := by dsimp [p]; linarith
  let a := p⁻¹ • markedLeftSingular ι r
  let H' (v : MarkedPairState ι) := markedLeftH q μ l r rem c dr v-markedLeftG q μ l r rem c dr v • a
  have ha : p • a = markedLeftSingular ι r := by dsimp [a]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hHL : LipschitzWith (LH+LG*‖a‖₊) H' := hH.sub (lipschitz_smul_vector hG a)
  let K : ℝ := 1+(1+‖a‖)*(LG:ℝ)+((LH+LG*‖a‖₊ : ℝ≥0):ℝ)
  let A := (1+2*‖a‖)*Real.exp (K*T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro B V V' h h' hV hV' hy hy' t ht
  let N (t : ℝ≥0) := B t • markedLeftNoise ι q-(Real.sqrt q*B t) • a
  have he := h.left_window_raw hR.continuous hc.continuous hce hV hy
  have he' := h'.left_window_raw hR.continuous hc.continuous hce hV' hy'
  have read (Q : ℝ≥0 → MarkedPairState ι) (hQ : Continuous Q)
      (hEq : ∀ t ≤ T,
        (Q t).1 = (Q 0).1+Real.sqrt q*B t+p*(∫ u in (0:ℝ)..t, ((Q u.toNNReal).1)⁻¹)+
          ∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (Q u.toNNReal) ∧
        (Q t).2 = (Q 0).2+B t • markedLeftNoise ι q+
          (∫ u in (0:ℝ)..t, ((Q u.toNNReal).1)⁻¹) • markedLeftSingular ι r+
          ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (Q u.toNNReal)) :
      ∀ t ≤ T, (Q t).2 = (Q 0).2+N t+((Q t).1-(Q 0).1) • a+∫ u in (0:ℝ)..t, H' (Q u.toNNReal) := by
    intro s hs
    obtain ⟨hx,hv⟩ := hEq s hs
    let I := ∫ u in (0:ℝ)..s, ((Q u.toNNReal).1)⁻¹
    let J := ∫ u in (0:ℝ)..s, markedLeftG q μ l r rem c dr (Q u.toNNReal)
    let K' := ∫ u in (0:ℝ)..s, markedLeftH q μ l r rem c dr (Q u.toNNReal)
    have hInt : (∫ u in (0:ℝ)..s, H' (Q u.toNNReal)) = K'-J • a := by
      unfold H' K' J
      have h1 : IntervalIntegrable (fun u : ℝ => markedLeftH q μ l r rem c dr (Q u.toNNReal)) volume 0 s :=
        (hH.continuous.comp (hQ.comp continuous_real_toNNReal)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun u : ℝ => markedLeftG q μ l r rem c dr (Q u.toNNReal) • a) volume 0 s :=
        ((hG.continuous.comp (hQ.comp continuous_real_toNNReal)).smul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_smul_const]
    have hxa : (Q s).1-(Q 0).1 = Real.sqrt q*B s+p*I+J := by rw [hx]; dsimp [I,J]; ring
    rw [hv,hInt,hxa,add_smul,add_smul,show (p*I) • a = I • markedLeftSingular ι r by rw [mul_comm,← smul_smul,ha]]
    dsimp [N,I,K']
    abel
  have hh := bessel_vector_comparison hp.le a hG hHL hV hV' h.intX h'.intX
    (h.pos.mono fun _ h => h.1) (h'.pos.mono fun _ h => h.1)
    (fun t ht => (he t ht).1) (fun t ht => (he' t ht).1) (read V hV he) (read V' hV' he') t ht
  have hExp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK)
  refine hh.trans ?_
  change (1+2*‖a‖)*‖V 0-V' 0‖*Real.exp (K*t) ≤ A*‖V 0-V' 0‖
  exact (mul_le_mul_of_nonneg_left hExp (mul_nonneg (by positivity : 0 ≤ 1+2*‖a‖) (norm_nonneg (V 0-V' 0)))).trans_eq (by dsimp [A]; ring)

end IGBlueprint.Lib.N21_1Pair
