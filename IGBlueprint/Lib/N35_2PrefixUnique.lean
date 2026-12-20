import IGBlueprint.Lib.N21_1PairCompare
import IGBlueprint.Lib.N35_2FusionDrift
import IGBlueprint.Lib.N20_1V

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N21_1Pair

/-- Ordinary finite-horizon uniqueness for angular gap vectors whose
coordinates lie in a common clamped band. -/
theorem clamped_vector_gap_unique {ι : Type} [Fintype ι] {T : ℝ≥0}
    {f : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (ρ : ι → ℝ) (m : ℝ)
    {X Y : ι → Angle} (hXc : ∀ i, Continuous (X i)) (hYc : ∀ i, Continuous (Y i))
    {B : Angle} {z : ι → ℝ}
    (hX : ∀ i t, t≤T → X i t=z i+B t+∫ u in (0:ℝ)..(t:ℝ),
      f (X i u.toNNReal)-m+(∑ j, ρ j*f (X j u.toNNReal))/2)
    (hY : ∀ i t, t≤T → Y i t=z i+B t+∫ u in (0:ℝ)..(t:ℝ),
      f (Y i u.toNNReal)-m+(∑ j, ρ j*f (Y j u.toNNReal))/2) :
    ∀ t≤T, ∀ i, X i t=Y i t := by
  let D := fun u : ℝ => ∑ i, |X i u.toNNReal-Y i u.toNNReal|
  let K := 1+(Fintype.card ι:ℝ)*L*(1+(∑ i, |ρ i|)/2)
  have hDc : Continuous D := continuous_finset_sum _ fun i _ =>
    (((hXc i).comp continuous_real_toNNReal).sub ((hYc i).comp continuous_real_toNNReal)).abs
  have hD0 (u : ℝ) : 0 ≤ D u := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hDi (i : ι) (u : ℝ) : |X i u.toNNReal-Y i u.toNNReal| ≤ D u :=
    Finset.single_le_sum (f := fun j : ι => |X j u.toNNReal-Y j u.toNNReal|) (fun _ _=>abs_nonneg _) (mem_univ i)
  have hfi (i : ι) (u : ℝ) : |f (X i u.toNNReal)-f (Y i u.toNNReal)| ≤ (L:ℝ)*D u := by
    have h : |f (X i u.toNNReal)-f (Y i u.toNNReal)| ≤ (L:ℝ)*|X i u.toNNReal-Y i u.toNNReal| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul (X i u.toNNReal) (Y i u.toNNReal)
    exact h.trans (mul_le_mul_of_nonneg_left (hDi i u) L.coe_nonneg)
  have hK : 0 < K := by dsimp [K]; positivity
  let d (Z : ι → Angle) (i : ι) (u : ℝ) := f (Z i u.toNNReal)-m+(∑ j, ρ j*f (Z j u.toNNReal))/2
  have hdc (Z : ι → Angle) (hZ : ∀ i, Continuous (Z i)) (i : ι) : Continuous (d Z i) := by
    exact ((hL.continuous.comp ((hZ i).comp continuous_real_toNNReal)).sub continuous_const).add
      ((continuous_finset_sum _ fun j _ => continuous_const.mul (hL.continuous.comp ((hZ j).comp continuous_real_toNNReal))).div_const 2)
  have hd (i : ι) (u : ℝ) :
      |d X i u-d Y i u| ≤ ((L:ℝ)*(1+(∑ j, |ρ j|)/2))*D u := by
    have hs : |∑ j, ρ j*(f (X j u.toNNReal)-f (Y j u.toNNReal))| ≤
        (∑ j, |ρ j|)*((L:ℝ)*D u) := by
      calc _ ≤ ∑ j, |ρ j*(f (X j u.toNNReal)-f (Y j u.toNNReal))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |ρ j| *((L:ℝ)*D u) := by simp only [abs_mul]; exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hfi j u) (abs_nonneg _)
        _ = _ := by rw [Finset.sum_mul]
    have he : d X i u-d Y i u = (f (X i u.toNNReal)-f (Y i u.toNNReal))+
        (∑ j, ρ j*(f (X j u.toNNReal)-f (Y j u.toNNReal)))/2 := by
      unfold d
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith [hfi i u,hs]
  have hI (i : ι) (t : ℝ≥0) (ht : t≤T) :
      |X i t-Y i t| ≤ ((L:ℝ)*(1+(∑ j, |ρ j|)/2))*∫ u in (0:ℝ)..(t:ℝ), D u := by
    have he : X i t-Y i t = ∫ u in (0:ℝ)..(t:ℝ), (d X i u-d Y i u) := by
      rw [intervalIntegral.integral_sub ((hdc X hXc i).intervalIntegrable _ _) ((hdc Y hYc i).intervalIntegrable _ _),hX i t ht,hY i t ht]
      ring
    rw [he,←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans ?_
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on t.coe_nonneg (((hdc X hXc i).sub (hdc Y hYc i)).norm.intervalIntegrable _ _)
      ((continuous_const.mul hDc).intervalIntegrable _ _)
    intro u _
    exact hd i u
  have hV (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : D u ≤ 0+K*(∫ v in (0:ℝ)..u,D v) := by
    have h := Finset.sum_le_sum (fun i (_ : i∈(univ : Finset ι)) => hI i u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2))
    simp only [Real.coe_toNNReal _ hu.1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    have hnon := intervalIntegral.integral_nonneg (μ := volume) hu.1 fun v _=>hD0 v
    change D u ≤ _ at h
    dsimp [K]
    nlinarith
  intro t ht i
  have hh := IGBlueprint.Lib.N20_1V.gronwall_int hDc hK t.coe_nonneg (fun u _=>hD0 u) (fun u hu => hV u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩)
  simp only [zero_mul] at hh
  have hh' := (hDi i t).trans hh
  rw [Real.toNNReal_coe,abs_nonpos_iff] at hh'
  exact sub_eq_zero.mp hh'

/-- Equality of the actual and reference gap vector on a separated
prefix gives equality of their radial drivers on that prefix. -/
theorem reference_prefix_driver {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life=⊤) {T : ℝ≥0} {W : Angle} {X : a.Idx→Angle}
    (hWc : Continuous W) (hXc : ∀ i, Continuous (X i)) (hB0 : B 0=0)
    {ε : ℝ} (hε : 0<ε) (hεπ : ε<π)
    (hband : ∀ i t, t≤T → X i t∈Icc (2*ε) (2*π-2*ε))
    (hEq : ∀ i t, t≤T → X i t=a.gap i-Real.sqrt q*B t+
      ∫ u in (0:ℝ)..(t:ℝ), Real.cot (X i u.toNNReal/2)-q*μ+
        (∑ j, a.ρ j*Real.cot (X j u.toNNReal/2))/2)
    (hWEq : ∀ t≤T, W t=a.w+Real.sqrt q*B t+q*μ*t-
      (∑ j,a.ρ j*cotInt (X j) t)/2) :
    ∀ t≤T, r.W t=W t := by
  have hrc (i : a.Idx) : Continuous (r.gap a i) := ((hs.1.2.1 i.val).add continuous_const).sub hs.1.1
  have hinit := radial_initial_state hs hB0
  have h0 (i : a.Idx) : r.gap a i 0=a.gap i := by simp [Radial.gap,CircleWord.gap,hinit.1,hinit.2 i]
  have h0b (i : a.Idx) : r.gap a i 0∈Icc (2*ε) (2*π-2*ε) := by
    rw [h0]
    have h := hband i 0 zero_le
    rw [hEq i 0 zero_le] at h
    simpa [hB0] using h
  let Bad := {t : ℝ≥0 | t≤T ∧ ∃ i : a.Idx, r.gap a i t ∉ Ioo ε (2*π-ε)}
  have hclosed : IsClosed Bad := by
    have he : Bad = Iic T ∩ ⋃ i : a.Idx, (r.gap a i) ⁻¹' (Ioo ε (2*π-ε))ᶜ := by ext t; simp [Bad]
    rw [he]
    exact isClosed_Iic.inter (isClosed_iUnion_of_finite fun i => isOpen_Ioo.isClosed_compl.preimage (hrc i))
  have hagree {s : ℝ≥0} (hsT : s≤T) (hband' : ∀ (i : a.Idx) (t : ℝ≥0), t ≤ s → r.gap a i t∈Icc ε (2*π-ε)) :
      ∀ (t : ℝ≥0), t ≤ s → ∀ i, r.gap a i t=X i t := by
    obtain ⟨L,hL⟩ := (admissible_gDrift (a := 1) (m := 0) (by norm_num) hε hεπ).1
    apply clamped_vector_gap_unique hL a.ρ (q*μ) hrc hXc (B := fun t=>-Real.sqrt q*B t) (z := a.gap)
    · intro i t ht
      rw [lastGap_integral_equation hs hB0 hl i t]
      simp only [neg_mul,sub_eq_add_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      have hu' : u.toNNReal ≤ s :=  (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
      unfold lastGapDrift
      simp only [gDrift_of_mem (hband' _ _ hu'),one_mul,sub_eq_add_neg,neg_zero,add_zero]
    · intro i t ht
      rw [hEq i t (ht.trans hsT)]
      simp only [neg_mul,sub_eq_add_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      have hu' : u.toNNReal ≤ T :=  (Real.toNNReal_le_iff_le_coe.2 hu.2).trans (ht.trans hsT)
      have hb (j : a.Idx) : X j u.toNNReal∈Icc ε (2*π-ε) := by
        have h := hband j _ hu'
        exact ⟨by linarith [h.1],by linarith [h.2]⟩
      simp only [gDrift_of_mem (hb _),one_mul,sub_zero]
  have hnever : ∀ i t, t≤T → r.gap a i t∈Ioo ε (2*π-ε) := by
    by_contra! h
    obtain ⟨i,t,ht,hbad⟩ := h
    have hb : Bad.Nonempty := ⟨t,ht,i,hbad⟩
    let τ := sInf Bad
    have hτ : τ∈Bad := hclosed.csInf_mem hb (OrderBot.bddBelow _)
    have hbefore (i : a.Idx) (u : ℝ≥0) (hu : u<τ) : r.gap a i u∈Ioo ε (2*π-ε) := by
      by_contra h
      exact (not_le_of_gt hu) (csInf_le (OrderBot.bddBelow _) ⟨hu.le.trans hτ.1,i,h⟩)
    have hτ0 : 0<τ := by
      by_contra h
      have he : τ=0 := le_antisymm (le_of_not_gt h) zero_le
      obtain ⟨k,hk⟩ := hτ.2
      rw [he] at hk
      exact hk ⟨by linarith [(h0b k).1],by linarith [(h0b k).2]⟩
    have hτband (i : a.Idx) : r.gap a i τ∈Icc ε (2*π-ε) := by
      haveI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hτ0⟩
      apply isClosed_Icc.mem_of_tendsto (f := r.gap a i) (b := 𝓝[<] τ) ((hrc i).tendsto τ |>.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Ioo_subset_Icc_self (hbefore i u hu)
    have he := hagree hτ.1 (fun i u hu => by rcases lt_or_eq_of_le hu with hh|rfl; exact Ioo_subset_Icc_self (hbefore i u hh); exact hτband i)
    obtain ⟨k,hk⟩ := hτ.2
    rw [he τ le_rfl k] at hk
    have hb := hband k τ hτ.1
    exact hk ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have ho := hagree le_rfl (fun i t ht => Ioo_subset_Icc_self (hnever i t ht))
  intro t ht
  have he (i : a.Idx) : cotInt (r.gap a i) t=cotInt (X i) t := by
    unfold cotInt
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    change Real.cot (r.gap a i u.toNNReal/2) = Real.cot (X i u.toNNReal/2)
    rw [ho _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht) i]
  rw [(hs.2 t (by simp [hl])).2.2.2,hWEq t ht]
  simp only [he]

end IGBlueprint.Lib.N35_2
