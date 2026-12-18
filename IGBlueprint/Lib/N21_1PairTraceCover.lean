import IGBlueprint.Lib.RadCoverE
import IGBlueprint.Lib.N21_1PairChartThreshold

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

theorem avoidsMod_iff_sin_ne {x v : ℝ} :
    AvoidsMod x v ↔ Real.sin ((x-v)/2)≠0 := by
  constructor
  · intro h hn
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.1 hn
    exact h k (by linarith)
  · intro h k he
    apply h
    apply Real.sin_eq_zero_iff.2
    exact ⟨k,by rw [he]; ring⟩

/-- An arbitrarily short interval admits a rational pole avoiding every
one of finitely many boundary marks modulo the full turn. -/
theorem exists_rat_avoids_all {ι : Type} [Fintype ι] {a b : ℝ}
    (hab : a < b) (hb : b-a < 2*π) (v : ι → ℝ) :
    ∃ x : ℚ,a < x ∧ (x:ℝ)<b ∧ ∀ i,AvoidsMod x (v i) := by
  have h (S : Finset ι) : ∀ a b : ℝ,a < b → b-a < 2*π →
      ∃ x : ℚ,a < x ∧ (x:ℝ)<b ∧ ∀ i∈S,AvoidsMod x (v i) := by
    induction S using Finset.induction_on with
    | empty =>
      intro a b hab _
      obtain ⟨x,hx1,hx2⟩ := exists_rat_btwn hab
      exact ⟨x,hx1,hx2,by simp⟩
    | insert i S hi ih =>
      intro a b hab hb
      obtain ⟨x,hx1,hx2,hx⟩ := exists_rat_avoids hab hb (v i)
      have ho : IsOpen {y : ℝ | a < y ∧ y < b ∧ Real.sin ((y-v i)/2)≠0} := by
        have he : {y : ℝ | a < y ∧ y < b ∧ Real.sin ((y-v i)/2)≠0}=Ioo a b ∩ {y : ℝ | Real.sin ((y-v i)/2)≠0} := by
          ext y
          simp [and_assoc]
        rw [he]
        exact isOpen_Ioo.inter (isOpen_ne_fun (Real.continuous_sin.comp (show Continuous (fun y : ℝ => (y-v i)/2) by fun_prop)) continuous_const)
      obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 ho (x:ℝ) ⟨hx1,hx2,avoidsMod_iff_sin_ne.1 hx⟩
      let d := min (δ/2) (π/2)
      have hd : 0 < d := by dsimp [d]; positivity
      have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
      obtain ⟨y,hy1,hy2,hy⟩ := ih ((x:ℝ)-d) ((x:ℝ)+d) (by linarith)
        (by have := min_le_right (δ/2) (π/2); dsimp [d]; linarith [Real.pi_pos])
      have hym : (y:ℝ)∈Metric.ball (x:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq]
        exact (abs_lt.2 ⟨by linarith,by linarith⟩ : |(y:ℝ)-x|<d).trans hdδ
      obtain ⟨ha,hb,hyi⟩ := hsub hym
      refine ⟨y,ha,hb,fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl|hj
      · exact avoidsMod_iff_sin_ne.2 hyi
      · exact hy j hj
  obtain ⟨x,hx1,hx2,hx⟩ := h Finset.univ a b hab hb
  exact ⟨x,hx1,hx2,fun i => hx i (Finset.mem_univ i)⟩

variable {W : Angle} (hW : Continuous W)
include hW

theorem window_step_word {ι : Type} [Fintype ι] (V : ι → Angle)
    {s τ : ℚ} (htr : ∀ x : ℚ, (∀ i, AvoidsMod x (V i (s : ℝ).toNNReal)) →
       WinTracedE W (s : ℝ).toNNReal τ x) (hs : 0 ≤ s) (hτ : 0 < τ) (hτ2 : (τ : ℝ) ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ,
      |W ((s : ℝ).toNNReal + r.toNNReal) - W (s : ℝ).toNNReal| < π / 8) :
    (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ τ → diskGenerated (shiftW W (s : ℝ).toNNReal) ρ) ∧
      ContinuousOn (radialTip (shiftW W (s : ℝ).toNNReal)) {t : ℝ≥0 | (t : ℝ) ≤ τ} := by
  set s' : ℝ≥0 := (s : ℝ).toNNReal
  set W' := shiftW W s'
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  have hpi := Real.pi_pos
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids_all
    (show W s' - π - π / 8 < W s' - π + π / 8 by linarith) (by linarith) (fun i => V i s')
  have hx : |(x : ℝ) - (W s' - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hτ0.le hW'c hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) τ, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) τ, 1 / 2 ≤ Real.sin ((W' r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have e : W' r.toNNReal - θ r - π =
        (W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r) := by
      simp only [W', shiftW]; ring
    rw [e]
    calc |(W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r)|
        ≤ |W (s' + r.toNNReal) - W s'| + |(W s' - π) - x| + |x - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm ((W s' - π)) x, abs_sub_comm (x : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W' r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W' r.toNNReal) / 2 = -((W' r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hwin, hc0, η, hη, hηc⟩ := htr x hxv θ hθ0 hpole hsep
  exact ⟨fun ρ hρ => hwin.diskGenerated_of_window hc0 hη hηc hτ0 hρ,
    hwin.continuousOn_radialTip hc0 hη hηc⟩

/-- **Generation at every time from traced windows**, existential form. -/
theorem generated_of_traced_word_before {ι : Type} [Fintype ι] (V : ι → Angle)
    {L : ℝ} (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → ((s+T:ℚ):ℝ) < L →
      (∀ i, AvoidsMod x (V i (s : ℝ).toNNReal)) → WinTracedE W (s : ℝ).toNNReal T x)
    (t : ℝ≥0) (ht : (t:ℝ)<L) : diskGenerated W t ∧ ContinuousOn (radialTip W) (Icc 0 t) := by
  set g : ℝ → ℝ := fun r => W r.toNNReal
  have hg : Continuous g := continuous_toNNReal_comp hW
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t + 2)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (π / 8) (by positivity)
  obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (min (min 1 (L-t)) (π / 16)) by
    have : 0 < L-(t:ℝ) := sub_pos.2 ht
    positivity)
  have hτ0 : (0 : ℚ) < τ := by exact_mod_cast hτ1
  have hτπ : (τ : ℝ) ≤ π / 16 := hτ2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτδ : (τ : ℝ) < δ := hτ2.trans_le (min_le_left _ _)
  have hτ1' : (τ : ℝ) ≤ 1 := hτ2.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτL : (τ : ℝ) < L-t := hτ2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hstep : ∀ n : ℕ, ((((n+1:ℕ):ℚ) * τ : ℚ) : ℝ) < L → ((n * τ : ℚ) : ℝ) ≤ t + 1 →
      (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ τ → diskGenerated (shiftW W ((n * τ : ℚ) : ℝ).toNNReal) ρ) ∧
      ContinuousOn (radialTip (shiftW W ((n * τ : ℚ) : ℝ).toNNReal))
        {t : ℝ≥0 | (t : ℝ) ≤ τ} := by
    intro n hnL hn
    have hs : (0 : ℚ) ≤ n * τ := by positivity
    have hs' : (0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by exact_mod_cast hs
    have hL' : (((n * τ : ℚ)+τ:ℚ):ℝ)<L := by
      push_cast at hnL ⊢
      nlinarith
    refine window_step_word hW V (fun x hx => htr (n*τ) τ x hs hτ0 hL' hx) hs hτ0 hτπ fun r hr => ?_
    have h1 : ((n * τ : ℚ) : ℝ) ∈ Icc (0 : ℝ) (t + 2) := ⟨hs', by linarith⟩
    have h2 : ((n * τ : ℚ) : ℝ) + r ∈ Icc (0 : ℝ) (t + 2) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have := hδc _ h2 _ h1 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]; linarith [hr.2])
    rw [Real.dist_eq] at this
    have e : (((n * τ : ℚ) : ℝ) + r).toNNReal = ((n * τ : ℚ) : ℝ).toNNReal + r.toNNReal :=
      Real.toNNReal_add hs' hr.1
    simpa only [g, e] using this
  have key : ∀ n : ℕ, ((n * τ : ℚ) : ℝ) < L → ((n * τ : ℚ) : ℝ) ≤ t + 1 →
      (∀ t' : ℝ≥0, (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ) → diskGenerated W t') ∧
      ContinuousOn (radialTip W) {t' : ℝ≥0 | (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ)} := by
    intro n
    induction n with
    | zero =>
      intro _ _
      have h0 := hstep 0 (by simp; linarith [t.2]) (by simp; positivity)
      simp only [Nat.cast_zero, zero_mul, Rat.cast_zero, Real.toNNReal_zero,
        shiftW_zero hW] at h0
      refine ⟨fun t' ht' => h0.1 t' (ht'.trans (by simp; positivity)), ?_⟩
      refine Set.Subsingleton.continuousOn ?_ _
      intro a ha b hb
      have ha' : (a : ℝ) ≤ 0 := by simpa using ha
      have hb' : (b : ℝ) ≤ 0 := by simpa using hb
      exact NNReal.coe_injective (by linarith [a.coe_nonneg, b.coe_nonneg])
    | succ n ih =>
      intro hnL hn
      have hle : ((n * τ : ℚ) : ℝ) ≤ ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ) := by
        push_cast; nlinarith
      obtain ⟨ih1, ih2⟩ := ih (hle.trans_lt hnL) (hle.trans hn)
      obtain ⟨hs1, hs2⟩ := hstep n hnL (hle.trans hn)
      have hs' : (0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ n * τ := by positivity
        exact_mod_cast this
      set s : ℝ≥0 := ((n * τ : ℚ) : ℝ).toNNReal with hsdef
      have hsc : (s : ℝ) = ((n * τ : ℚ) : ℝ) := Real.coe_toNNReal _ hs'
      have hnext : ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ) = (s : ℝ) + τ := by
        rw [hsc]; push_cast; ring
      have hgen : diskGenerated W s := ih1 s hsc.le
      have hτ0' : (0 : ℝ) ≤ τ := hτ1.le
      set τ' : ℝ≥0 := (τ : ℝ).toNNReal
      have hτc : (τ' : ℝ) = τ := Real.coe_toNNReal _ hτ0'
      refine ⟨fun t' ht' => ?_, ?_⟩
      · by_cases hts : (t' : ℝ) ≤ s
        · exact ih1 t' (hts.trans hsc.le)
        · have hst : s ≤ t' := (not_le.1 hts).le
          have he : t' = s + (t' - s) := (add_tsub_cancel_of_le hst).symm
          rw [he]
          refine diskGenerated_add hW hgen fun ρ' hρ' => hs1 ρ' ?_
          have : ((t' - s : ℝ≥0) : ℝ) = t' - s := NNReal.coe_sub hst
          have h3 : (ρ' : ℝ) ≤ ((t' - s : ℝ≥0) : ℝ) := hρ'
          rw [hnext] at ht'
          linarith
      · have hIcc1 : Icc (0 : ℝ≥0) s = {t' : ℝ≥0 | (t' : ℝ) ≤ ((n * τ : ℚ) : ℝ)} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, ← hsc, NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        have hIcc2 : Icc (0 : ℝ≥0) τ' = {t' : ℝ≥0 | (t' : ℝ) ≤ τ} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, ← hτc, NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        have hIcc3 : Icc (0 : ℝ≥0) (s + τ') =
            {t' : ℝ≥0 | (t' : ℝ) ≤ ((((n + 1 : ℕ) : ℚ) * τ : ℚ) : ℝ)} := by
          ext a; simp only [mem_Icc, mem_setOf_eq, hnext, ← hτc, ← NNReal.coe_add,
            NNReal.coe_le_coe]
          exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
        rw [← hIcc3]
        refine continuousOn_tip_add hW hgen (fun ρ' hρ' => hs1 ρ' ?_) (hIcc1 ▸ ih2)
          (hIcc2 ▸ hs2)
        rw [← hτc]; exact_mod_cast hρ'
  set n : ℕ := ⌈(t : ℝ) / τ⌉₊
  have hn1 : (t : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by
    push_cast
    have := Nat.le_ceil ((t : ℝ) / τ)
    rwa [div_le_iff₀ hτ1] at this
  have hn2 : ((n * τ : ℚ) : ℝ) ≤ t + 1 := by
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg t.coe_nonneg hτ1.le)
    have h4 : (n : ℝ) * τ < ((t : ℝ) / τ + 1) * τ := mul_lt_mul_of_pos_right this hτ1
    rw [add_mul, div_mul_cancel₀ _ hτ1.ne', one_mul] at h4
    linarith
  have hnL : ((n * τ : ℚ) : ℝ) < L := by
    push_cast
    have h := Nat.ceil_lt_add_one (div_nonneg t.coe_nonneg hτ1.le)
    have h4 := mul_lt_mul_of_pos_right h hτ1
    rw [add_mul,div_mul_cancel₀ _ hτ1.ne',one_mul] at h4
    have : (n:ℝ) * τ < (t:ℝ)+τ := h4
    linarith
  obtain ⟨k1, k2⟩ := key n hnL hn2
  exact ⟨k1 t hn1, k2.mono fun a ha => (NNReal.coe_le_coe.2 ha.2).trans hn1⟩

end IGBlueprint.Lib.RadSew
