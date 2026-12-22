import IGBlueprint.Lib.ExtMillerWuCtr

/-!
# Miller–Wu, intersection dimension: rich families are hit with positive probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ}

/-- **A hit of the pure driver after the restart is a hit of the evolution.** -/
theorem Lf.transport (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω}
    (hp : IsIntegratedSLEPath κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) (W · ω)
      (fun i t => VL i t ω) (fun _ t => V t ω) (B · ω) ⊤) (hw0 : W 0 ω = 0)
    {ε R N : ℝ≥0} {δ δ₀ m a₁ x₀ x₁ x y x' y' : ℝ} (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hω : ω ∈ StE W V VL ε R δ₀ m a₁ x₀ x₁) {f : CPath} (hf : f ∈ Dg κ ρ m δ a₁ N)
    (hF : Fol κ ρ W VL (zt W V ε R ω) N δ f ω) (hx0 : x₀ ≤ x) (hxy : x ≤ y) (hy1 : y ≤ x₁)
    (hx' : regFlow (wr W ω) δ₀ x (zt W V ε R ω) ≤ x')
    (hy' : y' ≤ regFlow (wr W ω) δ₀ y (zt W V ε R ω)) (hH : f ∈ HD κ ρ x' y') :
    ∃ s : ℝ≥0, Alive (wr W ω) y s ∧ ¬ Alive (wr W ω) x s := by
  set σ := zt W V ε R ω with hσd
  have hwc := h.wrc ω
  have hσm : (σ : ℝ) ∈ Icc (0 : ℝ) σ := ⟨σ.coe_nonneg, le_rfl⟩
  have hr0 := h.reg_of_mem hδ₀ hw0 hω.1.2
  have hrx := hr0.up hwc hδ₀ hx0
  have hry := hrx.up hwc hδ₀ hxy
  have hyx1 : regFlow (wr W ω) δ₀ y σ ≤ a₁ := by
    refine le_trans ?_ hω.2.1
    rcases hy1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := hry.fl_lt hwc hδ₀ hlt hσm
      rw [hry.fl_eq hσm, (hry.up hwc hδ₀ hy1).fl_eq hσm] at this
      exact this.le
  obtain ⟨-, hd⟩ := h.follow hp hδ hf hω.2.2 hF
  obtain ⟨s, h1, h2⟩ := hH
  have hdc := hf.1
  have hsN : (s : ℝ) ≤ N := by
    by_contra hcon
    exact hf.2.2.2.2 ((h1.mono (not_le.1 hcon).le).of_le hdc (hy'.trans hyx1) N.coe_nonneg)
  have hd' : ∀ r ∈ Icc (0 : ℝ) s, cDr κ ρ f r = wr W ω (σ + r) - wr W ω σ := fun r hr =>
    hd r ⟨hr.1, hr.2.trans hsN⟩
  refine ⟨σ + s, ?_, fun h3 => ?_⟩
  · rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg s.coe_nonneg (hry.alive hwc hδ₀) hd',
      cflow_eq_regFlow hwc hδ₀ hry hσm]
    exact h1.of_le hdc hy' s.coe_nonneg
  · rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg s.coe_nonneg (hrx.alive hwc hδ₀) hd',
      cflow_eq_regFlow hwc hδ₀ hrx hσm] at h3
    exact h2 (h3.of_le hdc hx' s.coe_nonneg)

omit mΩ in
theorem meas_cod {mT : MeasurableSpace Ω} (M : ℝ) (S : Finset ℕ) (l r : ℕ → ℝ) {φ : Ω → ℝ → ℝ}
    (hφ : ∀ x, Measurable[mT] fun ω => φ ω x) : Measurable[mT] fun ω => cod M S l r (φ ω) :=
  Measurable.of_eval fun i => (Int.measurable_floor.comp ((hφ (l i)).mul_const M)).prodMk
    (Int.measurable_ceil.comp ((hφ (r i)).mul_const M))

/-- **Rich families are hit infinitely often with positive probability.** -/
theorem Lf.pos (h : Lf κ ρ xL ρL P 𝓖 W V VL B)
    (hea : ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ V t ω = W t ω)
    (hκ4 : κ ≤ 4) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2) (hρ₃ : ρ < κ / 2 - 2)
    {η x₀ x₁ c₀ L₀ : ℝ} (hη : 0 < η) (hη1 : η < al κ ρ) (hx0 : 0 < x₀) (hc0 : 0 < c₀) (hL0 : 0 < L₀)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 < εs n) (hεt : Tendsto εs atTop (𝓝 0)) {S : ℕ → Finset ℕ}
    {l r w : ℕ → ℕ → ℝ} {e : ℕ → ℕ → ℕ → ℝ}
    (hF : ∀ n, Fam (al κ ρ) η x₀ x₁ c₀ L₀ (εs n) (S n) (l n) (r n) (w n) (e n))
    (hs : ∀ n, ∀ i ∈ S n, r n i - l n i ≤ εs n) {A : Ω → Set ℝ}
    (hA : ∀ᵐ ω ∂P, ∀ x y : ℝ, 0 < x → (∃ s : ℝ≥0, Alive (wr W ω) y s ∧ ¬ Alive (wr W ω) x s) →
      (A ω ∩ Icc x y).Nonempty) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ¬ ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop,
      Rich (al κ ρ) c L (εs n) (S n) (l n) (r n) (w n) (e n) (A ω) := by
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  have hκ := h.hκ
  have hρ := h.hρ
  have hα : 0 < al κ ρ := hη.trans hη1
  have h01 : x₀ ≤ x₁ := by
    have : (S 0).Nonempty := by
      by_contra hne
      have := (hF 0).mass
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at this
      linarith
    obtain ⟨i, hi⟩ := this
    exact ((hF 0).lo i hi).trans (((hF 0).lr i hi).le.trans ((hF 0).hi i hi))
  obtain ⟨ε, R, δ₀, m, a₁, hδ₀, hm, ha₁, hPA⟩ := h.exists_start hea hx0 h01
  set A₁ := StE W V VL ε R δ₀ m a₁ x₀ x₁ with hA₁
  set c₁ := Real.exp (-(2 / (δ₀ * δ₀) * ((ε : ℝ) + R))) with hc₁
  have hc₁0 : 0 < c₁ := Real.exp_pos _
  have hC : 0 < (c₁ / 2) ^ (-al κ ρ) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨ν, hν, -⟩ := exists_wiener hκ hρ hρ₃
  obtain ⟨p, c, L, hp0, hc, hL, hfam⟩ := fam_wiener (x₁ := a₁) hκ hκ4 hρ hn hn2 hν hη hη1 hδ₀ hc0
    (L₀ := (c₁ / 2) ^ (-(al κ ρ + η)) * L₀) (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hL0)
  obtain ⟨δ, N, D, hδ, hDD, hDm, hDp⟩ := exists_Dg hκ hκ4 hρ hρ₃ hν hm ha₁ (ENNReal.ofReal_pos.2 hp0)
  have hA0 : P {ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω} ≠ 0 := fun h0 =>
    hPA (measure_mono_null (fun ω hω => hω.1.1) h0)
  obtain ⟨Q, β, hQp, hQP, hPQ, hβ, hβB, hind, hfol⟩ := h.exists_pure ε R N hδ hA0
  have hQP' : Q ≪ P := hQP.trans cond_absolutelyContinuous
  have hνβ : Q.map β = ν := wiener_unique hβB hν
  set σ := fun ω => zt W V ε R ω with hσ
  set φ : Ω → ℝ → ℝ := fun ω x => regFlow (wr W ω) δ₀ x (σ ω) with hφ
  have hmT := (h.zt_st ε R).measurableSpace_le
  have hA₁m := h.meas_StE ε R hδ₀ m a₁ x₀ x₁
  have hQA : Q A₁ ≠ 0 := fun h0 => hPA (by
    have h1 := hPQ h0
    rw [cond_apply (hmT _ (h.meas_zero ε R)), mul_eq_zero, ENNReal.inv_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (measure_ne_top _ _)
    · rwa [inter_eq_right.2 (fun ω hω => hω.1.1)] at h1)
  -- the position map contracts
  have hctr : ∀ ω, W 0 ω = 0 → ω ∈ A₁ → Ctr (φ ω) x₀ x₁ c₁ δ₀ a₁ := fun ω hw0 hω =>
    (h.reg_of_mem hδ₀ hw0 hω.1.2).ctr (h.wrc ω) hδ₀ (σ ω).coe_nonneg
      (by have := zt_le_cap W V ε R ω; exact_mod_cast this) hω.2.1
  choose M hM hMl using fun n => exists_grid (S := S n) (l := l n) (r := r n) hc₁0 (hF n).lr
  -- the good event at each scale
  let Fn : ∀ n, (S n → ℤ × ℤ) → Set CPath := fun n θ =>
    FamEv (al κ ρ) c L ((c₁ / 2) ^ (-al κ ρ) * εs n) (S n) (cl (M n) (S n) θ) (cr (M n) (S n) θ)
      (w n) (e n) (HD κ ρ)
  have hFn : ∀ n ω, Fn n (cod (M n) (S n) (l n) (r n) (φ ω)) =
      FamEv (al κ ρ) c L ((c₁ / 2) ^ (-al κ ρ) * εs n) (S n) (fun i => gu (M n) (φ ω (l n i)))
        (fun i => gd (M n) (φ ω (r n i))) (w n) (e n) (HD κ ρ) := fun n ω =>
    FamEv_congr (fun i hi => cl_cod hi) (fun i hi => cr_cod hi) _
  have hεsm : ∀ᶠ n in atTop, (c₁ / 2) ^ (-al κ ρ) * εs n ≤ 1 ∧ εs n ≤ δ₀ / 8 := by
    have h1 : Tendsto (fun n => (c₁ / 2) ^ (-al κ ρ) * εs n) atTop (𝓝 0) := by
      simpa using hεt.const_mul ((c₁ / 2) ^ (-al κ ρ))
    exact (h1.eventually_le_const one_pos).and (hεt.eventually_le_const (by positivity))
  have hG : ∀ n, ∃ G : Set Ω, MeasurableSet G ∧
      G ⊆ A₁ ∩ {ω | β ω ∈ Fn n (cod (M n) (S n) (l n) (r n) (φ ω))} ∧
      ((c₁ / 2) ^ (-al κ ρ) * εs n ≤ 1 ∧ εs n ≤ δ₀ / 8 → ENNReal.ofReal p * Q A₁ ≤ Q G) := by
    intro n
    by_cases hn : (c₁ / 2) ^ (-al κ ρ) * εs n ≤ 1 ∧ εs n ≤ δ₀ / 8
    swap
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, fun h => absurd h hn⟩
    have him : ∀ ω, W 0 ω = 0 → ω ∈ A₁ → Fam (al κ ρ) η δ₀ a₁ c₀ ((c₁ / 2) ^ (-(al κ ρ + η)) * L₀)
        ((c₁ / 2) ^ (-al κ ρ) * εs n) (S n) (fun i => gu (M n) (φ ω (l n i)))
        (fun i => gd (M n) (φ ω (r n i))) (w n) (e n) := fun ω hw0 hω =>
      (hF n).img (hctr ω hw0 hω) (hM n) hα hη (hMl n) fun i hi => (hs n i hi).trans hn.2
    have k1 : ∀ θ, NullMeasurableSet (Fn n θ) (Q.map β) ∨
        Q (A₁ ∩ (fun ω => cod (M n) (S n) (l n) (r n) (φ ω)) ⁻¹' {θ}) = 0 := by
      intro θ
      by_cases hθ : (∀ i ∈ S n, 0 < cl (M n) (S n) θ i) ∧ ∀ i ∈ S n, 0 < cr (M n) (S n) θ i
      · left
        rw [hνβ]
        exact FamEv_null hκ hρ hν hθ.1 hθ.2
      · right
        have : ∀ᵐ ω ∂Q, ω ∉ A₁ ∩ (fun ω => cod (M n) (S n) (l n) (r n) (φ ω)) ⁻¹' {θ} := by
          filter_upwards [hQP'.ae_le h.w0] with ω hw0 hω
          have hf := him ω hw0 hω.1
          have hθ' : cod (M n) (S n) (l n) (r n) (φ ω) = θ := hω.2
          refine hθ ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rw [← hθ', cl_cod hi]
            exact hδ₀.trans_le (hf.lo i hi)
          · rw [← hθ', cr_cod hi]
            exact hδ₀.trans_le ((hf.lo i hi).trans (hf.lr i hi).le)
        exact measure_eq_zero_iff_ae_notMem.2 this
    have k2 : ∀ᵐ ω ∂Q, ω ∈ A₁ → ENNReal.ofReal p ≤
        Q.map β (Fn n (cod (M n) (S n) (l n) (r n) (φ ω))) := by
      filter_upwards [hQP'.ae_le h.w0] with ω hw0 hω
      rw [hνβ, hFn]
      exact hfam _ _ _ _ _ _ (mul_pos hC (hε0 n)) hn.1 (him ω hw0 hω)
    obtain ⟨G, h1, h2, h3⟩ := indep_lower hmT hβ hind
      (meas_cod _ _ _ _ fun x => h.meas_pos ε R hδ₀ x) hA₁m k1 k2
    exact ⟨G, h1, h2, fun _ => h3⟩
  choose G hGm hGs hGp using hG
  refine ⟨(c₁ / 2) ^ al κ ρ * c, L * (1 + (c₁ / 2) ^ (-al κ ρ)), mul_pos (Real.rpow_pos_of_pos
    (by positivity) _) hc, by positivity, fun hcon => ?_⟩
  have hlim : ENNReal.ofReal p * Q A₁ ≤ Q (limsup G atTop) :=
    le_limsup_measure hGm (hεsm.mono fun n hn => hGp n hn)
  have hz : Q (limsup G atTop ∩ β ⁻¹' D) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hQP'.ae_le hcon, hQP'.ae_le h.w0, hQP'.ae_le h.ev.2.2.2.2, hQP'.ae_le hfol,
      hQP'.ae_le hA] with ω h1 hw0 h2 h3 h4 hω
    refine h1 ?_
    have hfr : ∃ᶠ n in atTop, ω ∈ G n := by
      have := hω.1
      rwa [mem_limsup_iff_frequently_mem] at this
    refine hfr.mono fun n hn => ?_
    obtain ⟨hωA, hωF⟩ := hGs n hn
    have hct := hctr ω hw0 hωA
    rw [mem_ofPred_eq, hFn] at hωF
    obtain ⟨S', hS, r1, r2, r3, r4⟩ := rich_of_ev hα hc₁0 (hF n).w0
      (fun i j => zero_le_one.trans ((hF n).e1 i j)) (hF n).lr (fun i hi => (hF n).len hct (hM n) (hMl n) hi)
      hωF (A := A ω) fun i hi hH => by
        have hli := (hF n).lo i hi
        exact h4 _ _ (hx0.trans_le hli) (h.transport h2 hw0 hδ hδ₀ hωA (hDD hω.2) (h3 hωA.1.1)
          hli ((hF n).lr i hi).le ((hF n).hi i hi) (gu_gt (hM n) _).le (gd_lt (hM n) _).le hH)
    refine ⟨S', hS, r1, r2, r3.trans ?_, r4.trans ?_⟩
    · nlinarith
    · have := mul_nonneg hL.le (hε0 n).le
      nlinarith
  have hsub : limsup G atTop ⊆ A₁ := fun ω hω => by
    rw [mem_limsup_iff_frequently_mem] at hω
    obtain ⟨n, hn⟩ := hω.exists
    exact (hGs n hn).1
  have hle : Q (limsup G atTop) ≤ Q A₁ * ν Dᶜ := by
    calc Q (limsup G atTop) ≤ Q (limsup G atTop ∩ β ⁻¹' D) + Q (A₁ ∩ β ⁻¹' Dᶜ) := by
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          by_cases hD : β ω ∈ D
          · exact Or.inl ⟨hω, hD⟩
          · exact Or.inr ⟨hsub hω, hD⟩
      _ = Q A₁ * ν Dᶜ := by
          rw [hz, zero_add, hind _ _ hA₁m hDm.compl, ← hνβ, Measure.map_apply hβ hDm.compl]
  have h5 : Q A₁ * ν Dᶜ < Q A₁ * ENNReal.ofReal p :=
    (ENNReal.mul_lt_mul_iff_right hQA (measure_ne_top _ _)).2 hDp
  rw [mul_comm] at hlim
  exact absurd (hlim.trans hle) (not_le.2 h5)

end IGBlueprint.Lib.ExtMillerWu
