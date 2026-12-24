import IGBlueprint.Lib.N78_MseTwo

/-!
# Node 78.1, the Markov step: `one_side`, and the side of the exits along the path

`one_side`: the difference of the two joint means at an exit through one set, as functions with bounded second moments and weak limit `0`.
`evt_type`: a path which leaves `U₁ ∩ U₂` and is at last not much nearer to the complement of `U₂` leaves the levels through that of `U₁`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)

variable {q : ℝ} {w : Word} {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω}

/-- The two copies have the law of the field, with an independent path. -/
theorem copy_map [IsProbabilityMeasure W] {P : Measure HField} {Q : Measure (HField × HField)} [IsProbabilityMeasure Q] {p : HField × HField → HField}
    (mp : Measurable p) (h : Q.map p = P) : (Q.prod W).map (fun x => (p x.1, x.2)) = P.prod W := by
  have h1 := Measure.map_prod_map Q W mp (measurable_id (α := Ω))
  rw [h, Measure.map_id] at h1
  exact h1.symm

/-- **One side.** -/
theorem one_side {c C : ℝ} (hc : 0 < c) (hG : GreenAt c C) (hF : FluctStep) (hq : flowing q) {Y J : Type} [MeasurableSpace Y] [MeasurableSpace J]
    {F : HField → Y} {S : Y → Set ℂ} {T M : HField → HField} {G : HField → J} {s₁ s₂ : J → Set ℂ} (mF : Measurable F) (mG : Measurable G)
    (k : Kern (w.field q) F S T) (kG : Kern (w.field q) G (fun j => s₁ j ∪ s₂ j) M) (e : ∀ h, s₁ (G h) = S (F h))
    (m₁ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (s₁ y) O}) (m₂ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (s₂ y) O})
    (ho₂ : ∀ᵐ h ∂w.field q, IsOpen (H \ s₂ (G h))) (hA₁ : ∀ᵐ h ∂w.field q, N78_Mco.Attached (S (F h)))
    (hA₂ : ∀ᵐ h ∂w.field q, N78_Mco.Attached (s₂ (G h))) {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ}
    (hx : ∀ ω, Z 0 ω = x₀) (hxH : x₀ ∈ H) {l l' : ℕ → ℕ} {m : ℕ} (hl : ∀ n, l' n ≤ l n + m) (t : Tendsto l atTop atTop) (t' : Tendsto l' atTop atTop)
    (hcm : c ≤ (1 / 2 : ℝ) ^ (m + 1)) {Q : Measure (HField × HField)} [IsProbabilityMeasure Q] (q₁ : Q.map Prod.fst = w.field q)
    (q₂ : Q.map Prod.snd = w.field q)
    (ha : ∀ᵐ x ∂Q, H \ S (F x.1) = H \ S (F x.2) ∧ H \ s₂ (G x.1) = H \ s₂ (G x.2) ∧ T x.1 = T x.2) {v : HField × ℂ → ℝ}
    (hv : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z))) :
    ∃ K : ℕ → (HField × HField) × Ω → ℝ, ((∀ n, MemLp (K n) 2 (Q.prod W) ∧ ∫ x, K n x ^ 2 ∂Q.prod W ≤ 16 * C) ∧
      ∀ X : (HField × HField) × Ω → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K n x ∂Q.prod W) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂Q.prod W, ∀ n,
        let y := exitPoint (lev (H \ S (F x.1.1)) (l n) ∩ lev (H \ s₂ (G x.1.1)) (l' n)) (Z · x.2)
        x₀ ∈ lev (H \ S (F x.1.1)) (l n) ∩ lev (H \ s₂ (G x.1.1)) (l' n) → y ∉ lev (H \ S (F x.1.1)) (l n) →
          v (M x.1.1, y) - v (M x.1.2, y) = K n x := by
  have hW : IsProbabilityMeasure W := hZ.isProbabilityMeasure
  have hc1 : c < 1 := hcm.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have c₁ := copy_map (W := W) measurable_fst q₁
  have c₂ := copy_map (W := W) measurable_snd q₂
  have n₁ : Measurable fun x : (HField × HField) × Ω => x.1.1 := measurable_fst.comp measurable_fst
  have n₂ : Measurable fun x : (HField × HField) × Ω => x.1.2 := measurable_snd.comp measurable_fst
  have h₁ : ∀ᵐ h ∂w.field q, IsOpen (H \ s₁ (G h)) ∧ N78_Mco.Attached (s₁ (G h)) := by
    filter_upwards [k.isOpen, hA₁] with h a b
    rw [e]; exact ⟨a, b⟩
  have f₁ := fst_fluct (Q := Q.prod W) hc hc1 hG hF hq mF k hA₁ hZ hx hxH t n₁ measurable_snd c₁
  have f₂ := fst_fluct (Q := Q.prod W) hc hc1 hG hF hq mF k hA₁ hZ hx hxH t n₂ measurable_snd c₂
  have g₁ := snd_fluct (Q := Q.prod W) hc hG hF hq mG kG m₁ m₂ h₁ (ho₂.and hA₂) hZ hx hxH hl t t' hcm n₁ measurable_snd c₁
  have g₂ := snd_fluct (Q := Q.prod W) hc hG hF hq mG kG m₁ m₂ h₁ (ho₂.and hA₂) hZ hx hxH hl t t' hcm n₂ measurable_snd c₂
  refine ⟨_, four f₁ g₁ f₂ g₂, ?_⟩
  have hfin : ∀ᵐ ω ∂W, exitTime H (Z · ω) ≠ ⊤ := (hZ.ae_exitTime_H_lt_top hx hxH).mono fun ω h => h.ne
  have p₁ : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.1 := fun hp => ae_of_ae_map measurable_fst.aemeasurable (by rw [q₁]; exact hp)
  have p₂ : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.2 := fun hp => ae_of_ae_map measurable_snd.aemeasurable (by rw [q₂]; exact hp)
  have hall := (((p₁ (k.isOpen.and ho₂)).and ha).and ((p₁ kG.harm).and (p₂ kG.harm)))
  have hall' : ∀ᵐ x ∂Q.prod W, _ := Measure.quasiMeasurePreserving_fst.ae hall
  have hfin' : ∀ᵐ x ∂Q.prod W, exitTime H (Z · x.2) ≠ ⊤ := Measure.quasiMeasurePreserving_snd.ae hfin
  filter_upwards [hall', hfin'] with x a hf n
  exact four_val hc e hl hcm (hZ.continuous x.2) (hx x.2) hf a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2 hv n

/-- **The side of the exits.** -/
theorem evt_type {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (s₁ : U₁ ⊆ H) (o₂ : IsOpen U₂) (s₂ : U₂ ⊆ H) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (h0 : γ 0 ∈ U₁ ∩ U₂)
    (hf : exitTime (U₁ ∩ U₂) γ ≠ ⊤) {c : ℝ} {m : ℕ} (hm : (1 / 2 : ℝ) ^ m < c) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < exitTime (U₁ ∩ U₂) γ)
    (hc : ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < exitTime (U₁ ∩ U₂) γ → c * room U₁ (γ s) ≤ room U₂ (γ s)) {a b : ℕ → ℕ} (ta : Tendsto a atTop atTop)
    (hb : ∀ n, b n = a n + m) :
    ∀ᶠ n in atTop, γ 0 ∈ lev U₁ (a n) ∩ lev U₂ (b n) ∧ exitPoint (lev U₁ (a n) ∩ lev U₂ (b n)) γ ∉ lev U₁ (a n) := by
  have tb : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => by rw [hb]; exact Nat.le_add_right _ _) ta
  have hs : ∀ n, lev U₁ (a n) ∩ lev U₂ (b n) ⊆ U₁ ∩ U₂ := fun n => inter_subset_inter (lev_sub o₁ s₁ _) (lev_sub o₂ s₂ _)
  have hcp : ∀ A, IsCompact A → A ⊆ U₁ ∩ U₂ → ∀ᶠ n in atTop, A ⊆ lev U₁ (a n) ∩ lev U₂ (b n) := fun A hA hAU => by
    filter_upwards [ta.eventually (lev_compact o₁ s₁ hA (hAU.trans inter_subset_left)), tb.eventually (lev_compact o₂ s₂ hA (hAU.trans inter_subset_right))]
      with n a b
    exact subset_inter a b
  filter_upwards [(exit_tendsto hs hcp hγ hf).1 t ht, hcp {γ 0} isCompact_singleton (singleton_subset_iff.2 h0)] with n h1 h2
  have h2' := singleton_subset_iff.1 h2
  refine ⟨h2', fun hy => ?_⟩
  set D := lev U₁ (a n) ∩ lev U₂ (b n) with hD
  have oD : IsOpen D := (lev_open _ _).inter (lev_open _ _)
  have hfD : exitTime D γ ≠ ⊤ := ne_top_of_le_ne_top hf (exitTime_mono (hs n))
  have hyA : exitPoint D γ ∈ U₁ ∩ U₂ := by
    have := exitPoint_mem_closure oD hγ h2' hfD
    exact ⟨closure_lev o₁ s₁ _ (closure_mono inter_subset_left this), closure_lev o₂ s₂ _ (closure_mono inter_subset_right this)⟩
  have hlt : exitTime D γ < exitTime (U₁ ∩ U₂) γ := lt_of_le_of_ne (exitTime_mono (hs n)) fun e' => by
    refine exitPoint_not_mem (o₁.inter o₂) hγ hf ?_
    unfold exitPoint at hyA ⊢
    rw [← e']; exact hyA
  have hyD : exitPoint D γ ∉ D := exitPoint_not_mem oD hγ hfD
  have h3 := hc (exitTime D γ).toNNReal (by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfD]; exact h1.le) (by rw [ENNReal.coe_toNNReal hfD]; exact hlt)
  have h3' : c * room U₁ (exitPoint D γ) ≤ room U₂ (exitPoint D γ) := h3
  set y := exitPoint D γ
  have hd := den_pos y
  have h4 : gauge U₂ y ≤ (1 / 2 : ℝ) ^ (b n) := not_lt.1 fun h => hyD ⟨hy, h⟩
  have h5 : (1 / 2 : ℝ) ^ (a n) < gauge U₁ y := hy
  have h6 : c * gauge U₁ y ≤ gauge U₂ y := by
    unfold gauge
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3' hd.le
  rw [hb, pow_add] at h4
  have hp : 0 < (1 / 2 : ℝ) ^ (a n) := by positivity
  have hq : 0 < (1 / 2 : ℝ) ^ m := by positivity
  have hc0 : 0 < c := hq.trans hm
  have h7 : c * (1 / 2 : ℝ) ^ (a n) < c * gauge U₁ y := mul_lt_mul_of_pos_left h5 hc0
  have h8 : (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (a n) < c * (1 / 2 : ℝ) ^ (a n) := mul_lt_mul_of_pos_right hm hp
  linarith [mul_comm ((1 / 2 : ℝ) ^ m) ((1 / 2 : ℝ) ^ (a n))]

end IGBlueprint.Lib.N78_Mse
