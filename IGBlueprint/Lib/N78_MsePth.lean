import IGBlueprint.Lib.N78_MseZer
import IGBlueprint.Lib.N78_MseOrt

/-!
# Node 78.1, the Markov step: `JoinReadStep` from its three parts

`copyStep_of`: `CopyStep` from `GreenStep`, `FluctStep`, `ApproachStep` (`OrthStep` is proved). `joinRead_of`: `JoinReadStep` from these.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint)

variable {q : ℝ} {w : Word}

theorem harm_sub {U : Set ℂ} {f g : ℂ → ℝ} (hf : Harmonic U f) (hg : Harmonic U g) : Harmonic U fun z => f z - g z := fun z hz =>
  (hf z hz).sub (hg z hz)

/-- The exits through the first set. -/
theorem side_fst (hF : FluctStep) {m : ℕ} (hm : 0 < m) {C : ℝ} (hG : GreenAt ((1 / 2 : ℝ) ^ (m + 1)) C) (hq : flowing q)
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : HField → Y₁} {F₂ : HField → Y₂} {S₁ : Y₁ → Set ℂ}
    {S₂ : Y₂ → Set ℂ} {T₁ T₂ M : HField → HField} (mF₁ : Measurable F₁) (mF₂ : Measurable F₂) (mM : Measurable M)
    (k₁ : Kern (w.field q) F₁ S₁ T₁) (k₂ : Kern (w.field q) F₂ S₂ T₂)
    (hA : ∀ᵐ h ∂w.field q, N78_Mco.Attached (S₁ (F₁ h)) ∧ N78_Mco.Attached (S₂ (F₂ h)))
    (k : Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M)
    {Q : Measure (HField × HField)} [IsProbabilityMeasure Q] (q₁ : Q.map Prod.fst = w.field q) (q₂ : Q.map Prod.snd = w.field q)
    (ha : ∀ᵐ x ∂Q, H \ S₁ (F₁ x.1) = H \ S₁ (F₁ x.2) ∧ H \ S₂ (F₂ x.1) = H \ S₂ (F₂ x.2) ∧ T₁ x.1 = T₁ x.2 ∧ T₂ x.1 = T₂ x.2)
    {v : HField × ℂ → ℝ}
    (hv : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z))) {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀) (hxH : x₀ ∈ H) :
    let U₁ := fun x : HField × HField => H \ S₁ (F₁ x.1)
    let U₂ := fun x : HField × HField => H \ S₂ (F₂ x.1)
    ∃ K : ℕ → (HField × HField) × Ω → ℝ, ((∀ n, MemLp (K n) 2 (Q.prod W) ∧ ∫ x, K n x ^ 2 ∂Q.prod W ≤ 16 * C) ∧
      ∀ X : (HField × HField) × Ω → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K n x ∂Q.prod W) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂Q.prod W, ∀ n, x ∈ evs Ω x₀ U₁ U₂ m n → plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x ∉ lev (U₁ x.1) (ev₁ m n) →
        v (M x.1.1, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) - v (M x.1.2, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) = K n x := by
  intro U₁ U₂
  have mG : Measurable fun h => ((F₁ h, F₂ h), M h) := (mF₁.prodMk mF₂).prodMk mM
  have s₁ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y : (Y₁ × Y₂) × HField | Disjoint (S₁ y.1.1) O} := fun O a b =>
    (measurable_fst.comp measurable_fst) (k₁.sets O a b)
  have s₂ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y : (Y₁ × Y₂) × HField | Disjoint (S₂ y.1.2) O} := fun O a b =>
    (measurable_snd.comp measurable_fst) (k₂.sets O a b)
  have hc : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  obtain ⟨K, bw, h⟩ := one_side (s₁ := fun y : (Y₁ × Y₂) × HField => S₁ y.1.1) (s₂ := fun y : (Y₁ × Y₂) × HField => S₂ y.1.2)
    hc hG hF hq mF₁ mG k₁ k (fun _ => rfl) s₁ s₂ k₂.isOpen (hA.mono fun _ h => h.1) (hA.mono fun _ h => h.2) hZ hx hxH
    (fun n => (ev_le m n).1) (ev_lim hm).1 (ev_lim hm).2 le_rfl q₁ q₂ (ha.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) hv
  exact ⟨K, bw, h.mono fun x h n h1 h2 => h n h1 h2⟩

/-- The exits through the second set. -/
theorem side_snd (hF : FluctStep) {m : ℕ} (hm : 0 < m) {C : ℝ} (hG : GreenAt ((1 / 2 : ℝ) ^ (m + 1)) C) (hq : flowing q)
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : HField → Y₁} {F₂ : HField → Y₂} {S₁ : Y₁ → Set ℂ}
    {S₂ : Y₂ → Set ℂ} {T₁ T₂ M : HField → HField} (mF₁ : Measurable F₁) (mF₂ : Measurable F₂) (mM : Measurable M)
    (k₁ : Kern (w.field q) F₁ S₁ T₁) (k₂ : Kern (w.field q) F₂ S₂ T₂)
    (hA : ∀ᵐ h ∂w.field q, N78_Mco.Attached (S₁ (F₁ h)) ∧ N78_Mco.Attached (S₂ (F₂ h)))
    (k : Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M)
    {Q : Measure (HField × HField)} [IsProbabilityMeasure Q] (q₁ : Q.map Prod.fst = w.field q) (q₂ : Q.map Prod.snd = w.field q)
    (ha : ∀ᵐ x ∂Q, H \ S₁ (F₁ x.1) = H \ S₁ (F₁ x.2) ∧ H \ S₂ (F₂ x.1) = H \ S₂ (F₂ x.2) ∧ T₁ x.1 = T₁ x.2 ∧ T₂ x.1 = T₂ x.2)
    {v : HField × ℂ → ℝ}
    (hv : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z))) {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀) (hxH : x₀ ∈ H) :
    let U₁ := fun x : HField × HField => H \ S₁ (F₁ x.1)
    let U₂ := fun x : HField × HField => H \ S₂ (F₂ x.1)
    ∃ K : ℕ → (HField × HField) × Ω → ℝ, ((∀ n, MemLp (K n) 2 (Q.prod W) ∧ ∫ x, K n x ^ 2 ∂Q.prod W ≤ 16 * C) ∧
      ∀ X : (HField × HField) × Ω → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K n x ∂Q.prod W) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂Q.prod W, ∀ n, x ∈ evs Ω x₀ U₁ U₂ m n → plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x ∉ lev (U₂ x.1) (ev₂ m n) →
        v (M x.1.1, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) - v (M x.1.2, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) = K n x := by
  intro U₁ U₂
  have mG : Measurable fun h => ((F₁ h, F₂ h), M h) := (mF₁.prodMk mF₂).prodMk mM
  have s₁ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y : (Y₁ × Y₂) × HField | Disjoint (S₁ y.1.1) O} := fun O a b =>
    (measurable_fst.comp measurable_fst) (k₁.sets O a b)
  have s₂ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y : (Y₁ × Y₂) × HField | Disjoint (S₂ y.1.2) O} := fun O a b =>
    (measurable_snd.comp measurable_fst) (k₂.sets O a b)
  have hc : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have k' : Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₂ y.1.2 ∪ S₁ y.1.1) M := by
    have e : (fun y : (Y₁ × Y₂) × HField => S₂ y.1.2 ∪ S₁ y.1.1) = fun y => S₁ y.1.1 ∪ S₂ y.1.2 := funext fun _ => union_comm _ _
    rw [e]; exact k
  obtain ⟨K, bw, h⟩ := one_side (s₁ := fun y : (Y₁ × Y₂) × HField => S₂ y.1.2) (s₂ := fun y : (Y₁ × Y₂) × HField => S₁ y.1.1)
    hc hG hF hq mF₂ mG k₂ k' (fun _ => rfl) s₂ s₁ k₁.isOpen (hA.mono fun _ h => h.2) (hA.mono fun _ h => h.1) hZ hx hxH
    (fun n => (ev_le m n).2) (ev_lim hm).2 (ev_lim hm).1 le_rfl q₁ q₂ (ha.mono fun _ h => ⟨h.2.1, h.1, h.2.2.2⟩) hv
  refine ⟨K, bw, h.mono fun x h n h1 h2 => ?_⟩
  have h3 := h n
  dsimp only at h3
  rw [inter_comm] at h3
  exact h3 h1 h2

theorem gauge_fst {Y : Type} [MeasurableSpace Y] {F : HField → Y} (mF : Measurable F) {S : Y → Set ℂ}
    (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) :
    Measurable fun x : (HField × HField) × ℂ => gauge (H \ S (F x.1.1)) x.2 :=
  gauge_meas (S := fun x : HField × HField => S (F x.1)) fun O a b => (mF.comp measurable_fst) (hS O a b)

theorem diff_meas {v : HField × ℂ → ℝ} (mv : Measurable v) {M : HField → HField} (mM : Measurable M) :
    Measurable fun x : (HField × HField) × ℂ => v (M x.1.1, x.2) - v (M x.1.2, x.2) :=
  (mv.comp ((mM.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).sub
    (mv.comp ((mM.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))

/-- The words of `ApproachStep` for one constant. -/
def ApproachAt (c₀ : ℝ) : Prop :=
  ∀ U₁ U₂ : Set ℂ, IsOpen U₁ → IsOpen U₂ → U₁ ⊆ H → U₂ ⊆ H → Att U₁ → Att U₂ →
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (W : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 Z W →
        ∀ x ∈ U₁ ∩ U₂, (∀ ω, Z 0 ω = x) → ∀ᵐ ω ∂W, exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₁ →
          ∃ t : ℝ≥0, (t : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧
            ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) → c₀ * room U₁ (Z s ω) ≤ room U₂ (Z s ω)

/-- `side_ae` from `ApproachStep`. -/
theorem side_app {c₀ : ℝ} (hAp : ApproachAt c₀) {m : ℕ} (hm : 0 < m) (hmc : (1 / 2 : ℝ) ^ m < c₀) {U₁ U₂ : Set ℂ} (a : IsOpen U₁) (s₁ : U₁ ⊆ H)
    (b : IsOpen U₂) (s₂ : U₂ ⊆ H) (d₁ : Att U₁) (d₂ : Att U₂) {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀) (hxA : x₀ ∈ U₁ ∩ U₂) :
    ∀ᵐ ω ∂W, (∀ᶠ k in atTop, x₀ ∈ lev U₁ (ev₁ m (2 * k)) ∩ lev U₂ (ev₂ m (2 * k)) ∧
        exitPoint (lev U₁ (ev₁ m (2 * k)) ∩ lev U₂ (ev₂ m (2 * k))) (Z · ω) ∉ lev U₁ (ev₁ m (2 * k))) ∨
      ∀ᶠ k in atTop, x₀ ∈ lev U₁ (ev₁ m (2 * k + 1)) ∩ lev U₂ (ev₂ m (2 * k + 1)) ∧
        exitPoint (lev U₁ (ev₁ m (2 * k + 1)) ∩ lev U₂ (ev₂ m (2 * k + 1))) (Z · ω) ∉ lev U₂ (ev₂ m (2 * k + 1)) := by
  refine side_ae hm hmc a s₁ b s₂ hZ hx hxA (hAp _ _ a b s₁ s₂ d₁ d₂ W 𝓕 Z hZ x₀ hxA hx) ?_
  have h2 := hAp _ _ b a s₂ s₁ d₂ d₁ W 𝓕 Z hZ x₀ hxA.symm hx
  rw [inter_comm] at h2
  exact h2

/-- **At one point.** -/
theorem copy_point (hF : FluctStep) (hO : OrthStep) {c₀ : ℝ} (hAp : ApproachAt c₀)
    {m : ℕ} (hm : 0 < m) (hmc : (1 / 2 : ℝ) ^ m < c₀) {C : ℝ} (hG : GreenAt ((1 / 2 : ℝ) ^ (m + 1)) C) (hq : flowing q)
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : HField → Y₁} {F₂ : HField → Y₂} {S₁ : Y₁ → Set ℂ}
    {S₂ : Y₂ → Set ℂ} {T₁ T₂ M : HField → HField} (mF₁ : Measurable F₁) (mF₂ : Measurable F₂) (mM : Measurable M)
    (k₁ : Kern (w.field q) F₁ S₁ T₁) (k₂ : Kern (w.field q) F₂ S₂ T₂)
    (hA : ∀ᵐ h ∂w.field q, N78_Mco.Attached (S₁ (F₁ h)) ∧ N78_Mco.Attached (S₂ (F₂ h)))
    (k : Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M)
    {Q : Measure (HField × HField)} [IsProbabilityMeasure Q] (q₁ : Q.map Prod.fst = w.field q) (q₂ : Q.map Prod.snd = w.field q)
    (ha : ∀ᵐ x ∂Q, H \ S₁ (F₁ x.1) = H \ S₁ (F₁ x.2) ∧ H \ S₂ (F₂ x.1) = H \ S₂ (F₂ x.2) ∧ T₁ x.1 = T₁ x.2 ∧ T₂ x.1 = T₂ x.2)
    {v : HField × ℂ → ℝ} (mv : Measurable v)
    (hv : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z)))
    (hh : ∀ᵐ x ∂Q, Harmonic ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) fun z => v (M x.1, z) - v (M x.2, z)) {x₀ : ℂ} (hxH : x₀ ∈ H) :
    ∀ᵐ x ∂Q, x₀ ∈ (H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1)) → v (M x.1, x₀) - v (M x.2, x₀) = 0 := by
  obtain ⟨Ω, mΩ, W, 𝓕, Z, hZ, hx⟩ := InteractingSLE.exists_isPlanarBrownian x₀
  obtain ⟨K₁, ⟨b₁, w₁⟩, v₁⟩ := side_fst hF hm hG hq mF₁ mF₂ mM k₁ k₂ hA k q₁ q₂ ha hv hZ hx hxH
  obtain ⟨K₂, ⟨b₂, w₂⟩, v₂⟩ := side_snd hF hm hG hq mF₁ mF₂ mM k₁ k₂ hA k q₁ q₂ ha hv hZ hx hxH
  have pl : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.1 := fun hp => ae_of_ae_map measurable_fst.aemeasurable (by rw [q₁]; exact hp)
  have g₁ := gauge_fst mF₁ k₁.sets
  have g₂ := gauge_fst mF₂ k₂.sets
  have mu := diff_meas mv mM
  have good : ∀ᵐ x ∂Q, (IsOpen (H \ S₁ (F₁ x.1)) ∧ H \ S₁ (F₁ x.1) ⊆ H) ∧ (IsOpen (H \ S₂ (F₂ x.1)) ∧ H \ S₂ (F₂ x.1) ⊆ H) ∧
      Harmonic ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) fun z => v (M x.1, z) - v (M x.2, z) := by
    filter_upwards [pl k₁.isOpen, pl k₂.isOpen, hh] with x a b d
    exact ⟨⟨a, sdiff_subset⟩, ⟨b, sdiff_subset⟩, d⟩
  have side := (((pl k₁.isOpen).and (pl k₂.isOpen)).and (pl hA)).mono fun x (h : (_ ∧ _) ∧ _ ∧ _) (hxA : x₀ ∈ (H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) =>
    side_app hAp hm hmc h.1.1 sdiff_subset h.1.2 sdiff_subset h.2.1 h.2.2 hZ hx hxA
  exact path_zero hO hZ hx hm (u := fun x : (HField × HField) × ℂ => v (M x.1.1, x.2) - v (M x.1.2, x.2)) g₁ g₂ mu good side b₁ b₂ w₁ w₂ v₁ v₂

/-- **`CopyStep` from the three parts.** -/
theorem copyStep_of (hG : GreenStep) (hF : FluctStep) (hAp : ApproachStep) : CopyStep := by
  intro q w Y₁ Y₂ _ _ F₁ F₂ S₁ S₂ T₁ T₂ M hq mF₁ mF₂ mM k₁ k₂ hA k Q _ q₁ q₂ ha
  obtain ⟨v, mv, hv⟩ := N78_Kmn.exists_value
  obtain ⟨c₀, hc₀, hAp'⟩ := hAp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ (show (1 / 2 : ℝ) < 1 by norm_num)
  have hmc : (1 / 2 : ℝ) ^ (n + 1) < c₀ := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans_lt hn
  obtain ⟨C₀, hC₀⟩ := hG ((1 / 2 : ℝ) ^ (n + 1 + 1)) (by positivity)
  have hC : GreenAt ((1 / 2 : ℝ) ^ (n + 1 + 1)) (max C₀ 0) := ⟨le_max_right _ _, fun U a b d =>
    ⟨fun y r h1 h2 h3 => ((hC₀ U a b d).1 y r h1 h2 h3).trans (le_max_left _ _), (hC₀ U a b d).2⟩⟩
  have pl : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.1 := fun hp => ae_of_ae_map measurable_fst.aemeasurable (by rw [q₁]; exact hp)
  have pr : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.2 := fun hp => ae_of_ae_map measurable_snd.aemeasurable (by rw [q₂]; exact hp)
  have hrep : ∀ᵐ x ∂Q, IsOpen ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) ∧
      (Harmonic ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) (fun z => v (M x.1, z)) ∧ Represents (M x.1) ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) fun z => v (M x.1, z)) ∧
      Harmonic ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) (fun z => v (M x.2, z)) ∧ Represents (M x.2) ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) fun z => v (M x.2, z) := by
    filter_upwards [pl k₁.isOpen, pl k₂.isOpen, pl k.harm, pr k.harm, ha] with x a b h1 h2 e
    have o := a.inter b
    have h1' : HarmonicDist (M x.1) ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) := by rw [sdiff_inter_sdiff]; exact h1
    have h2' : HarmonicDist (M x.2) ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) := by rw [e.1, e.2.1, sdiff_inter_sdiff]; exact h2
    exact ⟨o, hv _ _ o (inter_subset_left.trans sdiff_subset) h1', hv _ _ o (inter_subset_left.trans sdiff_subset) h2'⟩
  have key : ∀ᵐ x ∂Q, ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ (H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1)) →
      v (M x.1, TopologicalSpace.denseSeq ℂ n) - v (M x.2, TopologicalSpace.denseSeq ℂ n) = 0 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : TopologicalSpace.denseSeq ℂ n ∈ H
    · exact copy_point hF orthStep hAp' (Nat.succ_pos _) hmc hC hq mF₁ mF₂ mM k₁ k₂ hA k q₁ q₂ ha mv hv (hrep.mono fun x a => harm_sub a.2.1.1 a.2.2.1) h
    · exact .of_forall fun x hx => absurd hx.1.1 h
  filter_upwards [key, hrep] with x a ⟨o, r1, r2⟩ φ hφ
  rw [← sdiff_inter_sdiff] at hφ
  have hz : ∀ z ∈ (H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1)), v (M x.1, z) - v (M x.2, z) = 0 := fun z hz => by
    by_contra hne
    have hcz : ContinuousAt (fun z => v (M x.1, z) - v (M x.2, z)) z := (harm_sub r1.1 r2.1 z hz).1.continuousAt
    have hnb : {y | v (M x.1, y) - v (M x.2, y) ≠ 0} ∩ ((H \ S₁ (F₁ x.1)) ∩ (H \ S₂ (F₂ x.1))) ∈ 𝓝 z :=
      inter_mem (hcz.eventually_ne hne) (o.mem_nhds hz)
    obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := mem_closure_iff_nhds.1 (TopologicalSpace.denseRange_denseSeq ℂ z) _ hnb
    exact h1 (a n h2)
  rw [r1.2 φ hφ, r2.2 φ hφ]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show v (M x.1, z) * φ z = v (M x.2, z) * φ z
  by_cases h : φ z = 0
  · rw [h, mul_zero, mul_zero]
  · rw [sub_eq_zero.1 (hz z (hφ (subset_tsupport _ h)))]

/-- **`JoinReadStep` from the three parts.** -/
theorem joinRead_of (hG : GreenStep) (hF : FluctStep) (hAp : ApproachStep) : N78_Mco.JoinReadStep :=
  joinRead_of_copy (copyStep_of hG hF hAp)

end IGBlueprint.Lib.N78_Mse
