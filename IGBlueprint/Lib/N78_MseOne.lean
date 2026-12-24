import IGBlueprint.Lib.N78_MseSid

/-!
# Node 78.1, the Markov step: `one_side`

At the exit from `lev U₁ (l₁ n) ∩ lev U₂ (l₂ n)` through the level of `U₁`, the difference of the two joint means is the sum of four fluctuations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)

/-- The ball at the place of an exit through the first level is in both sets. -/
theorem side_ball {U₁ U₂ : Set ℂ} {a b m : ℕ} (hb : b ≤ a + m) {c : ℝ} (hc : 0 < c)
    (hcm : c ≤ (1 / 2 : ℝ) ^ (m + 1)) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (h0 : γ 0 ∈ lev U₁ a ∩ lev U₂ b)
    (hf : exitTime (lev U₁ a ∩ lev U₂ b) γ ≠ ⊤) (h : exitPoint (lev U₁ a ∩ lev U₂ b) γ ∉ lev U₁ a) :
    0 < c * room U₁ (exitPoint (lev U₁ a ∩ lev U₂ b) γ) ∧
      closedBall (exitPoint (lev U₁ a ∩ lev U₂ b) γ) (c * room U₁ (exitPoint (lev U₁ a ∩ lev U₂ b) γ)) ⊆ U₁ ∩ U₂ := by
  obtain ⟨e1, e2⟩ := exit_room hγ h0 hf h
  set y := exitPoint (lev U₁ a ∩ lev U₂ b) γ
  have hd := den_pos y
  have hp : 0 < room U₁ y := by rw [e1]; positivity
  have hc1 : c < 1 := hcm.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  refine ⟨mul_pos hc hp, subset_inter (ball_room (by nlinarith)) (ball_room (lt_of_lt_of_le ?_ e2))⟩
  have h3 : (1 / 2 : ℝ) ^ (a + m) ≤ (1 / 2 : ℝ) ^ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  have h4 : c * (1 / 2 : ℝ) ^ a < (1 / 2 : ℝ) ^ b := by
    have h5 : c * (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ a := mul_le_mul_of_nonneg_right hcm (by positivity)
    have h6 : (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a + m) / 2 := by ring
    have h7 : 0 < (1 / 2 : ℝ) ^ (a + m) := by positivity
    linarith
  rw [e1, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h4 hd

/-- The place of an exit from a level, with its ball. -/
theorem lev_ball {U : Set ℂ} (o : IsOpen U) (s : U ⊆ H) {a : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ)
    (h0 : γ 0 ∈ lev U a) (hf : exitTime (lev U a) γ ≠ ⊤) :
    0 < c * room U (exitPoint (lev U a) γ) ∧ closedBall (exitPoint (lev U a) γ) (c * room U (exitPoint (lev U a) γ)) ⊆ U := by
  have hy : exitPoint (lev U a) γ ∈ U := closure_lev o s a (exitPoint_mem_closure (lev_open U a) hγ h0 hf)
  have hp := (room_pos o s).2 hy
  exact ⟨mul_pos hc hp, ball_room (by nlinarith)⟩

/-! ### Places read from a record -/

variable {q : ℝ} {w : Word} {Ω : Type} {K : Type}

/-- The exit from a level. -/
def plc (Z : ℝ≥0 → Ω → ℂ) (U : K → Set ℂ) (l : ℕ → ℕ) (n : ℕ) (x : K × Ω) : ℂ := exitPoint (lev (U x.1) (l n)) (Z · x.2)

/-- The exit from the common part of two levels. -/
def plc₂ (Z : ℝ≥0 → Ω → ℂ) (U V : K → Set ℂ) (l l' : ℕ → ℕ) (n : ℕ) (x : K × Ω) : ℂ := exitPoint (lev (U x.1) (l n) ∩ lev (V x.1) (l' n)) (Z · x.2)

/-- The radius at a place. -/
def rad (c : ℝ) (U : K → Set ℂ) (y : ℕ → K × Ω → ℂ) (n : ℕ) (x : K × Ω) : ℝ := c * room (U x.1) (y n x)

/-- The start is in the level. -/
def evt (Ω : Type) (x₀ : ℂ) (U : K → Set ℂ) (l : ℕ → ℕ) (n : ℕ) : Set (K × Ω) := {x | x₀ ∈ lev (U x.1) (l n)}

/-- The start is in both levels, and the exit is through the first one. -/
def evt₂ (Z : ℝ≥0 → Ω → ℂ) (x₀ : ℂ) (U V : K → Set ℂ) (l l' : ℕ → ℕ) (n : ℕ) : Set (K × Ω) :=
  (evt Ω x₀ U l n ∩ evt Ω x₀ V l' n) ∩ {x | plc₂ Z U V l l' n x ∈ lev (U x.1) (l n)}ᶜ

variable {mΩ : MeasurableSpace Ω} {W : Measure Ω}

/-- **The fluctuations at places of a record** which tend to a point outside. -/
theorem rec_fluct {c C : ℝ} (hG : GreenAt c C) (hF : FluctStep) (hq : flowing q) {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ}
    {T : HField → HField} (mF : Measurable F) (k : Kern (w.field q) F S T) [IsProbabilityMeasure W] {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {η : Ξ → HField} {ξ : Ξ → Ω} (mη : Measurable η) (mξ : Measurable ξ)
    (hmap : Q.map (fun x => (η x, ξ x)) = (w.field q).prod W) {y : ℕ → Y × Ω → ℂ} {r : ℕ → Y × Ω → ℝ} {B : ℕ → Set (Y × Ω)}
    (my : ∀ n, Measurable (y n)) (mr : ∀ n, Measurable (r n)) (mB : ∀ n, MeasurableSet (B n))
    (h : ∀ᵐ z ∂(w.field q).prod W, IsOpen (H \ S (F z.1)) ∧ Att (H \ S (F z.1)) ∧
      (∃ p ∉ H \ S (F z.1), Tendsto (fun n => y n (F z.1, z.2)) atTop (𝓝 p)) ∧
      ∀ n, (F z.1, z.2) ∈ B n → 0 < r n (F z.1, z.2) ∧ closedBall (y n (F z.1, z.2)) (r n (F z.1, z.2)) ⊆ H \ S (F z.1) ∧
        c * room (H \ S (F z.1)) (y n (F z.1, z.2)) ≤ r n (F z.1, z.2)) :
    (∀ n, MemLp (fun x => fl F T y r B n (η x, ξ x)) 2 Q ∧ ∫ x, fl F T y r B n (η x, ξ x) ^ 2 ∂Q ≤ C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * fl F T y r B n (η x, ξ x) ∂Q) atTop (𝓝 0) := by
  refine fluct_copy hF hq mF k mη mξ hmap hG.1 my mr mB (h.mono ?_) (h.mono ?_)
  · rintro z ⟨o, a, -, hB⟩ n hn
    obtain ⟨b1, b2, b3⟩ := hB n hn
    exact ⟨b1, b2, (hG.2 _ o sdiff_subset a).1 _ _ b1 b2 b3⟩
  · rintro z ⟨o, a, ⟨p, hp, hy⟩, hB⟩ i hi ε hε
    exact cov_decay hG o sdiff_subset a (B := fun n => (F z.1, z.2) ∈ B n) hp hy hB i hi ε hε

theorem fin_of {Z : ℝ≥0 → Ω → ℂ} {ω : Ω} {D : Set ℂ} (h : exitTime H (Z · ω) ≠ ⊤) (hD : D ⊆ H) : exitTime D (Z · ω) ≠ ⊤ :=
  ne_top_of_le_ne_top h (exitTime_mono hD)

/-- The places of the first record. -/
theorem plc_good {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {U : Set ℂ} (o : IsOpen U) (s : U ⊆ H) {Z : ℝ≥0 → Ω → ℂ} {ω : Ω} (hγ : Continuous (Z · ω)) {x₀ : ℂ}
    (hx : Z 0 ω = x₀) (hf : exitTime H (Z · ω) ≠ ⊤) {l : ℕ → ℕ} (t : Tendsto l atTop atTop) :
    (∃ p ∉ U, Tendsto (fun n => exitPoint (lev U (l n)) (Z · ω)) atTop (𝓝 p)) ∧
      ∀ n, x₀ ∈ lev U (l n) → 0 < c * room U (exitPoint (lev U (l n)) (Z · ω)) ∧
        closedBall (exitPoint (lev U (l n)) (Z · ω)) (c * room U (exitPoint (lev U (l n)) (Z · ω))) ⊆ U := by
  refine ⟨⟨_, exitPoint_not_mem o hγ (fin_of hf s), (exit_tendsto (fun n => lev_sub o s _) (fun A hA hAU => t.eventually (lev_compact o s hA hAU)) hγ
    (fin_of hf s)).2⟩, fun n hn => lev_ball o s hc hc1 hγ (by rw [hx]; exact hn) (fin_of hf ((lev_sub o s _).trans s))⟩

/-- The places of the joint record. -/
theorem plc₂_good {c : ℝ} (hc : 0 < c) {m : ℕ} (hcm : c ≤ (1 / 2 : ℝ) ^ (m + 1)) {U V : Set ℂ} (o : IsOpen U) (s : U ⊆ H) (o' : IsOpen V) (s' : V ⊆ H)
    {Z : ℝ≥0 → Ω → ℂ} {ω : Ω} (hγ : Continuous (Z · ω)) {x₀ : ℂ} (hx : Z 0 ω = x₀) (hf : exitTime H (Z · ω) ≠ ⊤) {l l' : ℕ → ℕ}
    (hl : ∀ n, l' n ≤ l n + m) (t : Tendsto l atTop atTop) (t' : Tendsto l' atTop atTop) :
    (∃ p ∉ U ∩ V, Tendsto (fun n => exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω)) atTop (𝓝 p)) ∧
      ∀ n, x₀ ∈ lev U (l n) ∩ lev V (l' n) → exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω) ∉ lev U (l n) →
        0 < c * room U (exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω)) ∧
        closedBall (exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω)) (c * room U (exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω))) ⊆ U ∩ V ∧
        c * room (U ∩ V) (exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω)) ≤ c * room U (exitPoint (lev U (l n) ∩ lev V (l' n)) (Z · ω)) := by
  have sA : U ∩ V ⊆ H := inter_subset_left.trans s
  have hs : ∀ n, lev U (l n) ∩ lev V (l' n) ⊆ U ∩ V := fun n => inter_subset_inter (lev_sub o s _) (lev_sub o' s' _)
  refine ⟨⟨_, exitPoint_not_mem (o.inter o') hγ (fin_of hf sA), (exit_tendsto hs (fun A hA hAU => ?_) hγ (fin_of hf sA)).2⟩, fun n hn hE => ?_⟩
  · filter_upwards [t.eventually (lev_compact o s hA (hAU.trans inter_subset_left)), t'.eventually (lev_compact o' s' hA (hAU.trans inter_subset_right))]
      with n a b
    exact subset_inter a b
  · obtain ⟨b1, b2⟩ := side_ball (hl n) hc hcm hγ (by rw [hx]; exact hn) (fin_of hf ((hs n).trans sA)) hE
    exact ⟨b1, b2, mul_le_mul_of_nonneg_left (room_anti inter_subset_left s _) hc.le⟩

end IGBlueprint.Lib.N78_Mse
