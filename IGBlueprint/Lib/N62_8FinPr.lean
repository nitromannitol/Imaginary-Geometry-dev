import IGBlueprint.Lib.N62_8FinPrDet

/-!
# Node 62.8: contacts of two rays

`pairStepE`: every contact of two ordinary flow line rays of one field that is not an incoming merge is seen by two fresh
passages of the same field, which satisfy the frozen local rule, trace their flow line heights and have record caps in the graph test
with the bank on the receiver as close to the contact as one likes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}

/-- The conclusion at one sample. -/
def Seen (k : ℝ) (T : GraphTest) {U : Window} (h : Fld U) (a b : Passage) (D : Set ℂ) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → a.pos s ∈ D → ¬ a.sameIn b s t →
    ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ U ∧ a.pos s ∈ points O ∧
      Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
      Banked k h A s' ∧ (∀ᶠ r in 𝓝 t', Banked k h C r) ∧ LandBankE k T (restrictField O h) A C s' t'

/-- **Contacts in one disc.** -/
theorem pair_disc (hk : flowing k) (hP : IsProbabilityMeasure P) {b : Background} (hb : b.fits (sd k)) {z₀ z₁ : ℂ} {θ₀ θ₁ : ℝ}
    {h : Ω → Fld b.U} {γ₀ γ₁ : Ω → Ray} (hh : HasLawOn P h b.law) (hs₀ : RaySample b (sd k) P z₀ θ₀ h γ₀)
    (hs₁ : RaySample b (sd k) P z₁ θ₁ h γ₁) {T : GraphTest} (hT : usualGraph k T) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqU : closedBall q ρ ⊆ points b.U) (h₀ : z₀ ∉ ball q ρ) (h₁ : z₁ ∉ ball q ρ) :
    ∀ᵐ x ∂P, Seen k T (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) (Passage.ray b.U z₁ (γ₁ x) k θ₁) (ball q (ρ / 2)) := by
  obtain ⟨n, hn⟩ := shadow_any hk hP hb hh hs₀ hρ hqU h₀ Ω
  suffices H : ∀ n₀, ∀ᵐ x ∂P, n x = n₀ →
      Seen k T (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) (Passage.ray b.U z₁ (γ₁ x) k θ₁) (ball q (ρ / 2)) from
    (ae_all_iff.2 H).mono fun x hx => hx _ rfl
  intro n₀
  obtain ⟨W₀, S₀, _, _, J₀, Z₀, Y₀, Λ₀, c₀, w₀, g₀, δ₀, H₀⟩ := hn n₀ P id measurable_id Measure.map_id
  have p₀ := H₀.prob
  obtain ⟨m, hm⟩ := shadow_any hk hP hb hh hs₁ hρ hqU h₁ W₀
  suffices H : ∀ n₁, ∀ᵐ x ∂P, n x = n₀ → m x = n₁ →
      Seen k T (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) (Passage.ray b.U z₁ (γ₁ x) k θ₁) (ball q (ρ / 2)) from
    (ae_all_iff.2 H).mono fun x hx hx0 => hx _ hx0 rfl
  intro n₁
  obtain ⟨W₁, S₁, _, _, J₁, Z₁, Y₁, Λ₁, c₁, w₁, g₁, δ₁, H₁⟩ := hm n₁ J₀ Z₀ H₀.mZ H₀.fst
  have p₁ := H₁.prob
  have l₀ := H₀.probΛ
  have l₁ := H₁.probΛ
  have m₀ : Measurable (Y₀ ∘ Z₁) := H₀.mY.comp H₁.mZ
  have a₀ : J₁.map (Y₀ ∘ Z₁) ≪ Λ₀ := by
    rw [← Measure.map_map H₀.mY H₁.mZ, H₁.fst]; exact H₀.snd
  set O := ballWin q (ρ / 2) with hO
  have F₀ := ae_all_iff.2 fun i => ae_of_ae_map m₀.aemeasurable
    (a₀.ae_le (ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 H₀.fits (H₀.ray i)))
  have F₁ := ae_all_iff.2 fun i => ae_of_ae_map H₁.mY.aemeasurable
    (H₁.snd.ae_le (ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 H₁.fits (H₁.ray i)))
  have V₀ := ae_of_ae_map H₁.mZ.aemeasurable (H₁.fst.symm ▸ H₀.field.and H₀.near)
  have key := ae_all_iff.2 fun i₀ : ℕ => ae_all_iff.2 fun i₁ : ℕ => ae_all_iff.2 fun q' : ℚ × ℚ => ae_all_iff.2 fun r : ℚ =>
    ae_all_iff.2 fun N₀ : ℤ => ae_all_iff.2 fun N₁ : ℤ => ae_all_iff.2 fun hr : 0 < (r : ℝ) =>
    ae_all_iff.2 fun e : ballWin (ratC q') r ≤ O => ae_all_iff.2 fun u₀ : w₀ i₀ ∉ ball (ratC q') r =>
    ae_all_iff.2 fun u₁ : w₁ i₁ ∉ ball (ratC q') r =>
      helpers_fresh hk m₀ H₁.mY a₀ H₁.snd H₀.fits H₁.fits H₀.law H₁.law (H₀.ray i₀) (H₁.ray i₁) hT (e.trans H₀.le) (e.trans H₁.le)
        (j₀ := discSheet (w₀ i₀) (ratC q') N₀) (j₁ := discSheet (w₁ i₁) (ratC q') N₁) rfl rfl (discSheet_over hr u₀ N₀)
        (discSheet_over hr u₁ N₁)
  have main : ∀ᵐ x ∂J₀, n (Z₀ x) = n₀ → m (Z₀ x) = n₁ → Seen k T (h (Z₀ x)) (Passage.ray b.U z₀ (γ₀ (Z₀ x)) k θ₀)
      (Passage.ray b.U z₁ (γ₁ (Z₀ x)) k θ₁) (ball q (ρ / 2)) := by
    refine (H₁.back (fun e => n (Z₀ (Z₁ e)) = n₀ → m (Z₀ (Z₁ e)) = n₁ → Seen k T (h (Z₀ (Z₁ e)))
      (Passage.ray b.U z₀ (γ₀ (Z₀ (Z₁ e))) k θ₀) (Passage.ray b.U z₁ (γ₁ (Z₀ (Z₁ e))) k θ₁) (ball q (ρ / 2))) ?_).mono
      fun x ⟨e, he, h1⟩ => he ▸ h1
    filter_upwards [F₀, F₁, V₀, H₁.field, H₁.near, key] with e f₀ f₁ ⟨v₀, near₀⟩ v₁ near₁ hK k₀ k₁ s hs t ht hst hsD hin
    have hsO : (Passage.ray b.U z₀ (γ₀ (Z₀ (Z₁ e))) k θ₀).pos s ∈ points O := by rw [hO, points_ball]; exact hsD
    obtain ⟨i₀, s', T₀, fr₀⟩ := near₀ k₀ s hs hsO
    obtain ⟨i₁, t', T₁, fr₁⟩ := near₁ k₁ t ht (hst ▸ hsO)
    have x₀ : (Passage.ray b.U z₀ (γ₀ (Z₀ (Z₁ e))) k θ₀).pos s ≠ w₀ i₀ := T₀.pos ▸ Fine.ray_ne (f₀ i₀) T₀.hb k θ₀
    have x₁ : (Passage.ray b.U z₀ (γ₀ (Z₀ (Z₁ e))) k θ₀).pos s ≠ w₁ i₁ := hst ▸ T₁.pos ▸ Fine.ray_ne (f₁ i₁) T₁.hb k θ₁
    obtain ⟨q', r, hr, r1, r2, r3, r4⟩ := exists_disc2 O.isOpen hsO x₀ x₁
    have r5 : ballWin (ratC q') r ≤ O := fun y hy => r1 (ball_subset_closedBall (by rw [← points_ball]; exact hy))
    have r6 : (Passage.ray b.U z₀ (γ₀ (Z₀ (Z₁ e))) k θ₀).pos s ∈ points (ballWin (ratC q') r) := by
      rw [points_ball]; exact ball_subset_ball (by linarith) r4
    have y₀ : (Passage.ray c₀.U (w₀ i₀) (δ₀ (Y₀ (Z₁ e)) i₀) k θ₀).pos s' ∈ points (ballWin (ratC q') r) := T₀.pos ▸ r6
    have y₁ : (Passage.ray c₁.U (w₁ i₁) (δ₁ (Y₁ e) i₁) k θ₁).pos t' ∈ points (ballWin (ratC q') r) := T₁.pos ▸ hst ▸ r6
    obtain ⟨N₀, hN₀⟩ := exists_marked hr r2 (f₀ i₀) T₀.hb (by rw [Fine.ray_atPoint (f₀ i₀) T₀.hb k θ₀]; exact y₀) 0
    obtain ⟨N₁, hN₁⟩ := exists_marked hr r3 (f₁ i₁) T₁.hb (by rw [Fine.ray_atPoint (f₁ i₁) T₁.hb k θ₁]; exact y₁) 0
    have hOU : O ≤ b.U := fun y hy => hqU (by
      have : y ∈ ball q (ρ / 2) := by rw [← points_ball]; exact hy
      exact ball_subset_closedBall (ball_subset_ball (by linarith) this))
    have E₀ : restrictField (ballWin (ratC q') r) (g₀ (Y₀ (Z₁ e))) = restrictField (ballWin (ratC q') r) (h (Z₀ (Z₁ e))) := by
      rw [← restrict_restrict r5 H₀.le, v₀ k₀, restrict_restrict r5 hOU]; rfl
    have E₁ : restrictField (ballWin (ratC q') r) (g₁ (Y₁ e)) = restrictField (ballWin (ratC q') r) (h (Z₀ (Z₁ e))) := by
      rw [← restrict_restrict r5 H₁.le, v₁ k₁, restrict_restrict r5 hOU]
    obtain ⟨g1, g2, g3, g4⟩ := hK i₀ i₁ q' r N₀ N₁ hr r5 r2 r3 (E₀.trans E₁.symm) s' t'
      ⟨fr₀, fr₁, (T₀.pos.trans hst).trans T₁.pos.symm⟩ y₀ hN₀ hN₁ fun h7 => hin (sameIn_tr T₀.symm T₁.symm h7)
    exact contact (r5.trans hOU) T₀ T₁ hst r6 fr₀ fr₁ E₀ g1 g2 g3 g4
  exact (H₀.back _ main).mono fun x ⟨e, he, h1⟩ => he ▸ h1

/-- **Step 3.** -/
theorem pairStepE (hk : flowing k) : PairStepE k := by
  intro Ω ι _ _ B P z θ h γ ⟨_, hb, hP, hh, hr⟩ T hT
  have hF := ae_all_iff.2 fun i => ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 hb (hr i)
  have hD := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun q : ℚ × ℚ => ae_all_iff.2 fun ρ : ℚ =>
    ae_all_iff.2 fun hρ : 0 < (ρ : ℝ) => ae_all_iff.2 fun hq : closedBall (ratC q) ρ ⊆ points B.U =>
    ae_all_iff.2 fun h₀ : z i ∉ ball (ratC q) ρ => ae_all_iff.2 fun h₁ : z j ∉ ball (ratC q) ρ =>
      pair_disc hk hP hb hh (hr i) (hr j) hT hρ hq h₀ h₁
  filter_upwards [hF, hD] with x hx hd i j
  refine ⟨(hx i).isPath, (hx j).isPath, fun s hs t ht hst hin => ?_⟩
  have h1 : (Passage.ray B.U (z i) (γ x i) k (θ i)).pos s ∈ points B.U := by
    obtain ⟨n, h1, -, h2⟩ := (hx i).at_live hs
    have h3 := (hx i).walks.inside n s h1
    rw [← h2 s le_rfl] at h3
    rw [show (Passage.ray B.U (z i) (γ x i) k (θ i)).pos s = _ from (hx i).pos_eq hs]
    exact N25_1Fin.mem_around.1 h3
  obtain ⟨q, ρ, hρ, h2, h3, h4, h5⟩ := exists_disc2 B.U.isOpen h1 (Fine.ray_ne (hx i) hs k (θ i))
    (hst ▸ Fine.ray_ne (hx j) ht k (θ j))
  exact hd i j q ρ hρ h2 h3 h4 s hs t ht hst h5 hin

end IGBlueprint.Lib.N62_8Fin
