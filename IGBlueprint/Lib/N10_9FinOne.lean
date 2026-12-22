import IGBlueprint.Lib.N10_9FinSites

/-!
# Node 10.9: the estimate for one chord

`ret_sites`: returns at all prescribed levels. `site_bound`: patterns at all prescribed sites.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin

variable {k l r : ℝ}

/-- **Returns through crosscuts at separated levels.** -/
theorem back_sites (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {x y : ℝ}, Pos ε x y → ∀ {Φ : SphereMap}, Zp Φ → ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g →
      ∀ {ι : Type} (S : Finset ι) {h : ι → ℝ} {γ : ι → ℝ → Sph} {a : ι → Side → ℝ},
        (∀ i ∈ S, CutAt Φ β (h i) (γ i) (a i)) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → g + 1/2 < |h i - h j|) →
        chordal k (.two l r x y) {c | ∀ i ∈ S, Back Φ (γ i) (h i) g c} ≤ ENNReal.ofReal (θ ^ S.card) := by
  obtain ⟨G, hG, H⟩ := back_bound hk hl hr ε hθ
  refine ⟨G, hG, fun {x y} hxy {Φ} hΦ {β g} hβ hg {ι} S {h γ a} hC hS => ?_⟩
  have hP := (show Two k l r x y (chordal k (.two l r x y)) from Or.inl rfl).prob hk hl hr hxy.nonneg.1 hxy.nonneg.2
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  obtain ⟨e, he, -, hinc⟩ := enum_sites S h (by linarith) hS hne
  refine (measure_mono fun c hc i hi => ?_).trans (H hxy hΦ hβ hg (m := S.card) (γ := fun i => γ (e i))
    (a := fun i => a (e i)) (h := fun i => h (e i)) (fun i hi => hC _ (he i hi)) fun i j hij hj => ?_)
  · exact hc _ (he i hi)
  · have := hinc i j hij hj; linarith

/-- **Returns at separated levels.** -/
theorem ret_sites (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {x y : ℝ}, Pos ε x y → ∀ {Φ : SphereMap}, Zp Φ → ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g →
      ∀ {ι : Type} (S : Finset ι) {h : ι → ℝ}, (∀ i ∈ S, HasCut Φ β (h i)) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → g + 1/2 < |h i - h j|) →
        chordal k (.two l r x y) {c | ∀ i ∈ S, Occ (Φ ∘ c.rep) (Rt (h i) g)} ≤ ENNReal.ofReal (θ ^ S.card) := by
  classical
  obtain ⟨G, hG, H⟩ := back_sites hk hl hr ε hθ
  refine ⟨G, hG, fun {x y} hxy {Φ} hΦ {β g} hβ hg {ι} S {h} hC hS => ?_⟩
  have hC' : ∀ i : ι, ∃ (γ : ℝ → Sph) (a : Side → ℝ), i ∈ S → CutAt Φ β (h i) γ a := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨γ, a, h1⟩ := hC i hi
      exact ⟨γ, a, fun _ => h1⟩
    · exact ⟨fun _ => pt 0, fun _ => 0, fun h1 => absurd h1 hi⟩
  choose γ a hγ using hC'
  refine (measure_mono_ae ?_).trans (H hxy hΦ hβ hg S hγ hS)
  filter_upwards [(show Two k l r x y (chordal k (.two l r x y)) from Or.inl rfl).good hk hl hr
    hxy.nonneg.1 hxy.nonneg.2] with c hc hcc i hi
  exact back_of_ret (by linarith) (hγ i hi) hc (hcc i hi)

theorem two_single (l r x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : -2 < l) (hr : -2 < r) :
    (Word.two l r x y).single l r :=
  ⟨(two_ok hl hr hx hy).legal.1, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩

/-- **Patterns at separated sites.** -/
theorem site_bound (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G θ' : ℝ, 0 < G ∧ 0 < θ' ∧ ∀ {x y : ℝ}, Pos ε x y → ∀ {P : Side → Prop},
      (∀ s, P s → (Word.two l r x y).protects k s) → ∀ {Φ : SphereMap}, Zp Φ → ∀ {β g A A₁ A₂ : ℝ}, 0 ≤ β →
      β + G ≤ g → 0 ≤ A → A + g ≤ A₁ → A₁ + g ≤ A₂ → ∀ {ι : Type} (S : Finset ι) {h : ι → ℝ},
      (∀ i ∈ S, ∀ κ, HasCut Φ β (h i + lv A₁ A₂ κ)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → A₁ + A₂ + g < |h i - h j|) → ∀ {O : ι → Set Tr}, (∀ i, IsOpen (O i)) →
      (∀ i ∈ S, ∀ x ∈ O i, high (h i - A) x.1 ∧ low (h i + A) x.2.2) →
      (∀ i ∈ S, Win k l r P Φ (h i - A₂ + g) (O i) (NC (h i) A₁ g) (ENNReal.ofReal θ')) →
      chordal k (.two l r x y) {c | ∀ i ∈ S, Occ (Φ ∘ c.rep) (O i)} ≤ ENNReal.ofReal (θ ^ S.card) := by
  classical
  obtain ⟨θ₁, hθ₁, hθ₁1, Hsp⟩ := sp_iUnion hθ (T := 4)
  obtain ⟨G₁, hG₁, H1⟩ := back_sites hk hl hr ε hθ₁
  obtain ⟨K, c₀, hK, hc₀, H2⟩ := prod_bound hk hl hr
  -- the gap that makes a late return rare
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : ℝ, ∀ t, G₂ ≤ t → K * Real.exp (-c₀ * t) ≤ θ₁ / 4 := by
    have h2 : Tendsto (fun t : ℝ => K * Real.exp (-c₀ * t)) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc₀))).const_mul K
    rw [mul_zero] at h2
    exact eventually_atTop.1 (h2.eventually_le_const (by positivity))
  refine ⟨max G₁ (max (G₂ + 1/2) (3/2)), θ₁ / 2, by positivity, by positivity,
    fun {x y} hxy {P} hP {Φ} hΦ {β g A A₁ A₂} hβ hg hA hA₁ hA₂ {ι} S {h} hC hS {O} hO hOA hwin => ?_⟩
  have g1 : β + G₁ ≤ g := by have := le_max_left G₁ (max (G₂ + 1/2) (3/2)); linarith
  have g2 : β + (G₂ + 1/2) ≤ g := by
    have := (le_max_left (G₂ + 1/2) (3/2)).trans (le_max_right G₁ _); linarith
  have g3 : β + 3/2 ≤ g := by
    have := (le_max_right (G₂ + 1/2) (3/2)).trans (le_max_right G₁ _); linarith
  have hg0 : 0 < g := by linarith
  have hx := hxy.nonneg.1
  have hy := hxy.nonneg.2
  have hok := two_ok hl hr hx hy
  set w := Word.two l r x y with hw
  have hμ2 : Two k l r x y (chordal k w) := Or.inl rfl
  have hPr := hμ2.prob hk hl hr hx hy
  have hPs := isProbabilityMeasure_stageLaw' hk.1 hok.legal.1
  have hW : Wcl k l r P w := ⟨two_single l r x y hx hy hl hr, hP⟩
  have hpm := PathMeasurable.aemeasurable_path hk.1 hok.legal.1
  -- the crosscuts
  have hC' : ∀ (i : ι) (κ : Fin 3), ∃ (γ : ℝ → Sph) (a : Side → ℝ), i ∈ S → CutAt Φ β (h i + lv A₁ A₂ κ) γ a :=
    fun i κ => by
      by_cases hi : i ∈ S
      · obtain ⟨γ, a, h1⟩ := hC i hi κ
        exact ⟨γ, a, fun _ => h1⟩
      · exact ⟨fun _ => pt 0, fun _ => 0, fun h1 => absurd h1 hi⟩
  choose γ a hγ using hC'
  -- the types of failure
  set U : ℕ → {i // i ∈ S} → Stage → Prop := fun t i c =>
    if ht : t < 3 then Back Φ (γ i ⟨t, ht⟩) (h i + lv A₁ A₂ ⟨t, ht⟩) g c.path
    else c ∈ Gd ∧ Bad Φ (γ i) (h i) A₁ A₂ g (O i) c with hU
  have hUs : ∀ t < 4, Sp (stageLaw k w) θ₁ (U t) := by
    intro t ht S'
    have hS' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → A₁ + A₂ + g < |h i - h j| := fun i _ j _ hij =>
      hS i i.2 j j.2 fun e => hij (Subtype.ext e)
    by_cases h3 : t < 3
    · have h4 : {c : Stage | ∀ i ∈ S', U t i c} = (fun c : Stage => c.path) ⁻¹' {c | ∀ i ∈ S',
          Back Φ (γ i ⟨t, h3⟩) (h i + lv A₁ A₂ ⟨t, h3⟩) g c} := by
        ext c; simp only [hU, dite_eq_left h3, mem_ofPred_eq, mem_preimage]
      rw [h4]
      refine (Measure.le_map_apply hpm _).trans ?_
      refine H1 hxy hΦ hβ g1 S' (h := fun i => h i + lv A₁ A₂ ⟨t, h3⟩) (γ := fun i => γ i ⟨t, h3⟩)
        (a := fun i => a i ⟨t, h3⟩) (fun i _ => hγ i ⟨t, h3⟩ i.2) fun i hi j hj hij => ?_
      have := hS' i hi j hj hij
      show g + 1/2 < |h i + lv A₁ A₂ ⟨t, h3⟩ - (h j + lv A₁ A₂ ⟨t, h3⟩)|
      rw [add_sub_add_right_eq_sub]
      linarith
    · have h4 : {c : Stage | ∀ i ∈ S', U t i c} = {c | ∀ i ∈ S', c ∈ Gd ∧ Bad Φ (γ i) (h i) A₁ A₂ g (O i) c} := by
        ext c; simp only [hU, dite_eq_right h3, mem_ofPred_eq]
      rw [h4]
      rcases S'.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
      obtain ⟨e, he, -, hinc⟩ := enum_sites S' (fun i => h i) (by linarith) hS' hne
      have h5 := H2 hW (Φ := Φ) (N := S'.card) (γ := fun i => γ (e i)) (b := fun i => a (e i))
        (h := fun i => h (e i)) (A₁ := A₁) (A₂ := A₂) (g := g) (β := β) (O := fun i => O (e i))
        (θ := ENNReal.ofReal (θ₁ / 2)) ⟨hΦ, fun i _ κ => (hγ _ κ (e i).2).wc, fun i _ κ => (hγ _ κ (e i).2).lev,
          fun i j hij hj => by have := hinc i j hij hj; linarith, fun i _ => (hγ _ 0 (e i).2).zero⟩
        (by linarith) hA₂ hβ g3 (fun i => hO _)
        (fun i _ κ => (ae_chordal' hk.1 hok.legal.1).1 (cut_routes hk hl hr hx hy hμ2 hΦ hβ (hγ _ κ (e i).2)).1)
        (fun i _ => hwin _ (e i).2)
      refine (measure_mono fun c hc => ?_).trans (h5.trans ?_)
      · obtain ⟨i₀, hi₀⟩ := hne
        exact ⟨(hc i₀ hi₀).1, fun i hi => (hc _ (he i hi)).2⟩
      · have h6 := hG₂ (g - β - 1/2) (by linarith)
        have h7 : ENNReal.ofReal (θ₁ / 2) + 2 * ENNReal.ofReal (K * Real.exp (-c₀ * (g - β - 1/2))) ≤
            ENNReal.ofReal θ₁ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        rw [ENNReal.ofReal_pow hθ₁.le]
        exact pow_le_pow_left' h7 _
  have hfin := Hsp hUs Finset.univ
  rw [Finset.card_univ, Fintype.card_coe] at hfin
  refine (chordal_le hk.1 hok.legal.1 _).trans ((measure_mono_ae ?_).trans hfin)
  have hgood := ae_of_ae_map hpm (hμ2.good hk hl hr hx hy)
  filter_upwards [ae_full hk hok.legal, hgood] with c hc hcg hcc i _
  show ∃ t < 4, U t i c
  by_cases hb : ∃ κ, Back Φ (γ i κ) (h i + lv A₁ A₂ κ) g c.path
  · obtain ⟨κ, hκ⟩ := hb
    refine ⟨κ, by omega, ?_⟩
    simp only [hU, dite_eq_left κ.2]
    exact hκ
  · push Not at hb
    refine ⟨3, by norm_num, ?_⟩
    simp only [hU, lt_irrefl, dite_false]
    exact ⟨hc.gd, bad_of hΦ hg0 hA₁ hA hA₂ (fun κ => hγ i κ i.2) (hO _) (hOA i i.2) hc hcg hb (hcc i i.2)⟩

end IGBlueprint.Lib.N10_9Fin
