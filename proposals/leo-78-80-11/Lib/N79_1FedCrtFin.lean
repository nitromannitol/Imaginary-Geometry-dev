import IGBlueprint.Lib.N79_1FedCrtSid
import IGBlueprint.Lib.N79_1FedCrtFld

/-!
# `CopyRoot` of node 79.1: the outermost turn

`Given`: the path, its time `t` at a repeated contact at the height `q`, and the roots of the lines along all earlier turns. `Given.done`: the claim of `CopyRoot` for one
root of the outermost turn, once the other turns and the line of angle 0 are on the other side. `Given.above`, `Given.below`: the two sides of the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedCrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N79_1Cross (ext value_pt)
open IGBlueprint.Lib.N79_1RulBas (Along Fits lowAngle back lift_line start_below start_above)
open IGBlueprint.Lib.N79_1RulOrd (Graph deck_eq)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {c ε : ℚ} {g : HField} {A : Curve} {R d q t : ℝ}

/-- The order of two proper curves, seen from the second one. -/
theorem fits_right {y₁ y₂ a : ℝ} {γ₁ γ₂ : ℝ≥0 → ℂ} {M₁ M₂ : Curve} (h1 : Fits M₁ (-y₁) a γ₁) (h2 : Fits M₂ (-y₂) a γ₂) (hy : y₁ ≤ y₂)
    (hs : range γ₂ ⊆ closedLeftSide γ₁) : range γ₁ ⊆ closedRightSide γ₂ :=
  range_subset_closedRightSide h1.1 h2.1 (by rw [h1.2.1]; exact Complex.ofReal_im _) (by rw [h2.2.1]; exact Complex.ofReal_im _)
    (by rw [h1.2.1, h2.2.1, Complex.ofReal_re, Complex.ofReal_re]; linarith) hs

/-- An earlier contact at the time `u`, `j` turns away. -/
def Meet (A : Curve) (q : ℝ) (j : ℤ) (u : ℝ) : Prop := A.run u = N79_1FedPsd.lift j ((-q : ℝ) : ℂ)

/-- What is known at the repeated contact. -/
structure Given (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (g : HField) (A : Curve) (R d q t : ℝ) : Prop where
  graph : Graph R A ((d : ℂ) * Complex.I)
  simple : A.Simple
  lt1 : t < 1
  facts : Facts p I c ε g
  roots : ∀ u ∈ Ioo 0 t, ∀ j : ℤ, Meet A q j u → ∀ r : ℝ, 0 < r → ∃ y : ℚ, |(y:ℝ) - q| < r ∧ Rdy p I c ε y j ∧ ∃ τ ∈ Ioo (0:ℝ) 1, Copies A (ln p I c ε y j g) j u τ
  some : ∃ (j : ℤ), ∃ u ∈ Ioo 0 t, Meet A q j u
  pos : ∀ u ∈ Icc 0 t, u < t → ∀ j : ℤ, Meet A q j u → 0 < u
  up : d < q → ∀ u ∈ Ioo 0 t, ∀ j : ℤ, Meet A q j u → j < 0 ∧ d < q + fullTurn * j
  down : q < d → ∀ u ∈ Ioo 0 t, ∀ j : ℤ, Meet A q j u → 0 < j ∧ q + fullTurn * j < d

namespace Given

variable (H : Given p I c ε g A R d q t)
include H

theorem mem {u : ℝ} (hu : u ∈ Ioo 0 t) : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, hu.2.trans H.lt1⟩

theorem low_at {u : ℝ} (hu : u ∈ Ioo 0 t) {j : ℤ} (h : Meet A q j u) : low A j u = ((-q : ℝ) : ℂ) :=
  (low_lift H.graph ⟨(H.mem hu).1.le, (H.mem hu).2.le⟩).1 h

theorem at_f {u : ℝ} (hu : u ∈ Ioo 0 t) {j : ℤ} (h : Meet A q j u) : (deck (-j) ∘ ext A) u = (q : ℂ) * Complex.I := by
  refine back_inj ((H.low_at hu h).trans ?_)
  unfold back; push_cast; linear_combination (-(q:ℂ)) * Complex.I_mul_I

/-- **The claim for one root**, from the sides of the other lines. -/
theorem done {k : ℤ} {t' : ℝ} (ht' : t' ∈ Ioo 0 t) (hk : Meet A q k t') {y : ℚ} (hr : Rdy p I c ε y k) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hC : Copies A (ln p I c ε y k g) k t' τ) (hyq : (y:ℝ) ≠ q) {a : ℝ} (ha : τ < a) (ha1 : a < 1) {γ : ℝ≥0 → ℂ} {S : Set ℂ}
    (hγ : Fits (ln p I c ε y k g) (-(y:ℝ)) a γ) (hS : S = rightSide γ ∨ S = leftSide γ)
    (hL : Rdy p I c ε y 0 → ∃ γ₁, Fits (ln p I c ε y 0 g) (-(y:ℝ)) a γ₁ ∧ range γ₁ ⊆ S ∪ seedRayClosure γ)
    (hLa : ∀ τ' ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ' = pt ((-q : ℝ) : ℂ) → Rdy p I c ε y 0 → τ' < a)
    (hj : ∀ j : ℤ, j ≠ k → ∀ u ∈ Ioo 0 t, Meet A q j u → ∃ (γ₂ : ℝ≥0 → ℂ) (ν : ℝ → ℝ≥0), Along (deck (-j) ∘ ext A) γ₂ u 0 ν ∧ ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ζ ∈ range γ₂ → ζ ∉ S) :
    Rdy p I c ε y k ∧ (∀ᶠ ζ in 𝓝 (((-q : ℝ)) : ℂ), pt ζ ∈ (ln p I c ε y k g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t) ∧
    ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k ((-q : ℝ) : ℂ) ∧ ∃ (γ' : ℝ≥0 → ℂ) (a τ : ℝ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits (ln p I c ε y k g) (-(y : ℝ)) a γ' ∧ τ ∈ Ioo 0 a ∧
      (ln p I c ε y k g).run τ = pt ((-q : ℝ) : ℂ) ∧ γ' = γ ∧ Along (deck (-k) ∘ ext A) γ' t' 0 ν ∧
      (Rdy p I c ε y 0 → (∃ τ' ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ' = pt ((-q : ℝ) : ℂ)) →
        ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), pt ζ ∈ (ln p I c ε y 0 g).trace → ζ ∈ S ∨ ζ ∈ range γ') ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ S := by
  have e0 := H.low_at ht' hk
  obtain ⟨ν, al⟩ := hC.along hγ ha ha1
  have hoff : ∀ {z : ℂ}, z ∈ range γ → z ∉ S := fun hz hzS => by
    rcases hS with rfl | rfl
    · exact connectedComponentIn_subset _ _ hzS (.inl hz)
    · exact connectedComponentIn_subset _ _ hzS (.inl hz)
  refine ⟨hr, ?_, t', ht', hk, γ, a, τ, ν, ha1, hγ, ⟨hτ.1, ha⟩, ?_, rfl, al, ?_, ?_⟩
  · rw [← e0]; exact wall_of H.graph H.simple (H.facts.simple y k hr) hC ht'.2 H.lt1.le
  · rw [hC.at_time, e0]
  · rintro h1 ⟨τ', hτ', e1⟩
    obtain ⟨γ₁, ⟨-, -, σ, -, f4⟩, f5⟩ := hL h1
    have n1 := near_time (H.facts.simple y 0 h1) ⟨hτ'.1.le, hτ'.2.le⟩ OnePoint.continuous_coe (z := ((-q : ℝ) : ℂ)) e1 (Iio_mem_nhds (hLa τ' hτ' e1 h1))
    have n2 : ∀ᶠ ζ : ℂ in 𝓝 ((-q : ℝ) : ℂ), ζ.re ≠ (γ 0).re := by
      refine Complex.continuous_re.continuousAt.eventually_ne ?_
      rw [hγ.2.1, Complex.ofReal_re, Complex.ofReal_re]
      exact fun h => hyq (neg_injective h).symm
    filter_upwards [n1, n2] with ζ m1 m2
    rintro ⟨s, hs, e⟩
    have h2 := f4 s ⟨hs.1, (show s < a from m1 s hs e).le⟩
    rw [e] at h2
    have h3 : ζ ∈ S ∪ seedRayClosure γ := f5 ⟨σ s, h2.symm⟩
    rcases h3 with h3 | h3 | h3
    · exact .inl h3
    · exact .inr h3
    · exact absurd h3.1 m2
  · intro s hs
    refine all_turns H.graph (hs.trans H.lt1).le fun j => ?_
    by_cases hm : N79_1FedPsd.lift j ((-q : ℝ) : ℂ) ∈ A.run '' Icc 0 s
    swap
    · exact no_turn hm _
    obtain ⟨u, hu, e⟩ := hm
    have hut : u < t := hu.2.trans_lt hs
    have hu' : u ∈ Ioo 0 t := ⟨H.pos u ⟨hu.1, hut.le⟩ hut j e, hut⟩
    have hsub : A.run '' Icc 0 s ⊆ A.run '' Icc 0 1 := image_mono (Icc_subset_Icc_right (hs.trans H.lt1).le)
    by_cases hjk : j = k
    · subst hjk
      have := on_curve H.graph H.simple (H.mem ht') al
      rw [e0] at this
      exact this.mono fun ζ h1 h2 => hoff (h1 (hsub h2))
    · obtain ⟨γ₂, ν₂, al₂, h3⟩ := hj j hjk u hu' e
      have := on_curve H.graph H.simple (H.mem hu') al₂
      rw [H.low_at hu' e] at this
      filter_upwards [this, h3] with ζ h1 h2 h4 using h2 (h1 (hsub h4))

/-- A time after the contact and after the contact of the line of angle 0. -/
theorem exists_time (y : ℚ) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) : ∃ a ∈ Ioo (0:ℝ) 1, τ < a ∧
    ∀ τ' ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ' = pt ((-q : ℝ) : ℂ) → Rdy p I c ε y 0 → τ' < a := by
  by_cases h : ∃ τ₀ ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ₀ = pt ((-q : ℝ) : ℂ)
  · obtain ⟨τ₀, h0, e0⟩ := h
    obtain ⟨a, a1, a2⟩ := exists_between (max_lt hτ.2 h0.2)
    refine ⟨a, ⟨hτ.1.trans ((le_max_left _ _).trans_lt a1), a2⟩, (le_max_left _ _).trans_lt a1, fun τ' h1 e1 h2 => ?_⟩
    rw [H.facts.simple y 0 h2 ⟨h1.1.le, h1.2.le⟩ ⟨h0.1.le, h0.2.le⟩ (e1.trans e0.symm)]
    exact (le_max_right _ _).trans_lt a1
  · obtain ⟨a, a1, a2⟩ := exists_between hτ.2
    exact ⟨a, ⟨hτ.1.trans a1, a2⟩, a1, fun τ' h1 e1 _ => absurd ⟨τ', h1, e1⟩ h⟩

/-- The two sides near the contact for two proper curves along the outermost turn. -/
theorem two {k : ℤ} {t' : ℝ} (ht' : t' ∈ Ioo 0 t) (hk : Meet A q k t') {γ γ' : ℝ≥0 → ℂ} {ν ν' : ℝ → ℝ≥0} (h : Along (deck (-k) ∘ ext A) γ t' 0 ν)
    (h' : Along (deck (-k) ∘ ext A) γ' t' 0 ν') :
    ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), (ζ ∈ rightSide γ → ζ ∉ closedLeftSide γ') ∧ (ζ ∈ leftSide γ → ζ ∉ closedRightSide γ') := by
  have h1 := clash (lift_line H.graph (-k)).1 h h'
  rwa [show back 0 ((deck (-k) ∘ ext A) t') = ((-q : ℝ) : ℂ) from H.low_at ht' hk] at h1

/-- **The contacts above the start.** -/
theorem above (hd : d < q) {δ : ℝ} (hδ : 0 < δ) : ∃ (y : ℚ) (k : ℤ), |(y:ℝ) - q| < δ ∧ (y:ℝ) < q ∧ k < 0 ∧
    Rdy p I c ε y k ∧ (∀ᶠ ζ in 𝓝 (((-q : ℝ)) : ℂ), pt ζ ∈ (ln p I c ε y k g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t) ∧
    ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k ((-q : ℝ) : ℂ) ∧ ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits (ln p I c ε y k g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      (ln p I c ε y k g).run τ = pt ((-q : ℝ) : ℂ) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (Rdy p I c ε y 0 → (∃ τ' ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ' = pt ((-q : ℝ) : ℂ)) →
        ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), pt ζ ∈ (ln p I c ε y 0 g).trace → ζ ∈ rightSide γ ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ rightSide γ := by
  obtain ⟨k, ⟨t', ht', hk⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => ∃ u ∈ Ioo 0 t, Meet A q j u)
    ⟨0, fun j ⟨u, hu, h⟩ => (H.up hd u hu j h).1.le⟩ H.some
  obtain ⟨k0, kd⟩ := H.up hd t' ht' k hk
  obtain ⟨y, y1, y2, τ, hτ, hC⟩ := H.roots t' ht' k hk δ hδ
  obtain ⟨a, ha, ha1, ha2⟩ := H.exists_time y hτ
  have haI : a ∈ Ico (0:ℝ) 1 := ⟨ha.1.le, ha.2⟩
  obtain ⟨γ, hγ, hL⟩ : ∃ γ, Fits (ln p I c ε y k g) (-(y:ℝ)) a γ ∧
      (Rdy p I c ε y 0 → ∃ γ₁, Fits (ln p I c ε y 0 g) (-(y:ℝ)) a γ₁ ∧ range γ₁ ⊆ rightSide γ ∪ seedRayClosure γ) := by
    by_cases h0 : Rdy p I c ε y 0
    · obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := H.facts.order y y 0 k le_rfl k0 h0 y2 a haI
      exact ⟨γ₂, f2, fun _ => ⟨γ₁, f1, fits_right f1 f2 le_rfl f3⟩⟩
    · obtain ⟨γ, f⟩ := H.facts.single y k y2 a haI
      exact ⟨γ, f, fun h => absurd h h0⟩
  obtain ⟨ν, al⟩ := hC.along hγ ha1 ha.2
  obtain ⟨pf, tf, -⟩ := lift_line H.graph (-k)
  have hf := H.at_f ht' hk
  have hyq : (y:ℝ) < q := by
    have h1 := start_below pf tf al (by rw [hf]; simp) (by
      rw [hf, deck_eq]; simp; linarith) hγ.2.1
    rw [hf] at h1
    simpa using h1
  obtain ⟨r1, r2, t₁, ht₁, r3, γ', a', τ', ν', r4, r5, r6, r7, r8, r9, r10, r11⟩ := H.done ht' hk y2 hτ hC hyq.ne ha1 ha.2 hγ (S := rightSide γ) (.inl rfl) hL ha2
    fun j hjk u hu hj => by
      have hj' : j < k := lt_of_le_of_ne (hmax j ⟨u, hu, hj⟩) hjk
      obtain ⟨y', z1, z2, σ, hσ, hC'⟩ := H.roots u hu j hj (q - y) (by linarith)
      obtain ⟨b, b1, b2⟩ := exists_between (max_lt hτ.2 hσ.2)
      have b3 := (le_max_left _ _).trans_lt b1
      have b4 := (le_max_right _ _).trans_lt b1
      obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := H.facts.order y y' k j (by linarith [(abs_lt.1 z1).1]) hj' y2 z2 b ⟨(hτ.1.trans b3).le, b2⟩
      obtain ⟨ν₁, al₁⟩ := hC.along f1 b3 b2
      obtain ⟨ν₂, al₂⟩ := hC'.along f2 b4 b2
      exact ⟨γ₂, ν₂, al₂, (H.two ht' hk al al₁).mono fun ζ h1 h2 h3 => h1.1 h3 (f3 h2)⟩
  subst r8
  exact ⟨y, k, y1, hyq, k0, r1, r2, t₁, ht₁, r3, γ', a', τ', ν', r4, r5, r6, r7, r9, r10, r11⟩

/-- **The contacts below the start.** -/
theorem below (hd : q < d) {δ : ℝ} (hδ : 0 < δ) : ∃ (y : ℚ) (k : ℤ), |(y:ℝ) - q| < δ ∧ q < (y:ℝ) ∧ 0 < k ∧
    Rdy p I c ε y k ∧ (∀ᶠ ζ in 𝓝 (((-q : ℝ)) : ℂ), pt ζ ∈ (ln p I c ε y k g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t) ∧
    ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k ((-q : ℝ) : ℂ) ∧ ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits (ln p I c ε y k g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      (ln p I c ε y k g).run τ = pt ((-q : ℝ) : ℂ) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (Rdy p I c ε y 0 → (∃ τ' ∈ Ioo (0:ℝ) 1, (ln p I c ε y 0 g).run τ' = pt ((-q : ℝ) : ℂ)) →
        ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), pt ζ ∈ (ln p I c ε y 0 g).trace → ζ ∈ leftSide γ ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 ((-q : ℝ) : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ leftSide γ := by
  obtain ⟨k, ⟨t', ht', hk⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun j => ∃ u ∈ Ioo 0 t, Meet A q j u)
    ⟨0, fun j ⟨u, hu, h⟩ => (H.down hd u hu j h).1.le⟩ H.some
  obtain ⟨k0, kd⟩ := H.down hd t' ht' k hk
  obtain ⟨y, y1, y2, τ, hτ, hC⟩ := H.roots t' ht' k hk δ hδ
  obtain ⟨a, ha, ha1, ha2⟩ := H.exists_time y hτ
  have haI : a ∈ Ico (0:ℝ) 1 := ⟨ha.1.le, ha.2⟩
  obtain ⟨γ, hγ, hL⟩ : ∃ γ, Fits (ln p I c ε y k g) (-(y:ℝ)) a γ ∧
      (Rdy p I c ε y 0 → ∃ γ₁, Fits (ln p I c ε y 0 g) (-(y:ℝ)) a γ₁ ∧ range γ₁ ⊆ leftSide γ ∪ seedRayClosure γ) := by
    by_cases h0 : Rdy p I c ε y 0
    · obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := H.facts.order y y k 0 le_rfl k0 y2 h0 a haI
      exact ⟨γ₁, f1, fun _ => ⟨γ₂, f2, f3⟩⟩
    · obtain ⟨γ, f⟩ := H.facts.single y k y2 a haI
      exact ⟨γ, f, fun h => absurd h h0⟩
  obtain ⟨ν, al⟩ := hC.along hγ ha1 ha.2
  obtain ⟨pf, tf, -⟩ := lift_line H.graph (-k)
  have hf := H.at_f ht' hk
  have hyq : q < (y:ℝ) := by
    have h1 := start_above pf tf al (by rw [hf]; simp) (by
      rw [hf, deck_eq]; simp; linarith) hγ.2.1
    rw [hf] at h1
    simpa using h1
  obtain ⟨r1, r2, t₁, ht₁, r3, γ', a', τ', ν', r4, r5, r6, r7, r8, r9, r10, r11⟩ := H.done ht' hk y2 hτ hC hyq.ne' ha1 ha.2 hγ (S := leftSide γ) (.inr rfl) hL ha2
    fun j hjk u hu hj => by
      have hj' : k < j := lt_of_le_of_ne (hmin j ⟨u, hu, hj⟩) (Ne.symm hjk)
      obtain ⟨y', z1, z2, σ, hσ, hC'⟩ := H.roots u hu j hj (y - q) (by linarith)
      obtain ⟨b, b1, b2⟩ := exists_between (max_lt hτ.2 hσ.2)
      have b3 := (le_max_left _ _).trans_lt b1
      have b4 := (le_max_right _ _).trans_lt b1
      have hyy : (y':ℝ) ≤ y := by linarith [(abs_lt.1 z1).2]
      obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := H.facts.order y' y j k hyy hj' z2 y2 b ⟨(hτ.1.trans b3).le, b2⟩
      obtain ⟨ν₁, al₁⟩ := hC'.along f1 b4 b2
      obtain ⟨ν₂, al₂⟩ := hC.along f2 b3 b2
      exact ⟨γ₁, ν₁, al₁, (H.two ht' hk al al₂).mono fun ζ h1 h2 h3 => h1.2 h3 (fits_right f1 f2 hyy f3 h2)⟩
  subst r8
  exact ⟨y, k, y1, hyq, k0, r1, r2, t₁, ht₁, r3, γ', a', τ', ν', r4, r5, r6, r7, r9, r10, r11⟩

end Given

end IGBlueprint.Lib.N79_1FedCrt
