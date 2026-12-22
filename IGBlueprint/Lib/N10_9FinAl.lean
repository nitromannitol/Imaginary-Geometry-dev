import IGBlueprint.Lib.N10_9FinGeo

/-!
# Node 10.9: all types of failure of the middle paths

`mid_all`: with one failure probability the next middle path of a row is good at a site: no near loops, no returns, far from the
walls and from the shields of the row, and these shields are apart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **Finitely many types of failure.** -/
theorem sp_fin (τ : Type) [Finite τ] {θ : ℝ} (h0 : 0 < θ) : ∃ θ' : ℝ, 0 < θ' ∧ θ' ≤ 1 ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : τ → ι → Ω → Prop},
      (∀ t, Sp μ θ' (U t)) → Sp μ θ (fun i ω => ∃ t, U t i ω) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  obtain ⟨θ', h1, h2, H⟩ := sp_iUnion h0 (T := n)
  refine ⟨θ', h1, h2, fun {Ω ι} _ {μ} _ {U} hU => ?_⟩
  refine (H (U := fun t i ω => ∃ h : t < n, U (e.symm ⟨t, h⟩) i ω) fun t ht => ?_).mono h0.le le_rfl
    (.of_forall fun ω i ⟨t, h⟩ => ⟨e t, (e t).2, (e t).2, by simpa using h⟩)
  exact (hU (e.symm ⟨t, ht⟩)).mono h1.le le_rfl (.of_forall fun ω i ⟨_, h⟩ => h)

instance finite_side : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
  (by rintro (_ | _) (_ | _) h <;> first | rfl | cases h)

theorem rt_mono {ℓ g g' : ℝ} (h : g ≤ g') : Rt ℓ g' ⊆ Rt ℓ g := fun _ hx =>
  ⟨high_mono (by linarith) hx.1, low_mono (by linarith) hx.2⟩

variable {p : Profile} {k : ℝ} {e : End}

/-- The next middle path is good near the level `h`. -/
structure Mg {κ : Type} (A A' g δ₂ δM δ₀ : ℝ) (ρM : ℕ → ℝ) (lam : κ → ℝ) (h : ℝ) (Z : Shields) (N : Curve) : Prop where
  lp : ¬ Occ (zm h N) (LpP A A' ρM)
  rt : ∀ i, ¬ Occ (zm h N) (Rt (lam i) g)
  fw : ¬ Occ N.rep (FW A δ₂ h)
  nr : ¬ Occ (zm h N) (OnP (NrP A δM (dl h '' (Z.1.trace ∪ Z.2.trace))))
  ap : Ap Z A δ₀ h

/-- **All types of failure of the middle paths.** -/
theorem mid_all (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) {θ : ℝ} (hθ : 0 < θ) {c : ℝ}
    (hc : 0 < c) (κ : Type) [Finite κ] : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ {A : ℝ}, 0 < A → A ≤ c * L →
    ∀ lam : κ → ℝ, ∃ (ρM : ℕ → ℝ) (δ₂ δM δ₀ : ℝ), (∀ n, 0 < ρM n) ∧ 0 < δ₂ ∧ 0 < δM ∧ 0 < δ₀ ∧ ∀ A' : ℝ,
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => ¬ Mg A A' (L / 10) δ₂ δM δ₀ ρM lam (hl e L D u.2) (X.visible p k u.1).2.1
        (X.old (u.1 + 1))) := by
  let κ₂ : Type := (κ ⊕ Fin 3) × Bool
  obtain ⟨θ', hθ', hθ1, HU⟩ := sp_fin (Side ⊕ κ₂ ⊕ Unit ⊕ κ) hθ
  obtain ⟨Mc, hMc⟩ := exists_nat_gt (2 * c + 2)
  have hMc0 : 0 < Mc := by
    have : (0 : ℝ) < Mc := by linarith
    exact_mod_cast this
  choose G₁ L₁ hG₁ hL₁ H1 using fun s => ty_clear hp hw hk e s hθ' hθ1 hMc0
  obtain ⟨G₂, L₂, hG₂, hL₂, H2⟩ := ty_ret hp hw hk e .left hθ' hθ1
  obtain ⟨G₃, hG₃, H3⟩ := ty_mid hp hw hk e hθ' hθ1 hMc0
  obtain ⟨G₄, hG₄, H4⟩ := ty_mret hp hw hk e hθ' hθ1
  set K := L₁ .left + L₁ .right + L₂ + 5 * G₁ .left + 5 * G₁ .right + 40 * G₂ + 5 * G₃ + 20 * G₄ + 19 with hK
  have q1 := hG₁ .left
  have q2 := hG₁ .right
  have q3 := hL₁ .left
  have q4 := hL₁ .right
  refine ⟨K, by positivity, fun L hL {A} hA hAc lam => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hMcL : (2 * c + 2) * L < Mc * L := mul_lt_mul_of_pos_right hMc hL0
  set β := L / 20 with hβ
  set g := β + G₃ with hg
  have hg0 : 0 < g := by positivity
  have hβ0 : 0 < β := by positivity
  obtain ⟨d₁, hd₁, HS⟩ := geo_sep (A + 2 * g + 5)
  have hside : ∀ s, L₁ s ≤ L ∧ 2 * (A + 2 * g + 5 + 1) + 5 * G₁ s + 7 < Mc * L := fun s => by
    cases s <;> constructor <;> linarith
  choose δ₁ D₁ hδ₁ hD₁ H1 using fun s => H1 s L (hside s).1 (A := A + 2 * g + 5 + 1) (d := d₁) (by positivity) hd₁ (hside s).2
  obtain ⟨δ₀, hδ₀, HS⟩ := HS (δ₁ := min (δ₁ .left) (δ₁ .right)) (lt_min (hδ₁ _) (hδ₁ _))
  obtain ⟨ρM, δM, hρ, hδM, H3⟩ := H3 (L := L) (A := A) (g := g) (β := β) hL0 hA hβ0.le le_rfl hδ₀ (by linarith)
  obtain ⟨δ₂, hδ₂, HW⟩ := geo_wall A hδM
  let base : κ ⊕ Fin 3 → ℝ := fun x => match x with
    | .inl i => lam i
    | .inr x => lv (A + g + 1) (A + 3 * g + 6) x
  let lev : κ₂ → ℝ := fun x => if x.2 then base x.1 + β / 2 + 1 / 8 else base x.1 - β / 2 - 1 / 8
  choose D₂ hD₂ H2 using fun x : κ₂ => H2 L (by linarith) (g := β / 2) (ℓ := lev x) (by linarith) (by linarith)
  obtain ⟨D₃, hD₃⟩ := Finite.exists_le D₂
  refine ⟨ρM, δ₂, δM, δ₀, hρ, hδ₂, hδM, hδ₀, fun A' => ?_⟩
  refine ⟨D₁ .left + D₁ .right + |D₃|, by have := hD₁ .left; have := hD₁ .right; positivity, fun D hD P hP => ?_⟩
  have hPp := hP.1
  have a1 := hD₁ .left
  have a2 := hD₁ .right
  have a3 := le_abs_self D₃
  have a4 := abs_nonneg D₃
  have hgood : ∀ᵐ X ∂P, ∀ j : ℤ, (X.old j, (X.visible p k j).2.1) ∈ GP ∧ (X.old (j + 1), (X.visible p k j).2.1) ∈ GP :=
    ae_all_iff.2 fun j => (row_gp hp hw hk hP j).and (mid_gp hp hw hk hP j)
  refine (HU (μ := P) (U := fun t (u : Site) X => match t with
    | .inl s => Occ (sv p k s u.1 X).rep (PC (A + 2 * g + 5 + 1) d₁ (δ₁ s) (hl e L D u.2) s (X.old u.1))
    | .inr (.inl x) => Occ (sv p k .left u.1 X).rep (Rt (hl e L D u.2 + lev x) (β / 2))
    | .inr (.inr (.inl _)) => (Ap (X.visible p k u.1).2.1 (A + 2 * g + 5) δ₀ (hl e L D u.2) ∧
          ∀ κ, Cm (X.visible p k u.1).2.1.1 β (hl e L D u.2 + lv (A + g + 1) (A + 3 * g + 6) κ)) ∧
        Occ (zm (hl e L D u.2) (X.old (u.1 + 1))) (LpP A A' ρM ∪ OnP (NrP A δM (dl (hl e L D u.2) ''
          ((X.visible p k u.1).2.1.1.trace ∪ (X.visible p k u.1).2.1.2.trace))))
    | .inr (.inr (.inr i)) => Cm (X.visible p k u.1).2.1.1 β (hl e L D u.2 + lam i) ∧
        Occ (zm (hl e L D u.2) (X.old (u.1 + 1))) (Rt (lam i) (L / 10))) ?_).mono hθ.le le_rfl ?_
  · rintro (s | x | - | i)
    · exact H1 s D (by cases s <;> linarith) P hP
    · exact H2 x D (by linarith [hD₃ x]) P hP
    · exact H3 A' D P hP
    · exact H4 hL0 hβ0.le (by linarith) (by linarith) (lam i) D P hP
  · filter_upwards [hgood] with X hX u hbad
    by_contra hn
    push Not at hn
    refine hbad ?_
    obtain ⟨g1, g2⟩ := hX u.1
    set h := hl e L D u.2 with hh
    have hap : Ap (X.visible p k u.1).2.1 (A + 2 * g + 5) δ₀ h := HS g1 fun s ho => by
      refine hn (.inl s) (occ_mono (PC_mono ?_ _ _) ho)
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hcm : ∀ x, Cm (X.visible p k u.1).2.1.1 β (h + base x) := fun x => by
      have c1 := hn (.inr (.inl (x, true)))
      have c2 := hn (.inr (.inl (x, false)))
      constructor
      · intro ho; refine c1 ?_
        show Occ _ (Rt (h + (base x + β / 2 + 1 / 8)) (β / 2))
        rwa [show h + (base x + β / 2 + 1 / 8) = h + base x + β / 2 + 1 / 8 by ring]
      · intro ho; refine c2 ?_
        show Occ _ (Rt (h + (base x - β / 2 - 1 / 8)) (β / 2))
        rwa [show h + (base x - β / 2 - 1 / 8) = h + base x - β / 2 - 1 / 8 by ring]
    have h3 : ¬ Occ (zm h (X.old (u.1 + 1))) (LpP A A' ρM ∪ OnP (NrP A δM (dl h ''
          ((X.visible p k u.1).2.1.1.trace ∪ (X.visible p k u.1).2.1.2.trace)))) := fun ho =>
      hn (.inr (.inr (.inl ()))) ⟨⟨hap, fun x => hcm (.inr x)⟩, ho⟩
    rw [occ_union, not_or] at h3
    refine ⟨h3.1, fun i ho => hn (.inr (.inr (.inr i))) ⟨hcm (.inl i), ho⟩, HW g2 h3.2, h3.2, ?_⟩
    rintro ⟨t, t', b1, b2, b3⟩
    exact hap ⟨t, t', wd_mono (by linarith) b1, wd_mono (by linarith) b2, b3⟩

end IGBlueprint.Lib.N10_9Fin
