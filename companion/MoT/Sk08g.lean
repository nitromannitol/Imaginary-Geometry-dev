import MoT.Sk08e
import MoT.S08H
import MoT.S08J
import MoT.S08K4
import MoT.Sk06JoinD

/-!
# Section 8, join, part g: Corollary 8.2, radial half (8m), from 8j, 8h, 8k4, 8e2 and Theorem 6.3
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

open Anc6 Anc7 Anc8

/-- An ordered chain does not see the names of its members. -/
theorem IsChainOf.equiv {γ : ℝ} {ι κ : Type} {b : ι → ι → Prop} {m : ι → Bead γ} {b' : κ → κ → Prop} {m' : κ → Bead γ}
    {C : Chain (Bead γ)} (h : IsChainOf b m C) (φ : ι ≃ κ) (hb : ∀ i j, b i j ↔ b' (φ i) (φ j)) (hm : ∀ i, m i = m' (φ i)) :
    IsChainOf b' m' C := by
  refine ⟨?_, fun c hc => h.2 c ?_⟩
  · obtain ⟨c, e, h1, h2⟩ := h.1
    exact ⟨c, e.trans φ, fun n => (h1 n).trans (hm _), fun n k => (h2 n k).trans (hb _ _)⟩
  · obtain ⟨e, h1, h2⟩ := hc
    exact ⟨e.trans φ.symm, fun n => by rw [h1, hm]; simp, fun n k => by rw [h2, hb]; simp⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {R : Run .disk Ω} {ω : Ω} {a : PlaneRay}

/-- The gaps of the exploration after `S₀` are the gaps of the ray. -/
def rayEquiv (h0 : IsLeast {t | R.sep t ω = 0} (R.stop 0 ω)) (hs : ∀ t : ℝ≥0, R.sep t ω = 0 ↔ -(t : ℝ) ∈ collisions a) :
    Gap R.sep R.stop ω ≃ RayGap a where
  toFun g := ⟨(-(g.1.2 : ℝ), -(g.1.1 : ℝ)), by
    refine ⟨neg_lt_neg (by exact_mod_cast g.2.1.lt), (hs _).1 g.2.1.right, (hs _).1 g.2.1.left, fun v hv hc => ?_, by simp⟩
    have h1 : (g.1.1 : ℝ) < -v := lt_neg_of_lt_neg hv.2
    have h2 : -v < (g.1.2 : ℝ) := neg_lt.1 hv.1
    have h3 : 0 ≤ -v := g.1.1.2.trans h1.le
    exact g.2.1.empty ⟨-v, h3⟩ ⟨h1, h2⟩ ((hs _).2 (by show -(-v) ∈ _; rw [neg_neg]; exact hc))⟩
  invFun g := ⟨(⟨-g.1.2, neg_nonneg.2 g.2.2.2.2.2⟩, ⟨-g.1.1, neg_nonneg.2 (g.2.1.le.trans g.2.2.2.2.2)⟩), by
    have hr : R.sep ⟨-g.1.2, neg_nonneg.2 g.2.2.2.2.2⟩ ω = 0 := (hs _).2 (by show -(-g.1.2) ∈ _; rw [neg_neg]; exact g.2.2.2.1)
    refine ⟨⟨by rw [← NNReal.coe_lt_coe]; exact neg_lt_neg g.2.1, hr, (hs _).2 (by show -(-g.1.1) ∈ _; rw [neg_neg]; exact g.2.2.1), fun t ht hz => ?_⟩, h0.2 hr⟩
    have h1 : -g.1.2 < (t : ℝ) := by exact_mod_cast ht.1
    have h2 : (t : ℝ) < -g.1.1 := by exact_mod_cast ht.2
    exact g.2.2.2.2.1 (-(t : ℝ)) ⟨lt_neg_of_lt_neg h2, neg_lt.1 h1⟩ ((hs t).1 hz)⟩
  left_inv g := Subtype.ext (Prod.ext (NNReal.coe_injective (neg_neg _)) (NNReal.coe_injective (neg_neg _)))
  right_inv g := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

omit mΩ in
theorem mid_mem' {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} (g : Gap D S ω) : (g.1.1 : ℝ) < g.mid ∧ (g.mid : ℝ) < g.1.2 := by
  have h : (g.1.1 : ℝ) < g.1.2 := g.2.1.lt
  constructor <;> simp only [Gap.mid, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat] <;> linarith

/-- In the middle of its gap the exploration shows the component of the gap of the ray. -/
theorem ray_strip {γ : ℝ} {hp : PlaneField} (h0 : IsLeast {t | R.sep t ω = 0} (R.stop 0 ω))
    (hs : ∀ t : ℝ≥0, R.sep t ω = 0 ↔ -(t : ℝ) ∈ collisions a)
    (hstrip : ∀ g : RayGap a, ∀ t : ℝ≥0, -(t : ℝ) ∈ Ioo g.1.1 g.1.2 → RayGap.IsStrip γ hp g (R.strip γ t ω))
    (g : Gap R.sep R.stop ω) : RayGap.IsStrip γ hp (rayEquiv h0 hs g) (R.strip γ g.mid ω) :=
  hstrip _ _ ⟨neg_lt_neg (mid_mem' g).2, neg_lt_neg (mid_mem' g).1⟩

/-- Two strip charts of one component give the same bead. -/
theorem ray_bead {γ : ℝ} {hp : PlaneField}
    (hchart : ∀ l : ℝ → ℂ, Continuous l → Function.Injective l → (∀ t, Complex.exp (l t) = a.η t) →
        ∀ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ → ∀ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
          IsComp (S08G.slitPlane a) ((fun z => Complex.exp (Ψ z)) '' S) ∧
          ∀ l' : ℝ → ℂ, Continuous l' → Function.Injective l' → (∀ t, Complex.exp (l' t) = a.η t) →
            ∀ s₀' u₀' s₁' u₁', Consecutive l' s₀' u₀' s₁' u₁' → ∀ Ψ' x₁' x₂', LensChart l' s₀' u₀' s₁' u₁' Ψ' x₁' x₂' →
              ((max s₀' u₀' = max s₀ u₀ ∧ max s₁' u₁' = max s₁ u₁) →
                ∃ c : ℝ, ∀ z ∈ S, Complex.exp (Ψ' z) = Complex.exp (Ψ (z + c))) ∧
              (¬(max s₀' u₀' = max s₀ u₀ ∧ max s₁' u₁' = max s₁ u₁) →
                Disjoint ((fun z => Complex.exp (Ψ z)) '' S) ((fun z => Complex.exp (Ψ' z)) '' S)))
    {g : RayGap a} {H H' : Fld quantumStrip} (h : RayGap.IsStrip γ hp g H) (h' : RayGap.IsStrip γ hp g H') :
    Bead.of γ (ofStrip γ H') = Bead.of γ (ofStrip γ H) := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := h
  obtain ⟨l', h1', h2', h3', s₀', u₀', s₁', u₁', h4', h5', h6', Ψ', x₁', x₂', h7', rfl⟩ := h'
  obtain ⟨c, hc⟩ := ((hchart l h1 h2 h3 _ _ _ _ h4 Ψ x₁ x₂ h7).2 l' h1' h2' h3' _ _ _ _ h4' Ψ' x₁' x₂' h7').1
    ⟨h5'.trans h5.symm, h6'.trans h6.symm⟩
  have hF : Conf (fun z => Complex.exp (Ψ z)) quantumStrip ⊤ := ⟨h7.diff.cexp, h7.inj, fun _ _ => trivial⟩
  rw [S13C0.chg_congr hp (g := fun z => Complex.exp (Ψ (z + c))) hc, ← chg_slide γ c hF hp, bead_slide]

/-- **8m, Corollary 8.2, radial half** (`11-geometry.tex`, lines 427 to 447): the second half of `anc_8_2`, word for word. -/
theorem n8m {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {P : Measure Ω}
    (a : Ω → PlaneRay) (h : Ω → PlaneField) (E : InwardPair γ w P a h) (ρ : Test dWin) (hρ : ∫ z, ρ z = 1) :
    let hp : Ω → PlaneField := fun ω => pinIn γ (rayChart (a ω) 0) ρ (h ω)
    ∃ C : Ω → Chain (Bead γ), HasLawOn P C (wedge γ w) ∧
      ∀ᵐ ω ∂P, (∀ g : RayGap (a ω), ∃ f, g.IsField γ (hp ω) f) ∧
        ∀ f : RayGap (a ω) → HField, (∀ g : RayGap (a ω), g.IsField γ (hp ω) (f g)) →
          IsChainOf RayGap.before (fun g => Bead.of γ (f g)) (C ω) := by
  intro hp
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have : IsProbabilityMeasure P := E.field.prob
  obtain ⟨R, G, L, hR⟩ := MoT.S08J.radial_exploration hγ hw hw' E hρ
  have hchart := ae_of_ae_map E.meas.aemeasurable (E.law ▸ MoT.S08E2.components_of_charts hk0 hk hw)
  have harea : ∀ᵐ ω ∂P, (∀ j, (∑' g : Gap R.sep R.stop ω, if g.1.2 ≤ R.stop j ω then g.area γ (R.strip γ) else 0) < ⊤) ∧
      ∑' g : Gap R.sep R.stop ω, g.area γ (R.strip γ) = ⊤ := by
    filter_upwards [hR, (MoT.S08K4.component_areas hγ hw hw').2 a h E] with ω h1 h2
    obtain ⟨h0, hs, -, hstrip⟩ := h1
    set φ := rayEquiv h0 hs
    have h3 := h2 (-(chg γ dWin (rayChart (a ω) 0) (h ω) ρ)) (fun g => R.strip γ (φ.symm g).mid ω) fun g => by
      have := ray_strip h0 hs hstrip (φ.symm g)
      rwa [show rayEquiv h0 hs (φ.symm g) = g from φ.apply_symm_apply g] at this
    refine ⟨fun j => lt_of_eq_of_lt ?_ (h3.1 (-(R.stop j ω : ℝ))), ?_⟩
    · rw [← φ.tsum_eq]
      refine tsum_congr fun g => ?_
      have h4 : (-(R.stop j ω : ℝ) ≤ (φ g).1.1) ↔ g.1.2 ≤ R.stop j ω := by
        show -(R.stop j ω : ℝ) ≤ -(g.1.2 : ℝ) ↔ _
        rw [neg_le_neg_iff, NNReal.coe_le_coe]
      simp only [h4, φ.symm_apply_apply]; rfl
    · rw [← h3.2, ← φ.tsum_eq]
      refine tsum_congr fun g => ?_
      simp only [φ.symm_apply_apply]; rfl
  obtain ⟨𝒪, h𝒪, X⟩ := MoT.S08H.exploration hγ hw G L (harea.mono fun _ h => h.1)
  obtain ⟨-, -, -, -, hC⟩ := MoT.Sk06.theorem_6_3 hγ hw hw' X
  obtain ⟨C, hC1, hC2⟩ := hC (harea.mono fun _ h => h.2)
  refine ⟨C, hC1, ?_⟩
  filter_upwards [hR, hC2, hchart] with ω h1 h2 h3
  obtain ⟨h0, hs, -, hstrip⟩ := h1
  set φ := rayEquiv h0 hs
  refine ⟨fun g => ⟨_, (RayGap.isField_iff γ _ _ _).2 ⟨R.strip γ (φ.symm g).mid ω, ?_, rfl⟩⟩, fun f hf => ?_⟩
  · have := ray_strip h0 hs hstrip (φ.symm g)
    rwa [show rayEquiv h0 hs (φ.symm g) = g from φ.apply_symm_apply g] at this
  refine IsChainOf.equiv h2 φ (fun g g' => ?_) fun g => ?_
  · show g.1.1 < g'.1.1 ↔ -(g'.1.1 : ℝ) < -(g.1.1 : ℝ)
    rw [neg_lt_neg_iff, NNReal.coe_lt_coe]
  · obtain ⟨H, hH, e⟩ := (RayGap.isField_iff γ _ _ _).1 (hf (φ g))
    rw [e]
    exact ray_bead h3.1 hH (ray_strip h0 hs hstrip g)

end MoT.Sk08
