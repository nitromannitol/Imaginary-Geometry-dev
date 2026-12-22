import IGBlueprint.Lib.N29_8GeoDef
import IGBlueprint.Lib.N29_5FinProb
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N24_5Closed

/-!
# Node 29.8, part A: almost every sample is a `Pair`

`ae_pair`: from the exact statements of nodes 29.1 and 29.2, the ground form of the first ray and the
companion of the second ray are a `Pair` for almost every sample.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- A piece run backwards. -/
theorem piece_rev {a : Passage} (hc : Continuous a.pos) (z : ℂ) (s t : ℝ) :
    (a.project z).piece t s = ((a.project z).piece s t).rev := by
  let A : RawCurve := ⟨fun u => pt (Complex.exp (a.pos (s + (t - s) * u)) + z),
    OnePoint.continuous_coe.comp ((Complex.continuous_exp.comp (hc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))).add continuous_const)⟩
  have h1 : (a.project z).piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  rw [h1, N17_2Rev.rev_ofRaw]
  refine N17_2Chart.ofFun_eq fun u => ?_
  rw [N17_2Rev.revRaw_apply]
  show pt (Complex.exp (a.pos (s + (t - s) * (unitInterval.symm u : ℝ))) + z) = pt (Complex.exp (a.pos (t + (s - t) * u)) + z)
  rw [unitInterval.coe_symm_eq, show s + (t - s) * (1 - (u : ℝ)) = t + (s - t) * u by ring]

theorem sharedAny_symm {a b : Passage} (ha : Continuous a.pos) (hb : Continuous b.pos) {z : ℂ}
    (h : (a.project z).sharedAny (b.project z)) : (b.project z).sharedAny (a.project z) := by
  obtain ⟨s, hs, u, hu, t, ht, v, hv, hsu, htv, he⟩ := h
  rcases lt_or_gt_of_ne htv with h1 | h1
  · exact ⟨t, ht, v, hv, s, hs, u, hu, h1, hsu.ne, he.symm⟩
  · exact ⟨v, hv, t, ht, u, hu, s, hs, h1, hsu.ne', by rw [piece_rev ha z s u, he, ← piece_rev hb z t v]⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **No common arc, for every pair of angles which differ by less than one period.** -/
theorem ae_share
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ¬ ((sheets p (θ 0) (γ x 0) 0).project 0).sharedAny ((sheets p (θ 1) (γ x 1) 0).project 0) := by
  let T := p.r / p.σ
  have hσ := N29_2.seed_sigma_pos hp hk
  have hT : 0 < T := div_pos (N21_2.seed_r_pos hp) hσ
  let n := fun i : Fin 2 => -⌊θ i / T⌋
  let φ := fun i : Fin 2 => θ i + (n i : ℝ) * T
  let δ := fun ω i => Ray.addIndex (γ ω i) (n i)
  have hδ : RayFamily (.plane p.r) p P (fun _ => 0) φ h δ :=
    N29_2.rayFamily_reindex hp hσ.ne' hg (entrance_generated hp ⟨_, N24_5.Closed.isEntrance hp⟩) n
  have hφ (i : Fin 2) : φ i ∈ Ico 0 T := N29_2.angle_normalized_mem hT (θ i)
  have hne : φ 0 ≠ φ 1 := N29_2.angle_normalized_ne hT hd
  have heq (ω : Ω) (i : Fin 2) (j : ℤ) : sheets p (φ i) (δ ω i) (j - n i) = sheets p (θ i) (γ ω i) j := by
    change Passage.logLine ⊤ (Ray.addIndex (γ ω i) (n i)) p
      (θ i + (n i : ℝ) * (p.r / p.σ)) (j - n i) = Passage.logLine ⊤ (γ ω i) p (θ i) j
    rw [N29_2.logLine_reindex hσ.ne', show n i + (j - n i) = j by omega]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [h29_1 p P φ h δ hp hk hδ (hφ 0).1 hlt (hφ 1).2] with ω hc hs
    rw [← heq ω 0 0, ← heq ω 1 0] at hs
    exact hc.2.1 ((sharedAny_project_decks _ _).1 hs)
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hsw0 : sw 0 = 1 := by simp [sw]
    have hsw1 : sw 1 = 0 := by simp [sw]
    have hpδ : RayFamily (.plane p.r) p P (fun _ => 0) (φ ∘ sw) h (fun ω i => δ ω (sw i)) :=
      N29_2.rayFamily_precomp hδ sw sw.injective
    have hpos : 0 ≤ (φ ∘ sw) 0 := by simpa only [Function.comp_apply, hsw0] using (hφ 1).1
    have hangle : (φ ∘ sw) 0 < (φ ∘ sw) 1 := by simpa only [Function.comp_apply, hsw0, hsw1] using hgt
    have hlast : (φ ∘ sw) 1 < T := by simpa only [Function.comp_apply, hsw1] using (hφ 0).2
    filter_upwards [h29_1 p P (φ ∘ sw) h (fun ω i => δ ω (sw i)) hp hk hpδ hpos hangle hlast] with ω hc hs
    simp only [Function.comp_apply, hsw0, hsw1] at hc
    rw [← heq ω 0 0, ← heq ω 1 0] at hs
    have h1 := (sharedAny_project_decks _ _).1 hs
    exact hc.2.1 (sharedAny_symm (hc.2.2.1 0 0).2.1.2.1 (hc.2.2.1 0 0).1.2.1 h1)

/-- **Almost every sample is a `Pair`.** The two rays are the ground form of the first ray and the
companion of the second ray. -/
theorem ae_pair
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    (h29_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        (a 0).between (b 0) (a 1))
    {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ∀ e₁ e₂ : PlaneRay, Fine e₁ → Fine e₂ → (γ x 0).ground = e₁.sequence →
      (γ x 0).companion (γ x 1) = e₂.sequence → Pair p (θ 0) (θ 1) e₁ e₂ := by
  have hall : ∀ᵐ x ∂P, ∀ n : ℤ,
      ¬ ((sheets p (θ 0) ((γ x 0).addIndex n) 0).project 0).sharedAny ((sheets p (θ 1) ((γ x 1).addIndex n) 0).project 0) ∧
      (sheets p (θ 0) ((γ x 0).addIndex n) 0).between (sheets p (θ 1) ((γ x 1).addIndex n) 0)
        (sheets p (θ 0) ((γ x 0).addIndex n) 1) := by
    rw [ae_all_iff]
    intro n
    have hσ : p.σ ≠ 0 := (N29_2.seed_sigma_pos hp hk).ne'
    have h1 : conicPair p P (fun i => θ i + ((fun _ => n : Fin 2 → ℤ) i : ℝ) * (p.r / p.σ)) h
        (fun ω i => Ray.addIndex (γ ω i) ((fun _ => n : Fin 2 → ℤ) i)) :=
      N29_2.rayFamily_reindex hp hσ hg (entrance_generated hp ⟨_, N24_5.Closed.isEntrance hp⟩) _
    filter_upwards [ae_share h29_1 hp hk h1 (by simpa using hd), h29_2 p P _ h _ hp hk h1 (by simpa using hd)] with x h2 h3
    exact ⟨h2, h3⟩
  filter_upwards [hall] with x hx e₁ e₂ h₁ h₂ e1 e2
  obtain ⟨h3, h4⟩ := hx (γ x 0).groundIndex
  have e1' : (γ x 0).addIndex (γ x 0).groundIndex = e₁.sequence := e1
  have e2' : (γ x 1).addIndex (γ x 0).groundIndex = e₂.sequence := e2
  rw [e1', e2'] at h3 h4
  exact ⟨h₁, h₂, h3, h4⟩

end IGBlueprint.Lib.N29_8Geo
