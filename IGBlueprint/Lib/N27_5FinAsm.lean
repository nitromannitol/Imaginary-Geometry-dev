import IGBlueprint.Lib.N27_5FinOrd
import IGBlueprint.Lib.N27_5FinWorld
import IGBlueprint.Lib.N28_2FinTwoB
import IGBlueprint.S27CommonData

/-!
# Node 27.5: the assembly

`PairCuts`: pairs of ordinary rays in the zero-boundary field of a disc have realized cuts in the listed
regions. `ConicHelp`: short ordinary helpers for a ray of an arbitrary seed on a sheet. `n27_5_from`: the
frozen 27.5 from the frozen 27.3 and these two statements.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- **Realized cuts of ordinary pairs.** -/
def PairCuts (k : ℝ) (T : GatePair → Set HField) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Λ : Measure Ω) (q : ℂ) (ρ : ℝ) (z : ℕ → ℂ) (θ : ℕ → ℝ)
    (g : Ω → Fld (ballWin q ρ)) (δ : Ω → ℕ → Ray), 0 < ρ →
    OrdinaryFamily (.proper (ballWin q ρ) 0) k Λ z θ g δ →
    ∀ D ∈ regions, D ⊆ ball q (ρ / 2) → ∀ i j, i ≠ j → ∀ s₀ s₁ t₀ t₁ : ℚ, ∀ᵐ x ∂Λ,
      Frame D (psg (ballWin q ρ) z θ k (δ x) i) (psg (ballWin q ρ) z θ k (δ x) j) s₀ s₁ t₀ t₁ →
        ∀ e, Cut k T (restrictField (ballWin q (ρ / 2)) (g x)) (psg (ballWin q ρ) z θ k (δ x) i)
          (psg (ballWin q ρ) z θ k (δ x) j) e s₀ s₁ t₀ t₁

/-- **Short ordinary helpers of a ray of an arbitrary seed.** The helpers are the rays `π i` of an ordinary
family in the zero-boundary field of a disc which has the same field in a smaller disc; given this field
they do not look at the receiver. -/
def ConicHelp (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (l : Sheet) (q : ℂ) (ρ : ℝ) (Λ : Measure (Std (ballWin q ρ))) (z : ℕ → ℂ) (φ : ℕ → ℝ)
    (κ : Kernel (Fld (ballWin q (ρ / 2))) (Std (ballWin q ρ))), IsProbabilityMeasure P → 0 < ρ →
    OnSheet P k b p θ h γ (ballWin q ρ) l →
    OrdinaryFamily (.proper (ballWin q ρ) 0) k Λ z φ Prod.fst raysOf → IsMarkovKernel κ →
    (Λ.map fun e => (restrictField (ballWin q (ρ / 2)) e.1, e)) =
      (Λ.map fun e => restrictField (ballWin q (ρ / 2)) e.1) ⊗ₘ κ →
    ∀ (π : ℕ → ℕ) (φ₀ : ℝ) (m : ℤ), Function.Injective π → (∀ i, φ (π i) = φ₀) →
      denseList (ballWin q ρ) (z ∘ π) → -θ * p.σ - m * p.r = -φ₀ * chi k →
    ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field (ballWin q (ρ / 2)) p (h x)), ∀ α β,
      let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ ball q (ρ / 2) → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        Help a (fun i => psg (ballWin q ρ) z φ k (raysOf e) (π i)) k α β

/-- An almost sure fact about the family holds in almost every fibre over an absolutely continuous
observation. -/
theorem ae_fiber {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] {P : Measure Ω}
    {Λ : Measure S} [SFinite Λ] {F : Ω → X} (hF : AEMeasurable F P) {R : S → X} (hR : Measurable R)
    (hac : P.map F ≪ Λ.map R) {κ : Kernel X S} [IsMarkovKernel κ]
    (hκ : (Λ.map fun s => (R s, s)) = (Λ.map R) ⊗ₘ κ) {q : S → Prop} (hq : ∀ᵐ s ∂Λ, q s) :
    ∀ᵐ x ∂P, ∀ᵐ s ∂κ (F x), q s := by
  set N := toMeasurable Λ {s | ¬ q s}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : Λ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hq
  have hm : Measurable fun s => (R s, s) := hR.prodMk measurable_id
  have h1 : ∀ᵐ y ∂(Λ.map R) ⊗ₘ κ, y.2 ∉ N := by
    rw [← hκ]
    refine (ae_map_iff hm.aemeasurable (measurable_snd hN).compl).2 ?_
    exact (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 := hac.ae_le (Measure.ae_ae_of_ae_compProd h1)
  filter_upwards [ae_of_ae_map hF h2] with x hx
  filter_upwards [hx] with s hs
  by_contra hns
  exact hs (subset_toMeasurable Λ _ hns)

theorem RealizedPair.mono {k : ℝ} {T T' : GatePair → Set HField} {O : Window} {h : Fld O} {a b : Passage}
    {s t : ℝ} (hT : ∀ g, T g ⊆ T' g) (H : RealizedPair k T h a b s t) : RealizedPair k T' h a b s t := by
  obtain ⟨g, H', C, h1, h2, h3⟩ := H
  exact ⟨g, H', C, h1, hT g h2, h3⟩

/-- The rule in a smaller window gives the rule in a larger one, for a smaller set of tests. -/
theorem LocalRule.enlarge {k : ℝ} {T T' : GatePair → Set HField} {B O : Window} (hB : B ≤ O) {f : Fld O}
    {a b : Passage} {s t : ℝ} (hT : ∀ g, T g ⊆ T' g) (H : LocalRule k T (restrictField B f) a b s t) :
    LocalRule k T' f a b s t := by
  refine ⟨H.1, fun h => ⟨?_, (H.2.1 h).2⟩, H.2.2⟩
  obtain ⟨g, H', C, h1, h2, h3, h4, h5⟩ := (H.2.1 h).1
  obtain ⟨h6, h7⟩ := gate_restrict hB k f C h3
  exact ⟨g, H', C, h1, hT g h2, h6, h7.trans h4, h5⟩

theorem typical_facts {k : ℝ} (hk : flowing k) {T : GatePair → Set HField} (hT : Typical k T) :
    Typical k fun g => T g ∩ {h | GateFacts k g h} := fun g hg => (hT g hg).and (ae_gateFacts hk hg)

/-- Times around `s` on which the passage stays in a disc. -/
theorem exists_stay {a : Passage} {s : ℝ} (hs : a.fresh s) {B : Set ℂ} (hB : IsOpen B) (h : a.pos s ∈ B) :
    ∃ α β, α < s ∧ s < β ∧ Icc α β ⊆ a.I ∧ a.pos '' Icc α β ⊆ B := by
  obtain ⟨d, hd, h1, h2, -⟩ := hs.1
  have h3 : ContinuousAt a.pos s := h2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 (h3.preimage_mem_nhds (hB.mem_nhds h))
  have h5 : 0 < min d (ε / 2) := lt_min hd (half_pos hε)
  refine ⟨s - min d (ε / 2), s + min d (ε / 2), by linarith, by linarith, ?_, ?_⟩
  · exact (Icc_subset_Icc (by linarith [min_le_left d (ε / 2)]) (by linarith [min_le_left d (ε / 2)])).trans h1
  · rintro _ ⟨u, hu, rfl⟩
    refine h4 ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right d (ε / 2)]

theorem exists_ratball2 {O : Set ℂ} (hO : IsOpen O) {x : ℂ} (hx : x ∈ O) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ ball (ratC q) ρ ⊆ O ∧ x ∈ ball (ratC q) (ρ / 2) := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨q, ρ, h1, h2, -, h4⟩ := exists_ratball (O := ball x (ε / 3)) isOpen_ball
    (mem_ball_self (by linarith)) (z := x + 1) (fun h => by simp at h)
  have hρ : (ρ : ℝ) ≤ ε / 3 := by
    by_contra hc
    push Not at hc
    have h6 : ratC q + (ρ - (ρ - ε / 3) / 4 : ℝ) ∈ ball (ratC q) ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have h7 : ratC q - (ρ - (ρ - ε / 3) / 4 : ℝ) ∈ ball (ratC q) ρ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have h8 := (dist_triangle_right (ratC q + (ρ - (ρ - ε / 3) / 4 : ℝ))
      (ratC q - (ρ - (ρ - ε / 3) / 4 : ℝ)) x)
    have h9 : dist (ratC q + ((ρ - (ρ - ε / 3) / 4 : ℝ) : ℂ)) (ratC q - ((ρ - (ρ - ε / 3) / 4 : ℝ) : ℂ)) =
        2 * (ρ - (ρ - ε / 3) / 4) := by
      rw [dist_eq_norm, show ratC q + ((ρ - (ρ - ε / 3) / 4 : ℝ) : ℂ) - (ratC q - ((ρ - (ρ - ε / 3) / 4 : ℝ) : ℂ)) =
        ((2 * (ρ - (ρ - ε / 3) / 4) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have h10 := mem_ball.1 (h2 h6)
    have h11 := mem_ball.1 (h2 h7)
    linarith
  refine ⟨q, 2 * ρ, by push_cast; linarith, fun w hw => hεO ?_, ?_⟩
  · rw [mem_ball] at hw h4 ⊢
    push_cast at hw
    have := dist_triangle w (ratC q) x
    rw [dist_comm (ratC q) x] at this
    linarith
  · rw [mem_ball] at h4 ⊢; push_cast; linarith

end IGBlueprint.Lib.N27_5Fin
