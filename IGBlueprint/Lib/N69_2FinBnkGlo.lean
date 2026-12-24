import IGBlueprint.Lib.N69_2FinBnkZon
import IGBlueprint.Lib.N67_1FinGo

/-!
# Node 69.2, `BankStep`: two walks in two planes from common restarts

The version of `N59_1Fin.common_go` for a walk `A` and a walk `B` in two planes which are related near the real point `y` by a conformal map `M` (`Mov`). `Glo`: an
injective continuous map `Ψ` of the sphere which is `M⁻¹` near `y`; `exists_glo`: it exists. `glo_end`: the comparison of 62.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real ComplexOrder NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)
open IGBlueprint.Lib.N62_4ChartLaw (gauss primCode logCode)
open QuantumZipper (Hbar)

/-- An injective map of the sphere which is the inverse of `M` near `y`. -/
structure Glo (M : ℂ → ℂ) (Ψ : SphereMap) (y ρ : ℝ) : Prop where
  cont : Continuous Ψ
  inj : Function.Injective Ψ
  back : ∀ z ∈ ball (y : ℂ) ρ, Ψ (pt (M z)) = pt z

/-- What is used of the coordinate change. -/
structure Crs (σ : Side) (fA fB M : ℂ → ℂ) (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ P U
  inj : InjOn P U
  zero : P 0 = 0
  pos : 0 < deriv P 0
  symm : ∀ z ∈ U, P (conj z) = conj (P z)
  up : ∀ z ∈ U, z ∈ H → P z ∈ H
  im : ∀ z ∈ U, (P z).im = 0 → z.im = 0
  bar : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar
  eq : ∀ z ∈ U, z ∈ Hbar → fB (P z) = M (fA z)
  ray : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → P w = ((P w).re : ℂ) ∧ (P w).re ∈ σ.ray

section exist

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {y ρ : ℝ}

/-- **The map `M` near `y` is the restriction of a homeomorphism of the sphere.** -/
theorem exists_glo (hM : Mov M η y ρ) (hρ : 0 < ρ) : ∃ Ψ : SphereMap, ∃ ρ' ∈ Ioc 0 ρ, Glo M Ψ y ρ' := by
  have hy : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have h1 : HasStrictDerivAt M (deriv M y) y := (hM.diff.analyticAt (isOpen_ball.mem_nhds hy)).hasStrictDerivAt
  have h2 : deriv M y ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hM.diff hM.inj hy
  let L : ℂ ≃L[ℝ] ℂ := (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv M y) h2)).restrictScalars ℝ
  have h3 : HasStrictFDerivAt M (L : ℂ →L[ℝ] ℂ) (y : ℂ) := (h1.hasStrictFDerivAt_equiv h2).restrictScalars ℝ
  have hN : 0 < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := inv_pos.2 L.nnnorm_symm_pos
  have hκ : 0 < lipschitzExtensionConstant ℂ := lipschitzExtensionConstant_pos ℂ
  set c : ℝ≥0 := ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ / 2 / lipschitzExtensionConstant ℂ with hc
  have hc0 : 0 < c := div_pos (half_pos hN) hκ
  obtain ⟨s, hs, h4⟩ := h3.approximates_deriv_on_nhds (Or.inr hc0)
  obtain ⟨g, hg⟩ := h4.exists_homeomorph_extension (Or.inr (by
    rw [hc, mul_div_cancel₀ _ hκ.ne']; exact NNReal.half_lt_self hN.ne'))
  obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨g.symm.onePointCongr, min δ ρ, ⟨lt_min hδ hρ, min_le_right _ _⟩, g.symm.onePointCongr.continuous, g.symm.onePointCongr.injective, fun z hz => ?_⟩
  show ((g.symm (M z) : ℂ) : OnePoint ℂ) = z
  rw [hg (h5 (ball_subset_ball (min_le_left _ _) hz)), g.symm_apply_apply]

end exist

variable {k : ℝ} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {σ : Side} {M : ℂ → ℂ} {Ψ : SphereMap}

/-- The comparison of `N62_4` for two charts which are related by `P`. The two physical curves are `A` and `D`. -/
theorem glo_end (hk : 0 < k) (gc : Continuous Ψ) (gi : Function.Injective Ψ) (hC : Loaded k C G Q E) {fA fB P : ℂ → ℂ} {U K : Set ℂ} {μ : ℂ → ℝ} (hUo : IsOpen U) (hP : Crs σ fA fB M U P)
    (k1 : IsCompact K) (k2 : IsPreconnected K) (k3 : (0 : ℂ) ∈ K) (k4 : IsPreconnected Kᶜ) (k5 : MapsTo conj K K) (k7 : K ⊆ U)
    (hμ : Lift (U ∩ H) P μ) {w₁ w₂ : Word} {c₁ c₂ : Curve} {h₁ h₂ : HField} (hm₁ : ∀ m ∈ w₁.marks, (m : ℂ) ∈ K → m = 0)
    (hm₂ : ∀ m ∈ w₂.marks, (m : ℂ) ∈ P '' K → m = 0)
    (hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (w : ℂ)) (𝓝 0)) (hsymU : ∀ z ∈ U, conj z ∈ U)
    (mA : (w₁, (c₁, h₁)) ∈ C) (mB : (w₂, (c₂, h₂)) ∈ C) (hf : restrictField (upWin hUo) h₁ = coordField (upWin hUo) P μ (chi k) h₂)
    (sA : c₁.start = pt 0) (sB : c₂.start = pt 0) (trA : c₁.trace ⊆ closure half) (trB : c₂.trace ⊆ closure half) {F₁ F₂ : SphereMap}
    (cA : ContinuousOn F₁ (closure half)) (cB : ContinuousOn F₂ (closure half)) (iA : InjOn F₁ c₁.trace) (iB : InjOn F₂ c₂.trace)
    (N₁ : ¬ c₁.trace.Subsingleton) (N₂ : ¬ c₂.trace.Subsingleton) (hph : ∀ z ∈ U ∩ Hbar, F₁ (pt z) = Ψ (F₂ (pt (P z)))) {A D : Curve}
    {a₀ d₀ t v u e q p s₁ s₂ t₁ t₂ τ₁ τ₂ : ℝ} {φ ψ : ℝ → ℝ} (hA : A.Simple) (hD : D.Simple) (ha₀ : a₀ ∈ Ico (0 : ℝ) t) (hd₀ : d₀ ∈ Ico (0 : ℝ) v)
    (hrun : A.run t = D.run v) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (hφ : Param A (A.part a₀ q).run φ a₀ q) (hψ : Param D (D.part d₀ p).run ψ d₀ p)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (es₁ : φ s₁ = u) (et₁ : φ t₁ = t)
    (es₂ : ψ s₂ = e) (et₂ : ψ t₂ = v) (l₁ : 0 < s₁) (l₂ : s₁ ≤ t₁) (l₃ : t₁ < 1) (r₁ : 0 < s₂) (r₂ : s₂ ≤ t₂) (r₃ : t₂ < 1)
    (hpre : A.part a₀ u = D.part d₀ e) (pA : c₁.map F₁ = A.part u q) (pB : c₂.map (Ψ ∘ F₂) = D.part e p) (hτ₁ : τ₁ ∈ Ico (0 : ℝ) 1)
    (hτ₂ : τ₂ ∈ Ico (0 : ℝ) 1) (hz₁ : A.run t = F₁ (c₁.run τ₁)) (hz₂ : (Ψ ∘ F₂) (c₂.run τ₂) = D.run v)
    (hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K) (hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K)) : Ahead A D t v := by
  have h0U := k7 k3
  have hsub : U ∩ H ⊆ H := inter_subset_right
  have hW : openingWord w₁ = openingWord w₂ := N67_1Fin.opening_cross hk hUo h0U hP.diff hP.zero (Complex.pos_iff.1 hP.pos).1 hP.symm hsymU hP.up hP.inj hμ hG
    (hC.reads _ mA) (hC.reads _ mB) hf
  obtain ⟨v', w', g1, g2, g3, g4, g5⟩ := N62_4.stopped_buffered_extension (k := k) (K := K) (U := U) k1 k2 k3 k4 k5 hUo k7
    (P := P) hP.diff hP.inj hP.zero hP.pos hP.symm (fun z hz => hP.up z hz.1 hz.2) (μ := μ) hμ
    (hC.ready _ mA) (hC.ready _ mB) hm₁ hm₂
    (fun V hV h0V => by
      obtain ⟨w, hw, h1⟩ := hG V hV h0V
      exact ⟨w, hw, h1.mono_left (nhdsWithin_mono _ hsub)⟩)
    (h₁ := h₁) (h₂ := h₂) hf
    (c := A.part a₀ q) (d := D.part d₀ p) (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2)
    sA sB trA trB hW (hC.test _ mA) (hC.test _ mB) hC.code
    (F := F₁) (G' := Ψ ∘ F₂) (K₁ := closure half) (K₂ := closure half) isClosed_closure.isCompact isClosed_closure.isCompact cA
    (gc.comp_continuousOn cB) trA trB iA (gi.comp_injOn iB) N₁ N₂
    (fun z hz => ⟨mem_shut hz.2, mem_shut (hP.bar z hz.1 hz.2), hph z hz⟩)
    (s₁ := s₁) (s₂ := s₂) (p := t₁) (q := t₂) ⟨l₁, l₂.trans_lt l₃⟩ ⟨r₁, r₂.trans_lt r₃⟩ ⟨l₂, l₃⟩ ⟨r₂, r₃⟩
    (by rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 le_rfl l₁ hs₁.2,
          hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 le_rfl r₁ hs₂.2, hφ.zero, hψ.zero, es₁, es₂]; exact hpre)
    (by rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 l₁.le (l₂.trans_lt l₃) le_rfl, hφ.one, es₁]; exact pA)
    (by rw [hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 r₁.le (r₂.trans_lt r₃) le_rfl, hψ.one, es₂]; exact pB)
    (t := τ₁) (u := τ₂) hτ₁ hτ₂
    (by rw [← hφ.run t₁ ht₁, et₁]; exact hz₁.symm)
    (by rw [← hψ.run t₂ ht₂, et₂]; exact hz₂) hret₁ hret₂
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans g1.le, g2⟩
  have hw' : w' ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.trans g3.le, g4⟩
  rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 le_rfl (ht₁.1.trans_lt g1) g2,
    hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 le_rfl (ht₂.1.trans_lt g3) g4, hφ.zero, hψ.zero] at g5
  refine ahead_of hA hD ha₀ hd₀ hrun (p := φ v') (q := ψ w') ?_ ?_ ?_ ?_ g5
  · rw [← et₁]; exact hφ.mono ht₁ hv' g1
  · exact (hφ.one ▸ hφ.mono.monotoneOn hv' I1 g2).trans hq.2
  · rw [← et₂]; exact hψ.mono ht₂ hw' g3
  · exact (hψ.one ▸ hψ.mono.monotoneOn hw' I1 g4).trans hp.2

end IGBlueprint.Lib.N69_2Fin
