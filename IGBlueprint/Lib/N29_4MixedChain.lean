import IGBlueprint.Lib.N29_4ChainSums
import IGBlueprint.Lib.N29_4WeightedStieltjes

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE.Ito.GenCont MathFin MathFin.LevyQuadraticSums

/-- Along a refining subsequence, a centered quadratic sum converging to
zero yields convergence of the realized sum to the bracket increment. -/
private theorem realized_of_centered {Ω : Type} {M A : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) (x : Ω)
    (h : Tendsto (fun n => quadError M A (unifPartIcc s t (l n)) (l n) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range (l n),
      (M (unifPartIcc s t (l n) (k+1)) x-M (unifPartIcc s t (l n) k) x)^2) atTop
      (𝓝 (A t x-A s x)) := by
  have he := h.add_const (A t x-A s x)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hl.eventually (eventually_ne_atTop 0)] with n hn
  unfold quadError
  rw [sum_sub_distrib,sum_range_sub (fun k => A (unifPartIcc s t (l n) k) x) (l n),
    unifPartIcc_zero,unifPartIcc_self hst hn,sub_add_cancel]

/-- Identification of the mixed bracket by first-order covariation,
using the actual BV supplementary coordinates instead of a general
Brownian BV Itô formula. -/
theorem mixed_chain_bracket {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {U Y A D C θ : ℝ≥0 → Ω → ℝ}
    (hU : Martingale U F μ) (hY : Martingale Y F μ)
    (hUA : Martingale (fun t x => U t x^2-A t x) F μ)
    (hYD : Martingale (fun t x => Y t x^2-D t x) F μ)
    (hUC : Martingale (fun t x => U t x*Y t x-C t x) F μ)
    {KU KY LA LD LC Kθ : ℝ}
    (hKU : ∀ t x, |U t x| ≤ KU) (hKY : ∀ t x, |Y t x| ≤ KY)
    (hLA : ∀ t x, |A t x| ≤ LA) (hLD : ∀ t x, |D t x| ≤ LD) (hLC : ∀ t x, |C t x| ≤ LC)
    (hθ : StronglyAdapted F θ) (hKθ : ∀ t x, |θ t x| ≤ Kθ)
    (hcU : ∀ x, Continuous (U · x)) (hcY : ∀ x, Continuous (Y · x))
    (hcA : ∀ x, Continuous (A · x)) (hcD : ∀ x, Continuous (D · x)) (hcC : ∀ x, Continuous (C · x))
    (hmA : ∀ x, Monotone (A · x)) (hcθ : ∀ x, Continuous (θ · x))
    {s t : ℝ≥0} (hst : s ≤ t) {VD VC : ℝ}
    (hVD : ∀ x, PartitionVariationBound (D · x) t VD)
    (hVC : ∀ x, PartitionVariationBound (C · x) t VC)
    {P : ℝ≥0 → Ω → ℂ} {B : ℝ≥0 → Ω → ℝ} {c d δ CP CB : ℝ}
    (hcd : c*d = 1) (hδ : 0 < δ) (hCP : 0 ≤ CP) (hCB : 0 ≤ CB)
    (hpath : ∀ᵐ x ∂μ, Continuous (P · x) ∧ PartitionVariationBound (P · x) t CP ∧
      PartitionVariationBound (B · x) t CB ∧
      ∀ u ≤ t, δ ≤ ‖P u x+(d*U u x : ℝ)‖ ∧ 0 < (P u x+(d*U u x : ℝ)).im ∧
        Y u x = B u x-c*(P u x+(d*U u x : ℝ)).arg ∧ θ u x = -((P u x+(d*U u x : ℝ))⁻¹).im) :
    ∀ᵐ x ∂μ, C t x-C s x = ∫ v in Ioc s t, θ v x ∂(bracketPath A hmA hcA x).measure := by
  let Uplus := fun t x => U t x+Y t x
  let Uminus := fun t x => U t x-Y t x
  let Aplus := fun t x => A t x+D t x+2*C t x
  let Aminus := fun t x => A t x+D t x-2*C t x
  have hp : Martingale Uplus F μ := hU.add hY
  have hm : Martingale Uminus F μ := hU.sub hY
  have hpA : Martingale (fun t x => Uplus t x^2-Aplus t x) F μ := by
    convert (hUA.add hYD).add (hUC.smul 2) using 1
    funext t x
    simp [Uplus,Aplus]; ring
  have hmA' : Martingale (fun t x => Uminus t x^2-Aminus t x) F μ := by
    convert (hUA.add hYD).sub (hUC.smul 2) using 1
    funext t x
    simp [Uminus,Aminus]; ring
  have hpb (t : ℝ≥0) (x : Ω) : |Uplus t x| ≤ KU+KY := (abs_add_le _ _).trans (add_le_add (hKU t x) (hKY t x))
  have hmb (t : ℝ≥0) (x : Ω) : |Uminus t x| ≤ KU+KY := by
    dsimp [Uminus]; rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hKU t x) (hKY t x))
  have hpAb (t : ℝ≥0) (x : Ω) : |Aplus t x| ≤ LA+LD+2*LC :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hLA t x) (hLD t x)))
      (by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; exact mul_le_mul_of_nonneg_left (hLC t x) (by norm_num)))
  have hmAb (t : ℝ≥0) (x : Ω) : |Aminus t x| ≤ LA+LD+2*LC := by
    dsimp [Aminus]; rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hLA t x) (hLD t x)))
      (by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; exact mul_le_mul_of_nonneg_left (hLC t x) (by norm_num)))
  have hVA (x : Ω) : PartitionVariationBound (A · x) t (2*LA) := by
    apply (PartitionVariationBound.of_control (f := fun v => A v x) (c := fun v => A v x) (T := t) (fun u v huv _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 (hmA x huv))]) (hmA x)).mono
    linarith [(abs_le.1 (hLA t x)).2,(abs_le.1 (hLA 0 x)).1]
  have hVp (x : Ω) : PartitionVariationBound (Aplus · x) t (2*LA+VD+2*VC) := by
    simpa [Aplus,smul_eq_mul] using ((hVA x).add (hVD x)).add ((hVC x).smul (2:ℝ))
  have hVm (x : Ω) : PartitionVariationBound (Aminus · x) t (2*LA+VD+2*VC) := by
    simpa [Aminus,smul_eq_mul] using ((hVA x).add (hVD x)).sub ((hVC x).smul (2:ℝ))
  have hvar {Q : ℝ≥0 → Ω → ℝ} {V : ℝ} (hQ : ∀ x, PartitionVariationBound (Q · x) t V)
      (x : Ω) (n : ℕ) : (∑ k ∈ range n, |Q (unifPartIcc s t n (k+1)) x-Q (unifPartIcc s t n k) x|) ≤ V := by
    by_cases hn : n = 0
    · have h := hQ x (fun _ => t) 0 monotone_const le_rfl
      simpa [hn] using h
    · simpa only [Real.norm_eq_abs] using hQ x (unifPartIcc s t n) n (unifPartIcc_mono s t n) (unifPartIcc_self hst hn).le
  have hWlim := weighted_qv_stieltjes hU hUA hKU hLA hcU hcA hmA hθ hcθ hKθ hst
  have hUlim := tendstoInMeasure_quadError_variation hU hUA hKU hLA hcU hcA s t (hvar hVA)
  have hPlim := tendstoInMeasure_quadError_variation hp hpA hpb hpAb
    (fun x => (hcU x).add (hcY x)) (fun x => ((hcA x).add (hcD x)).add (continuous_const.mul (hcC x))) s t (hvar hVp)
  have hMlim := tendstoInMeasure_quadError_variation hm hmA' hmb hmAb
    (fun x => (hcU x).sub (hcY x)) (fun x => ((hcA x).add (hcD x)).sub (continuous_const.mul (hcC x))) s t (hvar hVm)
  obtain ⟨l₁,hl₁,h₁⟩ := hWlim.exists_seq_tendsto_ae
  obtain ⟨l₂,hl₂,h₂⟩ := (hUlim.comp hl₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨l₃,hl₃,h₃⟩ := (hPlim.comp (hl₁.tendsto_atTop.comp hl₂.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨l₄,hl₄,h₄⟩ := (hMlim.comp ((hl₁.tendsto_atTop.comp hl₂.tendsto_atTop).comp hl₃.tendsto_atTop)).exists_seq_tendsto_ae
  let l := l₁ ∘ l₂ ∘ l₃ ∘ l₄
  have hl : Tendsto l atTop atTop := hl₁.tendsto_atTop.comp (hl₂.tendsto_atTop.comp
    (hl₃.tendsto_atTop.comp hl₄.tendsto_atTop))
  filter_upwards [h₁,h₂,h₃,h₄,hpath] with x hW hU' hP' hM' hx
  have hW' := hW.comp (hl₂.tendsto_atTop.comp (hl₃.tendsto_atTop.comp hl₄.tendsto_atTop))
  have hU'' := realized_of_centered hst hl x (hU'.comp (hl₃.tendsto_atTop.comp hl₄.tendsto_atTop))
  have hP'' := realized_of_centered hst hl x (hP'.comp hl₄.tendsto_atTop)
  have hM'' := realized_of_centered hst hl x hM'
  have hchain := force_chain_sums hcd hδ hCP hCB hx.1 (hcU x) hst hx.2.1 hx.2.2.1
    (fun u hu => (hx.2.2.2 u hu).1) (fun u hu => (hx.2.2.2 u hu).2.1)
    (fun u hu => (hx.2.2.2 u hu).2.2.1) (fun u hu => (hx.2.2.2 u hu).2.2.2) hl hU''
  have hcross := (hP''.sub hM'').div_const 4
  have hcross' : Tendsto (fun n => ∑ k ∈ range (l n),
      (U (unifPartIcc s t (l n) (k+1)) x-U (unifPartIcc s t (l n) k) x)*
      (Y (unifPartIcc s t (l n) (k+1)) x-Y (unifPartIcc s t (l n) k) x)) atTop (𝓝 (C t x-C s x)) := by
    have he : ((Aplus t x-Aplus s x)-(Aminus t x-Aminus s x))/4 = C t x-C s x := by
      dsimp [Aplus,Aminus]; ring
    rw [he] at hcross
    refine hcross.congr fun n => ?_
    dsimp [Uplus,Uminus]
    rw [←sum_sub_distrib,sum_div]
    apply sum_congr rfl; intro k _; ring
  have hsum := hchain.add hW'
  simp only [zero_add] at hsum
  exact tendsto_nhds_unique hcross' (hsum.congr fun n => by
    simp only [l, Function.comp_apply]
    rw [sub_add_cancel])

end IGBlueprint.Lib.N29_4
