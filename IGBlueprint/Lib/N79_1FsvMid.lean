import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1FobMen
import IGBlueprint.Lib.N79_1FobTwr

/-!
# Node 79.1, second line: from the survey to the σ-algebra of the path

`mean_wide`: `N79_1Fob.mean_eq` without a σ-algebra. `tower_mid`: a conditional mean which is a function of a coarse observation is also the conditional mean given every σ-algebra between.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N22_1Fin

/-- **A conditional mean which is a function of `S`.** -/
theorem tower_mid {Ω C : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : StdAe P) {S : Ω → C} (hS : Measurable S) (hSG : MeasurableSpace.comap S inferInstance ≤ G) (hGG : G ≤ G') (hG' : G' ≤ mΩ)
    {f : Ω → ℂ} {E : Set C} (hE : MeasurableSet E) {R : Ω → ℂ} {O : Set Ω} (hO : ∀ᵐ k ∂P, k ∈ O) (hR : ∀ x ∈ O, ∀ y ∈ O, S x = S y → R x = R y)
    (h : ∀ᵐ k ∂P, S k ∈ E → condExp G' P f k = R k) : ∀ᵐ k ∂P, S k ∈ E → condExp G P f k = R k := by
  have hle : G ≤ mΩ := hGG.trans hG'
  have hEm : MeasurableSet[G] (S ⁻¹' E) := hSG _ ⟨E, hE, rfl⟩
  set Q : Ω → ℂ := condExp G' P f with hQ
  have hQi : Integrable Q P := integrable_condExp
  set I : Ω → ℂ := (S ⁻¹' E).indicator Q with hI
  have hIi : Integrable I P := hQi.indicator (hle _ hEm)
  obtain ⟨g, hg, hgI⟩ := N26_1Fin.inj_factor hP hS.aemeasurable hIi.aemeasurable (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (E := {k | k ∈ O ∧ (S k ∈ E → Q k = R k)}) (hO.and h) fun x hx y hy hxy => by
      by_cases hxE : S x ∈ E
      · have hyE : S y ∈ E := by rw [← hxy]; exact hxE
        rw [hI, indicator_of_mem (show x ∈ S ⁻¹' E from hxE), indicator_of_mem (show y ∈ S ⁻¹' E from hyE), hx.2 hxE, hy.2 hyE]
        exact hR x hx.1 y hy.1 hxy
      · have hyE : S y ∉ E := by rw [← hxy]; exact hxE
        rw [hI, indicator_of_notMem (show x ∉ S ⁻¹' E from hxE), indicator_of_notMem (show y ∉ S ⁻¹' E from hyE)]
  have k1 : condExp G P I =ᵐ[P] I := by
    refine condExp_of_aestronglyMeasurable' hle ⟨g ∘ S, ?_, hgI⟩ hIi
    exact ((hg.comp (comap_measurable S)).mono hSG le_rfl).stronglyMeasurable
  have k2 : condExp G P I =ᵐ[P] (S ⁻¹' E).indicator (condExp G P Q) := condExp_indicator hQi hEm
  have k3 : condExp G P Q =ᵐ[P] condExp G P f := condExp_condExp_of_le hGG hG'
  filter_upwards [k1, k2, k3, h] with k h1 h2 h3 h5 hk
  have hk' : k ∈ S ⁻¹' E := hk
  rw [← h3, ← h5 hk]
  rw [h2, hI, indicator_of_mem hk', indicator_of_mem hk'] at h1
  exact h1

variable {p : PairParameters}

/-- **The mean of the survey is the survivor mean**, from its growth: `N79_1Fob.mean_eq` without the σ-algebra. -/
theorem mean_wide (hp : p.good) (h3 : HeightStep) (h4 : ArcStep) (h6 : BirthStep) {v : ℝ} {Y : Smp p → Radial} 
    (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) {t : ℝ≥0} {M : Smp p → ℂ → ℝ} (hMh : ∀ᵐ k ∂wpField (ps p).r, Harmonic ((Y k).dom t) (M k))
    (hgr : ∀ᵐ k ∂wpField (ps p).r, logBound (M k) D ((Y k).dom t)ᶜ)
    (hB : ∀ᵐ k ∂wpField (ps p).r,
      (∀ θ ∈ Ioo ((Y k).V 0 t) ((Y k).V 2 t + 2 * π), θ ≠ (Y k).V 1 t → Same (Y k) t θ (M k) ((fore p v (gap p k)).harmonic p.q (cst p))) ∧
      ∀ i j : ℤ, Lifts p k i j → ∀ T : ℝ≥0 → ℝ, Clock p v k (Y k) T → ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u → ∀ a : ℚ, T u < a → (a : ℝ) < T t →
        Same (Y k) t θ (M k) (lineMean p v k i j a)) :
    ∀ᵐ k ∂wpField (ps p).r, ∀ z ∈ (Y k).dom t, M k z = (Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t z := by
  filter_upwards [hY, hgr, hB, h3 p hp v Y hYm hY, h6 p hp v Y hYm hY, ae_lifts hp, hMh] with k hk hg hb hh hbt hl hharm
  obtain ⟨i, j, hij⟩ := hl
  obtain ⟨T, hT1, hT2, hT3⟩ := hk.line
  set r := Y k with hr
  obtain ⟨o1, o2, o3, o4⟩ := marks_order hk.marked t
  set N : Set ℝ := {θ : ℝ | θ ∈ Ioo (r.W t) (r.V 0 t) ∪ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) ∧ ∀ u, ¬Born r t θ u} with hN
  have hE : (cis '' ({r.W t, r.V 0 t, r.V 1 t, r.V 2 t + 2 * π} ∪ N)).Finite := ((by simp : Set.Finite _).union (hbt t)).image _
  refine eq_of_same hk.marked.1.1 (hk.gen t) hharm hg _ _ _ hE fun θ₀ hθ₀ => ?_
  -- the representative in the window of the driver
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ₀ + n * (2 * π) ∈ Ioc (r.W t) (r.W t + 2 * π) := by
    refine ⟨-toIocDiv Real.two_pi_pos (r.W t) θ₀, ?_⟩
    have h := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (r.W t) θ₀
    rw [zsmul_eq_mul] at h
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]; exact h
  set θ := θ₀ + n * (2 * π) with hθ
  have hc : cis θ = cis θ₀ := cis_turn θ₀ n
  have hne : ∀ y ∈ ({r.W t, r.V 0 t, r.V 1 t, r.V 2 t + 2 * π} ∪ N : Set ℝ), θ ≠ y := fun y hy e => hθ₀ (hc ▸ ⟨y, hy, by rw [e]⟩)
  have hW : θ ≠ r.W t + 2 * π := fun e => hθ₀ (hc ▸ ⟨r.W t, Or.inl (by simp), by
    rw [e]; have := cis_turn (r.W t) 1; push_cast at this; rw [one_mul] at this; exact this.symm⟩)
  have hNb : θ ∉ N := fun h => hne θ (Or.inr h) rfl
  suffices h : Same r t θ (M k) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) by
    unfold Same at h ⊢
    rwa [hc] at h
  have h2π : θ < r.W t + 2 * π := lt_of_le_of_ne hn.2 hW
  have bank : θ ∈ Ioo (r.W t) (r.V 0 t) ∪ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) →
      Same r t θ (M k) (r.survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) := fun h => by
    obtain ⟨u, hu⟩ : ∃ u, Born r t θ u := by
      by_contra h0
      exact hNb ⟨h, not_exists.1 h0⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hT2 hu.1 (hu.1.trans hu.2.1) hu.2.1)
    exact (hb.2 i j hij T ⟨hT1, hT2, hT3⟩ θ u hu a ha1 ha2).trans (hh i j hij T ⟨hT1, hT2, hT3⟩ t θ u hu a ha1 ha2)
  have g1 : θ ≠ r.V 0 t := hne _ (Or.inl (by simp))
  have g2 : θ ≠ r.V 1 t := hne _ (Or.inl (by simp))
  have g3 : θ ≠ r.V 2 t + 2 * π := hne _ (Or.inl (by simp))
  rcases lt_or_gt_of_ne g1 with h | h
  · exact bank (Or.inl ⟨hn.1, h⟩)
  rcases lt_or_gt_of_ne g3 with h' | h'
  · have hx : v + gap p k - v ∈ Ioo 0 (2 * π) := by rw [add_sub_cancel_left]; exact hk.mem
    exact (hb.1 θ ⟨h, h'⟩ g2).trans (h4 p.q (cst p) (v + gap p k) v p.right p.left r hp.1.1 hx hk.marked hk.gen t θ ⟨h, h'⟩ g2).symm
  · exact bank (Or.inr ⟨h', h2π⟩)

end IGBlueprint.Lib.N79_1Fsv
