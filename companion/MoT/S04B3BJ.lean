import MoT.S04B3BI
import MoT.S04B3BB2
import MoT.S04B3BF
import MoT.S07CQ

/-!
# B3b, part J: the intensity of the gaps seen from a first hit

`real_law`: `X` is the recurrent Bessel process with local time `ℓ`, and the marks of its gaps are Poisson with intensity `dv ⊗ n`. If `0 < n(reach r) < ∞`, then
under `n`, restricted to the excursions which reach `r = e^{γl/2}`, the path from the first hit of `r` on has the law `n(reach r)` times the law of the killed
Bessel path from `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B1 S04B4 InteractingSLE.Bessel QuantumZipper.StrongMarkov

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
  {γ v c l r a : ℝ} {n : Measure (HalfPath × ℝ≥0)}

/-- The marks of the gaps. -/
abbrev marks (X : ℝ≥0 → Ω → ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) : Measure (ℝ≥0 × (HalfPath × ℝ≥0)) :=
  Lev.markMeasure (Lev.gapLabels (Lev.path ℓ ω)) (Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω))

omit [IsProbabilityMeasure P] in
theorem bessel_zero (hB : IsBrownianReal B P) (hs : ∀ᵐ ω ∂P, IsBesselPath a 0 (B · ω) (X · ω)) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  filter_upwards [hs, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h h0
  have h1 := h.2.2.2.2 0
  simpa [h0] using h1

theorem real_law [SigmaFinite n] (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hr : Real.exp (γ / 2 * l) = r) (hB : IsBrownianReal B P)
    (hF : Lev.IsIncrFilt 𝓕 B P) (hX : ∀ t, Measurable[𝓕 t] (X t)) (hs : ∀ᵐ ω ∂P, IsBesselPath (coef γ v (-c)) 0 (B · ω) (X · ω))
    (hℓ : ∀ᵐ ω ∂P, Lev.IsClock {t | X t ω = 0} (Lev.path ℓ ω)) (hP : Lev.IsPoisson (marks X ℓ) (Lev.leb.prod n) P)
    (h0 : n (Prod.fst ⁻¹' Hit r) ≠ 0) (hf : n (Prod.fst ⁻¹' Hit r) ≠ ⊤) :
    (n.restrict (Prod.fst ⁻¹' Hit r)).map (fun q => sh1 r q.1) = n (Prod.fst ⁻¹' Hit r) • killed γ v c l := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hA : MeasurableSet (Prod.fst ⁻¹' Hit r : Set (HalfPath × ℝ≥0)) := measurable_fst (measurableSet_hit r)
  have hg : Measurable fun q : HalfPath × ℝ≥0 => sh1 r q.1 := (measurable_sh1 r).comp measurable_fst
  obtain ⟨B₁, b1, b2, b3, b4⟩ := S07C.good_bm hB hF
  -- the good event
  have hall : ∀ᵐ ω ∂P, IsBesselPath (coef γ v (-c)) 0 (B₁ · ω) (X · ω) ∧ Lev.IsClock {t | X t ω = 0} (Lev.path ℓ ω) ∧ X 0 ω = 0 ∧
      (∃ t, X t ω = r) ∧ ∃ v ∈ Lev.gapLabels (Lev.path ℓ ω), (Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω) v).1 ∈ Hit r := by
    filter_upwards [hs, hℓ, bessel_zero hB hs, b4, exists_mark hP hA h0] with ω h1 h2 h3 h4 ⟨v, hv, hvA⟩
    refine ⟨?_, h2, h3, ?_, v, hv, hvA⟩
    · have : (B₁ · ω) = (B · ω) := funext h4
      rwa [this]
    · obtain ⟨u, hu⟩ := hvA
      have h5 := (gap_of_label (x := Lev.path X ω) h2 h3 h1.2.1 hv).mark (show Continuous (Lev.path X ω) from h1.1) u
      exact ⟨_, h5.symm.trans hu⟩
  obtain ⟨G, hG, hGa, hGp⟩ := S07C.good_set hF hall
  let X' : ℝ≥0 → Ω → ℝ := fun t => G.indicator (X t)
  have hX'G : ∀ ω ∈ G, ∀ t, X' t ω = X t ω := fun ω hω t => indicator_of_mem hω _
  have hX'm : ∀ t, Measurable[𝓕 t] (X' t) := fun t => (hX t).indicator (𝓕.mono (zero_le (a := t)) _ hG)
  have hX'c : ∀ ω, Continuous (X' · ω) := fun ω => by
    by_cases hω : ω ∈ G
    · exact ((hGp ω hω).1.1).congr fun t => (hX'G ω hω t).symm
    · refine continuous_const.congr fun t => (indicator_of_notMem hω _).symm
  let τ : Ω → ℝ≥0 := ft G X' r
  have hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := isStoppingTime_first hG hX'm hX'c hr0
    (fun ω hω => (hX'G ω hω 0).trans (hGp ω hω).2.2.1) fun ω hω => by
      obtain ⟨t, ht⟩ := (hGp ω hω).2.2.2.1
      exact ⟨t, (hX'G ω hω t).trans ht⟩
  have hτG : ∀ ω ∈ G, IsLeast {t | X t ω = r} (τ ω) := fun ω hω => by
    have e : τ ω = sInf {t | X t ω = r} := by
      simp only [τ, ft, hω, ite_true, hX'G ω hω]
    rw [e]
    exact ⟨(isClosed_eq (hGp ω hω).1.1 continuous_const : IsClosed {t | X t ω = r}).csInf_mem (hGp ω hω).2.2.2.1 (OrderBot.bddBelow _),
      fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩
  have hτm : Measurable τ := measurable_of_Iic fun t => by
    have h := 𝓕.le t _ (hτ t)
    simp only [WithTop.coe_le_coe] at h
    exact h
  -- the restarted motion
  have hR := S07C.restart_bm b1 b3 hτ
  have hRc := S07C.shift_cont b1 τ
  have hRm : ∀ t, Measurable (smShift B₁ τ t) := by
    have hu := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) ω => B₁ t ω) b1 fun t => (b3.2.1 t).mono (𝓕.le t) le_rfl
    exact fun t => (hu.comp ((hτm.add_const t).prodMk measurable_id)).sub (hu.comp (hτm.prodMk measurable_id))
  -- the path after the first hit
  let Z : Ω → HalfPath := fun ω => kl (from' (X' · ω) (τ ω))
  have hZ : AEMeasurable Z P := by
    have hu := measurable_uncurry_of_continuous_of_measurable (u := X') hX'c fun t => (hX'm t).mono (𝓕.le t) le_rfl
    refine measurable_kl.comp_aemeasurable (aemeasurable_toC (X := fun t ω => X' (τ ω + t) ω) (fun t => ?_) (ae_of_all _ fun ω => ?_))
    · exact (hu.comp ((hτm.add_const t).prodMk measurable_id)).aemeasurable
    · exact (hX'c ω).comp (continuous_const.add continuous_id)
  have hZG : ∀ ω ∈ G, Z ω = kl (from' (X · ω) (τ ω)) := fun ω hω => by
    show kl (from' (X' · ω) (τ ω)) = _
    rw [show (X' · ω) = (X · ω) from funext (hX'G ω hω)]
  have hfirst : ∀ᵐ ω ∂P, ∀ v ∈ Lev.gapLabels (Lev.path ℓ ω), Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω) v ∈ (Prod.fst ⁻¹' Hit r : Set (HalfPath × ℝ≥0)) →
      (∀ v' ∈ Lev.gapLabels (Lev.path ℓ ω), v' < v → Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω) v' ∉ (Prod.fst ⁻¹' Hit r : Set (HalfPath × ℝ≥0))) →
      Z ω = sh1 r (Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω) v).1 ∧ ∃ z, τ ω < z ∧ X z ω = 0 := by
    filter_upwards [hGa] with ω hω v hv hvA hvf
    rw [hZG ω hω]
    obtain ⟨h1, h2, h3, -⟩ := hGp ω hω
    exact first_gap (x := Lev.path X ω) h2 h3 h1.2.1 h1.1 hr0 (hτG ω hω) hv hvA hvf
  rw [map_first hP hA h0 hf hg hZ (hfirst.mono fun ω h v h1 h2 h3 => (h v h1 h2 h3).1)]
  congr 1
  refine map_killed hγ hv hc hr hR.1.toIsPreBrownianReal hRc hRm hZ ?_
  filter_upwards [hGa] with ω hω
  obtain ⟨h1, h2, h3, -, -⟩ := hGp ω hω
  rw [hZG ω hω]
  have hτr := (hτG ω hω).1
  refine sol_after h1 hτr ?_ fun s => rfl
  have h4 := label_of_pos (x := Lev.path X ω) h2 (t := τ ω) (by rw [show Lev.path X ω (τ ω) = r from hτr]; exact hr0.ne')
  have g := gap_of_label (x := Lev.path X ω) h2 h3 h1.2.1 h4
  refine ⟨_, lt_of_le_of_ne ?_ ?_, g.right⟩
  · by_contra hc
    exact lt_irrefl _ ((invR_spec h2 _).2.2 _ (not_le.1 hc))
  · intro hc
    have h5 := g.right
    rw [← hc] at h5
    exact hr0.ne' (hτr.symm.trans h5)

end MoT.S04B3B
