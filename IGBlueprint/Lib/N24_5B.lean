import IGBlueprint.Lib.N24_5
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 24.5, steps 2-5: invariant rank, constant rank, ties

IG.tex 10223-10231. Rays `S` given fields `Hf` under a joint law `J`, a shift
`T (x, h) = (ρ x, D h)` with `Mixing J T`, a disintegration `Q` (`Given J Prod.snd Prod.fst Q`),
and a measurable order `lt h x y`. Assume the kernel shift (step 1, IG.tex 10223-10224
"invariant by disintegration"): `Q (D h) = (Q h).map ρ` for a.e. `h`, and the clauses of `Ranks`.
Then the rank `Q h {y | lt h x y}` is a measurable invariant function of `(x, h)` (computed with a
Markov version `κ` of `Q`, `N1_1.map_pair_eq_compProd`), hence a.s. constant (`ae_const_of_mixing`),
and the rays tie almost surely (`ae_tie_of_rank`). This is `ae_tie_of_shift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-- **Steps 2-5 of 24.5.** With the kernel shift, a measurable order that is asymmetric,
invariant under the shift and transitive, under a mixing shift, gives ties almost surely. -/
theorem ae_tie_of_shift {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S] [Nonempty S]
    {J : Measure (S × Hf)} [IsProbabilityMeasure J] {ρ : S → S} {D : Hf → Hf}
    (hρ : Measurable ρ) (hD : Measurable D)
    (hT : HasLawOn J (fun z : S × Hf => (ρ z.1, D z.2)) J)
    (hmix : ∀ A B : Set (S × Hf), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => J.real (A ∩ ((fun z : S × Hf => (ρ z.1, D z.2))^[n]) ⁻¹' B))
        atTop (𝓝 (J.real A * J.real B)))
    {Q : Hf → Measure S} (hQ : Given J Prod.snd Prod.fst Q)
    {lt : Hf → S → S → Prop} (hlt : MeasurableSet {z : Hf × S × S | lt z.1 z.2.1 z.2.2})
    (hshift : ∀ᵐ h ∂J.map Prod.snd, Q (D h) = (Q h).map ρ)
    (hasym : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1))
    (hinv : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h),
      (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2)))
    (htr : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
      lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2) :
    ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), ¬ lt h x.1 x.2 ∧ ¬ lt h x.2 x.1 := by
  obtain ⟨κ, hκ, hκQ, hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  have hTm : Measurable fun z : S × Hf => (ρ z.1, D z.2) :=
    (hρ.comp measurable_fst).prodMk (hD.comp measurable_snd)
  -- the field marginal is invariant under `D`
  have hμD : (J.map Prod.snd).map D = J.map Prod.snd := by
    rw [Measure.map_map hD measurable_snd]
    have e : D ∘ Prod.snd = Prod.snd ∘ (fun z : S × Hf => (ρ z.1, D z.2)) := rfl
    rw [e, ← Measure.map_map measurable_snd hTm, hT.2]
  have hκD : ∀ᵐ h ∂J.map Prod.snd, κ (D h) = Q (D h) := by
    have h1 : ∀ᵐ h ∂(J.map Prod.snd).map D, κ h = Q h := by
      rw [hμD]
      exact hκQ
    exact ae_of_ae_map hD.aemeasurable h1
  -- the rank, read with the Markov version `κ`
  obtain ⟨R, hRdef⟩ : ∃ R : S × Hf → ℝ≥0∞, R = fun z => κ z.2 {y | lt z.2 z.1 y} := ⟨_, rfl⟩
  have ht : MeasurableSet {w : (S × Hf) × S | lt w.1.2 w.1.1 w.2} := by
    have hm : Measurable fun w : (S × Hf) × S => (w.1.2, w.1.1, w.2) :=
      (measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hm hlt
  have hRm : Measurable R := by
    have hsm : Measurable (Prod.snd : S × Hf → Hf) := measurable_snd
    obtain ⟨K2, hK2⟩ : ∃ K2 : Kernel (S × Hf) S, K2 = κ.comap Prod.snd hsm := ⟨_, rfl⟩
    haveI : IsMarkovKernel K2 := by
      rw [hK2]
      infer_instance
    have e : R = fun a : S × Hf => K2 a (Prod.mk a ⁻¹' {w : (S × Hf) × S | lt w.1.2 w.1.1 w.2}) := by
      rw [hRdef, hK2]
      funext a
      rw [Kernel.comap_apply]
      rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left ht
  -- invariance of the rank
  have hE : MeasurableSet {w : Hf × S |
      R ((fun z : S × Hf => (ρ z.1, D z.2)) (w.2, w.1)) = R (w.2, w.1)} :=
    measurableSet_eq_fun ((hRm.comp hTm).comp measurable_swap) (hRm.comp measurable_swap)
  have hinvR : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂κ h,
      R ((fun z : S × Hf => (ρ z.1, D z.2)) (x, h)) = R (x, h) := by
    filter_upwards [hκQ, hκD, hshift, hinv] with h e1 e2 e3 e4
    rw [← e1] at e4
    have e4' := Measure.ae_ae_of_ae_prod e4
    filter_upwards [e4'] with x hx
    rw [hRdef]
    show κ (D h) {y | lt (D h) (ρ x) y} = κ h {y | lt h x y}
    have hs : MeasurableSet {y | lt (D h) (ρ x) y} := by
      have hm : Measurable fun y : S => (D h, ρ x, y) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact hm hlt
    rw [e2, e3, ← e1, Measure.map_apply hρ hs]
    refine measure_congr ?_
    filter_upwards [hx] with y hy
    exact propext hy.symm
  have hRT : R ∘ (fun z : S × Hf => (ρ z.1, D z.2)) =ᵐ[J] R := by
    have h1 : ∀ᵐ w ∂(J.map Prod.snd) ⊗ₘ κ,
        R ((fun z : S × Hf => (ρ z.1, D z.2)) (w.2, w.1)) = R (w.2, w.1) :=
      Measure.ae_compProd_of_ae_ae hE hinvR
    rw [← hlaw] at h1
    have h2 := ae_of_ae_map (measurable_snd.prodMk measurable_fst).aemeasurable h1
    filter_upwards [h2] with z hz
    exact hz
  -- constant rank
  obtain ⟨c, hc⟩ := ae_const_of_mixing hT hmix hRm hRT
  have hEc : MeasurableSet {w : Hf × S | R (w.2, w.1) = c} :=
    measurableSet_eq_fun (hRm.comp measurable_swap) measurable_const
  have hcK : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂κ h, R (x, h) = c := by
    have h1 : ∀ᵐ w ∂J.map (fun ω : S × Hf => (ω.2, ω.1)), R (w.2, w.1) = c := by
      rw [ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hEc]
      filter_upwards [hc] with z hz
      exact hz
    rw [hlaw] at h1
    exact (Measure.ae_compProd_iff hEc).1 h1
  have hcQ : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂Q h, Q h {y | lt h x y} = c := by
    filter_upwards [hcK, hκQ] with h hh e
    rw [← e]
    filter_upwards [hh] with x hx
    rw [hRdef] at hx
    exact hx
  exact ae_tie_of_rank hlt hQ.2.2.2.1 hasym htr hcQ

end IGBlueprint.Lib.N24_5

