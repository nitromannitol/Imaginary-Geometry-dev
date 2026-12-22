import IGBlueprint.Lib.N47_2FinTipStep
import IGBlueprint.Lib.N40_1FinPre

/-!
# Node 47.2, the single step with a fresh field

`Fresh Q k R v g` (node 40.1): given the observation `R`, the field `g` has the law of the word `v R`.
`fibre_of_fresh`: the conditional laws. `step_fresh`: the single step, when on an event `A` of the retained
history the retained history is a function of the observation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N42_1Fin (turnW)
open IGBlueprint.Lib.N40_1Fin (Fresh fk)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ} {A : Set Ω}

/-- A function of the observation is constant in its conditional laws. -/
theorem ae_eq_fibre {D W : Type} [MeasurableSpace D] [MeasurableSpace W] [MeasurableSpace.CountablySeparated W]
    {d : Ω → D} (hd : Measurable d) {q : D → W} (hq : Measurable q) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, q (d ω) = q (d ω₀) := by
  obtain ⟨S, hSc, hSm, hsep⟩ := exists_countable_separating W MeasurableSet univ
  have h1 : ∀ᵐ ω₀ ∂P, ∀ s ∈ S, (q (d ω₀) ∈ s → ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, q (d ω) ∈ s) ∧
      (q (d ω₀) ∈ sᶜ → ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, q (d ω) ∈ sᶜ) :=
    (ae_ball_iff hSc).2 fun s hs =>
      (Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hd.comap_le ⟨q ⁻¹' s, hq (hSm s hs), rfl⟩).and
        (Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hd.comap_le ⟨q ⁻¹' sᶜ, hq (hSm s hs).compl, rfl⟩)
  filter_upwards [h1] with ω₀ a1
  have a2 : ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, ∀ s ∈ S, q (d ω) ∈ s ↔ q (d ω₀) ∈ s :=
    (ae_ball_iff hSc).2 fun s hs => by
      by_cases h : q (d ω₀) ∈ s
      · filter_upwards [(a1 s hs).1 h] with ω b1
        exact iff_of_true b1 h
      · filter_upwards [(a1 s hs).2 h] with ω b1
        exact iff_of_false b1 h
  filter_upwards [a2] with ω b1
  exact hsep _ trivial _ trivial b1

/-- **The conditional laws of a fresh field.** -/
theorem fibre_of_fresh {D : Type} [MeasurableSpace D] {d : Ω → D} (hd : Measurable d) {A' : Set D}
    (hA' : MeasurableSet A') (hA : A = d ⁻¹' A') {v : D → Word} {g : Ω → HField} (hg : Measurable g)
    (h : Fresh (P.restrict A) k d v g) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ A → (condExpKernel P (observed d) ω₀).map g = (v (d ω₀)).field k := by
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have hAm : MeasurableSet A := hA ▸ hd hA'
  have e1 : (P.restrict A).map d = (P.map d).restrict A' := by rw [Measure.restrict_map hd hA', hA]
  have h1 : (P.map d).restrict A' ⊗ₘ condDistrib g d P = (P.map d).restrict A' ⊗ₘ fk k v h.mv := by
    rw [← e1, ← h.law]
    refine Measure.ext_prod fun {S T} hS hT => ?_
    have h2 : (P.map d ⊗ₘ condDistrib g d P) ((S ∩ A') ×ˢ T) = P.map (fun ω => (d ω, g ω)) ((S ∩ A') ×ˢ T) := by
      rw [compProd_map_condDistrib hd.aemeasurable]
      exact hg.aemeasurable
    rw [Measure.compProd_apply_prod (hS.inter hA') hT, Measure.map_apply (hd.prodMk hg) ((hS.inter hA').prod hT)] at h2
    rw [Measure.compProd_apply_prod hS hT, e1, Measure.restrict_restrict hS, h2,
      Measure.map_apply (hd.prodMk hg) (hS.prod hT), Measure.restrict_apply ((hd.prodMk hg) (hS.prod hT))]
    congr 1
    ext ω
    rw [hA]
    simp only [mem_preimage, mem_prod, mem_inter_iff]
    tauto
  have h3 := Kernel.ae_eq_of_compProd_eq h1
  rw [← e1] at h3
  have h4 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → condDistrib g d P (d ω₀) = (v (d ω₀)).field k :=
    (ae_restrict_iff' hAm).1 (ae_of_ae_map hd.aemeasurable h3)
  have h5 : ∀ᵐ ω₀ ∂P, ∀ s : Finset ℕ, condDistrib g d P (d ω₀) (AeFactor.piGen HField s) =
      (condExpKernel P (observed d) ω₀).map g (AeFactor.piGen HField s) := ae_all_iff.2 fun s => by
    have hs := AeFactor.measurableSet_piGen (Y := HField) s
    filter_upwards [condDistrib_apply_ae_eq_condExpKernel_map (μ := P) hg hd hs] with ω₀ a1
    rw [a1, Kernel.map_apply _ hg]
    rfl
  filter_upwards [h4, h5] with ω₀ a1 a2 a3
  have := N7_1F.isProb_word k (v (d ω₀))
  rw [← a1 a3]
  have : IsProbabilityMeasure ((condExpKernel P (observed d) ω₀).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  exact (AeFactor.ext_piGen a2).symm

open scoped Classical in
/-- **The single step with a fresh field.** On the event `A` of the retained history `r`, the retained history is a
function `F` of the observation `R`, and given `R` the field `X` with the height of the angle `ℓ` has the law of the
word `v R`. -/
theorem step_fresh (hk : flowing k) {𝓡 S : Type} [MeasurableSpace 𝓡] [MeasurableSpace S] {R : Ω → 𝓡} {v : 𝓡 → Word}
    {X : Ω → HField} {ℓ θ : ℝ} (hA : MeasurableSet A)
    (h : Fresh (P.restrict A) k R v fun ω => shift (X ω) (ℓ * chi k)) (ho : ∀ᵐ ω ∂P, ω ∈ A → (v (R ω)).ordered)
    {r : Ω → S} (hr : Measurable r) {A' : Set S} (hA' : MeasurableSet A') (hAr : A = r ⁻¹' A')
    {F : 𝓡 → S} (hF : Measurable F) (hFr : ∀ᵐ ω ∂P, ω ∈ A → r ω = F (R ω))
    {E : Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} (hE : Measurable E)
    (h1 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → ∃ (b' : ℝ → ℝ) (J' : Finset ℝ) (h' : Ω → HField),
      (∀ᵐ ω ∂condExpKernel P (observed r) ω₀, ω ∈ A → h' ω = X ω) ∧
        IsFlowLineDriver k b' J' θ (condExpKernel P (observed r) ω₀) h' (fun t ω => (E ω).1 t) fun ω => (E ω).2) :
    ∀ᵐ ω ∂P, ω ∈ A → Agree k (E ω) (turnW k (v (R ω)) (θ - ℓ)) (shift (X ω) (θ * chi k)) := by
  obtain ⟨ω₁⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  -- the observation, defined everywhere
  set R' := h.mR.mk R with hR'
  have hRm : Measurable R' := h.mR.measurable_mk
  have hRe : ∀ᵐ ω ∂P, ω ∈ A → R ω = R' ω := (ae_restrict_iff' hA).1 h.mR.ae_eq_mk
  set d : Ω → Bool × 𝓡 := fun ω => (decide (ω ∈ A), R' ω) with hd
  have hdm : Measurable d := (measurable_to_bool (by convert hA using 1; ext ω; simp)).prodMk hRm
  have hB : MeasurableSet {p : Bool × 𝓡 | p.1 = true} := measurable_fst (measurableSet_singleton true)
  have hAd : A = d ⁻¹' {p | p.1 = true} := by ext ω; simp [hd]
  -- the field, defined everywhere
  have hXm : AEMeasurable X (P.restrict A) := by
    have h2 := (N42_1Fin.measurable_shift (-(ℓ * chi k))).comp_aemeasurable h.mg
    refine h2.congr (ae_of_all _ fun ω => ?_)
    show shift (shift (X ω) _) _ = X ω
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  set Y := hXm.mk X with hY
  have hYm : Measurable Y := hXm.measurable_mk
  have hYe : ∀ᵐ ω ∂P, ω ∈ A → X ω = Y ω := (ae_restrict_iff' hA).1 hXm.ae_eq_mk
  -- the fresh field with the angle `θ`
  have hv := h.mv
  have f1 : Fresh (P.restrict A) k d (fun p => turnW k (v p.2) (θ - ℓ)) fun ω => shift (Y ω) (θ * chi k) := by
    have f2 := (h.turn hk (θ - ℓ)).comp (ψ := fun x => (true, x)) (measurable_const.prodMk measurable_id)
      (v' := fun p => turnW k (v p.2) (θ - ℓ)) (N42_1Fin.measurable_turnW (hv.comp measurable_snd) k measurable_const)
      (ae_of_all _ fun ω => rfl)
    refine (f2.congrR ((ae_restrict_iff' hA).2 ?_)).congr ((ae_restrict_iff' hA).2 ?_)
    · filter_upwards [hRe] with ω a1 a2
      show ((true, R ω) : Bool × 𝓡) = (decide (ω ∈ A), R' ω)
      rw [a1 a2, decide_eq_true a2]
    · filter_upwards [hYe] with ω a1 a2
      show shift (shift (X ω) (ℓ * chi k)) ((θ - ℓ) * chi k) = shift (Y ω) (θ * chi k)
      rw [N25_2Pin.shift_shift, ← a1 a2, ← add_mul, add_sub_cancel]
  have hYs : Measurable fun ω => shift (Y ω) (θ * chi k) := (N42_1Fin.measurable_shift _).comp hYm
  have hvm : Measurable fun ω => turnW k (v (d ω).2) (θ - ℓ) :=
    N42_1Fin.measurable_turnW (hv.comp (measurable_snd.comp hdm)) k measurable_const
  have hK : Knows (observed r) (observed d) P A := by
    refine Knows.of_factor hA' (ae_of_all _ fun ω => congrFun hAr ω) hB (ae_of_all _ fun ω => congrFun hAd ω)
      (F := fun p => F p.2) (hF.comp measurable_snd) ?_
    filter_upwards [hFr, hRe] with ω a1 a2 a3
    rw [a1 a3, a2 a3]
  have h3 := step (X := Y) (v := fun ω => turnW k (v (d ω).2) (θ - ℓ)) (θ := θ) hk hr.comap_le hdm.comap_le hK hE
    hYm.aemeasurable hvm.aemeasurable (by
      filter_upwards [h1, hK.ae_mem hr.comap_le, CondKernelAe.ae_ae_condExpKernel (m := observed r) hYe]
        with ω₀ a1 a2 a3 a4
      obtain ⟨b', J', h', e, hF⟩ := a1 a4
      refine ⟨b', J', h', ?_, hF⟩
      filter_upwards [e, a2 a4, a3] with ω c1 c2 c3
      rw [c1 c2, c3 c2]) (by
      have h4 : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (observed d) ω₀,
          turnW k (v (d ω).2) (θ - ℓ) = turnW k (v (d ω₀).2) (θ - ℓ) :=
        ae_eq_fibre hdm (N42_1Fin.measurable_turnW (hv.comp measurable_snd) k measurable_const)
      filter_upwards [fibre_of_fresh hdm hB hAd hYs f1, h4, ho, hRe] with ω₀ a1 a2 a3 a4 a5
      refine ⟨N42_1Fin.turnW_ordered ?_ _, a2, a1 a5⟩
      show (v (R' ω₀)).ordered
      rw [← a4 a5]
      exact a3 a5)
  filter_upwards [h3, hYe, hRe] with ω a1 a2 a3 a4
  have a5 := a1 a4
  rw [← a2 a4, show (d ω).2 = R ω from (a3 a4).symm] at a5
  exact a5

end IGBlueprint.Lib.N47_2FinTip
