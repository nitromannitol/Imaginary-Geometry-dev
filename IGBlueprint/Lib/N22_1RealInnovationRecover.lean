import IGBlueprint.Lib.N22_1RealInnovationRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 QuantumZipper.RS

/-- The vanishing initial mean difference persists whenever the future
difference can be read from the initial record and the completed
Brownian innovation. A Borel version suffices for the conditional
expectation argument. -/
theorem real_innovation_recover_zero {Ω H : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Filtration ℝ≥0 mΩ) (B : ℝ≥0→Ω→ℝ) (D : ℝ≥0→Ω→ℝ)
    (hc : ∀ s t,s≤t→Measurable[G t] (realIncrement B s t))
    (hd : ∀ u,StronglyMeasurable[G u] (D u)) (hi : ∀ u,Integrable (D u) P)
    (hind : ∀ s t,s≤t→Indep (observed (realIncrement B s t)) (G s) P)
    (hstep : ∀ s t,s≤t→condExp (G s⊔observed (realIncrement B s t)) P (D t)=ᵐ[P] D s)
    (hB : ∀ x,Continuous (B · x)) {s t : ℝ≥0} (hst : s≤t)
    {A : Ω→H} (hA : Measurable[G s] A) (F : H×CPath→ℝ) (hF : Measurable F)
    (hD : let X (u : ℝ≥0) (x : Ω) := B (min (s+u) t) x-B s x
      let hX (x : Ω) : Continuous (X · x) :=
        ((hB x).comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
      D t=ᵐ[P] fun x=>F (A x,toCPath X hX x))
    (hzero : D s=ᵐ[P] 0) : D t=ᵐ[P] 0 := by
  let E := allRealInnovation G B s t
  let X (u : ℝ≥0) (x : Ω) := B (min (s+u) t) x-B s x
  let hX (x : Ω) : Continuous (X · x) :=
    ((hB x).comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
  let Z (x : Ω) := F (A x,toCPath X hX x)
  have hZ : StronglyMeasurable[E] Z :=
    (hF.comp ((hA.mono le_sup_left le_rfl).prodMk
      (@measurable_real_innovation_path Ω mΩ G B hB s t hst))).stronglyMeasurable
  have hE : E ≤ mΩ := by
    apply sup_le (G.le s)
    apply iSup_le
    intro u
    exact ((hc s u u.2.1).mono (G.le _) le_rfl).comap_le
  have hZi : Integrable Z P := (hi t).congr hD
  have h := @allRealInnovation_condExp Ω mΩ P _ G B D hc hd hi hind hstep s t hst
  have hCE : P[D t|E]=ᵐ[P] Z :=
    (condExp_congr_ae (m:=E) hD).trans
      (ae_of_all _ fun x=>by rw [condExp_of_stronglyMeasurable hE hZ hZi])
  exact hD.trans (hCE.symm.trans (h.trans hzero))

end IGBlueprint.Lib.N22_1
