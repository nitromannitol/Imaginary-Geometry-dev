import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N27_3FinStage

/-!
# Node 28.2, piece P6: samples of the gate with a property which depends on the record

`exists_sample_rec`: `N27_3Fin.exists_sample` with a measurable set of pairs of a record and a gate field in place of
a set of gate fields. `records_at`: the records at a fixed time are functions of the records stopped at the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P6

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_3K1 (Dom)

attribute [-instance] curveTopology

/-- **A sample of the gate for almost every field, with a property depending on the record.** -/
theorem exists_sample_rec {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}
    (hk : flowing k) {U : Window} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {R : Ω → Fin 2 → Rcd}
    {M : Ω → Fld U} {K : (Fin 2 → Rcd) × Fld U → Measure (Fld U)} (hK : Given P (fun x => (R x, M x)) h K)
    (hR : ∀ᵐ x ∂P, ∀ i, hol (R x i).2 = (R x i).2.trace (R x i).1)
    {Φ : (Fin 2 → Rcd) → ℂ → ℂ} (hΦ : ∀ u, Measurable fun r => Φ r u) {G : Set (Fin 2 → Rcd)}
    {a : (Fin 2 → Rcd) → ℂ → ℝ} {Ob : Window} (hObH : Ob ≤ hWin)
    {𝒳 : (Fin 2 → Rcd) × Fld U → Fld Ob}
    (hX : Measurable 𝒳) (hXe : ∀ s ∈ G, ∀ f, 𝒳 (s, f) = coordField Ob (Φ s) (a s) (chi k) f)
    {b : Steps} (hb : b.valid) {T : Set HField} (hT : ∀ᵐ h₀ ∂b.law, h₀ ∈ T)
    {W : Set ((Fin 2 → Rcd) × HField)} (hW : MeasurableSet W) (xr α : Fin 2 → ℝ)
    (D' D : Fin 2 → Set ℂ) {Ψ : Fin 2 → Rcd × (Ix → ℝ) → Cd} (hΨ : ∀ i, Measurable (Ψ i)) :
    ∀ᵐ x ∂P, R x ∈ G →
      (K (R x, M x)).map (coordField Ob (Φ (R x)) (a (R x)) (chi k)) ≪ b.law.map (restrictField Ob) →
      (∀ᵐ h₀ ∂b.law, Says k (U := U) z θ Ob b xr α D' D Ψ (Φ (R x)) (a (R x)) (R x) h₀) →
      (∀ᵐ h₀ ∂b.law, (R x, h₀) ∈ W) → ∃ h₀ ∈ T, (R x, h₀) ∈ W ∧ coordField Ob (Φ (R x)) (a (R x)) (chi k) (h x) = restrictField Ob h₀ ∧
        ∀ i, Esc (xr i) (fun u => Φ (R x) u - z i) (D' i) (b.line k (xr i) (α i) h₀) ∧
          kode (fun u => Φ (R x) u - z i) (D' i) (b.line k (xr i) (α i) h₀) =
            Ψ i (R x i, readF (around U (z i)) (D i) ((R x i).2.trace (R x i).1)
              (moveField (around U (z i)) (z i) (θ i * chi k) (h x))) := by
  have hP := N42_1Fin.prob_law hk hb
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld Ob) := LQGMetric.standardBorelSpace_distOn Ob
  -- the almost sure properties, on a measurable set
  obtain ⟨T', hT'T, hT'm, hT'⟩ : ∃ T' ⊆ T, MeasurableSet T' ∧ ∀ᵐ h₀ ∂b.law, h₀ ∈ T' := by
    refine ⟨(toMeasurable b.law Tᶜ)ᶜ, fun w hw => ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · by_contra h; exact hw (subset_toMeasurable _ _ h)
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not, ofPred_mem_eq]
      rw [measure_toMeasurable]; exact hT
  have hline := fun i => measurable_line hk b (xr i) (α i)
  have hΦ' : ∀ i u, Measurable fun s : ((Fin 2 → Rcd) × Fld U) × Fld U => Φ s.1.1 u - z i := fun i u =>
    ((hΦ u).comp (measurable_fst.comp measurable_fst)).sub_const _
  -- the reading of the field, measurable in the record and the field
  let rdg : Fin 2 → ((Fin 2 → Rcd) × Fld U) × Fld U → Cd := fun i s =>
    Ψ i (s.1.1 i, readF (around U (z i)) (D i) (hol (s.1.1 i).2)
      (moveField (around U (z i)) (z i) (θ i * chi k) s.2))
  have hrec : ∀ i, Measurable fun s : ((Fin 2 → Rcd) × Fld U) × Fld U => s.1.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hrdg : ∀ i, Measurable (rdg i) := fun i => by
    refine (hΨ i).comp ((hrec i).prodMk ?_)
    exact measurable_readF ((N28_2Fin.measurable_moveField fun w hw => N25_1Fin.mem_around.1 hw).comp measurable_snd)
      fun C hC => (measurable_snd.comp (hrec i)) (meas_hol hC)
  let B : Fin 2 → Set ((((Fin 2 → Rcd) × Fld U) × Fld U) × HField) := fun i =>
    {w | Esc (xr i) (fun u => Φ w.1.1.1 u - z i) (D' i) (b.line k (xr i) (α i) w.2)} ∩
      {w | kode (fun u => Φ w.1.1.1 u - z i) (D' i) (b.line k (xr i) (α i) w.2) = rdg i w.1}
  have hB : ∀ i, MeasurableSet (B i) := fun i => by
    refine (measurable_esc (hΦ' i) (xr i) (D' i) (hline i)).inter ?_
    have h1 := measurable_kode (hΦ' i) (D' i) (hline i)
    have h2 : Measurable fun w : (((Fin 2 → Rcd) × Fld U) × Fld U) × HField => rdg i w.1 :=
      (hrdg i).comp measurable_fst
    have h3 : {w : (((Fin 2 → Rcd) × Fld U) × Fld U) × HField |
        kode (fun u => Φ w.1.1.1 u - z i) (D' i) (b.line k (xr i) (α i) w.2) = rdg i w.1} =
        ⋂ c : ℚ × ℚ × ℚ, {w | kode (fun u => Φ w.1.1.1 u - z i) (D' i) (b.line k (xr i) (α i) w.2) c ↔
          rdg i w.1 c} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h c => by rw [h], fun h => funext fun c => propext (h c)⟩
    rw [h3]
    exact MeasurableSet.iInter fun c => measurableSet_setOfPred.2
      (((measurable_pi_apply c).comp h1).iff ((measurable_pi_apply c).comp h2))
  let A : Set ((((Fin 2 → Rcd) × Fld U) × Fld U) × HField) := ((Prod.snd ⁻¹' T') ∩
    (fun w => (w.1.1.1, w.2)) ⁻¹' W) ∩ ⋂ i, B i
  have hA : MeasurableSet A := ((measurable_snd hT'm).inter (((measurable_fst.comp
    (measurable_fst.comp measurable_fst)).prodMk measurable_snd) hW)).inter (MeasurableSet.iInter hB)
  have key := exists_ref hK (𝒳 := fun s => 𝒳 (s.1.1, s.2)) (hX.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)) (Q := b.law)
    (show Measurable (restrictField Ob : HField → Fld Ob) from N2_3R.measurable_restrictField hObH) hA
    (p := fun x => R x ∈ G ∧
      (K (R x, M x)).map (coordField Ob (Φ (R x)) (a (R x)) (chi k)) ≪ b.law.map (restrictField Ob) ∧
      (∀ᵐ h₀ ∂b.law, Says k (U := U) z θ Ob b xr α D' D Ψ (Φ (R x)) (a (R x)) (R x) h₀) ∧
      ∀ᵐ h₀ ∂b.law, (R x, h₀) ∈ W) (by
        filter_upwards [hR] with x hx ⟨h1, h2, h3, hw⟩
        refine ⟨?_, ?_⟩
        · rw [show (fun f => 𝒳 ((R x, M x).1, f)) = coordField Ob (Φ (R x)) (a (R x)) (chi k) from
            funext fun f => hXe _ h1 f]
          exact h2
        · filter_upwards [hT', h3, hw] with h₀ h4 h5 h7 f hf
          refine ⟨⟨h4, h7⟩, mem_iInter.2 fun i => ⟨(h5 i).1, ?_⟩⟩
          have h6 := (h5 i).2 f ((hXe _ h1 f).symm.trans hf)
          show _ = Ψ i (R x i, readF _ _ (hol (R x i).2) _)
          rw [hx i]; exact h6)
  filter_upwards [key, hR] with x hx hx' h1 h2 h3 hw
  obtain ⟨h₀, h4, h5, h6'⟩ := hx ⟨h1, h2, h3, hw⟩
  have h6 := fun i => mem_iInter.1 h6' i
  refine ⟨h₀, hT'T h5.1, h5.2, (hXe _ h1 _).symm.trans h4.symm, fun i => ⟨(h6 i).1, ?_⟩⟩
  have h7 : kode (fun u => Φ (R x) u - z i) (D' i) (b.line k (xr i) (α i) h₀) =
    Ψ i (R x i, readF _ _ (hol (R x i).2) _) := (h6 i).2
  rw [h7, hx' i]

/-- **The records at a fixed time are measurable.** After the exit from the window the ray does not move. -/
theorem records_at {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ}
    {z : ℂ} {θ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray} (hp : Dom U m)
    (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ) (σ : ℝ) :
    ∀ᵐ x ∂P, (γ x n).absolute σ = (rcdAt (capT (exhauster (around U z) n) σ) (γ x n)).2 := by
  obtain ⟨h1, h2, h3⟩ := stage_law hk hp hs n
  have h4 := (own_law hk h2 h3 σ).2.2.2.1
  rw [← h1.2] at h4
  filter_upwards [ae_of_ae_map h1.1 h4] with x hx
  have h5 : (γ x n).absolute ((γ x n).exitTime (exhauster (around U z) n)) = γ x n := hx.1.fixed
  show (γ x n).absolute σ = (γ x n).absolute (min σ ((γ x n).exitTime (exhauster (around U z) n)))
  rcases le_total σ ((γ x n).exitTime (exhauster (around U z) n)) with h6 | h6
  · rw [min_eq_left h6]
  · rw [min_eq_right h6]
    have h7 := N22_1Fin.absolute_absolute_min (γ x n) σ ((γ x n).exitTime (exhauster (around U z) n))
    rwa [h5, min_eq_right h6] at h7

end IGBlueprint.Lib.N28_2P6
