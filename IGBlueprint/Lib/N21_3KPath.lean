import IGBlueprint.Lib.N21_3KRead
import IGBlueprint.Lib.N21_3Mod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem continuous_kCoef_of_admissible {e : PlaneRay} (he : e.admissible) : Continuous (kCoef e) := by
  apply continuous_iff_continuousAt.2
  intro t
  exact (continuousOn_kCoef_Icc (show t-1≤t+1 by linarith) (he.2 (t+1)).1).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- A single initial conull event on which all chart coefficients can be
read by left rational limits, with exact values at every time. -/
theorem exists_kCoef_path_event {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∃ E : Set (PlanePair p),MeasurableSet[recFilt J p.ρ 0] E ∧ (∀ᵐ x∂J,x∈E) ∧
      (∀ x∈E,x.1.admissible) ∧ ∀ (S : Set (PlanePair p)), S⊆E →
        MeasurableSet[recFilt J p.ρ 0] S → ∀ t,0≤t →
        Measurable[recFilt J p.ρ t] (S.indicator (fun x=>kCoef x.1 t)) := by
  choose k hkm hke using (fun q : ℚ=>exists_kCoef_read hJ (q:ℝ))
  have hgood : ∀ᵐ x∂J,x.1.admissible ∧ ∀ q : ℚ,k q x=kCoef x.1 q := by
    filter_upwards [hJ.2.2.1,ae_all_iff.2 hke] with x hx he
    exact ⟨hx,he⟩
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  let E := Nᶜ
  have hE (x : PlanePair p) (hx : x∈E) : x.1.admissible ∧ ∀ q : ℚ,k q x=kCoef x.1 q := by
    by_contra hbad
    exact hx (hN hbad)
  refine ⟨E,(recFilt_null hNm hN0).compl,measure_eq_zero_iff_ae_notMem.1 hN0,fun x hx=>(hE x hx).1,?_⟩
  intro S hSE hS t ht
  obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hn (n : ℕ) : Measurable[recFilt J p.ρ t] (S.indicator (k (q n))) :=
    ((hkm (q n)).mono ((recFilt J p.ρ).mono (hqt n).le) le_rfl).indicator ((recFilt J p.ρ).mono ht S hS)
  letI := recFilt J p.ρ t
  apply measurable_of_tendsto_metrizable hn
  apply tendsto_pi_nhds.2
  intro x
  by_cases hx:x∈S
  · have he := hE x (hSE hx)
    have ht' := (continuous_kCoef_of_admissible he.1).continuousAt.tendsto.comp hq
    simp only [indicator_of_mem hx]
    exact ht'.congr (fun n=>by simp [Function.comp_apply,he.2])
  · simpa [hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))

end IGBlueprint.Lib.N21_3
