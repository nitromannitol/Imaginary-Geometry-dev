import MoT.S13C1
import MoT.SRO4
import MoT.S15O1C
import MoT.Anc13Def

/-!
# 13.S1, part F: what almost every chain with two rays has in each bead
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13S1

open MoT.Anc

variable {γ : ℝ}

/-- The two rays: simple chords, each pasted into the components of the other one. -/
def TwoRays (c : Fin 2 → Curve) : Prop :=
  N5_3Fin.Good (c 0) ∧ N5_3Fin.Good (c 1) ∧ Pasted (c 0) (c 1) .right ∧ Pasted (c 1) (c 0) .left

theorem ae_twoRays (hγ : γ ∈ Ioo 0 2) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) : ∀ᵐ c ∂fanLaw γ v, TwoRays c := by
  have := S13F.prob_fan hγ (∑ i, v i)
  have hx := S13F.pos_mem hv
  have hF : Measurable fun (h : HField) (j : Fin 2) => S13F.ray γ (∑ i, v i) (S13F.pos v j) h :=
    measurable_pi_iff.2 fun j => S13F.measurable_ray hγ (hx j)
  have h01 : (0 : Fin 2) < 1 := by decide
  have h1 : ∀ᵐ c ∂fanLaw γ v, Pasted (c 1) (c 0) .left := by
    rw [S13F.fanLaw_eq, S13F.raysLaw]
    have hm := (((measurable_pi_apply 1).prodMk (measurable_pi_apply 0)) (N5_3.measurable_ordinary_pasted .left) :
      MeasurableSet {c : Fin 2 → Curve | (c 1, c 0) ∈ _})
    have h := (ae_map_iff hF.aemeasurable hm).2
      (S13F.ae_ordinary hγ (hx 1) hx .left 0 (S13F.pos_strictMono hv h01))
    exact h.mono fun c hc => hc.2.2
  filter_upwards [S13C1.fan_good hγ v hv, h1] with c h2 h3
  exact ⟨h2.1 0, h2.1 1, h2.2 0 1 h01, h3⟩

/-- What almost every fan has, the fans in all beads have. (Also in `Sk13JoinA`, which must not be imported here.) -/
theorem ae_beads (hγ : γ ∈ Ioo 0 2) {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] {p : (Fin n → Curve) → Prop} (hp : ∀ᵐ c ∂fanLaw γ v, p c) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∀ i l h c, r i = some (l, h, c) → p c := by
  have := (SRO4.fanLaw_spec hγ v hv).2.1
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hp
  have hC : ∀ i : ℕ, ∀ᵐ x ∂ρ.prod (Measure.infinitePi fun _ : ℕ => asProb (fanLaw γ v)), x.2 i ∉ N := fun i => by
    have h1 : (ρ.prod (Measure.infinitePi fun _ : ℕ => asProb (fanLaw γ v))).map (fun x => x.2 i) = fanLaw γ v := by
      have h2 : (fun x : RawChain HField × (ℕ → Fin n → Curve) => x.2 i) = (fun c => c i) ∘ Prod.snd := rfl
      rw [h2, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, asProb_eq]
    have h3 : ∀ᵐ c ∂fanLaw γ v, c ∉ N := by rw [ae_iff]; simpa using h0
    rw [← h1] at h3
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_snd).aemeasurable h3
  let s : ℕ → Set (Option (ℝ × HField × (Fin n → Curve))) := fun _ => {o | ∀ q, o = some q → q.2.2 ∉ N}
  have hs : ∀ i, MeasurableSet (s i) := fun i => by
    have h1 : (s i)ᶜ = some '' {q : ℝ × HField × (Fin n → Curve) | q.2.2 ∈ N} := by
      ext o
      constructor
      · intro h
        by_contra h'
        exact h fun q e hq => h' ⟨q, hq, e.symm⟩
      · rintro ⟨q, hq, rfl⟩ h; exact h q rfl hq
    exact MeasurableSet.of_compl (h1 ▸ MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, (measurable_snd.comp measurable_snd) hNm, rfl⟩))
  have h2 : ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∀ i, r i ∈ s i := by
    refine ae_all_iff.2 fun i => ?_
    unfold decorate
    refine (ae_map_iff MoT.S15O1.measurable_attach.aemeasurable ((measurable_pi_apply i) (hs i))).2 ?_
    filter_upwards [hC i] with x hx q hq
    obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact hx
  filter_upwards [h2] with r hr i l h c e
  by_contra h'
  exact hr i _ e (hN h')

end MoT.S13S1
