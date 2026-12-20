import IGBlueprint.Lib.N35_2Contraction
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.ConditionalExpectation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint InteractingSLE

/-- Any positive Gaussian-probability unit increment event occurs
infinitely often along the integer grid, using the actual filtered
Brownian conditional probabilities. -/
theorem ae_unit_increment_frequent {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) {A : Set ℝ} (hA : MeasurableSet A)
    (hpos : 0 < gaussianReal 0 1 A) :
    ∀ᵐ x ∂P, ∀ N : ℕ, ∃ n ≥ N, B ((n:ℝ≥0)+1) x-B n x ∈ A := by
  let G : Filtration ℕ mΩ := ⟨fun n => F n,fun i j hij => F.mono (by exact_mod_cast hij),fun n => F.le n⟩
  let s : ℕ → Set Ω := fun n => if n = 0 then ∅ else {x | B n x-B (n-1) x ∈ A}
  have hsm (n : ℕ) : MeasurableSet[G n] (s n) := by
    cases n with
    | zero => simp [s]
    | succ n =>
      have he : s (n+1) = {x | B ((n:ℝ≥0)+1) x-B n x ∈ A} := by ext x; simp [s,Nat.cast_succ]
      rw [he]
      change MeasurableSet[F ((n+1:ℕ):ℝ≥0)] {x | B ((n:ℝ≥0)+1) x-B n x ∈ A}
      rw [Nat.cast_add,Nat.cast_one]
      have h1 : Measurable[F ((n:ℝ≥0)+1)] (B ((n:ℝ≥0)+1)) := hB.2.1 _
      have h2 : Measurable[F ((n:ℝ≥0)+1)] (B n) := (hB.2.1 n).mono (F.mono (le_self_add : (n:ℝ≥0) ≤ (n:ℝ≥0)+1)) le_rfl
      exact (h1.sub h2) hA
  let c := (gaussianReal 0 1 A).toReal
  have hc : 0 < c := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hcond (n : ℕ) : condExp (G n) P ((s (n+1)).indicator (fun _ => (1:ℝ))) =ᵐ[P] fun _ => c := by
    let d := fun x => B ((n:ℝ≥0)+1) x-B n x
    have hd : Measurable d := ((hB.2.1 _).mono (F.le _) le_rfl).sub ((hB.2.1 _).mono (F.le _) le_rfl)
    have he : s (n+1) = d ⁻¹' A := by ext x; simp [s,d,Nat.cast_succ]
    have hsm' : MeasurableSet[MeasurableSpace.comap d inferInstance] (s (n+1)) := he ▸ ⟨A,hA,rfl⟩
    have hI : condExp (G n) P ((s (n+1)).indicator (fun _ => (1:ℝ))) =ᵐ[P]
        fun _ => ∫ x, (s (n+1)).indicator (fun _ => (1:ℝ)) x ∂P :=
      condExp_indep_eq hd.comap_le (G.le n) (stronglyMeasurable_const.indicator hsm') (hB.2.2 n ((n:ℝ≥0)+1) le_self_add)
    have hdLaw : P.map d = gaussianReal 0 1 := by
      have hh := (hB.1.toIsPreBrownianReal.hasLaw_sub ((n:ℝ≥0)+1) n).map_eq
      change P.map d = _ at hh
      rw [Real.nndist_eq] at hh
      simpa using hh
    have hmass : P (s (n+1)) = gaussianReal 0 1 A := by
      rw [he,←Measure.map_apply hd hA,hdLaw]
    rw [integral_indicator_const (1:ℝ) (G.le (n+1) (s (n+1)) (hsm (n+1)))] at hI
    simp only [Measure.real,hmass,smul_eq_mul,mul_one] at hI
    exact hI
  filter_upwards [ae_mem_limsup_atTop_iff (ℱ := G) P hsm,ae_all_iff.2 hcond] with x hx hce N
  have hdiv : Tendsto (fun n => ∑ k ∈ range n, (condExp (G k) P ((s (k+1)).indicator (fun _ => (1:ℝ)))) x) atTop atTop := by
    simp_rw [hce]
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact (tendsto_mul_const_atTop_of_pos hc).2 tendsto_natCast_atTop_atTop
  have hf := mem_limsup_iff_frequently_mem.1 (hx.2 hdiv)
  obtain ⟨n,hn,hsn⟩ := (frequently_atTop.1 hf) (N+1)
  have hp : 0 < n := by omega
  refine ⟨n-1,by omega,?_⟩
  have he : ((n-1:ℕ):ℝ≥0)+1 = n := by exact_mod_cast (Nat.sub_add_cancel hp)
  rw [he]
  simpa [s,hp.ne',Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hp.ne')] using hsn

end IGBlueprint.Lib.N35_2
