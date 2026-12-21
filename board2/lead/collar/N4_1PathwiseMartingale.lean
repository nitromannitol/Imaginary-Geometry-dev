import MathFin.Probability.Martingales.MartingaleSetIntegral
import IGBlueprint.Lib.N4_1TradeSquare
import IGBlueprint.Lib.N4_1TradeConvergence
import IGBlueprint.Lib.N4_1TradeLimitMeasure

/-! Bounded stopped observables admit random pathwise Taylor constants.
Predictable trades have uniform second moments, which turns the
pathwise identification in probability into martingale identities. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart N2_2Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem trade_memLp {s t : ℝ≥0} {K L : ℝ} (hm : Martingale M 𝓕 P)
    (hM : ∀ u ω, |M u ω| ≤ K) (hd : StronglyAdapted 𝓕 D) (hD : ∀ u ω, |D u ω| ≤ L)
    (n : ℕ) : MemLp (trade M D s t n) 2 P := by
  let u := grid s t n
  have hm' (r) : MemLp (M r) 2 P :=
    MemLp.of_bound ((hm.stronglyAdapted r).mono (𝓕.le r)).aestronglyMeasurable K
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hM r ω)
  exact memLp_finsetSum _ fun i _ => memLp_bdd_mul (hd (u i)) (hD (u i))
    ((hm' (u (i+1))).sub (hm' (u i)))

set_option maxHeartbeats 500000 in
theorem martingale_of_pathwise_trades {α : ℝ → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hm : Martingale M 𝓕 P) (hk : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous (M · ω))
    (hQ : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hqK : ∀ t ω, |Q t ω| ≤ K)
    (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hg : StronglyAdapted 𝓕 G) (hgK : ∀ t ω, |G t ω| ≤ K)
    (h : ∀ᵐ ω ∂P, ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ ControlledTrades M Q D H G C B ω) :
    Martingale G 𝓕 P := by
  have hgLp (u) : MemLp (G u) 2 P := MemLp.of_bound ((hg u).mono (𝓕.le u)).aestronglyMeasurable K
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hgK u ω)
  have hi (u) : Integrable (G u) P := (hgLp u).integrable (by norm_num)
  refine martingale_iff_setIntegral_eq.2 ⟨hg,hi,?_⟩
  intro s t hst A hA
  let U := trade M D s t
  let V := trade Q H s t
  let Z := fun ω => G t ω-G s ω
  let E := fun n ω => Z ω-(U n ω+V n ω)
  have hU (n) : MemLp (U n) 2 P := trade_memLp hm hk hd hdK n
  have hV (n) : MemLp (V n) 2 P := trade_memLp hq hqK hh hhK n
  have hZ : MemLp Z 2 P := (hgLp t).sub (hgLp s)
  have hE (n) : MemLp (E n) 2 P := hZ.sub ((hU n).add (hV n))
  have he (n) : Measurable (E n) :=
    (((hg t).mono (𝓕.le t)).measurable.sub ((hg s).mono (𝓕.le s)).measurable).sub
      ((trade_measurable hm.stronglyAdapted hd n).add (trade_measurable hq.stronglyAdapted hh n))
  have hsq (n) : Integrable (fun ω => E n ω^2) P := (hE n).integrable_sq
  have hb (n) : ∫ ω, E n ω^2 ∂P ≤ 3*((2*K)^2+2*K^2*K^2) := by
    have h₁ : ∫ ω, Z ω^2 ∂P ≤ (2*K)^2 := by
      calc
        _ ≤ ∫ _ : Ω, (2*K)^2 ∂P := integral_mono hZ.integrable_sq (integrable_const _) fun ω =>
          sq_le_sq.2 (by rw [abs_of_nonneg (by positivity : 0 ≤ 2*K),two_mul]; exact (abs_sub _ _).trans (add_le_add (hgK t ω) (hgK s ω)))
        _ = _ := by simp
    have h₂ : ∫ ω, U n ω^2 ∂P ≤ K^2*K^2 := integral_trade_sq_le (s := s) (t := t) hK hK hm hk hd hdK n
    have h₃ : ∫ ω, V n ω^2 ∂P ≤ K^2*K^2 := integral_trade_sq_le (s := s) (t := t) hK hK hq hqK hh hhK n
    have hI := hZ.integrable_sq.add ((hU n).integrable_sq.add (hV n).integrable_sq)
    calc
      _ ≤ ∫ ω, 3*(Z ω^2+(U n ω^2+V n ω^2)) ∂P := integral_mono (hsq n) (hI.const_mul _) (fun ω => by
        dsimp [E]
        nlinarith [sq_nonneg (Z ω+U n ω),sq_nonneg (Z ω+V n ω),sq_nonneg (U n ω-V n ω)])
      _ = 3*((∫ ω, Z ω^2 ∂P)+((∫ ω, U n ω^2 ∂P)+∫ ω, V n ω^2 ∂P)) := by
        rw [integral_const_mul]
        congr 1
        calc
          _ = (∫ ω, Z ω^2 ∂P)+∫ ω, U n ω^2+V n ω^2 ∂P :=
            integral_add hZ.integrable_sq ((hU n).integrable_sq.add (hV n).integrable_sq)
          _ = _ := by rw [integral_add (hU n).integrable_sq (hV n).integrable_sq]
      _ ≤ _ := by linarith
  have hconv := trade_error_in_measure hm hk hc hQ hq hα0 hαK hαm hd hh hg hst h
  have hl := integral_abs_tendsto_zero_of_sq_bound (K := 3*((2*K)^2+2*K^2*K^2))
    (by positivity) he (fun n => (hE n).integrable (by norm_num)) hsq hb hconv
  let ξ := A.indicator (fun _ => (1:ℝ))
  have hξ : StronglyMeasurable[𝓕 s] ξ := (measurable_const.indicator hA).stronglyMeasurable
  have hξb : ∀ ω, |ξ ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ A <;> simp [ξ,h]
  have hu (n) := trade_zero hm hd hdK hst hξ hξb n
  have hv (n) := trade_zero hq hh hhK hst hξ hξb n
  let F := fun ω => ξ ω*Z ω
  have hf : Integrable F P :=
    ((hi t).sub (hi s)).bdd_mul (hξ.mono (𝓕.le s)).aestronglyMeasurable (.of_forall hξb)
  have hz : |∫ ω, F ω ∂P| ≤ 0 := by
    apply ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    have hEq : (∫ ω, F ω ∂P) = ∫ ω, F ω-(ξ ω*U n ω+ξ ω*V n ω) ∂P := by
      symm
      calc
        _ = (∫ ω, F ω ∂P)-∫ ω, ξ ω*U n ω+ξ ω*V n ω ∂P :=
          integral_sub hf ((hu n).1.add (hv n).1)
        _ = (∫ ω, F ω ∂P)-((∫ ω, ξ ω*U n ω ∂P)+∫ ω, ξ ω*V n ω ∂P) := by
          rw [integral_add (hu n).1 (hv n).1]
        _ = _ := by
          change _ - ((∫ ω, ξ ω*trade M D s t n ω ∂P)+(∫ ω, ξ ω*trade Q H s t n ω ∂P)) = _
          rw [(hu n).2,(hv n).2,zero_add,sub_zero]
    rw [hEq]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hf.sub ((hu n).1.add (hv n).1)).abs ((hE n).integrable (by norm_num)).abs fun ω => ?_)
    dsimp [F,E]
    rw [← mul_add,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hξb ω)
  have hz' := abs_nonpos_iff.mp hz
  have heq : F = A.indicator Z := by
    funext ω
    by_cases h : ω ∈ A <;> simp [F,ξ,h]
  rw [heq,integral_indicator (𝓕.le s A hA)] at hz'
  change (∫ ω in A, G t ω-G s ω ∂P) = 0 at hz'
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at hz'
  exact hz'.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.martingale_of_pathwise_trades
