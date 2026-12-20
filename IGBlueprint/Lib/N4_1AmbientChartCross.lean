import IGBlueprint.Lib.N4_1LocalChartMartingales
import InteractingSLE.Spec.Coupling.WholeField3Brown

/-! Polarization of the stopped chart bracket with the original stopped
innovation. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K : ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem stopped_local_chart_cross (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => B (min t (σ ω)) ω)
        (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω - 2*H t ω*B (min t (σ ω)) ω) H G C J ω) :
    Martingale (fun t ω => G t ω * B (min t (σ ω)) ω -
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) 𝓕 P := by
  let M := fun t ω => B (min t (σ ω)) ω
  let A := fun t ω => ((min t (σ ω):ℝ≥0):ℝ)
  let J := fun t ω => ∫ u in (0:ℝ)..A t ω,D u.toNNReal ω
  let I' := fun t ω => I t ω+2*J t ω+A t ω
  let D' := fun t ω => D t ω+1
  let G' := fun t ω => G t ω+M t ω
  have hK : 0 ≤ K := by linarith
  obtain ⟨hm,hq⟩ := stopped_driver_pair hB hBc hσ
  obtain ⟨-,hG⟩ := stopped_local_chart_pair hB hBc hσ hk hσK hb hd hh hg hi
    hdK hhK hgK hiK hgc hdc hgσ hdσ hiσ hI hp
  have hA : StronglyAdapted 𝓕 A := by
    intro t
    convert ((hm.stronglyAdapted t).pow 2).sub (hq.stronglyAdapted t) using 1
    funext ω
    change A t ω = M t ω ^ 2 - (M t ω ^ 2-A t ω)
    ring
  have hDcont (ω : Ω) : Continuous fun u : ℝ => D u.toNNReal ω :=
    (hdc ω).comp continuous_real_toNNReal
  have hJ : StronglyAdapted 𝓕 J := by
    intro t
    convert WholeField.stronglyMeasurable_integral_stopWeight hσ hDcont
      (fun p => by simpa using (hd p).measurable) t using 1
    funext ω
    exact (WholeField.integral_stopWeight_mul ((hDcont ω).intervalIntegrable (μ := volume) 0 t)).symm
  have hJbound (t : ℝ≥0) (ω : Ω) : |J t ω| ≤ K^2 := by
    calc
      |J t ω| ≤ K * |A t ω-0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => D u.toNNReal ω) fun u _ => by
          simpa only [Real.norm_eq_abs] using hdK u.toNNReal ω
      _ ≤ K^2 := by
        rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg _),pow_two]
        exact mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.2 (min_le_right t (σ ω))).trans (hσK ω)) hK
  let L := 4*K+2*K^2+1
  have hKL : K ≤ L := by dsimp [L]; nlinarith
  have hadd : StronglyAdapted 𝓕 I' := fun t => ((hi t).add (stronglyMeasurable_const.mul (hJ t))).add (hA t)
  have hD' : StronglyAdapted 𝓕 D' := fun t => (hd t).add stronglyMeasurable_const
  have hG' : StronglyAdapted 𝓕 G' := fun t => (hg t).add (hm.stronglyAdapted t)
  have hI'bound (t : ℝ≥0) (ω : Ω) : |I' t ω| ≤ L := by
    change |I t ω+2*J t ω+A t ω| ≤ L
    calc
      _ ≤ (|I t ω|+|2*J t ω|)+|A t ω| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (K+2*K^2)+K := add_le_add (add_le_add (hiK t ω) ?_) ?_
      _ ≤ L := by dsimp [L]; linarith
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hJbound t ω) (by norm_num)
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (NNReal.coe_le_coe.2 (min_le_right t (σ ω))).trans (hσK ω)
  have hD'bound (t : ℝ≥0) (ω : Ω) : |D' t ω| ≤ L := by
    refine (abs_add_le _ _).trans (add_le_add (hdK t ω) (by norm_num : |(1:ℝ)| ≤ 1)) |>.trans ?_
    dsimp [L]; nlinarith
  have hG'bound (t : ℝ≥0) (ω : Ω) : |G' t ω| ≤ L := by
    refine (abs_add_le _ _).trans (add_le_add (hgK t ω) (hb t ω)) |>.trans ?_
    dsimp [L]; nlinarith
  have hI' (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :
      I' t ω = ∫ u in (0:ℝ)..t,D' u.toNNReal ω ^ 2 := by
    unfold I' J A D'
    rw [min_eq_left ht,hI ω t ht]
    have hc := (hDcont ω).intervalIntegrable (μ := volume) 0 t
    have hc2 : IntervalIntegrable (fun u : ℝ => D u.toNNReal ω ^ 2) volume 0 t :=
      ((hDcont ω).pow 2).intervalIntegrable (μ := volume) 0 t
    have hh : (fun u : ℝ => (D u.toNNReal ω+1)^2) =
        fun u => D u.toNNReal ω^2+2*D u.toNNReal ω+1 := funext fun u => by ring
    rw [hh,intervalIntegral.integral_add (hc2.add (hc.const_mul 2)) intervalIntegrable_const,
      intervalIntegral.integral_add hc2 (hc.const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  have hp' : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades M (fun t ω => M t ω ^ 2 - A t ω)
        (fun t ω => D' t ω-2*H t ω*M t ω) H G' C J ω := by
    filter_upwards [hp] with ω hω
    obtain ⟨C,E,hC,hE,htr⟩ := hω
    have he (u v : ℝ≥0) :
        tradeError M (fun t ω => M t ω ^ 2-A t ω)
          (fun t ω => D' t ω-2*H t ω*M t ω) H G' ω u v =
        tradeError M (fun t ω => M t ω ^ 2-A t ω)
          (fun t ω => D t ω-2*H t ω*M t ω) H G ω u v := by
      unfold tradeError D' G'
      ring
    refine ⟨C,E,hC,hE,?_⟩
    simpa only [ControlledTrades,he] using htr
  obtain ⟨-,hG'⟩ := stopped_local_chart_pair hB hBc hσ (K := L)
    (hk.trans hKL) (fun ω => (hσK ω).trans hKL) (fun t ω => (hb t ω).trans hKL)
    hD' hh hG' hadd hD'bound (fun t ω => (hhK t ω).trans hKL) hG'bound hI'bound
    (fun ω => (hgc ω).add ((hBc ω).comp (continuous_id.min continuous_const)))
    (fun ω => (hdc ω).add continuous_const)
    (fun t ω => by simp only [G',M,hgσ,min_assoc,min_self])
    (fun t ω => by simp only [D',hdσ])
    (fun t ω => by simp only [I',J,A,hiσ,min_assoc,min_self])
    hI' hp'
  convert ((hG'.sub hG).sub hq).smul (1/2:ℝ) using 1
  funext t ω
  change G t ω * M t ω-J t ω = (1/2:ℝ)*((G' t ω^2-I' t ω)-(G t ω^2-I t ω)-(M t ω^2-A t ω))
  unfold G' I'
  ring

end IGBlueprint.Lib.N4_1
