import IGBlueprint.Lib.LbMeanC
import IGBlueprint.Lib.N35_2GapVariation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint InteractingSLE IGBlueprint.Lib.LbMean IGBlueprint.Lib.LbHit

/-- The stopped Itô expectation bound allows an arbitrary integrable
perturbation of the scalar gap drift, with a bound on its integrated
Lyapunov cost. It needs no pointwise bound on the singular drift. -/
theorem stopped_lyapunov_delay {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B S : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ x, Continuous (B · x))
    (hSa : StronglyAdapted F S) (hSc : ∀ x, Continuous (S · x))
    {q κ m e : ℝ} (he : e^2 = q) {H h1 h2 : ℝ → ℝ} {V : Set ℝ} {lo hi g0 Osc : ℝ}
    (hL : LyD q κ m H h1 h2 V lo hi g0 Osc) (hg0 : 0 < g0)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (fun x => (σ x:WithTop ℝ≥0))) {T : ℝ≥0}
    (hσT : ∀ x, σ x ≤ T) {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ x t, t ≤ σ x → S t x ∈ Icc 0 (2*π) ∧ S t x ∈ Icc lo hi ∧ |B t x| ≤ N)
    {d : ℝ → Ω → ℝ}
    (hdi : ∀ x, IntervalIntegrable (d · x) volume 0 (σ x))
    (hEq : ∀ x t, t ≤ σ x → S t x-e*B t x = S 0 x-e*B 0 x+∫ u in (0:ℝ)..(t:ℝ), d u x)
    {Kb Cost : ℝ} (hKb : ∀ x, ∫ u in (0:ℝ)..(σ x:ℝ), ‖(d u x, (1:ℝ))‖ ≤ Kb)
    (hGen : ∀ᵐ x ∂P, (∫ u in (0:ℝ)..(σ x:ℝ),
      h1 (S u.toNNReal x)*d u x+q/2*h2 (S u.toNNReal x)) ≤ -g0*(σ x:ℝ)+Cost) :
    ∫ x, (σ x:ℝ) ∂P ≤ (Osc+Cost)/g0 := by
  let Λ := fun t x => (S t x-e*B t x,(t:ℝ))
  let lam := fun u x => (d u x,(1:ℝ))
  let U : Set ((ℝ × ℝ) × ℝ) := {v | v.1.1+e*v.2 ∈ V}
  let K := Kc e N T ∩ {v : (ℝ × ℝ) × ℝ | v.1.1+e*v.2 ∈ Icc lo hi}
  have hUm : IsOpen U := hL.hV.preimage (by fun_prop)
  have hKc : IsCompact K := (isCompact_Kc e N T hN T.coe_nonneg).inter_right (isClosed_Icc.preimage (by fun_prop))
  have hKU : K ⊆ U := fun v hv => hL.hR hv.2
  have hΛm (t : ℝ≥0) : Measurable[F t] (Λ t) :=
    (((hSa t).measurable.sub (measurable_const.mul (hB.2.1 t))).prodMk measurable_const)
  have hΛc (x : Ω) : Continuous (Λ · x) :=
    ((hSc x).sub (continuous_const.mul (hBc x))).prodMk NNReal.continuous_coe
  have hProd (x : Ω) (t : ℝ≥0) (ht : t ≤ σ x) : IntervalIntegrable (lam · x) volume 0 t := by
    have h := (hdi x).mono_set (by rw [uIcc_of_le t.coe_nonneg,uIcc_of_le (σ x).coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
    exact ⟨h.1.prodMk intervalIntegrable_const.1,h.2.prodMk intervalIntegrable_const.2⟩
  have hM := Ito.martingale_itoLocalized (E := ℝ × ℝ) hB hBc hUm (contDiffOn_Φ (e := e) hL.hC)
    hKc hKU hσ (Λ := Λ) (lam := lam) (Kb := Kb)
    (fun t => ChartIto.measurable_stopped hΛm hΛc hσ t)
    (fun x => hProd x (σ x) le_rfl) (fun x t ht => by
      apply Prod.ext
      · have hp := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hProd x t ht)
        change (∫ u in (0:ℝ)..(t:ℝ), d u x) = (∫ u in (0:ℝ)..(t:ℝ), lam u x).1 at hp
        change S t x-e*B t x = S 0 x-e*B 0 x+(∫ u in (0:ℝ)..(t:ℝ), lam u x).1
        rw [←hp]; exact hEq x t ht
      · have hp := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hProd x t ht)
        change (∫ u in (0:ℝ)..(t:ℝ), (1:ℝ)) = (∫ u in (0:ℝ)..(t:ℝ), lam u x).2 at hp
        change (t:ℝ) = 0+(∫ u in (0:ℝ)..(t:ℝ), lam u x).2
        rw [←hp]; simp) hKb
    (fun x t ht => by
      have hx := hbound x t ht
      refine ⟨⟨?_,?_,hx.2.2⟩,?_⟩
      · change |S t x-e*B t x| ≤ 2*π+|e| *N
        calc |S t x-e*B t x| ≤ |S t x|+|e*B t x| := abs_sub _ _
             _ ≤ _ := by rw [abs_of_nonneg hx.1.1,abs_mul]; gcongr; exact hx.1.2; exact hx.2.2
      · simpa [Λ,abs_of_nonneg t.coe_nonneg] using (NNReal.coe_le_coe.2 (ht.trans (hσT x)))
      · change S t x-e*B t x+e*B t x ∈ Icc lo hi
        rw [sub_add_cancel]
        exact hx.2.1)
  let M := fun t x => Φ e H (Λ (min t (σ x)) x,B (min t (σ x)) x)-
    ∫ u in (0:ℝ)..(min t (σ x):ℝ≥0), Ito.itoGen (Φ e H) (Λ u.toNNReal x,B u.toNNReal x) (lam u x)
  have hM' : Martingale M F P := hM
  have hM0 (x : Ω) : M 0 x = H (S 0 x) := by
    simp [M,Φ,Λ]
  have hMσ (x : Ω) : M T x = H (S (σ x) x) -
      ∫ u in (0:ℝ)..(σ x:ℝ), (h1 (S u.toNNReal x)*d u x+q/2*h2 (S u.toNNReal x)) := by
    change Φ e H (Λ (min T (σ x)) x,B (min T (σ x)) x)-_ = _
    rw [min_eq_right (hσT x)]
    simp only [Φ,Λ,sub_add_cancel]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (σ x).coe_nonneg] at hu
    have hh := hbound x u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    change Ito.itoGen (Φ e H) ((S u.toNNReal x-e*B u.toNNReal x,(u.toNNReal:ℝ)),B u.toNNReal x) (d u x,1) = _
    rw [itoGen_Φ hL.hV hL.hC hL.hd1 hL.hd2 (by change S u.toNNReal x-e*B u.toNNReal x+e*B u.toNNReal x ∈ V; rw [sub_add_cancel]; exact hL.hR hh.2.1)]
    simp [Λ,lam,he]
  have hineq : ∀ᵐ x ∂P, g0*(σ x:ℝ) ≤ M T x-M 0 x+Osc+Cost := by
    filter_upwards [hGen] with x hx
    rw [hMσ,hM0]
    have ho := hL.hosc _ (hbound x 0 zero_le).2.1 _ (hbound x (σ x) le_rfl).2.1
    linarith
  have hσm : Measurable σ := measurable_of_Iic fun t => by
    have hh := F.le t _ (hσ t)
    convert hh using 1
    ext x
    simp only [mem_preimage,mem_Iic,mem_setOf_eq,WithTop.coe_le_coe]
  have hσi : Integrable (fun x => (σ x:ℝ)) P :=
    Integrable.mono' (integrable_const (T:ℝ)) (measurable_coe_nnreal_real.comp hσm).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [abs_of_nonneg (σ x).coe_nonneg] using (NNReal.coe_le_coe.2 (hσT x)))
  have hint := hM'.setIntegral_eq (zero_le : (0:ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have hdiff := (hM'.integrable T).sub (hM'.integrable 0)
  have hi := integral_mono_ae (hσi.const_mul g0) ((hdiff.add (integrable_const Osc)).add (integrable_const Cost)) hineq
  have hI : (∫ x, (((M T-M 0)+(fun _ : Ω => Osc))+(fun _ : Ω => Cost)) x ∂P) = Osc+Cost := by
    exact calc
      _ = (∫ x, ((M T-M 0)+(fun _ : Ω => Osc)) x ∂P)+(∫ _ : Ω, Cost ∂P) := integral_add (hdiff.add (integrable_const Osc)) (integrable_const Cost)
      _ = ((∫ x, (M T-M 0) x ∂P)+(∫ _ : Ω, Osc ∂P))+(∫ _ : Ω, Cost ∂P) := by simp only [Pi.add_apply]; rw [integral_add hdiff (integrable_const Osc)]
      _ = _ := by simp only [Pi.sub_apply]; rw [integral_sub (hM'.integrable T) (hM'.integrable 0),hint,sub_self,integral_const,integral_const,probReal_univ,one_smul,zero_add]; simp
  rw [integral_const_mul,hI] at hi
  exact (le_div_iff₀ hg0).2 (by linarith)

end IGBlueprint.Lib.N35_2
