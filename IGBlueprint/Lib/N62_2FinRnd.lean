import IGBlueprint.Lib.N30_4FinOwHBank

/-!
# Node 62.2: the averages of a residual at a random bank

`randBank'`: this is `N30_4Fin.randBank` for a window `U` which is not empty and has a Green function, without the hypothesis that the
random domain is not empty. The proof is the one of `N30_4Fin.randBank`; only the default chart is different.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin
open IGBlueprint N22_1Fin LQGMetric N25_5BankTests N25_5BankPairing N26_6 N30_4Fin
open SupercriticalConformalCovariance (confPushTest)

theorem randBank' {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (F : Ω → X)
    (D : Ω → Fld U) (A : Ω → Window) (hU : ZBAdmissible U) (hne : (points U).Nonempty) (hF : AEMeasurable F P) (hD : AEMeasurable D P)
    (hA : ∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x)) (hG : GreenGiven P (readSigma P F) D (fun _ => 0) (points ∘ A))
    (r : ℝ) (f : X → ℂ → ℂ) (hch : Charts (P.map F) (hCap r) f) (ψ : ℝ → ℝ) (ρ : ℝ) (hψ : smoothReal ψ) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) : ∀ᵐ x ∂P, bankChart (points (A x)) r (f (F x)) →
      Tendsto (fun n => pullAdd (hCap r) (f (F x)) (fun _ => 0) (D x) (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  by_cases hr : 0 < r
  swap
  · exact ae_of_all _ fun x h => absurd h.1 hr
  classical
  have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  obtain ⟨κ, hκ, hj, hK⟩ := given_condF hF hD
  have hchar : ∀ᵐ x ∂P, ∀ φ : Test U, ∫ k, cis (k φ) ∂κ (F x) = charGaussian 0 (greenCov (points (A x)) φ φ) :=
    (N27_3K1.fib_char (M := fun _ => 0) hU hK (hA.mono fun x hx => ⟨(A x).isOpen, hx.1⟩) hG).mono fun x hx φ => (hx φ).trans (congrArg (charGaussian · _) (zero_dist φ))
  -- the good observations
  obtain ⟨S₁, hS₁m, hS₁, hS₁c⟩ : ∃ S₁ : Set X, MeasurableSet S₁ ∧ (∀ᵐ y ∂P.map F, y ∈ S₁) ∧
      ∀ y ∈ S₁, DifferentiableOn ℂ (f y) (points (hCap r)) ∧ InjOn (f y) (points (hCap r)) := by
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hch.conf)
    refine ⟨Nᶜ, h2.compl, measure_eq_zero_iff_ae_notMem.1 h3, fun y hy => ?_⟩
    by_contra hn
    exact hy (h1 hn)
  let f₁ : X → ℂ → ℂ := fun y => if y ∈ S₁ then f y else id
  have hf₁ : ∀ y ∈ S₁, f₁ y = f y := fun y hy => ite_eq_left hy
  have hf₁' : ∀ y ∉ S₁, f₁ y = id := fun y hy => ite_eq_right hy
  have hf₁c : ∀ y, DifferentiableOn ℂ (f₁ y) (points (hCap r)) ∧ InjOn (f₁ y) (points (hCap r)) := fun y => by
    by_cases hy : y ∈ S₁
    · rw [hf₁ y hy]; exact hS₁c y hy
    · rw [hf₁' y hy]; exact ⟨differentiableOn_id, injOn_id _⟩
  have hf₁m : ∀ w ∈ points (hCap r), Measurable fun y => f₁ y w := fun w hw => by
    have he : (fun y => f₁ y w) = fun y => if y ∈ S₁ then f y w else w := by
      funext y; by_cases hy : y ∈ S₁
      · rw [hf₁ y hy, ite_eq_left hy]
      · rw [hf₁' y hy, ite_eq_right hy]; rfl
    rw [he]; exact Measurable.ite hS₁m (hch.read w hw) measurable_const
  set S₂ : Set X := {y | MapsTo (f₁ y) (points (hCap r)) (points U)} with hS₂
  have hS₂m : MeasurableSet S₂ := measurableSet_maps (fun y => (hf₁c y).1.continuousOn) hf₁m
  -- the default chart
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (points (hCap r)) ∧ InjOn g (points (hCap r)) ∧
      MapsTo g (points (hCap r)) (points U) := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen u hu
    have hq : ((δ / r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    refine ⟨fun w => u + ((δ / r : ℝ) : ℂ) * w, by fun_prop, fun a _ b _ h => ?_, fun w hw => hδU ?_⟩
    · exact mul_left_cancel₀ hq (add_left_cancel h)
    · rw [hV] at hw
      have hw' : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc δ / r * ‖w‖ < δ / r * r := mul_lt_mul_of_pos_left hw' (by positivity)
        _ = δ := by field_simp
  let f₂ : X → ℂ → ℂ := fun y => if y ∈ S₂ then f₁ y else g
  have hf₂ : ∀ y ∈ S₂, f₂ y = f₁ y := fun y hy => ite_eq_left hy
  have hf₂' : ∀ y ∉ S₂, f₂ y = g := fun y hy => ite_eq_right hy
  have hf₂c : ∀ y, DifferentiableOn ℂ (f₂ y) (points (hCap r)) ∧ InjOn (f₂ y) (points (hCap r)) ∧
      MapsTo (f₂ y) (points (hCap r)) (points U) := fun y => by
    by_cases hy : y ∈ S₂
    · rw [hf₂ y hy]; exact ⟨(hf₁c y).1, (hf₁c y).2, hy⟩
    · rw [hf₂' y hy]; exact ⟨hg1, hg2, hg3⟩
  have hf₂m : ∀ w ∈ points (hCap r), Measurable fun y => f₂ y w := fun w hw => by
    have he : (fun y => f₂ y w) = fun y => if y ∈ S₂ then f₁ y w else g w := by
      funext y; by_cases hy : y ∈ S₂
      · rw [hf₂ y hy, ite_eq_left hy]
      · rw [hf₂' y hy, ite_eq_right hy]
    rw [he]; exact Measurable.ite hS₂m (hf₁m w hw) measurable_const
  have hread := N21_2Fin.measurable_pullAdd_chartFamily (U := U) f₂ (fun _ _ => 0) (fun y => (hf₂c y).1)
    (fun y => (hf₂c y).2.1) (fun y => (hf₂c y).2.2) hf₂m (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  set E : Set (X × Fld U) := {q | Tendsto (fun n => pullAdd (hCap r) (f₂ q.1) (fun _ => 0) q.2 (bankTest (hCap r) ψ n))
    atTop (𝓝 0)} with hE
  have hEm : MeasurableSet E := by
    refine measurableSet_tendsto (𝓝 0) fun n => ?_
    exact (measurable_distOn_apply _).comp (hread.comp measurable_swap)
  set T : Set X := {y | κ y (Prod.mk y ⁻¹' Eᶜ) = 0} with hT
  have hTm : MeasurableSet T := (Kernel.measurable_kernel_prodMk_left hEm.compl) (measurableSet_singleton 0)
  have h1 : ∀ᵐ q ∂(P.map F) ⊗ₘ κ, q.1 ∈ T → q ∈ E := by
    refine (Measure.ae_compProd_iff ((measurable_fst hTm).compl.union hEm |>.congr ?_)).2 (ae_of_all _ fun y => ?_)
    · ext q; simp only [mem_union, mem_compl_iff, mem_preimage]; exact Iff.symm imp_iff_not_or
    · by_cases hy : y ∈ T
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with k hk _
        exact not_not.1 hk
      · exact ae_of_all _ fun k h => absurd h hy
  rw [hj] at h1
  filter_upwards [ae_of_ae_map (hF.prodMk hD) h1, ae_of_ae_map hF hS₁, hchar, hA] with x h2 h3 h4 h5 hb
  have e1 : f₁ (F x) = f (F x) := hf₁ _ h3
  have h6 : F x ∈ S₂ := by
    show MapsTo (f₁ (F x)) _ _
    rw [e1, hV]; exact fun w hw => h5.1 (hb.2.2.2.1 hw)
  have e2 : f₂ (F x) = f (F x) := (hf₂ _ h6).trans e1
  have h7 := fibre_zero h5.2 h5.1 hb hψ hρ hρr hψS (κ (F x)) h4
  have h8 : F x ∈ T := by
    refine measure_eq_zero_iff_ae_notMem.2 (h7.mono fun k hk => not_not.2 ?_)
    show Tendsto (fun n => pullAdd (hCap r) (f₂ (F x)) (fun _ => 0) k (bankTest (hCap r) ψ n)) atTop (𝓝 0)
    rw [e2]; exact hk
  have h9 : Tendsto (fun n => pullAdd (hCap r) (f₂ (F x)) (fun _ => 0) (D x) (bankTest (hCap r) ψ n)) atTop (𝓝 0) := h2 h8
  rwa [e2] at h9

end IGBlueprint.Lib.N62_2Fin
