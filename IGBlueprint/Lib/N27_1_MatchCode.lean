import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N21_2PlaneCode

/-! A coupling of the two restricted ray laws with equal codes from the equality of the code
laws (Node 27.1, piece 12m). -/

set_option autoImplicit false
-- products of several ray codes exceed the default instance size
set_option synthInstance.maxSize 1000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N20_0 N21_2

namespace Items
namespace Transfer

private def codeSeq (v : Ray) : ℕ → PlaneCode := fun i => encodePlane (v i)

private def decodeSeq (c : ℕ → PlaneCode) : Ray := fun i => decodePlane (c i)

private theorem measurable_codeSeq : Measurable codeSeq :=
  measurable_pi_iff.2 fun i => measurable_encodePlane.comp (measurable_pi_apply i)

private theorem measurable_decodeSeq : Measurable decodeSeq :=
  measurable_pi_iff.2 fun i => measurable_decodePlane.comp (measurable_pi_apply i)

private theorem decode_codeSeq {v : Ray} (hv : ∀ i, v i ∈ N20_0.planeCont) :
    decodeSeq (codeSeq v) = v :=
  funext fun i => decodePlane_encode (hv i)

/-- Glue two finite ray laws over an observable with the same law. -/
private theorem glue_code {A : Type} [MeasurableSpace A] [MeasurableEq A] {P Q : Measure Ray}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ v ∂P, ∀ i, v i ∈ N20_0.planeCont) (hQ : ∀ᵐ v ∂Q, ∀ i, v i ∈ N20_0.planeCont)
    {X Y : Ray → A} (hX : Measurable X) (hY : Measurable Y) (hl : P.map X = Q.map Y) :
    ∃ M, Coupling M P Q ∧ ∀ᵐ u ∂M, X u.1 = Y u.2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Kernel A (ℕ → PlaneCode), κ = condDistrib codeSeq X P := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Kernel A (ℕ → PlaneCode), η = condDistrib codeSeq Y Q := ⟨_, rfl⟩
  have hκm : IsMarkovKernel κ := by rw [hκ]; infer_instance
  have hηm : IsMarkovKernel η := by rw [hη]; infer_instance
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure A, μ = P.map X := ⟨_, rfl⟩
  have hμf : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hκc : μ ⊗ₘ κ = P.map (fun v => (X v, codeSeq v)) := by
    rw [hμ, hκ]
    exact compProd_map_condDistrib (μ := P) hX.aemeasurable measurable_codeSeq.aemeasurable
  have hηc : μ ⊗ₘ η = Q.map (fun v => (Y v, codeSeq v)) := by
    rw [hμ, hl, hη]
    exact compProd_map_condDistrib (μ := Q) hY.aemeasurable measurable_codeSeq.aemeasurable
  obtain ⟨N0, hN0⟩ : ∃ N0 : Measure (A × ((ℕ → PlaneCode) × (ℕ → PlaneCode))),
      N0 = μ ⊗ₘ (κ ×ₖ η) := ⟨_, rfl⟩
  have hs1 : N0.map (fun r => r.2.1) = P.map codeSeq := by
    refine Measure.ext fun S hS => ?_
    have hm : Measurable fun r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.1 :=
      measurable_fst.comp measurable_snd
    have h1 : (μ ⊗ₘ κ) (univ ×ˢ S) = P.map codeSeq S := by
      rw [hκc, Measure.map_apply (hX.prodMk measurable_codeSeq) (MeasurableSet.univ.prod hS),
        Measure.map_apply measurable_codeSeq hS]
      congr 1
      ext v
      simp
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ] at h1
    rw [Measure.map_apply hm hS, hN0, Measure.compProd_apply (hm hS), ← h1]
    refine lintegral_congr fun a => ?_
    have h2 : Prod.mk a ⁻¹' ((fun r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.1) ⁻¹' S)
        = S ×ˢ univ := by
      ext p; simp
    rw [h2, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have hs2 : N0.map (fun r => r.2.2) = Q.map codeSeq := by
    refine Measure.ext fun S hS => ?_
    have hm : Measurable fun r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.2 :=
      measurable_snd.comp measurable_snd
    have h1 : (μ ⊗ₘ η) (univ ×ˢ S) = Q.map codeSeq S := by
      rw [hηc, Measure.map_apply (hY.prodMk measurable_codeSeq) (MeasurableSet.univ.prod hS),
        Measure.map_apply measurable_codeSeq hS]
      congr 1
      ext v
      simp
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ] at h1
    rw [Measure.map_apply hm hS, hN0, Measure.compProd_apply (hm hS), ← h1]
    refine lintegral_congr fun a => ?_
    have h2 : Prod.mk a ⁻¹' ((fun r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.2) ⁻¹' S)
        = univ ×ˢ S := by
      ext p; simp
    rw [h2, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
  have hd : Measurable fun r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) =>
      (decodeSeq r.2.1, decodeSeq r.2.2) :=
    (measurable_decodeSeq.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_decodeSeq.comp (measurable_snd.comp measurable_snd))
  obtain ⟨N, hN⟩ : ∃ N : Measure (Ray × Ray),
      N = N0.map (fun r => (decodeSeq r.2.1, decodeSeq r.2.2)) := ⟨_, rfl⟩
  have hback : ∀ (R : Measure Ray), (∀ᵐ v ∂R, ∀ i, v i ∈ N20_0.planeCont) →
      (R.map codeSeq).map decodeSeq = R := by
    intro R hR
    rw [Measure.map_map measurable_decodeSeq measurable_codeSeq]
    conv_rhs => rw [← Measure.map_id (μ := R)]
    exact Measure.map_congr (hR.mono fun v hv => decode_codeSeq hv)
  have hN1 : N.map Prod.fst = P := by
    have h1 : N.map Prod.fst = (N0.map (fun r => r.2.1)).map decodeSeq := by
      rw [hN, Measure.map_map measurable_fst hd,
        Measure.map_map measurable_decodeSeq
          (show Measurable (fun r : A × (ℕ → PlaneCode) × (ℕ → PlaneCode) => r.2.1) from
            measurable_fst.comp measurable_snd)]
      rfl
    rw [h1, hs1]
    exact hback P hP
  have hN2 : N.map Prod.snd = Q := by
    have h1 : N.map Prod.snd = (N0.map (fun r => r.2.2)).map decodeSeq := by
      rw [hN, Measure.map_map measurable_snd hd,
        Measure.map_map measurable_decodeSeq
          (show Measurable (fun r : A × (ℕ → PlaneCode) × (ℕ → PlaneCode) => r.2.2) from
            measurable_snd.comp measurable_snd)]
      rfl
    rw [h1, hs2]
    exact hback Q hQ
  -- each code determines the observable
  have hobs : ∀ (R : Measure Ray) (Z : Ray → A), Measurable Z →
      (∀ᵐ v ∂R, ∀ i, v i ∈ N20_0.planeCont) → ∀ ρ : Kernel A (ℕ → PlaneCode),
      IsMarkovKernel ρ → μ ⊗ₘ ρ = R.map (fun v => (Z v, codeSeq v)) →
      ∀ᵐ a ∂μ, ∀ᵐ c ∂ρ a, Z (decodeSeq c) = a := by
    intro R Z hZ hR ρ _ hρ
    have hG : MeasurableSet {p : A × (ℕ → PlaneCode) | Z (decodeSeq p.2) = p.1} :=
      measurableSet_eq_fun (hZ.comp (measurable_decodeSeq.comp measurable_snd)) measurable_fst
    have h1 : ∀ᵐ p ∂μ ⊗ₘ ρ, Z (decodeSeq p.2) = p.1 := by
      rw [hρ]
      refine (ae_map_iff (hZ.prodMk measurable_codeSeq).aemeasurable hG).2 ?_
      refine hR.mono fun v hv => ?_
      change Z (decodeSeq (codeSeq v)) = Z v
      rw [decode_codeSeq hv]
    exact (Measure.ae_compProd_iff hG).1 h1
  have ha : ∀ᵐ r ∂N0, X (decodeSeq r.2.1) = r.1 := by
    have hG : MeasurableSet {r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) |
        X (decodeSeq r.2.1) = r.1} :=
      measurableSet_eq_fun (hX.comp (measurable_decodeSeq.comp
        (measurable_fst.comp measurable_snd))) measurable_fst
    rw [hN0]
    refine (Measure.ae_compProd_iff hG).2 ?_
    refine (hobs P X hX hP κ hκm hκc).mono fun a h => ?_
    rw [Kernel.prod_apply]
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hb : ∀ᵐ r ∂N0, Y (decodeSeq r.2.2) = r.1 := by
    have hG : MeasurableSet {r : A × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) |
        Y (decodeSeq r.2.2) = r.1} :=
      measurableSet_eq_fun (hY.comp (measurable_decodeSeq.comp
        (measurable_snd.comp measurable_snd))) measurable_fst
    rw [hN0]
    refine (Measure.ae_compProd_iff hG).2 ?_
    refine (hobs Q Y hY hQ η hηm hηc).mono fun a h => ?_
    rw [Kernel.prod_apply]
    exact Measure.quasiMeasurePreserving_snd.ae h
  refine ⟨N, ⟨hN1, hN2⟩, ?_⟩
  have hG : MeasurableSet {u : Ray × Ray | X u.1 = Y u.2} :=
    measurableSet_eq_fun (hX.comp measurable_fst) (hY.comp measurable_snd)
  rw [hN]
  refine (ae_map_iff hd.aemeasurable hG).2 ?_
  filter_upwards [ha, hb] with r h1 h2
  change X (decodeSeq r.2.1) = Y (decodeSeq r.2.2)
  rw [h1, h2]

variable {k : ℝ} {U : Window} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray} {b d' : Book}

theorem matchCode (ht : through U z g L V P Q)
    (hb : reads b P U z k θ V id (back g) L)
    (hd : reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0))
    (i : ℕ) (hl : (P.restrict (b.tail i)).map (b.X i) =
      (Q.restrict (d'.tail i)).map (d'.X i)) :
    ∃ M, Coupling M (P.restrict (b.tail i)) (Q.restrict (d'.tail i)) ∧
      ∀ᵐ u ∂M, b.X i u.1 = d'.X i u.2 := by
  have : IsProbabilityMeasure P := ht.1.1
  have : IsProbabilityMeasure Q := ht.1.2
  have hPc : ∀ᵐ v ∂P, ∀ i, v i ∈ N20_0.planeCont :=
    ht.2.1.mono fun v hv i => (hv.2.2.1 i).1
  have hQc : ∀ᵐ v ∂Q, ∀ i, v i ∈ N20_0.planeCont :=
    ht.2.2.1.mono fun v hv i => (hv.2.2.1 i).1
  exact glue_code (ae_restrict_of_ae hPc) (ae_restrict_of_ae hQc) (hb.1 i).1 (hd.1 i).1 hl

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
