import IGBlueprint.Lib.N72_8FinDryDefs
import IGBlueprint.Lib.N27_5FinMark

/-!
# Node 72.8, `DiskRay`: the coupling

`exists_cpl`: a field on a window whose law is absolutely continuous against the law of the restriction of a random element `G` has a coupled `G`; joint absolute continuity with the
past is kept. `diskRayL_of`: `DiskRayL` from `DiskMeet` and `DflAc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin (one dfl)

/-- **The coupling.** `Λ` is the law of the big element, `R` the restriction, `F` the given small element. -/
theorem exists_cpl {Ω S Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure S} [IsProbabilityMeasure Λ] {R : S → Y} (hR : Measurable R) {F : Ω → Y} (hF : AEMeasurable F P) (hac : P.map F ≪ Λ.map R) :
    ∃ Q : Measure (Ω × S), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧ Q.map Prod.snd ≪ Λ ∧ (∀ᵐ y ∂Q, R y.2 = F y.1) ∧ (∀ C : Ω → Prop, (∀ᵐ y ∂Q, C y.1) → ∀ᵐ x ∂P, C x) ∧
      ∀ (X : Type) [MeasurableSpace X] (ρ : Ω → X) (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure Y) [IsProbabilityMeasure μ] (E : Set X),
        AEMeasurable ρ P → MeasurableSet E → μ ≪ Λ.map R →
        (P.restrict (ρ ⁻¹' E)).map (fun x => (ρ x, F x)) ≪ ν.prod μ →
          (Q.restrict ((fun y => ρ y.1) ⁻¹' E)).map (fun y => (ρ y.1, y.2)) ≪ ν.prod Λ := by
  have hm : Measurable fun s => (R s, s) := hR.prodMk measurable_id
  have : IsProbabilityMeasure (Λ.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (Λ.map fun s => (R s, s)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  set κ : Kernel Y S := (Λ.map fun s => (R s, s)).condKernel with hκd
  have hκ : (Λ.map fun s => (R s, s)) = (Λ.map R) ⊗ₘ κ := by
    have h := (Λ.map fun s => (R s, s)).disintegrate κ
    have e : (Λ.map fun s => (R s, s)).fst = Λ.map R := by
      rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
    rw [e] at h; exact h.symm
  -- null sets of `Λ`
  have null : ∀ N : Set S, MeasurableSet N → Λ N = 0 → ∀ᵐ y ∂Λ.map R, κ y N = 0 := fun N hN h0 => by
    have h1 : ∀ᵐ y ∂(Λ.map R) ⊗ₘ κ, y.2 ∉ N := by
      rw [← hκ]
      exact (ae_map_iff hm.aemeasurable (measurable_snd hN).compl).2 (measure_eq_zero_iff_ae_notMem.1 h0)
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy using measure_eq_zero_iff_ae_notMem.2 hy
  set F' := hF.mk F with hF'
  have mF' : Measurable F' := hF.measurable_mk
  have eF : F =ᵐ[P] F' := hF.ae_eq_mk
  have hac' : P.map F' ≪ Λ.map R := by rwa [← Measure.map_congr eF]
  set Q : Measure (Ω × S) := P ⊗ₘ κ.comap F' mF' with hQ
  have q1 : Q.map Prod.fst = P := Measure.fst_compProd P _
  have up : ∀ {C : Ω → Prop}, (∀ᵐ x ∂P, C x) → ∀ᵐ y ∂Q, C y.1 := fun {C} h => by
    rw [← q1] at h; exact ae_of_ae_map measurable_fst.aemeasurable h
  refine ⟨Q, inferInstance, q1, ?_, ?_, fun C hC => ?_, fun X _ ρ ν _ μ _ E hρ hE hμ h => ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply measurable_snd hN, hQ, Measure.compProd_apply (measurable_snd hN), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_snd hN))]
    exact ae_of_ae_map mF'.aemeasurable (hac'.ae_le (null N hN h0))
  · have h1 : ∀ᵐ x ∂P, ∀ᵐ s ∂κ (F' x), R s = F' x := N27_5Fin.ae_fiber_eq mF'.aemeasurable hR hac' hκ
    have hE : MeasurableSet {y : Ω × S | R y.2 = F' y.1} := measurableSet_eq_fun (hR.comp measurable_snd) (mF'.comp measurable_fst)
    have h2 : ∀ᵐ y ∂Q, R y.2 = F' y.1 := (Measure.ae_compProd_iff hE).2 h1
    filter_upwards [h2, up eF] with y a b using a.trans b.symm
  · have h1 := Measure.ae_ae_of_ae_compProd hC
    filter_upwards [h1] with x hx
    obtain ⟨-, h⟩ := hx.exists
    exact h
  · set ρ' := hρ.mk ρ with hρ'
    have mρ' : Measurable ρ' := hρ.measurable_mk
    have eρ : ρ =ᵐ[P] ρ' := hρ.ae_eq_mk
    have m2 : AEMeasurable (fun y : Ω × S => (ρ y.1, y.2)) (Q.restrict ((fun y => ρ y.1) ⁻¹' E)) :=
      ⟨fun y => (ρ' y.1, y.2), (mρ'.comp measurable_fst).prodMk measurable_snd, ae_restrict_of_ae ((up eρ).mono fun y hy => by simp only [hy])⟩
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have a1 : ∀ᵐ z ∂ν, ∀ᵐ y ∂μ, κ y (Prod.mk z ⁻¹' N) = 0 := by
      have h1 : ∀ᵐ z ∂ν, Λ (Prod.mk z ⁻¹' N) = 0 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0) |>.mono fun z hz => measure_eq_zero_iff_ae_notMem.2 hz
      filter_upwards [h1] with z hz using hμ.ae_le (null _ (measurable_prodMk_left hN) hz)
    have mg : Measurable fun w : X × Y => κ w.2 (Prod.mk w.1 ⁻¹' N) := by
      have := Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.snd : X × Y → Y) measurable_snd) (t := {q : (X × Y) × S | (q.1.1, q.2) ∈ N})
        ((measurable_fst.fst.prodMk measurable_snd) hN)
      exact this
    have mB : MeasurableSet {w : X × Y | κ w.2 (Prod.mk w.1 ⁻¹' N) = 0} := mg (measurableSet_singleton 0)
    have a2 : ∀ᵐ w ∂ν.prod μ, κ w.2 (Prod.mk w.1 ⁻¹' N) = 0 := (Measure.ae_prod_iff_ae_ae mB).2 a1
    have m3 : AEMeasurable (fun x => (ρ x, F x)) (P.restrict (ρ ⁻¹' E)) := (hρ.prodMk hF).restrict
    have a3 : ∀ᵐ x ∂P.restrict (ρ ⁻¹' E), κ (F x) (Prod.mk (ρ x) ⁻¹' N) = 0 := ae_of_ae_map m3 (h.ae_le a2)
    have nE : NullMeasurableSet (ρ ⁻¹' E) P := hρ.nullMeasurableSet_preimage hE
    have a4 : ∀ᵐ x ∂P, ρ' x ∈ E → κ (F' x) (Prod.mk (ρ' x) ⁻¹' N) = 0 := by
      filter_upwards [(ae_restrict_iff'₀ nE).1 a3, eρ, eF] with x b1 b2 b3 b4
      rw [← b2, ← b3]; exact b1 (show ρ x ∈ E by rw [b2]; exact b4)
    have mD : MeasurableSet {y : Ω × S | ρ' y.1 ∈ E → (ρ' y.1, y.2) ∉ N} := by
      have e : {y : Ω × S | ρ' y.1 ∈ E → (ρ' y.1, y.2) ∉ N} = ((fun y : Ω × S => ρ' y.1) ⁻¹' E)ᶜ ∪ ((fun y : Ω × S => (ρ' y.1, y.2)) ⁻¹' N)ᶜ := by
        ext y; exact imp_iff_not_or
      rw [e]
      exact ((mρ'.comp measurable_fst) hE).compl.union (((mρ'.comp measurable_fst).prodMk measurable_snd) hN).compl
    have a5 : ∀ᵐ y ∂Q, ρ' y.1 ∈ E → (ρ' y.1, y.2) ∉ N := by
      refine (Measure.ae_compProd_iff mD).2 ?_
      filter_upwards [a4] with x hx
      by_cases hE' : ρ' x ∈ E
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hx hE')] with s hs _ using hs
      · exact Eventually.of_forall fun s h' => absurd h' hE'
    have nE' : NullMeasurableSet ((fun y : Ω × S => ρ y.1) ⁻¹' E) Q := by
      have : AEMeasurable (fun y : Ω × S => ρ y.1) Q := by
        have h' : AEMeasurable ρ (Q.map Prod.fst) := by rw [q1]; exact hρ
        exact h'.comp_measurable measurable_fst
      exact this.nullMeasurableSet_preimage hE
    rw [Measure.map_apply_of_aemeasurable m2 hN]
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff'₀ nE').2 ?_)
    filter_upwards [a5, up eρ] with y b1 b2 b3 b4
    have b3' : ρ' y.1 ∈ E := b2 ▸ b3
    refine b1 b3' ?_
    have b4' : (ρ y.1, y.2) ∈ N := b4
    rwa [b2] at b4'

theorem ball_le {c : ℂ} {r : ℝ} (h : ball c r ⊆ H) : win (ball c r) ≤ hWin := by
  show points (win (ball c r)) ⊆ points hWin
  rw [Rid.ball_pts, N7_3Fin.points_hWin]; exact h

theorem prob_one {p : ConeProfile} (hp : N72_3Fin.Fit p) (w : ℝ) : IsProbabilityMeasure (one p w) :=
  (Classical.epsilon_spec (p := DiskKernels p.K (-p.b) p.C) (N21_1Final.n21_1 p.K (-p.b) p.C (N72_3Fin.hK0 hp)).2).1.2 _ (N72_4Fin.one_legal' (N72_3Fin.low hp) w).1

/-- **`DiskRayL`** from the statement for every coupling. -/
theorem diskRayL_of (h1 : DiskMeet) (h2 : DflAc) : DiskRayL := by
  intro p hp s z₀ r hr hr2 hB
  obtain ⟨b, hb, m, ac⟩ := h2 p hp s z₀ r hr hr2 hB
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (win (ball z₀ r))) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨0⟩
  have := N43_2Fin.isProb_law (N47_2Fin.dual_flowing hp.1.1) hb
  have : IsProbabilityMeasure (one p 0) := prob_one hp 0
  obtain ⟨Q, q0, q1, q2, q3, -, -⟩ := exists_cpl (N25_2.measurable_restrictField (ball_le (ball_subset_closedBall.trans hB))) m ac
  exact ⟨b, hb, Q, q0, q1, q2, q3, fun z hz => h1 p hp s z₀ r hr hr2 hB b hb z hz Q q1 q2 q3⟩

end IGBlueprint.Lib.N72_8Fin.Dry
