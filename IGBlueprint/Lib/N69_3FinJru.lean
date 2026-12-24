import IGBlueprint.Lib.N69_3FinJho
import IGBlueprint.Lib.N62_6FinDefs
import IGBlueprint.Lib.N62_6FinQCSpc

/-!
# Node 69.3, `JunctStep`: the continuation rule for two successive copies

**`pair_rule`**: for almost every sample the last strand of a program in the copy `i` and the first strand of a program in the copy `i+1` have the local witness
whenever they fit the joint. The only input is the first clause of 62.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN Reg)
open IGBlueprint.Lib.N62_6Fin (fitsJoint localWitness)
open IGBlueprint.Lib.N62_6Fin.QC (Lnd exists_space)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {q q' : HitProgram}

/-- What is known of the two strands. -/
structure PairOk (a : Arrival) (k b : ℝ) (s : Side) (A B : HeldStage) (Q : ℕ → ℝ) (rA rB : Prop) : Prop where
  die : rA → ∀ e, A.w.total e ≤ -2 → -2 < A.w.total e.opp → A.X.life ≠ ⊤
  pathA : rA → (miS s A).X.path = A.X.path.map s.toRight ∧ (miS s A).X.life = A.X.life
  pathB : rB → (miS s B).X.path = B.X.path.map s.toRight ∧ (miS s B).X.life = B.X.life
  rule : rA → rB → ∀ r F' G', fitsJoint N43_3Fin.flip a s b r (miS s A) (miS s B) F' G' Q → localWitness a s b r (miS s A) (miS s B) F' G'

/-- The stage is live, its number of the turn is `j`, and its strand is ready. -/
def Rdy (k ψ : ℝ) (j : ℕ) (x : Outward) : Prop := x.state.done = false ∧ x.index = j ∧ (x.state.turn k ψ).ready

/-- **The rule for two successive copies.** -/
theorem pair_rule (hrule : N62_6Fin.continuationRule N43_3Fin.flip (dual K)) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : Able q) (hq' : Able q')
    (i m j : ℕ) (ψ b : ℝ) (s : Side) (v : ℕ → ℝ) {pr : SphereMap → ℕ → ℝ} (hpr : Measurable pr) : ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      let x := sta D K u (low K w u g) (cpyN (low K w u g) i) q m
      let y := sta D K u (low K w u g) (cpyN (low K w u g) (i+1)) q' 0
      PairOk (low K w u g) (dual K) b s (hst (dual K) ψ pr x) (hst (dual K) ψ pr y) (mk v i (low K w u g)) (Rdy (dual K) ψ j x) (Rdy (dual K) ψ 0 y) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  have hlaw := N56_9Fin.out_law K w
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hν : IsProbabilityMeasure ((⟨[], []⟩ : Word).field (dual K)) := N7_1F.isProb_word _ _
  set θ : ℝ := Side.right.θ + π with hθ
  obtain ⟨Ω, _, P, φ, hP, hφ, hφe, hrec, hnull⟩ := exists_space (θ := θ-π) hk hk2 hb hz hm hlaw
  set ν := (⟨[], []⟩ : Word).field (dual K)
  set M := P.prod ν with hM
  let A : HField → Arrival := low K w u
  obtain ⟨X, hX, hXe⟩ := stage_held (w := w) hK hw hu D hq i m j ψ hpr
  obtain ⟨Y, hY, hYe⟩ := stage_held (w := w) hK hw hu D hq' (i+1) 0 0 ψ hpr
  obtain ⟨f, hf, hfe⟩ := exists_mk (w := w) hK hu i v
  have hfst : M.map Prod.fst = P := by rw [hM, Measure.map_fst_prod, measure_univ, one_smul]
  let pj : Ω × HField → HField := fun x => φ x.1
  have hpj : Measurable pj := hφ.comp measurable_fst
  have hpje : M.map pj = w.field K := by
    rw [show pj = φ ∘ Prod.fst from rfl, ← Measure.map_map hφ measurable_fst, hfst, hφe]
  let Φ : Ω × HField → HField × HField := Prod.map φ id
  have hΦ : Measurable Φ := hφ.prodMap measurable_id
  have hΦe : M.map Φ = (w.field K).prod ν := by
    rw [hM, ← hφe, ← Measure.map_prod_map P ν hφ measurable_id, Measure.map_id]
  have hX' := held_back hΦ.aemeasurable hΦe hX
  have hY' := held_back hΦ.aemeasurable hΦe hY
  have hrecM : AEMeasurable (fun x => (A (pj x)).record) M :=
    ⟨fun x => hrec.mk _ x.1, hrec.measurable_mk.comp measurable_fst, Measure.quasiMeasurePreserving_fst.ae hrec.ae_eq_mk⟩
  have hL : HasLawOn M (fun x => centeredOut (dual K) (pj x)) (w.outerSteps K).law :=
    ⟨(hm.comp hpj).aemeasurable, by rw [← hlaw, ← hpje, Measure.map_map hm hpj]; rfl⟩
  have hall : ∀ᵐ x ∂M, ∀ r F' G', fitsJoint N43_3Fin.flip (A (pj x)) s b r (miS s (X (Φ x))) (miS s (Y (Φ x))) F' G' (f (A (pj x)).record) →
      localWitness (A (pj x)) s b r (miS s (X (Φ x))) (miS s (Y (Φ x))) F' G' :=
    hrule M (w.outerSteps K) (-u⁻¹) (θ-π) b (fun x => centeredOut (dual K) (pj x)) (fun x => miS s (X (Φ x))) (fun x => miS s (Y (Φ x))) (fun x => f (A (pj x)).record) s
      inferInstance hb hz hL (held_miS hk.1 s hX') (held_miS hk.1 s hY') ⟨hrecM, f, hf, ae_of_all _ fun _ => rfl⟩
  let Good : HField → Prop := fun g =>
    let x := sta D K u (A g) (cpyN (A g) i) q m
    let y := sta D K u (A g) (cpyN (A g) (i+1)) q' 0
    PairOk (A g) (dual K) b s (hst (dual K) ψ pr x) (hst (dual K) ψ pr y) (mk v i (A g)) (Rdy (dual K) ψ j x) (Rdy (dual K) ψ 0 y)
  have hgood : ∀ᵐ x ∂M, pj x ∈ Reg K w u → Good (pj x) := by
    have e1 : ∀ᵐ x ∂M, _ := ae_of_ae_map hpj.aemeasurable (by rw [hpje]; exact hXe.and (hYe.and hfe))
    filter_upwards [hall, e1, held_die hk hX', miS_path hk.1 s hX', miS_path hk.1 s hY'] with x c1 ⟨c2, c3, c4⟩ c5 c6 c7 hreg
    have d1 : Rdy (dual K) ψ j (sta D K u (A (pj x)) (cpyN (A (pj x)) i) q m) → X (Φ x) = hst (dual K) ψ pr (sta D K u (A (pj x)) (cpyN (A (pj x)) i) q m) :=
      fun h => c2 hreg x.2 h.1 h.2.1 h.2.2
    have d2 : Rdy (dual K) ψ 0 (sta D K u (A (pj x)) (cpyN (A (pj x)) (i+1)) q' 0) → Y (Φ x) = hst (dual K) ψ pr (sta D K u (A (pj x)) (cpyN (A (pj x)) (i+1)) q' 0) :=
      fun h => c3 hreg x.2 h.1 h.2.1 h.2.2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · rw [← d1 h]; exact c5
    · rw [← d1 h]; exact c6
    · rw [← d2 h]; exact c7
    · rw [← d1 h, ← d2 h']
      rw [c4 hreg] at c1; exact c1
  -- back to the law of the field
  let Z : Set HField := {g | g ∈ Reg K w u ∧ ¬ Good g} ∩ centeredOut (dual K) ⁻¹' Lnd (dual K) (θ-π) (w.outerSteps K) (-u⁻¹)
  have hZ : w.field K Z = 0 := by
    refine hnull Z inter_subset_right ?_
    have h1 : M ((φ ⁻¹' Z) ×ˢ univ) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hgood)
      intro x hx h
      exact hx.1.1.2 (h hx.1.1.1)
    rwa [hM, Measure.prod_prod, measure_univ, mul_one] at h1
  have hc : ∀ᵐ g ∂w.field K, N62_5Fin.crv (dual K) (θ-π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) = (A g).stem := by
    have h1 := N62_5Fin.ae_crv (θ := θ-π) hk hb hz
    rw [← hlaw] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ, hc] with g h1 h2 hreg
  by_contra h3
  refine h1 ⟨⟨hreg, h3⟩, ?_⟩
  show (N62_5Fin.crv _ _ _ _ _).finish ≠ pole
  rw [h2]
  have hr : (A g).regularHit := hreg
  exact fun h4 => OnePoint.coe_ne_infty _ (hr.1.2.2.symm.trans h4)

end IGBlueprint.Lib.N69_3Fin
