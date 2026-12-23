import IGBlueprint.Lib.N44_2FinGeo

/-!
# Node 44.2, step `EdgeStep`: the first arc of the left arm in the unsigned field

`Kern.move`: a kernel is carried back by a symmetry. `arc0`: the record of the first arc. `left_val`: its kernel, and the value of the mean
on the first arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)

section Move

variable {E : HField → HField} {T : HTest → HTest} {c : HTest → ℝ} {ε : ℝ} {ρ : ℂ → ℂ} {a : ℂ → ℝ}

/-- **A kernel is carried back** by a symmetry of the fields. -/
theorem kern_move (mv : Mvh E T c ε ρ a) {P Q : Measure HField} [IsProbabilityMeasure P] (hQ : P.map E = Q) {Y : Type} [MeasurableSpace Y]
    {F : HField → Y} {S S' : Y → Set ℂ} {M : HField → HField} (k : Kern Q F S M) (hS : ∀ y, H \ S' y = ρ '' (H \ S y)) :
    Kern P (F ∘ E) S' (fun h => E (M (E h))) := by
  have hE : AEMeasurable E P := mv.meas.aemeasurable
  have pl : ∀ {p : HField → Prop}, (∀ᵐ h ∂Q, p h) → ∀ᵐ h ∂P, p (E h) := fun hp => ae_of_ae_map hE (by rw [hQ]; exact hp)
  have e : (fun h => ρ '' (H \ S (F (E h)))) = fun h => H \ S' ((F ∘ E) h) := funext fun h => (hS _).symm
  refine ⟨AEMeasurable.comp_aemeasurable (by rw [hQ]; exact k.meas) hE, fun O hO hOH => ?_, ?_, ?_, ?_⟩
  · have h1 := k.sets (ρ '' O) (mv.isOpen_image hO hOH) (mv.image_sub hOH)
    convert h1 using 1
    ext y
    show Disjoint (S' y) O ↔ Disjoint (S y) (ρ '' O)
    have h2 : Disjoint (S' y) O ↔ O ⊆ H \ S' y :=
      ⟨fun h v hv => ⟨hOH hv, fun h' => disjoint_left.1 h h' hv⟩, fun h => disjoint_left.2 fun v hv hv' => (h hv').2 hv⟩
    have h3 : Disjoint (S y) (ρ '' O) ↔ ρ '' O ⊆ H \ S y :=
      ⟨fun h v hv => ⟨mv.image_sub hOH hv, fun h' => disjoint_left.1 h h' hv⟩, fun h => disjoint_left.2 fun v hv hv' => (h hv').2 hv⟩
    rw [h2, h3, hS]
    constructor
    · rintro h _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, e1⟩ := h hv
      rw [← e1, mv.back u hu.1]; exact hu
    · intro h v hv
      exact ⟨ρ v, h ⟨v, hv, rfl⟩, mv.back v (hOH hv)⟩
  · filter_upwards [pl k.isOpen] with h h1
    rw [show H \ S' ((F ∘ E) h) = _ from hS _]
    exact mv.isOpen_image h1 sdiff_subset
  · have h1 := mv.toMov.green_pull (A := fun h => H \ S (F h)) hQ k.meas (k.isOpen.mono fun h h1 => ⟨h1, sdiff_subset⟩) k.green
    rw [e] at h1; exact h1
  · filter_upwards [pl k.isOpen, pl k.harm] with h h1 h2
    rw [show H \ S' ((F ∘ E) h) = _ from hS _]
    exact (mv.move_rep h1 sdiff_subset h2).1

end Move

/-! ### The left arm -/

variable {K : ℝ} {w : Word} {z : ℂ}

/-- The code of the ray, and the first arc. -/
def arc0 (K : ℝ) (w : Word) (z : ℂ) (h : HField) : RayStd × Curve := (cod K w z h, (inp K w z h).first)

/-- The set removed by the first arc. -/
def rm (y : RayStd × Curve) : Set ℂ := y.2.finiteTrace

theorem measurable_rm {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {y : RayStd × Curve | Disjoint (rm y) O} := by
  have h := ((measurable_snd : Measurable (Prod.snd : RayStd × Curve → Curve)) (N4_5ZR.measurableSet_meet hO)).compl
  convert h using 1
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty, rm]

/-- The value of a mean of the unsigned field on the first arc of the left arm. -/
def LeftVal (K : ℝ) (z : ℂ) (L R c : Curve) (M : HField) : Prop :=
  ∀ (F : ℂ → ℂ) (Θ : ℂ → ℝ) (u v e p p' : ℝ) (b : ℂ), L.finish = realPt p → R.finish = realPt p' → View L R c F u v b e → b ≠ z →
    (e < p ∨ p' < e) → Lift H F Θ → Tendsto Θ (𝓝[H] (v : ℂ)) (𝓝 (2 * sg e)) →
      Tendsto (fun x => hvalue M (F x) - chi (dual K) * Θ x) (𝓝[H] (u : ℂ)) (𝓝 (lam K))

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by have := OnePoint.coe_injective h; exact_mod_cast this

/-- **The first arc of the left arm**: its kernel, and the value of the mean on it. -/
theorem left_val (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ M, Kern (w.unsigned K).law (arc0 K w z) rm M ∧
      ∀ᵐ h ∂(w.unsigned K).law, LeftVal K z (arm flip (inp K w z h) .left).path (arm flip (inp K w z h) .right).path (inp K w z h).first (M h) := by
  have hF := ae_facts h25 h27 hK hw hz
  have := prob_unsigned hK w
  obtain ⟨M, hM⟩ := exists_first h25 h27 hK hw hz
  have hc := mea_cod (w := w) hK hz
  have e1 : ∀ᵐ h ∂(w.unsigned K).law, arc0 K w z h = (cod K w z h, Ray.limitPath hWin z (decR (cod K w z h))) :=
    hF.mono fun h f => by rw [f.dec]; rfl
  have sig : readSigma (w.unsigned K).law (arc0 K w z) = readSigma (w.unsigned K).law (cod K w z) :=
    le_antisymm (sig_fun hc (Φ := fun p => (p, Ray.limitPath hWin z (decR p))) e1)
      (N42_1Fin.readSigma_mono_of (f := fun y : RayStd × Curve => y.1) measurable_fst (ae_of_all _ fun _ => rfl))
  refine ⟨M, ⟨hc.aemeasurable.prodMk (aem_initial (w := w) hK hz .left), fun O hO _ => measurable_rm hO, ae_of_all _ fun h => isOpen_off _, ?_, hM.harm⟩, ?_⟩
  · rw [sig]; exact hM.green
  · filter_upwards [hM.post, ae_geo h25 h27 hK hw hz, hF] with h a1 ⟨q, q', G⟩ f F Θ u v e p p' b h1 h2 h3 h4 h5 h6 h7
    have e2 : p = q := realPt_inj (h1.symm.trans G.footL)
    have e3 : p' = q' := realPt_inj (h2.symm.trans G.footR)
    subst e2 e3
    exact G.west f.run a1 h3 h4 h5 h6 h7

end IGBlueprint.Lib.N44_2Fin
