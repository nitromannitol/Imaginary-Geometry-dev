import IGBlueprint.Lib.N40_4FinLoc
import IGBlueprint.Lib.N40_4FinCnd

/-!
# Node 40.4: the conditional free field, given one more datum

`green_step`: let `D` be a free field in `A` given the data `c` and the residual. If on an event `E` the data `c` determine the datum `R`
and the event, then `D` has the same property under the conditional laws given `R` which live on `E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N29_8Plane (Hol green_field_congr)

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {J : Measure PlaneField}
  [IsProbabilityMeasure J] {R : PlaneField → X} {k : X → Measure PlaneField} {c : PlaneField → Y} {D : PlaneField → PlaneField}
  {A : PlaneField → Set ℂ} {E : Set PlaneField} {q : PlaneField → Prop}

theorem hol_empty : Hol (∅ : Set ℂ) := by
  have e : (∅ : Set ℂ)ᶜ = univ := compl_empty
  exact ⟨by rw [e]; exact isClosed_univ, by rw [e]; exact isConnected_univ, by rw [e]; exact mem_univ _, ⟨1, by rw [e]; exact mem_univ _, one_ne_zero⟩⟩

theorem green_cgr {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D D' : Ω → PlaneField} {A A' : Ω → Set ℂ}
    (h : GreenGiven P G D (fun _ => 0) A) (hD : ∀ᵐ ω ∂P, D ω = D' ω) (hA : ∀ᵐ ω ∂P, A ω = A' ω) : GreenGiven P G D' (fun _ => 0) A' := by
  have h1 := green_field_congr hD h
  refine ⟨h1.1, h1.2.1, fun φ => (h1.2.2 φ).trans ?_⟩
  filter_upwards [hA] with ω a
  rw [a]

/-- **One more datum.** -/
theorem green_step (hR : AEMeasurable R J) (hk : Given J R id k) (hc : AEMeasurable c J) (hD : AEMeasurable D J) (hA : ∀ᵐ ω ∂J, Hol (A ω))
    (h : GreenGiven J (readSigma J fun h => (c h, h - D h)) D (fun _ => 0) A) (hE : NullMeasurableSet E J) (hq : ∀ᵐ ω ∂J, q ω)
    (h1 : ∀ ω ω', q ω → q ω' → ω ∈ E → c ω = c ω' → ω' ∈ E ∧ R ω = R ω') :
    ∀ᵐ r ∂J.map R, (∀ᵐ ω ∂k r, ω ∈ E) → GreenGiven (k r) (readSigma (k r) fun h => (c h, h - D h)) D (fun _ => 0) A := by
  classical
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have msub : ∀ {D : PlaneField → PlaneField}, AEMeasurable D J → AEMeasurable (fun h => h - D h) J := fun h =>
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (aemeasurable_id.prodMk h)
  have hF : AEMeasurable (fun h => (c h, h - D h)) J := hc.prodMk (msub hD)
  set F := fun h : PlaneField => (c h, h - D h) with hFd
  set F₁ := hF.mk F with hF1
  set R₁ := hR.mk R with hR1
  set E₁ := toMeasurable J E with hE1
  have mE : MeasurableSet E₁ := measurableSet_toMeasurable _ _
  have eE : ∀ᵐ ω ∂J, ω ∈ E₁ ↔ ω ∈ E := (hE.toMeasurable_ae_eq).mono fun ω hω => iff_of_eq hω
  have hq' : ∀ᵐ ω ∂J, q ω ∧ F ω = F₁ ω ∧ R ω = R₁ ω ∧ (ω ∈ E₁ ↔ ω ∈ E) := by
    filter_upwards [hq, hF.ae_eq_mk, hR.ae_eq_mk, eE] with ω a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have det : ∀ ω ω', (q ω ∧ F ω = F₁ ω ∧ R ω = R₁ ω ∧ (ω ∈ E₁ ↔ ω ∈ E)) → (q ω' ∧ F ω' = F₁ ω' ∧ R ω' = R₁ ω' ∧ (ω' ∈ E₁ ↔ ω' ∈ E)) →
      ω ∈ E₁ → F₁ ω = F₁ ω' → ω' ∈ E₁ ∧ R₁ ω = R₁ ω' := by
    intro ω ω' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hω e
    have e' : c ω = c ω' := congrArg Prod.fst (a2.trans (e.trans b2.symm))
    obtain ⟨d1, d2⟩ := h1 ω ω' a1 b1 (a4.1 hω) e'
    exact ⟨b4.2 d1, a3.symm.trans (d2.trans b3)⟩
  have m1 : Measurable F₁ := hF.measurable_mk
  have m2 : Measurable R₁ := hR.measurable_mk
  have mF : Measurable fun ω => (R₁ ω, F₁ ω) := m2.prodMk m1
  have r1 : Rdb (readSigma J F₁) E₁ fun ω => (R₁ ω, F₁ ω) := rd_of_det m1 mF mE hq' fun ω ω' a b hω e => by
    obtain ⟨d1, d2⟩ := det ω ω' a b hω e
    exact ⟨d1, by rw [d2, e]⟩
  have r2 : Rdb (readSigma J fun ω => (R₁ ω, F₁ ω)) E₁ F₁ := rd_of_det mF m1 mE hq' fun ω ω' a b hω e =>
    ⟨(det ω ω' a b hω (congrArg Prod.snd e)).1, congrArg Prod.snd e⟩
  have g1 : GreenGiven J (readSigma J F₁) D (fun _ => 0) A := by
    rw [← N42_1Fin.readSigma_congr hF.ae_eq_mk]; exact h
  have g2 := green_loc r1 r2 hD g1
  have e3 : readSigma J (fun ω => (R₁ ω, F₁ ω)) = readSigma J fun ω => (R ω, F ω) := N42_1Fin.readSigma_congr (by
    filter_upwards [hF.ae_eq_mk, hR.ae_eq_mk] with ω a b; rw [a, b])
  rw [e3] at g2
  have mD' : AEMeasurable (fun ω => if ω ∈ E₁ then D ω else 0) J := by
    refine ⟨fun ω => if ω ∈ E₁ then hD.mk D ω else 0, Measurable.ite mE hD.measurable_mk measurable_const, ?_⟩
    filter_upwards [hD.ae_eq_mk] with ω a; rw [a]
  have : StdAe (J.map R) := ⟨X, _, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have g3 := green_given hk this hF mD' (A := fun ω => if ω ∈ E₁ then A ω else ∅) (by
    filter_upwards [hA] with ω a
    split_ifs
    · exact a
    · exact hol_empty) g2
  have hPs : StdAe J := ⟨PlaneField, _, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have t1 := trans_ae hk hPs this (q := fun _ y => y ∈ E₁ ↔ y ∈ E) eE
  filter_upwards [g3, t1] with r a1 a2 a3
  have a4 : ∀ᵐ ω ∂k r, ω ∈ E₁ := by filter_upwards [a2, a3] with ω b1 b2 using b1.2 b2
  exact green_cgr a1 (a4.mono fun ω hω => ite_eq_left hω) (a4.mono fun ω hω => ite_eq_left hω)

end IGBlueprint.Lib.N40_4Fin
