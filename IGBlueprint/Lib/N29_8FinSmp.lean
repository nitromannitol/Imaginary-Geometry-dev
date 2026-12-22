import IGBlueprint.Lib.N29_7FinKer
import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N27_3K1Pull

/-!
# Node 29.8: two rays in one frame

`Smp`: the canonical rays of a sample of two conical rays with their measurable integers. `nu`: the second ray in
the frame of the grounded first ray. `gr`: the grounded field. `exists_smp`: every sample has this form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- The pair of a canonical ray and the reduced field in its frame. -/
def frm (p : Seed) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (e : Ω → Fin 2 → PlaneRay) (k : Fin 2) (x : Ω) : PlanePair p :=
  (e x k, reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h x)))

/-- A sample of two rays with canonical rays and integers. -/
structure Smp (P : Measure Ω) (p : Seed) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (e : Ω → Fin 2 → PlaneRay) (j : Ω → Fin 2 → ℤ) : Prop where
  good : p.good
  lt : p.q < 4
  fam : conicPair p P θ h γ
  law : ∀ k, HasLawOn P (frm p θ h e k) (entrance p)
  nice : ∀ᵐ x ∂P, ∀ k, Nice (e x k) ∧ Fine (e x k)
  int : ∀ k, AEMeasurable (fun x => j x k) P
  al : ∀ᵐ x ∂P, ∀ k, ((e x k).addIndex (j x k)).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x))
  seq : ∀ᵐ x ∂P, ∀ k, γ x k = ((e x k).addIndex (j x k)).sequence

/-- The second ray in the frame of the first. -/
def nu (e : Ω → Fin 2 → PlaneRay) (j : Ω → Fin 2 → ℤ) (x : Ω) : PlaneRay := (e x 1).addIndex (j x 1 - j x 0)

/-- The grounded field. -/
def gr (p : Seed) (h : Ω → PlaneField) (j : Ω → Fin 2 → ℤ) (x : Ω) : PlaneField := shift (h x) (-(j x 0 : ℝ) * p.r)

theorem Smp.prob (S : Smp P p θ h γ e j) : IsProbabilityMeasure P := S.fam.2.1
theorem Smp.meas_h (S : Smp P p θ h γ e j) : AEMeasurable h P := S.fam.2.2.1.1
theorem Smp.meas_e (S : Smp P p θ h γ e j) (k : Fin 2) : AEMeasurable (fun x => e x k) P :=
  measurable_fst.comp_aemeasurable (S.law k).1

theorem aem_int {i : Ω → ℤ} (hi : AEMeasurable (fun x => (i x : ℝ)) P) : AEMeasurable i P := by
  have h1 : Measurable (round : ℝ → ℤ) := by
    have : (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ := funext fun x => round_eq x
    rw [this]; exact Int.measurable_floor.comp (measurable_id.add_const _)
  refine (h1.comp_aemeasurable hi).congr (ae_of_all _ fun x => ?_)
  exact round_intCast (i x)

theorem exists_smp (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) : ∃ e j, Smp P p θ h γ e j := by
  have hr := N21_3Fin.r_pos hp
  choose e hl he using fun k => sample_ray hp hk hg k
  have hj : ∀ k, ∀ x, ∃ i : ℤ, (∃ i : ℤ, ((e k x).addIndex i).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x)) ∧
      γ x k = ((e k x).addIndex i).sequence) → ((e k x).addIndex i).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x)) ∧
      γ x k = ((e k x).addIndex i).sequence := fun k x => by
    by_cases H : ∃ i : ℤ, ((e k x).addIndex i).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x)) ∧
      γ x k = ((e k x).addIndex i).sequence
    · obtain ⟨i, hi⟩ := H; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h H⟩
  choose j hj using hj
  have h1 : ∀ᵐ x ∂P, ∀ k, Nice (e k x) ∧ Fine (e k x) ∧ ((e k x).addIndex (j k x)).aligned p
      (moveField ⊤ 0 (θ k * p.σ) (h x)) ∧ γ x k = ((e k x).addIndex (j k x)).sequence :=
    ae_all_iff.2 fun k => (he k).mono fun x hx => ⟨hx.1, hx.2.1, hj k x hx.2.2⟩
  refine ⟨fun x k => e k x, fun x k => j k x, hp, hk, hg, hl, h1.mono fun x hx k => ⟨(hx k).1, (hx k).2.1⟩, fun k => ?_,
    h1.mono fun x hx k => (hx k).2.2.1, h1.mono fun x hx k => (hx k).2.2.2⟩
  obtain ⟨I, -, -, hGm, -, hI, -⟩ := exists_reading hp hk
  have hhm : AEMeasurable h P := hg.2.2.1.1
  obtain ⟨φ, hφ⟩ : ∃ φ : LQGMetric.TestC, mass φ = 1 :=
    N25_2Pin.exists_mass_one (V := ⊤) ⟨0, trivial⟩
  have hI' := hI
  rw [← (hl k).2] at hI' hGm
  have h2 := hGm.comp_aemeasurable (hl k).1
  have h3 : AEMeasurable (fun x => (moveField ⊤ 0 (θ k * p.σ) (h x) φ -
      gfield I (e k x, reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h x))) φ) / p.r) P := by
    refine AEMeasurable.div_const (AEMeasurable.sub ?_ ?_) _
    · exact (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable
        ((N28_2Fin.measurable_moveField fun w _ => by rw [N29_1.points_top]; trivial).comp_aemeasurable hhm)
    · exact (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable h2
  refine aem_int (h3.congr ?_)
  filter_upwards [h1, ae_of_ae_map (hl k).1 hI'] with x h4 h5
  obtain ⟨m, hm⟩ := N25_1Fin.exists_turn_rep hr (moveField ⊤ 0 (θ k * p.σ) (h x))
  have h6 := h5 (j k x) m (hm ▸ (h4 k).2.2.1)
  rw [gfield_apply, hφ, mul_one]
  have h7 : moveField ⊤ 0 (θ k * p.σ) (h x) φ = (reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h x))).rep φ + m * p.r := by
    conv_lhs => rw [hm]
    rw [N25_2Pin.shift_apply, hφ, mul_one]
  rw [h7, h6]
  push_cast
  field_simp
  ring

theorem Smp.nu_fine (S : Smp P p θ h γ e j) : ∀ᵐ x ∂P, Fine (nu e j x) := S.nice.mono fun _ hx => (hx 1).2.addIndex _

/-- The frozen grounded data. -/
theorem Smp.frozen (S : Smp P p θ h γ e j) : ∀ᵐ x ∂P, (γ x 0).ground = (e x 0).sequence ∧
    (γ x 0).companion (γ x 1) = (nu e j x).sequence ∧ (γ x 0).groundField p (h x) = gr p h j x := by
  filter_upwards [S.nice, S.seq] with x h1 h2
  have h3 : (γ x 0).groundIndex = -(j x 0) := by rw [h2 0]; exact groundIndex_sequence (h1 0).1 _
  refine ⟨by rw [h2 0]; exact ground_sequence (h1 0).1 _, ?_, ?_⟩
  · show (γ x 1).addIndex _ = _
    rw [h3, h2 1, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    rfl
  · show shift (h x) _ = shift (h x) _
    rw [h3]; push_cast; rfl

end IGBlueprint.Lib.N29_8Fin
