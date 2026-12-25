import MoT.S03J1D
import MoT.S03A11A
import MoT.S05M6

/-!
# 3.J4, part E: from almost every similarity to every one

The rule `R` is read in the chart `q`, and its value is carried back. For almost every `q` this is the field, also if the field is seen in
another fixed chart; `S03A11.exists_pick` reads the point which carries the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J1

open MoT.Anc MoT.Sk03

variable {n : ℕ}

/-- The field carried back from the chart `q`. -/
def goBack (γ : ℝ) (p : PlaneField × Sim) : PlaneField := chg γ ⊤ (simil p.2.1.1⁻¹ (-p.2.1.2 / p.2.1.1)) p.1

/-- The input `x` (marks and area), moved to the chart `q`. -/
def moved (x : ((Fin n → ℂ) × Measure ℂ) × Sim) : (Fin n → ℂ) × Measure ℂ :=
  (backMarks x.2.1.1 x.2.1.2 x.1.1, (fine x.1.2).map (inv x.2.1.1 x.2.1.2))

/-- The rule `R` applied in the chart `q`, and the field carried back. -/
def tryAt (γ : ℝ) (R : (Fin n → ℂ) × Measure ℂ → PlaneField) (x : ((Fin n → ℂ) × Measure ℂ) × Sim) : PlaneField :=
  goBack γ (R (moved x), x.2)

theorem m1 : Measurable fun q : Sim => q.1.1 := measurable_fst.comp measurable_subtype_coe
theorem m2 : Measurable fun q : Sim => q.1.2 := measurable_snd.comp measurable_subtype_coe

theorem simil_meas (z : ℂ) : Measurable fun q : Sim => simil q.1.1⁻¹ (-q.1.2 / q.1.1) z := by
  unfold simil; exact (m1.inv.mul_const z).add (m2.neg.div m1)

theorem goBack_meas (γ : ℝ) : Measurable (goBack γ) :=
  S05M6.measurable_chg_family (Ω := Sim) (U := ⊤) (V := ⊤) (F := fun q => simil q.1.1⁻¹ (-q.1.2 / q.1.1)) γ
    (fun q => conf_top (inv_ne_zero q.2) _) fun z _ => simil_meas z

theorem inv_meas : Measurable fun p : Sim × ℂ => inv p.1.1.1 p.1.1.2 p.2 := by
  unfold inv
  exact (measurable_snd.sub (m2.comp measurable_fst)).div (m1.comp measurable_fst)

theorem back_meas : Measurable fun x : (Fin n → ℂ) × Sim => backMarks x.2.1.1 x.2.1.2 x.1 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold backMarks
  exact (((measurable_pi_apply i).comp measurable_fst).sub (m2.comp measurable_snd)).div (m1.comp measurable_snd)

theorem moved_meas : Measurable (moved (n := n)) := by
  have p1 : Measurable fun x : ((Fin n → ℂ) × Measure ℂ) × Sim => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have p2 : Measurable fun x : ((Fin n → ℂ) × Measure ℂ) × Sim => (x.1.2, x.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have a1 := back_meas.comp p1
  have a2 := (push_meas (F := fun q : Sim => inv q.1.1 q.1.2) inv_meas).comp p2
  exact a1.prodMk a2

theorem tryAt_meas (γ : ℝ) {R : (Fin n → ℂ) × Measure ℂ → PlaneField} (hR : Measurable R) : Measurable (tryAt γ R) := by
  have a : Measurable fun x : ((Fin n → ℂ) × Measure ℂ) × Sim => (R (moved x), x.2) := (hR.comp moved_meas).prodMk measurable_snd
  exact (goBack_meas γ).comp a

/-- **3.J4.** -/
theorem all_simil_aux : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (R : (Fin n → ℂ) × Measure ℂ → PlaneField) (hR : Measurable R),
    ∃ R' : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable R' ∧
      ∀ (p : Fin n → ℂ) (h : PlaneField), AreaGood γ (restrictField (offMarks p) h) →
        (∀ᵐ q : {q : ℂ × ℂ // q.1 ≠ 0} ∂(volume.comap Subtype.val),
          R (markedArea γ (backMarks q.1.1 q.1.2 p) (chg γ ⊤ (simil q.1.1 q.1.2) h)) = chg γ ⊤ (simil q.1.1 q.1.2) h) →
        ∀ a b : ℂ, a ≠ 0 → R' (markedArea γ (backMarks a b p) (chg γ ⊤ (simil a b) h)) = chg γ ⊤ (simil a b) h := by
  intro γ hγ n R hR
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨pick, hpick, hpick'⟩ := S03A11.exists_pick PlaneField
  have hK := tryAt_meas γ hR
  set ν := sm.toFinite with hν
  refine ⟨fun x => pick (ν.map fun q => tryAt γ R (x, q)), ?_, fun p h H hae a b ha => ?_⟩
  · refine hpick.comp ?_
    have h1 : (fun x => ν.map fun q : Sim => tryAt γ R (x, q)) = fun x => (ν.map (Prod.mk x)).map (tryAt γ R) := by
      funext x
      rw [Measure.map_map hK measurable_prodMk_left]
      rfl
    rw [h1]
    exact (Measure.measurable_map _ hK).comp Measurable.map_prodMk_left
  set k := chg γ ⊤ (simil a b) h with hk
  have H' := good_move hγ ha b p h H
  have hm : Measurable fun q : Sim => tryAt γ R (markedArea γ (backMarks a b p) k, q) := hK.comp measurable_prodMk_left
  have : IsProbabilityMeasure (ν.map fun q : Sim => tryAt γ R (markedArea γ (backMarks a b p) k, q)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  refine hpick' _ _ ?_
  refine (ae_map_iff hm.aemeasurable (measurableSet_singleton k)).2 ?_
  rw [hν, ae_toFinite]
  have h2 := sm_comp ha b (p := fun q => R (markedArea γ (backMarks q.1 q.2 p) (chg γ ⊤ (simil q.1 q.2) h)) =
    chg γ ⊤ (simil q.1 q.2) h) hae
  filter_upwards [h2] with q hq
  show tryAt γ R (markedArea γ (backMarks a b p) k, q) = k
  have e1 := area_move hγ q.2 q.1.2 (backMarks a b p) k H'
  have hq' : R (markedArea γ (backMarks q.1.1 q.1.2 (backMarks a b p)) (chg γ ⊤ (simil q.1.1 q.1.2) k)) =
      chg γ ⊤ (simil q.1.1 q.1.2) k := by
    rw [back_comp ha q.2, hk, chg_simil γ ha q.2]; exact hq
  rw [e1] at hq'
  have e2 : fine (markedArea γ (backMarks a b p) k).2 = (markedArea γ (backMarks a b p) k).2 := fine_good H'
  show chg γ ⊤ _ (R (backMarks q.1.1 q.1.2 (backMarks a b p), (fine (markedArea γ (backMarks a b p) k).2).map _)) = k
  rw [e2, hq', chg_back γ q.2]

end MoT.S03J1
