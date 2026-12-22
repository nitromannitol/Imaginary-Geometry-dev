import IGBlueprint.Lib.N21_2FinStop
import IGBlueprint.Lib.N21_2Fin
import IGBlueprint.S21Radial

/-!
# Node 30.4, `OwnRight`: the past of the plane ray is continuous from the right

`plane_right`: an event known from the past of the plane ray at every later time is known from the past at `t`. Given the record
at `t` the inward path is a radial path, and an event known from its past at every positive time is trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint N20_0 N21_2Fin

/-- An event of the radial path known from the past at time zero is trivial. -/
theorem triv0 {q μ w v ρ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) {A : Set Radial}
    (hA : Known (radial q μ (CircleWord.reciprocal w v ρ)) (observed fun r : Radial => r.past 0) A) :
    (∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r ∈ A) ∨ ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r ∉ A := by
  obtain ⟨C, hC, h⟩ := N21_2FinK.known_iff.1 hA
  let c : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ := (fun _ => w, fun i _ => if i = 0 then v else 0, ⊤)
  have h1 : ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r.past 0 = c := by
    filter_upwards [ae_recip (q := q) (μ := μ) hρ hx] with r hr
    obtain ⟨a1, -, -, a4, a5, a6⟩ := hr
    refine Prod.ext (funext fun s => ?_) (Prod.ext (funext fun i => funext fun s => ?_) ?_)
    · show r.W (min 0 s) = w
      rw [min_eq_left zero_le, a5]
    · show r.V i (min 0 s) = if i = 0 then v else 0
      split_ifs with hi
      · rw [hi, min_eq_left zero_le, a6]
      · rw [a4 i (Nat.one_le_iff_ne_zero.2 hi)]
    · show (if r.life ≤ ((0 : ℝ≥0) : ℝ≥0∞) then r.life else ⊤) = ⊤
      rw [a1]; simp
  by_cases hc : c ∈ C
  · left; filter_upwards [h, h1] with r h2 h3; exact h2.2 (h3 ▸ hc)
  · right; filter_upwards [h, h1] with r h2 h3 h4; exact hc (h3 ▸ h2.1 h4)

/-- The record is read from the past. -/
def recOf (ρ t : ℝ) (y : ℝ → ℂ × ℝ × ℂ) : PlaneRecord :=
  (t, y, CircleWord.reciprocal (-Complex.arg (y t).1) (-Complex.arg (y t).1 - (y t).2.1) ρ)

theorem measurable_recOf (ρ t : ℝ) : Measurable (recOf ρ t) := by
  have h1 : Measurable fun y : ℝ → ℂ × ℝ × ℂ => -Complex.arg (y t).1 :=
    (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply t))).neg
  have h2 : Measurable fun y : ℝ → ℂ × ℝ × ℂ => (y t).2.1 := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))
  exact measurable_const.prodMk (measurable_id.prodMk ((N20_0.measurable_reciprocalWord ρ).comp (h1.prodMk (h1.sub h2))))

theorem recOf_past (ρ t : ℝ) (e : PlaneRay) : recOf ρ t (e.past t) = e.record ρ t := by
  have h1 : (e.past t) t = (cis (e.U t), e.X t, e.η t) := by
    show (cis (e.U (min t t)), e.X (min t t), e.η (min t t)) = _
    rw [min_self]
  unfold recOf
  rw [h1]
  rfl

/-- **The past of the plane ray is continuous from the right.** -/
theorem plane_right {p : Seed} (hp : p.good) {A : Set PlaneRay} {t : ℝ}
    (hA : ∀ s > t, Known p.rayLaw (observed fun e : PlaneRay => e.past s) A) :
    Known p.rayLaw (observed fun e : PlaneRay => e.past t) A := by
  have : Fact p.good := ⟨hp⟩
  obtain ⟨L, hL⟩ := (IGBlueprint.n21_1 p.q p.b p.C hp.1).2
  obtain ⟨K, hKm, hK⟩ := exists_fibre hL.1
  let u : ℕ → ℝ≥0 := fun j => 1 / ((j : ℝ≥0) + 1)
  have hu : ∀ j, 0 < u j := fun j => by positivity
  choose C hC hCe using fun j : ℕ => N21_2FinK.known_iff.1 (hA (t + u j) (by have : (0 : ℝ) < u j := hu j; linarith))
  let B : ℕ → Set (PlaneRecord × Radial) := fun j => {x | pastGlue t (u j) (x.1, x.2.past (u j)) ∈ C j}
  have hB : ∀ j, MeasurableSet (B j) := fun j =>
    ((measurable_pastGlue t _).comp (measurable_fst.prodMk ((N20_1Z.measurable_past _).comp measurable_snd))) (hC j)
  have h1 : ∀ j, ∀ᵐ e ∂p.rayLaw, e ∈ A ↔ cutPair p t e ∈ B j := fun j => by
    filter_upwards [hCe j, ae_fine hp] with e h2 h3
    show _ ↔ pastGlue t (u j) (e.record p.ρ t, (e.inward t).past (u j)) ∈ C j
    rw [pastGlue_eq h3]; exact h2
  have h2 : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ t), ∀ j,
      ∀ᵐ r ∂radial p.q (p.b/Real.sqrt p.q) (word z), (z, r) ∈ B 0 ↔ (z, r) ∈ B j := by
    rw [ae_all_iff]
    intro j
    refine ae_fiber (A := {x | x ∈ B 0 ↔ x ∈ B j}) K hL hK t ((hB 0).iff (hB j)) ?_
    filter_upwards [h1 0, h1 j] with e h3 h4
    exact h3.symm.trans h4
  have h3 : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ t),
      (∀ᵐ r ∂radial p.q (p.b/Real.sqrt p.q) (word z), (z, r) ∈ B 0) ∨
        ∀ᵐ r ∂radial p.q (p.b/Real.sqrt p.q) (word z), (z, r) ∉ B 0 := by
    filter_upwards [h2, ae_legal hp t] with z hz hl
    obtain ⟨w, v, hx, hwz⟩ := hl
    rw [hwz] at hz ⊢
    refine triv0 (A := {r | (z, r) ∈ B 0}) hp.2 hx (known_past_right hp.1 hp.2 hx fun s hs => ?_)
    obtain ⟨j, hj⟩ := NNReal.exists_nat_pos_inv_lt hs |>.imp fun j hj => hj
    have h4 : Known (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ))
        (observed fun r : Radial => r.past (u j)) {r | (z, r) ∈ B 0} :=
      N21_2FinK.known_iff.2 ⟨(fun y => pastGlue t (u j) (z, y)) ⁻¹' C j,
        ((measurable_pastGlue t _).comp measurable_prodMk_left) (hC j), hz j⟩
    refine known_mono (observed_radPast_mono ?_) h4
    have h5 : u j ≤ (j : ℝ≥0)⁻¹ := by
      show 1 / ((j : ℝ≥0) + 1) ≤ _
      rw [one_div]
      exact inv_anti₀ (by exact_mod_cast hj.1) (by simp)
    exact h5.trans hj.2.le
  -- the records on which the event holds
  let κ : Kernel PlaneRecord Radial := (wordK K).map Prod.fst
  have hκ : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ t), κ z = radial p.q (p.b/Real.sqrt p.q) (word z) := by
    filter_upwards [ae_legal hp t] with z hl
    show ((wordK K).map Prod.fst) z = _
    rw [Kernel.map_apply _ measurable_fst, show wordK K z = K (word z) from rfl, fst_kernel K hL hK hl.ordered]
  let Z : Set PlaneRecord := {z | κ z (Prod.mk z ⁻¹' B 0) = 1}
  have hZ : MeasurableSet Z := (Kernel.measurable_kernel_prodMk_left (hB 0)) (measurableSet_singleton 1)
  have h4 : ∀ᵐ e ∂p.rayLaw, cutPair p t e ∈ B 0 ↔ e.record p.ρ t ∈ Z := by
    have h5 : p.rayLaw.map (cutPair p t) = (p.rayLaw.map fun e => e.record p.ρ t) ⊗ₘ κ :=
      (ray_givenL K hL hK (recordStop_time _ t)).map_eq
    have h6 : ∀ᵐ x ∂p.rayLaw.map (cutPair p t), x ∈ B 0 ↔ x.1 ∈ Z := by
      rw [h5]
      refine Measure.ae_compProd_of_ae_ae ((hB 0).iff (measurable_fst hZ)) ?_
      have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ((wordK K).map Prod.fst))
      filter_upwards [h3, hκ] with z h7 h8
      rw [← h8] at h7
      rcases h7 with h7 | h7
      · have h9 : z ∈ Z := (prob_compl_eq_zero_iff₀ ((measurable_prodMk_left (hB 0)).nullMeasurableSet)).1 h7
        filter_upwards [h7] with r hr using iff_of_true hr h9
      · have h9 : z ∉ Z := fun h9 => by
          have h10 : κ z (Prod.mk z ⁻¹' B 0) = 0 := measure_eq_zero_iff_ae_notMem.2 h7
          have h11 : κ z (Prod.mk z ⁻¹' B 0) = 1 := h9
          rw [h10] at h11; exact zero_ne_one h11
        filter_upwards [h7] with r hr using iff_of_false hr h9
    exact ae_of_ae_map (aem_cutPair hp t) h6
  refine N21_2FinK.known_iff.2 ⟨recOf p.ρ t ⁻¹' Z, measurable_recOf p.ρ t hZ, ?_⟩
  filter_upwards [h1 0, h4] with e h5 h6
  rw [h5, h6, mem_preimage, recOf_past]

end IGBlueprint.Lib.N30_4FinOwR
