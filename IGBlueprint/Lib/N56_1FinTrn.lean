import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N20_1G

/-!
# Node 56.1: turning the disk

`Dk` does not depend on the start angle. The paths from `w` and `w'` with the same gap come from one Brownian path by a turn, so every
almost sure property which is invariant under turns passes from `w` to `w'`; measurability is not needed (`ae_turn`). `Tn` turns a path to the
start angle `0`; it is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis vis_turn cis_mul)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

/-- The path turned by the angle `c`. -/
def tn (c : ℝ) (r : Radial) : Radial :=
  ⟨fun t => c + r.W t, fun i => if i = 0 then fun t => c + r.V 0 t else r.V i, r.life⟩

theorem tn_tn (c d : ℝ) (r : Radial) : tn c (tn d r) = tn (c + d) r := by
  simp only [tn, Radial.mk.injEq, and_true]
  refine ⟨funext fun t => by ring, funext fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi; simp only [ite_true]; funext t; ring
  · simp only [ite_eq_right hi]

theorem tn_zero (r : Radial) : tn 0 r = r := by
  cases r
  simp only [tn, zero_add, Radial.mk.injEq, and_true, true_and]
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

theorem cis_ne (c : ℝ) : cis c ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact one_pos)

theorem cis_zero' : cis 0 = 1 := by simp [cis]

/-- `Dk` for a path which is a turn of `r`, with the force counted in any turn. -/
theorem dk_of {r s : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen s.W) (hW : s.W = fun t => c + r.W t)
    (hV : ∀ t, cis (s.V 0 t) = cis c * cis (r.V 0 t)) (h : Dk s) : Dk r := by
  have hB : AllGen fun t => c + r.W t := hW ▸ hA'
  have htip : ∀ t, s.tip t = cis c * r.tip t := fun t => by
    show radialTip s.W t = cis c * radialTip r.W t
    rw [hW]; exact N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hB.gen0 _)
  have hvis : ∀ z, Vis r.W 2 z → Vis s.W 2 (cis c * z) := by
    rintro z ⟨t, ht, hz⟩
    exact ⟨t, ht, fun i => (htip (t i)).trans (by rw [← hz i]; rfl)⟩
  have hcirc : ∀ z : ℂ, z ∈ circle → cis c * z ∈ circle := fun z hz => by
    rw [circle, mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_mul, norm_cis, one_mul, hz]
  have hst : ∀ z : ℂ, z ≠ cis (r.W 0) → cis c * z ≠ cis (s.W 0) := fun z hz he => by
    rw [hW] at he
    exact hz (mul_left_cancel₀ (cis_ne c) (he.trans (cis_mul c (r.W 0))))
  refine ⟨fun t hc hm hn hv => ?_, ?_⟩
  · refine h.col t ?_ (by rw [htip]; exact hcirc _ hm) (by rw [htip]; exact hst _ hn) (by rw [htip]; exact hvis _ hv)
    show cis (s.V 0 t) = cis (s.W t)
    rw [hV, hc, hW, ← cis_mul]
  · have h1 := h.cnt.preimage (f := fun z : ℂ => cis c * z) (mul_right_injective₀ (cis_ne c))
    refine h1.mono ?_
    rintro z ⟨h2, h3, h4⟩
    exact ⟨hcirc z h2, hst z h3, hvis z h4⟩

theorem dk_tn {r : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen (tn c r).W) (h : Dk (tn c r)) : Dk r :=
  dk_of (c := c) hA hA' rfl (fun t => by simp only [tn, ite_true]; exact cis_mul _ _) h

theorem tn_dk {r : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen (tn c r).W) (h : Dk r) : Dk (tn c r) := by
  have e : tn (-c) (tn c r) = r := by rw [tn_tn, neg_add_cancel, tn_zero]
  exact dk_tn (c := -c) hA' (by rw [e]; exact hA) (by rw [e]; exact h)

/-- A measurable set of full measure on which an almost sure property holds. -/
theorem exists_full {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∃ S, MeasurableSet S ∧ (∀ x ∈ S, p x) ∧ ν Sᶜ = 0 :=
  ⟨(toMeasurable ν {x | ¬ p x})ᶜ, (measurableSet_toMeasurable _ _).compl,
    fun _ hx => not_not.1 fun hn => hx (subset_toMeasurable _ _ hn), by rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 h⟩

variable {q ρ μ x : ℝ}

/-- **Every property which is invariant under turns passes to all start angles.** -/
theorem ae_turn (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {p : Radial → Prop} {w : ℝ}
    (hp : ∀ c r, AllGen r.W → AllGen (tn c r).W → p r → p (tn c r)) (h : ∀ᵐ r ∂OneRadial q ρ μ w x, p r) (w' : ℝ) :
    ∀ᵐ r ∂OneRadial q ρ μ w' x, p r := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hB0 := RadTransfer.canonBM0_zero
  have hm : ∀ v, OneRadial q ρ μ v x = P.map (radProc q ρ μ v x RadTransfer.canonBM0) := fun v =>
    OneUnique.radial_eq_map hρ hx hB hBm hBc hB0
  have hR : ∀ v, Measurable (radProc q ρ μ v x RadTransfer.canonBM0) := fun v => measurable_radProc hBm hBc hρ
  have hg : ∀ v, ∀ᵐ r ∂OneRadial q ρ μ v x, AllGen r.W := fun v => N23_1Fin.ae_allGen hq hρ hx
  have g0 := hg w
  have g1 := hg w'
  rw [hm] at h g0 g1
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  filter_upwards [ae_of_ae_map (hR w).aemeasurable h, ae_of_ae_map (hR w).aemeasurable g0,
    ae_of_ae_map (hR w').aemeasurable g1, ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with f h1 h2 h3 h4
  have e : radProc q ρ μ w' x RadTransfer.canonBM0 f = tn (w' - w) (radProc q ρ μ w x RadTransfer.canonBM0 f) := by
    unfold radProc
    rw [ite_eq_left h4.1, ite_eq_left h4.1]
    simp only [build, tn, Radial.mk.injEq, and_true]
    refine ⟨funext fun t => by ring, funext fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi; simp only [ite_true]; funext t; ring
    · simp only [ite_eq_right hi]
  rw [e] at h3 ⊢
  exact hp _ _ h2 h3 h1

/-! ### The start angle zero -/

/-- The path turned to the start angle `0`. -/
def Tn (r : Radial) : Radial := tn (-r.W 0) r

theorem Tn_tn (c : ℝ) (r : Radial) : Tn (tn c r) = Tn r := by
  unfold Tn
  rw [tn_tn]
  congr 1
  simp only [tn]; ring

theorem Tn_of {r : Radial} (h : r.W 0 = 0) : Tn r = r := by rw [Tn, h, neg_zero, tn_zero]

theorem measurable_Tn : Measurable Tn := by
  have hobs := RadTransfer.measurable_obs
  have hcont : ∀ r : Radial, (Continuous (Tn r).W ∧ ∀ i, Continuous ((Tn r).V i)) ↔
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := by
    have h1 : ∀ c r, (Continuous r.W ∧ ∀ i, Continuous (r.V i)) →
        (Continuous (tn c r).W ∧ ∀ i, Continuous ((tn c r).V i)) := fun c r h => by
      refine ⟨continuous_const.add h.1, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; simp only [tn, ite_true]; exact continuous_const.add (h.2 0)
      · simp only [tn, ite_eq_right hi]; exact h.2 i
    refine fun r => ⟨fun h => ?_, h1 _ r⟩
    have h2 := h1 (r.W 0) _ h
    rwa [Tn, tn_tn, add_neg_cancel, tn_zero] at h2
  let g : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool := fun p =>
    (fun t => -p.1 0 + p.1 t, fun i => if i = 0 then fun t => -p.1 0 + p.2.1 0 t else p.2.1 i, p.2.2.1, p.2.2.2)
  have hg : Measurable g := by
    refine Measurable.prodMk (Measurable.of_eval fun t => by fun_prop) (Measurable.prodMk (Measurable.of_eval fun i => ?_) (by fun_prop))
    by_cases hi : i = 0
    · subst hi; simp only [ite_true]; exact Measurable.of_eval fun t => by fun_prop
    · simp only [ite_eq_right hi]; fun_prop
  have hm : Measurable fun r : Radial => ((Tn r).W, (Tn r).V, (Tn r).life,
      decide (Continuous (Tn r).W ∧ ∀ i, Continuous ((Tn r).V i))) := by
    have e : (fun r : Radial => ((Tn r).W, (Tn r).V, (Tn r).life,
        decide (Continuous (Tn r).W ∧ ∀ i, Continuous ((Tn r).V i)))) =
        g ∘ fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) := by
      funext r
      simp only [hcont]
      rfl
    rw [e]; exact hg.comp hobs
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

end IGBlueprint.Lib.N56_1Fin
