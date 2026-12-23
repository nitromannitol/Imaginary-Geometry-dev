import IGBlueprint.Lib.N40_4FinArc
import IGBlueprint.Lib.N40_4FinOri
import IGBlueprint.Lib.N40_4FinPrt

/-!
# Node 40.4: the two walls are ordered lines and the upper one is below the next sheet of the lower one

`Two f g`: the facts about the two lines used for the shape of the gaps. `ae_two`: they hold for the walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N40_3Fin (wl ae_order sigma_facts base_part Band)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_of_down Gap)
open IGBlueprint.Lib.N29_2 (properLine_deck)

variable {p : Seed} {K : ℝ} {f g : ℝ → ℂ}

/-- Two ordered lines, the second below the next sheet of the first, with a gap between them. -/
structure Two (f g : ℝ → ℂ) : Prop where
  lo : ProperLine f
  up : ProperLine g
  le : Below f g
  next : Below g (deck 1 ∘ f)
  gap : (Gap f g).Nonempty

theorem wl_eq {h : PlaneField} {θ : ℝ} (hf : N29_7Fin.Fine (originRay p θ h)) : wl p θ h = (originRay p θ h).tipLog := by
  rw [show wl p θ h = _ from (N29_7Fin.sheet_line hf p θ 0).2.1, N29_5Fin.deck_zero_comp]

/-- The origin ray of an angle moved by a whole period is the origin ray of the shifted field. -/
theorem originRay_add (hσ : 0 < p.σ) (θ : ℝ) (h : PlaneField) :
    originRay p (θ + p.r / p.σ) h = originRay p θ (shift h (((1 : ℤ) : ℝ) * p.r)) := by
  have e : shift h ((θ + p.r / p.σ) * p.σ) = shift (shift h (((1 : ℤ) : ℝ) * p.r)) (θ * p.σ) := by
    rw [N25_2Pin.shift_shift]; congr 1; rw [add_mul, div_mul_cancel₀ _ hσ.ne']; push_cast; ring
  unfold originRay
  rw [e]

theorem below_of_downSet (hf : ProperLine f) (hg : ProperLine g) (h : downSet f ⊆ downSet g) : Below f g :=
  below_of_down hf hg fun _ hz => closure_mono h (hf.subset_closure_sides hz).2

theorem isClosed_rg (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← hcov]
  exact hU.union hD

/-- A continuous path without an arc on either of two lines has a point off both. -/
theorem exists_off_two {x : ℝ → ℂ} (hf : ProperLine f) (hx : Continuous x)
    (h : ∀ u v, u < v → ¬ x '' Icc u v ⊆ range f) (h' : ∀ u v, u < v → ¬ x '' Icc u v ⊆ range g) :
    ∃ t, x t ∉ range f ∧ x t ∉ range g := by
  obtain ⟨_, ⟨t, -, rfl⟩, h1⟩ := not_subset.1 (h 0 1 one_pos)
  obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 (hx.continuousAt.eventually ((isClosed_rg hf).isOpen_compl.mem_nhds h1))
  obtain ⟨_, ⟨s, hs, rfl⟩, h4⟩ := not_subset.1 (h' t (t + e/2) (by linarith))
  refine ⟨s, h3 ?_, h4⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- **The walls are ordered lines with a gap.** -/
theorem ae_two (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, Two (wl p (π/2) h.rep) (wl p (3*π/2) h.rep) := by
  have hk := sector_q_lt hp
  have hg := hp.2.2.1
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  have key : ∀ᵐ h ∂wpField p.r, Below (wl p (π/2) h.rep) (wl p (3*π/2) h.rep) ∧
      Below (wl p (3*π/2) h.rep) (deck 1 ∘ wl p (π/2) h.rep) := by
    have hd : ∀ᵐ h ∂wpField p.r, wl p (π/2 + p.r / p.σ) h.rep = deck 1 ∘ wl p (π/2) h.rep := by
      filter_upwards [ae_origin_line hp (π/2), ae_fine_origin hp (π/2 + p.r / p.σ)] with h a1 a2
      rw [wl_eq a2, wl_eq a1.1, originRay_add hσ, (a1.2 1).1]
      funext t
      rw [N29_1.tipLog_addIndex]; simp [deck]
    rcases hrσ.eq_or_lt with e | hlt
    · have e' : 3*π/2 = π/2 + p.r / p.σ := by rw [← e]; ring
      rw [e']
      -- through the middle ray
      filter_upwards [hd, ae_order hg hk (α := π/2) (β := π) ⟨by linarith, by linarith⟩,
        ae_order hg hk (α := π) (β := π/2 + p.r / p.σ) ⟨by linarith, by linarith⟩, ae_fine_origin hp (π/2),
        ae_fine_origin hp (π/2 + p.r / p.σ)] with h a0 a1 a2 a3 a4
      have l1 : ProperLine (wl p (π/2) h.rep) := wl_eq a3 ▸ a3.line
      have l2 : ProperLine (wl p (π/2 + p.r / p.σ) h.rep) := wl_eq a4 ▸ a4.line
      exact ⟨below_of_downSet l1 l2 (a1.trans a2), a0 ▸ Below.refl _⟩
    · filter_upwards [hd, ae_order hg hk (α := π/2) (β := 3*π/2) ⟨by linarith, by linarith⟩,
        ae_order hg hk (α := 3*π/2) (β := π/2 + p.r / p.σ) ⟨by linarith, by linarith⟩, ae_fine_origin hp (π/2),
        ae_fine_origin hp (3*π/2), ae_fine_origin hp (π/2 + p.r / p.σ)] with h a0 a1 a2 a3 a4 a5
      have l1 : ProperLine (wl p (π/2) h.rep) := wl_eq a3 ▸ a3.line
      have l2 : ProperLine (wl p (3*π/2) h.rep) := wl_eq a4 ▸ a4.line
      have l3 : ProperLine (wl p (π/2 + p.r / p.σ) h.rep) := wl_eq a5 ▸ a5.line
      exact ⟨below_of_downSet l1 l2 a1, a0 ▸ below_of_downSet l2 l3 a2⟩
  filter_upwards [key, ae_fine_origin hp (π/2), ae_fine_origin hp π, ae_fine_origin hp (3*π/2),
    base_part hp (θ := π) ⟨by linarith, by linarith⟩, wall_off hg hk (α := π/2) (β := π) ⟨by linarith, by linarith⟩,
    wall_off hg hk (α := π) (β := 3*π/2) ⟨by linarith, by linarith⟩] with h a1 a2 a3 a4 a5 a6 a7
  have l1 : ProperLine (wl p (π/2) h.rep) := wl_eq a2 ▸ a2.line
  have l2 : ProperLine (wl p π h.rep) := wl_eq a3 ▸ a3.line
  have l3 : ProperLine (wl p (3*π/2) h.rep) := wl_eq a4 ▸ a4.line
  obtain ⟨t, h1, h2⟩ := exists_off_two l1 l2.cont a6.2 a7.1
  refine ⟨l1, l3, a1.1, a1.2, wl p π h.rep t, ?_, ?_⟩
  · have h3 := l1.sides'.2.2.2.1.symm.subset h1
    exact h3.resolve_right ((N29_5Fin.mem_closure_upSet l1).1 (a5 t).1)
  · have h3 := l3.sides'.2.2.2.1.symm.subset h2
    exact h3.resolve_left ((N29_5Fin.mem_closure_downSet l3).1 (a5 t).2)

end IGBlueprint.Lib.N40_4Fin
