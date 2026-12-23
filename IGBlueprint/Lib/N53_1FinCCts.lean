import IGBlueprint.Lib.N40_4FinCts

/-!
# Node 53.1, `BoundStep`: contacts of the upper wall with the next sheet of the lower wall

`next_contacts`: for `r < 2 lam` there are such contacts arbitrarily far to the right. `next_free`: for `r ≥ 2 lam` there is none. Both walls are origin rays;
the angle between them is `r / σ - π`, so its boundary weight is `r / lam - 4 + q / 2` (`gap_weight`), to be compared with `q / 2 - 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N40_4Fin
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {p : Seed} {K : ℝ}

theorem lam_pos' (hp : p.sector K) : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.2.2.1.1)

theorem gap_weight (hp : p.sector K) : (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 = p.r / lam p.q - 4 + p.q / 2 := by
  have hσ := (sigma_facts hp).1
  have hq0 : 0 < p.q := hp.2.2.1.1
  have hs : 0 < √p.q := Real.sqrt_pos.2 hq0
  have hs2 : √p.q * √p.q = p.q := Real.mul_self_sqrt hq0.le
  have hl := lam_pos' hp
  have e : π * p.σ / lam p.q = 2 - p.q / 2 := by
    show π * (2 / √p.q - √p.q / 2) / (π / √p.q) = _
    have := Real.pi_pos
    field_simp
    nlinarith
  have e1 : (π/2 + p.r / p.σ - 3*π/2) * p.σ = p.r - π * p.σ := by field_simp; ring
  rw [e1, sub_div, e]; ring

theorem gap_angle (hp : p.sector K) (hr : π * p.σ < p.r) : π/2 + p.r / p.σ - 3*π/2 ∈ Ioo 0 (p.r / p.σ) := by
  have hσ := (sigma_facts hp).1
  have h1 : π < p.r / p.σ := (lt_div_iff₀ hσ).2 hr
  have := Real.pi_pos
  constructor <;> linarith

/-- **Contacts with the next sheet** below the threshold. -/
theorem next_contacts (hp : p.sector K) (h2 : p.r < 2 * lam p.q) : ∀ᵐ h ∂wpField p.r, ∀ b : ℝ, ∃ s u,
    wl p (3*π/2) h.rep u = deck 1 (wl p (π/2) h.rep s) ∧ b < (wl p (π/2) h.rep s).re := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hre : ∀ (j : ℤ) z, (deck j z).re = z.re := fun j z => by simp [deck]
  rcases (sigma_facts hp).2.eq_or_lt with hr | hr
  · have e' : 3*π/2 = π/2 + p.r / p.σ := by rw [← hr, mul_div_cancel_right₀ _ hσ.ne']; ring
    filter_upwards [ae_next hp, ae_two hp] with h a1 a2 b
    obtain ⟨s, hs⟩ := (a2.lo.hi.eventually (eventually_gt_atTop b)).exists
    exact ⟨s, s, by rw [e', a1]; rfl, hs⟩
  · have hd := gap_angle hp hr
    have hs : (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 < avoid p.q := by
      rw [gap_weight hp]
      have := (div_lt_iff₀ (lam_pos' hp)).2 h2
      show _ < p.q / 2 - 2
      linarith
    have h3 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (π/2 + p.r / p.σ) h.rep u = wl p (3*π/2) h.rep s ∧
        n - (wl p (3*π/2) h.rep s).re ≤ 0) := fun n =>
      two_walls hg hk hd (A := fun _ => True) (ψ := fun z => n - z.re) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [fibre_far hg hk hσ hd F hs, F.pair] with y h2 h3
          rw [mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).2
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    filter_upwards [ae_all_iff.2 h3, ae_next hp] with h a1 a2 b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨s, u, h4, h5⟩ := (a1 n).1 trivial
    rw [a2] at h4
    refine ⟨u, s, h4.symm, ?_⟩
    rw [← h4] at h5
    simp only [Function.comp_apply, hre] at h5
    linarith

/-- **No contact with the next sheet** from the threshold on. -/
theorem next_free (hp : p.sector K) (h2 : 2 * lam p.q ≤ p.r) : ∀ᵐ h ∂wpField p.r, ∀ s u,
    wl p (3*π/2) h.rep u ≠ deck 1 (wl p (π/2) h.rep s) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hl := lam_pos' hp
  have hr2 : 2 ≤ p.r / lam p.q := (le_div_iff₀ hl).2 h2
  have hw := gap_weight hp
  have hr : π * p.σ < p.r := by
    refine lt_of_le_of_ne (sigma_facts hp).2 fun e => ?_
    have e2 : π/2 + p.r / p.σ - 3*π/2 = 0 := by rw [← e, mul_div_cancel_right₀ _ hσ.ne']; ring
    rw [e2, zero_mul, zero_div] at hw
    have := hg.1
    linarith
  have hd := gap_angle hp hr
  have hinj : ∀ᵐ h ∂wpField p.r, Function.Injective (originRay p (3*π/2) h.rep).η :=
    ae_origin_of_ray hp (Q := fun e => Function.Injective e.η) (N29_1.ae_injective_rayLaw_of_avoid hg hk (by
      rw [rho_eq hg]; show p.q / 2 - 2 ≤ _; linarith)) (fun e j h => h) (3*π/2)
  have h1 := two_walls hg hk hd (A := fun e => Function.Injective e.η) (ψ := fun _ => 0) continuous_const (fun _ _ => rfl)
    False (fun a κ hA F => by
      filter_upwards [fibre_none hg hk hσ hd F (by rw [hw]; show p.q / 2 - 2 ≤ _; linarith) hA, F.pair] with y h2 h3
      rw [mem_Rd continuous_const h3.old h3.new]
      exact ⟨False.elim, fun ⟨s, u, h4, _⟩ => h2 s u h4⟩)
    (by
      filter_upwards [hinj, ae_fine_origin hp (3*π/2)] with h a1 a2 e he ⟨j, hj⟩ x y hxy
      have h3 := wl_of_seq he hj
      rw [wl_eq a2] at h3
      have h4 : ∀ t, (originRay p (3*π/2) h.rep).η t = e.η t := fun t => by
        rw [← a2.exp, ← he.exp, h3, Function.comp_apply, exp_deck']
      exact a1 (by rw [h4, h4, hxy]))
  filter_upwards [h1, ae_next hp] with h a1 a2 s u e
  exact a1.2 ⟨u, s, by rw [a2]; exact e.symm, le_rfl⟩

end IGBlueprint.Lib.N53_1Fin
