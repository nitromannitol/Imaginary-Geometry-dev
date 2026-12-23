import IGBlueprint.Lib.N40_4FinCtt
import IGBlueprint.Lib.N40_4FinDbl

/-!
# Node 40.4: the contacts of the two walls

`contactStep : ContactStep` and `shapeStep : ShapeStep`, without open inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)
open IGBlueprint.Lib.N29_5Fin (Below)

variable {p : Seed} {K : ℝ}

/-- The next sheet of the lower wall is the wall of the angle moved by a whole period. -/
theorem ae_next (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, wl p (π/2 + p.r / p.σ) h.rep = deck 1 ∘ wl p (π/2) h.rep := by
  filter_upwards [ae_origin_line hp (π/2), ae_fine_origin hp (π/2 + p.r / p.σ)] with h a1 a2
  rw [wl_eq a2, wl_eq a1.1, originRay_add (sigma_facts hp).1, (a1.2 1).1]
  funext t
  rw [N29_1.tipLog_addIndex]; simp [deck]

theorem rho_eq (hp : p.good) : p.ρ = p.r / lam p.q - 2 := by
  have h : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  show p.ρ = (p.ρ + 2) * lam p.q / lam p.q - 2
  rw [mul_div_cancel_right₀ _ h.ne']; ring

/-- The lower wall is injective above the threshold. -/
theorem ae_lower_inj (hp : p.sector K) (h8 : 8 ≤ K) (θ : ℝ) :
    ∀ᵐ h ∂wpField p.r, Function.Injective (originRay p θ h.rep).η := by
  have hg := hp.2.2.1
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hg.1)
  have h1 : avoid p.q ≤ p.ρ := by
    rw [rho_eq hg]
    have h2 := (weight_iff hp).2 h8
    have h3 := div_le_div_of_nonneg_right (sigma_facts hp).2 hl.le
    linarith
  exact ae_origin_of_ray hp (Q := fun e => Function.Injective e.η)
    (N29_1.ae_injective_rayLaw_of_avoid hg (sector_q_lt hp) h1) (fun e j h => h) θ

/-- The two walls, if the period is the width of the sector. -/
theorem contact_equal (hp : p.sector K) (hr : p.r = π * p.σ) : ∀ᵐ h ∂wpField p.r,
    (8 ≤ K → range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep) = ∅) ∧
    (K < 8 → atBothEnds (range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep))) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have e' : 3*π/2 = π/2 + p.r / p.σ := by rw [hr, mul_div_cancel_right₀ _ hσ.ne']; ring
  rw [e']
  rcases le_or_gt 8 K with h8 | h8
  · filter_upwards [ae_next hp, ae_lower_inj hp h8 (π/2), ae_fine_origin hp (π/2)] with h a1 a2 a3
    refine ⟨fun _ => eq_empty_iff_forall_notMem.2 ?_, fun h' => absurd h8 (not_le.2 h')⟩
    rintro _ ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
    rw [a1, wl_eq a3] at hu
    have h1 := congrArg Complex.exp hu
    rw [Function.comp_apply, exp_deck', a3.exp, a3.exp] at h1
    rw [a2 h1] at hu
    exact N29_5Fin.deck_ne (show (1 : ℤ) ≠ 0 by norm_num) _ (hu.trans (by simp [deck]))
  · have hc : p.ρ < avoid p.q := by
      rw [rho_eq hg, hr]; exact not_le.1 fun h => absurd ((weight_iff hp).1 h) (not_le.2 h8)
    have hd := ae_origin_of_ray hp (ae_double hg (sector_q_lt hp) hc) (fun e j h => h) (π/2)
    filter_upwards [ae_next hp, hd, ae_fine_origin hp (π/2), ae_two hp] with h a1 a2 a3 a4
    refine ⟨fun h' => absurd h' (not_le.2 h8), fun _ => ?_⟩
    have hb : Below (originRay p (π/2) h.rep).tipLog (deck 1 ∘ (originRay p (π/2) h.rep).tipLog) := by
      rw [← wl_eq a3]; exact a4.le.trans a4.next
    rw [a1, wl_eq a3]
    constructor
    · intro b
      obtain ⟨T, hT⟩ := eventually_atBot.1 (a3.line.lo.eventually (eventually_lt_atBot b))
      obtain ⟨s, u, h1, h2, h3⟩ := a2.1 T
      obtain ⟨v, hv, h4⟩ := next_contact a3 hb h1.ne h3
      refine ⟨_, ⟨⟨v, rfl⟩, h4⟩, hT v ?_⟩
      rcases hv with rfl | rfl
      · exact h1.le.trans h2
      · exact h2
    · intro b
      obtain ⟨T, hT⟩ := eventually_atTop.1 (a3.line.hi.eventually (eventually_gt_atTop b))
      obtain ⟨n, hn⟩ := exists_nat_ge T
      obtain ⟨s, u, h1, h2, h3⟩ := a2.2 n
      obtain ⟨v, hv, h4⟩ := next_contact a3 hb h2.ne h3
      refine ⟨_, ⟨⟨v, rfl⟩, h4⟩, hT v ?_⟩
      rcases hv with rfl | rfl
      · exact hn.trans h1
      · exact hn.trans (h1.trans h2.le)

/-- The two walls, if the period is larger than the width of the sector. -/
theorem contact_wide (hp : p.sector K) (hr : π * p.σ < p.r) : ∀ᵐ h ∂wpField p.r,
    (8 ≤ K → range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep) = ∅) ∧
    (K < 8 → atBothEnds (range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep))) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hd : 3*π/2 - π/2 ∈ Ioo 0 (p.r / p.σ) := by
    rw [show 3*π/2 - π/2 = π by ring]; exact ⟨Real.pi_pos, (lt_div_iff₀ hσ).2 hr⟩
  have hw : (3*π/2 - π/2) * p.σ / lam p.q - 2 = π * p.σ / lam p.q - 2 := by
    rw [show 3*π/2 - π/2 = π by ring]
  have hre : ∀ (j : ℤ) z, (deck j z).re = z.re := fun j z => by simp [deck]
  rcases le_or_gt 8 K with h8 | h8
  · have h1 := two_walls hg hk hd (A := fun e => Function.Injective e.η) (ψ := fun _ => 0) continuous_const (fun _ _ => rfl)
      False (fun a κ hA F => by
        filter_upwards [fibre_none hg hk hσ hd F (hw ▸ (weight_iff hp).2 h8) hA, F.pair] with y h2 h3
        rw [mem_Rd continuous_const h3.old h3.new]
        exact ⟨False.elim, fun ⟨s, u, h4, _⟩ => h2 s u h4⟩)
      (by
        filter_upwards [ae_lower_inj hp h8 (π/2), ae_fine_origin hp (π/2)] with h a1 a2 e he ⟨j, hj⟩ x y hxy
        have h3 := wl_of_seq he hj
        rw [wl_eq a2] at h3
        have h4 : ∀ t, (originRay p (π/2) h.rep).η t = e.η t := fun t => by
          rw [← a2.exp, ← he.exp, h3, Function.comp_apply, exp_deck']
        exact a1 (by rw [h4, h4, hxy]))
    filter_upwards [h1] with h h2
    refine ⟨fun _ => eq_empty_iff_forall_notMem.2 ?_, fun h' => absurd h8 (not_le.2 h')⟩
    rintro _ ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
    exact h2.2 ⟨s, u, hu, le_rfl⟩
  · have hs : (3*π/2 - π/2) * p.σ / lam p.q - 2 < avoid p.q := by
      rw [hw]; exact not_le.1 fun h => absurd ((weight_iff hp).1 h) (not_le.2 h8)
    have h1 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (3*π/2) h.rep u = wl p (π/2) h.rep s ∧
        (wl p (π/2) h.rep s).re + n ≤ 0) := fun n =>
      two_walls hg hk hd (A := fun _ => True) (ψ := fun z => z.re + n) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [fibre_far hg hk hσ hd F hs, F.pair] with y h2 h3
          rw [mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).1
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    have h2 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (3*π/2) h.rep u = wl p (π/2) h.rep s ∧
        n - (wl p (π/2) h.rep s).re ≤ 0) := fun n =>
      two_walls hg hk hd (A := fun _ => True) (ψ := fun z => n - z.re) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [fibre_far hg hk hσ hd F hs, F.pair] with y h2 h3
          rw [mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).2
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with h a1 a2
    refine ⟨fun h' => absurd h' (not_le.2 h8), fun _ => ⟨fun b => ?_, fun b => ?_⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-b)
      obtain ⟨s, u, h3, h4⟩ := (a1 n).1 trivial
      exact ⟨_, ⟨⟨s, rfl⟩, ⟨u, h3⟩⟩, by linarith⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt b
      obtain ⟨s, u, h3, h4⟩ := (a2 n).1 trivial
      exact ⟨_, ⟨⟨s, rfl⟩, ⟨u, h3⟩⟩, by linarith⟩

/-- **The contacts of the two walls.** -/
theorem contactStep : ContactStep := fun K p hp => by
  rcases (sigma_facts hp).2.eq_or_lt with h | h
  · exact contact_equal hp h.symm
  · exact contact_wide hp h

/-- **The gaps between the two walls.** -/
theorem shapeStep : ShapeStep := shapeStep_of contactStep

end IGBlueprint.Lib.N40_4Fin
