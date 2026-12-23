import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N46_3FinDefs

/-!
# Node 46.3: the contacts across the complementary sector

`out_ae`: for `8 ≤ K` the upper wall and the next sheet of the lower wall have no common point, or they meet far out at both ends.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N40_4Fin
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {p : Seed} {K : ℝ}

/-- The two cases for the two lines. -/
def Oc (f g : ℝ → ℂ) : Prop := range f ∩ range g = ∅ ∨ atBothEnds (range f ∩ range g)

theorem oc_wide (hp : p.sector K) (h8 : 8 ≤ K) (hr : π * p.σ < p.r) : ∀ᵐ h ∂wpField p.r,
    Oc (wl p (3*π/2) h.rep) (wl p (π/2 + p.r / p.σ) h.rep) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hd : (π/2 + p.r / p.σ) - 3*π/2 ∈ Ioo 0 (p.r / p.σ) := by
    have := (lt_div_iff₀ hσ).2 hr
    constructor <;> linarith [Real.pi_pos]
  have hre : ∀ (j : ℤ) z, (deck j z).re = z.re := fun j z => by simp [deck]
  rcases le_or_gt (avoid p.q) (((π/2 + p.r / p.σ) - 3*π/2) * p.σ / lam p.q - 2) with hc | hc
  · have h1 := two_walls hg hk hd (A := fun e => Function.Injective e.η) (ψ := fun _ => 0) continuous_const (fun _ _ => rfl)
      False (fun a κ hA F => by
        filter_upwards [fibre_none hg hk hσ hd F hc hA, F.pair] with y h2 h3
        rw [mem_Rd continuous_const h3.old h3.new]
        exact ⟨False.elim, fun ⟨s, u, h4, _⟩ => h2 s u h4⟩)
      (by
        filter_upwards [ae_lower_inj hp h8 (3*π/2), ae_fine_origin hp (3*π/2)] with h a1 a2 e he ⟨j, hj⟩ x y hxy
        have h3 := wl_of_seq he hj
        rw [wl_eq a2] at h3
        have h4 : ∀ t, (originRay p (3*π/2) h.rep).η t = e.η t := fun t => by
          rw [← a2.exp, ← he.exp, h3, Function.comp_apply, exp_deck']
        exact a1 (by rw [h4, h4, hxy]))
    filter_upwards [h1] with h h2
    refine .inl (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
    exact h2.2 ⟨s, u, hu, le_rfl⟩
  · have h1 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (π/2 + p.r / p.σ) h.rep u = wl p (3*π/2) h.rep s ∧
        (wl p (3*π/2) h.rep s).re + n ≤ 0) := fun n =>
      two_walls hg hk hd (A := fun _ => True) (ψ := fun z => z.re + n) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [fibre_far hg hk hσ hd F hc, F.pair] with y h2 h3
          rw [mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).1
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    have h2 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (π/2 + p.r / p.σ) h.rep u = wl p (3*π/2) h.rep s ∧
        n - (wl p (3*π/2) h.rep s).re ≤ 0) := fun n =>
      two_walls hg hk hd (A := fun _ => True) (ψ := fun z => n - z.re) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [fibre_far hg hk hσ hd F hc, F.pair] with y h2 h3
          rw [mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).2
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with h a1 a2
    refine .inr ⟨fun b => ?_, fun b => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-b)
      obtain ⟨s, u, h3, h4⟩ := (a1 n).1 trivial
      exact ⟨_, ⟨⟨s, rfl⟩, ⟨u, h3⟩⟩, by linarith⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt b
      obtain ⟨s, u, h3, h4⟩ := (a2 n).1 trivial
      exact ⟨_, ⟨⟨s, rfl⟩, ⟨u, h3⟩⟩, by linarith⟩

/-- **The contacts across the complementary sector.** -/
theorem out_ae (hp : p.sector K) (h8 : 8 ≤ K) : ∀ᵐ h ∂wpField p.r,
    Oc (wallLines p (sectorWalls p h.rep)).2.pos (deck 1 ∘ (wallLines p (sectorWalls p h.rep)).1.pos) := by
  have hσ := (sigma_facts hp).1
  have key : ∀ᵐ h ∂wpField p.r, Oc (wl p (3*π/2) h.rep) (wl p (π/2 + p.r / p.σ) h.rep) := by
    rcases (sigma_facts hp).2.eq_or_lt with hr | hr
    · have e : π/2 + p.r / p.σ = 3*π/2 := by rw [← hr, mul_div_cancel_right₀ _ hσ.ne']; ring
      rw [e]
      filter_upwards [ae_fine_origin hp (3*π/2)] with h a1
      refine .inr ?_
      rw [inter_self, wl_eq a1]
      constructor
      · intro b
        obtain ⟨t, ht⟩ := (a1.line.lo.eventually (eventually_lt_atBot b)).exists
        exact ⟨_, ⟨t, rfl⟩, ht⟩
      · intro b
        obtain ⟨t, ht⟩ := (a1.line.hi.eventually (eventually_gt_atTop b)).exists
        exact ⟨_, ⟨t, rfl⟩, ht⟩
    · exact oc_wide hp h8 hr
  filter_upwards [key, ae_next hp, ae_origin_line hp (π/2), ae_origin_line hp (3*π/2)] with h a1 a2 a3 a4
  have e0 : shift h.rep (((0 : ℤ) : ℝ) * p.r) = h.rep := by simp [N25_2Pin.shift_zero]
  have e1 : (wallLines p (sectorWalls p h.rep)).1.pos = wl p (π/2) h.rep := by
    have := (a3.2 0).2
    rw [e0, N29_5Fin.deck_zero_comp, ← wl_eq a3.1] at this; exact this
  have e2 : (wallLines p (sectorWalls p h.rep)).2.pos = wl p (3*π/2) h.rep := by
    have := (a4.2 0).2
    rw [e0, N29_5Fin.deck_zero_comp, ← wl_eq a4.1] at this; exact this
  rw [e1, e2, ← a2]; exact a1

end IGBlueprint.Lib.N46_3Fin
