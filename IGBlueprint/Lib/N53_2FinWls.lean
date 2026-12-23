import IGBlueprint.Lib.N53_2FinDefs
import IGBlueprint.Lib.N53_2FinCrv
import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 53.2: the contacts of the upper wall with the next lower wall

`base_ae`: the statement for the two rays of the walls, from the fibres over the upper wall. `wallStep : WallStep`: the statement in all sections.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {p : Seed} {K : ℝ}

/-- The weight between the upper wall and the next lower wall. -/
theorem next_weight (hp : p.sector K) : (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 = p.r / lam p.q - 2 + avoid p.q := by
  have hσ := (sigma_facts hp).1
  have hq0 : 0 < p.q := hp.2.2.1.1
  have hs : 0 < √p.q := Real.sqrt_pos.2 hq0
  have hs2 : √p.q * √p.q = p.q := Real.mul_self_sqrt hq0.le
  have hl : 0 < lam p.q := div_pos Real.pi_pos hs
  have e : π * p.σ / lam p.q = 2 - p.q / 2 := by
    show π * (2 / √p.q - √p.q / 2) / (π / √p.q) = _
    have := Real.pi_pos
    field_simp
    nlinarith
  have e1 : (π/2 + p.r / p.σ - 3*π/2) * p.σ = p.r - π * p.σ := by
    have := div_mul_cancel₀ p.r hσ.ne'
    linear_combination this
  rw [e1, sub_div, e]; unfold avoid; ring

theorem two_lam (hp : p.sector K) : 2 * lam p.q ≤ p.r ↔ avoid p.q ≤ (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.2.2.1.1)
  rw [next_weight hp, ← le_div_iff₀ hl]
  constructor <;> intro h <;> linarith

theorem half_period (p : Seed) : period p.q / 2 = π * p.σ := by
  have h : period p.q = 2 * π * p.σ := rfl
  rw [h]; ring

theorem half_lt (hp : p.sector K) : π * p.σ < 2 * lam p.q := by
  have hq0 : 0 < p.q := hp.2.2.1.1
  have hs : 0 < √p.q := Real.sqrt_pos.2 hq0
  show π * (2 / √p.q - √p.q / 2) < 2 * (π / √p.q)
  have h1 : 2 * (π / √p.q) = π * (2 / √p.q) := by ring
  rw [h1]
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

/-- A point of a proper line with a large real part has a large time. -/
theorem late {f : ℝ → ℂ} (hf : ProperLine f) (M : ℝ) : ∃ N : ℝ, ∀ s, N ≤ (f s).re → M ≤ s := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot 0))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := T) (b := M)).bddAbove_image (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨max 0 (B + 1), fun s hs => ?_⟩
  by_contra hn
  rcases le_total s T with h1 | h1
  · have h2 := hT s h1
    exact absurd ((le_max_left _ _).trans hs) (not_le.2 h2)
  · have h2 : (f s).re ≤ B := hB ⟨s, ⟨h1, (not_le.1 hn).le⟩, rfl⟩
    linarith [(le_max_right 0 (B + 1)).trans hs]

/-- The contacts of two lines. -/
structure Ctt (p : Seed) (A P : ℝ → ℂ) : Prop where
  far : p.r < 2 * lam p.q → ∀ M : ℝ, ∃ s ≥ M, ∃ t ≥ M, P s = deck 1 (A t)
  none : 2 * lam p.q ≤ p.r → ∀ s t : ℝ, P s ≠ deck 1 (A t)
  same : p.r = period p.q / 2 → P = deck 1 ∘ A

/-- **The walls of the first section.** -/
theorem base_ae (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, Ctt p (wl p (π/2) h.rep) (wl p (3*π/2) h.rep) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hg.1)
  rcases (sigma_facts hp).2.eq_or_lt with hr | hr
  · have e' : 3*π/2 = π/2 + p.r / p.σ := by rw [← hr, mul_div_cancel_right₀ _ hσ.ne']; ring
    rw [e']
    filter_upwards [N40_4Fin.ae_next hp] with h a1
    rw [a1]
    refine ⟨fun _ M => ⟨M, le_rfl, M, le_rfl, rfl⟩, fun h2 => ?_, fun _ => rfl⟩
    exact absurd (half_lt hp) (not_lt.2 (hr ▸ h2))
  have hd : π/2 + p.r / p.σ - 3*π/2 ∈ Ioo 0 (p.r / p.σ) := by
    have h1 : π < p.r / p.σ := (lt_div_iff₀ hσ).2 hr
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hns : p.r ≠ period p.q / 2 := by rw [half_period]; exact hr.ne'
  have hre : ∀ (j : ℤ) z, (deck j z).re = z.re := fun j z => by simp [deck]
  rcases le_or_gt (2 * lam p.q) p.r with h8 | h8
  · have hinj : ∀ᵐ h ∂wpField p.r, Function.Injective (originRay p (3*π/2) h.rep).η := by
      have h1 : avoid p.q ≤ p.ρ := by
        rw [N40_4Fin.rho_eq hg]
        have h2 := (le_div_iff₀ hl).2 h8
        have h3 : avoid p.q = p.q / 2 - 2 := rfl
        linarith
      exact N40_4Fin.ae_origin_of_ray hp (Q := fun e => Function.Injective e.η)
        (N29_1.ae_injective_rayLaw_of_avoid hg hk h1) (fun e j h => h) (3*π/2)
    have h1 := N40_4Fin.two_walls hg hk hd (A := fun e => Function.Injective e.η) (ψ := fun _ => 0) continuous_const (fun _ _ => rfl)
      False (fun a κ hA F => by
        filter_upwards [N40_4Fin.fibre_none hg hk hσ hd F ((two_lam hp).1 h8) hA, F.pair] with y h2 h3
        rw [N40_4Fin.mem_Rd continuous_const h3.old h3.new]
        exact ⟨False.elim, fun ⟨s, u, h4, _⟩ => h2 s u h4⟩)
      (by
        filter_upwards [hinj, N40_4Fin.ae_fine_origin hp (3*π/2)] with h a1 a2 e he ⟨j, hj⟩ x y hxy
        have h3 := N40_4Fin.wl_of_seq he hj
        rw [N40_4Fin.wl_eq a2] at h3
        have h4 : ∀ t, (originRay p (3*π/2) h.rep).η t = e.η t := fun t => by
          rw [← a2.exp, ← he.exp, h3, Function.comp_apply, N29_5Fin.exp_deck]
        exact a1 (by rw [h4, h4, hxy]))
    filter_upwards [h1, N40_4Fin.ae_next hp] with h h2 h3
    refine ⟨fun h4 => absurd h4 (not_lt.2 h8), fun _ s t e => ?_, fun h4 => absurd h4 hns⟩
    exact h2.2 ⟨s, t, by rw [h3]; exact e.symm, le_rfl⟩
  · have hs : (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 < avoid p.q := not_le.1 fun h => absurd ((two_lam hp).2 h) (not_le.2 h8)
    have h2 : ∀ n : ℕ, ∀ᵐ h ∂wpField p.r, (True ↔ ∃ s u, wl p (π/2 + p.r / p.σ) h.rep u = wl p (3*π/2) h.rep s ∧
        n - (wl p (3*π/2) h.rep s).re ≤ 0) := fun n =>
      N40_4Fin.two_walls hg hk hd (A := fun _ => True) (ψ := fun z => n - z.re) (by fun_prop) (fun j z => by rw [hre]) True
        (fun a κ _ F => by
          filter_upwards [N40_4Fin.fibre_far hg hk hσ hd F hs, F.pair] with y h2 h3
          rw [N40_4Fin.mem_Rd (by fun_prop) h3.old h3.new]
          obtain ⟨s, u, h4, h5⟩ := (h2 n).2
          exact ⟨fun _ => ⟨s, u, h4, by linarith⟩, fun _ => trivial⟩)
        (ae_of_all _ fun _ _ _ _ => trivial)
    filter_upwards [ae_all_iff.2 h2, N40_4Fin.ae_next hp, N40_4Fin.ae_two hp] with h a2 a3 a4
    refine ⟨fun _ M => ?_, fun h' => absurd h' (not_le.2 h8), fun h4 => absurd h4 hns⟩
    obtain ⟨N₁, hN₁⟩ := late a4.up M
    obtain ⟨N₂, hN₂⟩ := late a4.lo M
    obtain ⟨n, hn⟩ := exists_nat_ge (max N₁ N₂)
    obtain ⟨s, u, h3, h4⟩ := (a2 n).1 trivial
    have e : wl p (3*π/2) h.rep s = deck 1 (wl p (π/2) h.rep u) := by rw [← h3, a3]; rfl
    refine ⟨s, hN₁ s ?_, u, hN₂ u ?_, e⟩
    · linarith [le_max_left N₁ N₂]
    · rw [e, hre] at h4; linarith [le_max_right N₁ N₂]

/-- **The contacts of the walls in all sections.** -/
theorem wallStep : WallStep := by
  intro K p hK hp
  filter_upwards [base_ae hp, N48_6Fin.realStep K p hK hp] with x h1 h2 n
  obtain ⟨s1, s2⟩ := h2.shf n
  have hA : ProperLine (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).1.pos := s1.line h2.str.la
  have hP : ProperLine (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).2.pos := s2.line h2.str.lc
  have hsw : ∀ z, deck n (deck 1 z) = deck 1 (deck n z) := fun z => by rw [N29_5Fin.deck_add, N29_5Fin.deck_add, add_comm]
  refine ⟨fun h M => ?_, fun h s t e => ?_, fun h j => ?_⟩
  · obtain ⟨s, hs, t, ht, e⟩ := h1.far h M
    refine ⟨s, hs, t, ht, ?_⟩
    rw [s1.pos, s2.pos]
    show deck n (wl p (3*π/2) x.rep s) = deck 1 (deck n (wl p (π/2) x.rep t))
    rw [e, hsw]
  · rw [s1.pos, s2.pos] at e
    refine h1.none h s t (deck_inj n ?_)
    rw [hsw]; exact e
  · have h3 : (sh (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).2 j).pos = (sh (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).1 (j + 1)).pos := by
      show deck j ∘ _ = deck (j + 1) ∘ _
      rw [s1.pos, s2.pos]
      have e : (wallLines p (sectorWalls p x.rep)).2.pos = deck 1 ∘ (wallLines p (sectorWalls p x.rep)).1.pos := h1.same h
      rw [e]
      funext t
      show deck j (deck n (deck 1 _)) = deck (j + 1) (deck n _)
      rw [hsw, N29_5Fin.deck_add]
    rw [line_deck hP j, line_deck hA (j + 1), packed_fun (N29_2.properLine_deck hP j : ProperLine (sh _ j).pos),
      packed_fun (N29_2.properLine_deck hA (j + 1) : ProperLine (sh _ (j + 1)).pos), h3]

end IGBlueprint.Lib.N53_2Fin
