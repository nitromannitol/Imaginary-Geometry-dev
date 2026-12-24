import IGBlueprint.Lib.N71_4FinDefs

/-!
# Node 71.4, "Incorrect conical angles at eight": the proof

`n71_4`: the exact type of the node, without hypotheses. Only the order of the origin rays (29.2, `N40_3Fin.ae_order`) and the absence of
common arcs (29.1, `N40_4Fin.wall_off`) are used; neither 53.5 nor 71.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N40_3Fin (wl ae_order sigma_facts)
open IGBlueprint.Lib.N40_4Fin (wl_eq originRay_add below_of_downSet isClosed_rg wall_off ae_origin_line ae_fine_origin)

/-- The period at eight: `κ = 2`, `χ = 1/√2`, `r = 4 π χ`. -/
theorem seedStep : SeedStep := by
  have hπ := Real.pi_pos
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have eq : doublePeriodSeed.q = 2 := by show (16 : ℝ) / 8 = 2; norm_num
  have eσ : 0 < doublePeriodSeed.σ := by
    show 0 < chi doublePeriodSeed.q
    rw [eq]
    show 0 < 2 / Real.sqrt 2 - Real.sqrt 2 / 2
    have : 2 / Real.sqrt 2 - Real.sqrt 2 / 2 = Real.sqrt 2 / 2 := by field_simp; nlinarith
    rw [this]; positivity
  have el : 0 < lam doublePeriodSeed.q := by
    rw [eq]; show 0 < π / Real.sqrt 2; positivity
  have er : doublePeriodSeed.r = 4 * π * doublePeriodSeed.σ := by
    show ((4 * π * chi (dual 8)) / lam (dual 8) - 2 + 2) * lam (dual 8) = 4 * π * chi (dual 8)
    have : lam (dual 8) ≠ 0 := el.ne'
    rw [sub_add_cancel, div_mul_cancel₀ _ this]
  refine ⟨⟨by norm_num, rfl, ⟨by rw [eq]; norm_num, ?_⟩, ?_⟩, by rw [er, mul_div_cancel_right₀ _ eσ.ne']⟩
  · show -2 < (4 * π * doublePeriodSeed.σ) / lam doublePeriodSeed.q - 2
    have : 0 < (4 * π * doublePeriodSeed.σ) / lam doublePeriodSeed.q := by positivity
    linarith
  · rw [er]
    show 2 * π * doublePeriodSeed.σ / 2 ≤ _
    nlinarith [mul_pos hπ eσ]

theorem orderStep : OrderStep := by
  intro K p hp θ h1 h2
  have hk := sector_q_lt hp
  have hg := hp.2.2.1
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  have d1 : θ - 3*π/2 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have d2 : (π/2 + p.r / p.σ) - θ ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  filter_upwards [ae_origin_line hp (π/2), ae_fine_origin hp (π/2 + p.r / p.σ), ae_fine_origin hp (3*π/2), ae_fine_origin hp θ,
    ae_order hg hk d1, ae_order hg hk d2, wall_off hg hk d1, wall_off hg hk d2] with x a1 a2 a3 a4 a5 a6 a7 a8
  -- the next sheet of the lower wall is the origin line of the angle moved by one period
  have e : (sheets p (π/2) (sectorWalls p x.rep).1 1).pos = wl p (π/2 + p.r / p.σ) x.rep := by
    rw [wl_eq a2, originRay_add hσ, (a1.2 1).1]
    refine (N29_7Fin.sheet_line a1.1 p (π/2) 1).2.1.trans ?_
    funext t
    rw [N29_1.tipLog_addIndex]; simp [deck]
  have l1 : ProperLine (wl p (3*π/2) x.rep) := wl_eq a3 ▸ a3.line
  have l2 : ProperLine (wl p θ x.rep) := wl_eq a4 ▸ a4.line
  have l3 : ProperLine (wl p (π/2 + p.r / p.σ) x.rep) := wl_eq a2 ▸ a2.line
  rw [e]
  exact ⟨l1, l2, l3, below_of_downSet l1 l2 a5, below_of_downSet l2 l3 a6, a7.2, a8.1⟩

theorem enterStep : EnterStep := by
  intro f x g h s
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h.mid.lo.eventually (eventually_lt_atBot s))
  -- a time before `T` off `f`, then a close time off `g`
  obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := not_subset.1 (h.offLo (T - 2) (T - 1) (by linarith))
  obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1
    (h.mid.cont.continuousAt.eventually ((isClosed_rg h.lo).isOpen_compl.mem_nhds h1))
  have hm := lt_min he one_pos
  have m1 := min_le_left e 1
  have m2 := min_le_right e 1
  obtain ⟨_, ⟨u, hu, rfl⟩, h4⟩ := not_subset.1 (h.offUp t (t + min e 1 / 2) (by linarith))
  have h5 : x u ∉ range f := h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have h6 := h.mid.subset_closure_sides ⟨u, rfl⟩
  refine ⟨u, ⟨?_, ?_⟩, hT u (by linarith [hu.2, ht.2])⟩
  · exact (h.lo.sides'.2.2.2.1.symm.subset h5).resolve_right ((mem_closure_upSet h.lo).1 (closure_mono h.above.2 h6.1))
  · exact (h.up.sides'.2.2.2.1.symm.subset h4).resolve_left ((mem_closure_downSet h.up).1 (closure_mono h.below.1 h6.2))

/-- **Node 71.4.** -/
theorem n71_4 :
    let p := doublePeriodSeed
    ∀ᵐ x ∂wpField p.r,
      let d := sectorWalls p x.rep
      let b := wallLines p d
      let L := sheets p (π/2) d.1 1
      let V := b.2.gapRegion L
      ∀ θ ∈ ({7*π/2,4*π} : Set ℝ), ∀ s : ℝ, ∃ z ∈ V,
        z.re < s ∧ z ∈ range (sheets p θ (originRay p θ x.rep).sequence 0).pos :=
  of_steps seedStep orderStep enterStep

end IGBlueprint.Lib.N71_4Fin
