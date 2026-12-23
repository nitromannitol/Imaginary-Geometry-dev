import IGBlueprint.Lib.N53_1FinCLop
import IGBlueprint.Lib.N53_1FinCOrd
import IGBlueprint.Lib.N40_4FinCmp

/-!
# Node 53.1, `BoundStep`: contacts with the next sheet

For a path `S` through the lenses between `a` and `c`: if the upper wall has contacts with the next sheet of the lower wall arbitrarily far to the right, the
component of zero off each physical past is bounded (`bdd_of`). If there is no such contact, it is not bounded (`not_bdd`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin (Gap lineArc pk_injective mem_range_of_notMem)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ}

theorem deck_re' (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by simp [deck]

/-- The path visits each wall. -/
theorem on_walls (R : Run a c T B φ S) (t : ℝ) : a.pos t ∈ range S ∧ c.pos t ∈ range S := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal R.str R.inc R.all R.one
  obtain ⟨P, hP⟩ := R.exists_pos W
  obtain ⟨P', hP'⟩ := R.exists_pos W'
  have key : ∀ {f : ℝ → ℂ}, (∃ s ∈ Icc (0:ℝ) 1, stp S s = lineArc f (Real.sigmoid t)) → f t ∈ range S := by
    rintro f ⟨s, hs, e⟩
    rw [arc_sig] at e
    rcases N29_5Fin.Icc_cases hs with rfl | rfl | h
    · rw [stp_zero] at e; exact absurd (e ▸ N29_5Fin.pk_mem _) N29_5Fin.one_notMem_Diam
    · rw [stp_one] at e; exact absurd (e ▸ N29_5Fin.pk_mem _) N29_5Fin.neg_one_notMem_Diam
    · rw [stp_mid S h] at e; exact ⟨_, pk_injective e⟩
  exact ⟨key (R.covers W hP (Ioo_subset_Icc_self (sig_mem t))), key (R.covers W' hP' (Ioo_subset_Icc_self (sig_mem t)))⟩

/-- **Contacts with the next sheet close the domain.** -/
theorem bdd_of (R : Run a c T B φ S) (h : ∀ b : ℝ, ∃ s u, c.pos u = deck 1 (a.pos s) ∧ b < (a.pos s).re) (x : ℝ) :
    Bornology.IsBounded (pt ⁻¹' Zc (Phy S x)) := by
  -- after the time `x` the path is on the left of a vertical line
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, x ≤ t → (S t).re ≤ M := by
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (R.bot.eventually (eventually_le_atBot 0))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := x) (b := t₀)).exists_bound_of_continuousOn (Complex.continuous_re.comp R.cS).continuousOn
    refine ⟨max 0 C, fun t ht => ?_⟩
    rcases le_total t t₀ with h1 | h1
    · exact ((le_abs_self _).trans (hC t ⟨ht, h1⟩)).trans (le_max_right _ _)
    · exact (ht₀ t h1).trans (le_max_left _ _)
  obtain ⟨s, u, e, hb⟩ := h M
  obtain ⟨t₁, e1⟩ := (on_walls R s).1
  obtain ⟨t₂, e2⟩ := (on_walls R u).2
  refine loop_bdd R.cS (phy_closed R x) (t₁ := t₁) (t₂ := t₂) ?_ ?_ (by rw [e1, e2, e])
  · by_contra hn
    have := hM t₁ (not_le.1 hn).le
    rw [e1] at this; linarith
  · by_contra hn
    have := hM t₂ (not_le.1 hn).le
    rw [e2, e, deck_re'] at this; linarith

/-- **Without contacts the domain is not bounded.** -/
theorem not_bdd (R : Run a c T B φ S) (h : ∀ s u, c.pos u ≠ deck 1 (a.pos s)) (x : ℝ) : ¬ Bornology.IsBounded (pt ⁻¹' Zc (Phy S x)) := by
  have H := R.str
  have la' := properLine_deck H.la 1
  have hZ : range c.pos ∩ range (deck 1 ∘ a.pos) = ∅ := eq_empty_iff_forall_notMem.2 (by rintro _ ⟨⟨u, rfl⟩, ⟨s, e⟩⟩; exact h s u e.symm)
  -- the gap to the next sheet has points near each point of the upper wall
  have near : ∀ u, ∃ z ∈ Gap c.pos (deck 1 ∘ a.pos), |z.re - (c.pos u).re| < 1 := fun u => by
    have h1 : c.pos u ∈ downSet (deck 1 ∘ a.pos) := by
      by_contra h2
      obtain ⟨s, hs⟩ := mem_range_of_notMem la' (H.h2.down H.lc u) h2
      exact h s u hs.symm
    have h2 := (H.lc.subset_closure_sides ⟨u, rfl⟩).1
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 h2 _ (inter_mem (la'.sides'.2.1.mem_nhds h1) (Metric.ball_mem_nhds _ one_pos))
    refine ⟨z, ⟨hz3, hz1⟩, ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hz2
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt hz2
  obtain ⟨z₀, hz₀, -⟩ := near 0
  have cG : IsConnected (Gap c.pos (deck 1 ∘ a.pos)) := N40_4Fin.gap_connected H.lc la' H.h2 hZ ⟨z₀, hz₀⟩
  -- it misses all sheets of the path
  have off : ∀ z ∈ Gap c.pos (deck 1 ∘ a.pos), pt (Complex.exp z) ∉ Phy S x := by
    rintro z hz (h1 | ⟨t, -, e⟩)
    · exact OnePoint.coe_ne_infty _ h1
    · obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck (OnePoint.coe_injective e).symm
      have hb : S t ∉ downSet a.pos ∧ S t ∉ upSet c.pos := by
        rcases R.cov t with ⟨l, hl, r, hr, rfl⟩ | ⟨⟨s, hs⟩, ⟨u, hu⟩⟩
        · have hrI := Ioo_subset_Icc_self hr
          have h1 : S (φ l r) ∈ closure (points l.dom) := by
            rw [R.path l hl r hrI]
            exact (lens_point (R.inc l hl).1 (R.cpt l hl) (exch_closure ((R.ch l hl).sub ⟨r, hrI, rfl⟩))).2
          exact R.lens_gap hl h1
        · exact ⟨hs ▸ (N29_5Fin.range_notMem_sides H.la s).2, hu ▸ (N29_5Fin.range_notMem_sides H.lc u).1⟩
      rcases le_or_gt 1 j with h1 | h1
      · exact Str'.hi_down H hb.1 h1 hj.symm hz.2
      · rcases le_or_gt j (-1) with h2 | h2
        · exact Str'.lo_a H hb.2 h2 hj.symm (H.h1.2 hz.1)
        · obtain rfl : j = 0 := by omega
          rw [show deck 0 (S t) = S t by simp [deck]] at hj
          exact hb.2 (hj ▸ hz.1)
  -- a small disk around zero
  have h0 : pt ⁻¹' Zc (Phy S x) ∈ 𝓝 (0:ℂ) := ((zc_open (phy_closed R x)).preimage OnePoint.continuous_coe).mem_nhds
    (mem_connectedComponentIn (F := (Phy S x)ᶜ) (zero_off S x))
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨u, hu⟩ := (H.lc.lo.eventually (eventually_lt_atBot (Real.log ε - 1))).exists
  obtain ⟨z₁, hz₁, hr₁⟩ := near u
  have hz₁' : pt (Complex.exp z₁) ∈ Zc (Phy S x) := hε (by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt ε0]
    have := (abs_lt.1 hr₁).2
    simp only [Function.comp_apply] at hu
    linarith)
  have hexp : Continuous fun z : ℂ => pt (Complex.exp z) := OnePoint.continuous_coe.comp Complex.continuous_exp
  have sub : (fun z => pt (Complex.exp z)) '' Gap c.pos (deck 1 ∘ a.pos) ⊆ Zc (Phy S x) := by
    unfold Zc at hz₁' ⊢
    rw [connectedComponentIn_eq hz₁']
    refine (cG.isPreconnected.image _ hexp.continuousOn).subset_connectedComponentIn ⟨z₁, hz₁, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; exact off z hz
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨u', hu'⟩ := (H.lc.hi.eventually (eventually_gt_atTop (|C| + 1))).exists
  obtain ⟨z₂, hz₂, hr₂⟩ := near u'
  have h3 := hC _ (sub ⟨z₂, hz₂, rfl⟩)
  rw [Complex.norm_exp] at h3
  have h4 := (abs_lt.1 hr₂).1
  simp only [Function.comp_apply] at hu'
  have h5 := Real.add_one_le_exp z₂.re
  linarith [le_abs_self C]

end IGBlueprint.Lib.N53_1Fin
