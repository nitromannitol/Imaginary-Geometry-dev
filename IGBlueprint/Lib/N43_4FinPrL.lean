import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N43_3FinCho
import IGBlueprint.Lib.N43_3FinRstVal

/-!
# Node 43.4: the landing point of the first ray in the slit chart

`chart_fiber`: the points of the closed half-plane above the landing point are `0` and `M other`. `jump_zero`, `jump_other`: the jumps
of the outgoing heights there are above `-2 λ`, so by the test of 25.6 no ray in the slit lands there (`no_land`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N43_3Fin.Rst (pre_M)
open IGBlueprint.Lib.N43_3Fin.Joi (preC preC_real chart_pt)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {a : ArmInput} {l : ArmSlit}

/-- **The points above the landing point.** -/
theorem chart_fiber (h : Arc a) (hl : l.valid a) {q : Sph} (hq : q ∈ frontier half) (e : l.chart q = realPt a.x) :
    q = realPt 0 ∨ q = realPt (l.M l.other) := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hxp : a.x ≠ 0 := h.pos.ne'
  induction q using OnePoint.rec with
  | infty =>
    exfalso
    have h1 : l.chart pole = pt 0 := by
      show l.f (translate l.opening (exchange (translate (-(l.q : ℂ)) pole))) = _
      rw [show translate (-(l.q : ℂ)) pole = pole from rfl, N6_3.exchange_pole]
      show l.f (pt (0 + (l.opening : ℂ))) = _
      rw [zero_add]; exact hl.2.2.2.2.2.2.2.2.1
    have h2 : pt 0 = realPt a.x := h1.symm.trans e
    have h3 : (0 : ℂ) = (a.x : ℂ) := OnePoint.coe_injective h2
    exact hxp (by exact_mod_cast h3.symm)
  | coe y =>
    have hy0 : 0 ≤ y.im := N9_4Fin.mem_shut.1 (frontier_subset_closure hq)
    have hy : y.im = 0 := by
      by_contra hn
      rw [N17_2Far.isOpen_half.frontier_eq] at hq
      exact hq.2 ⟨y, lt_of_le_of_ne hy0 (Ne.symm hn), rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, y = r := ⟨y.re, Complex.ext (by simp) (by simpa using hy)⟩
    by_cases hrq : r = l.q
    · exfalso
      subst hrq
      have h1 : l.chart (realPt l.q) = pole := by
        show l.f (translate l.opening (exchange (pt ((l.q : ℂ) + -(l.q : ℂ))))) = _
        rw [add_neg_cancel, N6_3.exchange_zero]
        exact hl.2.1
      exact OnePoint.coe_ne_infty _ (e.symm.trans h1)
    · have h1 := chart_pt hf (ofReal_Hbar r) (by exact_mod_cast hrq : (r : ℂ) ≠ l.q)
      rw [preC_real] at h1
      have h2 : Φ (pre l r) = a.x := OnePoint.coe_injective (h1.symm.trans e)
      have h3 : pre l r = 0 ∨ pre l r = l.other := by
        refine P.foot h2 (not_lt.1 fun hh => ?_) (not_lt.1 fun hh => ?_)
        · have := P.ltL _ hh; rw [h2, Complex.ofReal_re] at this; exact lt_irrefl _ this
        · have := P.ltR _ hh; rw [h2, Complex.ofReal_re] at this; exact lt_irrefl _ this
      rcases h3 with h3 | h3
      · left; have := M_pre (l := l) (t := r); rw [h3, M_zero] at this; rw [← this]; rfl
      · right; have := M_pre (l := l) (t := r); rw [h3] at this; rw [← this]; rfl

/-- **No ray in the slit lands above the landing point of the first ray.** -/
theorem no_land (R : R25.Repaired25_6) (hK : 8 ≤ a.K) (h : Arc a) (hl : l.valid a) (hw : a.w.twoEnded a.K)
    (hx : a.w.cum .right a.x < 0) (hs : (l.steps a).valid) (θ : ℝ) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ g ∂(low l a).law, ¬ N43_2Fin.Lands a.k θ (low l a) u g (realPt 0) ∧
      ¬ N43_2Fin.Lands a.k θ (low l a) u g (realPt (l.M l.other)) := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hk : flowing a.k := (dual_flowing hK).1
  have hk2 : a.k ≤ 2 := (dual_flowing hK).2
  have hk0 := hk.1
  have hb := low_valid hs
  have hlm : 0 < lam a.k := N4_3.lam_pos hk0
  have hv := valid_height hb (θ * chi a.k)
  have M1 := seed_pos P
  have M2 := seed_lt P
  have M3 := other_lt P
  have hval : ∀ t, ((low l a).withHeight (θ * chi a.k)).value t = (l.steps a).value t + (-(pang * chi a.k) + θ * chi a.k) :=
    fun t => by show (l.steps a).value t + _ + _ = _; ring
  have cR : ∀ t, -2 < a.w.cum .right |l.realAt t| := fun t => hw.1.2 .right _ (abs_nonneg _)
  filter_upwards [ae_test (θ := θ) R hk hb hu 0, ae_test (θ := θ) R hk hb hu (l.M l.other)] with g g1 g2
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · have h1 := (g1 hL).1
    obtain ⟨y, ⟨-, a1⟩, a2⟩ := ((N5_2Fin.eventually_limL hv 0).and self_mem_nhdsWithin).exists
    obtain ⟨y', ⟨-, b1⟩, b2, b3⟩ := ((N5_2Fin.eventually_limR hv 0).and (Ioo_mem_nhdsGT M1)).exists
    have a2' : y < 0 := a2
    rw [← a1, ← b1, hval, hval, div_le_iff₀ hlm] at h1
    have e1 : (l.steps a).value y = -1 * (1 + (-2 + a.k * (2 + a.w.cum .right |l.realAt y|) / 4)) * lam a.k := by
      show (if y < 0 then (-1 : ℝ) else 1) * (1 + l.cum a y) * _ = _
      rw [if_pos a2', cum1 P a2']
    have e2 : (l.steps a).value y' = 1 * (1 + 0) * lam a.k := by
      show (if y' < 0 then (-1 : ℝ) else 1) * (1 + l.cum a y') * _ = _
      rw [if_neg (not_lt.2 b2.le), cum2 b2 b3]
    rw [e1, e2] at h1
    have := mul_pos (mul_pos hk0 (show 0 < 2 + a.w.cum .right |l.realAt y| by linarith [cR y])) hlm
    nlinarith
  · have h1 := (g2 hL).1
    have hr : l.realAt (l.M l.other) = a.x := by rw [realAt_eq hf M3.ne, pre_M, P.atT, Complex.ofReal_re]
    have hnear : ∀ᶠ t in 𝓝 (l.M l.other), a.w.cum .right |l.realAt t| = a.w.cum .right |a.x| := by
      have h2 := tendsto_realAt P hf M3.ne
      rw [hr] at h2
      exact h2.eventually (cum_near (e := .right) hw.1.1 (show 0 < (1 : ℝ) * a.x by linarith [h.pos]) h.off)
    obtain ⟨y, ⟨-, a1⟩, a2, a3⟩ := ((N5_2Fin.eventually_limL hv (l.M l.other)).and (Ioo_mem_nhdsLT M2)).exists
    obtain ⟨y', ⟨⟨-, b1⟩, b2, b3⟩, b4⟩ := (((N5_2Fin.eventually_limR hv (l.M l.other)).and (Ioo_mem_nhdsGT M3)).and
      (nhdsWithin_le_nhds hnear)).exists
    rw [← a1, ← b1, hval, hval, div_le_iff₀ hlm] at h1
    have e1 : (l.steps a).value y = 1 * (1 + (2 - a.k)) * lam a.k := by
      show (if y < 0 then (-1 : ℝ) else 1) * (1 + l.cum a y) * _ = _
      rw [if_neg (not_lt.2 (M1.trans a2).le), cum3 P a2 a3]
    have e2 : (l.steps a).value y' = 1 * (1 + -a.k * (2 + a.w.cum .right |a.x|) / 4) * lam a.k := by
      show (if y' < 0 then (-1 : ℝ) else 1) * (1 + l.cum a y') * _ = _
      rw [if_neg (not_lt.2 (M1.trans (M2.trans b2)).le), cum4 P b2 b3, b4]
    rw [e1, e2] at h1
    have hx' : a.w.cum .right |a.x| < 0 := by rw [abs_of_pos h.pos]; exact hx
    have := mul_pos (mul_pos hk0 (show 0 < 2 - a.w.cum .right |a.x| by linarith)) hlm
    nlinarith

end IGBlueprint.Lib.N43_4Fin
