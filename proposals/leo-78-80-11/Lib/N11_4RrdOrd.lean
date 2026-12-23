import IGBlueprint.Lib.N11_4RchCrs
import IGBlueprint.Lib.N16_1FinGeo
import IGBlueprint.Lib.N11_4RgaZp

/-!
# Node 11.4, `ReadStep`: the order along a bank

The chart `d.f` of a domain `V` goes at the pole to the end of the half plane.  A flank `F` runs from the end to the other end, off
`V`; the set `P` (the path so far, and the part of a wall flank which is far away) is off `V`, holds the tip, and each of its points is
joined in `P` to a point off the half plane (`Rooted`).

`cross`: the crosscut lemma of `N11_4RchJor` for four points `0, x, x'`, pole of the line, seen from the end.
`after`: if one side of the line is at `F c` for the parameter `x`, and `F` is off `P` up to `c`, then for no larger parameter it is in
`P` or on `F` beyond `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.R11w.Rrd

open IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4Rch (crosscut turn_turn turn_inj below_off)
open IGBlueprint.Lib.N11_4FrC (turn_holo line_cl)

local notation "I" => unitInterval

/-- `crosscut` for the points `a, b, c` in one of the two orders. -/
theorem crosscut' {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : pole ∉ V) {a b c : ℝ}
    (h : (a < b ∧ b < c) ∨ (c < b ∧ b < a)) {τ : ℝ → ℂ} (hτ : ContinuousOn τ (Icc 0 1)) (hi : InjOn τ (Icc 0 1))
    (h0 : ψ (realPt a) = pt (τ 0)) (h1 : ψ (realPt c) = pt (τ 1)) (hoff : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ V) {N : Set Sph}
    (hN : IsPreconnected N) (hNV : Disjoint N V) (hNτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ N) (hb : ψ (realPt b) ∈ N)
    (hd : ψ pole ∈ N) : False := by
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact crosscut hψ hV h2 h3 hτ hi h0 h1 hoff hN hNV hNτ hb hd
  · have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact crosscut (τ := fun t => τ (1 - t)) hψ hV h2 h3 (hτ.comp (by fun_prop) m)
      (fun s hs t ht e => by have := hi (m s hs) (m t ht) e; linarith) (by simpa using h1) (by simpa using h0)
      (fun t ht => hoff _ (m t ht)) hN hNV (fun t ht => hNτ _ (m t ht)) hb hd

/-- The change of the line which takes `0` to the pole and the pole to `X`. -/
theorem flip_real {X t : ℝ} (ht : t ≠ 0) : N16_1Fin.turn (-X⁻¹) (realPt t) = realPt (-t⁻¹ + X) := by
  rw [N16_1Fin.turn_eq, DefectA03.exchange_realPt ht]
  show pt (((-t⁻¹ : ℝ) : ℂ) + -(((-X⁻¹)⁻¹ : ℝ) : ℂ)) = pt ((-t⁻¹ + X : ℝ) : ℂ)
  congr 1
  rw [← ofReal_neg, ← ofReal_add]
  congr 2
  rw [inv_neg, inv_inv, neg_neg]

/-- **Four points of the line, seen from the end.** An arc off the domain from the end to the point over `x` separates the point over `0`
from the point over any larger `x'`. -/
theorem cross {e : End} {Φ : SphereMap} {V : Region} (hΦ : Extended Φ half V) (hVh : V ⊆ half) (hg : Φ pole = e.turn (pt 0))
    (s : Side) {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') {F : ℝ → Sph} {c : ℝ} (hc : 0 < c) (hF : ContinuousOn F (Icc 0 c))
    (hFi : InjOn F (Icc 0 c)) (F0 : F 0 = e.turn (pt 0)) (Fne : ∀ u ∈ Icc 0 c, F u ≠ e.turn pole) (hFV : ∀ u ∈ Icc 0 c, F u ∉ V)
    (hx : Φ (realPt (s.sign * x)) = F c) {N : Set Sph} (hN : IsPreconnected N) (hNV : Disjoint N V) (hNF : ∀ u ∈ Icc 0 c, F u ∉ N)
    (hN0 : Φ (pt 0) ∈ N) (hN1 : Φ (realPt (s.sign * x')) ∈ N) : False := by
  set X := s.sign * x with hXd
  set X' := s.sign * x' with hXd'
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s; exacts [Or.inr rfl, Or.inl rfl]
  have hx' : 0 < x' := h0.trans h1
  have hX' : X' ≠ 0 := by rcases hσ with h | h <;> rw [hXd', h] <;> simp [hx'.ne']
  have hD : X' - X ≠ 0 := by
    rcases hσ with h | h <;> rw [hXd, hXd', h] <;> intro k <;> linarith
  set g := N16_1Fin.turn (-X'⁻¹) with hgd
  have g0 : g (realPt 0) = pole := by rw [N7_3Fin.realPt_zero]; exact N16_1Fin.turn_zero _
  have gp : g pole = realPt X' := by rw [hgd, N16_1Fin.turn_pole, inv_neg, inv_inv, neg_neg]
  have gb : g (realPt X'⁻¹) = pt 0 := by
    rw [hgd, flip_real (inv_ne_zero hX'), inv_inv, neg_add_cancel, N7_3Fin.realPt_zero]
  have gc : g (realPt (X' - X)⁻¹) = realPt X := by
    rw [hgd, flip_real (inv_ne_zero hD), inv_inv]; congr 1; ring
  have hψ := N77_3Fin.Sup.ext_post ((N16_1Fin.mob_turn (-X'⁻¹)).pre hΦ) (turnHomeo e) (turn_holo e)
  have hm : ∀ (A : Set Sph) (p : Sph), p ∈ turnHomeo e '' A ↔ e.turn p ∈ A := fun A p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [show e.turn (turnHomeo e q) = q from turn_turn _ _]
    · exact fun h => ⟨_, h, turn_turn _ _⟩
  have hV : pole ∉ turnHomeo e '' V := fun h =>
    N17_2Comp.pole_not_mem_half ((turn_mem_half e _).1 (hVh ((hm _ _).1 h)))
  have m : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Icc 0 c := fun t ht => ⟨mul_nonneg hc.le ht.1, mul_le_of_le_one_right hc.le ht.2⟩
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, e.turn (F (c * t)) ≠ pole := fun t ht h => by
    refine Fne _ (m t ht) ?_
    rw [← h, turn_turn]
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (e.turn (F (c * t)))) = e.turn (F (c * t)) := fun t ht =>
    N17_2Chart.pt_value (hfin t ht)
  have ord : (0 < X'⁻¹ ∧ X'⁻¹ < (X' - X)⁻¹) ∨ ((X' - X)⁻¹ < X'⁻¹ ∧ X'⁻¹ < 0) := by
    rcases hσ with h | h
    · left
      rw [hXd, hXd', h, one_mul, one_mul]
      exact ⟨inv_pos.2 hx', (inv_lt_inv₀ hx' (by linarith)).2 (by linarith)⟩
    · right
      rw [hXd, hXd', h, show (-1 * x' - -1 * x)⁻¹ = -(x' - x)⁻¹ by rw [← inv_neg]; congr 1; ring,
        show (-1 * x')⁻¹ = -x'⁻¹ by rw [← inv_neg]; congr 1; ring]
      have h2 : x'⁻¹ < (x' - x)⁻¹ := (inv_lt_inv₀ hx' (by linarith)).2 (by linarith)
      exact ⟨by linarith, by linarith [inv_pos.2 hx']⟩
  refine crosscut' hψ hV ord (τ := fun t => value (e.turn (F (c * t)))) ?_ ?_ ?_ ?_ (fun t ht h => ?_)
    (hN.image _ (turnHomeo e).continuous.continuousOn) ((disjoint_image_iff (turnHomeo e).injective).2 hNV) (fun t ht h => ?_)
    ⟨_, hN0, ?_⟩ ⟨_, hN1, ?_⟩
  · intro t ht
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin t ht)) ?_
    exact (turnHomeo e).continuous.continuousAt.comp_continuousWithinAt
      ((hF.comp (f := fun t : ℝ => c * t) (by fun_prop) m) t ht)
  · intro t ht t' ht' h
    have h2 : e.turn (F (c * t)) = e.turn (F (c * t')) := by rw [← hτ t ht, ← hτ t' ht', show value _ = value _ from h]
    exact mul_left_cancel₀ hc.ne' (hFi (m t ht) (m t' ht') (turn_inj e h2))
  · show e.turn (Φ (g (realPt 0))) = pt (value (e.turn (F (c * 0))))
    rw [hτ 0 ⟨le_rfl, zero_le_one⟩, mul_zero, g0, hg, F0]
  · show e.turn (Φ (g (realPt (X' - X)⁻¹))) = pt (value (e.turn (F (c * 1))))
    rw [hτ 1 ⟨zero_le_one, le_rfl⟩, mul_one, gc, hx]
  · rw [hτ t ht, hm, turn_turn] at h
    exact hFV _ (m t ht) h
  · rw [hτ t ht, hm, turn_turn] at h
    exact hNF _ (m t ht) h
  · show e.turn _ = e.turn (Φ (g (realPt X'⁻¹))); rw [gb]
  · show e.turn _ = e.turn (Φ (g pole)); rw [gp]

/-- The open lower half plane. -/
def below : Set Sph := pt '' {z : ℂ | z.im < 0}

theorem below_conn : IsPreconnected below :=
  ((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn

theorem below_half : Disjoint below (closure half) := disjoint_left.2 fun p hp h => by
  obtain ⟨z, hz, rfl⟩ := hp
  exact below_off .bottom hz h

/-- What is off the half plane is below it, or a limit from below. -/
theorem compl_below : halfᶜ ⊆ closure below := by
  have h1 : ∀ z : ℂ, z.im ≤ 0 → pt z ∈ closure below := fun z hz => by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
    rw [closure_setOfPred_im_lt]; exact hz
  intro p hp
  induction p using OnePoint.rec with
  | infty =>
    have hT : Tendsto (fun t : ℝ => pt ((-t : ℝ) * Complex.I)) atTop (𝓝 pole) := by
      have h2 : Tendsto (fun t : ℝ => ((-t : ℝ) * Complex.I : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) tendsto_id
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact le_abs_self t
      exact OnePoint.tendsto_coe_infty.comp h2
    refine mem_closure_of_tendsto hT ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact ⟨_, by simp [ht], rfl⟩
  | coe z => exact h1 z (not_lt.1 fun h => hp ⟨z, h, rfl⟩)

/-- Each point of `P` is joined in `P` to a point off the half plane. -/
def Rooted (P : Set Sph) : Prop := ∀ q ∈ P, ∃ K ⊆ P, IsPreconnected K ∧ q ∈ K ∧ ∃ p ∈ K, p ∉ half

theorem Rooted.union {P Q : Set Sph} (h : Rooted P) (h' : Rooted Q) : Rooted (P ∪ Q) := fun q hq => by
  rcases hq with hq | hq
  · obtain ⟨K, h1, h2⟩ := h q hq; exact ⟨K, h1.trans subset_union_left, h2⟩
  · obtain ⟨K, h1, h2⟩ := h' q hq; exact ⟨K, h1.trans subset_union_right, h2⟩

/-- **The order along a bank.** -/
theorem after {e : End} {Φ : SphereMap} {V : Region} (hΦ : Extended Φ half V) (hVh : V ⊆ half) (hg : Φ pole = e.turn (pt 0))
    {F : ℝ → Sph} (hF : ContinuousOn F I) (hFi : InjOn F I) (hFh : ∀ u ∈ I, F u ∈ closure half) (F0 : F 0 = e.turn (pt 0))
    (F1 : F 1 = e.turn pole) (hFV : ∀ u ∈ I, F u ∉ V) {P : Set Sph} (hP : Rooted P) (hPV : Disjoint P V)
    (htip : Φ (pt 0) ∈ P) (s : Side) {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hoff : ∀ u ∈ Icc 0 c, F u ∉ P) (hx : Φ (realPt (s.sign * x)) = F c) :
    Φ (realPt (s.sign * x')) ∉ P ∪ F '' Ioc c 1 := by
  intro hx'
  obtain ⟨K, hKP, hK, htK, p, hpK, hp⟩ := hP _ htip
  have hO : e.turn pole ∉ half := fun h => N17_2Comp.pole_not_mem_half ((turn_mem_half e _).1 h)
  have hsub : Icc 0 c ⊆ I := Icc_subset_Icc_right hc1.le
  -- a connected set which joins the point over `x'` to a point off the half plane
  obtain ⟨M, hM, hxM, ⟨q, hqM, hq⟩, hMV, hMF⟩ : ∃ M : Set Sph, IsPreconnected M ∧ Φ (realPt (s.sign * x')) ∈ M ∧ (∃ q ∈ M, q ∉ half) ∧
      Disjoint M V ∧ ∀ u ∈ Icc 0 c, F u ∉ M := by
    rcases hx' with h | ⟨c', hc', h⟩
    · obtain ⟨K', h1, h2, h3, h4⟩ := hP _ h
      exact ⟨K', h2, h3, h4, hPV.mono_left h1, fun u hu k => hoff u hu (h1 k)⟩
    · have hsub' : Icc c' 1 ⊆ I := Icc_subset_Icc_left (hc.le.trans hc'.1.le)
      refine ⟨F '' Icc c' 1, isPreconnected_Icc.image _ (hF.mono hsub'), ⟨c', ⟨le_rfl, hc'.2⟩, h⟩, ⟨_, ⟨1, ⟨hc'.2, le_rfl⟩, rfl⟩, F1 ▸ hO⟩,
        disjoint_left.2 ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ h2
        exact hFV u (hsub' hu) h2
      · rintro u hu ⟨v, hv, h2⟩
        have := hFi (hsub' hv) (hsub hu) h2
        linarith [hu.2, hv.1, hc'.1]
  have hA : IsPreconnected (below ∪ {p, q}) := below_conn.subset_closure subset_union_left
    (union_subset subset_closure (by rintro w (rfl | rfl); exacts [compl_below hp, compl_below hq]))
  have hN : IsPreconnected ((below ∪ {p, q}) ∪ K ∪ M) :=
    IsPreconnected.union q (Or.inl (Or.inr (Or.inr rfl))) hqM (IsPreconnected.union p (Or.inr (Or.inl rfl)) hpK hA hK) hM
  refine cross hΦ hVh hg s h0 h1 hc (hF.mono hsub) (hFi.mono hsub) F0 (fun u hu h => ?_) (fun u hu => hFV u (hsub hu)) hx hN ?_
    (fun u hu h => ?_) (Or.inl (Or.inr htK)) (Or.inr hxM)
  · have := hFi (hsub hu) ⟨zero_le_one, le_rfl⟩ (h.trans F1.symm)
    linarith [hu.2]
  · refine disjoint_left.2 ?_
    rintro w (((h | rfl | rfl) | h) | h) hw
    · exact disjoint_left.1 below_half h (subset_closure (hVh hw))
    · exact hp (hVh hw)
    · exact hq (hVh hw)
    · exact disjoint_left.1 hPV (hKP h) hw
    · exact disjoint_left.1 hMV h hw
  · rcases h with ((h | h | h) | h) | h
    · exact disjoint_left.1 below_half h (hFh u (hsub hu))
    · exact hoff u hu (h ▸ hKP hpK)
    · exact hMF u hu ((show F u = q from h) ▸ hqM)
    · exact hoff u hu (hKP h)
    · exact hMF u hu h

end IGBlueprint.R11w.Rrd
