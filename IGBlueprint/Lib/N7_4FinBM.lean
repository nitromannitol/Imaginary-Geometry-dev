import IGBlueprint.Lib.N7_4FinBH
import IGBlueprint.Lib.N7_4FinBG
import IGBlueprint.Lib.N7_4FinBL
import IGBlueprint.Lib.N8_3FinFar

/-!
# Node 7.4: the weights near the launch point after a first cut

`visit_spec`: the first visit of a closed set. `Base`: the weights of the word at the start. `At.cum_bd`: the
weights of the first line near its launch point after the second line has run along `α`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet pt_mem_farSet pole_mem_farSet)
open IGBlueprint.Lib.N10_6Fin (Gd ES Tm GSt)

/-- The closed ball on the sphere. -/
def cb (R : ℝ) : Set Sph := pt '' closedBall (0 : ℂ) R

theorem isClosed_cb (R : ℝ) : IsClosed (cb R) :=
  ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed

theorem mem_cb {R : ℝ} {z : ℂ} : pt z ∈ cb R ↔ ‖z‖ ≤ R := by
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [OnePoint.coe_injective e, mem_closedBall, dist_zero_right] at hy
  · intro h; exact ⟨z, by rwa [mem_closedBall, dist_zero_right], rfl⟩

theorem cb_or_far (R : ℝ) (p : Sph) : p ∈ cb R ∨ p ∈ farSet R := by
  by_cases h : p ∈ farSet R
  · exact Or.inr h
  · left
    obtain ⟨z, hz, rfl⟩ := not_not.1 h
    exact ⟨z, ball_subset_closedBall hz, rfl⟩

/-- **The first visit of a closed set.** -/
theorem visit_spec {F : Set Sph} (hF : IsClosed F) {a : Stage} (ha : a ∈ ES (N4_6ClosedHit.closedHit F)) :
    (cT F a : ℝ≥0∞) < a.life ∧ (∀ u < cT F a, pt (a.η u) ∉ F) ∧ pt (a.η (cT F a)) ∈ F := by
  have hS := N4_6ClosedHit.closedHit_valid hF
  obtain ⟨h1, h2, h3, h4⟩ := N10_6Fin.ES_spec hS ha
  have hg := (N10_6Fin.Gd.gst ha.1).1
  have hlt : ∀ u < cT F a, pt (a.η u) ∉ F := by
    intro u hu hn
    have h5 := (N10_6Fin.of_hit hS ha.1 (u := u) ((ENNReal.coe_lt_coe.2 hu).trans h1) (not_disjoint_iff.2
      ⟨pt (a.η u), (N10_7Fin.mem_seg hg).2 ⟨u, le_rfl, rfl⟩, hn⟩)).2.2
    rw [h4] at h5
    exact absurd hu (not_lt.2 (ENNReal.coe_le_coe.1 h5))
  refine ⟨h1, hlt, ?_⟩
  have h6 : a.segment (cT F a) ∈ (N4_6ClosedHit.closedHit F).hits := by
    exact (N10_6Fin.later_hit hS ha le_rfl).1
  obtain ⟨p, hp, hpF⟩ := not_disjoint_iff.1 (show ¬ Disjoint (a.segment (cT F a)).trace F from h6)
  obtain ⟨u, hu, rfl⟩ := (N10_7Fin.mem_seg hg).1 hp
  rcases hu.lt_or_eq with h7 | h7
  · exact absurd hpF (hlt u h7)
  · rwa [← h7]

variable {k : ℝ} {s : Side} {w : Word} {σ α : Curve} {w' : Word} {e' : ℝ} {f : SphereMap} {C : ℝ}

/-- The weights of a word near the launch point: at least `avoid` on the side `s`, at least `r` on the other. -/
def Base (k : ℝ) (s : Side) (w : Word) (X r : ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S, |z| < X →
    (0 < s.sign * z → lam k * (1 + avoid k) ≤ s.sign * w.heights k z) ∧
    (s.sign * z < 0 → lam k * (1 + r) ≤ s.opp.sign * w.heights k z)

/-- The chart moves every real point by at most `C`. -/
theorem At.near_val (h : At k s w σ α w' e' f C) {u : ℝ} {x : ℂ} (hx : f (realPt u) = pt x) : ‖x - u‖ ≤ C := by
  have h1 : Tendsto (fun z : ℂ => ‖localCoord f z - z‖) (𝓝[H] (u : ℂ)) (𝓝 ‖x - u‖) := by
    have h2 : Tendsto pt (𝓝[H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
    have h3 := (h.pre.cont _ (realPt_mem u)).tendsto.comp h2
    rw [hx] at h3
    have h4 : Tendsto (localCoord f) (𝓝[H] (u : ℂ)) (𝓝 x) :=
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty x)).tendsto.comp h3
    exact (h4.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  have : (𝓝[H] (u : ℂ)).NeBot := N6_6.neBot_real u
  exact le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun z hz => h.near z hz)

theorem At.near_cb (h : At k s w σ α w' e' f C) {u R : ℝ} (hx : f (realPt u) ∈ cb R) : |u| ≤ R + C := by
  obtain ⟨z, hz, e⟩ := hx
  have h1 := h.near_val e.symm
  rw [mem_closedBall, dist_zero_right] at hz
  have h2 : ‖(u : ℂ)‖ ≤ ‖z‖ + ‖z - u‖ := by
    have := norm_sub_le z (z - u); rwa [sub_sub_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

theorem At.C_nonneg (h : At k s w σ α w' e' f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.near Complex.I (by show (0 : ℝ) < Complex.I.im; simp))

/-- A real point is sent to a piece or to a visible real point. -/
theorem At.trich (h : At k s w σ α w' e' f C) (y : ℝ) :
    f (realPt y) ∈ σ.trace ∨ f (realPt y) ∈ α.trace ∨
      ∃ z, f (realPt y) = realPt z ∧ realPt z ∉ σ.trace ∧ realPt z ∉ α.trace := by
  by_cases c1 : f (realPt y) ∈ σ.trace
  · exact Or.inl c1
  by_cases c2 : f (realPt y) ∈ α.trace
  · exact Or.inr (Or.inl c2)
  have h5 : f (realPt y) ∈ closure half := closure_mono h.pre.up.image_subset
    (h.pre.cont.image_closure ⟨_, realPt_mem y, rfl⟩)
  have h6 : f (realPt y) ∉ half := fun h6 =>
    (h.edge _ (realPt_mem y) (N7_3Fin.realPt_not_half y) h6).elim c1 c2
  rcases N7_3Fin.closed_cases h5 with h7 | h7 | ⟨z, h7⟩
  · exact absurd h7 h6
  · have h8 := h.seen _ (realPt_mem y) _ N17_2Chart.pole_mem (h7.trans h.pre.inf.symm) c1 c2
    exact absurd h8 (N42_1Fin.realPt_ne_pole y)
  · exact Or.inr (Or.inr ⟨z, h7, h7 ▸ c1, h7 ▸ c2⟩)

/-- **The weights after the first cut.** -/
theorem At.cum_bd (hk : ordinary k) (h : At k s w (Curve.const (pt 0)) α w' e' f C)
    {X r L : ℝ} (hB : Base k s w X r) (hr : r ≤ 0) (hX : L + C ≤ X) :
    (∀ z ∈ Ico 0 L, avoid k ≤ w'.cum s z) ∧ ∀ z ∈ Ico 0 L, r ≤ w'.cum s.opp z := by
  have hk0 := hk.1
  have hlam := lam_pos hk0
  have hav' : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have ht : ∀ {p}, p ∈ (Curve.const (pt 0)).trace ↔ p = pt 0 := fun {p} => by
    constructor
    · rintro ⟨u, hu, rfl⟩; exact N42_1Fin.const_run _ u hu
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, N42_1Fin.const_run _ 0 ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨S, hS, h1⟩ := h.hts
  obtain ⟨S', hS', h2⟩ := hB
  -- the preimage of the exceptional set
  have hf2 : {y | ∃ z ∈ S', f (realPt y) = realPt z ∧ realPt z ∉ (Curve.const (pt 0)).trace ∧
      realPt z ∉ α.trace}.Finite := by
    refine Set.Finite.of_finite_image (f := fun y => (value (f (realPt y))).re) (hS'.subset ?_) ?_
    · rintro _ ⟨y, ⟨z, hz, e, -⟩, rfl⟩
      show (value (f (realPt y))).re ∈ S'
      rw [e]; exact hz
    · rintro y ⟨z, -, e, h4, h5⟩ y' ⟨z', -, e', -, -⟩ h6
      have h7 : z = z' := by
        have h8 : (value (f (realPt y))).re = (value (f (realPt y'))).re := h6
        rw [e, e'] at h8; exact h8
      exact realPt_inj (h.seen _ (realPt_mem y) _ (realPt_mem y') (by rw [e, e', h7]) (e ▸ h4) (e ▸ h5))
  -- the bounds at good points
  have key : ∀ y : ℝ, y ∉ S → y ∉ {y | ∃ z ∈ S', f (realPt y) = realPt z ∧
      realPt z ∉ (Curve.const (pt 0)).trace ∧ realPt z ∉ α.trace} → f (realPt y) ≠ pt 0 → |y| < L →
      (0 < s.sign * y → lam k * (1 + avoid k) ≤ s.sign * w'.heights k y) ∧
        (s.sign * y < 0 → lam k * (1 + r) ≤ s.opp.sign * w'.heights k y) := by
    intro y y1 y2 y3 y4
    have c1 : f (realPt y) ∉ (Curve.const (pt 0)).trace := fun h => y3 (ht.1 h)
    obtain ⟨g1, -, g3⟩ := h1 y y1
    rcases h.trich y with c | c | ⟨z, e, z1, z2⟩
    · exact absurd c c1
    · have hy0 := h.onY y c c1
      refine ⟨fun _ => ?_, fun hy => absurd hy0 (not_le.2 hy)⟩
      have e1 : s.sign * hh k s = -(2 * lp k) := by
        unfold hh; rw [mul_neg, ← mul_assoc, sign_sq, one_mul]
      have e2 : lam k * (1 + avoid k) = -lam k + 2 * lp k := by rw [lp_eq hk0]; unfold avoid; ring
      rw [g3 c c1, mul_sub, e1, e2]
      split_ifs
      · rw [mul_neg, ← mul_assoc, sign_sq, one_mul]; linarith
      · rw [← mul_assoc, sign_sq, one_mul]; linarith
    · obtain ⟨v1, v2⟩ := h.vis y z e z1 z2
      have hz0 : z ≠ 0 := fun h0 => z1 (by rw [h0, realPt_zero]; exact ht.2 rfl)
      have hzX : |z| < X := by
        have := h.near_real e
        have h5 : |z| ≤ |z - y| + |y| := by have := abs_add_le (z - y) y; rwa [sub_add_cancel] at this
        linarith
      have hzS : z ∉ S' := fun hz => y2 ⟨z, hz, e, z1, z2⟩
      obtain ⟨b1, b2⟩ := h2 z hzS hzX
      rw [g1 c1 (e ▸ z2) z e]
      have hsz : s.sign * z ≠ 0 := mul_ne_zero (sign_ne s) hz0
      refine ⟨fun hy => b1 ?_, fun hy => b2 ?_⟩
      · rcases lt_or_gt_of_ne hsz with h6 | h6
        · exact absurd (v2 h6) (not_lt.2 hy.le)
        · exact h6
      · rcases lt_or_gt_of_ne hsz with h6 | h6
        · exact h6
        · exact absurd (h.pos.trans_lt (v1 h6)) (not_lt.2 hy.le)
  -- from the points to the weights
  have main : ∀ (d : Side) (c : ℝ), (∀ y : ℝ, y ∉ S → y ∉ {y | ∃ z ∈ S', f (realPt y) = realPt z ∧
      realPt z ∉ (Curve.const (pt 0)).trace ∧ realPt z ∉ α.trace} → f (realPt y) ≠ pt 0 → |y| < L →
      0 < d.sign * y → lam k * (1 + c) ≤ d.sign * w'.heights k y) → ∀ z ∈ Ico 0 L, c ≤ w'.cum d z := by
    intro d c hd z hz
    have h3 := near_word hk0 (stp_heights k w') 0 d hz.1
    rw [← can_eq, h.can] at h3
    obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3.and (gt_mem_nhds hz.2 |>.filter_mono nhdsWithin_le_nhds))
    have hu' : z < u := hu
    -- a good point in this interval
    obtain ⟨y, hy, hyS, hy0⟩ : ∃ y : ℝ, d.sign * y ∈ Ioo z u ∧ y ∉ S ∪ {y | ∃ z ∈ S', f (realPt y) = realPt z ∧
        realPt z ∉ (Curve.const (pt 0)).trace ∧ realPt z ∉ α.trace} ∧ f (realPt y) ≠ pt 0 := by
      cases d
      · obtain ⟨y, hy, h4, h5⟩ := exists_off (h.fib (pt 0)) (hS.union hf2) (show -u < -z by linarith)
        exact ⟨y, ⟨by simp only [Side.sign]; linarith [hy.2], by simp only [Side.sign]; linarith [hy.1]⟩, h4, h5⟩
      · obtain ⟨y, hy, h4, h5⟩ := exists_off (h.fib (pt 0)) (hS.union hf2) hu'
        exact ⟨y, ⟨by simp only [Side.sign]; linarith [hy.1], by simp only [Side.sign]; linarith [hy.2]⟩, h4, h5⟩
    rw [mem_union, not_or] at hyS
    obtain ⟨h4, h5⟩ := hus hy
    have h6 : d.sign * (d.sign * y) + 0 = y := by rw [← mul_assoc, sign_sq, one_mul, add_zero]
    rw [h6] at h4
    have h7 : 0 < d.sign * y := hz.1.trans_lt hy.1
    have h8 : |y| < L := by
      have : |d.sign * y| = |y| := by rw [abs_mul]; cases d <;> simp [Side.sign]
      rw [← this, abs_of_pos h7]; exact h5
    have h9 := hd y hyS.1 hyS.2 hy0 h8 h7
    rw [h4, ← mul_assoc, ← mul_assoc, sign_sq, one_mul] at h9
    have := le_of_mul_le_mul_left h9 hlam
    linarith
  refine ⟨main s _ fun y a1 a2 a3 a4 a5 => (key y a1 a2 a3 a4).1 a5, main s.opp _ fun y a1 a2 a3 a4 a5 =>
    (key y a1 a2 a3 a4).2 ?_⟩
  rw [sign_opp, neg_mul] at a5; linarith

end IGBlueprint.Lib.N7_4Fin
