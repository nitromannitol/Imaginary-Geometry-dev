import IGBlueprint.Lib.N53_1FinKZet
import IGBlueprint.Lib.N53_1FinConPln

/-!
# Node 53.1, `HostStep`: the contacts of the ray of a mark with the line

`Cdt`: the field of the disk is the field of the plane, seen through the chart, and the rays of the plane have the contact data of 62.8. `vis_at`: at each time `t` at
which the path of a mark is on the line there are the data `Vis`; the path stops there if it has merged with its own wall, and goes on if not.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin (range_notMem_sides)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc IsPath sameOut_iff sameIn_iff)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat mat_of_rule)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_3Fin (Nwl Meet)

/-- Two curves which come together to a point run together shortly before. -/
theorem co_back {x y : ℝ → ℂ} {s t : ℝ} (h : Co (neg x) (neg y) (-s) (-t)) : ∃ s' < s, ∃ t' < t, Co x y s' t' := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  have hu : -s < u := hu
  set m := (-s + u) / 2 with hm
  have m1 : -s < m := by rw [hm]; linarith
  have m2 : m < u := by rw [hm]; linarith
  have hI : ∀ r ∈ Icc (-m) s, -r ∈ Icc (-s) u := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨-m, by linarith, -σ m, ?_, s, by linarith, fun r => -σ (-r), by simp, ?_, fun a ha b hb hab => ?_, fun r hr => ?_⟩
  · have := hσ.mono ⟨le_rfl, hu.le⟩ ⟨m1.le, m2.le⟩ m1
    rw [h0] at this; linarith
  · exact (hσ.cont.comp continuousOn_neg hI).neg
  · exact neg_lt_neg (hσ.mono (hI b hb) (hI a ha) (neg_lt_neg hab))
  · have := hσ.pos (-r) (hI r hr)
    simpa [neg] using this

/-- Two curves which carry the same path run together. -/
theorem co_mid {x y : ℝ → ℂ} {t v : ℝ} (htv : t < v) {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc t v)) (ha' : StrictMonoOn a (Icc t v)) (hb : ContinuousOn b (Icc t v))
    (hb' : StrictMonoOn b (Icc t v)) (h : ∀ r ∈ Icc t v, x (a r) = y (b r)) : Co x y (a t) (b t) :=
  Co.trans (Co.symm ⟨v, htv, a, rfl, ha, ha', fun _ _ => rfl⟩ : Co x (fun r => x (a r)) (a t) t) ⟨v, htv, b, rfl, hb, hb', fun r hr => (h r hr).symm⟩

variable {k : ℝ} {E E' : ℂ → PlaneRay} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {q : ℕ → ℂ} {i m : ℕ}

/-- **The field and the rays of a disk.** -/
structure Cdt (k : ℝ) (S₀ : Set Sample) (E E' : ℂ → PlaneRay) (S : Set ℂ) (l : Lens) (z : ℂ) (h : HField) (g : PlaneField) (R : Side → ℂ → Passage) (B : ℂ → ℝ) : Prop where
  ray : ∀ e, ∀ v ∈ S, Rp k (ang e) (pth (e.select E E') v) (R e v)
  meet : ∀ e, ∀ v ∈ S, ∀ e', ∀ v' ∈ S, Meet k (tst k S₀) g (R e v) (R e' v')
  cont : ContinuousOn (l.chartAt z) (closure half)
  diff : DifferentiableOn ℂ (localCoord (l.chartAt z)) H
  inj : InjOn (localCoord (l.chartAt z)) H
  lift : Lift H (localCoord (l.chartAt z)) B
  field : h = coordField hWin (localCoord (l.chartAt z)) B (chi k) g

namespace Pln
variable (G : Pln k E E' (range q) δ A P s₀ s₁ t₀ t₁ l (q i) (q m))
include G

/-- Points of the cell and of its walls lie over different points. -/
theorem wall_ne (s : Side) {ζ : ℂ} (hζ : ζ ∈ H) {x : ℝ} (hx : 0 < s.sign * x) : l.chartAt (q i) (pt ζ) ≠ l.chartAt (q i) (realPt x) := fun e => by
  rw [show realPt x = pt ((x : ℝ) : ℂ) from rfl, G.at_cl (subset_closure hζ), G.at_cl (sgn_cl x)] at e
  have e1 := add_right_cancel (OnePoint.coe_injective e)
  have hd := G.lm_bij.mapsTo hζ
  obtain ⟨⟨t, ht⟩, -⟩ := G.lm_real s hx
  have hz : l.liftMap x ∉ upSet A.pos ∧ l.liftMap x ∉ downSet A.pos ∨ l.liftMap x ∉ upSet P.pos ∧ l.liftMap x ∉ downSet P.pos := by
    rw [← ht]
    cases s
    · exact .inr (range_notMem_sides G.str.lc t)
    · exact .inl (range_notMem_sides G.str.la t)
  have h2 := G.low.2.1
  have h3 := N29_11Fin.up_sub G.str.la G.str.lc h2
  have h4 := G.one_copy (G.dom_gap hd) (v := l.liftMap x) (by rcases hz with h | h; exacts [fun h5 => h.1 (h3 h5), h.1])
    (by rcases hz with h | h; exacts [h.2, fun h5 => h.2 (h2 h5)]) e1.symm
  have h5 := G.lm_inj (sgn_cl x) (subset_closure hζ) h4
  have h6 : (0 : ℝ) < ζ.im := hζ
  rw [← h5, Complex.ofReal_im] at h6
  exact lt_irrefl _ h6

theorem chart_inj : InjOn (l.chartAt (q i)) half := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [G.at_cl (subset_closure hx), G.at_cl (subset_closure hy)] at e
  have h1 := G.dom_gap (G.lm_bij.mapsTo hx)
  have h2 := G.dom_gap (G.lm_bij.mapsTo hy)
  have a1 := G.str.la.sides'.2.2.1
  have a2 := G.str.lc.sides'.2.2.1
  exact congrArg pt (G.lm_inj (subset_closure hx) (subset_closure hy)
    (G.one_copy h2 (fun h => disjoint_left.1 a2 h h1.2) (fun h => disjoint_left.1 a1 h1.1 h) (add_right_cancel (OnePoint.coe_injective e))))

/-- The chart is injective near a point of the line, up to the line. -/
theorem chart_near {y₀ : ℂ} (hy : y₀ ∈ closure H) : ∃ η > 0, ∀ w ∈ closure H ∩ ball y₀ η, ∀ w' ∈ closure H ∩ ball y₀ η,
    l.chartAt (q i) (pt w) = l.chartAt (q i) (pt w') → w = w' := by
  obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 (G.lm_cont y₀ hy) 3 (by norm_num)
  refine ⟨η, hη, fun w hw w' hw' e => G.lm_inj hw.1 hw'.1 ?_⟩
  rw [G.at_cl hw.1, G.at_cl hw'.1] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_right_cancel (OnePoint.coe_injective e))
  have h2 : ‖l.liftMap w - l.liftMap w'‖ < 6 := by
    have a1 := h1 hw.1 hw.2; have a2 := h1 hw'.1 hw'.2
    rw [← dist_eq_norm]; linarith [dist_triangle_right (l.liftMap w) (l.liftMap w') (l.liftMap y₀)]
  rw [show l.liftMap w - l.liftMap w' = n * (2 * π * Complex.I) by rw [hn]; ring, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h2
  have h3 : |(n : ℝ)| < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) Real.two_pi_pos.le
    linarith [Real.pi_gt_three]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hn, h4]; simp

/-- **The line near a real point is carried to the wall.** -/
theorem nwl {s : Side} {y₀ : ℝ} (hy : 0 < s.sign * y₀) {a : Passage} (ha : a.pos = G.wall s) : ∃ ρ δ, Nwl (l.chartAt (q i)) y₀ s a ρ δ := by
  obtain ⟨τ, τc, τm, τv⟩ := G.clock s
  have ss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hs : ∀ y ∈ Ioo (y₀ - |y₀|) (y₀ + |y₀|), 0 < s.sign * y := fun y hy' => by
    cases s <;> simp only [Side.sign] at hy ⊢
    · have : y₀ < 0 := by linarith
      rw [abs_of_neg this] at hy'; linarith [hy'.2]
    · have : 0 < y₀ := by linarith
      rw [abs_of_pos this] at hy'; linarith [hy'.1]
  refine ⟨fun y => τ (s.sign * y), |y₀|, abs_pos.2 fun h => by simp [h] at hy, τc.comp (by fun_prop) hs, fun x hx y hy' hxy => ?_, fun y hy' => ?_, ?_⟩
  · have h1 := hs x hx; have h2 := hs y hy'
    cases s <;> simp only [Side.sign] at h1 h2 ⊢
    · have := τm h2 h1 (show -1 * y < -1 * x by linarith); linarith
    · have := τm h1 h2 (show 1 * x < 1 * y by linarith); linarith
  · have h1 := τv _ (hs y hy')
    rw [← mul_assoc, ss, one_mul] at h1
    rw [show realPt y = pt ((y : ℝ) : ℂ) from rfl, G.at_cl (sgn_cl y), h1, G.exp_own, ha]
  · rintro _ ⟨w, hw, rfl⟩ y hy'
    exact G.wall_ne s hw (hs y hy')

/-- The ray and the other wall have no common part. -/
theorem no_run {s e : Side} (hne : e ≠ s) {r r' : ℝ} : ¬ Co (G.wall e) (G.ray s) r r' := fun h => by
  have h0 : G.wall e r = G.ray s r' := by obtain ⟨u, hu, σ, h0, hσ⟩ := h; rw [← hσ.pos r ⟨le_rfl, le_of_lt hu⟩, h0]
  cases s <;> cases e
  · exact hne rfl
  · exact (G.W.oR _ G.hz _ G.hu _ _ h0).out h
  · exact (G.W.oL _ G.hz _ G.hu _ _ h0).out h
  · exact hne rfl

end Pln
end IGBlueprint.Lib.N53_1Fin
