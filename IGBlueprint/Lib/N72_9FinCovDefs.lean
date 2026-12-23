import IGBlueprint.Lib.N72_9Fin
import IGBlueprint.Lib.N72_2FinFpA

/-!
# Node 72.9, `CoverStep`: the two random parts, and the two sides of the circle

`SweepStep`: at the full fusion the path has visited the whole circle. `TouchStep`: before the full fusion the closure of the free domain meets the circle only in the closure of
the free arc. Both speak only of the radial path of `boundaryConeExample`; they do not depend on each other.
`Swept`: what is used of one path at its full fusion `T`. `touch_of`: at `T` the closure of the free domain meets the circle in at most one point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_gen w_tip w_compact w_dom w_zero w_open)
open IGBlueprint.ConeCollision (collisionTime)

/-- **Part 1 (random, open).** At the full fusion the path has visited every point of the circle (`K = 8`, total weight `0`). -/
def SweepStep : Prop := ∀ᵐ x ∂boundaryConeExample.markedLaw, ∀ y : ℝ, cis y ∈ x.1.trace (collisionTime boundaryConeExample x)

/-- **Part 2 (random, open).** Before the full fusion the free domain comes close to the circle only at the closed free arc: the dual curves of `K = 8` do not touch the circle. -/
def TouchStep : Prop := ∀ᵐ x ∂boundaryConeExample.markedLaw, ∀ t : ℝ≥0, (t : ℝ≥0∞) < boundaryConeExample.fusionTime x.1 →
  ∀ y : ℝ, cis y ∈ closure (x.1.dom t) → cis y ∈ closure ((x.1.inv t ∘ cis) '' x.1.spanAt boundaryConeExample.markedWord t)

/-- What is used of a path at its full fusion `T`. -/
structure Swept (r : Radial) (T : ℝ≥0) : Prop where
  whole : Whole r
  all : ∀ y : ℝ, cis y ∈ r.trace T
  touch : ∀ y y' : ℝ, cis y ∈ closure (r.dom T) → cis y' ∈ closure (r.dom T) → cis y = cis y'
  arg : ∀ t < T, ∃ ω : ℂ → ℝ, ContinuousOn ω (r.trace t) ∧ ∀ z ∈ r.trace t, ArgOf (ω z) z

/-! ### Two sides -/

/-- The side of `z` with respect to the line through `cis c` and `cis d`. -/
def sd (c d : ℝ) (z : ℂ) : ℝ := ((z - cis c) * conj (cis d - cis c)).im

theorem sd_cont (c d : ℝ) : Continuous (sd c d) := by unfold sd; fun_prop

theorem sd_cis (c d x : ℝ) : sd c d (cis x) = 4 * Real.sin ((x - c) / 2) * Real.sin ((d - c) / 2) * Real.sin ((x - d) / 2) := by
  have e : ∀ u : ℝ, cis u = ⟨Real.cos u, Real.sin u⟩ := fun u => Complex.ext (Complex.exp_ofReal_mul_I_re u) (Complex.exp_ofReal_mul_I_im u)
  unfold sd
  rw [e x, e c, e d]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  have h : ∀ u v : ℝ, Real.cos u - Real.cos v = -2 * Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) := Real.cos_sub_cos
  have h' : ∀ u v : ℝ, Real.sin u - Real.sin v = 2 * Real.sin ((u - v) / 2) * Real.cos ((u + v) / 2) := Real.sin_sub_sin
  rw [h, h, h', h']
  have k : Real.sin ((x - d) / 2) = Real.sin ((x + c) / 2) * Real.cos ((d + c) / 2) - Real.cos ((x + c) / 2) * Real.sin ((d + c) / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [k]; ring

/-- **A connected set of the circle which misses two points stays on one side of them, and so does its closure.** -/
theorem one_side {C : Set ℂ} (hC : IsPreconnected C) (hc : ∀ z ∈ C, ∃ x : ℝ, z = cis x) {a b c d : ℝ} (h1 : a < c) (h2 : c < b) (h3 : b < d) (h4 : d < a + 2 * π)
    (nc : cis c ∉ C) (nd : cis d ∉ C) (ha : cis a ∈ closure C) (hb : cis b ∈ closure C) : False := by
  have hp := Real.pi_pos
  have sdc : 0 < Real.sin ((d - c) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ne : ∀ z ∈ C, sd c d z ≠ 0 := by
    rintro z hz e
    obtain ⟨x, rfl⟩ := hc z hz
    rw [sd_cis] at e
    have per : ∀ u : ℝ, Real.sin ((x - u) / 2) = 0 → cis x = cis u := fun u hu => by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hu
      have : x = u + n * (2 * π) := by linarith
      rw [this]; unfold cis
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
    rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact nc (per c (by linarith) ▸ hz)
      · exact sdc.ne' e
    · exact nd (per d e ▸ hz)
  have pa : 0 < sd c d (cis a) := by
    rw [sd_cis]
    have s1 : Real.sin ((a - c) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have s2 : Real.sin ((a - d) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    nlinarith [mul_pos (mul_pos_of_neg_of_neg s1 s2) sdc]
  have pb : sd c d (cis b) < 0 := by
    rw [sd_cis]
    have s1 : 0 < Real.sin ((b - c) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : Real.sin ((b - d) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    nlinarith [mul_pos (mul_pos s1 sdc) (neg_pos.2 s2)]
  have cs := sd_cont c d
  obtain ⟨u, hu, huC⟩ := mem_closure_iff_nhds.1 ha _ (cs.continuousAt.eventually (lt_mem_nhds pa))
  obtain ⟨v, hv, hvC⟩ := mem_closure_iff_nhds.1 hb _ (cs.continuousAt.eventually (gt_mem_nhds pb))
  obtain ⟨w, hw, e⟩ := hC.intermediate_value hvC huC cs.continuousOn (show (0 : ℝ) ∈ Icc (sd c d v) (sd c d u) from ⟨le_of_lt hv, le_of_lt hu⟩)
  exact ne w hw e

/-- Every two different points of the circle, as angles in one turn. -/
theorem two_angles {y y' : ℝ} (h : cis y ≠ cis y') : ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧ cis a = cis y ∧ cis b = cis y' := by
  have h0 := toIcoMod_mem_Ico Real.two_pi_pos y y'
  have e : cis (toIcoMod Real.two_pi_pos y y') = cis y' := by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos y y', ?_⟩
    rw [toIcoMod]; push_cast; rw [zsmul_eq_mul]; ring
  refine ⟨y, toIcoMod Real.two_pi_pos y y', lt_of_le_of_ne h0.1 fun h1 => h ?_, h0.2, rfl, e⟩
  rw [← e, ← h1]

/-- **At the full fusion the free domain meets the circle in at most one point.** -/
theorem touch_of {r : Radial} (hr : Whole r) {T : ℝ≥0} {S : ℝ≥0 → Set ℝ} (hS : ∀ t < T, IsPreconnected (S t))
    (hf : ∀ t < T, ContinuousOn (r.inv t ∘ cis) (S t)) (hc : ∀ t < T, ∀ x ∈ S t, r.inv t (cis x) ∈ circle \ r.trace t)
    (all : ∀ y : ℝ, cis y ∈ r.trace T) (ht : ∀ t < T, ∀ y : ℝ, cis y ∈ closure (r.dom t) → cis y ∈ closure ((r.inv t ∘ cis) '' S t)) :
    ∀ y y' : ℝ, cis y ∈ closure (r.dom T) → cis y' ∈ closure (r.dom T) → cis y = cis y' := by
  intro y y' hy hy'
  by_contra hne
  obtain ⟨a, b, hab, hba, ea, eb⟩ := two_angles hne
  -- each open arc has a point which is visited before `T`
  have key : ∀ u v : ℝ, u < v → v < u + 2 * π → ∃ c ∈ Ioo u v, ∃ t < T, cis c ∈ r.trace t := fun u v huv hvu => by
    by_contra hn
    push Not at hn
    have h1 : ∀ c ∈ Ioo u v, cis c = r.tip T := fun c hc => by
      obtain ⟨s, hs, e⟩ := all c
      rcases hs.2.eq_or_lt with h | h
      · rw [← e, h]
      · exact absurd ⟨s, ⟨zero_le, le_rfl⟩, e⟩ (hn c hc s h)
    have m1 : (2 * u + v) / 3 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have m2 : (u + 2 * v) / 3 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have h2 := (h1 _ m1).trans (h1 _ m2).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : (2 * u + v) / 3 = (u + 2 * v) / 3 + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hp := Real.pi_pos
    have n1 : (n : ℝ) < 0 := by by_contra h; nlinarith [not_lt.1 h]
    have n2 : (-1 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h]
    have n1' : n < 0 := by exact_mod_cast n1
    have n2' : -1 < n := by exact_mod_cast n2
    omega
  obtain ⟨c, hc', t1, ht1, k1⟩ := key a b hab hba
  obtain ⟨d, hd, t2, ht2, k2⟩ := key b (a + 2 * π) hba (by linarith)
  set t := max t1 t2 with ht'
  have htT : t < T := max_lt ht1 ht2
  have mono : ∀ {v w : ℝ≥0}, v ≤ w → r.trace v ⊆ r.trace w := fun h => image_mono (Icc_subset_Icc_right h)
  have hdom : closure (r.dom T) ⊆ closure (r.dom t) := by
    refine closure_mono ?_
    rw [w_dom hr, w_dom hr]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (mono htT.le))
  refine one_side ((hS t htT).image _ (hf t htT)) ?_ hc'.1 hc'.2 hd.1 hd.2 ?_ ?_ (ht t htT a (hdom (ea ▸ hy))) (ht t htT b (hdom (eb ▸ hy')))
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖r.inv t (cis x)‖ = 1 := by simpa [circle] using (hc t htT x hx).1
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
    exact ⟨θ, hθ.symm⟩
  · rintro ⟨x, hx, e⟩
    exact (hc t htT x hx).2 (by rw [show r.inv t (cis x) = cis c from e]; exact mono (le_max_left _ _) k1)
  · rintro ⟨x, hx, e⟩
    exact (hc t htT x hx).2 (by rw [show r.inv t (cis x) = cis d from e]; exact mono (le_max_right _ _) k2)

end IGBlueprint.Lib.N72_9FinCov
