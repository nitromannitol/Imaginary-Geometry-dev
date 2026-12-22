import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.S42Continuation

/-!
# Node 42.1: the order of the real points along a curve

`Inc F`: along `F` on `[0,1]` the real points on each side of `0` move away from `0`, weakly. The
property does not depend on the clock (`inc_ofRaw`, `inc_of_ofRaw`), and for a curve that is simple
or a point it is `Outward.recordsOnly` (`rec_iff`). `join_const`: a constant piece at the end of a
curve is invisible.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.CurveRepMeasurable

local notation "I" => unitInterval

theorem abs_ray {s : Side} {x : ℝ} (h : x ∈ s.ray) : |x| = s.sign * x := by
  have h' : 0 < s.sign * x := h
  cases s with
  | left => simp only [Side.sign] at h' ⊢; rw [abs_of_neg (by linarith)]; ring
  | right => simp only [Side.sign] at h' ⊢; rw [abs_of_pos (by linarith)]; ring

theorem ray_ne {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa using (show 0 < s.sign * 0 from h))

theorem exists_side {x : ℝ} (h : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
  · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩

theorem side_unique {s s' : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ s'.ray) : s = s' := by
  have h1 : 0 < s.sign * x := h
  have h2 : 0 < s'.sign * x := h'
  cases s <;> cases s' <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)

/-- The real points of each side move away from `0`, weakly. -/
def Inc (F : ℝ → Sph) : Prop :=
  ∀ e : Side, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ x ∈ e.ray, ∀ y ∈ e.ray, F s = realPt x → F t = realPt y →
    |x| ≤ |y|

theorem simple_or {c : Curve} : (c.Nontrivial → c.Simple) ↔ (c.Simple ∨ c.trace = {c.start}) := by
  constructor
  · intro h
    by_cases hn : c.Nontrivial
    · exact Or.inl (h hn)
    · refine Or.inr ((Set.not_nontrivial_iff.1 hn).eq_singleton_of_mem ?_)
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro (h | h) hn
    · exact h
    · exact absurd hn (by rw [Curve.Nontrivial, h]; exact Set.not_nontrivial_singleton)

theorem rec_iff {c : Curve} (hs : c.Nontrivial → c.Simple) (h0 : c.start = pt 0) :
    Outward.recordsOnly c ↔ Inc c.run := by
  constructor
  · intro h e s hs t ht hst x hx y hy h1 h2
    rcases hst.eq_or_lt with rfl | hlt
    · rw [h1] at h2
      rw [realPt_inj h2]
    · exact (h e s hs t ht hlt x hx y hy h1 h2).le
  · intro h e s hs' t ht hst x hx y hy h1 h2
    refine lt_of_le_of_ne (h e s hs' t ht hst.le x hx y hy h1 h2) fun he => ?_
    have hxy : x = y := by
      rw [abs_ray hx, abs_ray hy] at he
      cases e <;> simp only [Side.sign] at he <;> linarith
    rcases simple_or.1 hs with h3 | h3
    · exact hst.ne (h3 hs' ht (by rw [h1, h2, hxy]))
    · have h4 : c.run s ∈ c.trace := ⟨s, hs', rfl⟩
      rw [h3, h0, h1, ← realPt_zero] at h4
      exact ray_ne hx (realPt_inj h4)

theorem trivial_of_clock {p : RawCurve} (h : ¬ 0 < Curve.clock p 1) (u : I) : p u = p 0 :=
  N6_2.const_of_clock_one (le_antisymm (not_lt.1 h) (N4_3Rep.clock_nonneg p 1)) u

theorem const_run (z : Sph) (t : ℝ) (ht : t ∈ I) : (Curve.const z).run t = z := by
  have h : (Curve.const z).run t ∈ (Curve.const z).trace := ⟨t, ht, rfl⟩
  rwa [DefectA06.trace_const] at h

theorem ofRaw_trivial {p : RawCurve} (h : ∀ u, p u = p 0) : Curve.ofRaw p = Curve.const (p 0) := by
  rw [CurveMeas.const_eq]
  congr 1
  ext u
  exact h u

theorem run_Phi' {p : RawCurve} (hL : 0 < Curve.clock p 1) (t : I) :
    (Curve.ofRaw p).run (N4_3Rep.Phi p t) = p t := by
  rw [N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hL]

theorem inc_ofRaw {p : RawCurve} {F : ℝ → Sph} (hF : ∀ u : I, p u = F u) (h : Inc F) :
    Inc (Curve.ofRaw p).run := by
  intro e s hs t ht hst x hx y hy h1 h2
  by_cases hL : 0 < Curve.clock p 1
  · obtain ⟨a, ha⟩ := N4_3Rep.Phi_surj p hL ⟨s, hs⟩
    obtain ⟨b, hb⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht⟩
    have e1 : (Curve.ofRaw p).run s = p a := by
      rw [show s = ((⟨s, hs⟩ : I) : ℝ) from rfl, ← ha, run_Phi' hL]
    have e2 : (Curve.ofRaw p).run t = p b := by
      rw [show t = ((⟨t, ht⟩ : I) : ℝ) from rfl, ← hb, run_Phi' hL]
    rcases le_total a b with hab | hab
    · exact h e a a.2 b b.2 hab x hx y hy (by rw [← hF, ← e1, h1]) (by rw [← hF, ← e2, h2])
    · have h3 : (⟨t, ht⟩ : I) ≤ ⟨s, hs⟩ := by rw [← ha, ← hb]; exact N4_3Rep.Phi_mono p hab
      have h4 : s = t := le_antisymm hst h3
      subst h4
      rw [h1] at h2
      rw [realPt_inj h2]
  · rw [ofRaw_trivial (trivial_of_clock hL), const_run _ _ hs] at h1
    rw [ofRaw_trivial (trivial_of_clock hL), const_run _ _ ht, h1] at h2
    rw [realPt_inj h2]

theorem inc_of_ofRaw {p : RawCurve} {F : ℝ → Sph} (hF : ∀ u : I, p u = F u)
    (h : Inc (Curve.ofRaw p).run) : Inc F := by
  intro e s hs t ht hst x hx y hy h1 h2
  rw [← hF ⟨s, hs⟩] at h1
  rw [← hF ⟨t, ht⟩] at h2
  by_cases hL : 0 < Curve.clock p 1
  · rw [← run_Phi' hL] at h1 h2
    exact h e _ (N4_3Rep.Phi p _).2 _ (N4_3Rep.Phi p _).2 (N4_3Rep.Phi_mono p hst) x hx y hy h1 h2
  · rw [trivial_of_clock hL] at h1 h2
    rw [h1] at h2
    rw [realPt_inj h2]

theorem ofFun_run (c : Curve) : Curve.ofFun c.run = c := by
  rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]

theorem finish_const (z : Sph) : (Curve.const z).finish = z := const_run z 1 ⟨zero_le_one, le_rfl⟩

theorem start_const (z : Sph) : (Curve.const z).start = z := const_run z 0 ⟨le_rfl, zero_le_one⟩

/-- A constant piece at the end is invisible. -/
theorem join_const (c : Curve) : c.join (Curve.const c.finish) = c := by
  have h1 : c.join (Curve.const c.finish) =
      Curve.ofFun (c.run ∘ fun t : ℝ => min 1 (2 * t)) := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [h, ite_true, Function.comp_apply]
      rw [min_eq_right (by linarith)]
    · simp only [h, ite_false, Function.comp_apply]
      rw [const_run _ _ ⟨by linarith, by linarith [u.2.2]⟩, min_eq_left (by linarith)]
      rfl
  rw [h1, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run c).continuousOn
    (fun u hu => ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩)
    (by fun_prop) (fun a _ b _ hab => min_le_min_left _ (by linarith)) (by simp) (by norm_num),
    ofFun_run]

theorem start_join {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  rw [WindSwap.join_eq h, N4_3Rep.start_ofRaw, pj_apply]
  simp [Curve.start]

theorem finish_join {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [WindSwap.join_eq h, N4_3Rep.finish_ofRaw, pj_apply]
  norm_num [Curve.finish]

theorem inc_join {a b : Curve} (h : a.finish = b.start) (ha : Inc a.run) (hb : Inc b.run)
    (hab : ∀ e : Side, ∀ x ∈ e.ray, ∀ y ∈ e.ray, realPt x ∈ a.trace → realPt y ∈ b.trace →
      |x| ≤ |y|) : Inc (a.join b).run := by
  rw [WindSwap.join_eq h]
  refine inc_ofRaw (F := fun u => if u ≤ 1 / 2 then a.run (2 * u) else b.run (2 * u - 1))
    (fun u => pj_apply h u) ?_
  intro e s hs t ht hst x hx y hy h1 h2
  by_cases hs2 : s ≤ 1 / 2 <;> by_cases ht2 : t ≤ 1 / 2 <;> simp only [hs2, ht2, ite_true, ite_false] at h1 h2
  · exact ha e (2 * s) ⟨by linarith [hs.1], by linarith⟩ (2 * t) ⟨by linarith [ht.1], by linarith⟩
      (by linarith) x hx y hy h1 h2
  · exact hab e x hx y hy (h1 ▸ ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩)
      (h2 ▸ ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩)
  · exact absurd (hst.trans ht2) hs2
  · exact hb e (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ (2 * t - 1)
      ⟨by linarith, by linarith [ht.2]⟩ (by linarith) x hx y hy h1 h2

/-- The image of a curve under a map that keeps the order of its real points. -/
theorem inc_map {c : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hc : c.trace ⊆ closure half) (h : Inc (f ∘ c.run)) : Inc (c.map f).run := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf]
  refine inc_ofRaw (fun u => ?_) h
  rw [N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
  rfl

end IGBlueprint.Lib.N42_1Fin
