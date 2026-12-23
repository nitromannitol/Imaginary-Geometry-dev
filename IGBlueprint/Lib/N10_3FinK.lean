import IGBlueprint.Lib.N10_3FinUni
import IGBlueprint.Lib.N15_1Back

/-!
# Node 10.3: compact sets of simple chords

`Loop η`: curves with a representative that comes back to a point after an excursion of size `η`. A simple
curve is not in the closure of `Loop η` (`not_closure`), and a curve that is in no `Loop η` is simple
(`simple_of_loops`). `clause_one`: the first clause of node 10.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_mono eq_of_clock_eq clock_nonneg clock_mono clock_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- Curves with a representative that comes back to a point after an excursion of size `η`. -/
def Loop (η : ℝ) : Set Curve :=
  {c | ∃ f : RawCurve, Curve.ofRaw f = c ∧ ∃ s u v t : I, (s ≤ u ∧ u ≤ t) ∧ (s ≤ v ∧ v ≤ t) ∧
    f s = f t ∧ η ≤ dist (f u) (f v)}

theorem not_closure {c : Curve} (hs : c.Simple) (h0 : c.start ≠ c.finish) {η : ℝ} (hη : 0 < η) :
    c ∉ closure (Loop η) := by
  intro hc
  have h1 : ∀ n : ℕ, ∃ s u v t : I, (s ≤ u ∧ u ≤ t) ∧ (s ≤ v ∧ v ≤ t) ∧
      dist (c.rep s) (c.rep t) ≤ 2 * (1 / ((n : ℝ) + 1)) ∧
      η ≤ dist (c.rep u) (c.rep v) + 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨b, ⟨f, hf, s, u, v, t, h1, h2, h3, h4⟩, hb⟩ := Metric.mem_closure_iff.1 hc (1 / ((n : ℝ) + 1))
      (by positivity)
    obtain ⟨g, hg, hfg⟩ := CurveBorel.exists_close f c (1 / ((n : ℝ) + 1)) (by rw [hf, dist_comm]; exact hb)
    have hL : 0 < Curve.clock g 1 := by
      refine lt_of_le_of_ne (clock_nonneg g 1) fun h => h0 ?_
      have h5 := eq_of_clock_eq g (a := 0) (b := 1) zero_le_one (by rw [clock_zero]; exact h)
      rw [← hg, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, h5]
    have hr : ∀ x : I, c.rep (Phi g x) = g x := fun x => by
      have := N15_1.run_ofRaw_Phi hL x
      rwa [hg, N17_2Chart.run_coe] at this
    have hd : ∀ x : I, dist (f x) (c.rep (Phi g x)) ≤ 1 / ((n : ℝ) + 1) := fun x => by
      rw [hr]; exact (CurveBorel.dist_le_sdist _ _).trans (hfg x).le
    have hm := Phi_mono g
    refine ⟨Phi g s, Phi g u, Phi g v, Phi g t, ⟨hm h1.1, hm h1.2⟩, ⟨hm h2.1, hm h2.2⟩, ?_, ?_⟩
    · have a1 := dist_triangle_left (c.rep (Phi g s)) (c.rep (Phi g t)) (f s)
      have a2 := hd s
      have a3 := hd t
      rw [← h3] at a3
      linarith
    · have a1 := dist_triangle4 (f u) (c.rep (Phi g u)) (c.rep (Phi g v)) (f v)
      have a2 := hd u
      have a3 := hd v
      rw [dist_comm] at a3
      linarith
  choose s u v t h2 h3 h4 h5 using h1
  obtain ⟨⟨a, b, a', b'⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun n => (s n, u n, v n, t n)
  have l1 : Tendsto (fun n => s (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun n => u (φ n)) atTop (𝓝 b) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have l3 : Tendsto (fun n => v (φ n)) atTop (𝓝 a') :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have l4 : Tendsto (fun n => t (φ n)) atTop (𝓝 b') :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hz : Tendsto (fun n => 2 * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using this.const_mul 2
  have hcr : ∀ {x : ℕ → I} {p : I}, Tendsto x atTop (𝓝 p) → Tendsto (fun n => c.rep (x n)) atTop (𝓝 (c.rep p)) :=
    fun h => (c.rep.continuous.tendsto _).comp h
  have m1 : c.rep a = c.rep b' := by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto' ((hcr l1).dist (hcr l4)) hz fun n => h4 _)
  have m2 : η ≤ dist (c.rep b) (c.rep a') := by
    have := ((hcr l2).dist (hcr l3)).add hz
    rw [add_zero] at this
    exact ge_of_tendsto' this fun n => h5 _
  have o1 : a ≤ b := le_of_tendsto_of_tendsto' l1 l2 fun n => (h2 _).1
  have o2 : b ≤ b' := le_of_tendsto_of_tendsto' l2 l4 fun n => (h2 _).2
  have o3 : a ≤ a' := le_of_tendsto_of_tendsto' l1 l3 fun n => (h3 _).1
  have o4 : a' ≤ b' := le_of_tendsto_of_tendsto' l3 l4 fun n => (h3 _).2
  have e : a = b' := by
    refine Subtype.ext (hs a.2 b'.2 ?_)
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact m1
  subst e
  have e1 : b = a := le_antisymm o2 o1
  have e2 : a' = a := le_antisymm o4 o3
  rw [e1, e2, dist_self] at m2
  linarith

/-- The clock does not move on a constant stretch. -/
theorem clock_const (p : RawCurve) {s t : I} (hst : s ≤ t) (h : ∀ u : I, s ≤ u → u ≤ t → p u = p s) :
    Curve.clock p t = Curve.clock p s := by
  refine CurveRepMeasurable.clock_eq_of_tv fun n => ?_
  show sSup (N4_3Rep.tvSet p t _) = sSup (N4_3Rep.tvSet p s _)
  congr 1
  ext r
  constructor
  · rintro ⟨m, u, hu, h0, hm, rfl⟩
    refine ⟨m, fun i => min (u i) s, fun i j hij => min_le_min_right _ (hu hij), ?_, ?_, ?_⟩
    · simp only [h0]; exact min_eq_left zero_le
    · simp only [hm]; exact min_eq_right hst
    · refine Finset.sum_congr rfl fun i hi => ?_
      have key : ∀ j ≤ m, p (min (u j) s) = p (u j) := fun j hj => by
        rcases le_total (u j) s with h1 | h1
        · rw [min_eq_left h1]
        · rw [min_eq_right h1]
          exact (h _ h1 (by rw [← hm]; exact hu hj)).symm
      have hi' := Finset.mem_range.1 hi
      rw [key i hi'.le, key (i + 1) hi']
  · rintro ⟨m, u, hu, h0, hm, rfl⟩
    refine ⟨m + 1, fun i => if i ≤ m then u i else t, fun i j hij => ?_, by simp [h0], by simp, ?_⟩
    · dsimp only
      split_ifs with h1 h2 h2
      · exact hu hij
      · exact (hu h1).trans (by rw [hm]; exact hst)
      · omega
      · exact le_rfl
    · rw [Finset.sum_range_succ]
      have e1 : max (sdist (p (if m ≤ m then u m else t)) (p (if m + 1 ≤ m then u (m + 1) else t)) -
          N4_3Rep.dn n) 0 = 0 := by
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), hm, h t hst le_rfl]
        refine max_eq_right ?_
        rw [CurveBorel.sdist_self]
        linarith [N4_3Rep.dn_pos n]
      rw [e1, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only
      rw [ite_eq_left hi'.le, ite_eq_left (show i + 1 ≤ m from hi')]

theorem simple_of_loops {c : Curve} (h0 : c.start ≠ c.finish)
    (H : ∀ m : ℕ, c ∉ Loop (1 / ((m : ℝ) + 1))) : c.Simple := by
  have hspec : ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hrun : ∀ x : I, c.run x = c.rep x := fun x => N17_2Chart.run_coe c x
  have hL : Curve.clock c.rep 1 ≠ 0 := fun h => h0 (by
    have h5 := eq_of_clock_eq c.rep (a := 0) (b := 1) zero_le_one (by rw [clock_zero]; exact h.symm)
    have e0 : c.start = c.rep 0 := hrun 0
    have e1 : c.finish = c.rep 1 := hrun 1
    rw [e0, e1, h5])
  have key : ∀ s t : I, s ≤ t → c.rep s = c.rep t → s = t := fun s t hst he => by
    have h1 : ∀ u : I, s ≤ u → u ≤ t → c.rep u = c.rep s := fun u hu hu' => by
      refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      rw [zero_add]
      by_contra hn
      exact H m ⟨c.rep, N17_2Chart.ofRaw_rep c, s, u, s, t, ⟨hu, hu'⟩, ⟨le_rfl, hst⟩, he,
        hm.le.trans (not_lt.1 hn)⟩
    have h2 := clock_const c.rep hst h1
    rw [hspec t, hspec s] at h2
    exact Subtype.ext (mul_right_cancel₀ hL h2).symm
  intro s hs t ht he
  have he' : c.rep ⟨s, hs⟩ = c.rep ⟨t, ht⟩ := by rw [← hrun, ← hrun]; exact he
  rcases le_total (⟨s, hs⟩ : I) ⟨t, ht⟩ with h | h
  · exact congrArg Subtype.val (key _ _ h he')
  · exact (congrArg Subtype.val (key _ _ h he'.symm)).symm

end IGBlueprint.Lib.N10_3Fin
