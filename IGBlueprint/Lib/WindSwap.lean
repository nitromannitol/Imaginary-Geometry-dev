import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.S31Winding

/-!
# Winding of a loop: invariance under matching, and swapping the halves of a join

The winding `Curve.winds` reads the constant-speed representative of a curve. Here:

* `RW f w n`: the winding of a map `f` of the unit interval, with a lift of the argument on the
  unit interval; `winds_iff`: `c.winds w n ↔ RW c.rep w n`;
* `rw_comp`: invariance under order isomorphisms of the unit interval;
* `rw_of_close`: invariance under small uniform perturbations of a closed loop;
* `rw_of_matchCost`: invariance between raw curves at matching cost zero;
* `winds_join_swap`: if `a.finish = b.start` and `b.finish = a.start`, the loops `a.join b` and
  `b.join a` wind equally about every point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.WindSwap

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- The winding of a map of the unit interval about `w`. -/
def RW (f : unitInterval → Sph) (w : ℂ) (n : ℤ) : Prop :=
  f 0 = f 1 ∧ (∀ u, f u ≠ pole) ∧ ∃ a : unitInterval → ℝ, Continuous a ∧
    (∀ u, ArgOf (a u) (value (f u) - w)) ∧ a 1 - a 0 = n * fullTurn

theorem continuousAt_value {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨y, rfl⟩ : ∃ y : ℂ, x = pt y := by
    rcases x with _ | y
    · exact absurd rfl hx
    · exact ⟨y, rfl⟩
  exact N1_1.continuousAt_value y

theorem continuous_value_comp {f : unitInterval → Sph} (hf : Continuous f) (h : ∀ u, f u ≠ pole) :
    Continuous fun u => value (f u) :=
  continuous_iff_continuousAt.2 fun u => (continuousAt_value (h u)).comp hf.continuousAt

theorem winds_iff (c : Curve) (w : ℂ) (n : ℤ) : c.winds w n ↔ RW c.rep w n := by
  have hr : ∀ u : unitInterval, c.run u = c.rep u := N1_2.run_eq_rep c
  constructor
  · rintro ⟨h01, hpole, a, ha, hA, he⟩
    refine ⟨?_, fun u hu => hpole ⟨u, u.2, by rw [hr u]; exact hu⟩, fun u => a u,
      ha.restrict, fun u => ?_, he⟩
    · have h0 := hr 0; have h1 := hr 1
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
      rw [← h0, ← h1]; exact h01
    · rw [← hr u]; exact hA u u.2
  · rintro ⟨h01, hpole, a, ha, hA, he⟩
    refine ⟨?_, ?_, fun t => a (projIcc 0 1 zero_le_one t),
      (ha.comp continuous_projIcc).continuousOn, fun t ht => ?_, ?_⟩
    · have h0 := hr 0; have h1 := hr 1
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
      show c.run 0 = c.run 1
      rw [h0, h1]; exact h01
    · rintro ⟨t, ht, hpt⟩
      exact hpole ⟨t, ht⟩ (by rw [← hr ⟨t, ht⟩]; exact hpt)
    · have hp : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem _ ht
      show ArgOf (a (projIcc 0 1 zero_le_one t)) _
      rw [hp]
      have := hA ⟨t, ht⟩
      rw [← hr ⟨t, ht⟩] at this
      exact this
    · show a (projIcc 0 1 zero_le_one 1) - a (projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_right, projIcc_left]
      exact he

/-- Reparametrizing by an order isomorphism of the unit interval keeps the winding. -/
theorem rw_comp {f : unitInterval → Sph} {w : ℂ} {n : ℤ} (hf : RW f w n)
    (e : unitInterval ≃o unitInterval) : RW (f ∘ e) w n := by
  obtain ⟨h01, hpole, a, ha, hA, he⟩ := hf
  refine ⟨?_, fun u => hpole _, a ∘ e, ha.comp e.continuous, fun u => hA _, ?_⟩
  · simp only [Function.comp_apply, N1_2.orderIso_zero, N1_2.orderIso_one]; exact h01
  · simp only [Function.comp_apply, N1_2.orderIso_zero, N1_2.orderIso_one]; exact he

/-- Two continuous lifts of the argument of the same function have the same increment. -/
theorem lift_incr_eq {ζ : unitInterval → ℂ} {a b : unitInterval → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hA : ∀ t, ArgOf (a t) (ζ t)) (hB : ∀ t, ArgOf (b t) (ζ t)) :
    a 1 - a 0 = b 1 - b 0 := by
  have hint : ∀ t, ∃ n : ℤ, (a t - b t) / (2 * π) = n := by
    intro t
    obtain ⟨h0, h1⟩ := hA t
    obtain ⟨-, h2⟩ := hB t
    have hn : (‖ζ t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    have hc : Complex.exp ((a t : ℂ) * Complex.I) = Complex.exp ((b t : ℂ) * Complex.I) :=
      mul_left_cancel₀ hn (h1.symm.trans h2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    have him := congrArg Complex.im hn
    simp at him
    exact ⟨n, by rw [him]; field_simp; ring⟩
  set u : unitInterval → ℝ := fun t => (a t - b t) / (2 * π)
  have hc : Continuous u := (ha.sub hb).div_const _
  -- an integer-valued continuous function on the (connected) unit interval is constant
  have hconst : u 0 = u 1 := by
    by_contra hne
    obtain ⟨n0, hn0⟩ := hint 0
    obtain ⟨n1, hn1⟩ := hint 1
    have hn : n0 ≠ n1 := fun h => hne (by simp only [u] at hn0 hn1 ⊢; rw [hn0, hn1, h])
    have hu0 : u 0 = n0 := hn0
    have hu1 : u 1 = n1 := hn1
    have hval : ∃ t, ∃ l0 : ℤ, u t = l0 + 1 / 2 := by
      have hpre := (isPreconnected_univ (α := unitInterval)).intermediate_value
        (mem_univ 0) (mem_univ 1) hc.continuousOn
      have hpre' := (isPreconnected_univ (α := unitInterval)).intermediate_value
        (mem_univ 1) (mem_univ 0) hc.continuousOn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have h1 : ((n0 : ℝ) + 1) ≤ n1 := by exact_mod_cast hlt
        obtain ⟨t, -, ht⟩ := hpre (show (n0 : ℝ) + 1 / 2 ∈ Icc (u 0) (u 1) from
          ⟨by rw [hu0]; linarith, by rw [hu1]; linarith⟩)
        exact ⟨t, n0, ht⟩
      · have h1 : ((n1 : ℝ) + 1) ≤ n0 := by exact_mod_cast hgt
        obtain ⟨t, -, ht⟩ := hpre' (show (n1 : ℝ) + 1 / 2 ∈ Icc (u 1) (u 0) from
          ⟨by rw [hu1]; linarith, by rw [hu0]; linarith⟩)
        exact ⟨t, n1, ht⟩
    obtain ⟨t, l0, ht⟩ := hval
    obtain ⟨l, hl⟩ := hint t
    have hl' : u t = l := hl
    rw [hl'] at ht
    have h2 : ((2 * l : ℤ) : ℝ) = ((2 * l0 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective (α := ℝ) h2
    omega
  have hpi : (2 * π) ≠ 0 := by positivity
  simp only [u] at hconst
  field_simp at hconst
  linarith

/-- **A small uniform perturbation of a closed loop keeps its winding.** -/
theorem rw_of_close {p : unitInterval → Sph} (hpc : Continuous p) {w : ℂ} {n : ℤ}
    (hp : RW p w n) : ∃ δ > 0, ∀ q : unitInterval → Sph, Continuous q → q 0 = q 1 →
      (∀ u, dist (p u) (q u) < δ) → RW q w n := by
  obtain ⟨h01, hpole, a, ha, hA, he⟩ := hp
  set K := range p
  have hK : IsCompact K := isCompact_range hpc
  have hKne : K.Nonempty := ⟨p 0, 0, rfl⟩
  have hd0 : 0 < Metric.infDist pole K :=
    (hK.isClosed.notMem_iff_infDist_pos hKne).1 fun ⟨u, hu⟩ => hpole u hu
  have hvp := continuous_value_comp hpc hpole
  have hne : ∀ u, value (p u) - w ≠ 0 := fun u => (hA u).1
  obtain ⟨u₀, -, hmin⟩ := (isCompact_univ (X := unitInterval)).exists_isMinOn univ_nonempty
    (hvp.sub continuous_const).norm.continuousOn
  set m := ‖value (p u₀) - w‖
  have hm : 0 < m := norm_pos_iff.2 (hne u₀)
  have hmle : ∀ u, m ≤ ‖value (p u) - w‖ := fun u => hmin (mem_univ u)
  have hU := hK.uniformContinuousAt_of_continuousAt value
    (fun x ⟨u, hu⟩ => continuousAt_value (hu ▸ hpole u)) (Metric.dist_mem_uniformity hm)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨min ε (Metric.infDist pole K), lt_min hε hd0, fun q hqc hq01 hclose => ?_⟩
  have hqpole : ∀ u, q u ≠ pole := by
    intro u hu
    have h1 := hclose u
    rw [hu] at h1
    have h2 : Metric.infDist pole K ≤ dist pole (p u) := Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
    rw [dist_comm] at h2
    linarith [min_le_right ε (Metric.infDist pole K)]
  have hqv : ∀ u, ‖value (q u) - value (p u)‖ < m := by
    intro u
    have h : dist (value (p u)) (value (q u)) < m :=
      hεU (lt_of_lt_of_le (hclose u) (min_le_left _ _)) ⟨u, rfl⟩
    rw [dist_comm, dist_eq_norm] at h
    exact h
  have hvq := continuous_value_comp hqc hqpole
  set ρ : unitInterval → ℂ := fun u => (value (q u) - w) / (value (p u) - w)
  have hρ : ∀ u, 0 < (ρ u).re := by
    intro u
    have h1 : ρ u = 1 + (value (q u) - value (p u)) / (value (p u) - w) := by
      simp only [ρ]; field_simp [hne u]; ring
    rw [h1, Complex.add_re, Complex.one_re]
    have h2 : ‖(value (q u) - value (p u)) / (value (p u) - w)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hne u))]
      linarith [hqv u, hmle u]
    have := Complex.abs_re_le_norm ((value (q u) - value (p u)) / (value (p u) - w))
    linarith [neg_abs_le ((value (q u) - value (p u)) / (value (p u) - w)).re]
  have hρc : Continuous ρ := (hvq.sub continuous_const).div (hvp.sub continuous_const) hne
  set b : unitInterval → ℝ := fun u => a u + Complex.arg (ρ u)
  have hb : Continuous b := ha.add (continuous_iff_continuousAt.2 fun u =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hρ u)))).comp hρc.continuousAt)
  refine ⟨hq01, hqpole, b, hb, fun u => ?_, ?_⟩
  · have hρ0 : ρ u ≠ 0 := fun h => by have := hρ u; rw [h, Complex.zero_re] at this; linarith
    have hq : value (q u) - w = ρ u * (value (p u) - w) := by
      simp only [ρ]; field_simp [hne u]
    refine ⟨by rw [hq]; exact mul_ne_zero hρ0 (hne u), ?_⟩
    have e1 := Complex.norm_mul_exp_arg_mul_I (ρ u)
    have e2 := (hA u).2
    rw [hq]
    calc ρ u * (value (p u) - w) = ((‖ρ u‖ : ℝ) * Complex.exp ((Complex.arg (ρ u) : ℂ) * Complex.I)) *
          ((‖value (p u) - w‖ : ℝ) * cis (a u)) := by rw [e1, ← e2]
      _ = _ := by
        simp only [b, cis, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
  · have h1 : ρ 1 = ρ 0 := by simp only [ρ]; rw [h01, hq01]
    simp only [b, h1]
    linarith

/-- **Raw curves at matching cost zero wind equally.** -/
theorem rw_of_matchCost {p q : RawCurve} (h : matchCost p q = 0) {w : ℂ} {n : ℤ}
    (hp : RW p w n) : RW q w n := by
  obtain ⟨δ, hδ, hcl⟩ := rw_of_close p.continuous hp
  have hp0 : p 0 = q 0 := N1_2.eq_at_of_match h 0 N1_2.orderIso_zero
  have hp1 : p 1 = q 1 := N1_2.eq_at_of_match h 1 N1_2.orderIso_one
  have hq01 : q 0 = q 1 := by rw [← hp0, ← hp1]; exact hp.1
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost p q < δ by rw [h]; exact hδ)
  have hqe : RW (q ∘ e) w n := hcl (q ∘ e) (q.continuous.comp e.continuous)
    (by simp only [Function.comp_apply, N1_2.orderIso_zero, N1_2.orderIso_one]; exact hq01)
    (fun u => (CurveBorel.dist_le_sdist _ _).trans_lt
      ((CurveBorel.le_mc p q e u).trans_lt he))
  have := rw_comp hqe e.symm
  have e2 : (q ∘ e) ∘ e.symm = q := funext fun u => by simp
  rwa [e2] at this

theorem argOf_add_turn {x : ℝ} {ζ : ℂ} (h : ArgOf x ζ) (n : ℤ) : ArgOf (x + n * fullTurn) ζ := by
  refine ⟨h.1, ?_⟩
  have e : cis (x + n * fullTurn) = cis x := by
    unfold cis fullTurn
    have : ((x + n * (2 * π) : ℝ) : ℂ) * Complex.I =
        (x : ℂ) * Complex.I + (n : ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]; exact h.2

/-- The join of two curves, as a map of the real line. -/
def gj (a b : Curve) (t : ℝ) : Sph := if t ≤ 1 / 2 then a.run (2 * t) else b.run (2 * t - 1)

theorem continuous_gj {a b : Curve} (hab : a.finish = b.start) : Continuous (gj a b) := by
  refine Continuous.if_le ((N17_2Window.continuous_run a).comp (continuous_const.mul continuous_id))
    ((N17_2Window.continuous_run b).comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_id continuous_const fun t ht => ?_
  have ht' : t = 1 / 2 := ht
  show a.run (2 * t) = b.run (2 * t - 1)
  rw [ht']
  norm_num
  exact hab

/-- The join as a raw curve. -/
def pj {a b : Curve} (hab : a.finish = b.start) : RawCurve :=
  ⟨fun u => gj a b u, (continuous_gj hab).comp continuous_subtype_val⟩

theorem join_eq {a b : Curve} (hab : a.finish = b.start) : a.join b = Curve.ofRaw (pj hab) := by
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u, p u = gj a b u) = _
  congr 1
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = gj a b u)
    ⟨pj hab, fun u => rfl⟩
  exact ContinuousMap.ext fun u => hs u

theorem winds_iff_pj {a b : Curve} (hab : a.finish = b.start) (w : ℂ) (n : ℤ) :
    (a.join b).winds w n ↔ RW (pj hab) w n := by
  rw [winds_iff, join_eq hab]
  have h := N17_2Rev.matchCost_rep_ofRaw (pj hab)
  exact ⟨rw_of_matchCost h, rw_of_matchCost (by rw [matchCost_comm]; exact h)⟩

/-- Rotating a closed join by half a turn keeps its winding. -/
theorem rw_pj_swap {a b : Curve} (hab : a.finish = b.start) (hba : b.finish = a.start) {w : ℂ}
    {n : ℤ} (h : RW (pj hab) w n) : RW (pj hba) w n := by
  obtain ⟨h01, hpole, α, hα, hA, he⟩ := h
  set P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  -- the two maps agree after the shift by one half
  have hlow : ∀ u : unitInterval, (u : ℝ) ≤ 1 / 2 → gj b a u = gj a b (P (u + 1 / 2)) := by
    intro u hu
    have hm : (u : ℝ) + 1 / 2 ∈ unitInterval := ⟨by linarith [u.2.1], by linarith⟩
    rw [show ((P ((u : ℝ) + 1 / 2) : unitInterval) : ℝ) = u + 1 / 2 by
      simp only [P, projIcc_of_mem _ hm]]
    unfold gj
    rw [if_pos hu]
    by_cases h0 : (u : ℝ) = 0
    · rw [h0]; norm_num; exact hab.symm
    · rw [if_neg (fun h => h0 (le_antisymm (by linarith) u.2.1))]
      congr 1; ring
  have hhigh : ∀ u : unitInterval, ¬(u : ℝ) ≤ 1 / 2 → gj b a u = gj a b (P (u - 1 / 2)) := by
    intro u hu
    push_neg at hu
    have hm : (u : ℝ) - 1 / 2 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
    rw [show ((P ((u : ℝ) - 1 / 2) : unitInterval) : ℝ) = u - 1 / 2 by
      simp only [P, projIcc_of_mem _ hm]]
    unfold gj
    rw [if_neg (not_le.2 hu), if_pos (by linarith [u.2.2])]
    congr 1; ring
  have hP1 : P 1 = 1 := Subtype.ext (by simp [P, projIcc_of_mem _ unitInterval.one_mem])
  have hP0 : P 0 = 0 := Subtype.ext (by simp [P, projIcc_of_mem _ unitInterval.zero_mem])
  set β : unitInterval → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then α (P (u + 1 / 2))
    else α (P (u - 1 / 2)) + (α 1 - α 0)
  have hβ : Continuous β := by
    refine Continuous.if_le (hα.comp (continuous_projIcc.comp
      (continuous_subtype_val.add continuous_const)))
      ((hα.comp (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const))).add
        continuous_const) continuous_subtype_val continuous_const fun u hu => ?_
    have hu' : (u : ℝ) = 1 / 2 := hu
    show α (P (u + 1 / 2)) = α (P (u - 1 / 2)) + (α 1 - α 0)
    rw [hu']
    norm_num
    rw [hP1, hP0]
    ring
  refine ⟨?_, fun u => ?_, β, hβ, fun u => ?_, ?_⟩
  · show gj b a (0 : unitInterval) = gj b a (1 : unitInterval)
    unfold gj
    norm_num
    exact hab.symm
  · by_cases hu : (u : ℝ) ≤ 1 / 2
    · show gj b a u ≠ pole
      rw [hlow u hu]; exact hpole _
    · show gj b a u ≠ pole
      rw [hhigh u hu]; exact hpole _
  · by_cases hu : (u : ℝ) ≤ 1 / 2
    · show ArgOf (if (u : ℝ) ≤ 1 / 2 then _ else _) (value (gj b a u) - w)
      rw [if_pos hu, hlow u hu]
      exact hA _
    · show ArgOf (if (u : ℝ) ≤ 1 / 2 then _ else _) (value (gj b a u) - w)
      rw [if_neg hu, hhigh u hu, he]
      exact argOf_add_turn (hA _) n
  · show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) -
      (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    norm_num
    exact he

/-- **Swapping the two halves of a closed join keeps the winding.** -/
theorem winds_join_swap {a b : Curve} (hab : a.finish = b.start) (hba : b.finish = a.start)
    {w : ℂ} {n : ℤ} (h : (a.join b).winds w n) : (b.join a).winds w n :=
  (winds_iff_pj hba w n).2 (rw_pj_swap hab hba ((winds_iff_pj hab w n).1 h))

end IGBlueprint.Lib.WindSwap
