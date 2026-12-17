import IGBlueprint.Lib.CurveMeasBase

/-!
# The turning of an arc about a point

`Turns f w x`: the map `f` of the unit interval avoids the pole and `w`, and a continuous argument
lift of `value ∘ f - w` increases by `x`. For curves, `CTurns c w x := Turns c.rep w x`.

* invariance under order isomorphisms, small perturbations with the same ends, and matching cost
  zero (`turns_of_matchCost`); so `CTurns (ofRaw p) ↔ Turns p`;
* additivity under joins (`cturns_join`), parts from a lift of the run (`cturns_part`),
  reversal (`cturns_rev`);
* a closed curve turning by `n` full turns winds `n` times (`winds_of_cturns`, stated with the
  body `WindsP` of `Curve.winds`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.ArcTurn

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.WindSwap IGBlueprint.Lib.CurveMeas

attribute [local instance] CurveBorel.sphMetric

/-- The argument of `value ∘ f - w` turns by `x` along `f`. -/
def Turns (f : unitInterval → Sph) (w : ℂ) (x : ℝ) : Prop :=
  (∀ u, f u ≠ pole) ∧ ∃ a : unitInterval → ℝ, Continuous a ∧
    (∀ u, ArgOf (a u) (value (f u) - w)) ∧ a 1 - a 0 = x

theorem argOf_sub {x y : ℝ} {ζ : ℂ} (hx : ArgOf x ζ) (hy : ArgOf y ζ) :
    ∃ n : ℤ, x - y = n * fullTurn := by
  have hn : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have hc : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) :=
    mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have him := congrArg Complex.im hn
  simp at him
  exact ⟨n, by unfold fullTurn; rw [him]; ring⟩

theorem turns_comp {f : unitInterval → Sph} {w : ℂ} {x : ℝ} (hf : Turns f w x)
    (e : unitInterval ≃o unitInterval) : Turns (f ∘ e) w x := by
  obtain ⟨hpole, a, ha, hA, he⟩ := hf
  refine ⟨fun u => hpole _, a ∘ e, ha.comp e.continuous, fun u => hA _, ?_⟩
  simp only [Function.comp_apply, N1_2.orderIso_zero, N1_2.orderIso_one]; exact he

/-- **A small perturbation with the same ends keeps the turning.** -/
theorem turns_of_close {p : unitInterval → Sph} (hpc : Continuous p) {w : ℂ} {x : ℝ}
    (hp : Turns p w x) : ∃ δ > 0, ∀ q : unitInterval → Sph, Continuous q → q 0 = p 0 →
      q 1 = p 1 → (∀ u, dist (p u) (q u) < δ) → Turns q w x := by
  obtain ⟨hpole, a, ha, hA, he⟩ := hp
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
  refine ⟨min ε (Metric.infDist pole K), lt_min hε hd0, fun q hqc hq0 hq1 hclose => ?_⟩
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
  refine ⟨hqpole, b, hb, fun u => ?_, ?_⟩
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
  · have h0 : ρ 0 = 1 := by simp only [ρ]; rw [hq0]; exact div_self (hne 0)
    have h1 : ρ 1 = 1 := by simp only [ρ]; rw [hq1]; exact div_self (hne 1)
    simp only [b, h0, h1, Complex.arg_one]
    linarith

/-- **Raw curves at matching cost zero turn equally.** -/
theorem turns_of_matchCost {p q : RawCurve} (h : matchCost p q = 0) {w : ℂ} {x : ℝ}
    (hp : Turns p w x) : Turns q w x := by
  obtain ⟨δ, hδ, hcl⟩ := turns_of_close p.continuous hp
  have hp0 : p 0 = q 0 := N1_2.eq_at_of_match h 0 N1_2.orderIso_zero
  have hp1 : p 1 = q 1 := N1_2.eq_at_of_match h 1 N1_2.orderIso_one
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost p q < δ by rw [h]; exact hδ)
  have hqe : Turns (q ∘ e) w x := hcl (q ∘ e) (q.continuous.comp e.continuous)
    (by simp only [Function.comp_apply, N1_2.orderIso_zero]; exact hp0.symm)
    (by simp only [Function.comp_apply, N1_2.orderIso_one]; exact hp1.symm)
    (fun u => (CurveBorel.dist_le_sdist _ _).trans_lt
      ((CurveBorel.le_mc p q e u).trans_lt he))
  have := turns_comp hqe e.symm
  have e2 : (q ∘ e) ∘ e.symm = q := funext fun u => by simp
  rwa [e2] at this

/-- The turning of a curve, read on its constant-speed representative. -/
def CTurns (c : Curve) (w : ℂ) (x : ℝ) : Prop := Turns c.rep w x

theorem cturns_ofRaw (p : RawCurve) (w : ℂ) (x : ℝ) : CTurns (Curve.ofRaw p) w x ↔ Turns p w x := by
  have h := N17_2Rev.matchCost_rep_ofRaw p
  exact ⟨turns_of_matchCost h, turns_of_matchCost (by rw [matchCost_comm]; exact h)⟩

theorem winds_of_cturns {c : Curve} {w : ℂ} {n : ℤ} (hc : c.start = c.finish)
    (h : CTurns c w (n * fullTurn)) : WindsP c w n := by
  refine windsP_of_rw ?_
  obtain ⟨hpole, a, ha, hA, he⟩ := h
  refine ⟨?_, hpole, a, ha, hA, he⟩
  have h0 := run_rep c (show (0 : ℝ) ∈ unitInterval from unitInterval.zero_mem)
  have h1 := run_rep c (show (1 : ℝ) ∈ unitInterval from unitInterval.one_mem)
  have hc' : c.run 0 = c.run 1 := hc
  rw [h0, h1] at hc'
  exact hc'

/-- **Turning is additive under joins.** -/
theorem cturns_join {a b : Curve} (hab : a.finish = b.start) {w : ℂ} {x y : ℝ}
    (ha : CTurns a w x) (hb : CTurns b w y) : CTurns (a.join b) w (x + y) := by
  rw [join_eq hab, cturns_ofRaw]
  obtain ⟨hpa, α, hα, hA, hxa⟩ := ha
  obtain ⟨hpb, β, hβ, hB, hyb⟩ := hb
  set P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP1 : P 1 = 1 := Subtype.ext (by simp [P, projIcc_of_mem _ unitInterval.one_mem])
  have hP0 : P 0 = 0 := Subtype.ext (by simp [P, projIcc_of_mem _ unitInterval.zero_mem])
  have hrun : ∀ (c : Curve) (t : ℝ), c.run t = c.rep (P t) := fun c t => N17_2Window.run_eq c t
  -- the two lifts differ by full turns at the junction
  have hj : ArgOf (β 0) (value (a.rep 1) - w) := by
    have h1 : a.finish = a.rep 1 := by show a.run 1 = _; rw [hrun, hP1]
    have h2 : b.start = b.rep 0 := by show b.run 0 = _; rw [hrun, hP0]
    rw [← h1, hab, h2]; exact hB 0
  obtain ⟨n, hn⟩ := argOf_sub (hA 1) hj
  set γ : unitInterval → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then α (P (2 * u))
    else β (P (2 * u - 1)) + n * fullTurn
  have hγ : Continuous γ := by
    refine Continuous.if_le (hα.comp (continuous_projIcc.comp
      (continuous_const.mul continuous_subtype_val)))
      ((hβ.comp (continuous_projIcc.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))).add
        continuous_const) continuous_subtype_val continuous_const fun u hu => ?_
    have hu' : (u : ℝ) = 1 / 2 := hu
    show α (P (2 * u)) = β (P (2 * u - 1)) + n * fullTurn
    rw [hu']
    norm_num
    rw [hP1, hP0]
    linarith
  refine ⟨fun u => ?_, γ, hγ, fun u => ?_, ?_⟩
  · show gj a b u ≠ pole
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [gj_low hu, hrun]; exact hpa _
    · rw [gj_high hab (le_of_lt (not_le.1 hu)), hrun]; exact hpb _
  · show ArgOf (if (u : ℝ) ≤ 1 / 2 then _ else _) (value (gj a b u) - w)
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [if_pos hu, gj_low hu, hrun]; exact hA _
    · rw [if_neg hu, gj_high hab (le_of_lt (not_le.1 hu)), hrun]
      exact argOf_add_turn (hB _) n
  · show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) -
      (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    norm_num
    rw [hP1, hP0]
    linarith

/-- **The turning of a part, from a lift of the run.** -/
theorem cturns_part {c : Curve} {w : ℂ} {α : ℝ → ℝ} {s t : ℝ} (hs : s ∈ unitInterval)
    (ht : t ∈ unitInterval) (hpole : ∀ u ∈ uIcc s t, c.run u ≠ pole)
    (hα : ContinuousOn α (uIcc s t)) (hA : ∀ u ∈ uIcc s t, ArgOf (α u) (value (c.run u) - w)) :
    CTurns (c.part s t) w (α t - α s) := by
  rw [part_eq_partOf, cturns_ofRaw]
  have hmem : ∀ u : unitInterval, s + (t - s) * u ∈ uIcc s t := by
    intro u
    have h0 := u.2.1; have h1 := u.2.2
    rcases le_total s t with hst | hst
    · rw [uIcc_of_le hst]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge hst]
      exact ⟨by nlinarith, by nlinarith⟩
  have hI : ∀ u : unitInterval, s + (t - s) * u ∈ unitInterval := by
    intro u
    have h0 := u.2.1; have h1 := u.2.2
    rcases le_total s t with hst | hst
    · exact ⟨by nlinarith [hs.1], by nlinarith [ht.2]⟩
    · exact ⟨by nlinarith [ht.1], by nlinarith [hs.2]⟩
  have hval : ∀ u : unitInterval, partOf c.rep s t u = c.run (s + (t - s) * u) := by
    intro u
    rw [N17_2Window.run_eq]
    rfl
  refine ⟨fun u => by rw [hval]; exact hpole _ (hmem u), fun u => α (s + (t - s) * u), ?_,
    fun u => by rw [hval]; exact hA _ (hmem u), ?_⟩
  · refine hα.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val)) hmem
  · simp

/-- **Reversal negates the turning.** -/
theorem cturns_rev {c : Curve} {w : ℂ} {x : ℝ} (h : CTurns c w x) : CTurns c.rev w (-x) := by
  obtain ⟨hpole, a, ha, hA, he⟩ := h
  have hrun : ∀ (u : ℝ) (hu : u ∈ unitInterval), c.run u = c.rep ⟨u, hu⟩ :=
    fun u hu => run_rep c hu
  have hlift : ∀ u ∈ uIcc (1 : ℝ) 0, ArgOf (a (projIcc 0 1 zero_le_one u)) (value (c.run u) - w) := by
    intro u hu
    rw [uIcc_of_ge zero_le_one] at hu
    rw [hrun u hu, projIcc_of_mem _ hu]
    exact hA _
  have := cturns_part (c := c) (α := fun u => a (projIcc 0 1 zero_le_one u)) unitInterval.one_mem
    unitInterval.zero_mem
    (fun u hu => by
      rw [uIcc_of_ge zero_le_one] at hu
      rw [hrun u hu]; exact hpole _)
    (ha.comp continuous_projIcc).continuousOn hlift
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp [projIcc_of_mem _ unitInterval.one_mem])
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp [projIcc_of_mem _ unitInterval.zero_mem])
  simp only [e1, e0] at this
  have hx : a 0 - a 1 = -x := by linarith
  rw [hx] at this
  exact this

end IGBlueprint.Lib.ArcTurn
