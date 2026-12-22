import IGBlueprint.Lib.N31_7FinPort
import IGBlueprint.Lib.WindSwapBase

/-!
# Node 31.7: the winding number is constant off the curve

`winds_unique`: a closed curve has one winding number about a point. `winds_const`: the winding numbers about two points of a
preconnected set off the curve are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {z w : ℂ} {m n : ℤ}

theorem fullTurn_ne : fullTurn ≠ 0 := by unfold fullTurn; positivity

theorem winds_unique (h : WindSwap.WindsP c z m) (h' : WindSwap.WindsP c z n) : m = n := by
  obtain ⟨-, -, a, ha, hA, he⟩ := h
  obtain ⟨-, -, b, hb, hB, he'⟩ := h'
  have h1 := WindSwap.lift_incr_eq (ζ := fun t : unitInterval => value (c.run t) - z)
    (a := fun t => a t) (b := fun t => b t) (continuousOn_iff_continuous_domRestrict.1 ha)
    (continuousOn_iff_continuous_domRestrict.1 hb) (fun t => hA t t.2) (fun t => hB t t.2)
  change a 1 - a 0 = b 1 - b 0 at h1
  rw [he, he'] at h1
  exact_mod_cast mul_right_cancel₀ fullTurn_ne h1

/-- The finite curve as a map to the plane. -/
theorem continuousOn_value (hp : pole ∉ c.trace) : ContinuousOn (fun t => value (c.run t)) unitInterval := fun t ht =>
  ((WindSwap.continuousAt_value fun h => hp ⟨t, ht, h⟩).comp
    (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem value_ne (hp : pole ∉ c.trace) (hz : z ∉ c.finiteTrace) {t : ℝ} (ht : t ∈ unitInterval) : value (c.run t) ≠ z := by
  intro h
  refine hz ⟨t, ht, ?_⟩
  have h1 : c.run t ≠ pole := fun h => hp ⟨t, ht, h⟩
  rcases hc : c.run t with _ | p
  · exact absurd hc h1
  · rw [hc] at h
    exact congrArg pt h

theorem argOf_im {l ζ : ℂ} (h : Complex.exp l = ζ) : ArgOf l.im ζ := by
  subst h
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem winds_exists (h01 : c.start = c.finish) (hp : pole ∉ c.trace) (hz : z ∉ c.finiteTrace) :
    ∃ n, WindSwap.WindsP c z n := by
  let P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hP : ∀ t, P t ∈ unitInterval := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPi : ∀ t ∈ unitInterval, P t = t := fun t ht => congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  obtain ⟨L, hL, he⟩ := N23_1.exists_logLift (f := fun t => value (c.run (P t)) - z)
    (((continuousOn_value hp).comp_continuous hPc hP).sub continuous_const) fun t => sub_ne_zero.2 (value_ne hp hz (hP t))
  have h1 : Complex.exp (L 1) = Complex.exp (L 0) := by
    rw [he, he, hPi 1 ⟨zero_le_one, le_rfl⟩, hPi 0 ⟨le_rfl, zero_le_one⟩]
    exact congrArg (fun p => value p - z) h01.symm
  obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1
  refine ⟨n, h01, hp, fun t => (L t).im, (Complex.continuous_im.comp hL).continuousOn, fun t ht => ?_, ?_⟩
  · have h2 := argOf_im (he t)
    rwa [hPi t ht] at h2
  · show (L 1).im - (L 0).im = _
    rw [hn]
    unfold N31_6Fin.turn
    simp [mul_comm]

theorem winds_near (h : WindSwap.WindsP c z n) : ∀ᶠ w in 𝓝 z, WindSwap.WindsP c w n := by
  obtain ⟨h01, hp, a, ha, hA, he⟩ := h
  have hK : IsCompact ((fun t => value (c.run t)) '' unitInterval) := isCompact_Icc.image_of_continuousOn (continuousOn_value hp)
  have hzK : z ∉ (fun t => value (c.run t)) '' unitInterval := by
    rintro ⟨t, ht, h1⟩
    exact (hA t ht).1 (sub_eq_zero.2 h1)
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
  filter_upwards [ball_mem_nhds z hδ] with w hw
  have hfar : ∀ t ∈ unitInterval, ‖z - w‖ < ‖value (c.run t) - z‖ := fun t ht => by
    by_contra hcon
    refine hd (show value (c.run t) ∈ ball z δ from ?_) ⟨t, ht, rfl⟩
    rw [mem_ball, dist_eq_norm]
    refine (not_lt.1 hcon).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]; exact hw
  have hs : ∀ t ∈ unitInterval, (value (c.run t) - w) / (value (c.run t) - z) ∈ Complex.slitPlane := fun t ht => by
    have h0 := (hA t ht).1
    have h1 : (value (c.run t) - w) / (value (c.run t) - z) = 1 + (z - w) / (value (c.run t) - z) := by field_simp; ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
    exact hfar t ht
  refine ⟨h01, hp, fun t => a t + (Complex.log ((value (c.run t) - w) / (value (c.run t) - z))).im, ?_, fun t ht => ?_, ?_⟩
  · refine ha.add (Complex.continuous_im.comp_continuousOn (ContinuousOn.clog ?_ hs))
    exact ((continuousOn_value hp).sub continuousOn_const).div ((continuousOn_value hp).sub continuousOn_const)
      fun t ht => (hA t ht).1
  · have h0 := hA t ht
    set ζ := value (c.run t) - z
    set ξ := (value (c.run t) - w) / ζ
    have hl : Complex.exp ((Real.log ‖ζ‖ : ℂ) + a t * Complex.I + Complex.log ξ) = value (c.run t) - w := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs t ht)), ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.2 h0.1), show Complex.exp (a t * Complex.I) = cis (a t) from rfl, ← h0.2]
      exact mul_div_cancel₀ _ h0.1
    have h2 := argOf_im hl
    simpa using h2
  · have h2 : c.run 0 = c.run 1 := h01
    simp only [h2]
    rw [← he]; ring

/-- **The winding number is constant on a preconnected set off the curve.** -/
theorem winds_const {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A c.finiteTrace) (hz : z ∈ A) (hw : w ∈ A)
    (h : WindSwap.WindsP c z m) (h' : WindSwap.WindsP c w n) : m = n := by
  have hU : IsOpen {p | WindSwap.WindsP c p m} := isOpen_iff_mem_nhds.2 fun p hp => winds_near hp
  have hV : IsOpen {p | ∃ j ≠ m, WindSwap.WindsP c p j} := isOpen_iff_mem_nhds.2 fun p ⟨j, hj, hp⟩ => by
    filter_upwards [winds_near hp] with q hq using ⟨j, hj, hq⟩
  have h1 := hA.subset_or_subset hU hV (disjoint_left.2 fun p hp ⟨j, hj, hq⟩ => hj (winds_unique hq hp)) (fun p hp => by
    obtain ⟨j, hj⟩ := winds_exists h.1 h.2.1 (disjoint_left.1 hd hp)
    by_cases hjm : j = m
    · exact Or.inl (hjm ▸ hj)
    · exact Or.inr ⟨j, hjm, hj⟩)
  rcases h1 with h1 | h1
  · exact winds_unique (h1 hw) h'
  · obtain ⟨j, hj, hq⟩ := h1 hz
    exact absurd (winds_unique hq h) hj

end IGBlueprint.Lib.N31_7Fin
