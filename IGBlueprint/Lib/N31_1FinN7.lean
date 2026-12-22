import IGBlueprint.Lib.N31_1FinMStm
import IGBlueprint.Lib.N23_1InvisibleRay
import IGBlueprint.Lib.N29_7FinBanks

/-!
# Node 31.1, piece N7: almost every bank point is an isolated visit

`isoNull : IsoNull`. A bank point `y` at the time zero is the point of the ray at a time `T y ≤ 0`. If `T y < 0` and the
past up to zero visits this point only once, the visit is isolated, since the past with the origin is compact. At most
one point of a bank has `T y = 0`. If the point is visited twice, the angle `y` belongs to the set of angles at which
the boundary map of the outside of the past takes a multiple value, and this set is null by node 23.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bk bk_sub Times exists_times eta_bot inv_of_vis)
open IGBlueprint.Lib.N29_7Fin (Psi)

variable {e : PlaneRay}

/-- A point which the past visits only once is an isolated visit. -/
theorem isolated_of_once (h : N29_7Fin.Fine e) {q s : ℝ} (h1 : ∀ r ≤ q, e.η r = e.η s → r = s) :
    ∀ M ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic q \ M)) := by
  intro M hM hcl
  have hη : Continuous e.η := N24_5.continuous_η_of_generated h.gen
  obtain ⟨M', hMM, hMo, hsM⟩ := mem_nhds_iff.1 hM
  have hp : 0 < ‖e.η s‖ / 2 := half_pos (norm_pos_iff.2 (h.ne s))
  obtain ⟨R, hR⟩ := eventually_atBot.1 ((tendsto_zero_iff_norm_tendsto_zero.1 (eta_bot h)).eventually_lt_const hp)
  have hsub : e.η '' (Iic q \ M) ⊆ e.η '' (Icc R q \ M') ∪ Metric.closedBall 0 (‖e.η s‖ / 2) := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rcases le_total r R with h2 | h2
    · exact Or.inr (mem_closedBall_zero_iff.2 (hR r h2).le)
    · exact Or.inl ⟨r, ⟨⟨h2, hr1⟩, fun h3 => hr2 (hMM h3)⟩, rfl⟩
  have hc : IsClosed (e.η '' (Icc R q \ M') ∪ Metric.closedBall 0 (‖e.η s‖ / 2)) :=
    ((isCompact_Icc.diff hMo).image hη).isClosed.union Metric.isClosed_closedBall
  rcases closure_minimal hsub hc hcl with ⟨r, ⟨hr1, hr2⟩, hr3⟩ | h2
  · exact hr2 (h1 r hr1.2 hr3 ▸ hsM)
  · rw [mem_closedBall_zero_iff] at h2
    linarith

/-- The ray is constant on no interval. -/
theorem not_const (h : N29_7Fin.Fine e) {a b : ℝ} (hab : a < b) : ∃ c ∈ Icc a b, e.η c ≠ e.η a := by
  by_contra! hc
  -- the logarithms differ by a continuous integer multiple of `2πi`
  have h1 : ∀ c ∈ Icc a b, Complex.exp (e.tipLog c - e.tipLog a) = 1 := fun c hh => by
    rw [Complex.exp_sub, h.exp, h.exp, hc c hh, div_self (h.ne a)]
  have h2 : Tendsto (fun c => e.tipLog c - e.tipLog a) (𝓝[>] a) (𝓝 0) := by
    have := ((h.cont.sub continuous_const).tendsto (x := a) (f := fun c => e.tipLog c - e.tipLog a))
    simp only [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ c in 𝓝[>] a, ‖e.tipLog c - e.tipLog a‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually_lt_const one_pos
  obtain ⟨c, hc1, hc2, hc3⟩ := (h3.and (Ioc_mem_nhdsGT hab)).exists
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 c ⟨hc2.le, hc3⟩)
  have h4 : n = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h6 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
      simp [abs_of_pos Real.pi_pos]
    rw [hn, h6] at hc1
    nlinarith [Real.pi_gt_three]
  rw [h4] at hn
  have h5 : e.tipLog c = e.tipLog a := sub_eq_zero.1 (by simpa using hn)
  exact hc2.ne' (h.line.inj h5)

/-- Two visits at different times are two visits of the prefix. -/
theorem visits_of_times (h : N29_7Fin.Fine e) {q r s : ℝ} (hrs : r < s) (hs : s ≤ q) (he : e.η r = e.η s) :
    1 < (e.prefixTo q).visits (pt (e.η s)) := by
  obtain ⟨f, hf, hval⟩ := N23_1.prefix_raw_values h.gen q
  have hf0 : f 0 = pt 0 := by rw [hval]; simp [N24_5Ray.arcFun]
  have hf1 : f 1 = pt (e.η q) := by rw [hval]; norm_num [N24_5Ray.arcFun]
  have hL : 0 < Curve.clock f 1 := by
    apply lt_of_le_of_ne (N4_3Rep.clock_nonneg f 1)
    intro h0
    have hh := N4_3Rep.eq_of_clock_eq f (a := 0) (b := 1) (by simp) (by rw [N4_3Rep.clock_zero, ← h0])
    rw [hf0, hf1] at hh
    exact h.ne q (OnePoint.coe_injective hh).symm
  -- the parameter of the time `t`
  let u : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (Real.exp (t - q))
  have hu : ∀ t ≤ q, ((u t : unitInterval) : ℝ) = Real.exp (t - q) := fun t ht => by
    simp only [u]
    rw [projIcc_of_mem _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩]
  have hfu : ∀ t ≤ q, f (u t) = pt (e.η t) := fun t ht => by
    rw [hval, N24_5Ray.arcFun, hu t ht, ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp]
    congr 2; ring
  have hum : ∀ {a b : ℝ}, a ≤ b → b ≤ q → u a ≤ u b := fun {a b} hab hb => by
    rw [← Subtype.coe_le_coe, hu a (hab.trans hb), hu b hb]
    exact Real.exp_le_exp.2 (by linarith)
  have hne : N4_3Rep.Phi f (u r) ≠ N4_3Rep.Phi f (u s) := by
    intro hP
    obtain ⟨c, hc, hcr⟩ := not_const h hrs
    have h1 := N4_3Rep.Phi_mono f (hum hc.1 (hc.2.trans hs))
    have h2 := N4_3Rep.Phi_mono f (hum hc.2 hs)
    have h3 := N4_3Rep.eq_of_Phi_eq f hL (le_antisymm (h2.trans hP.ge) h1)
    rw [hfu c (hc.2.trans hs), hfu r (hrs.le.trans hs)] at h3
    exact hcr (OnePoint.coe_injective h3)
  have hrun : ∀ t ≤ q, (e.prefixTo q).run (N4_3Rep.Phi f (u t) : unitInterval) = pt (e.η t) := fun t ht => by
    rw [hf, N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hL, hfu t ht]
  refine one_lt_encard_iff.2 ⟨N4_3Rep.Phi f (u r), N4_3Rep.Phi f (u s), ⟨Subtype.property _, ?_⟩,
    ⟨Subtype.property _, hrun s hs⟩, fun h0 => hne (Subtype.ext h0)⟩
  rw [hrun r (hrs.le.trans hs), he]

/-- The bank points with a multiple visit and the tip contain all points which are not isolated visits. -/
theorem not_iso (h : N29_7Fin.Fine e) {q : ℝ} {T : ℝ → ℝ} (hT : Times e q T) {d : Side} {y : ℝ} (hy : y ∈ Bk d e q)
    (hi : ¬ Iso e q y) : T y = q ∨ 1 < (e.prefixTo q).visits (e.inv q (cpt y)) := by
  obtain ⟨hv, hP, hle⟩ := hT.val y (bk_sub hy)
  refine or_iff_not_imp_left.2 fun hne => ?_
  have hlt : T y < q := lt_of_le_of_ne hle hne
  have h1 : e.η (T y) = Complex.exp (Psi e q (y : ℂ)) := by rw [hP, h.exp]
  rw [inv_of_vis h hv, ← h1]
  by_contra hm
  refine hi ⟨T y, hlt, h1, isolated_of_once h fun r hr he => ?_⟩
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · exact hm (visits_of_times h h2 hle he)
  · exact hm (he ▸ visits_of_times h h2 hr he.symm)

/-- A null set of angles in one period is null on the line. -/
theorem null_periodic {P : Sph → Prop} (h : volume {x ∈ Icc (0 : ℝ) fullTurn | P (cpt x)} = 0) :
    volume {y : ℝ | P (cpt y)} = 0 := by
  have hper : ∀ (n : ℤ) (y : ℝ), cpt (y + n * (2 * π)) = cpt y := fun n y => by
    have : Function.Periodic cpt (2 * π) := N1_4.cpt_add_two_pi
    exact this.int_mul n y
  refine measure_mono_null (t := ⋃ n : ℤ, (fun y : ℝ => y + n * (2 * π)) ⁻¹' {x ∈ Icc (0 : ℝ) fullTurn | P (cpt x)})
    (fun y hy => ?_) (measure_iUnion_null fun n => ?_)
  · obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y 0
    rw [zsmul_eq_mul, zero_add] at hn
    refine mem_iUnion.2 ⟨n, Ico_subset_Icc_self hn, ?_⟩
    show P (cpt (y + n * (2 * π)))
    rw [hper]
    exact hy
  · rw [measure_preimage_add_right]
    exact h

/-- **Piece N7: almost every bank point is an isolated visit.** -/
theorem isoNull : IsoNull := by
  intro k hk
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]
  filter_upwards [N29_7Fin.ae_fine hp hk.2, N23_1.ae_invisible_rayLaw hp hk.2] with e h hinv d
  obtain ⟨T, h1, h2, h3⟩ := exists_times h 0
  have hT : Times e 0 T := ⟨h1, h2, h3⟩
  have hcomp : IsComp (e.prefixTo 0).traceᶜ (unboundedComp (e.trace 0)) := by
    rw [N23_1.prefix_trace_eq h.gen 0]
    exact ⟨pole, by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty _ hz, rfl⟩
  have h4 := null_periodic (P := fun x => 1 < (e.prefixTo 0).visits (e.inv 0 x))
    ((hinv 0 _ hcomp).2 _ (N29_7Fin.gen_disk h.gen 0).1)
  have h5 : ({y ∈ Bk d e 0 | T y = 0}).Subsingleton := fun a ha b hb =>
    hT.inj ha.1 hb.1 (ha.2.trans hb.2.symm)
  refine measure_mono_null (fun y hy => ?_) (measure_union_null (h5.measure_zero volume) h4)
  rcases not_iso h hT hy.1 hy.2 with h6 | h6
  · exact Or.inl ⟨hy.1, h6⟩
  · exact Or.inr h6

end IGBlueprint.Lib.N31_1Fin
