import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N61_1

/-!
# Node 61.1, step (S1'): skip landings under a dilation

* Two raw curves of matching cost zero admit a monotone matching of points (`exists_mono_match`):
  every time `u` of the first has a time `v` of the second with the same point, and every time
  before `v` matches a time before `u`.
* Hence the set of points visited before the first visit of a given point (`preVisit`), the range
  and the starting point agree for raw curves of matching cost zero.
* A skip landing exists iff the starting point is not the landing, the landing is visited, and the
  real points visited before its first visit stay below a level (`exists_skips_iff`).
* Skip landings are preserved by a dilation of positive ratio (`exists_skips_dilation`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

theorem eq_of_lim_dist {f : RawCurve} {g : ℕ → I} {a : I} {Z : Sph}
    (hg : Tendsto g atTop (𝓝 a)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ k, dist (f (g k)) Z ≤ ε k) : f a = Z :=
  tendsto_nhds_unique ((f.continuous.tendsto a).comp hg)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h hε))

/-- **Monotone matching of points** for raw curves of matching cost zero. -/
theorem exists_mono_match {p q : RawCurve} (hm : matchCost p q = 0) (u : I) :
    ∃ v : I, q v = p u ∧ ∀ v' ≤ v, ∃ u' ≤ u, p u' = q v' := by
  have hex : ∀ k : ℕ, ∃ e : I ≃o I, mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  have hcost : ∀ k u, dist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (dist_le_sdist _ _).trans ((le_mc p q (e k) u).trans (he k).le)
  obtain ⟨v, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun k => e k u)
    (fun k => mem_univ _)
  have hv : q v = p u := eq_of_lim_dist hlim
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun k => by
      rw [dist_comm]; exact hcost (φ k) u
  refine ⟨v, hv, fun v' hv' => ?_⟩
  rcases hv'.lt_or_eq with hlt | heq
  · have hev : ∀ᶠ k in atTop, (v' : ℝ) < (e (φ k) u : ℝ) :=
      ((continuous_subtype_val.tendsto v).comp hlim).eventually (lt_mem_nhds hlt)
    obtain ⟨u', -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => (e (φ k)).symm v') (fun k => mem_univ _)
    have hlt' : ∀ᶠ k in atTop, ((e (φ (ψ k))).symm v' : ℝ) < u := by
      filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
      have h1 := (e (φ (ψ k))).symm.strictMono (Subtype.coe_lt_coe.1 hk)
      rw [OrderIso.symm_apply_apply] at h1
      exact h1
    refine ⟨u', Subtype.coe_le_coe.1 (le_of_tendsto
      ((continuous_subtype_val.tendsto u').comp hlim') (hlt'.mono fun k hk => hk.le)),
      eq_of_lim_dist hlim'
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop) fun k => ?_⟩
    have h := hcost (φ (ψ k)) ((e (φ (ψ k))).symm v')
    rw [OrderIso.apply_symm_apply] at h
    exact h
  · exact ⟨u, le_rfl, by rw [heq, hv]⟩

/-- The points visited before the first visit of `P`. -/
def preVisit (p : I → Sph) (P : Sph) : Set Sph := {Q | ∃ u, p u = Q ∧ ∀ u' ≤ u, p u' ≠ P}

theorem preVisit_subset {p q : RawCurve} (hm : matchCost p q = 0) (P : Sph) :
    preVisit p P ⊆ preVisit q P := by
  rintro Q ⟨u, rfl, hu⟩
  obtain ⟨v, hv, hv'⟩ := exists_mono_match hm u
  refine ⟨v, hv, fun v' hle => ?_⟩
  obtain ⟨u', hu', he⟩ := hv' v' hle
  rw [← he]
  exact hu u' hu'

theorem preVisit_eq {p q : RawCurve} (hm : matchCost p q = 0) (P : Sph) :
    preVisit p P = preVisit q P :=
  (preVisit_subset hm P).antisymm (preVisit_subset (by rw [matchCost_comm]; exact hm) P)

theorem range_rep_eq {p q : RawCurve} (hm : matchCost p q = 0) :
    range (p : I → Sph) = range (q : I → Sph) := by
  have h : ∀ {p q : RawCurve}, matchCost p q = 0 → range (p : I → Sph) ⊆ range (q : I → Sph) :=
    fun hm => by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv, -⟩ := exists_mono_match hm u
      exact ⟨v, hv⟩
  exact (h hm).antisymm (h (by rw [matchCost_comm]; exact hm))

theorem apply_zero_eq {p q : RawCurve} (hm : matchCost p q = 0) : p 0 = q 0 := by
  obtain ⟨v, -, hv'⟩ := exists_mono_match hm 0
  obtain ⟨u', hu', he⟩ := hv' 0 unitInterval.nonneg'
  rw [le_antisymm hu' unitInterval.nonneg'] at he
  exact he

theorem run_of_mem {A : Curve} {t : ℝ} (ht : t ∈ I) : A.run t = A.rep ⟨t, ht⟩ := by
  rw [Curve.run, dif_pos ht]

/-- **Skip landings through the representative.** -/
theorem exists_skips_iff (A : Curve) (s : Side) (x : ℝ) :
    (∃ t, skips A s t x) ↔ x ∈ s.ray ∧ A.rep 0 ≠ realPt x ∧ realPt x ∈ range (A.rep : I → Sph) ∧
      ∃ y : ℝ, y < s.sign * x ∧ ∀ z : ℝ, realPt z ∈ preVisit A.rep (realPt x) → s.sign * z ≤ y := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hrun, hray, y, hy, hz⟩
    have ht : t ∈ I := ⟨ht0.le, ht1⟩
    rw [run_of_mem ht] at hrun
    refine ⟨hray, fun h0 => ?_, ⟨_, hrun⟩, y, hy, fun z hz' => ?_⟩
    · have := hz x ⟨0, ⟨le_rfl, ht0⟩, by rw [run_of_mem unitInterval.zero_mem]; exact h0⟩
      linarith
    · obtain ⟨v, hv, hv'⟩ := hz'
      have hvt : (v : ℝ) < t := by
        by_contra hle
        exact hv' ⟨t, ht⟩ (Subtype.coe_le_coe.1 (not_lt.1 hle)) hrun
      exact hz z ⟨v, ⟨v.2.1, hvt⟩, by rw [run_of_mem v.2]; exact hv⟩
  · rintro ⟨hray, h0, ⟨u, hu⟩, y, hy, hz⟩
    have hS : IsCompact {v : I | A.rep v = realPt x} :=
      (isClosed_eq A.rep.continuous continuous_const).isCompact
    obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn ⟨u, hu⟩ continuous_subtype_val.continuousOn
    have ht0 : (0 : ℝ) < t := by
      rcases (t.2.1).lt_or_eq with h | h
      · exact h
      · exact (h0 (by rw [show (0 : I) = t from Subtype.ext h]; exact ht)).elim
    refine ⟨t, ⟨ht0, t.2.2⟩, by rw [run_of_mem t.2]; exact ht, hray, y, hy, fun z hz' => ?_⟩
    obtain ⟨r, hr, hrz⟩ := hz'
    have hrI : r ∈ I := ⟨hr.1, hr.2.le.trans t.2.2⟩
    rw [run_of_mem hrI] at hrz
    refine hz z ⟨⟨r, hrI⟩, hrz, fun u' hu' hP => ?_⟩
    have h1 : (t : ℝ) ≤ u' := isMinOn_iff.1 hmin u' hP
    have h2 : (u' : ℝ) ≤ r := hu'
    linarith [hr.2]

/-- The representative of a mapped curve matches the mapped representative. -/
theorem matchCost_map_rep {f : Sph → Sph} (hf : Continuous f) (A : Curve) :
    matchCost (A.map f).rep ((ContinuousMap.mk f hf).comp A.rep) = 0 := by
  have hR : (Classical.epsilon fun p : RawCurve => ∀ u : I, p u = (f ∘ A.run) u) =
      (ContinuousMap.mk f hf).comp A.rep := by
    refine ContinuousMap.ext fun u => ?_
    rw [N1_2.ofFun_spec (hf.comp_continuousOn (N1_2.continuousOn_run _)) u,
      ContinuousMap.comp_apply, Function.comp_apply, N1_2.run_eq_rep]
    rfl
  have hA : Curve.ofRaw (A.map f).rep = Curve.ofRaw ((ContinuousMap.mk f hf).comp A.rep) := by
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _), ← hR]
    rfl
  exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hA)

theorem dilation_injective {k : ℝ} (hk : k ≠ 0) : Function.Injective (dilation k) := by
  show Function.Injective (Option.map fun z : ℂ => (k : ℂ) * z)
  exact Option.map_injective (mul_right_injective₀ (Complex.ofReal_ne_zero.2 hk))

theorem dilation_realPt (k x : ℝ) : dilation k (realPt x) = realPt (k * x) := by
  show pt ((k : ℂ) * (x : ℂ)) = pt ((k * x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem mem_preVisit_comp {f : Sph → Sph} (hf : Function.Injective f) (p : I → Sph) (Q P : Sph) :
    f Q ∈ preVisit (f ∘ p) (f P) ↔ Q ∈ preVisit p P := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    exact ⟨u, hf hu, fun u' h e => hu' u' h (by rw [Function.comp_apply, e])⟩
  · rintro ⟨u, rfl, hu'⟩
    exact ⟨u, rfl, fun u' h e => hu' u' h (hf e)⟩

/-- **(S1')** Skip landings are preserved by a dilation of positive ratio. -/
theorem exists_skips_dilation {k : ℝ} (hk : 0 < k) (A : Curve) (s : Side) (x : ℝ) :
    (∃ t, skips (A.map (dilation k)) s t (k * x)) ↔ ∃ t, skips A s t x := by
  have hk0 : k ≠ 0 := hk.ne'
  have hd := continuous_dilation hk0
  have hinj := dilation_injective hk0
  have hm := matchCost_map_rep hd A
  have hrc : ((ContinuousMap.mk (dilation k) hd).comp A.rep : I → Sph) = dilation k ∘ A.rep := rfl
  have hD : ∀ z : ℝ, realPt (k * z) = dilation k (realPt z) := fun z => (dilation_realPt k z).symm
  have hz : ∀ z : ℝ, realPt z = dilation k (realPt (z / k)) := fun z => by
    rw [← hD, mul_div_cancel₀ z hk0]
  have hray : k * x ∈ s.ray ↔ x ∈ s.ray := by
    show 0 < s.sign * (k * x) ↔ 0 < s.sign * x
    rw [show s.sign * (k * x) = k * (s.sign * x) by ring]
    exact ⟨fun h => pos_of_mul_pos_right h hk.le, fun h => mul_pos hk h⟩
  have h0 : (A.map (dilation k)).rep 0 ≠ realPt (k * x) ↔ A.rep 0 ≠ realPt x := by
    rw [apply_zero_eq hm, hrc, Function.comp_apply, hD, hinj.ne_iff]
  have hran : realPt (k * x) ∈ range ((A.map (dilation k)).rep : I → Sph) ↔
      realPt x ∈ range (A.rep : I → Sph) := by
    rw [range_rep_eq hm, hrc, range_comp, hD, hinj.mem_set_image]
  have hpre : ∀ z : ℝ, realPt z ∈ preVisit (A.map (dilation k)).rep (realPt (k * x)) ↔
      realPt (z / k) ∈ preVisit A.rep (realPt x) := fun z => by
    rw [preVisit_eq hm, hrc, hz z, hD x, mem_preVisit_comp hinj]
  rw [exists_skips_iff, exists_skips_iff, hray, h0, hran]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy, hy'⟩
    refine ⟨y / k, ?_, fun z hz' => ?_⟩
    · rw [div_lt_iff₀ hk]; linarith [show s.sign * (k * x) = s.sign * x * k by ring]
    · have e : k * z / k = z := mul_div_cancel_left₀ z hk0
      have := hy' (k * z) (by rw [hpre, e]; exact hz')
      rw [le_div_iff₀ hk]; linarith [show s.sign * (k * z) = s.sign * z * k by ring]
  · rintro ⟨y, hy, hy'⟩
    refine ⟨k * y, by nlinarith, fun z hz' => ?_⟩
    have := hy' (z / k) ((hpre z).1 hz')
    have e : s.sign * z = k * (s.sign * (z / k)) := by
      rw [mul_left_comm, mul_div_cancel₀ z hk0]
    rw [e]
    exact mul_le_mul_of_nonneg_left this hk.le

end IGBlueprint.Lib.N61_1
