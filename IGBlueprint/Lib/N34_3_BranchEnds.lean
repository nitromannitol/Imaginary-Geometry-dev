import IGBlueprint.S31NetsData
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N27_1ExitChainAE
import IGBlueprint.Lib.N26_3_ExitLevel
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_7Dim

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric

/-- The order isomorphism `u ↦ (1+a)u/(1+au)` of the unit interval. -/
def squeeze (a : ℝ) (ha : 0 ≤ a) : unitInterval ≃o unitInterval where
  toFun u := ⟨(1+a)*u/(1+a*u), by
    have h0 := u.2.1
    have h1 := u.2.2
    have hd : 0 < 1 + a*(u:ℝ) := by positivity
    refine ⟨div_nonneg (mul_nonneg (by linarith) h0) hd.le, ?_⟩
    rw [div_le_one hd]
    nlinarith⟩
  invFun v := ⟨v/(1+a*(1-v)), by
    have h0 := v.2.1
    have h1 := v.2.2
    have hd : 0 < 1 + a*(1-(v:ℝ)) := by nlinarith
    refine ⟨div_nonneg h0 hd.le, ?_⟩
    rw [div_le_one hd]
    nlinarith⟩
  left_inv u := by
    have h0 := u.2.1
    have h1 := u.2.2
    have hd : 0 < 1 + a*(u:ℝ) := by positivity
    have hd1 : (1:ℝ) + a ≠ 0 := by positivity
    apply Subtype.ext
    have e : 1 + a*(1 - (1+a)*(u:ℝ)/(1+a*u)) = (1+a)/(1+a*u) := by
      field_simp
      ring
    change ((1+a)*(u:ℝ)/(1+a*u))/(1+a*(1 - (1+a)*(u:ℝ)/(1+a*u))) = u
    rw [e]
    field_simp
  right_inv v := by
    have h0 := v.2.1
    have h1 := v.2.2
    have hd : 0 < 1 + a*(1-(v:ℝ)) := by nlinarith
    have hd1 : (1:ℝ) + a ≠ 0 := by positivity
    apply Subtype.ext
    have e : 1 + a*((v:ℝ)/(1+a*(1-v))) = (1+a)/(1+a*(1-v)) := by
      field_simp
      ring
    change (1+a)*((v:ℝ)/(1+a*(1-v)))/(1+a*((v:ℝ)/(1+a*(1-v)))) = v
    rw [e]
    field_simp
  map_rel_iff' {u v} := by
    have hu : 0 < 1 + a*(u:ℝ) := by have := u.2.1; positivity
    have hv : 0 < 1 + a*(v:ℝ) := by have := v.2.1; positivity
    change (1+a)*(u:ℝ)/(1+a*u) ≤ (1+a)*(v:ℝ)/(1+a*v) ↔ (u:ℝ) ≤ v
    rw [div_le_div_iff₀ hu hv]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- The clock change `u ↦ au/(1+au)` of the unit interval onto an initial segment. -/
def shrink (a : ℝ) (ha : 0 ≤ a) : C(unitInterval, unitInterval) where
  toFun u := ⟨a*u/(1+a*u), by
    have h0 := u.2.1
    have hd : 0 < 1 + a*(u:ℝ) := by positivity
    refine ⟨div_nonneg (mul_nonneg ha h0) hd.le, ?_⟩
    rw [div_le_one hd]; linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun u => ?_) _
    have h0 := u.2.1
    positivity

theorem shrink_near (a : ℝ) (ha : 0 ≤ a) (u : unitInterval) :
    dist (shrink a ha u) (squeeze a ha u) ≤ 1/(1+a) := by
  have h0 := u.2.1
  have h1 := u.2.2
  have hd : 0 < 1 + a*(u:ℝ) := by positivity
  have e : a*(u:ℝ)/(1+a*u) - (1+a)*u/(1+a*u) = -(u/(1+a*u)) := by ring
  have hle : (u:ℝ)/(1+a*u) ≤ 1/(1+a) := by
    rw [div_le_div_iff₀ hd (by linarith)]
    nlinarith
  rw [Subtype.dist_eq, Real.dist_eq]
  change |a*(u:ℝ)/(1+a*u) - (1+a)*u/(1+a*u)| ≤ 1/(1+a)
  rw [e, abs_neg, abs_of_nonneg (div_nonneg h0 hd.le)]
  exact hle

/-- Initial pieces of a curve, run on an exhausting clock, converge to the curve. -/
theorem tendsto_shrink (P : RawCurve) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hinf : Tendsto a atTop atTop) :
    directedLimit atTop (fun n => Curve.ofRaw (P.comp (shrink (a n) (ha n)))) (Curve.ofRaw P) := by
  change Tendsto (fun n => dist (Curve.ofRaw (P.comp (shrink (a n) (ha n)))) (Curve.ofRaw P))
    atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hP⟩ : ∃ δ > 0, ∀ {u v : unitInterval}, dist u v < δ →
      dist (P u) (P v) < ε/4 := by
    have hc : Continuous fun q : unitInterval × unitInterval => dist (P q.1) (P q.2) :=
      (P.continuous.comp continuous_fst).dist (P.continuous.comp continuous_snd)
    have huc := CompactSpace.uniformContinuous_of_continuous hc
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc (ε/4) (by linarith)
    refine ⟨δ, hδ, fun {u v} huv => ?_⟩
    have h1 := h (a := (u,v)) (b := (v,v)) (by
      rw [Prod.dist_eq]; exact max_lt huv (by rwa [dist_self]))
    rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact h1
  have h1 : Tendsto (fun n => 1/(1 + a n)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hinf)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_ofRaw]
  refine (matchCost_le_mc _ _ (squeeze (a n) (ha n))).trans_lt ?_
  have hb : ∀ u, sdist ((P.comp (shrink (a n) (ha n))) u) (P (squeeze (a n) (ha n) u)) ≤
      π/2 * (ε/4) := by
    intro u
    refine (sdist_le_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (hP ((shrink_near (a n) (ha n) u).trans_lt (hN n hn))).le
  have hmc : mc (P.comp (shrink (a n) (ha n))) P (squeeze (a n) (ha n)) ≤ π/2 * (ε/4) := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact hb u
  refine hmc.trans_lt ?_
  nlinarith [Real.pi_lt_four, Real.pi_pos]

theorem exitTime_mono_window {e : PlaneRay} (hg : e.generated) {V W : Window}
    (hV0 : (0:ℂ) ∈ points V) (hVW : points V ⊆ points W)
    (hb : Bornology.IsBounded (points W)) : e.exitTime V ≤ e.exitTime W := by
  refine csInf_le_csInf ?_ (N22_1.generated_has_exit hg (hVW hV0) hb) fun s hs h => hs (hVW h)
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  obtain ⟨s0, hs0⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV0))
  exact ⟨s0, fun s hs => le_of_lt (not_le.1 fun h => hs (hs0 s h))⟩

theorem level_window (n : ℕ) :
    (0:ℂ) ∈ points (exhauster ⊤ n) ∧ Bornology.IsBounded (points (exhauster ⊤ n)) := by
  have hW := (N26_3.plane_levels.1 n).1
  exact ⟨hW.1, hW.2.2.1.isBounded.subset subset_closure⟩

theorem tendsto_exitTime_level {e : PlaneRay} (hg : e.generated) :
    Tendsto (fun n => e.exitTime (exhauster ⊤ n)) atTop atTop := by
  have hmono : Monotone fun n => e.exitTime (exhauster ⊤ n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h := (N26_3.plane_levels.1 n).2
    exact exitTime_mono_window hg (level_window n).1 (subset_closure.trans h.2)
      (level_window (n+1)).2
  refine tendsto_atTop_atTop_of_monotone hmono fun t => ?_
  obtain ⟨n, hn⟩ := N26_3.plane_level t
  exact ⟨n, hn e hg (N27_1.ExitChainAE.continuous_eta hg)⟩

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u : unitInterval, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  have e : (fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
      fun p : RawCurve => ∀ u : unitInterval, p u = g u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u])
  change Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
    Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = g u)
  rw [e]

/-- The projected ray from `z` as a parametrised curve. -/
def branchRaw {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) : RawCurve :=
  (⟨translate z, N5_2.continuous_translate z⟩ : C(Sph, Sph)).comp (N24_5Ray.rawPath hg ht)

theorem translate_code {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) (n : ℕ) :
    Ray.geometry ⊤ z e.sequence n = Curve.ofRaw ((branchRaw hg ht z).comp
      (shrink (Real.exp (e.exitTime (exhauster ⊤ n))) (Real.exp_pos _).le)) := by
  set T := e.exitTime (exhauster ⊤ n) with hT
  have hw := level_window n
  have ha : around ⊤ z = ⊤ := if_pos rfl
  have hcode : Ray.code (around ⊤ z) e.sequence n = e.prefixTo T := by
    rw [ha]
    change ((e.exitRay (exhauster ⊤ n)).prefixTo
      ((e.exitRay (exhauster ⊤ n)).exitTime (exhauster ⊤ n))) = _
    rw [N27_1.ExitChainAE.exitTime_exitRay hg hw.1 hw.2]
    change (e.absolute T).prefixTo T = _
    refine ofFun_congr fun u => ?_
    split_ifs with h0
    · rfl
    · have hlog : Real.log u ≤ 0 := Real.log_nonpos u.2.1 u.2.2
      change pt (e.η (min T (T + Real.log u))) = pt (e.η (T + Real.log u))
      rw [min_eq_right (by linarith)]
  have hraw : e.prefixTo T = Curve.ofRaw ((N24_5Ray.rawPath hg ht).comp
      (shrink (Real.exp T) (Real.exp_pos _).le)) := by
    refine N17_2Chart.ofFun_eq fun u => ?_
    set x : ℝ := Real.exp T * u / (1 + Real.exp T * u) with hx
    change N24_5Ray.pathFun e x = _
    split_ifs with h0
    · have h1 : x = 0 := by rw [hx, le_antisymm h0 u.2.1, mul_zero, zero_div]
      rw [h1]
      exact if_pos le_rfl
    · have hu : (0:ℝ) < u := not_le.1 h0
      have hm : 0 < Real.exp T * u := mul_pos (Real.exp_pos _) hu
      have hd : 0 < 1 + Real.exp T * u := by linarith
      have hx0 : 0 < x := div_pos hm hd
      have hx1 : x < 1 := by rw [hx, div_lt_one hd]; linarith
      have hr : x/(1-x) = Real.exp T * u := by
        have h2 : 1 - x = 1/(1 + Real.exp T * u) := by rw [hx]; field_simp; ring
        rw [h2, hx]; field_simp
      unfold N24_5Ray.pathFun
      rw [if_neg (not_le.2 hx0), if_pos hx1, hr,
        Real.log_mul (Real.exp_ne_zero _) hu.ne', Real.log_exp]
  change (Ray.code (around ⊤ z) e.sequence n).map (translate z) = _
  rw [hcode, hraw, N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => mem_univ _)
    (N5_2.continuous_translate z).continuousOn]
  rfl

/-- The whole branch of a transient generated plane ray from `z`. -/
theorem planeBranch_sequence {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) :
    planeBranch z e.sequence = Curve.ofRaw (branchRaw hg ht z) := by
  have h : directedLimit atTop (Ray.geometry ⊤ z e.sequence)
      (Curve.ofRaw (branchRaw hg ht z)) := by
    have h1 := tendsto_shrink (branchRaw hg ht z)
      (a := fun n => Real.exp (e.exitTime (exhauster ⊤ n))) (fun n => (Real.exp_pos _).le)
      (Real.tendsto_exp_atTop.comp (tendsto_exitTime_level hg))
    have e1 : Ray.geometry ⊤ z e.sequence = fun n => Curve.ofRaw ((branchRaw hg ht z).comp
        (shrink (Real.exp (e.exitTime (exhauster ⊤ n))) (Real.exp_pos _).le)) :=
      funext fun n => translate_code hg ht z n
    rw [e1]
    exact h1
  have hs : directedLimit atTop (Ray.geometry ⊤ z e.sequence) (planeBranch z e.sequence) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry ⊤ z e.sequence) c)
      ⟨_, h⟩
  have h0 : dist (planeBranch z e.sequence) (Curve.ofRaw (branchRaw hg ht z)) ≤ 0 + 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (Tendsto.add hs h)
      fun n => dist_triangle_left _ _ (Ray.geometry ⊤ z e.sequence n)
  rw [add_zero] at h0
  exact dist_le_zero.1 h0

theorem branchRaw_zero {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) : branchRaw hg ht z 0 = pt z := by
  change translate z (N24_5Ray.pathFun e 0) = pt z
  unfold N24_5Ray.pathFun
  rw [if_pos le_rfl]
  change pt (0 + z) = pt z
  rw [zero_add]

theorem branchRaw_one {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) : branchRaw hg ht z 1 = pole := by
  change translate z (N24_5Ray.pathFun e 1) = pole
  unfold N24_5Ray.pathFun
  rw [if_neg (by norm_num), if_neg (lt_irrefl _)]
  rfl

theorem branchRaw_interior {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) {u : unitInterval}
    (h0 : 0 < (u:ℝ)) (h1 : (u:ℝ) < 1) :
    branchRaw hg ht z u = pt (e.η (Real.log (u/(1-u))) + z) := by
  change translate z (N24_5Ray.pathFun e u) = _
  unfold N24_5Ray.pathFun
  rw [if_neg (not_le.2 h0), if_pos h1]
  rfl

theorem unit_cases (u : unitInterval) : u = 0 ∨ u = 1 ∨ (0 < (u:ℝ) ∧ (u:ℝ) < 1) := by
  rcases eq_or_lt_of_le u.2.1 with h | h
  · exact Or.inl (Subtype.ext h.symm)
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · exact Or.inr (Or.inl (Subtype.ext h1))
  exact Or.inr (Or.inr ⟨h, h1⟩)

theorem branchRaw_injective {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ)
    (hinj : Function.Injective e.η) (h0 : ∀ s, e.η s ≠ 0) :
    Function.Injective (branchRaw hg ht z) := by
  have hzp : pt z ≠ pole := OnePoint.coe_ne_infty z
  have hin : ∀ u : unitInterval, 0 < (u:ℝ) → (u:ℝ) < 1 →
      branchRaw hg ht z u ≠ pt z ∧ branchRaw hg ht z u ≠ pole := by
    intro u a b
    rw [branchRaw_interior hg ht z a b]
    refine ⟨fun h => h0 (Real.log (u/(1-u))) ?_, OnePoint.coe_ne_infty _⟩
    have := OnePoint.coe_injective h
    exact add_right_cancel (this.trans (zero_add z).symm)
  intro u v huv
  rcases unit_cases u with rfl | rfl | ⟨a, b⟩ <;> rcases unit_cases v with rfl | rfl | ⟨c, d⟩
  · rfl
  · rw [branchRaw_zero, branchRaw_one] at huv; exact absurd huv hzp
  · rw [branchRaw_zero] at huv; exact absurd huv.symm (hin v c d).1
  · rw [branchRaw_zero, branchRaw_one] at huv; exact absurd huv.symm hzp
  · rfl
  · rw [branchRaw_one] at huv; exact absurd huv.symm (hin v c d).2
  · rw [branchRaw_zero] at huv; exact absurd huv (hin u a b).1
  · rw [branchRaw_one] at huv; exact absurd huv (hin u a b).2
  · rw [branchRaw_interior hg ht z a b, branchRaw_interior hg ht z c d] at huv
    have h1 := hinj (add_right_cancel (OnePoint.coe_injective huv))
    have hb : (0:ℝ) < 1 - u := by linarith
    have hd : (0:ℝ) < 1 - v := by linarith
    have h2 := Real.log_injOn_pos (div_pos a hb) (div_pos c hd) h1
    rw [div_eq_div_iff hb.ne' hd.ne'] at h2
    exact Subtype.ext (by linarith)

/-- The two ends of a transient branch, and its trace. -/
theorem planeBranch_facts {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (z : ℂ) :
    (planeBranch z e.sequence).start = pt z ∧ (planeBranch z e.sequence).finish = pole ∧
    (planeBranch z e.sequence).trace = insert (pt z) (insert pole (range fun s => pt (e.η s + z))) ∧
    (Function.Injective e.η → (∀ s, e.η s ≠ 0) → (planeBranch z e.sequence).Simple) := by
  rw [planeBranch_sequence hg ht z]
  refine ⟨?_, ?_, ?_, fun hi h0 => N4_5B.simple_ofRaw (branchRaw_injective hg ht z hi h0)⟩
  · rw [N4_3Rep.start_ofRaw, branchRaw_zero]
  · rw [N4_3Rep.finish_ofRaw, branchRaw_one]
  rw [N4_7Dim.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    rcases unit_cases u with rfl | rfl | ⟨a, b⟩
    · exact Or.inl (branchRaw_zero hg ht z)
    · exact Or.inr (Or.inl (branchRaw_one hg ht z))
    · exact Or.inr (Or.inr ⟨_, (branchRaw_interior hg ht z a b).symm⟩)
  · rintro (rfl | rfl | ⟨s, rfl⟩)
    · exact ⟨0, branchRaw_zero hg ht z⟩
    · exact ⟨1, branchRaw_one hg ht z⟩
    have hx := N24_5Ray.sig_pos s
    have hx1 := N24_5Ray.sig_lt_one s
    refine ⟨⟨N24_5Ray.sig s, hx.le, hx1.le⟩, ?_⟩
    rw [branchRaw_interior hg ht z (u := ⟨N24_5Ray.sig s, hx.le, hx1.le⟩) hx hx1]
    change pt (e.η (Real.log (N24_5Ray.sig s/(1 - N24_5Ray.sig s))) + z) = _
    rw [N24_5Ray.log_sig]

end IGBlueprint.Lib.N34_3
