import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Traversals

/-! 27.5 banks. Equal directed curves have matched tails. A self-touching line
has no injective clock on a long piece, so the matching step first passes to
short tails before the two fresh contacts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real unitInterval

namespace IGBlueprint.Lib.N27_5

open IGBlueprint.Lib.CurveBorel

/-- The affine clock of the tail starting at `a`. -/
def tailClock (a : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun r => ⟨a + (1 - a) * r, by
      have h1 := a.2.1
      have h2 := a.2.2
      have h3 := r.2.1
      have h4 := r.2.2
      constructor <;> nlinarith⟩, by fun_prop⟩

theorem tailClock_coe (a r : unitInterval) : (tailClock a r : ℝ) = a + (1 - a) * r := rfl

/-- A matching of two curves restricts to a matching of tails. -/
theorem exists_matched_tail {F G : RawCurve} (h : matchCost F G = 0) (a : unitInterval)
    (ha : (a : ℝ) < 1) :
    ∃ b : unitInterval, matchCost (F.comp (tailClock a)) (G.comp (tailClock b)) = 0 := by
  have he : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc F G e < 1 / ((n : ℝ) + 1) :=
    fun n => exists_mc_lt (by rw [h]; positivity)
  choose e he using he
  obtain ⟨b, -, φ, hφ, hb⟩ := (isCompact_univ (X := unitInterval)).tendsto_subseq
    (x := fun n => e n a) fun _ => mem_univ _
  refine ⟨b, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)⟩
  rw [zero_add]
  letI : MetricSpace Sph := sphMetric
  have huc : UniformContinuous (fun x : unitInterval => G x) :=
    CompactSpace.uniformContinuous_of_continuous G.continuous
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuous_iff.1 huc (ε / π) (by positivity)
  obtain ⟨n, hn1, hn2⟩ : ∃ n, dist (e (φ n) a) b < δ ∧ 1 / ((φ n : ℝ) + 1) < ε / 2 := by
    have h1 := (Metric.tendsto_nhds.1 hb) δ hδ
    have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact (h1.and (h2.eventually (gt_mem_nhds (half_pos hε)))).exists
  set f := e (φ n) with hf
  set c := f a with hc
  have hc1 : (c : ℝ) < 1 := by
    have h1 : f a < f 1 := f.strictMono (by exact_mod_cast ha)
    have h2 : f 1 = 1 := f.map_top
    rw [h2] at h1
    exact_mod_cast h1
  have hc0 : (0 : ℝ) < 1 - c := sub_pos.2 hc1
  have ha0 : (0 : ℝ) < 1 - a := sub_pos.2 ha
  have hmem (r : unitInterval) : ((f (tailClock a r) : ℝ) - c) / (1 - c) ∈ unitInterval := by
    have h1 : c ≤ f (tailClock a r) := f.monotone (by
      change (a : ℝ) ≤ a + (1 - a) * r
      nlinarith [r.2.1])
    have h2 : (c : ℝ) ≤ f (tailClock a r) := h1
    have h3 := (f (tailClock a r)).2.2
    exact ⟨div_nonneg (by linarith) hc0.le, (div_le_one hc0).2 (by linarith)⟩
  let g : unitInterval → unitInterval := fun r => ⟨_, hmem r⟩
  have hgf (r) : tailClock c (g r) = f (tailClock a r) := by
    apply Subtype.ext
    change (c : ℝ) + (1 - c) * (((f (tailClock a r) : ℝ) - c) / (1 - c)) = _
    rw [mul_div_cancel₀ _ hc0.ne']
    ring
  have gmono : StrictMono g := by
    intro x y hxy
    change ((f (tailClock a x) : ℝ) - c) / (1 - c) < ((f (tailClock a y) : ℝ) - c) / (1 - c)
    have h1 : tailClock a x < tailClock a y := by
      change (a : ℝ) + (1 - a) * x < a + (1 - a) * y
      have : (x : ℝ) < y := hxy
      nlinarith
    have h2 : (f (tailClock a x) : ℝ) < f (tailClock a y) := f.strictMono h1
    exact div_lt_div_of_pos_right (by linarith) hc0
  have gsurj : Function.Surjective g := by
    intro w
    set x := f.symm (tailClock c w) with hx
    have h1 : a ≤ x := by
      rw [hx, f.le_symm_apply, ← hc]
      change (c : ℝ) ≤ c + (1 - c) * w
      nlinarith [w.2.1]
    have h1' : (a : ℝ) ≤ x := h1
    have hr : ((x : ℝ) - a) / (1 - a) ∈ unitInterval :=
      ⟨div_nonneg (by linarith) ha0.le, (div_le_one ha0).2 (by linarith [x.2.2])⟩
    refine ⟨⟨_, hr⟩, ?_⟩
    have hx' : tailClock a ⟨_, hr⟩ = x := by
      apply Subtype.ext
      change (a : ℝ) + (1 - a) * (((x : ℝ) - a) / (1 - a)) = x
      rw [mul_div_cancel₀ _ ha0.ne']
      ring
    apply Subtype.ext
    change ((f (tailClock a ⟨_, hr⟩) : ℝ) - c) / (1 - c) = w
    rw [hx', hx, f.apply_symm_apply, tailClock_coe, div_eq_iff hc0.ne']
    ring
  refine (matchCost_le_mc _ _ (gmono.orderIsoOfSurjective g gsurj)).trans (mc_le _ _ _ fun r => ?_)
  change sdist (F (tailClock a r)) (G (tailClock b (g r))) ≤ ε
  have h1 : sdist (F (tailClock a r)) (G (f (tailClock a r))) ≤ ε / 2 :=
    (le_mc F G f _).trans ((he (φ n)).le.trans hn2.le)
  have h2 : sdist (G (f (tailClock a r))) (G (tailClock b (g r))) ≤ ε / 2 := by
    rw [← hgf]
    have hd : dist (tailClock c (g r)) (tailClock b (g r)) < δ := by
      refine lt_of_le_of_lt ?_ hn1
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, tailClock_coe,
        tailClock_coe, show (c : ℝ) + (1 - c) * (g r) - (b + (1 - b) * (g r))
          = (c - b) * (1 - g r) by ring, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(g r).2.2]
      · linarith [(g r).2.1]
    refine (sdist_le_dist _ _).trans ?_
    have h3 := (hG hd).le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ π / 2)
    refine h4.trans_eq ?_
    field_simp
  exact (sdist_triangle _ _ _).trans (by linarith)

theorem ofFun_eq_ofRaw (f : ℝ → Sph) (hf : ContinuousOn f unitInterval) :
    Curve.ofFun f = Curve.ofRaw ⟨fun r => f r, hf.domRestrict⟩ := by
  have h : ∃ p : RawCurve, ∀ u, p u = f u :=
    ⟨⟨fun r => f r, hf.domRestrict⟩, fun _ => rfl⟩
  unfold Curve.ofFun
  congr 1
  ext u
  exact Classical.epsilon_spec h u

/-- Two equal pieces with injective ends have equal tails inside any
neighbourhood of the two endpoints. -/
theorem piece_tail (u v : Passage) {u0 s v0 t d e : ℝ} (hus : u0 < s) (hvt : v0 < t)
    (hu : ContinuousOn u.pos (Icc u0 s)) (hv : ContinuousOn v.pos (Icc v0 t))
    (hd : 0 < d) (he : 0 < e) (uinj : InjOn u.pos (Icc (s - d) s))
    (vinj : InjOn v.pos (Icc (t - e) t)) (h : u.piece u0 s = v.piece v0 t) :
    ∃ u1 v1, u0 < u1 ∧ u1 < s ∧ s - d < u1 ∧ v0 < v1 ∧ v1 < t ∧ t - e < v1 ∧
      u.piece u1 s = v.piece v1 t := by
  have hcont (w : Passage) (a b : ℝ) (hab : a ≤ b) (hw : ContinuousOn w.pos (Icc a b)) :
      ContinuousOn (fun r : ℝ => pt (w.pos (a + (b - a) * r))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hw.comp (by fun_prop) fun r hr =>
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)
  have fc := hcont u u0 s hus.le hu
  have gc := hcont v v0 t hvt.le hv
  set F : RawCurve := ⟨fun r => pt (u.pos (u0 + (s - u0) * r)), fc.domRestrict⟩ with hF
  set G : RawCurve := ⟨fun r => pt (v.pos (v0 + (t - v0) * r)), gc.domRestrict⟩ with hG
  have hFG : matchCost F G = 0 := by
    refine matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact ?_)
    change Curve.ofRaw F = Curve.ofRaw G
    rw [hF, hG, ← ofFun_eq_ofRaw _ fc, ← ofFun_eq_ofRaw _ gc]
    exact h
  set e' := min e ((t - v0) / 2) with he'
  have he'0 : 0 < e' := lt_min he (by linarith)
  have he'e : e' ≤ e := min_le_left _ _
  have he'v : e' ≤ (t - v0) / 2 := min_le_right _ _
  have hend : u.pos s = v.pos t := by
    have h1 := congrArg Curve.finish h
    unfold Passage.piece at h1
    rw [ofFun_eq_ofRaw _ fc, ofFun_eq_ofRaw _ gc, N4_3Rep.finish_ofRaw,
      N4_3Rep.finish_ofRaw] at h1
    have h2 := OnePoint.coe_injective h1
    simpa using h2
  set w := v.pos (t - e') with hw
  have hwne : u.pos s ≠ w := by
    intro hh
    have h1 := vinj (x₁ := t - e') ⟨by linarith, by linarith⟩ (x₂ := t)
      ⟨by linarith, le_rfl⟩ (hw.symm.trans (hh.symm.trans hend))
    linarith
  obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.1 (hu s ⟨hus.le, le_rfl⟩)
    (dist (u.pos s) w) (dist_pos.2 hwne)
  set d' := min (min d (s - u0)) η / 2 with hd'
  have hm : 0 < min (min d (s - u0)) η := lt_min (lt_min hd (by linarith)) hη
  have hd'0 : 0 < d' := half_pos hm
  have hd'd : d' < d := lt_of_lt_of_le (half_lt_self hm)
    ((min_le_left _ _).trans (min_le_left _ _))
  have hd'u : d' < s - u0 := lt_of_lt_of_le (half_lt_self hm)
    ((min_le_left _ _).trans (min_le_right _ _))
  have hd'η : d' < η := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  have hsu : (0 : ℝ) < s - u0 := sub_pos.2 hus
  have htv : (0 : ℝ) < t - v0 := sub_pos.2 hvt
  have hamem : (s - d' - u0) / (s - u0) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hsu.le, (div_le_one hsu).2 (by linarith)⟩
  set a : unitInterval := ⟨_, hamem⟩ with haa
  have ha1 : (a : ℝ) < 1 := (div_lt_one hsu).2 (by linarith)
  have hau : u0 + (s - u0) * (a : ℝ) = s - d' := by
    change u0 + (s - u0) * ((s - d' - u0) / (s - u0)) = _
    rw [mul_div_cancel₀ _ hsu.ne']
    ring
  obtain ⟨b, hb⟩ := exists_matched_tail hFG a ha1
  set v1 := v0 + (t - v0) * (b : ℝ) with hv1
  have hb0 := b.2.1
  have hb1 := b.2.2
  have hv1t : v1 ≤ t := by rw [hv1]; nlinarith
  have hFa (r : unitInterval) : F (tailClock a r) =
      pt (u.pos (s - d' + (s - (s - d')) * r)) := by
    change pt (u.pos (u0 + (s - u0) * (a + (1 - a) * r))) = _
    rw [← hau]
    congr 2
    ring
  have hGb (r : unitInterval) : G (tailClock b r) = pt (v.pos (v1 + (t - v1) * r)) := by
    change pt (v.pos (v0 + (t - v0) * (b + (1 - b) * r))) = _
    rw [hv1]
    congr 2
    ring
  have hv1low : t - e' < v1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hmemr : (t - e' - v1) / (t - v1) ∈ unitInterval := by
      have h1 : (0 : ℝ) < t - v1 := by linarith
      exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩
    have h1 : pt w ∈ range (G.comp (tailClock b)) := by
      refine ⟨⟨_, hmemr⟩, ?_⟩
      have h2 : (0 : ℝ) < t - v1 := by linarith
      rw [ContinuousMap.comp_apply, hGb]
      change pt (v.pos (v1 + (t - v1) * ((t - e' - v1) / (t - v1)))) = _
      rw [mul_div_cancel₀ _ h2.ne', hw]
      congr 2
      ring
    obtain ⟨r, hr⟩ := N4_1.range_subset_of_matchCost (by rwa [matchCost_comm] at hb) h1
    rw [ContinuousMap.comp_apply, hFa] at hr
    have hr' := OnePoint.coe_injective hr
    have hr0 := r.2.1
    have hr1 := r.2.2
    have h2 := hnear (x := s - d' + (s - (s - d')) * r)
      ⟨by nlinarith, by nlinarith⟩ (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> nlinarith)
    rw [hr', dist_comm] at h2
    exact lt_irrefl _ h2
  have hv1lt : v1 < t := by
    refine lt_of_le_of_ne hv1t fun hcon => ?_
    have h1 : F (tailClock a 0) ∈ range (G.comp (tailClock b)) :=
      N4_1.range_subset_of_matchCost hb ⟨0, rfl⟩
    obtain ⟨r, hr⟩ := h1
    rw [ContinuousMap.comp_apply, hGb, hFa, hcon] at hr
    have h2 := OnePoint.coe_injective hr
    simp only [sub_self, zero_mul, add_zero, Set.Icc.coe_zero, mul_zero] at h2
    have h3 := uinj (x₁ := s - d') ⟨by linarith, by linarith⟩ (x₂ := s)
      ⟨by linarith, le_rfl⟩ (h2.symm.trans hend.symm)
    linarith
  refine ⟨s - d', v1, by linarith, by linarith, by linarith, by linarith, hv1lt,
    by linarith, ?_⟩
  have fc1 := hcont u (s - d') s (by linarith) (hu.mono (Icc_subset_Icc_left (by linarith)))
  have gc1 := hcont v v1 t hv1t (hv.mono (Icc_subset_Icc_left (by linarith)))
  unfold Passage.piece
  rw [ofFun_eq_ofRaw _ fc1, ofFun_eq_ofRaw _ gc1]
  have key : ∀ f g : RawCurve, (∀ r, f r = F.comp (tailClock a) r) →
      (∀ r, g r = G.comp (tailClock b) r) → matchCost f g = 0 := fun f g hf hg => by
    rw [ContinuousMap.ext hf, ContinuousMap.ext hg]
    exact hb
  exact Quot.sound (key _ _ (fun r => (hFa r).symm) (fun r => (hGb r).symm))

end IGBlueprint.Lib.N27_5
