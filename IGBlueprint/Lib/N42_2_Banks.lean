import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N42_2_Permits
import IGBlueprint.Lib.N42_2_InnerWordMeas
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N27_3GeoHeights
import IGBlueprint.Lib.N7_4TwoSideUp
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N19_2Geo

/-! At a live finite stop with an interior tip, the two extreme tests give the cumulative
weights of the tip word: legal everywhere, and at least the avoidance value on the part of each
ray which is read from the old trace. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib N42_1RayProfile

theorem cum_eventually_eq (w : Word) (s : Side) (d : ℝ) :
    ∀ᶠ d' in 𝓝[>] d, w.cum s d' = w.cum s d := by
  have h : ∀ᶠ d' in 𝓝[>] d, ∀ i : Fin (w.atSide s).length,
      (|((w.atSide s).get i).1| ≤ d' ↔ |((w.atSide s).get i).1| ≤ d) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : |((w.atSide s).get i).1| ≤ d
    · filter_upwards [self_mem_nhdsWithin] with d' hd'
      exact iff_of_true (hi.trans (le_of_lt hd')) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hi))] with d' hd'
      exact iff_of_false (not_le.2 hd') hi
  filter_upwards [h] with d' hd'
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => by simp only [hd' i]

theorem cum_of_generic (w : Word) (s : Side) {F : Set ℝ} (hF : F.Finite) (d : ℝ)
    (P : ℝ → Prop) (h : ∀ d' > d, d' ∉ F → P (w.cum s d')) : P (w.cum s d) := by
  have h1 : ∀ᶠ d' in 𝓝[>] d, d' ∉ F := by
    have : (F \ {d})ᶜ ∈ 𝓝 d := (hF.diff).isClosed.compl_mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with d' h2 h3 h4
    exact h2 ⟨h4, ne_of_gt h3⟩
  obtain ⟨d', h2, h3, h4⟩ :=
    (h1.and ((cum_eventually_eq w s d).and self_mem_nhdsWithin)).exists
  rw [← h3]
  exact h d' h4 h2

theorem real_mem_closure_half (u : ℝ) : realPt u ∈ closure half := by
  have h : (u : ℂ) ∈ closure H := by
    show (u : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h, rfl⟩

theorem marks_finite (w : Word) : w.marks.Finite := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact ((finite_range _).union (finite_range _)).insert _

theorem sites_finite (w : Word) (s : Side) : (w.sites s).Finite := by
  refine ((w.atSide s).toFinset.image Prod.fst).finite_toSet.subset ?_
  rintro x ⟨a, ha⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, a), List.mem_toFinset.2 ha, rfl⟩)

theorem sum_get (l : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map l f

theorem cum_eq_map (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum :=
  sum_get (w.atSide s) fun p => if |p.1| ≤ r then p.2 else 0

theorem turn_cum (c : SwitchState) (k θ : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (c.turn k θ).cum s r = c.w.cum s r + s.sign*((θ-c.last)*chi k/lam k) := by
  have h : (c.turn k θ).atSide s = (0, s.sign*((θ-c.last)*chi k/lam k)) :: c.w.atSide s := by
    cases s
    · show (0, -((θ-c.last)*chi k/lam k)) :: c.w.left
        = (0, (-1:ℝ)*((θ-c.last)*chi k/lam k)) :: c.w.left
      rw [neg_one_mul]
    · show (0, (θ-c.last)*chi k/lam k) :: c.w.right
        = (0, (1:ℝ)*((θ-c.last)*chi k/lam k)) :: c.w.right
      rw [one_mul]
  rw [cum_eq_map, cum_eq_map, h, List.map_cons, List.sum_cons, abs_zero, if_pos hr, add_comm]

theorem banks_of_geometry (K : ℝ) (hK : 4 < K) (b : Steps) (u : BoundaryPlan)
    (hperm : b.permits (dual K) (both422 u)) (c : Outward)
    (hL : N42_1LiveChart.LiveChart c.state.toCursor)
    (hP : N42_1RayProfile.Profile c.state.toCursor) (ho : c.state.w.ordered)
    (hh : c.heights (dual K) b (both422 u))
    (hfin : c.state.past.finish ∈ half) : banks422 K c := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 2 < t ∧ K = t^2 := by
    refine ⟨√K, ?_, (Real.sq_sqrt (by linarith)).symm⟩
    have : √4 < √K := Real.sqrt_lt_sqrt (by norm_num) hK
    rwa [show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have ht0 : 0 < t := by linarith
  have ht4 : 4 < t^2 := by nlinarith
  have hπ := Real.pi_pos
  have hsq : √(dual (t^2)) = 4/t := by
    rw [dual, Real.sqrt_div (by norm_num), Real.sqrt_sq ht0.le,
      show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlamk : lam (dual (t^2)) = π*t/4 := by
    show π / √(dual (t^2)) = _
    rw [hsq]
    field_simp
  have hlamK : lam (t^2) = π/t := by
    show π / √(t^2) = _
    rw [Real.sqrt_sq ht0.le]
  have hchi : chi (dual (t^2)) = t/2 - 2/t := by
    show 2/√(dual (t^2)) - √(dual (t^2))/2 = _
    rw [hsq]
    field_simp
    ring
  have hlamk0 : 0 < lam (dual (t^2)) := by rw [hlamk]; positivity
  have hlamK0 : 0 < lam (t^2) := by rw [hlamK]; positivity
  have havk : avoid (dual (t^2)) = 8/t^2 - 2 := by
    unfold avoid dual
    ring
  have havK : avoid (t^2) = t^2/2 - 2 := rfl
  have I1 : lam (dual (t^2))*(1+avoid (dual (t^2))) + 3*π/2*chi (dual (t^2))
      = lam (t^2)*(1+avoid (t^2)) := by
    rw [hlamk, hlamK, hchi, havk, havK]
    field_simp
    ring
  have I2 : lam (dual (t^2))*(avoid (dual (t^2)) - 1) + 3*π/2*chi (dual (t^2))
      = -lam (t^2) := by
    rw [hlamk, hlamK, hchi, havk]
    field_simp
    ring
  have havK2 : -2 < avoid (t^2) := by
    rw [havK]
    linarith
  set k := dual (t^2) with hk
  set L := c.state.last with hLd
  set tip := c.tipWord (t^2) with htip
  have htipv : tip = (angleSteps (t^2) L c.state.w).word (t^2) 0 0 := rfl
  have htipo : tip.ordered := by
    rw [htipv]
    exact N5_2.word_ordered _ _ _ _
  set F0 : Set ℝ := tip.marks ∪ ((angleSteps (t^2) L c.state.w).changes : Set ℝ) with hF0
  have hF0f : F0.Finite := (marks_finite _).union (Finset.finite_toSet _)
  -- the two height readings
  have htiph : ∀ y ∉ F0, tip.heights (t^2) y = (angleSteps (t^2) L c.state.w).value y := by
    intro y hy
    rw [hF0, mem_union, not_or] at hy
    have := N27_3.word_heights_at (angleSteps_valid (t^2) L c.state.w) (k := t^2)
      (by positivity) 0 0 (u := y) (by rw [← htipv]; exact hy.1) (by simpa using hy.2)
    rw [← htipv] at this
    simpa using this
  have hid : ∀ (s : Side) (d : ℝ), 0 < d → s.sign*d ∉ F0 →
      s.opp.sign*d⁻¹ ∉ c.state.w.marks →
      lam (t^2)*(1+tip.cum s d)
        = lam k*(1+c.state.w.cum s.opp d⁻¹) + (π + s.sign*L)*chi k := by
    intro s d hd h1 h2
    have e1 := N14_1.heights_of_unmarked_cum htipo (t^2) (x := s.sign*d)
      (fun h => h1 (Or.inl h))
    have e2 := N14_1.heights_of_unmarked_cum ho k (x := s.opp.sign*d⁻¹) h2
    rw [htiph _ h1] at e1
    have hval : (angleSteps (t^2) L c.state.w).value (s.sign*d)
        = -(c.state.w.heights k (-(s.sign*d)⁻¹) + -L*chi k) +
          (if s.sign*d < 0 then -(π*chi k) else π*chi k) := rfl
    have hx : -(s.sign*d)⁻¹ = s.opp.sign*d⁻¹ := by
      cases s
      · show -((-1:ℝ)*d)⁻¹ = (1:ℝ)*d⁻¹
        rw [neg_one_mul, inv_neg, neg_neg, one_mul]
      · show -((1:ℝ)*d)⁻¹ = (-1:ℝ)*d⁻¹
        rw [one_mul, neg_one_mul]
    rw [hval, hx, e2] at e1
    have hdi : 0 < d⁻¹ := inv_pos.2 hd
    cases s with
    | left =>
      have n1 : (-1:ℝ)*d < 0 := by linarith
      have n2 : ¬ (1:ℝ)*d⁻¹ < 0 := by linarith
      change (-((if (1:ℝ)*d⁻¹ < 0 then -lam k*(1+c.state.w.cum .left |(1:ℝ)*d⁻¹|)
            else lam k*(1+c.state.w.cum .right |(1:ℝ)*d⁻¹|)) + -L*chi k) +
          (if (-1:ℝ)*d < 0 then -(π*chi k) else π*chi k)
        = if (-1:ℝ)*d < 0 then -lam (t^2)*(1+tip.cum .left |(-1:ℝ)*d|)
            else lam (t^2)*(1+tip.cum .right |(-1:ℝ)*d|)) at e1
      rw [if_neg n2, if_pos n1, if_pos n1, one_mul, neg_one_mul, abs_neg, abs_of_pos hd,
        abs_of_pos hdi] at e1
      show lam (t^2)*(1+tip.cum .left d)
        = lam k*(1+c.state.w.cum .right d⁻¹) + (π + (-1:ℝ)*L)*chi k
      linear_combination e1
    | right =>
      have n1 : ¬ (1:ℝ)*d < 0 := by linarith
      have n2 : (-1:ℝ)*d⁻¹ < 0 := by linarith
      change (-((if (-1:ℝ)*d⁻¹ < 0 then -lam k*(1+c.state.w.cum .left |(-1:ℝ)*d⁻¹|)
            else lam k*(1+c.state.w.cum .right |(-1:ℝ)*d⁻¹|)) + -L*chi k) +
          (if (1:ℝ)*d < 0 then -(π*chi k) else π*chi k)
        = if (1:ℝ)*d < 0 then -lam (t^2)*(1+tip.cum .left |(1:ℝ)*d|)
            else lam (t^2)*(1+tip.cum .right |(1:ℝ)*d|)) at e1
      rw [if_pos n2, if_neg n1, if_neg n1, one_mul, neg_one_mul, abs_neg, abs_of_pos hd,
        abs_of_pos hdi] at e1
      show lam (t^2)*(1+tip.cum .right d)
        = lam k*(1+c.state.w.cum .left d⁻¹) + (π + (1:ℝ)*L)*chi k
      linear_combination -e1
  -- the part of a ray of the old chart which is read from the trace
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hcc : ContinuousOn c.state.chart (closure half) := hL.continuous
  have hrt : ∀ l : Filter ℝ, ∀ a : ℝ, Tendsto (fun x : ℝ => realPt x) (𝓝 a)
      (𝓝[closure half] (realPt a)) := fun _ a =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrc.tendsto a)
      (Eventually.of_forall real_mem_closure_half)
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), c.state.chart (realPt x) ∈ half := by
    have h0 : c.state.chart (realPt 0) = c.state.past.finish := hL.tip
    have h1 : Tendsto (fun x : ℝ => c.state.chart (realPt x)) (𝓝 0)
        (𝓝 (c.state.chart (realPt 0))) :=
      (hcc (realPt 0) (real_mem_closure_half 0)).tendsto.comp (hrt ⊤ 0)
    rw [h0] at h1
    exact h1.eventually (N17_2Far.isOpen_half.mem_nhds hfin)
  have htrace : IsClosed c.state.past.trace := by
    exact (N19_2.isCompact_trace _).isClosed
  have hfar : ∃ M : ℝ, ∀ x : ℝ, M < |x| → c.state.chart (realPt x) ∉ c.state.past.trace := by
    have hp : pole ∈ closure half := by
      refine mem_closure_of_tendsto
        (N8_2Arc.tendsto_realPt_pole (l := atTop) (f := fun n : ℝ => n) tendsto_abs_atTop_atTop)
        ?_ |> fun h => by rwa [closure_closure] at h
      exact Eventually.of_forall real_mem_closure_half
    have h1 : Tendsto (fun x : ℝ => realPt x) (comap (fun x : ℝ => |x|) atTop)
        (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (N8_2Arc.tendsto_realPt_pole (f := fun x : ℝ => x) tendsto_comap)
        (Eventually.of_forall real_mem_closure_half)
    have h2 := (hcc pole hp).tendsto.comp h1
    rw [show c.state.chart pole = pole from hL.infinity] at h2
    have h3 := h2.eventually (htrace.isOpen_compl.mem_nhds hL.finitePast)
    rw [eventually_comap, eventually_atTop] at h3
    obtain ⟨M, hM⟩ := h3
    exact ⟨M, fun x hx => hM |x| hx.le x rfl⟩
  have hbanks : ∀ s : Side, ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ s.ray, |x| < R → c.state.chart (realPt x) ∈ c.state.past.trace) ∧
      (∀ x ∈ s.ray, R < |x| → c.state.chart (realPt x) ∉ c.state.past.trace) := by
    intro s
    set S := {x : ℝ | x ∈ s.ray ∧ c.state.chart (realPt x) ∈ c.state.past.trace} with hS
    obtain ⟨M, hM⟩ := hfar
    have hbdd : BddAbove (abs '' S) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      exact hM x (not_le.1 h) hx.2
    obtain ⟨x0, hx0r, hx0t⟩ : ∃ x ∈ s.ray, c.state.chart (realPt x) ∈ c.state.past.trace := by
      obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 hnear
      have hx : s.sign*(e/2) ∈ s.ray := by
        show 0 < s.sign*(s.sign*(e/2))
        cases s <;> simp [Side.sign, he]
      have hin : c.state.chart (realPt (s.sign*(e/2))) ∈ half := by
        refine hb ?_
        rw [Real.dist_0_eq_abs, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign],
          one_mul, abs_of_pos (half_pos he)]
        exact half_lt_self he
      refine ⟨_, hx, ?_⟩
      by_contra hn
      obtain ⟨y, -, hy, -⟩ := hP.2.2.1 s _ hx hn
      exact N15_6P.realPt_not_half y (hy ▸ hin)
    have hx0 : x0 ≠ 0 := by
      intro h
      have : 0 < s.sign*x0 := hx0r
      simp [h] at this
    have hne : (abs '' S).Nonempty := ⟨_, x0, ⟨hx0r, hx0t⟩, rfl⟩
    refine ⟨sSup (abs '' S), ?_, ?_, ?_⟩
    · exact (abs_pos.2 hx0).trans_le (le_csSup hbdd ⟨x0, ⟨hx0r, hx0t⟩, rfl⟩)
    · intro x hx hlt
      obtain ⟨_, ⟨x', hx', rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hlt
      by_contra hn
      exact (hP.2.2.2 s x x' hx hx'.1 h hn).1 hx'.2
    · intro x hx hlt hm
      exact absurd (le_csSup hbdd ⟨x, ⟨hx, hm⟩, rfl⟩) (not_le.2 hlt)
  -- generic points
  have hgen : ∀ s : Side, ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ s.opp.ray, R < |x| → c.state.chart (realPt x) ∉ c.state.past.trace) ∧
      ∃ F : Set ℝ, F.Finite ∧ ∀ d : ℝ, 0 < d → d ∉ F →
        -2 < tip.cum s d ∧ (d⁻¹ < R → avoid (t^2) ≤ tip.cum s d) := by
    intro s
    obtain ⟨R, hR, hin, hout⟩ := hbanks s.opp
    refine ⟨R, hR, hout, ?_⟩
    set B : Set ℝ := {x : ℝ | x ∈ s.opp.ray ∧ c.state.chart (realPt x) ∉ c.state.past.trace ∧
      c.state.chart (realPt x) ∈ realPt '' (b.changes : Set ℝ)} with hB
    have hBf : B.Finite := by
      refine Set.Finite.of_finite_image (f := fun x => c.state.chart (realPt x))
        ((b.changes.finite_toSet.image realPt).subset ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2.2
      · intro x hx x' hx' he
        have habs : |x| = |x'| := by
          rcases lt_trichotomy |x| |x'| with h | h | h
          · have := (hP.2.2.2 s.opp x x' hx.1 hx'.1 h hx.2.1).2
            exact absurd this (by
              rw [show c.state.chart (realPt x) = c.state.chart (realPt x') from he]
              exact lt_irrefl _)
          · exact h
          · have := (hP.2.2.2 s.opp x' x hx'.1 hx.1 h hx'.2.1).2
            exact absurd this (by
              rw [show c.state.chart (realPt x) = c.state.chart (realPt x') from he]
              exact lt_irrefl _)
        have h1 : 0 < s.opp.sign*x := hx.1
        have h2 : 0 < s.opp.sign*x' := hx'.1
        have h3 : |s.opp.sign*x| = |s.opp.sign*x'| := by rw [abs_mul, abs_mul, habs]
        rw [abs_of_pos h1, abs_of_pos h2] at h3
        exact mul_left_cancel₀ (by cases s <;> simp [Side.opp, Side.sign]) h3
    set G : Set ℝ := c.state.w.marks ∪ (c.state.turn k (s.sign*(π/2))).sites s.opp ∪ B with hG
    have hGf : G.Finite := ((marks_finite _).union (sites_finite _ _)).union hBf
    have hinj1 : Function.Injective fun d : ℝ => s.sign*d :=
      mul_right_injective₀ (by cases s <;> simp [Side.sign])
    have hinj2 : Function.Injective fun d : ℝ => s.opp.sign*d⁻¹ :=
      (mul_right_injective₀ (by cases s <;> simp [Side.opp, Side.sign])).comp inv_injective
    refine ⟨(fun d : ℝ => s.sign*d) ⁻¹' F0 ∪ (fun d : ℝ => s.opp.sign*d⁻¹) ⁻¹' G,
      (hF0f.preimage hinj1.injOn).union (hGf.preimage hinj2.injOn), fun d hd hdF => ?_⟩
    rw [mem_union, not_or] at hdF
    obtain ⟨h1, h2⟩ := hdF
    change s.sign*d ∉ F0 at h1
    change s.opp.sign*d⁻¹ ∉ G at h2
    rw [hG, mem_union, mem_union, not_or, not_or] at h2
    obtain ⟨⟨h2, h3⟩, h4⟩ := h2
    set x := s.opp.sign*d⁻¹ with hx
    have hdi : 0 < d⁻¹ := inv_pos.2 hd
    have habs : |x| = d⁻¹ := by
      rw [hx, abs_mul, show |s.opp.sign| = 1 by cases s <;> simp [Side.opp, Side.sign], one_mul,
        abs_of_pos hdi]
    have hxr : x ∈ s.opp.ray := by
      show 0 < s.opp.sign*(s.opp.sign*d⁻¹)
      cases s <;> simp [Side.opp, Side.sign, hd]
    have hI := hid s d hd h1 h2
    have htest : test422 (s.sign*(π/2)) ∈ both422 u := by
      unfold both422
      cases s <;> simp [Side.sign, neg_div]
    have hsg : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    have hss : s.sign*s.sign = 1 := by cases s <;> simp [Side.sign]
    have hnear' : c.state.chart (realPt x) ∈ c.state.past.trace →
        avoid (t^2) ≤ tip.cum s d := by
      intro hm
      have h5 := hh.2 _ htest s.opp x hxr h3 hm
      rw [habs, turn_cum _ _ _ _ hdi.le] at h5
      change avoid k ≤ c.state.w.cum s.opp d⁻¹ +
        s.opp.sign*((s.sign*(π/2)-L)*chi k/lam k) at h5
      have e : lam k*(s.opp.sign*((s.sign*(π/2)-L)*chi k/lam k))
          = (s.sign*L - π/2)*chi k := by
        rw [hsg, show lam k*(-s.sign*((s.sign*(π/2)-L)*chi k/lam k))
            = -s.sign*((s.sign*(π/2)-L)*chi k) by field_simp]
        linear_combination (-(π/2)*chi k)*hss
      have h6 := mul_le_mul_of_nonneg_left h5 hlamk0.le
      rw [mul_add, e] at h6
      have h7 : lam (t^2)*(1+avoid (t^2)) ≤ lam (t^2)*(1+tip.cum s d) := by
        rw [hI, ← I1]
        linarith
      have := le_of_mul_le_mul_left h7 hlamK0
      linarith
    have hfar' : c.state.chart (realPt x) ∉ c.state.past.trace → -2 < tip.cum s d := by
      intro hn
      obtain ⟨y, hyr, hy, -⟩ := hP.2.2.1 s.opp x hxr hn
      change c.state.chart (realPt x) = realPt y at hy
      have hyb : y ∉ b.changes := fun hmem => h4 ⟨hxr, hn, y, hmem, hy.symm⟩
      have h5 := hh.1 x h2 y hyb hy (hy ▸ hn)
      change c.state.w.heights k x - L*chi k = b.value y at h5
      have h6 := hperm _ htest s.opp y hyr hyb
      change avoid k - 2 < -1 + s.opp.sign*(b.value y + (s.sign*(π/2))*chi k)/lam k at h6
      have h7 : lam k*(avoid k - 1) < s.opp.sign*(b.value y + (s.sign*(π/2))*chi k) := by
        have h8 : avoid k - 1 < s.opp.sign*(b.value y + (s.sign*(π/2))*chi k)/lam k := by
          linarith
        rw [lt_div_iff₀ hlamk0] at h8
        linarith
      have e : s.opp.sign*(b.value y + (s.sign*(π/2))*chi k)
          = -(s.sign*b.value y) - π/2*chi k := by
        rw [hsg]
        linear_combination (-(π/2)*chi k)*hss
      rw [e] at h7
      have e2 := N14_1.heights_of_unmarked_cum ho k (x := x) h2
      have e3 : c.state.w.heights k x = s.opp.sign*(lam k*(1+c.state.w.cum s.opp d⁻¹)) := by
        rw [e2, habs]
        have hsgn : (x < 0 ↔ s.opp = .left) := by
          rw [hx]
          cases s
          · show (1:ℝ)*d⁻¹ < 0 ↔ Side.right = Side.left
            exact iff_of_false (by linarith) (by simp)
          · show (-1:ℝ)*d⁻¹ < 0 ↔ Side.left = Side.left
            exact iff_of_true (by linarith) rfl
        cases s
        · change (if x < 0 then _ else _) = (1:ℝ)*(lam k*(1+c.state.w.cum .right d⁻¹))
          rw [if_neg (fun h => by simpa [Side.opp] using hsgn.1 h), one_mul]
        · change (if x < 0 then _ else _) = (-1:ℝ)*(lam k*(1+c.state.w.cum .left d⁻¹))
          rw [if_pos (hsgn.2 rfl), neg_one_mul, neg_mul]
      rw [e3, hsg] at h5
      have h9 : lam k*(1+c.state.w.cum s.opp d⁻¹) = -(s.sign*b.value y) - s.sign*L*chi k := by
        linear_combination (-s.sign)*h5 -
          (lam k*(1+c.state.w.cum s.opp d⁻¹))*hss
      have h10 : lam (t^2)*(-1) < lam (t^2)*(1+tip.cum s d) := by
        rw [hI, h9, mul_neg_one, ← I2]
        linarith
      have := lt_of_mul_lt_mul_left h10 hlamK0.le
      linarith
    have hnear'' : d⁻¹ < R → avoid (t^2) ≤ tip.cum s d := fun hlt =>
      hnear' (hin x hxr (by rw [habs]; exact hlt))
    refine ⟨?_, hnear''⟩
    by_cases hm : c.state.chart (realPt x) ∈ c.state.past.trace
    · exact havK2.trans_le (hnear' hm)
    · exact hfar' hm
  refine ⟨⟨htipo, fun s r hr => ?_⟩, fun s => ?_⟩
  · obtain ⟨R, -, -, F, hF, h⟩ := hgen s
    exact cum_of_generic tip s hF r (fun q => -2 < q) fun d hd hdF =>
      (h d (hr.trans_lt hd) hdF).1
  · obtain ⟨R, hR, hout, F, hF, h⟩ := hgen s
    refine ⟨R⁻¹, inv_pos.2 hR, fun d hd => ?_, fun d hd => ?_⟩
    · have hdi : 0 < d⁻¹ := inv_pos.2 hd.1
      have e : exchange (realPt (s.sign*d)) = realPt (s.opp.sign*d⁻¹) :=
        N7_4.exchange_realPt_sign hd.1
      rw [e]
      refine hout _ ?_ ?_
      · show 0 < s.opp.sign*(s.opp.sign*d⁻¹)
        cases s <;> simp [Side.opp, Side.sign, hd.1]
      · rw [abs_mul, show |s.opp.sign| = 1 by cases s <;> simp [Side.opp, Side.sign], one_mul,
          abs_of_pos hdi]
        exact (lt_inv_comm₀ hd.1 hR).1 hd.2
    · refine cum_of_generic tip s hF d (fun q => avoid (t^2) ≤ q) fun d' hd' hdF => ?_
      have h0 : 0 < d' := (inv_pos.2 hR).trans (hd.trans_lt hd')
      exact (h d' h0 hdF).2 ((inv_lt_comm₀ h0 hR).2 (hd.trans_lt hd'))

end IGBlueprint.Lib.N42_2
