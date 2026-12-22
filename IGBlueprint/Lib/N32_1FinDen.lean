import IGBlueprint.Lib.N32_1FinOrd

/-!
# Node 32.1: points between two seeds and far from a seed

`Lf`, `Rt`: the open regions on the two sides of the pair of rays from `v`. The ray of the angle `π/2` is in the closure of
`Rt` and the opposite one in the closure of `Lf`, except for the common points (`rt_closure`, `lf_closure`).
`betweenStep`, `farStep`: the steps `BetweenStep` and `FarStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v w : ℂ} {d : ℤ} {r : ℝ}

/-- The region on the left of the pair of rays from `v`. -/
def Lf (e e' : ℂ → PlaneRay) (d : ℤ) (v : ℂ) : Set ℂ :=
  (fun a => Complex.exp a + v) '' (upSet (line (e v) 0) ∩ downSet (line (e' v) (0 + 1 - d)))

/-- The region on the right. -/
def Rt (e e' : ℂ → PlaneRay) (d : ℤ) (v : ℂ) : Set ℂ :=
  (fun a => Complex.exp a + v) '' (upSet (line (e' v) (0 + 1 - d)) ∩ downSet (line (e v) (0 + 1)))

theorem open_shift (v : ℂ) : IsOpenMap fun a : ℂ => Complex.exp a + v :=
  (Homeomorph.addRight v).isOpenMap.comp Complex.isOpenMap_exp

theorem open_lf (W : World k e e' S) (hv : v ∈ S) (d : ℤ) : IsOpen (Lf e e' d v) :=
  open_shift v _ ((properLine (W.nL v hv) _).sides.1.inter (properLine (W.nR v hv) _).sides.2.1)

theorem open_rt (W : World k e e' S) (hv : v ∈ S) (d : ℤ) : IsOpen (Rt e e' d v) :=
  open_shift v _ ((properLine (W.nR v hv) _).sides.1.inter (properLine (W.nL v hv) _).sides.2.1)

theorem lt_of_lf (W : World k e e' S) (hw : w ∈ S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (h : w ∈ Lf e e' d v) :
    Lt e w v := by
  obtain ⟨a, ha, rfl⟩ := h
  have hne : Complex.exp a + v ≠ v := fun h => Complex.exp_ne_zero a (by simp at h)
  exact ⟨hne, (region W hw hv hne hd 0).1.2 ⟨a, ha, rfl⟩⟩

theorem lt_of_rt (W : World k e e' S) (hw : w ∈ S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (h : w ∈ Rt e e' d v) :
    Lt e v w := by
  obtain ⟨a, ha, rfl⟩ := h
  have hne : Complex.exp a + v ≠ v := fun h => Complex.exp_ne_zero a (by simp at h)
  have h1 := (region W hw hv hne hd 0).2.2 ⟨a, ha, rfl⟩
  exact (antiStep k e e' S W v hv _ hw hne.symm).2 fun h => (idx_one W hw hv hne 0).1 h1 h.2

theorem lf_of_lt (W : World k e e' S) (hw : w ∈ S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (h : Lt e w v) :
    w ∈ Lf e e' d v := by
  obtain ⟨a, ha, h1⟩ := (region W hw hv h.1 hd 0).1.1 h.2
  exact ⟨a, ha, h1⟩

theorem rt_of_lt (W : World k e e' S) (hw : w ∈ S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (h : Lt e v w) :
    w ∈ Rt e e' d v := by
  have h0 := (antiStep k e e' S W v hv w hw h.1).1 h
  have h2 := (idx_one W hw hv h.1.symm 0).2 fun h3 => h0 ⟨h.1.symm, h3⟩
  obtain ⟨a, ha, h1⟩ := (region W hw hv h.1.symm hd 0).2.1 h2
  exact ⟨a, ha, h1⟩

/-- The ray of the first angle bounds the right region. -/
theorem rt_closure (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
    (h : line (e v) (0 + 1) r ∉ range (line (e' v) (0 + 1 - d))) : pth e v r ∈ closure (Rt e e' d v) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  have h0 := (properLine nL (0 + 1)).subset_closure_sides (mem_range_self r)
  have h1 : line (e v) (0 + 1) r ∈ upSet (line (e' v) (0 + 1 - d)) := by
    have h2 : line (e v) (0 + 1) r ∈ upSet (line (e' v) (0 + 1 - d)) ∪ downSet (line (e' v) (0 + 1 - d)) := by
      rw [(properLine nR _).sides.2.2.2.1]; exact h
    exact h2.resolve_right fun h3 => not_down_up nR h3
      (closure_mono (up_sub (properLine nR _) (properLine nL _) (sand hd 0).2) h0.1)
  have h2 := (properLine nR (0 + 1 - d)).sides.1.inter_closure ⟨h1, h0.2⟩
  have h3 : pth e v r = Complex.exp (line (e v) (0 + 1) r) + v := (exp_line nL _ r).symm
  rw [h3]
  exact map_mem_closure (f := fun a => Complex.exp a + v) (by fun_prop) h2 (mapsTo_image _ _)

/-- The ray of the opposite angle bounds the left region. -/
theorem lf_closure (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
    (h : line (e' v) (0 + 1 - d) r ∉ range (line (e v) 0)) : pth e' v r ∈ closure (Lf e e' d v) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  have h0 := (properLine nR (0 + 1 - d)).subset_closure_sides (mem_range_self r)
  have h1 : line (e' v) (0 + 1 - d) r ∈ upSet (line (e v) 0) := by
    have h2 : line (e' v) (0 + 1 - d) r ∈ upSet (line (e v) 0) ∪ downSet (line (e v) 0) := by
      rw [(properLine nL _).sides.2.2.2.1]; exact h
    exact h2.resolve_right fun h3 => not_down_up nL h3
      (closure_mono (up_sub (properLine nL _) (properLine nR _) (sand hd 0).1) h0.1)
  have h2 := (properLine nL 0).sides.1.inter_closure ⟨h1, h0.2⟩
  have h3 : pth e' v r = Complex.exp (line (e' v) (0 + 1 - d) r) + v := (exp_line nR _ r).symm
  rw [h3]
  exact map_mem_closure (f := fun a => Complex.exp a + v) (by fun_prop) h2 (mapsTo_image _ _)

/-- An open set which meets the closure of an open set contains points of a dense set in it. -/
theorem dense_meet {A O O' : Set ℂ} (hA : Dense A) (hO : IsOpen O) (hO' : IsOpen O') {q : ℂ} (h : q ∈ O)
    (h' : q ∈ closure O') : ∃ w ∈ A, w ∈ O ∧ w ∈ O' := by
  obtain ⟨p, hp⟩ := mem_closure_iff.1 h' O hO h
  obtain ⟨w, hw, hwA⟩ := hA.inter_open_nonempty _ (hO.inter hO') ⟨p, hp⟩
  exact ⟨w, hwA, hw⟩

theorem open_far (ρ : ℝ) : IsOpen {q : ℂ | ρ < ‖q‖} := isOpen_lt continuous_const continuous_norm

/-- **Step `FarStep`.** -/
theorem farStep : FarStep := by
  intro k e e' S W A hAS hA v hv ρ
  obtain ⟨d, hd⟩ := W.alt v hv
  have nR := W.nR v hv
  have nL := W.nL v hv
  have far : ∀ {x : ℝ → ℂ}, Ridge x v → ∃ T, ∀ r ≥ T, ρ < ‖x r‖ := fun hx =>
    eventually_atTop.1 ((tendsto_norm_cobounded_atTop.comp hx.top).eventually_gt_atTop ρ)
  obtain ⟨T, hT⟩ := far (W.ridge hv)
  obtain ⟨T', hT'⟩ := far (W.sw.ridge hv)
  obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := not_subset.1 (W.sw.noRun hv hv _ (properLine nL (0 + 1)).cont (prj_line nL _ v)
    (0 + 1 - d) T (T + 1) (by linarith))
  obtain ⟨_, ⟨r', hr', rfl⟩, h1'⟩ := not_subset.1 (W.noRun hv hv _ (properLine nR (0 + 1 - d)).cont (prj_line nR _ v)
    0 T' (T' + 1) (by linarith))
  obtain ⟨w, hw, h2, h3⟩ := dense_meet hA (open_far ρ) (open_rt W hv d) (hT r hr.1) (rt_closure W hv hd h1)
  obtain ⟨u, hu, h4, h5⟩ := dense_meet hA (open_far ρ) (open_lf W hv d) (hT' r' hr'.1) (lf_closure W hv hd h1')
  exact ⟨u, hu, w, hw, h4, h2, lt_of_lf W (hAS hu) hv hd h5, lt_of_rt W (hAS hw) hv hd h3⟩

/-- A path which does not run in a closed set leaves it for an interval. -/
theorem exists_out {b : ℝ → ℂ} (hb : Continuous b) {A : Set ℂ} (hA : IsClosed A) {p q : ℝ} (hpq : p < q)
    (h : ¬ b '' Icc p ((p + q) / 2) ⊆ A) : ∃ p' q', p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ ∀ r ∈ Icc p' q', b r ∉ A := by
  obtain ⟨_, ⟨r₁, hr₁, rfl⟩, h3⟩ := not_subset.1 h
  obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage hb) r₁ h3
  refine ⟨r₁, min q (r₁ + ε / 2), hr₁.1, lt_min (by linarith [hr₁.2]) (by linarith), min_le_left _ _,
    fun r hr => h4 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
  linarith [hr.2.trans (min_le_right _ _)]

/-- **Step `BetweenStep`.** -/
theorem betweenStep : BetweenStep := by
  intro k e e' S W A hAS hA u hu v hv h
  obtain ⟨d, hd⟩ := W.alt v hv
  obtain ⟨d', hd'⟩ := W.alt u hu
  have nR := W.nR v hv
  have nL := W.nL v hv
  have nu := W.nL u hu
  obtain ⟨a, b, hb, hp, hst, -, -, h1, -⟩ := idx_side W hu hv h.1 hd h.2
  obtain ⟨-, h1⟩ := h1 rfl
  obtain ⟨s, t, -, hl⟩ := least W hu hv h.1
  -- a time before the merger off three lines
  obtain ⟨p₁, q₁, h2, h3, h4, h5⟩ := exists_out hb (closed_line nL 0) (by linarith : s - 2 < s - 1)
    (no_run_before W hu hv hb hp (by linarith) (fun s' t' hm => by linarith [(hl s' t' hm).1]) 0)
  obtain ⟨p₂, q₂, h6, h7, h8, h9⟩ := exists_out hb (closed_line nR (0 + 1 - d)) h3
    (W.sw.noRun hu hv b hb hp _ _ _ (by linarith))
  obtain ⟨_, ⟨r, hr, rfl⟩, h10⟩ := not_subset.1 (W.sw.noRun hu hu _ (properLine nu (0 + 1)).cont (prj_line nu _ u)
    (0 + 1 - d') p₂ q₂ h7)
  have h11 : pth e u r ∈ Lf e e' d v := by
    refine ⟨b r, ⟨?_, ?_⟩, congrFun hp r⟩
    · have : b r ∈ upSet (line (e v) 0) ∪ downSet (line (e v) 0) := by
        rw [(properLine nL 0).sides.2.2.2.1]; exact h5 r ⟨h6.trans hr.1, hr.2.trans h8⟩
      exact this.resolve_right fun h => not_down_up nL h (hst r).1
    · have : b r ∈ upSet (line (e' v) (0 + 1 - d)) ∪ downSet (line (e' v) (0 + 1 - d)) := by
        rw [(properLine nR _).sides.2.2.2.1]; exact h9 r hr
      exact this.resolve_left fun h => not_up_down nR h (h1 (mem_range_self r))
  obtain ⟨w, hw, h12, h13⟩ := dense_meet hA (open_lf W hv d) (open_rt W hu d') h11 (rt_closure W hu hd' h10)
  exact ⟨w, hw, lt_of_rt W (hAS hw) hu hd' h13, lt_of_lf W (hAS hw) hv hd h12⟩

end IGBlueprint.Lib.N32_1Fin
