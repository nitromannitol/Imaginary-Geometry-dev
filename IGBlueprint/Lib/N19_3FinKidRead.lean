import IGBlueprint.Lib.N19_3FinKidGeo

/-!
# Node 19.3: the readings of the two words in reflected charts

`sg y = 1/(y+1) - 1` is the reflection on the line. `common_dense`: at a dense set of points the weight of the mate at
`sg y` is `crit K` minus the weight at `y`. `mate_of_rd`: words which read these weights in a chart and in its
reflection are mates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N19_1Cor (pastS)

attribute [-instance] curveTopology

variable {K d : ℝ} {w v u u' : Word} {ρ : ℝ → ℝ} {D : Set ℝ} {h : SphereMap} {U : Region} {p q : Sph}

/-- The reflection on the line. -/
def sg (y : ℝ) : ℝ := (y + 1)⁻¹ - 1

theorem sg_inj : Function.Injective sg := fun a b he => by
  have h1 : (a + 1)⁻¹ = (b + 1)⁻¹ := by unfold sg at he; linarith
  linarith [inv_injective h1]

/-- The points at which both weights are read and complementary. -/
def Both (K : ℝ) (w v : Word) : Set ℝ :=
  {y | y ∈ Dq K w ∧ sg y ∈ Dq K v ∧ wq v (sg y) = crit K - wq w y}

theorem wq_sg (v : Word) (y : ℝ) : wq v (sg y) = wt v (-(y + 1)) := by
  unfold wq und sg
  rw [sub_add_cancel, inv_inv]

/-- **The common points are dense.** -/
theorem common_dense (hM : Mate K w v) : Dense (Both K w v) := by
  obtain ⟨J, hJ, hr⟩ := hM.read
  set F : Set ℝ := insert 0 (insert (-1) (pastS K w 1).changes) ∪ sg ⁻¹' ((pastS K v 1).changes : Set ℝ) ∪
    (fun y : ℝ => y + 1) ⁻¹' J ∪ (fun y : ℝ => -(y + 1)) ⁻¹' J with hF
  have hFf : F.Finite :=
    ((((Finset.finite_toSet _).insert _ |>.insert _).union ((Finset.finite_toSet _).preimage sg_inj.injOn)).union
      (hJ.preimage fun a _ b _ he => add_right_cancel he)).union
      (hJ.preimage fun a _ b _ he => add_right_cancel (neg_injective he))
  have hd : Dense (range ((↑) : ℚ → ℝ) \ F) := Rat.denseRange_cast.sdiff_finite hFf
  refine hd.mono ?_
  rintro _ ⟨⟨r, rfl⟩, hn⟩
  simp only [hF, mem_union, not_or, mem_preimage] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  have hy0 : (r : ℝ) ≠ 0 := fun e => h1 (Or.inl e)
  have hy1 : (r : ℝ) + 1 ≠ 0 := fun e => h1 (Or.inr (Or.inl (by linarith)))
  refine ⟨⟨⟨r, rfl⟩, h1⟩, ⟨⟨(r + 1)⁻¹ - 1, by unfold sg; push_cast; ring⟩, ?_⟩, ?_⟩
  · rintro (e | e | e)
    · refine hy0 (sg_inj (e.trans ?_)); unfold sg; norm_num
    · have : ((r : ℝ) + 1)⁻¹ = 0 := by unfold sg at e; linarith
      exact inv_ne_zero hy1 this
    · exact h2 e
  · rw [wq_sg]
    unfold wq und
    rcases lt_or_gt_of_ne hy1 with hs | hs
    · have h5 : -((r : ℝ) + 1) ∈ Side.right.ray := ray_right.2 (by linarith)
      have h6 : -((r : ℝ) + 1)⁻¹ ∈ Side.right.ray := ray_right.2 (by have := inv_lt_zero.2 hs; linarith)
      rw [wt_ray v h5, wt_ray w h6, abs_of_pos (ray_right.1 h5), abs_of_pos (ray_right.1 h6),
        hr .right _ (ray_right.1 h5) h4, inv_neg]
    · have h5 : -((r : ℝ) + 1) ∈ Side.left.ray := ray_left.2 (by linarith)
      have h6 : -((r : ℝ) + 1)⁻¹ ∈ Side.left.ray := ray_left.2 (by have := inv_pos.2 hs; linarith)
      rw [wt_ray v h5, wt_ray w h6, abs_of_neg (ray_left.1 h5), abs_of_neg (ray_left.1 h6), neg_neg, neg_neg,
        hr .left _ hs h3]

theorem wq_nonneg (hw : w.nonneg) (y : ℝ) : 0 ≤ wq w y := hw _ _ (abs_nonneg _)

/-- **A word with nonnegative readings is nonnegative.** -/
theorem nonneg_of_rd (hr : Rd K d ρ D h u) (hf : StripChart h U p q) (hU : U ⊆ half) (hD : Dense D) (hd : 0 ≤ d)
    (hρ : ∀ y ∈ D, 0 ≤ ρ y) : u.nonneg := by
  intro s r hr0
  obtain ⟨J, hJ, hrd⟩ := hr.read
  obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N7_3Fin.cum_right_cont hr.fill.1.1 s r)
  obtain ⟨t, ht, htb, htJ, hc⟩ := hit_side hf hU hD hJ s hr0 hb
  have e1 : u.cum s |t| = u.cum s r := hI htb
  rw [← e1]
  rcases hc with hc | ⟨y, hy, hc⟩
  · rw [(hrd s t ht htJ).1 hc]; exact hd
  · rw [(hrd s t ht htJ).2 y hy hc]; exact hρ y hy

theorem refl_real (h : SphereMap) {t : ℝ} (ht : t ≠ 0) : refl h (realPt t⁻¹) = stripMirror (h (realPt t)) := by
  show stripMirror (h (antiExchange (realPt t⁻¹))) = _
  rw [N3_2.anti_real (inv_ne_zero ht), inv_inv]

theorem sign_ray (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray ∧ |s.sign * r| = r := by
  cases s
  · refine ⟨ray_left.2 (show (-1 : ℝ) * r < 0 by linarith), ?_⟩
    show |(-1 : ℝ) * r| = r
    rw [abs_mul, abs_of_pos hr]; norm_num
  · refine ⟨ray_right.2 (show 0 < (1 : ℝ) * r by linarith), ?_⟩
    show |(1 : ℝ) * r| = r
    rw [one_mul, abs_of_pos hr]

/-- **Words which read complementary weights in reflected charts are mates.** -/
theorem mate_of_rd (hK : 8 ≤ K) (hM : Mate K w v) (h1 : Rd K (crit K) (wq w) (Dq K w) h u)
    (h2 : Rd K 0 (wq v) (Dq K v) (refl h) u') (hf : StripChart h U p q) (hU : U ⊆ half) : Mate K u u' := by
  have hc0 : 0 ≤ crit K := by unfold crit; linarith
  have hU' : stripMirror '' U ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact sm_half (hU hz)
  refine ⟨h1.fill, nonneg_of_rd h1 hf hU dense_Dq hc0 fun y _ => wq_nonneg hM.posL y, h2.fill,
    nonneg_of_rd h2 (refl_strip hf hU) hU' dense_Dq le_rfl fun y _ => wq_nonneg hM.posR y, ?_⟩
  obtain ⟨J₁, hJ₁, r1⟩ := h1.read
  obtain ⟨J₂, hJ₂, r2⟩ := h2.read
  have hm := N5_3.marks_finite u
  refine ⟨(fun r : ℝ => r⁻¹) ⁻¹' u.marks ∪ (fun r : ℝ => -r⁻¹) ⁻¹' u.marks,
    (hm.preimage inv_injective.injOn).union (hm.preimage (neg_injective.comp inv_injective).injOn), ?_⟩
  intro s r hr hn
  have hr' := inv_pos.2 hr
  obtain ⟨x1, x2⟩ := sign_ray s hr'
  have hx : s.sign * r⁻¹ ∉ u.marks := fun hx => by
    cases s
    · exact hn (Or.inr (by show -r⁻¹ ∈ u.marks; rwa [show Side.left.sign * r⁻¹ = -r⁻¹ from by
        show (-1 : ℝ) * r⁻¹ = _; ring] at hx))
    · exact hn (Or.inl (by show r⁻¹ ∈ u.marks; rwa [show Side.right.sign * r⁻¹ = r⁻¹ from one_mul _] at hx))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((ray_open s).sdiff hm.isClosed) _ ⟨x1, hx⟩
  obtain ⟨b, hb0, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N7_3Fin.cum_right_cont h2.fill.1.1 s r)
  have hb0 : r < b := hb0
  have hbi : b⁻¹ < r⁻¹ := (inv_lt_inv₀ (hr.trans hb0) hr).2 hb0
  have hbp : 0 < b⁻¹ := inv_pos.2 (hr.trans hb0)
  obtain ⟨t, ht, htb, htJ, hc⟩ := hit_side hf hU (common_dense hM) (hJ₁.union (hJ₂.preimage inv_injective.injOn)) s
    (a := max b⁻¹ (r⁻¹ - ε)) (hbp.le.trans (le_max_left _ _)) (max_lt hbi (by linarith))
  have t1 : b⁻¹ < |t| := (le_max_left _ _).trans_lt htb.1
  have t2 : r⁻¹ - ε < |t| := (le_max_right _ _).trans_lt htb.1
  have t0 : 0 < |t| := hbp.trans t1
  have ht0 : t ≠ 0 := abs_pos.1 t0
  -- the first word near `1/r`
  have hball : t ∈ Metric.ball (s.sign * r⁻¹) ε := by
    have e : t = s.sign * |t| := (ray_eq ht).symm
    rw [Metric.mem_ball, Real.dist_eq, e, ← mul_sub, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul,
      abs_lt]
    constructor <;> linarith [htb.2]
  have e1 : u.cum s |t| = u.cum s r⁻¹ := by
    have h5 := WideChildLaws.cum_congr h1.fill.1.1 ht x1 (disjoint_left.2 fun z hz => (hb
      ((convex_ball _ ε).ordConnected.uIcc_subset hball (Metric.mem_ball_self hε) hz)).2)
    rwa [x2] at h5
  -- the second word near `r`
  have ht' : t⁻¹ ∈ s.ray := by
    cases s
    · exact ray_left.2 (inv_lt_zero.2 (ray_left.1 ht))
    · exact ray_right.2 (inv_pos.2 (ray_right.1 ht))
  have e2 : u'.cum s |t⁻¹| = u'.cum s r := by
    refine hI (show |t⁻¹| ∈ Ioo r b from ?_)
    rw [abs_inv]
    exact ⟨(lt_inv_comm₀ hr t0).2 htb.2, (inv_lt_comm₀ t0 (hr.trans hb0)).2 t1⟩
  have g1 := r1 s t ht fun hh => htJ (Or.inl hh)
  have g2 := r2 s t⁻¹ ht' fun hh => htJ (Or.inr hh)
  rw [refl_real h ht0] at g2
  rw [← e1, ← e2]
  rcases hc with hc | ⟨y, ⟨y1, y2, y3⟩, hc⟩
  · rw [g1.1 hc, g2.1 (sm_half hc), sub_self]
  · rw [g1.2 y y1 hc, g2.2 (sg y) y2 (by rw [hc, sm_real (Dq_ne y1).2.1]; rfl), y3]

end IGBlueprint.Lib.N19_3Fin
