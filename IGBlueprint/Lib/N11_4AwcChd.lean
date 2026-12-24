import IGBlueprint.Lib.N11_4AwcBas
import IGBlueprint.Lib.N11_4Aws
import IGBlueprint.Lib.N11_4RbaSep

/-!
# Node 11.4, `ChartStepC`: the two flanks of a chord meet only at the end

`early_apart`: a point which is joined to the end along both shores, near the end and off the slit, is the end. The arc along the two shores
through this point would separate the tip from the end; the path and the outside of the half plane join them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne)
open IGBlueprint.Lib.N11_4Rba (Jnd Mid mid_of)

/-- The open lower half plane. -/
def Low : Set Sph := pt '' {z : ℂ | z.im < 0}

theorem low_sub : Low ⊆ halfᶜ := by
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  rw [OnePoint.coe_injective e] at hw
  exact lt_asymm (show z.im < 0 from hz) hw

theorem low_off : Disjoint Low (closure half) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ h
  exact absurd (N9_3.im_nonneg_of_mem_closure_half h) (not_le.2 hz)

theorem low_nonempty : Low.Nonempty := ⟨pt (-I), mem_image_of_mem pt (show (-I).im < 0 by simp)⟩

theorem low_dense : halfᶜ ⊆ closure Low := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  intro q hq
  induction q using OnePoint.rec with
  | infty =>
    have ht : Tendsto (fun y : ℝ => pt (-((y : ℂ) * I))) atTop (𝓝 (pole : Sph)) := by
      have h1 : Tendsto (fun y : ℝ => -((y : ℂ) * I)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
      exact OnePoint.tendsto_coe_infty.comp h1
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact mem_image_of_mem pt (show (-((y : ℂ) * I)).im < 0 by simpa using hy)
  | coe w =>
    have hw : w.im ≤ 0 := not_lt.1 fun h => hq (mem_image_of_mem pt h)
    refine image_closure_subset_closure_image hpt (mem_image_of_mem pt ?_)
    rw [Complex.closure_setOfPred_im_lt]
    exact hw

/-- What lies between the open lower half plane and the outside of the half plane is connected. -/
theorem low_conn {A : Set Sph} (h1 : Low ⊆ A) (h2 : A ⊆ halfᶜ) : IsPreconnected A :=
  (((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_closure h1 (h2.trans low_dense)

/-- A piece of a simple path, off `V`. -/
theorem jnd_piece {V : Set Sph} {G : ℝ → Sph} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn G (Icc a b)) (hi : InjOn G (Icc a b))
    (hM : ∀ u ∈ Icc a b, Mid (G u)) (hh : ∀ u ∈ Icc a b, G u ∈ closure half ∧ G u ∉ V) : Jnd V (value (G a)) (value (G b)) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact Or.inl rfl
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, a + (b - a) * x ∈ Icc a b := fun x hx =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_pos.2 hab).le hx.1), by nlinarith [mul_le_of_le_one_right (sub_pos.2 hab).le hx.2]⟩
  have hcg : ContinuousOn (fun x => G (a + (b - a) * x)) (Icc 0 1) := hc.comp (by fun_prop) hm
  refine Or.inr ⟨fun x => value (G (a + (b - a) * x)), ?_, fun x hx y hy h => ?_, by simp, by simp, fun x hx => ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (hcg.congr fun x hx => ?_)
    exact (hM _ (hm x hx)).pt_value
  · have h2 : G (a + (b - a) * x) = G (a + (b - a) * y) := by
      rw [← (hM _ (hm x hx)).pt_value, ← (hM _ (hm y hy)).pt_value]; exact congrArg pt h
    have h3 := hi (hm x hx) (hm y hy) h2
    exact mul_left_cancel₀ (sub_pos.2 hab).ne' (by linarith)
  · have h2 := (hM _ (hm x hx)).pt_value
    obtain ⟨k1, k2⟩ := hh _ (hm x hx)
    refine ⟨h2.symm ▸ k1, h2.symm ▸ k2, fun h => (hM _ (hm x hx)).1 ?_⟩
    rw [← h2]
    exact congrArg pt h

variable {J : Junction} {Z P : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-! ### The path of a chord -/

theorem path_closed (x : ArrChord) : IsClosed (arrPath J .redraw x) := chd_back_trace (J := J) x ▸ trace_closed _

theorem path_conn (x : ArrChord) : IsPreconnected (arrPath J .redraw x) := chd_back_trace (J := J) x ▸ N11_4Avt.slit_conn _

theorem path_low (ok : ChdA J x r N₀ B₀) : ∃ q ∈ arrPath J .redraw x, q ∉ half :=
  ⟨arrShift J .redraw x x.P.start, mem_image_of_mem _ (start_mem _), fun h => ok.path_base ((N11_4Aws.shift_half x _).1 h)⟩

theorem tip_path (ok : ChdA J x r N₀ B₀) : (x.zoomed J .redraw).f (pt 0) ∈ arrPath J .redraw x := by
  have h : x.d.f (pt 0) ∈ x.P.trace := by
    rw [show x.d.f (pt 0) = x.P.finish from ok.tip]; exact finish_mem _
  exact mem_image_of_mem (arrShift J .redraw x) h

theorem region_cut (ok : ChdA J x r N₀ B₀) : (x.zoomed J .redraw).region ⊆ (arrCut J .redraw x)ᶜ := by
  obtain ⟨z, -, e⟩ := chd_isComp ok
  exact e ▸ connectedComponentIn_subset _ _

theorem path_cut (x : ArrChord) : arrPath J .redraw x ⊆ arrCut J .redraw x := image_mono fun _ h => Or.inr (Or.inr h)

theorem region_half (ok : ChdA J x r N₀ B₀) : (x.zoomed J .redraw).region ⊆ half := fun _ hp =>
  by_contra fun h => region_cut ok hp (half_arrCut x h)

/-- **The path keeps the two sides of the chord apart.** -/
theorem no_jnd (ok : ChdA J x r N₀ B₀) {a c : ℝ} (ha : a < 0) (hc : 0 < c) (ma : Mid ((x.zoomed J .redraw).f (realPt a)))
    (mc : Mid ((x.zoomed J .redraw).f (realPt c))) (hne : (x.zoomed J .redraw).f (realPt a) ≠ (x.zoomed J .redraw).f (realPt c)) :
    ¬ Jnd ((x.zoomed J .redraw).region ∪ arrPath J .redraw x) (value ((x.zoomed J .redraw).f (realPt a)))
      (value ((x.zoomed J .redraw).f (realPt c))) := by
  have hf : Extended (x.zoomed J .redraw).f half (x.zoomed J .redraw).region := ok.good.2.1
  have hV := region_half ok
  rintro (h | ⟨τ, t1, t2, t3, t4, t5⟩)
  · exact hne (by rw [← ma.pt_value, h, mc.pt_value])
  have hp : pole ∉ (x.zoomed J .redraw).region := fun h => pole_off (hV h)
  obtain ⟨q, hq, hqh⟩ := path_low ok
  set A : Set Sph := Low ∪ {q, J.e.turn (pt 0)} with hA
  have hAh : A ⊆ halfᶜ := union_subset low_sub (by
    rintro _ (rfl | rfl)
    · exact hqh
    · exact turn_ne _)
  refine N11_4Rch.crosscut hf hp ha hc t1 t2 (by rw [t3, ma.pt_value]) (by rw [t4, mc.pt_value])
    (fun t ht h => (t5 ht).2.1 (Or.inl h)) (N := arrPath J .redraw x ∪ A)
    ((path_conn x).union q hq (Or.inr (Or.inl rfl)) (low_conn subset_union_left hAh)) ?_ ?_ ?_ ?_
  · refine disjoint_union_left.2 ⟨disjoint_left.2 fun p h1 h2 => region_cut ok h2 (path_cut x h1), disjoint_left.2 fun p h1 h2 => hAh h1 (hV h2)⟩
  · rintro t ht (h | h | h | h)
    · exact (t5 ht).2.1 (Or.inr h)
    · exact disjoint_left.1 low_off h (t5 ht).1
    · exact (t5 ht).2.1 (Or.inr (h ▸ hq))
    · have h' : pt (τ t) = J.e.turn (pt 0) := h
      rcases N11_4Rba.ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩
      · exact (t5 ht).2.2 (OnePoint.coe_injective (h'.trans k))
      · exact OnePoint.coe_ne_infty _ (h'.trans k)
  · exact Or.inl (by rw [show realPt 0 = pt 0 by simp [realPt]]; exact tip_path ok)
  · exact Or.inr (Or.inr (Or.inr ok.goal))

theorem chd_cont (ok : ChdA J x r N₀ B₀) : ContinuousOn (x.zoomed J .redraw).f (closure half) := ok.good.2.1.2

/-- A value of the chord on a side, next to the end. -/
theorem exists_value (ok : ChdA J x r N₀ B₀) (s : Side) {O : Set Sph} (hO : O ∈ 𝓝 (J.e.turn (pt 0))) :
    ∃ y : ℝ, 0 < s.sign * y ∧ (x.zoomed J .redraw).f (realPt y) ∈ O ∧ (x.zoomed J .redraw).f (realPt y) ≠ J.e.turn (pt 0) ∧
      (x.zoomed J .redraw).f (realPt y) ∈ flk J (dep x) (arriveSide J.e s) := by
  set φ := (x.zoomed J .redraw).f with hφ
  have hf : Extended φ half (x.zoomed J .redraw).region := ok.good.2.1
  have hs2 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have ht : Tendsto (fun y : ℝ => φ (realPt (s.sign * y))) atTop (𝓝 (J.e.turn (pt 0))) := by
    have h1 := Tendsto.comp (hf.2 pole pole_mem_closure_half) (N77_3Fin.real_far s)
    rwa [show φ pole = J.e.turn (pt 0) from ok.goal] at h1
  have hev : ∀ᶠ y : ℝ in atTop, φ (realPt (s.sign * y)) ∈ O ∩ (arrPath J .redraw x)ᶜ :=
    ht (inter_mem hO ((path_closed x).isOpen_compl.mem_nhds (N11_4Aws.end_path ok)))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hev
  set Y' := max Y 0 + 1 with hY'
  have hY0 : 0 < Y' := by have := le_max_right Y 0; linarith
  have hYY : Y ≤ max Y 0 := le_max_left _ _
  obtain ⟨y, hy, hne⟩ := fibre_no_interval hf (region_half ok) (J.e.turn (pt 0)) (x₀ := s.sign * (Y' + 1)) one_pos
  have h1 : Y' < s.sign * y := by cases s <;> simp only [Side.sign] at hy ⊢ <;> linarith [hy.1, hy.2]
  have h2 := hY (s.sign * y) (by linarith)
  rw [← mul_assoc, hs2, one_mul] at h2
  refine ⟨y, hY0.trans h1, h2.1, hne, ?_⟩
  have h3 := ok.banks s (mem_image_of_mem _ (mem_image_of_mem realPt (show y ∈ s.ray from hY0.trans h1)))
  rcases h3 with h3 | h3
  · exact mem_image_of_mem (arrShift J .redraw x) h3
  · exact absurd (mem_image_of_mem (arrShift J .redraw x) h3) h2.2

/-- A simple path from the end to `p` which begins with the flank on the side `t`, near the end and off the slit. -/
def Along (J : Junction) (x : ArrChord) (t : Side) (p : Sph) : Prop := ∃ γ : ℝ → Sph, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
  γ 0 = J.e.turn (pt 0) ∧ γ 1 = p ∧ (∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closure half ∧ γ u ∈ arrCut J .redraw x ∧ γ u ∈ J.e.near (-(6 * J.L)) ∧
    γ u ∉ (x.key J .redraw).2.trace) ∧ ∀ᶠ q in 𝓝 (J.e.turn (pt 0)), q ∈ flk J (dep x) t → q ∈ γ '' Icc 0 1

/-- The path near the end is the slit. -/
theorem path_near (hR : RestA J x) {p : Sph} (hp : p ∈ arrPath J .redraw x) (hn : p ∈ J.e.near (-(6 * J.L))) :
    p ∈ (x.key J .redraw).2.trace := by
  obtain ⟨h, -, -, h3, h4, -⟩ := hR.rest
  rw [← h3] at hp
  rcases hp with hp | ⟨u, hu, rfl⟩
  · exact hp
  · exact absurd hn (h4 u hu)

theorem along_jnd (hR : RestA J x) (ok : ChdA J x r N₀ B₀) {p : Sph}
    {γ : ℝ → Sph} (g1 : ContinuousOn γ (Icc 0 1)) (g2 : InjOn γ (Icc 0 1)) (g3 : γ 0 = J.e.turn (pt 0)) (g4 : γ 1 = p)
    (g5 : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closure half ∧ γ u ∈ arrCut J .redraw x ∧ γ u ∈ J.e.near (-(6 * J.L)) ∧ γ u ∉ (x.key J .redraw).2.trace)
    {q : Sph} (hq : q ∈ γ '' Icc 0 1) (hqe : q ≠ J.e.turn (pt 0)) :
    Mid q ∧ Jnd ((x.zoomed J .redraw).region ∪ arrPath J .redraw x) (value q) (value p) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha, rfl⟩ := hq
  have ha0 : 0 < a := ha.1.lt_of_ne fun h => hqe (by rw [← h, g3])
  have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 le_rfl
  have hM : ∀ u ∈ Icc a 1, Mid (γ u) := fun u hu => mid_of (e := J.e)
    (fun h => (ha0.trans_le hu.1).ne (g2 m0 (hsub hu) (g3.trans h.symm)))
    fun h => goal_out J.e _ (h ▸ (g5 u (hsub hu)).2.2.1)
  refine ⟨hM a ⟨le_rfl, ha.2⟩, g4 ▸ jnd_piece ha.2 (g1.mono hsub) (g2.mono hsub) hM fun u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := g5 u (hsub hu)
  exact ⟨h1, fun h => h.elim (fun h => region_cut ok h h2) fun h => h4 (path_near hR h h3)⟩

/-- **The two flanks meet near the end only at the end.** -/
theorem early_apart (hR : RestA J x) (ok : ChdA J x r N₀ B₀) {t : Side} {p : Sph} (h1 : Along J x t p) (h2 : Along J x t.opp p) :
    p = J.e.turn (pt 0) := by
  by_contra hp
  obtain ⟨γ, g1, g2, g3, g4, g5, g6⟩ := h1
  obtain ⟨δ, d1, d2, d3, d4, d5, d6⟩ := h2
  set φ := (x.zoomed J .redraw).f with hφ
  obtain ⟨s, hs⟩ : ∃ s, arriveSide J.e s = t := ⟨_, arriveSide_arriveSide J.e t⟩
  obtain ⟨y, hy, y1, y2, y3⟩ := exists_value ok s g6
  obtain ⟨z, hz, z1, z2, z3⟩ := exists_value ok s.opp (inter_mem d6 (isOpen_compl_singleton.mem_nhds (Ne.symm y2)))
  rw [hs] at y3
  rw [arrive_opp, hs] at z3
  obtain ⟨m1, j1⟩ := along_jnd hR ok g1 g2 g3 g4 g5 (y1 y3) y2
  obtain ⟨m2, j2⟩ := along_jnd hR ok d1 d2 d3 d4 d5 (z1.1 z3) z2
  have hne : φ (realPt z) ≠ φ (realPt y) := z1.2
  have j := j1.trans j2.symm
  cases s
  · have a1 : y < 0 := by simpa [Side.sign] using hy
    have a2 : 0 < z := by simpa [Side.sign, Side.opp] using hz
    exact no_jnd ok a1 a2 m1 m2 hne.symm j
  · have a1 : 0 < y := by simpa [Side.sign] using hy
    have a2 : z < 0 := by simpa [Side.sign, Side.opp] using hz
    exact no_jnd ok a2 a1 m2 m1 hne j.symm

end Lib.N11_4Awc
end IGBlueprint
