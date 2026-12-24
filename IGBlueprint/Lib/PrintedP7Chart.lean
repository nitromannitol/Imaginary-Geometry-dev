import IGBlueprint.S30Observation
import IGBlueprint.S30Access
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N25_1FinRec
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N30_1ArcFrontier
import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.Lib.N38_6FinFresh
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.Lib.N46_3FinEnd

/-!
# P7: a chart at a bank of a complete run

The clause of the bank mean of a run speaks about half disc charts in the complement of the
record, with the real edge on the trace of a ray at a fresh cut. Here: such a chart exists,
almost surely on a positive record. So the clause is not empty.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- A half disc chart `f` of radius `R` in the complement, with its real edge on the trace of
the ray of the request `j` at the fresh cut `t`. -/
def ChartAt (r : SurveyRun d m Ω) (x : Ω) (j : Fin m) (t : ℚ) (f : ℂ → ℂ) (R : ℝ) : Prop :=
  (r.s x j).atCut.containsTime t ∧
  let i := (r.s x j).label
  let z := d.z i
  let U := around d.b.U z
  let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
  Ray.live U (r.γ x i) t ∧ e.freshTip t ∧ 0 < R ∧
    ContinuousOn f (closure (halfDisk R)) ∧ InjOn f (closure (halfDisk R)) ∧
    DifferentiableOn ℂ f (halfDisk R) ∧ MapsTo f (halfDisk R) (points (r.complement x)) ∧
    ∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t

/-! ### A chart in a distorted half disc -/

private theorem isOpen_halfDisk' : IsOpen (halfDisk 1) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

private theorem convex_halfDisk' : Convex ℝ (halfDisk 1) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball 0 1)

private theorem half_mem : (Complex.I / 2 : ℂ) ∈ halfDisk 1 := by
  refine ⟨show (0 : ℝ) < (Complex.I / 2 : ℂ).im by norm_num, ?_⟩
  rw [mem_ball, dist_zero_right, norm_div, Complex.norm_I]
  norm_num

private theorem zero_mem_frontier_halfDisk : (0 : ℂ) ∈ frontier (halfDisk 1) := by
  rw [isOpen_halfDisk'.frontier_eq]
  refine ⟨?_, fun h => lt_irrefl (0 : ℝ) h.1⟩
  have hc : Tendsto (fun k : ℝ => (k : ℂ) * (Complex.I / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun k : ℝ => (k : ℂ) * (Complex.I / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with k (hk : 0 < k) (hk1 : k < 1)
  refine ⟨show (0 : ℝ) < ((k : ℂ) * (Complex.I / 2)).im by simpa [Complex.mul_im] using hk, ?_⟩
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, norm_div, Complex.norm_I,
    Real.norm_of_nonneg hk.le, Complex.norm_two]
  linarith

/-- On the image of the unit half disc by a homeomorphism of the plane there is a half disc
chart whose real edge lies on the image of the real segment. -/
private theorem half_chart (G : ℂ ≃ₜ ℂ) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧ ContinuousOn f (closure (halfDisk R)) ∧
      InjOn f (closure (halfDisk R)) ∧ DifferentiableOn ℂ f (halfDisk R) ∧
      MapsTo f (halfDisk R) (G '' halfDisk 1) ∧
      ∀ y ∈ Ioo (-R) R, ∃ v : ℝ, |v| < 1 ∧ f y = G v := by
  set B := G '' halfDisk 1 with hB
  have hBo : IsOpen B := G.isOpenMap _ isOpen_halfDisk'
  have hBc : IsConnected B :=
    (convex_halfDisk'.isConnected ⟨_, half_mem⟩).image _ G.continuous.continuousOn
  have hBK : B ⊆ G '' closedBall 0 1 :=
    image_mono (inter_subset_right.trans ball_subset_closedBall)
  have hBb : Bornology.IsBounded B :=
    ((isCompact_closedBall (0 : ℂ) 1).image G.continuous).isBounded.subset hBK
  have hJ : LQGMetric.JordanMap.IsJordanCurve (frontier B) := by
    obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_halfDisk' (isOpen_halfDisk'.interior_eq.symm ▸ ⟨_, half_mem⟩)
      (isBounded_ball.subset inter_subset_right)
    refine ⟨fun w => G (h.symm w), (G.continuous.comp h.symm.continuous).continuousOn,
      (G.injective.comp h.symm.injective).injOn, ?_⟩
    rw [hB, ← G.image_frontier, ← image_image G h.symm, ← hfr]
    simp only [image_image, h.symm_apply_apply, image_id']
  obtain ⟨F, ⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, hinj⟩ := Lib.N46_1.jordanDisk_pt hBo hBc hBb hJ
  set φ : ℂ → ℂ := localCoord F with hφ
  have hcl : closure disc ⊆ pt '' closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hcl' : pt '' closedBall (0 : ℂ) 1 ⊆ closure disc := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hval : ∀ w ∈ closedBall (0 : ℂ) 1, F (pt w) = pt (φ w) ∧ φ w ∈ closure B := by
    intro w hw
    have h1 : F (pt w) ∈ closure (pt '' B) := by
      rw [← hbij.image_eq]
      exact hcont.image_closure (mem_image_of_mem F (hcl' (mem_image_of_mem pt hw)))
    have h2 : closure (pt '' B) ⊆ pt '' closure B :=
      closure_minimal (image_mono subset_closure)
        (hBb.isCompact_closure.image OnePoint.continuous_coe).isClosed
    obtain ⟨b, hb, he⟩ := h2 h1
    have : φ w = b := by
      show value (F (pt w)) = b
      rw [← he]; rfl
    rw [this]; exact ⟨he.symm, hb⟩
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    have h : ContinuousOn (fun w => F (pt w)) (closedBall (0 : ℂ) 1) :=
      hcont.comp OnePoint.continuous_coe.continuousOn fun w hw => hcl' (mem_image_of_mem pt hw)
    have h' : ContinuousOn (fun w => pt (φ w)) (closedBall (0 : ℂ) 1) :=
      h.congr fun w hw => (hval w hw).1.symm
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 h'
  have hφi : InjOn φ (closedBall 0 1) := fun a ha b hb hab => by
    have : F (pt a) = F (pt b) := by rw [(hval a ha).1, (hval b hb).1, hab]
    exact OnePoint.coe_injective
      (hinj (hcl' (mem_image_of_mem pt ha)) (hcl' (mem_image_of_mem pt hb)) this)
  have hφB : ∀ w ∈ ball (0 : ℂ) 1, φ w ∈ B := by
    intro w hw
    obtain ⟨b, hb, he⟩ := hbij.mapsTo (mem_image_of_mem pt hw : pt w ∈ disc)
    have : φ w = b := by
      show value (F (pt w)) = b
      rw [← he]; rfl
    rwa [this]
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro w hw
    refine (hdiff w (mem_image_of_mem pt hw) ?_).differentiableWithinAt
    rw [(hval w (ball_subset_closedBall hw)).1]
    exact OnePoint.coe_ne_infty _
  -- the boundary point over `G 0`
  have hG0 : G 0 ∈ frontier B := by
    rw [hB, ← G.image_frontier]; exact mem_image_of_mem G zero_mem_frontier_halfDisk
  obtain ⟨ω, hω, hω0⟩ : ∃ ω ∈ closedBall (0 : ℂ) 1, φ ω = G 0 := by
    have h1 : closure B ⊆ φ '' closedBall 0 1 :=
      closure_minimal (fun b hb => by
        obtain ⟨p, ⟨w, hw, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt hb)
        refine ⟨w, ball_subset_closedBall hw, ?_⟩
        show value (F (pt w)) = b
        rw [he]; rfl) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφc).isClosed
    exact h1 (frontier_subset_closure hG0)
  have hω1 : ‖ω‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hω) (not_lt.1 fun h => ?_)
    have : G 0 ∈ B := hω0 ▸ hφB ω (mem_ball_zero_iff.2 h)
    exact (hBo.frontier_eq ▸ hG0 : G 0 ∈ closure B \ B).2 this
  have hW : φ ⁻¹' (G '' ball 0 (1 / 2)) ∈ 𝓝[closedBall 0 1] ω :=
    (hφc ω hω).preimage_mem_nhdsWithin ((G.isOpenMap _ isOpen_ball).mem_nhds
      (hω0 ▸ mem_image_of_mem G (mem_ball_self (by norm_num))))
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1 hW
  obtain ⟨a, ρ, w₀, hw₀, -, hmaps⟩ := Lib.N30_2Fin.exists_discChart hω1 (half_pos hδ)
  have hρ : (0 : ℝ) < ρ := (abs_nonneg _).trans_lt hw₀
  set c := Lib.N30_2Fin.discChart a with hc
  have hHc : closure (halfDisk ((ρ : ℝ) / 2)) ⊆ {w | 0 ≤ w.im ∧ ‖w‖ ≤ ρ / 2} :=
    closure_minimal (fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const))
  have hcc : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt c w := fun w hw =>
    continuousAt_const.mul (Lib.N30_2Fin.differentiableAt_cay hw).continuousAt
  have hcB : MapsTo c (closure (halfDisk ((ρ : ℝ) / 2))) (closedBall 0 1) := by
    intro w hw
    have h1 : ContinuousOn c (closure (halfDisk ((ρ : ℝ) / 2))) := fun v hv =>
      (hcc v (hHc hv).1).continuousWithinAt
    have h2 : MapsTo c (halfDisk ((ρ : ℝ) / 2)) (ball 0 1) := fun v hv =>
      Lib.N30_2Fin.mapsTo_discChart a hv.1
    have := h2.closure_of_continuousOn h1 hw
    exact closure_ball_subset_closedBall this
  have hsub : halfDisk ((ρ : ℝ) / 2) ⊆ halfDisk ρ :=
    inter_subset_inter_right _ (ball_subset_ball (by linarith))
  refine ⟨φ ∘ c, ρ / 2, half_pos hρ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφc.comp (fun v hv => (hcc v (hHc hv).1).continuousWithinAt) hcB
  · intro u hu v hv huv
    have h1 := hφi (hcB hu) (hcB hv) huv
    have h2 : Lib.N30_2Fin.cay u = Lib.N30_2Fin.cay v :=
      mul_left_cancel₀ (Lib.N30_2Fin.cis_ne_zero a) h1
    rw [← Lib.N30_2Fin.cayInv_cay (hHc hu).1, h2, Lib.N30_2Fin.cayInv_cay (hHc hv).1]
  · exact hφd.comp ((Lib.N30_2Fin.differentiableOn_discChart a).mono inter_subset_left)
      fun v hv => Lib.N30_2Fin.mapsTo_discChart a hv.1
  · exact fun v hv => hφB _ (hmaps (hsub hv)).2
  · intro y hy
    have hy' : (y : ℂ) ∈ closure (halfDisk ((ρ : ℝ) / 2)) := by
      have hc' : Tendsto (fun k : ℝ => (y : ℂ) + k * Complex.I) (𝓝[>] 0) (𝓝 y) := by
        have h : Continuous fun k : ℝ => (y : ℂ) + k * Complex.I := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hc' ?_
      have hsmall : ∀ᶠ k : ℝ in 𝓝 0, ‖(y : ℂ) + k * Complex.I‖ < ρ / 2 := by
        have h : Continuous fun k : ℝ => ‖(y : ℂ) + k * Complex.I‖ := by fun_prop
        refine h.tendsto 0 |>.eventually_lt_const ?_
        simpa [Complex.norm_real] using abs_lt.2 hy
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall] with k (hk : 0 < k) h2
      exact ⟨show (0 : ℝ) < ((y : ℂ) + k * Complex.I).im by simpa using hk, mem_ball_zero_iff.2 h2⟩
    have h1 : c y ∈ closedBall ω (δ / 2) := by
      have h2 : MapsTo c (halfDisk ((ρ : ℝ) / 2)) (ball ω (δ / 2)) := fun v hv =>
        (hmaps (hsub hv)).1
      exact closure_ball_subset_closedBall
        (h2.closure_of_continuousOn (fun v hv => (hcc v (hHc hv).1).continuousWithinAt) hy')
    have h3 : φ (c y) ∈ G '' ball 0 (1 / 2) :=
      hδW ⟨closedBall_subset_ball (half_lt_self hδ) h1, hcB hy'⟩
    have h4 : φ (c y) ∈ frontier B := by
      rw [hBo.frontier_eq]
      refine ⟨(hval _ (hcB hy')).2, fun h => ?_⟩
      obtain ⟨p, ⟨w, hw, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt h)
      have h5 : φ w = φ (c y) := by
        show value (F (pt w)) = _
        rw [he]; rfl
      have h6 := hφi (ball_subset_closedBall hw) (hcB hy') h5
      have h7 : ‖c y‖ = 1 := by
        rw [hc, Lib.N30_2Fin.discChart, norm_mul, Lib.N30_2Fin.norm_cis,
          Lib.N30_2Fin.norm_cay_real, one_mul]
      rw [← h6] at h7
      exact (mem_ball_zero_iff.1 hw).ne h7
    obtain ⟨v, hv, he⟩ := h3
    rw [← he, hB, ← G.image_frontier, G.injective.mem_set_image,
      isOpen_halfDisk'.frontier_eq] at h4
    have him : v.im = 0 := by
      have h5 : closure (halfDisk 1) ⊆ {w : ℂ | 0 ≤ w.im} :=
        closure_minimal
          (fun w hw => show (0 : ℝ) ≤ w.im from le_of_lt (show (0 : ℝ) < w.im from hw.1))
          (isClosed_le continuous_const Complex.continuous_im)
      refine le_antisymm (not_lt.1 fun h => h4.2 ⟨h, ?_⟩) (h5 h4.1)
      exact ball_subset_ball (by norm_num) hv
    have hvr : (v.re : ℂ) = v := Complex.ext rfl (by simp [him])
    refine ⟨v.re, (Complex.abs_re_le_norm v).trans_lt ?_, ?_⟩
    · exact (mem_ball_zero_iff.1 hv).trans (by norm_num)
    · rw [hvr]; exact he.symm

/-! ### The curves -/

/-- What is used of the plane curve of a ray. -/
private structure Curvy (a : PlaneRay) : Prop where
  tip : Lib.N29_1.TipProps a
  fresh : ∀ q : ℚ, a.freshTip q
  log : ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = a.η t

private theorem Curvy.arc_injOn {a : PlaneRay} (h : Curvy a) (t : ℝ) :
    ∃ r s : ℚ, (r : ℝ) < t ∧ t < s ∧ InjOn a.η (Icc (r : ℝ) s) := by
  obtain ⟨l, hl, hli, he⟩ := h.log
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 (hl.continuousAt (x := t)) 1 one_pos
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (show t < t + ε by linarith)
  refine ⟨r, s, hr', hs, fun u hu v hv huv => hli ?_⟩
  have hnear : ∀ w ∈ Icc (r : ℝ) s, ‖l w - l t‖ < 1 := fun w hw => by
    rw [← dist_eq_norm]
    refine hb ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  rw [← he, ← he, Complex.exp_eq_exp_iff_exists_int] at huv
  obtain ⟨k, hk⟩ := huv
  have h2 : ‖l u - l v‖ < 2 := by
    have := norm_sub_le (l u - l t) (l v - l t)
    rw [sub_sub_sub_cancel_right] at this
    linarith [hnear u hu, hnear v hv]
  have h3 : l u - l v = k * (2 * π * Complex.I) := by rw [hk]; ring
  rw [h3, norm_mul, Complex.norm_intCast] at h2
  have h4 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [h4] at h2
  have h5 : k = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [hk, h5]; simp

/-- The traces of countably many of these curves, moved, leave a dense set. -/
private theorem dense_off {k : ℕ} (a : Fin k → PlaneRay) (h : ∀ i, Curvy (a i)) (z : Fin k → ℂ) :
    Dense {w : ℂ | ∀ i t, w ≠ (a i).η t + z i} := by
  let A : Fin k × ℚ × ℚ → Set ℂ := fun q =>
    if (q.2.1 : ℝ) < q.2.2 ∧ InjOn (a q.1).η (Icc (q.2.1 : ℝ) q.2.2) then
      (fun t => (a q.1).η t + z q.1) '' Icc (q.2.1 : ℝ) q.2.2 else ∅
  have hA : ∀ q, IsClosed (A q) ∧ interior (A q) = ∅ := by
    intro q
    by_cases hq : (q.2.1 : ℝ) < q.2.2 ∧ InjOn (a q.1).η (Icc (q.2.1 : ℝ) q.2.2)
    swap
    · simp only [A, ite_eq_right hq]; exact ⟨isClosed_empty, interior_empty⟩
    simp only [A, ite_eq_left hq]
    have hc : Continuous fun t => (a q.1).η t + z q.1 := (h q.1).tip.cont.add continuous_const
    refine ⟨(isCompact_Icc.image hc).isClosed, ?_⟩
    set L : ℝ := q.2.2 - q.2.1 with hL
    have hL0 : 0 < L := sub_pos.2 hq.1
    have hmap : (fun u => (q.2.1 : ℝ) + L * u) '' Icc 0 1 = Icc (q.2.1 : ℝ) q.2.2 := by
      rw [← image_image (fun v => (q.2.1 : ℝ) + v) (fun u => L * u),
        image_mul_left_Icc hL0.le zero_le_one, image_const_add_Icc]
      congr 1 <;> simp [L]
    rw [← hmap, image_image]
    refine Lib.N30_1ArcFrontier.interior_arc_eq_empty
      (w := fun u => (a q.1).η (q.2.1 + L * u) + z q.1)
      (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn ?_
    intro u hu v hv huv
    have h1 := hq.2 (hmap ▸ mem_image_of_mem _ hu) (hmap ▸ mem_image_of_mem _ hv)
      (add_right_cancel huv)
    exact mul_left_cancel₀ hL0.ne' (add_left_cancel h1)
  have hd : Dense (⋂ q, (A q)ᶜ) := dense_iInter_of_isOpen (fun q => (hA q).1.isOpen_compl)
    fun q => interior_eq_empty_iff_dense_compl.1 (hA q).2
  refine hd.mono fun w hw i t he => ?_
  obtain ⟨r, s, hr, hs, hi⟩ := (h i).arc_injOn t
  refine mem_iInter.1 hw (i, r, s) ?_
  simp only [A, ite_eq_left (And.intro (hr.trans hs) hi)]
  exact ⟨t, ⟨hr.le, hs.le⟩, he.symm⟩

private theorem isClosed_range_zero {a : PlaneRay} (h : Lib.N29_1.TipProps a) :
    IsClosed (insert 0 (range a.η)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  by_cases h0 : w = 0
  · exact Or.inl h0
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨S, hS⟩ := eventually_atBot.1
    (h.zero.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ‖w‖ / 2 by rw [norm_zero]; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_norm_cobounded_atTop.comp h.infty).eventually_ge_atTop (‖w‖ + 1))
  have hsub : insert 0 (range a.η) ⊆
      a.η '' Icc S T ∪ (closedBall 0 (‖w‖ / 2) ∪ {v | ‖w‖ + 1 ≤ ‖v‖}) := by
    rintro v (rfl | ⟨t, rfl⟩)
    · exact Or.inr (Or.inl (mem_closedBall_self (by positivity)))
    by_cases h1 : t ≤ S
    · exact Or.inr (Or.inl (mem_closedBall_zero_iff.2 (hS t h1).le))
    by_cases h2 : T ≤ t
    · exact Or.inr (Or.inr (hT t h2))
    exact Or.inl ⟨t, ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩, rfl⟩
  have hcl := closure_minimal hsub ((isCompact_Icc.image h.cont).isClosed.union
    (isClosed_closedBall.union (isClosed_le continuous_const continuous_norm)))
  have hw' : w ∈ closure (insert 0 (range a.η)) := hw
  rcases hcl hw' with h1 | h1 | h1
  · exact Or.inr (image_subset_range _ _ h1)
  · have := mem_closedBall_zero_iff.1 h1; linarith
  · have h2 : ‖w‖ + 1 ≤ ‖w‖ := h1
    linarith

/-! ### The explored set -/

private theorem front_trace {a : PlaneRay} (h : Lib.N29_1.TipProps a) (k : ℤ) (z : ℂ) (u : ℝ) :
    (Ray.front ⊤ z (a.addIndex k).sequence u).finiteTrace =
      insert z ((fun t => a.η t + z) '' Iic u) := by
  unfold Ray.front
  rw [show around (⊤ : Window) z = ⊤ from ite_eq_left rfl, Lib.N29_7.Cuts.atClock_sequence h k u,
    Lib.N25_1.finiteTrace_prefixTo_map_of_cont (a := (a.addIndex k).absolute u)
      (h.cont.comp (continuous_const.min continuous_id))
      (h.zero.congr' ((eventually_le_atBot u).mono fun v hv => by
        show a.η v = a.η (min u v); rw [min_eq_right hv])) z]
  congr 1
  exact image_congr fun t ht => by
    show a.η (min u t) + z = a.η t + z
    rw [min_eq_right (show t ≤ u from ht)]

private theorem range_trace {a : PlaneRay} (h : Lib.N29_1.TipProps a) (k : ℤ) (z : ℂ) :
    Ray.rangeAt ⊤ z (a.addIndex k).sequence =
      ⋃ i, insert z ((fun t => a.η t + z) '' Iic (a.exitTime (exhauster ⊤ i))) := by
  refine iUnion_congr fun i => ?_
  have e : Ray.geometry ⊤ z (a.addIndex k).sequence i =
      (((a.addIndex k).absolute (a.exitTime (exhauster ⊤ i))).prefixTo
        (a.exitTime (exhauster ⊤ i))).map (translate z) := by
    unfold Ray.geometry Ray.code
    rw [show around (⊤ : Window) z = ⊤ from ite_eq_left rfl]
    show (((a.addIndex k).sequence i).prefixTo
      (Ray.endTime ⊤ (a.addIndex k).sequence i)).map (translate z) = _
    rw [Lib.N29_1.endTime_sequence h]
    rfl
  set T := a.exitTime (exhauster ⊤ i)
  rw [e, Lib.N25_1.finiteTrace_prefixTo_map_of_cont (a := (a.addIndex k).absolute T)
      (h.cont.comp (continuous_const.min continuous_id))
      (h.zero.congr' ((eventually_le_atBot T).mono fun v hv => by
        show a.η v = a.η (min T v); rw [min_eq_right hv])) z]
  congr 1
  exact image_congr fun t ht => by
    show a.η (min T t) + z = a.η t + z
    rw [min_eq_right (show t ≤ T from ht)]

/-! ### The chart -/

omit [MeasurableSpace Ω] in
private theorem chart_at (r : SurveyRun d m Ω) (x : Ω) (hU : d.b.U = ⊤) (a : Fin n → PlaneRay)
    (ha : ∀ i, Curvy (a i)) (hk : ∀ i, ∃ k : ℤ, r.γ x i = ((a i).addIndex k).sequence)
    (hpos : Schedule.positive (r.s x))
    (hacc : ∀ s : Schedule n m, d.cutsFit (r.γ x) s → (∀ j, ∃ t, (s j).atCut = .cut t) →
      ∀ V, insideCompactly V d.b.U → smoothBoundary V →
      Schedule.union d.b.U d.z (r.γ x) s ⊆ points V →
      ∀ A, IsComp (points V \ Schedule.union d.b.U d.z (r.γ x) s) A →
        finiteExceptions (d.arc (r.γ x) ∘ s) V A) :
    ∃ (j : Fin m) (t : ℚ) (f : ℂ → ℂ) (R : ℝ), ChartAt r x j t f R := by
  have harU : ∀ z : ℂ, around d.b.U z = ⊤ := fun z => ite_eq_left hU
  choose k hk using hk
  set η : Fin m → ℝ → ℂ := fun j => (a (r.s x j).label).η with hη
  set z : Fin m → ℂ := fun j => d.z (r.s x j).label with hz
  have hηc : ∀ j, Continuous (η j) := fun j => (ha _).tip.cont
  set seen : Fin m → Set ℂ := fun j => (r.s x j).seen d.b.U d.z (r.γ x) with hseen
  have hfront : ∀ (i : Fin n) (u : ℝ), (Ray.front d.b.U (d.z i) (r.γ x i) u).finiteTrace =
      insert (d.z i) ((fun t => (a i).η t + d.z i) '' Iic u) := fun i u => by
    rw [hU, hk i]; exact front_trace (ha i).tip _ _ _
  have hfull : ∀ (i : Fin n), Ray.rangeAt d.b.U (d.z i) (r.γ x i) =
      ⋃ q, insert (d.z i) ((fun t => (a i).η t + d.z i) '' Iic
        ((a i).exitTime (exhauster ⊤ q))) := fun i => by
    rw [hU, hk i]; exact range_trace (ha i).tip _ _
  have hseed : ∀ j, (r.s x j).atCut = .seed → seen j = {z j} := fun j hj => by
    show (r.s x j).atCut.pointsSeen _ _ _ = _
    rw [hj]; rfl
  have hcut : ∀ j u, (r.s x j).atCut = .cut u →
      seen j = insert (z j) ((fun t => η j t + z j) '' Iic u) :=
    fun j u hj => by
      show (r.s x j).atCut.pointsSeen _ _ _ = _
      rw [hj]; exact hfront _ u
  have hful : ∀ j, (r.s x j).atCut = .full →
      seen j ⊆ insert (z j) ((fun t => η j t + z j) '' univ) ∧
        ∀ T : ℝ, insert (z j) ((fun t => η j t + z j) '' Iic T) ⊆ seen j := fun j hj => by
    have e : seen j = Ray.rangeAt d.b.U (z j) (r.γ x (r.s x j).label) := by
      show (r.s x j).atCut.pointsSeen _ _ _ = _
      rw [hj]; rfl
    rw [e, hfull]
    refine ⟨iUnion_subset fun q => insert_subset_insert (image_mono (subset_univ _)), fun T => ?_⟩
    obtain ⟨q, hq⟩ := Lib.N29_1.exists_lt_exitTime (ha (r.s x j).label).tip T
    intro w hw
    exact mem_iUnion.2 ⟨q, insert_subset_insert (image_mono (Iic_subset_Iic.2 hq.le)) hw⟩
  -- a point of the explored set off the seeds
  obtain ⟨j₀, hj₀⟩ := hpos
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, insert (z j₀) ((fun t => η j₀ t + z j₀) '' Iic u₀) ⊆ seen j₀ := by
    cases h : (r.s x j₀).atCut with
    | seed => exact absurd h hj₀
    | cut u => exact ⟨u, (hcut _ _ h).ge⟩
    | full => exact ⟨0, (hful _ h).2 0⟩
  obtain ⟨p, ⟨q, hq, rfl⟩, hpz⟩ : ∃ p ∈ (fun q : ℚ => η j₀ q + z j₀) '' {q : ℚ | (q : ℝ) < u₀},
      p ∉ range d.z := by
    refine Set.Infinite.exists_notMem_finite (Set.Infinite.image ?_ ?_) (finite_range d.z)
    · have hf : ∀ q q' : ℚ, q < q' → η j₀ q ≠ η j₀ q' := fun q q' h he =>
        ((ha (r.s x j₀).label).fresh q').2 ⟨q, show (q : ℝ) < q' by exact_mod_cast h, he⟩
      intro q _ q' _ he
      rcases lt_trichotomy q q' with h | h | h
      · exact absurd (add_right_cancel he) (hf _ _ h)
      · exact h
      · exact absurd (add_right_cancel he).symm (hf _ _ h)
    · obtain ⟨q, hq⟩ := exists_rat_lt u₀
      exact (Set.Iio_infinite q).mono fun v (hv : v < q) =>
        show (v : ℝ) < u₀ from lt_trans (by exact_mod_cast hv) hq
  set p := η j₀ q + z j₀ with hp
  obtain ⟨ρ, hρ, hρz⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, 2 * ρ ≤ dist (d.z i) p := by
    have h : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ i, 2 * ρ ≤ dist (d.z i) p := by
      refine eventually_all.2 fun i => ?_
      have h0 : 0 < dist (d.z i) p := dist_pos.2 fun h => hpz ⟨i, h⟩
      filter_upwards [Iio_mem_nhds (half_pos h0)] with ρ (hρ : ρ < _)
      linarith
    have h' : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, 2 * ρ ≤ dist (d.z i) p) ∧ 0 < ρ :=
      (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨ρ, h1, h2⟩ := h'.exists
    exact ⟨ρ, h2, h1⟩
  obtain ⟨T, hTq, hTlo, hThi⟩ : ∃ T : ℝ, (q : ℝ) ≤ T ∧ -T ≤ q ∧
      ((∀ j, ∀ t ≤ -T, ‖η j t‖ < ρ) ∧ ∀ j, ∀ t ≥ T, ‖p - z j‖ + ρ < ‖η j t‖) := by
    have h1 : ∀ᶠ T : ℝ in atTop, ∀ j, ∀ t ≤ -T, ‖η j t‖ < ρ := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨S, hS⟩ := eventually_atBot.1 ((ha (r.s x j).label).tip.zero.norm.eventually_lt_const
        (show ‖(0 : ℂ)‖ < ρ by rwa [norm_zero]))
      filter_upwards [eventually_ge_atTop (-S)] with T hT t ht
      exact hS t (by linarith)
    have h2 : ∀ᶠ T : ℝ in atTop, ∀ j, ∀ t ≥ T, ‖p - z j‖ + ρ < ‖η j t‖ := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨S, hS⟩ := eventually_atTop.1 ((tendsto_norm_cobounded_atTop.comp
        (ha (r.s x j).label).tip.infty).eventually_gt_atTop (‖p - z j‖ + ρ))
      filter_upwards [eventually_ge_atTop S] with T hT t ht
      exact hS t (hT.trans ht)
    obtain ⟨T, h3, h4, h5, h6⟩ := ((eventually_ge_atTop (q : ℝ)).and
      ((eventually_ge_atTop (-(q : ℝ))).and (h1.and h2))).exists
    exact ⟨T, h3, by linarith, h5, h6⟩
  -- the cut schedule
  set u : Fin m → ℝ := fun j => match (r.s x j).atCut with
    | .seed => -T
    | .cut v => v
    | .full => T with hu
  set s' : Schedule n m := fun j => ⟨(r.s x j).label, .cut (u j), (r.s x j).showMark⟩ with hs'
  set S : Fin m → Set ℂ := fun j => insert (z j) ((fun t => η j t + z j) '' Iic (u j)) with hS
  have hfit : d.cutsFit (r.γ x) s' := fun j => by
    show Ray.live _ _ (u j)
    rw [harU, hk]
    exact Lib.N29_1.live_sequence (ha _).tip _ _
  have hfar : ∀ j, ∀ w ∈ ball p ρ, w ≠ z j ∧ ∀ v : ℂ, ‖v‖ < ρ → w ≠ v + z j := by
    intro j w hw
    have h1 := hρz (r.s x j).label
    rw [mem_ball] at hw
    have h2 := dist_triangle_left (z j) p w
    refine ⟨fun h => ?_, fun v hv h => ?_⟩
    · rw [h, dist_self] at h2; change 2 * ρ ≤ dist (z j) p at h1; linarith [h ▸ hw]
    · have h3 : dist w (z j) = ‖v‖ := by rw [h, dist_eq_norm, add_sub_cancel_right]
      change 2 * ρ ≤ dist (z j) p at h1
      linarith
  have hseedS : ∀ j, (r.s x j).atCut = .seed → ∀ w ∈ S j, w ∉ ball p ρ := by
    intro j hj w hw hb
    have huj : u j = -T := by simp only [hu, hj]
    rcases hw with rfl | ⟨t, ht, rfl⟩
    · exact (hfar j _ hb).1 rfl
    · exact (hfar j _ hb).2 _ (hThi.1 j t (huj ▸ ht)) rfl
  have hin : ∀ j, seen j ∩ ball p ρ ⊆ S j := by
    rintro j w ⟨hw, hb⟩
    cases h : (r.s x j).atCut with
    | seed =>
      rw [hseed j h] at hw
      exact absurd hw (hfar j w hb).1
    | cut v =>
      have huj : u j = v := by simp only [hu, h]
      rw [hcut j v h] at hw
      simpa only [hS, huj] using hw
    | full =>
      have huj : u j = T := by simp only [hu, h]
      rcases (hful j h).1 hw with rfl | ⟨t, -, rfl⟩
      · exact Or.inl rfl
      refine Or.inr ⟨t, huj.symm ▸ ?_, rfl⟩
      by_contra hlt
      have h1 := hThi.2 j t (le_of_lt (not_le.1 hlt))
      have h2 : ‖η j t‖ ≤ ‖p - z j‖ + ‖η j t + z j - p‖ := by
        have := norm_add_le (p - z j) (η j t + z j - p)
        rwa [show p - z j + (η j t + z j - p) = η j t by ring] at this
      rw [mem_ball, dist_eq_norm] at hb
      linarith
  have hout : ∀ j, S j ∩ ball p ρ ⊆ seen j := by
    rintro j w ⟨hw, hb⟩
    cases h : (r.s x j).atCut with
    | seed => exact absurd hb (hseedS j h w hw)
    | cut v =>
      have huj : u j = v := by simp only [hu, h]
      rw [hcut j v h]
      simpa only [hS, huj] using hw
    | full =>
      have huj : u j = T := by simp only [hu, h]
      exact (hful j h).2 T (by simpa only [hS, huj] using hw)
  have hScl : ∀ j, IsCompact (S j) := by
    intro j
    have h1 := Lib.N25_1Fin.isCompact_trace' (hηc j) (ha (r.s x j).label).tip.zero (u j)
    have e : S j = (fun w => w + z j) '' (a (r.s x j).label).trace (u j) := by
      show _ = (fun w => w + z j) '' insert 0 (η j '' Iic (u j))
      rw [image_insert_eq, zero_add, image_image]
    rw [e]
    exact h1.image (continuous_id.add continuous_const)
  set K' : Set ℂ := ⋃ j, S j with hK'
  have hK'c : IsCompact K' := isCompact_iUnion hScl
  have hunion : Schedule.union d.b.U d.z (r.γ x) s' = K' := by
    have e : ∀ j, (s' j).seen d.b.U d.z (r.γ x) = S j := fun j => hfront _ (u j)
    unfold Schedule.union
    rw [iUnion_congr e, ← hK', hK'c.isClosed.closure_eq, hU]
    exact univ_inter _
  set K : Set ℂ := closure (⋃ j, seen j) with hK
  have hKK' : ∀ w ∈ ball p ρ, (w ∈ K ↔ w ∈ K') := by
    intro w hw
    constructor
    · intro h
      have h1 : K ⊆ K' ∪ (ball p ρ)ᶜ := by
        refine closure_minimal (iUnion_subset fun j v hv => ?_)
          (hK'c.isClosed.union isOpen_ball.isClosed_compl)
        by_cases hb : v ∈ ball p ρ
        · exact Or.inl (mem_iUnion.2 ⟨j, hin j ⟨hv, hb⟩⟩)
        · exact Or.inr hb
      exact (h1 h).resolve_right (not_not_intro hw)
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact subset_closure (mem_iUnion.2 ⟨j, hout j ⟨hj, hw⟩⟩)
  have hcompl : points (r.complement x) = Kᶜ := by
    show points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) = _
    rw [Lib.N25_1Fin.points_outside]
    show points d.b.U \ K = Kᶜ
    rw [show points d.b.U = univ by rw [hU]; rfl]
    exact (compl_eq_univ_sdiff K).symm
  -- a component of the complement next to `p`
  obtain ⟨w', ⟨hw'b, hw'z⟩, hw'off⟩ : (ball p (ρ / 4) \ range d.z ∩
      {w : ℂ | ∀ j t, w ≠ η j t + z j}).Nonempty := by
    refine (dense_off (fun j => a (r.s x j).label) (fun j => ha _) z).inter_open_nonempty _
      (isOpen_ball.sdiff (finite_range d.z).isClosed) ?_
    exact (infinite_of_mem_nhds p (ball_mem_nhds p (by positivity))).sdiff (finite_range d.z)
      |>.nonempty
  have hw'ρ : w' ∈ ball p ρ := ball_subset_ball (by linarith) hw'b
  have hw'K' : w' ∉ K' := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases hj with h1 | ⟨t, -, h1⟩
    · exact hw'z ⟨_, h1.symm⟩
    · exact hw'off j t h1.symm
  obtain ⟨R₀, hR₀⟩ := (hK'c.isBounded.union (isBounded_ball (x := p) (r := ρ))).subset_ball 0
  set R : ℝ := max R₀ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbig : K' ∪ ball p ρ ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  set V : Window := win (ball 0 R) with hV
  have hpV : points V = ball 0 R := isOpen_ball.interior_eq
  have hVin : insideCompactly V d.b.U := by
    refine ⟨?_, ?_⟩
    · rw [hpV]; exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    · rw [hU]; exact subset_univ _
  have hVs : smoothBoundary V := by
    set g : ℝ → ℂ := fun t => R * cis t with hg
    have hgd : ∀ t : ℝ, HasDerivAt g (R * (cis t * Complex.I)) t := fun t => by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
      simpa [g, cis] using h.const_mul (R : ℂ)
    refine ⟨1, fun _ => g, ?_, fun i j h => absurd (Subsingleton.elim i j) h, fun _ => ?_⟩
    · rw [hpV, frontier_ball _ hR0.ne', iUnion_const]
      ext w
      rw [mem_sphere_zero_iff_norm]
      constructor
      · intro hw
        refine ⟨w.arg, ?_⟩
        show (R : ℂ) * Complex.exp (w.arg * Complex.I) = w
        rw [← hw, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨t, rfl⟩
        rw [hg]
        simp [cis, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR0]
    refine ⟨?_, fun t => ?_, fun t => ?_, fun s hs t ht hst => ?_⟩
    · exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
    · simp only [g, cis, fullTurn]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [(hgd t).deriv]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR0.ne')
        (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
    · have h1 : cis s = cis t := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR0.ne') hst
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      have h2 : s = t + k * (2 * π) := by
        have := congrArg Complex.im hk
        simpa using this
      have h3 : k = 0 := by
        have hs2 : s < 2 * π := hs.2
        have ht2 : t < 2 * π := ht.2
        have h4 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, ht.1]
        have h5 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hs.1]
        have h6 : k < 1 := by exact_mod_cast h4
        have h7 : -1 < k := by exact_mod_cast h5
        omega
      rw [h2, h3]; simp
  set A : Set ℂ := connectedComponentIn (points V \ K') w' with hA
  have hw'V : w' ∈ points V \ K' := ⟨hpV ▸ hbig (Or.inr hw'ρ), hw'K'⟩
  have hfe := hacc s' hfit (fun j => ⟨_, rfl⟩) V hVin hVs
    (hunion ▸ hpV ▸ subset_union_left.trans hbig) A (hunion ▸ ⟨w', hw'V, rfl⟩)
  -- the frontier of that component is infinite near `p`
  have hAo : IsOpen A := (hpV ▸ isOpen_ball.sdiff hK'c.isClosed).connectedComponentIn
  have hAsub : A ⊆ points V \ K' := connectedComponentIn_subset _ _
  have hpK' : p ∈ K' := by
    have hqu : (q : ℝ) ≤ u₀ := le_of_lt hq
    exact mem_iUnion.2 ⟨j₀, hin j₀ ⟨hu₀ (Or.inr ⟨q, hqu, rfl⟩), mem_ball_self hρ⟩⟩
  set d₀ := dist w' p with hd₀
  have hd₀0 : 0 < d₀ := dist_pos.2 fun h => hw'K' (h ▸ hpK')
  have hd₀ρ : d₀ < ρ / 4 := hw'b
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hAo w' (mem_connectedComponentIn hw'V)
  set ε' := min ε (ρ / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hfr : ∀ v ∈ Ioo d₀ (d₀ + ε'), ∃ y ∈ closure A \ A, dist y p = v := by
    intro v hv
    have hv0 : 0 < v := hd₀0.trans hv.1
    have hvρ : v < ρ / 2 := by linarith [hv.2, min_le_right ε (ρ / 4)]
    have hsA : (sphere p v ∩ A).Nonempty := by
      refine ⟨p + ((v / d₀ : ℝ) : ℂ) * (w' - p), ?_, hεA ?_⟩
      · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← dist_eq_norm, ← hd₀, div_mul_cancel₀ _ hd₀0.ne']
      · have e : p + ((v / d₀ : ℝ) : ℂ) * (w' - p) - w' = ((v / d₀ - 1 : ℝ) : ℂ) * (w' - p) := by
          push_cast; ring
        have h1 : 0 ≤ v / d₀ - 1 := by
          rw [sub_nonneg, one_le_div hd₀0]; exact hv.1.le
        rw [mem_ball, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1,
          ← dist_eq_norm, ← hd₀, sub_mul, one_mul, div_mul_cancel₀ _ hd₀0.ne']
        linarith [hv.2, min_le_left ε (ρ / 4)]
    have hsK : ∃ y ∈ sphere p v, y ∈ K' := by
      have hc : ContinuousOn (fun t => dist (η j₀ t + z j₀) p) (Icc (-T) q) :=
        (((hηc j₀).add continuous_const).dist continuous_const).continuousOn
      have hlo : v ≤ dist (η j₀ (-T) + z j₀) p := by
        have h1 := hThi.1 j₀ (-T) le_rfl
        have h2 := hρz (r.s x j₀).label
        have h3 := dist_triangle (z j₀) (η j₀ (-T) + z j₀) p
        rw [dist_eq_norm (z j₀) (η j₀ (-T) + z j₀), sub_add_cancel_right, norm_neg] at h3
        change 2 * ρ ≤ dist (z j₀) p at h2
        linarith
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' hTlo hc
        (show v ∈ Icc (dist (η j₀ q + z j₀) p) (dist (η j₀ (-T) + z j₀) p) from
          ⟨by rw [← hp, dist_self]; exact hv0.le, hlo⟩)
      have htu₀ : t ≤ u₀ := ht.2.trans (le_of_lt hq)
      refine ⟨_, htv, mem_iUnion.2 ⟨j₀, hin j₀ ⟨hu₀ (Or.inr ⟨t, htu₀, rfl⟩), ?_⟩⟩⟩
      rw [mem_ball]
      exact htv.trans_lt (by linarith)
    obtain ⟨y₁, hy₁, hy₁K⟩ := hsK
    by_contra hno
    have h1 : sphere p v ⊆ A :=
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) p v
        ).subset_of_closure_inter_subset hAo hsA fun y hy => by
          by_contra h
          exact hno ⟨y, ⟨hy.1, h⟩, hy.2⟩
    exact (hAsub (h1 hy₁)).2 hy₁K
  set B : Set ℂ := (closure A \ A) ∩ ball p (ρ / 2) with hB
  have hBinf : B.Infinite := by
    have h1 : Ioo d₀ (d₀ + ε') ⊆ (fun y => dist y p) '' B := fun v hv => by
      obtain ⟨y, hy, he⟩ := hfr v hv
      refine ⟨y, ⟨hy, ?_⟩, he⟩
      rw [mem_ball, he]
      linarith [hv.2, min_le_right ε (ρ / 4)]
    exact ((Ioo_infinite (by linarith)).mono h1).of_image _
  obtain ⟨O, F, hO, ⟨⟨-, -, hbij, -, -⟩, hFc⟩, hE⟩ := hfe
  have hOo : IsOpen O := by
    obtain ⟨l, c, ρc, -, -, rfl⟩ := hO
    exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hOb : Bornology.IsBounded O := by
    obtain ⟨l, c, ρc, -, -, rfl⟩ := hO
    exact isBounded_ball.subset sdiff_subset
  have hBf : B ⊆ localCoord F '' frontier O := by
    rintro y ⟨⟨hyc, hyA⟩, -⟩
    have h1 : closure (pt '' A) ⊆ F '' closure (pt '' O) := by
      refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hFc).isClosed
      rw [← hbij.image_eq]
      exact image_mono subset_closure
    have h2 : closure (pt '' O) ⊆ pt '' closure O :=
      closure_minimal (image_mono subset_closure)
        (hOb.isCompact_closure.image OnePoint.continuous_coe).isClosed
    obtain ⟨P', hP', he⟩ := h1 (image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem pt hyc))
    obtain ⟨x₀, hx₀, rfl⟩ := h2 hP'
    refine ⟨x₀, ?_, ?_⟩
    · rw [hOo.frontier_eq]
      refine ⟨hx₀, fun h => hyA ?_⟩
      have h3 := hbij.mapsTo (mem_image_of_mem pt h)
      rw [he] at h3
      exact OnePoint.coe_injective.mem_set_image.1 h3
    · show value (F (pt x₀)) = y
      rw [he]; rfl
  obtain ⟨y, hyB, hyE⟩ := (hBinf.sdiff (hE.image (localCoord F))).nonempty
  obtain ⟨x₀, hx₀, rfl⟩ := hBf hyB
  set y := localCoord F x₀ with hy
  have hyV : y ∉ frontier (points V) := by
    rw [hpV]
    intro h
    rw [isOpen_ball.frontier_eq] at h
    exact h.2 (hbig (Or.inr (ball_subset_ball (by linarith) hyB.2)))
  obtain ⟨j, F0, s0, t0, -, -, -, -, hF0, hreal, hhalf, -⟩ :
      ∃ j, oneSidedAccess ((d.arc (r.γ x) ∘ s') j) A O (localCoord F) x₀ := by
    by_contra h
    exact hyE ⟨x₀, ⟨hx₀, hyV, h⟩, rfl⟩
  change F0 0 = y at hF0
  have htr : F0 '' (Complex.ofReal '' Ioo (-1) 1) ⊆ S j := by
    rw [hreal]
    intro w hw
    have hc : (d.arc (r.γ x) ∘ s') j = Ray.front d.b.U (z j) (r.γ x (r.s x j).label) (u j) := rfl
    have hSj : S j = ((d.arc (r.γ x) ∘ s') j).finiteTrace := by rw [hc]; exact (hfront _ (u j)).symm
    rw [hSj]
    set c := (d.arc (r.γ x) ∘ s') j
    have h1 : pt w ∈ (c.part s0 t0).trace := by
      obtain ⟨v, hv, he⟩ := hw
      exact ⟨v, Ioo_subset_Icc_self hv, he⟩
    unfold Curve.part at h1
    rw [Lib.N30_2Trace.trace_ofFun (f := fun v => c.run (s0 + (t0 - s0) * v))
      ((Lib.N17_2Window.continuous_run c).comp
        (by fun_prop : Continuous fun v => s0 + (t0 - s0) * v)).continuousOn] at h1
    obtain ⟨v, -, he⟩ := h1
    have hrun : c.run (s0 + (t0 - s0) * v) ∈ c.trace := by
      rw [Lib.N17_2Window.run_eq]
      refine ⟨projIcc 0 1 zero_le_one (s0 + (t0 - s0) * v), Subtype.coe_prop _, ?_⟩
      rw [Lib.N17_2Window.run_eq, projIcc_val]
    show pt w ∈ c.trace
    exact he ▸ (show (fun v => c.run (s0 + (t0 - s0) * v)) v ∈ c.trace from hrun)
  -- a short real interval on which the access is on a rational trace
  obtain ⟨δ₀, hδ₀, hδ₀1, hnear⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ w : ℂ, ‖w‖ ≤ δ₀ → F0 w ∈ ball p ρ := by
    have h : F0 ⁻¹' ball y (ρ / 2) ∈ 𝓝 (0 : ℂ) :=
      F0.continuous.continuousAt.preimage_mem_nhds (hF0 ▸ ball_mem_nhds _ (half_pos hρ))
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun w hw => ?_⟩
    have h1 : F0 w ∈ ball y (ρ / 2) :=
      hb (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _)))
    have h2 := hyB.2
    rw [mem_ball] at h1 h2 ⊢
    linarith [dist_triangle (F0 w) y p]
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := half_pos hδ₀
  have hmemS : ∀ v ∈ Icc (-δ) δ, F0 v ∈ S j ∧ F0 v ∈ ball p ρ := fun v hv => by
    have h1 : |v| ≤ δ := abs_le.2 hv
    refine ⟨htr (mem_image_of_mem F0 (mem_image_of_mem _ ⟨?_, ?_⟩)),
      hnear _ (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)⟩
    · linarith [hv.1]
    · linarith [hv.2]
  have hj : (r.s x j).atCut ≠ .seed := fun h => by
    have h1 := hmemS 0 ⟨by linarith, hδ0.le⟩
    exact hseedS j h _ h1.1 h1.2
  have hrun : ∀ v ∈ Icc (-δ) δ, ∃ τ ≤ u j, η j τ = F0 v - z j := fun v hv => by
    obtain ⟨h1, h2⟩ := hmemS v hv
    rcases h1 with h1 | ⟨τ, hτ, he⟩
    · exact absurd h1 (hfar j _ h2).1
    · exact ⟨τ, hτ, eq_sub_of_add_eq he⟩
  obtain ⟨t, htu, hint⟩ : ∃ t : ℚ, (t : ℝ) < u j ∧
      (interior (Icc (-δ) δ ∩ {v : ℝ | F0 v - z j ∈ insert 0 (η j '' Iic (t : ℝ))})).Nonempty := by
    by_contra hno
    push Not at hno
    have hFr : Continuous fun v : ℝ => F0 v - z j :=
      (F0.continuous.comp Complex.continuous_ofReal).sub continuous_const
    have hC : ∀ t : ℚ,
        IsClosed (Icc (-δ) δ ∩ {v : ℝ | F0 v - z j ∈ insert 0 (η j '' Iic (t : ℝ))}) :=
      fun t => isClosed_Icc.inter ((Lib.N25_1Fin.isCompact_trace' (hηc j)
        (ha (r.s x j).label).tip.zero t).isClosed.preimage hFr)
    have hd : Dense (⋂ t : {t : ℚ // (t : ℝ) < u j},
        (Icc (-δ) δ ∩ {v : ℝ | F0 v - z j ∈ insert 0 (η j '' Iic ((t : ℚ) : ℝ))})ᶜ) :=
      dense_iInter_of_isOpen (fun t => (hC t).isOpen_compl)
        fun t => interior_eq_empty_iff_dense_compl.1 (hno t t.2)
    have hE1 : {v : ℝ | F0 v - z j = η j (u j)}.Subsingleton := fun v hv w hw =>
      Complex.ofReal_injective (F0.injective (sub_left_injective (hv.trans hw.symm)))
    obtain ⟨v, ⟨hv, hv1⟩, hv2⟩ :=
      hd.inter_open_nonempty (Ioo (-δ) δ \ {v : ℝ | F0 v - z j = η j (u j)})
      (isOpen_Ioo.sdiff (isClosed_eq hFr continuous_const))
      ((Ioo_infinite (by linarith)).sdiff hE1.finite).nonempty
    obtain ⟨τ, hτ, he⟩ := hrun v (Ioo_subset_Icc_self hv)
    have hτ' : τ < u j := lt_of_le_of_ne hτ fun h => hv1 (by rw [mem_ofPred_eq, ← he, h])
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hτ'
    exact mem_iInter.1 hv2 ⟨t, ht2⟩ ⟨Ioo_subset_Icc_self hv, Or.inr ⟨τ, ht1.le, he⟩⟩
  obtain ⟨c, hc⟩ := hint
  obtain ⟨h, hh, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hcδ : c ∈ Icc (-δ) δ := (interior_subset hc).1
  set κ := min (h / 2) (δ₀ / 2) with hκ
  have hκ0 : 0 < κ := lt_min (half_pos hh) (half_pos hδ₀)
  set G : ℂ ≃ₜ ℂ := ((Homeomorph.mulLeft₀ (κ : ℂ) (Complex.ofReal_ne_zero.2 hκ0.ne')).trans
    (Homeomorph.addLeft (c : ℂ))).trans F0 with hG
  have hGv : ∀ w, G w = F0 (c + κ * w) := fun w => rfl
  have hsmall : ∀ w : ℂ, ‖w‖ < 1 → ‖(c : ℂ) + κ * w‖ ≤ δ₀ := fun w hw => by
    have h1 : ‖(c : ℂ)‖ ≤ δ := by rw [Complex.norm_real]; exact abs_le.2 hcδ
    have h2 : ‖(κ : ℂ) * w‖ ≤ κ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
      exact mul_le_of_le_one_right hκ0.le hw.le
    linarith [norm_add_le (c : ℂ) (κ * w), min_le_right (h / 2) (δ₀ / 2)]
  obtain ⟨f, ρf, hρf, hfc, hfi, hfd, hfm, hfr'⟩ := half_chart G
  refine ⟨j, t, f, ρf, ?_, ?_⟩
  · cases hcj : (r.s x j).atCut with
    | seed => exact absurd hcj hj
    | cut v =>
      have huj : u j = v := by simp only [hu, hcj]
      exact (huj ▸ htu).le
    | full => trivial
  have hat : Ray.atClock (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) t =
      ((a (r.s x j).label).addIndex (k (r.s x j).label)).absolute t := by
    rw [harU, hk]; exact Lib.N29_7.Cuts.atClock_sequence (ha _).tip _ _
  refine ⟨?_, ?_, hρf, hfc, hfi, hfd, ?_, ?_⟩
  · rw [harU, hk]; exact Lib.N29_1.live_sequence (ha _).tip _ _
  · rw [hat]
    have h1 := (ha (r.s x j).label).fresh t
    refine ⟨?_, ?_⟩
    · show η j (min (t : ℝ) t) ≠ 0
      rw [min_self]; exact h1.1
    · rintro ⟨v, hv, he⟩
      change η j (min (t : ℝ) v) = η j (min (t : ℝ) t) at he
      rw [min_self, min_eq_right (le_of_lt hv)] at he
      exact h1.2 ⟨v, hv, he⟩
  · intro w hw
    obtain ⟨v, hv, he⟩ := hfm hw
    have h1 : ‖(c : ℂ) + κ * v‖ ≤ δ₀ := hsmall v (mem_ball_zero_iff.1 hv.2)
    have h2 : F0 (c + κ * v) ∈ A := by
      refine hhalf (mem_image_of_mem F0 ⟨?_, ?_⟩)
      · show (0 : ℝ) < ((c : ℂ) + κ * v).im
        simpa using mul_pos hκ0 hv.1
      · exact mem_ball_zero_iff.2 (h1.trans_lt (by linarith))
    rw [hcompl, ← he, hGv]
    exact fun h3 => (hAsub h2).2 ((hKK' _ (hnear _ h1)).1 h3)
  · intro w hw
    obtain ⟨v, hv, he⟩ := hfr' w hw
    have h1 : c + κ * v ∈ ball c h := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hκ0]
      have := mul_le_of_le_one_right hκ0.le hv.le
      linarith [min_le_left (h / 2) (δ₀ / 2)]
    have h2 := (interior_subset (hball h1)).2
    rw [hat]
    show f w - z j ∈ insert 0 ((fun v => η j (min (t : ℝ) v)) '' Iic (t : ℝ))
    rw [he, hGv, show (c : ℂ) + κ * v = ((c + κ * v : ℝ) : ℂ) by push_cast; ring,
      image_congr (s := Iic (t : ℝ)) (g := η j) fun v hv => by rw [min_eq_right (mem_Iic.1 hv)]]
    exact h2

/-! ### The rays of a sample -/

private theorem ae_curvy (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (i : Fin n) :
    ∀ᵐ x ∂P, ∃ a : PlaneRay, Curvy a ∧ ∃ k : ℤ, r.γ x i = (a.addIndex k).sequence := by
  have hq : d.p.good := hr.1.1
  obtain ⟨-, -, hs⟩ := hr.1.2.2.2.2.2.2.1 i
  obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hray : ∀ᵐ v ∂d.p.rayLaw, (∀ q : ℚ, v.freshTip q) ∧
      ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = v.η t := by
    refine (ae_all_iff.2 fun q : ℚ => ?_).and
      ((Lib.N23_1Fin.ae_injective_logLift hq hr.1.2.1).mono fun v h => h.2.2)
    exact Lib.N38_6Fin.freshStep d.p.q d.p.ρ d.p.μ hq.1 hq.2 q
  have hent : ∀ᵐ y ∂entrance d.p, Lib.N29_1.TipProps y.1 ∧ Curvy y.1 := by
    have h2 := hray
    rw [← Lib.N24_5.Closed.map_fst_entrance hq] at h2
    filter_upwards [Lib.N46_3Fin.ent_facts hq, ae_of_ae_map measurable_fst.aemeasurable h2]
      with y h1 h2
    exact ⟨h1.2, ⟨h1.2, h2.1, h2.2⟩⟩
  rw [← he.2] at hent
  filter_upwards [hal, ae_of_ae_map he.1 hent] with x h3 hx
  obtain ⟨k, -, hk⟩ := h3
  exact ⟨e x, hx.2, k, hk⟩

/-- **The bank clause is not empty**: in the plane, on a positive record, there is almost
surely a half disc chart at a bank. -/
theorem exists_chart (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) :
    ∀ᵐ x ∂P.restrict r.positive, ∃ (j : Fin m) (t : ℚ) (f : ℂ → ℂ) (R : ℝ),
      ChartAt r x j t f R := by
  have hsm : AEMeasurable r.s P := by
    rcases hr.2 with h | h
    · exact h.1
    · exact h.1.1
  have hseed : MeasurableSet {q : Request n | q.atCut = .seed} :=
    ⟨{p | p.2.1 = .seed}, (measurable_fst.comp measurable_snd) Lib.N30_2Rec.measurableSet_seed, rfl⟩
  have hpos : NullMeasurableSet r.positive P := by
    have h1 : MeasurableSet {s : Schedule n m | Schedule.positive s} := by
      have e : {s : Schedule n m | Schedule.positive s} =
          ⋃ i, (fun s : Schedule n m => s i) ⁻¹' {q : Request n | q.atCut = .seed}ᶜ := by
        ext s
        simp [Schedule.positive]
      rw [e]
      exact MeasurableSet.iUnion fun i => measurable_pi_apply i hseed.compl
    exact hsm.nullMeasurableSet_preimage h1
  rw [ae_restrict_iff'₀ hpos]
  filter_upwards [ae_all_iff.2 (ae_curvy P r hr hU), n30_1 d P r.h r.γ hr.1] with x hc hacc hx
  choose a ha hk using hc
  exact chart_at r x hU a ha hk hx (hacc m)

end IGBlueprint.PrintedIV
