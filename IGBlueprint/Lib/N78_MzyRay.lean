import IGBlueprint.Lib.N78_MofRay
import IGBlueprint.Lib.N78_GpzRay
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N78_1Transport
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N78_MypTop

/-!
# Node 78.1, `TrialBackStep`: the ray of an auxiliary lands

`Ends u γ`: the limit path of the ray `γ` from the seed `u` ends on the boundary of the half plane and the ray lands there. It does not depend on the real part of `u` (`ends_shift`), so
one Borel set of rays carries the law of each pair. **`ae_ends`**: for almost every trial each auxiliary whose lens exists has `Ends`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.E3.RayW (Good win_eq limit_of_good measurableSet_good translate_pt translate_cont')

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveMeas.sph_borel
attribute [local irreducible] sdist

def Ends (u : ℂ) (γ : Ray) : Prop := (Ray.limitPath hWin u γ).finish ∈ closure half \ half ∧ Ray.lands hWin u γ (Ray.limitPath hWin u γ).finish

/-- Near points have a small distance. -/
theorem near_of (w : Sph) {S : Set Sph} (hS : S ∈ 𝓝 w) : ∃ δ : ℝ, 0 < δ ∧ ∀ z, sdist z w < δ → z ∈ S := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨δ, h0, h⟩ := Metric.mem_nhds_iff.1 hS
  exact ⟨δ, h0, fun z hz => h (Metric.mem_ball.2 ((CurveBorel.dist_le_sdist z w).trans_lt hz))⟩

theorem lands_shift {u u' : ℂ} (hu : u.im = 1) (hu' : u'.im = 1) {γ : Ray} {w : Sph} (h : Ray.lands hWin u γ w) :
    Ray.lands hWin u' γ (translate (u' - u) w) := by
  rw [N78_1.lands_iff hu'] 
  rw [N78_1.lands_iff hu] at h
  intro ε hε
  have h1 : {z : Sph | sdist (translate (u' - u) z) (translate (u' - u) w) < ε} ∈ 𝓝 w := by
    have h2 : Continuous fun z : Sph => sdist (translate (u' - u) z) (translate (u' - u) w) :=
      N17_2Moves.continuous_sdist.comp ((translate_cont' _).prodMk continuous_const)
    exact (isOpen_lt h2 continuous_const).mem_nhds (by show sdist _ _ < ε; rw [CurveBorel.sdist_self]; exact hε)
  obtain ⟨δ, h0, hδ⟩ := near_of w h1
  obtain ⟨i, hi⟩ := h δ h0
  refine ⟨i, fun t ht hit => ?_⟩
  have h3 := hδ _ (hi t ht hit)
  rw [mem_ofPred_eq, translate_pt] at h3
  rwa [show N78_1.path γ t + (u - Complex.I) + (u' - u) = N78_1.path γ t + (u' - Complex.I) by ring] at h3

theorem bd_iff {z : Sph} : z ∈ closure half \ half ↔ z = pole ∨ ∃ y : ℝ, z = realPt y := by
  constructor
  · rintro ⟨h, hn⟩; exact (N78_Myp.cl_cases h).resolve_left hn
  · rintro (rfl | ⟨y, rfl⟩)
    · exact ⟨N17_2Chart.pole_mem, by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e⟩
    · refine ⟨N9_8.realPt_mem_closure_half y, ?_⟩
      rintro ⟨w, hw, e⟩
      have h1 : w = (y : ℂ) := OnePoint.coe_injective e
      have h2 : 0 < w.im := hw
      rw [h1, Complex.ofReal_im] at h2; exact lt_irrefl _ h2

theorem finish_shift {u u' : ℂ} (hu : u.im = 1) (hu' : u'.im = 1) {γ : Ray} (hγ : γ ∈ Good) :
    (Ray.limitPath hWin u' γ).finish = translate (u' - u) (Ray.limitPath hWin u γ).finish := by
  obtain ⟨c, h1, -, e1⟩ := limit_of_good hγ hu
  obtain ⟨c', h2, -, e2⟩ := limit_of_good hγ hu'
  obtain rfl : c = c' := tendsto_nhds_unique h1 h2
  rw [e1, e2, N6_3Fin.map_finish_of (translate_cont' u), N6_3Fin.map_finish_of (translate_cont' u')]
  induction c.finish using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show translate u' (pt z) = translate (u' - u) (translate u (pt z))
    rw [translate_pt, translate_pt, translate_pt]
    congr 1; ring

theorem ends_shift {u u' : ℂ} (hu : u.im = 1) (hu' : u'.im = 1) {γ : Ray} (hγ : γ ∈ Good) (h : Ends u γ) : Ends u' γ := by
  have e := finish_shift hu hu' hγ
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by rw [e]; exact lands_shift hu hu' h2⟩
  rw [e]
  rcases bd_iff.1 h1 with h3 | ⟨y, h3⟩
  · rw [h3]; exact bd_iff.2 (Or.inl rfl)
  · rw [h3]
    refine bd_iff.2 (Or.inr ⟨y + (u' - u).re, ?_⟩)
    show pt ((y : ℂ) + (u' - u)) = pt ((y + (u' - u).re : ℝ) : ℂ)
    congr 1
    apply Complex.ext <;> simp [hu, hu']

theorem ends_meas {u : ℂ} (hu : u.im = 1) : MeasurableSet (Good ∩ {γ | Ends u γ}) := by
  have hf : Measurable fun γ : Ray => (N78_Mpk.closed u γ).finish := E3.measurable_finish78.comp (N78_Mpk.measurable_closed u)
  have h1 : MeasurableSet {γ : Ray | (N78_Mpk.closed u γ).finish ∈ closure half \ half} :=
    hf (isClosed_closure.measurableSet.diff N17_2Far.isOpen_half.measurableSet)
  have h2 : MeasurableSet {γ : Ray | LandsQ (fun i => RayW.win i) γ u (N78_Mpk.closed u γ).finish} :=
    (measurable_id.prodMk (measurable_const.prodMk hf)) (measurableSet_landsQ (fun i => RayW.win i))
  refine (measurableSet_good.inter (h1.inter h2)).congr (Set.ext fun γ => and_congr_right fun hγ => ?_)
  have hr : ∀ i, γ i ∈ N22_1.PrefixRegular := hγ.1
  show _ ↔ Ends u γ
  unfold Ends
  rw [N78_Mpk.closed_eq hr, lands_iff (V := fun i => RayW.win i) (fun i => win_eq hu i) (fun i => (hr i).1)]
  rfl

theorem side_ends {p : PairParameters} (hp : p.good) (σ c : Bool) {u : ℂ} (hu : u.im = 1) (hg : ∀ᵐ γ ∂sideRayLaw p σ c u, γ ∈ Good) :
    ∀ᵐ γ ∂sideRayLaw p σ c u, γ ∈ Good ∩ {γ | Ends u γ} := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have huH : u ∈ H := by show 0 < u.im; rw [hu]; exact one_pos
  have hb : (N78_Mof.bnk p σ).valid := N63_3Fin.two_valid _ _
  have hr := (N43_2Fin.version (θ := rayAngle p σ c) hk hb huH).1
  rw [N78_Mof.sideLaw_eq hk σ c huH] at hg ⊢
  refine (ae_map_iff hr.aemeasurable (ends_meas hu)).2 ?_
  filter_upwards [(ae_map_iff hr.aemeasurable measurableSet_good).1 hg, N62_2Fin.ae_wlk (θ := rayAngle p σ c) hk hb huH] with h a1 ⟨q, W⟩
  refine ⟨a1, ?_⟩
  have e : (Ray.limitPath hWin u (halfRay p.q (rayAngle p σ c) (N78_Mof.bnk p σ) u h)).finish = q := W.finish
  show Ends u _
  unfold Ends
  rw [e]
  exact ⟨by rw [← N7_4.frontier_half_eq]; exact W.front, N43_2Fin.lands_iff.2 W.lim⟩

/-- **The rays of almost every trial land.** -/
theorem ae_ends {p : PairParameters} {P : Measure DirectedPair} {e : Exp} (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)}
    [hκm : IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    ∀ᵐ z ∂(P ⊗ₘ κ), ∀ i, (∃ l, lensProp e z.1 i l) → rayOf z.2 i ∈ Good ∧ Ends (chartSeed e z.1 i) (rayOf z.2 i) := by
  have s : E3.Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  refine ae_all_iff.2 fun i => ?_
  have hI : (Complex.I).im = 1 := Complex.I_im
  have h1 := N78_Gpz.ae_rays s i (ends_meas hI) fun x hx => by
    have hu := E3.seed_height hx
    have hg : ∀ᵐ γ ∂sideRayLaw p (e.side i) i (chartSeed e x i), γ ∈ Good :=
      (RayW.flow_good N78_TrlFin.halfRayConv hp (bankL p (e.side i)) (bankR p (e.side i)) (rayAngle p (e.side i) i * (Seed.flow p.q 0 0).σ) (RayW.seed_mem hx) hu).2
    show ∀ᵐ γ ∂sideRayLaw p (e.side i) i (chartSeed e x i), _
    exact (side_ends hp _ _ hu hg).mono fun γ hγ => ⟨hγ.1, ends_shift hu hI hγ.1 hγ.2⟩
  filter_upwards [h1] with z a1 hl
  exact ⟨(a1 hl).1, ends_shift hI (E3.seed_height hl) (a1 hl).1 (a1 hl).2⟩

end IGBlueprint.Lib.N78_Mzy
