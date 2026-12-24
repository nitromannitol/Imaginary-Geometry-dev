import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N78_MofEnd
import IGBlueprint.Lib.N78_MscMean

/-!
# Node 78.1, `OneField`: the ray of a side and the ray of the pocket

`side_ray`: the ray of the side chart of the experiment, moved by the chart of the pocket, has the law `pocketRayLaw`, and almost surely its
image in the plane under the side chart is the image under the chart of the gap.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.E3.Msc (sd)
open IGBlueprint.Lib.N64_3Fin (Good ae_good stem_closed stem_open)

attribute [-instance] curveTopology
attribute [local instance] CurveMeas.sph_borel

/-- The boundary data of the side of flag `σ`. -/
def bnk (p : PairParameters) (σ : Bool) : Steps := N63_3Fin.two (bankL p σ) (bankR p σ)

/-- The law of the ray of a side is the law of the ray `halfRay` of its boundary data. -/
theorem sideLaw_eq {p : PairParameters} (hk : flowing p.q) (σ c : Bool) {u : ℂ} (hu : u ∈ H) :
    sideRayLaw p σ c u = (bnk p σ).law.map (halfRay p.q (rayAngle p σ c) (bnk p σ) u) := by
  have hb : (bnk p σ).valid := N63_3Fin.two_valid _ _
  have hv := N43_2Fin.version (θ := rayAngle p σ c) hk hb hu
  have hl := N78_Mpk.half_law hv
  unfold sideRayLaw
  rw [N43_3Fin.maximal_congr (m' := fun v => (bnk p σ).mean (v + u) + rayAngle p σ c * (Seed.flow p.q 0 0).σ) fun v hv => ?_]
  · rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]
    rfl
  · show _ = (bnk p σ).mean (v + u) + _
    rw [show (bnk p σ).mean (v + u) = lensMean (bankL p σ) (bankR p σ) (v + u) from
      RayW.steps_mean (bankL p σ) (bankR p σ) (N25_1Fin.mem_around.1 hv)]

/-- The mean in the law of the pocket. -/
theorem pocketLaw_eq {p : PairParameters} (hp : p.good) {j near c : Bool} {θ : ℝ} {X : Curve} {z : ℂ}
    (hc : rayAngle p (flag j near) c = rayAngle p (flag j near) (!j) + θ) (h1 : (pocketOf X z).ofChord X)
    (h2 : (pocketOf X z).side = if near then Side.right else Side.left) :
    pocketRayLaw p.q (movingWord p j) θ X z =
      (sideRayLaw p (flag j near) c (pocketSeed X z)).map fun γ => (Ray.limitPath hWin (pocketSeed X z) γ).map (pocketOf X z).chart := by
  have hm := pocketMeanStep p hp j near X (pocketOf X z) h1 h2
  unfold pocketRayLaw sideRayLaw
  dsimp only
  rw [N43_3Fin.maximal_congr (m' := fun w => lensMean (bankL p (flag j near)) (bankR p (flag j near)) (w + pocketSeed X z) +
    rayAngle p (flag j near) c * (Seed.flow p.q 0 0).σ) fun v hv => ?_]
  show _ + θ * chi p.q = _ + _ * chi p.q
  rw [hm _ (N25_1Fin.mem_around.1 hv), hc]
  ring

/-- The good closed rays: in the closed half plane, and off the pole if this is asked. -/
def Gd (E : Prop) : Set Curve := {c | c.trace ⊆ closure half ∧ (E → Disjoint c.trace {pole})}

theorem meas_gd (E : Prop) : MeasurableSet (Gd E) := by
  have h1 := (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet
  have h2 := (N10_3Fin.isOpen_miss (isClosed_singleton (x := pole))).measurableSet
  by_cases hE : E
  · refine (h1.inter h2).congr (Set.ext fun c => ?_)
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hE⟩⟩
  · refine h1.congr (Set.ext fun c => ?_)
    exact ⟨fun h => ⟨h, fun h' => absurd h' hE⟩, fun h => h.1⟩

theorem ae_gd {p : PairParameters} (hp : p.good) (σ c : Bool) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ γ ∂sideRayLaw p σ c u, Ray.limitPath hWin u γ ∈ Gd (gapOf p σ < p.q * lam p.q) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb : (bnk p σ).valid := N63_3Fin.two_valid _ _
  have hr := (N43_2Fin.version (θ := rayAngle p σ c) hk hb hu).1
  rw [sideLaw_eq hk σ c hu]
  have hm : MeasurableSet {γ : Ray | (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ N78_Mpk.closed u γ ∈ Gd (gapOf p σ < p.q * lam p.q)} :=
    RayW.measurableSet_regular.inter (N78_Mpk.measurable_closed u (meas_gd _))
  have h1 : ∀ᵐ γ ∂(bnk p σ).law.map (halfRay p.q (rayAngle p σ c) (bnk p σ) u),
      (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ N78_Mpk.closed u γ ∈ Gd (gapOf p σ < p.q * lam p.q) := by
    refine (ae_map_iff hr.aemeasurable hm).2 ?_
    have h2 : ∀ᵐ h ∂(bnk p σ).law, gapOf p σ < p.q * lam p.q → (halfPath p.q (rayAngle p σ c) (bnk p σ) u h).finish ≠ pole := by
      by_cases hE : gapOf p σ < p.q * lam p.q
      · exact (ae_finish hp hE _ hu).mono fun h hh _ => hh
      · exact ae_of_all _ fun h hh => absurd hh hE
    filter_upwards [N78_Mpk.ae_regular (θ := rayAngle p σ c) hk hb hu, ae_good (θ := rayAngle p σ c) hk hb hu, h2] with h a1 a2 a3
    refine ⟨a1, ?_⟩
    rw [← N78_Mpk.closed_eq a1]
    refine ⟨stem_closed hu a2, fun hE => ?_⟩
    rw [Set.disjoint_singleton_right]
    rintro ⟨t, ht, e⟩
    change (halfPath p.q (rayAngle p σ c) (bnk p σ) u h).run t = pole at e
    rcases ht.2.eq_or_lt with h1 | h1
    · exact a3 hE (by rw [← e, h1]; rfl)
    rcases ht.1.eq_or_lt with h0 | h0
    · have h3 := N78_Mpk.half_start hk hb hu a2
      change (halfPath p.q (rayAngle p σ c) (bnk p σ) u h).run 0 = pt u at h3
      rw [h0, e] at h3
      exact OnePoint.infty_ne_coe _ h3
    · obtain ⟨w, -, hw⟩ := stem_open hu a2 ⟨t, ⟨h0, h1⟩, rfl⟩
      exact OnePoint.coe_ne_infty _ (hw.trans e)
  exact h1.mono fun γ h => by rw [N78_Mpk.closed_eq h.1]; exact h.2

theorem image_closed {X : Curve} {𝔭 : Pocket} (hp : 𝔭.ofChord X) : MapsTo 𝔭.chart (closure half) (closure half) := by
  have hf : ContinuousOn 𝔭.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have h1 : MapsTo 𝔭.chart half half := fun x hx => by
    obtain ⟨w, hw, e⟩ := (N7_3Pocket.dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ hx)).1
    exact ⟨w, hw, e⟩
  exact h1.closure_of_continuousOn hf

/-- **The ray of a side and the ray of the pocket.** -/
theorem side_ray {p : PairParameters} (hp : p.good) {j near c : Bool} {θ : ℝ} {X : Curve} {z : ℂ} {S G : ℂ → ℂ}
    (hc : rayAngle p (flag j near) c = rayAngle p (flag j near) (!j) + θ) (hX : N5_3Fin.Good X)
    (hm : p.q * lam p.q ≤ gapOf p (flag j near) → Disjoint X.realTrace (sd near).ray)
    (he : ∃ 𝔭, pocketAt X z 𝔭) (h2 : (pocketOf X z).side = if near then Side.right else Side.left)
    (hS : ∀ v ∈ closure H, S v = G (localCoord (pocketOf X z).chart v)) :
    let u := pocketSeed X z
    let L := sideRayLaw p (flag j near) c u
    let f := fun γ => (Ray.limitPath hWin u γ).map (pocketOf X z).chart
    IsProbabilityMeasure L ∧ AEMeasurable f L ∧ L.map f = pocketRayLaw p.q (movingWord p j) θ X z ∧
      ∀ᵐ γ ∂L, (f γ).trace ⊆ closure half ∧ (f γ).map (atInfinity G) = (Ray.limitPath hWin u γ).map (atInfinity S) := by
  intro u L f
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  obtain ⟨h1, hu, -⟩ := N78_Mpk.at_spec he
  have hf : ContinuousOn (pocketOf X z).chart (closure half) := h1.2.2.2.2.1.1.1.2
  have hcp : IsCompact (closure half) := isClosed_closure.isCompact
  have hb : (bnk p (flag j near)).valid := N63_3Fin.two_valid _ _
  have hgd := ae_gd hp (flag j near) c hu
  have hL : L = _ := sideLaw_eq hk (flag j near) c hu
  have hpr : IsProbabilityMeasure L := by
    rw [hL]
    have := N43_2Fin.isProb_law hk hb
    exact (Measure.isProbabilityMeasure_map_iff (N43_2Fin.version (θ := rayAngle p (flag j near) c) hk hb hu).1.aemeasurable).2 inferInstance
  have hlim : AEMeasurable (Ray.limitPath hWin u) L := by
    rw [hL]; exact N78_Mpk.aem_limit hk hb hu
  have htr : ∀ᵐ c ∂L.map (Ray.limitPath hWin u), c.trace ⊆ closure half :=
    (ae_map_iff hlim (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 (hgd.mono fun γ h => h.1)
  refine ⟨hpr, (N17_2Chart.aemeasurable_map hcp hf htr).comp_aemeasurable hlim, (pocketLaw_eq hp hc h1 h2).symm, ?_⟩
  filter_upwards [hgd] with γ hγ
  refine ⟨N17_2Comp.trace_map_subset hcp hγ.1 hf (image_closed h1) isClosed_closure, ?_⟩
  show ((Ray.limitPath hWin u γ).map (pocketOf X z).chart).map (atInfinity G) = _
  rw [map_map' hcp hγ.1 hf]
  refine map_congr' fun w hw => ?_
  show atInfinity G ((pocketOf X z).chart w) = atInfinity S w
  induction w using OnePoint.rec with
  | infty =>
    have h3 : (pocketOf X z).chart pole = pole := by
      refine exit_pole hX.1 hX.2.1 h1 ?_
      have h4 : (pocketOf X z).side = sd near := h2.trans (by cases near <;> rfl)
      rw [h4]
      refine hm (not_lt.1 fun hlt => ?_)
      exact Set.disjoint_left.1 (hγ.2 hlt) hw rfl
    show atInfinity G ((pocketOf X z).chart pole) = atInfinity S pole
    rw [h3]; rfl
  | coe v =>
    have hv : v ∈ closure H := N29_7Fin.mem_clH.2 (show 0 ≤ v.im from N1_1.mem_closure_half (hγ.1 hw))
    have h3 := Msc.chart_ne_pole hX.1 hX.2.2.1 h1 hv
    show atInfinity G ((pocketOf X z).chart (pt v)) = pt (S v)
    rw [hS v hv, atInfinity_eq, ite_eq_right h3]
    rfl

end IGBlueprint.Lib.N78_Mof
