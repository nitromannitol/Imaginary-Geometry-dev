import IGBlueprint.Lib.N10_9FinOcc
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N78_TrlFinAux
import IGBlueprint.Lib.N78_MkvTxt

/-!
# Node 78.1, `OneField`: curves

`map_map'`: the image of an image, the second map being arbitrary. `isOpen_right`: the chords which have a given point on
their right form an open set. `aem_map`: the image under the map of a lens is measurable in the curve.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] curveTopology

attribute [local instance] CurveMeas.sph_borel

local notation "I" => unitInterval

theorem ofFun_junk {F G : ℝ → Sph} (hF : ¬ ∃ p : RawCurve, ∀ u : I, p u = F u) (hG : ¬ ∃ p : RawCurve, ∀ u : I, p u = G u) :
    Curve.ofFun F = Curve.ofFun G := by
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext ⟨fun h => absurd ⟨p, h⟩ hF, fun h => absurd ⟨p, h⟩ hG⟩

/-- **The image of an image.** The second map is arbitrary: both sides are the default when it is not continuous along
the curve. -/
theorem map_map' {c : Curve} {f g : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).map g = c.map (g ∘ f) := by
  rw [N17_2Chart.map_eq hK hc hf]
  obtain ⟨φ, hm, hs, he⟩ := N10_9Fin.raw_time (N17_2Chart.comp f c.rep hf fun u => hc (N17_2Chart.rep_mem_trace c u))
  set r := (Curve.ofRaw (N17_2Chart.comp f c.rep hf fun u => hc (N17_2Chart.rep_mem_trace c u))).rep with hr
  have hφ : Continuous φ := hm.continuous_of_surjective hs
  have he' : ∀ x, r (φ x) = f (c.rep x) := he
  have h0 : φ 0 = 0 := by
    obtain ⟨x, hx⟩ := hs 0
    exact le_antisymm ((hm (show (0 : I) ≤ x from x.2.1)).trans hx.le) (φ 0).2.1
  have h1 : φ 1 = 1 := by
    obtain ⟨x, hx⟩ := hs 1
    exact le_antisymm (φ 1).2.2 (hx.ge.trans (hm (show x ≤ (1 : I) from x.2.2)))
  show Curve.ofFun (g ∘ (Curve.ofRaw _).run) = Curve.ofFun ((g ∘ f) ∘ c.run)
  by_cases h : Continuous fun u : I => g (r u)
  · have h2 : Continuous fun u : I => g (f (c.rep u)) := by
      have := h.comp hφ
      exact this.congr fun u => congrArg g (he' u)
    rw [N17_2Chart.ofFun_eq (p := ⟨_, h⟩) (fun u => by show g (r u) = g ((Curve.ofRaw _).run u); rw [N17_2Chart.run_coe]),
      N17_2Chart.ofFun_eq (p := ⟨_, h2⟩) (fun u => by show g (f (c.rep u)) = g (f (c.run u)); rw [N17_2Chart.run_coe])]
    have h3 := N5_2.matchCost_comp_zero ⟨_, h⟩ hφ hm h0 h1
    refine (Quot.sound ?_).symm
    refine (congrArg (matchCost · _) ?_).trans h3
    ext u
    exact congrArg g (he' u).symm
  · refine ofFun_junk ?_ ?_
    · rintro ⟨p, hp⟩
      refine h (p.continuous.congr fun u => (hp u).trans ?_)
      show g ((Curve.ofRaw _).run u) = g (r u)
      rw [N17_2Chart.run_coe]
    · rintro ⟨p, hp⟩
      refine h ((Topology.IsQuotientMap.of_surjective_continuous hs hφ).continuous_iff.2 (p.continuous.congr fun u => (hp u).trans ?_))
      show g (f (c.run u)) = g (r (φ u))
      rw [N17_2Chart.run_coe, he' u]

theorem map_congr' {c : Curve} {f g : SphereMap} (h : ∀ x ∈ c.trace, f x = g x) : c.map f = c.map g :=
  ofFun_congr_unit fun u => h _ (mem_image_of_mem _ u.2)

/-- The point `y` of the half line is joined to `z` off the curve. -/
theorem right_iff {X : Curve} {z : ℂ} (_ : z ∈ H) : onRight X z ↔ ∃ y : ℝ, 0 < y ∧ ∃ K : Set ℂ, IsCompact K ∧ Disjoint X.trace (pt '' K) ∧
    ∃ L ⊆ K ∩ H, IsPreconnected L ∧ z ∈ L ∧ (y : ℂ) ∈ closure L := by
  have hT : IsClosed X.finiteTrace := (N37_3.isCompact_trace X).isClosed.preimage OnePoint.continuous_coe
  constructor
  · rintro ⟨y, hy, hyn, hyc⟩
    have hU : IsOpen (H \ X.finiteTrace) := (isOpen_lt continuous_const Complex.continuous_im).sdiff hT
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hT.isOpen_compl _ hyn
    obtain ⟨v, hv, hvy⟩ := Metric.mem_closure_iff.1 hyc (ε / 2) (half_pos hε)
    have hzU : z ∈ H \ X.finiteTrace := by
      by_contra hcon
      rw [connectedComponentIn_eq_empty hcon] at hv
      exact hv
    have hpc : IsPathConnected (connectedComponentIn (H \ X.finiteTrace) z) :=
      hU.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hzU)
    obtain ⟨γ, hγ⟩ := hpc.joinedIn z (mem_connectedComponentIn hzU) v hv
    have hγs : range γ ⊆ H \ X.finiteTrace := by
      rintro _ ⟨t, rfl⟩
      exact connectedComponentIn_subset _ _ (hγ t)
    have hvH : v ∈ H := (connectedComponentIn_subset _ _ hv).1
    refine ⟨y, hy, range γ ∪ Metric.closedBall (y : ℂ) (ε / 2), (isCompact_range γ.continuous).union (isCompact_closedBall _ _), ?_,
      range γ ∪ Metric.closedBall (y : ℂ) (ε / 2) ∩ H, ?_, ?_, Or.inl ⟨0, γ.source⟩, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ hp ⟨w, hw | hw, rfl⟩
      · exact (hγs hw).2 hp
      · exact hb (Metric.closedBall_subset_ball (half_lt_self hε) hw) hp
    · rintro w (hw | hw)
      · exact ⟨Or.inl hw, (hγs hw).1⟩
      · exact ⟨Or.inr hw.1, hw.2⟩
    · refine (isPreconnected_range γ.continuous).union v ⟨1, γ.target⟩ ⟨?_, hvH⟩ ?_
      · rw [Metric.mem_closedBall, dist_comm]; exact hvy.le
      · exact ((convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    · refine closure_mono (subset_union_right (s := range γ)) (Metric.mem_closure_iff.2 fun δ hδ => ?_)
      set m := min (δ / 2) (ε / 2) with hm
      have hm0 : 0 < m := lt_min (half_pos hδ) (half_pos hε)
      have hd : dist (y : ℂ) (y + m * Complex.I) = m := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm0.le]
      refine ⟨y + m * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_comm, hd]; exact min_le_right _ _
      · show 0 < (y + m * Complex.I : ℂ).im
        simpa using hm0
      · rw [hd]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rintro ⟨y, hy, K, hK, hd, L, hL, hLc, hzL, hyL⟩
    have hn : ∀ w ∈ K, w ∉ X.finiteTrace := fun w hw hwX => Set.disjoint_left.1 hd (show pt w ∈ X.trace from hwX) (mem_image_of_mem pt hw)
    refine ⟨y, hy, hn _ (closure_minimal (fun w hw => (hL hw).1) hK.isClosed hyL), ?_⟩
    have hs : L ⊆ H \ X.finiteTrace := fun w hw => ⟨(hL hw).2, hn w (hL hw).1⟩
    exact closure_mono (hLc.subset_connectedComponentIn hzL hs) hyL

/-- **To have `z` on the right is an open condition on the chord.** -/
theorem isOpen_right {z : ℂ} (hz : z ∈ H) : IsOpen {X : Curve | onRight X z} := by
  have e : {X : Curve | onRight X z} = ⋃ (y : ℝ) (_ : 0 < y) (K : Set ℂ) (_ : IsCompact K) (_ : ∃ L ⊆ K ∩ H, IsPreconnected L ∧ z ∈ L ∧ (y : ℂ) ∈ closure L),
      {X : Curve | Disjoint X.trace (pt '' K)} := by
    ext X
    refine (right_iff hz).trans ?_
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, h1, K, h2, h3, h4⟩; exact ⟨y, h1, K, h2, h4, h3⟩
    · rintro ⟨y, h1, K, h2, h4, h3⟩; exact ⟨y, h1, K, h2, h3, h4⟩
  rw [e]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_iUnion fun K => isOpen_iUnion fun hK => isOpen_iUnion fun _ =>
    N10_3Fin.isOpen_miss (hK.image OnePoint.continuous_coe).isClosed

/-- **The image under the map of a lens is measurable in the curve.** -/
theorem aem_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {l : Lens} (hl : ContinuousOn l.chart (closure half))
    {c : Ω → Curve} (hc : AEMeasurable c μ) (h : ∀ᵐ x ∂μ, (c x).trace ⊆ closure half) :
    AEMeasurable (fun x => (c x).map (atInfinity l.project)) μ := by
  classical
  have hG : Measurable fun q : Sph × Unit => if q.1 ∈ closure half then l.chart q.1 else pole := by
    have h1 : Measurable fun w : Sph => if w ∈ closure half then l.chart w else pole := by
      have h2 : Measurable fun w : (closure half : Set Sph) => l.chart w.1 := hl.domRestrict.measurable
      refine measurable_of_restrict_of_restrict_compl (isClosed_closure (s := half)).measurableSet ?_ ?_
      · refine (congrArg Measurable (funext fun w : (closure half : Set Sph) => ?_)).mp h2
        exact (ite_eq_left w.2).symm
      · refine (congrArg Measurable (funext fun w : ((closure half)ᶜ : Set Sph) => ?_)).mp (measurable_const (a := pole))
        exact (ite_eq_right w.2).symm
    exact h1.comp measurable_fst
  exact aem_project (fun _ => l) c (fun _ => ()) measurable_const _ hG (closure half) hc
    (h.mono fun x hx => ⟨hx, fun w hw => ite_eq_left hw⟩)

end IGBlueprint.Lib.N78_Mof
