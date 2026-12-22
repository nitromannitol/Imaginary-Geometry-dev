import IGBlueprint.ContourCells
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N34_4CofinalPair
import IGBlueprint.Lib.N27_1SimpleLink
import IGBlueprint.Lib.N14_1RecordLimit

/-! # Node 34.4: convexity of a room of the outward contour

Between two visits of a component `U` of the open side the space filling contour is in no other
component at an open side time, as soon as for almost every point `w` of the open side outside `U`
the part of the plane visited both before and after `w` misses `U`. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N34_4

/-- Three ordered parameters of a raw curve are matched, in order, in any curve at cost zero. -/
theorem match_three {p q : RawCurve} (hm : matchCost p q = 0) {u w v : unitInterval}
    (huw : u ≤ w) (hwv : w ≤ v) :
    ∃ a b c : unitInterval, a ≤ b ∧ b ≤ c ∧ q a = p u ∧ q b = p w ∧ q c = p v := by
  letI := CurveBorel.sphMetric
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval,
      CurveBorel.mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    CurveBorel.exists_mc_lt (by rw [hm]; positivity)
  choose e he' using hex
  have hcost : ∀ k x, dist (q (e k x)) (p x) ≤ 1 / ((k : ℝ) + 1) := fun k x => by
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans
      ((CurveBorel.le_mc p q (e k) x).trans (he' k).le)
  obtain ⟨⟨a, b, c⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k u, e k w, e k v)) (fun k => mem_univ _)
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have ha : Tendsto (fun k => e (φ k) u) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (fun k => e (φ k) w) atTop (𝓝 b) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hc : Tendsto (fun k => e (φ k) v) atTop (𝓝 c) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hab : a ≤ b := le_of_tendsto_of_tendsto' ha hb fun k => (e (φ k)).monotone huw
  have hbc : b ≤ c := le_of_tendsto_of_tendsto' hb hc fun k => (e (φ k)).monotone hwv
  exact ⟨a, b, c, hab, hbc, N61_1.eq_of_lim_dist ha hε fun k => hcost (φ k) u,
    N61_1.eq_of_lim_dist hb hε fun k => hcost (φ k) w,
    N61_1.eq_of_lim_dist hc hε fun k => hcost (φ k) v⟩

/-- A proper contour maps closed sets of times to closed sets. -/
theorem isClosed_times {c : Contour} (hc : c.proper) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed (c.η '' S) := by
  have hend : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
    intro l h
    refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
    have hn : (pt '' Kᶜ ∪ {pole} : Set Sph) ∈ 𝓝 (pole : Sph) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem (i := K) ⟨hK.isClosed, hK⟩
    filter_upwards [h hn] with t ht
    rcases ht with ⟨x, hx, hxt⟩ | ht
    · exact (OnePoint.coe_injective hxt) ▸ hx
    · exact absurd ht (OnePoint.coe_ne_infty _)
  have hpm : IsProperMap c.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hc.1, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    exact (hend _ hc.2.1).sup (hend _ hc.2.2)
  exact hpm.isClosedMap S hS

/-- Almost every point is visited exactly once. -/
theorem ae_atMark {c : Contour} (hc : c.atArea) : ∀ᵐ w : ℂ, c.atMark w := by
  have h : ∀ᵐ w : ℂ, ∀ a t d : ℚ, (a:ℝ) ≤ t → (t:ℝ) ≤ d →
      w ∉ c.interval a t ∩ c.interval t d := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun t => ae_all_iff.2 fun d => ?_
    by_cases hat : (a:ℝ) ≤ t
    swap
    · exact Eventually.of_forall fun w h => absurd h hat
    by_cases htd : (t:ℝ) ≤ d
    swap
    · exact Eventually.of_forall fun w _ h => absurd h htd
    have h0 := measure_eq_zero_iff_ae_notMem.1 (N34_3.volume_past_future hc hat htd)
    filter_upwards [h0] with w hw _ _ using hw
  filter_upwards [h] with w hw
  have huniq : ∀ q q' : ℝ, c.η q = w → c.η q' = w → ¬ q < q' := by
    intro q q' hq hq' hlt
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha⟩ := exists_rat_lt q
    obtain ⟨d, hd⟩ := exists_rat_gt q'
    exact hw a t d (ha.trans ht1).le (ht2.trans hd).le
      ⟨⟨q, ⟨ha.le, ht1.le⟩, hq⟩, ⟨q', ⟨ht2.le, hd.le⟩, hq'⟩⟩
  obtain ⟨q, hq⟩ := hc.2.1 w
  have hpre : c.η ⁻¹' {w} = {q} := by
    refine Subset.antisymm (fun q' hq' => ?_) (singleton_subset_iff.2 hq)
    exact le_antisymm (not_lt.1 (huniq q q' hq hq')) (not_lt.1 (huniq q' q hq' hq))
  unfold Contour.atMark Contour.through
  rw [hpre, csInf_singleton]

/-- **Convexity of a component.** The contour between two visits of the component `U` of `V` is
in `U` whenever it is in `V`. -/
theorem between_visits {c : Contour} (hc : c.atArea) {V U : Set ℂ} (hV : IsOpen V)
    (hU : IsComp V U)
    (hmiss : ∀ᵐ w : ℂ, w ∈ V → w ∉ U →
      Disjoint U (c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w)))
    {r1 r r2 : ℝ} (h1 : r1 ≤ r) (h2 : r ≤ r2) (hu1 : c.η r1 ∈ U) (hu2 : c.η r2 ∈ U)
    (hr : c.η r ∈ V) : c.η r ∈ U := by
  by_contra hr'
  obtain ⟨z0, hz0, rfl⟩ := hU
  have hUV : connectedComponentIn V z0 ⊆ V := connectedComponentIn_subset _ _
  have hcl : c.η r ∉ closure (connectedComponentIn V z0) := by
    intro h
    have hpre : IsPreconnected (insert (c.η r) (connectedComponentIn V z0)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset h subset_closure)
    exact hr' (hpre.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hz0))
      (insert_subset hr hUV) (mem_insert _ _))
  have hI : c.η ⁻¹' (V ∩ (closure (connectedComponentIn V z0))ᶜ) ∩ Ioo r1 r2 ∈ 𝓝 r := by
    refine inter_mem (((hV.inter isClosed_closure.isOpen_compl).preimage hc.1.1).mem_nhds
      ⟨hr, hcl⟩) (Ioo_mem_nhds (lt_of_le_of_ne h1 ?_) (lt_of_le_of_ne h2 ?_))
    · intro h
      exact hr' (h ▸ hu1)
    · intro h
      exact hr' (h ▸ hu2)
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hI
  rw [Real.closedBall_eq_Icc] at hsub
  have hvol : volume (c.η '' Icc (r-ε) (r+ε)) ≠ 0 := by
    change volume (c.interval (r-ε) (r+ε)) ≠ 0
    rw [hc.2.2 _ _ (by linarith)]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hae := hmiss.and (ae_atMark hc)
  obtain ⟨w, ⟨q, hq, rfl⟩, hw1, hw2⟩ : ∃ w ∈ c.η '' Icc (r-ε) (r+ε),
      (w ∈ V → w ∉ connectedComponentIn V z0 → Disjoint (connectedComponentIn V z0)
        (c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w))) ∧ c.atMark w := by
    by_contra h
    exact hvol (measure_mono_null (fun w hw hg => h ⟨w, hw, hg⟩) (ae_iff.1 hae))
  have hqI := hsub hq
  have htq : c.through (c.η q) = q := by
    have h : q ∈ c.η ⁻¹' {c.η q} := rfl
    rw [hw2] at h
    exact h.symm
  have hd := hw1 hqI.1.1 (fun h => hqI.1.2 (subset_closure h))
  rw [htq] at hd
  have hcover : connectedComponentIn V z0 ⊆ c.η '' Iic q ∪ c.η '' Ici q := by
    intro y _
    obtain ⟨t, rfl⟩ := hc.2.1 y
    rcases le_total t q with h | h
    · exact Or.inl ⟨t, h, rfl⟩
    · exact Or.inr ⟨t, h, rfl⟩
  obtain ⟨y, hyU, hy⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (isClosed_times hc.1 isClosed_Iic) (isClosed_times hc.1 isClosed_Ici) hcover
    ⟨c.η r1, hu1, r1, hqI.2.1.le, rfl⟩ ⟨c.η r2, hu2, r2, hqI.2.2.le, rfl⟩
  exact disjoint_left.1 hd hyU hy

/-- The outward half contour is the curve of the side path from `z`. -/
theorem outward_eq (c : Contour) (z : ℂ) (e : Side) :
    c.outward z e = Curve.ofFun (N34_3.sideRun c z e.sign) := by
  cases e
  · exact N14_1.rev_rev_curve _
  · rfl

/-- Room convexity on the side curve: three ordered times of the outward half contour. -/
theorem run_between {c : Contour} (hc : c.atArea) (z : ℂ) (e : Side) {V U : Set ℂ}
    (hV : IsOpen V) (hU : IsComp V U)
    (hmiss : ∀ᵐ w : ℂ, w ∈ V → w ∉ U →
      Disjoint U (c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w)))
    {s t u : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hu : u ∈ unitInterval)
    (hst : s ≤ t) (htu : t ≤ u)
    (h1 : (c.outward z e).run s ∈ pt '' U) (h2 : (c.outward z e).run u ∈ pt '' U)
    (h : (c.outward z e).run t ∈ pt '' V) : (c.outward z e).run t ∈ pt '' U := by
  have hσ : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hcont := N34_3.continuousOn_sideRun hc.1 z hσ
  let p : RawCurve := ⟨fun x => N34_3.sideRun c z e.sign x, hcont.restrict⟩
  have hp : c.outward z e = Curve.ofRaw p := by
    rw [outward_eq]
    unfold Curve.ofFun
    congr 1
    have hex : ∃ q : RawCurve, ∀ x, q x = N34_3.sideRun c z e.sign x := ⟨p, fun _ => rfl⟩
    exact ContinuousMap.ext fun x => Classical.epsilon_spec hex x
  have hm : matchCost (c.outward z e).rep p = 0 := by
    rw [hp]
    exact N17_2Rev.matchCost_rep_ofRaw p
  have hrun : ∀ (x : ℝ) (hx : x ∈ unitInterval),
      (c.outward z e).run x = (c.outward z e).rep ⟨x, hx⟩ := fun x hx => dif_pos hx
  obtain ⟨a, b, d, hab, hbd, ha, hb, hd⟩ := match_three hm (u := ⟨s, hs⟩) (w := ⟨t, ht⟩)
    (v := ⟨u, hu⟩) hst htu
  rw [← hrun] at ha hb hd
  -- a value of the side path which is finite is a value of the contour
  have hval : ∀ (x : unitInterval) (W : Set ℂ), p x ∈ pt '' W →
      (x:ℝ) < 1 ∧ c.η (c.through z + e.sign*x/(1-x)) ∈ W := by
    intro x W hx
    obtain ⟨y, hy, hyx⟩ := hx
    change pt y = N34_3.sideRun c z e.sign x at hyx
    unfold N34_3.sideRun at hyx
    by_cases hx1 : (x:ℝ) < 1
    · rw [if_pos hx1] at hyx
      exact ⟨hx1, (OnePoint.coe_injective hyx) ▸ hy⟩
    · rw [if_neg hx1] at hyx
      exact absurd hyx (OnePoint.coe_ne_infty _)
  obtain ⟨ha1, haU⟩ := hval a U (ha ▸ h1)
  obtain ⟨hb1, hbV⟩ := hval b V (hb ▸ h)
  obtain ⟨hd1, hdU⟩ := hval d U (hd ▸ h2)
  have hmono : ∀ x y : unitInterval, x ≤ y → (y:ℝ) < 1 → (x:ℝ)/(1-x) ≤ (y:ℝ)/(1-y) := by
    intro x y hxy hy
    have hxy' : (x:ℝ) ≤ y := hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h12 := hmono a b hab hb1
  have h23 := hmono b d hbd hd1
  have hbU : c.η (c.through z + e.sign*b/(1-b)) ∈ U := by
    rcases hσ with h | h
    · refine between_visits hc hV hU hmiss (r1 := c.through z + e.sign*a/(1-a))
        (r2 := c.through z + e.sign*d/(1-d)) ?_ ?_ haU hdU hbV
      · rw [h, one_mul, one_mul]
        linarith
      · rw [h, one_mul, one_mul]
        linarith
    · refine between_visits hc hV hU hmiss (r1 := c.through z + e.sign*d/(1-d))
        (r2 := c.through z + e.sign*a/(1-a)) ?_ ?_ hdU haU hbV
      · rw [h, neg_one_mul, neg_one_mul, neg_div, neg_div]
        linarith
      · rw [h, neg_one_mul, neg_one_mul, neg_div, neg_div]
        linarith
  refine ⟨_, hbU, ?_⟩
  rw [← hb]
  change pt _ = N34_3.sideRun c z e.sign b
  unfold N34_3.sideRun
  rw [if_pos hb1]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The ordinary contour is almost surely proper, onto and parametrised by area. -/
theorem ae_atArea (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 0 < k) (hu : k < 4)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L) :
    ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea := by
  have hflow : flowing k := ⟨hk, hu⟩
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hper : (Seed.flow k 0 0).r = period k := flow_r_period hk
  have hrpos : 0 < period k := hper ▸ N21_2.seed_r_pos hgood
  have hlaw : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  have hbg : (Background.plane (period k)).law = (wpField (period k)).map (fun x => x.rep) := by
    rw [← hper]
    exact N28_3.plane_background_law hgood
  have hrep : Measurable (fun x : WPField (period k) => x.rep) := N21_2.measurable_rep hrpos
  have hred : Measurable (reduceField (period k)) := N21_2.measurable_reduce _
  have hm : AEMeasurable (fun x => reduceField (period k) (h x)) P :=
    hred.comp_aemeasurable hlaw.1
  have hY : P.map (fun x => reduceField (period k) (h x)) = wpField (period k) := by
    have h1 : (P.map h).map (reduceField (period k)) =
        P.map (fun x => reduceField (period k) (h x)) :=
      AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hlaw.1
    have h2 : P.map h = (wpField (period k)).map (fun x => x.rep) := hlaw.2.trans hbg
    have h3 : ((wpField (period k)).map (fun x => x.rep)).map (reduceField (period k)) =
        wpField (period k) := by
      rw [Measure.map_map hred hrep]
      conv_rhs => rw [← Measure.map_id (μ := wpField (period k))]
      congr 1
      funext x
      exact N21_2.reduce_rep hrpos x
    exact h1.symm.trans ((congrArg (Measure.map (reduceField (period k))) h2).trans h3)
  obtain ⟨hver, hae⟩ := h32_2 k hflow
  have h1 : ∀ᵐ c ∂(wpField (period k)).map (planeContour k), c.atArea ∧ c.centered := hae
  have h2 := ae_of_ae_map hver.1.aemeasurable h1
  rw [← hY] at h2
  filter_upwards [ae_of_ae_map hm h2] with x hx
  exact hx.1

/-- **Room convexity** from the statement on the branches: for almost every point `w` of the open
side outside a room, the set visited both before and after `w` misses that room. -/
theorem room_convex_of_miss (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hg : ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)))
    (hmiss : ∀ᵐ x ∂P, ∀ᵐ w : ℂ, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
      Disjoint (points (l.window z))
        ((ordinaryContour k (h x)).η '' Iic ((ordinaryContour k (h x)).through w) ∩
          (ordinaryContour k (h x)).η '' Ici ((ordinaryContour k (h x)).through w))) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ t ∈ Icc s u,
        ((ordinaryContour k (h x)).outward z e).run t
          ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
        ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  filter_upwards [ae_atArea k P z h L h32_2 hk hu hl, hg, hmiss] with x ha hgx hmx
  intro e l hle s hs u hus t ht htV
  have htI : t ∈ unitInterval := ⟨hs.1.1.trans ht.1, ht.2.trans hus.1.2⟩
  refine run_between ha z e (V := points ((ordinaryContour k (h x)).openSide z e))
    (U := points (l.window z)) ((ordinaryContour k (h x)).openSide z e).isOpen (hgx e l hle)
    ?_ hs.1 htI hus.1 ht.1 ht.2 hs.2 hus.2 htV
  filter_upwards [hmx] with w hw h1 h2 using hw e l hle h1 h2

end IGBlueprint.Lib.N34_4
