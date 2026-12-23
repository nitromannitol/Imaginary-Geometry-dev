import IGBlueprint.ContourCells
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N34_4BandDense
import IGBlueprint.Lib.N34_4SideRead
import IGBlueprint.Lib.N27_1SimpleLink

/-! # Node 34.4: convexity of a room of the outward contour

Between two visits of a component `U` of the open side the space filling contour is in no other
component at an open side time, as soon as for each fixed point `w` of the open side outside `U`
the part of the plane visited both before and after `w` misses `U` (or for almost every `w`). -/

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

/-- Every nondegenerate time interval contains a time at whose mark the two halves of the
contour meet only outside `U`, if the mark lies in `V` and not in `U`. -/
def goodTimes (c : Contour) (V U : Set ℂ) :=
  ∀ a b : ℝ, a < b → ∃ q ∈ Icc a b, c.η q ∈ V → c.η q ∉ U →
    Disjoint U (c.η '' Iic q ∩ c.η '' Ici q)

/-- Good times from the statement at almost every mark. -/
theorem goodTimes_of_ae {c : Contour} (hc : c.atArea) {V U : Set ℂ}
    (hmiss : ∀ᵐ w : ℂ, w ∈ V → w ∉ U →
      Disjoint U (c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w))) : goodTimes c V U := by
  intro a b hab
  have hvol : volume (c.η '' Icc a b) ≠ 0 := by
    change volume (c.interval a b) ≠ 0
    rw [hc.2.2 _ _ hab.le]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hae := hmiss.and (ae_atMark hc)
  obtain ⟨w, ⟨q, hq, rfl⟩, hw1, hw2⟩ : ∃ w ∈ c.η '' Icc a b,
      (w ∈ V → w ∉ U → Disjoint U
        (c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w))) ∧ c.atMark w := by
    by_contra h
    exact hvol (measure_mono_null (fun w hw hg => h ⟨w, hw, hg⟩) (ae_iff.1 hae))
  have htq : c.through (c.η q) = q := by
    have h : q ∈ c.η ⁻¹' {c.η q} := rfl
    rw [hw2] at h
    exact h.symm
  rw [htq] at hw1
  exact ⟨q, hq, hw1⟩

/-- A time interval has interior marks: a dense family of points meets the complement of what is
visited outside the interval. -/
theorem goodTimes_of_dense {c : Contour} (hc : c.atArea) {V U : Set ℂ} {D : ℕ → ℂ}
    (hD : DenseRange D)
    (hmiss : ∀ n, D n ∈ V → D n ∉ U →
      Disjoint U (c.η '' Iic (c.through (D n)) ∩ c.η '' Ici (c.through (D n)))) :
    goodTimes c V U := by
  intro a b hab
  set O : Set ℂ := (c.η '' Iic a ∪ c.η '' Ici b)ᶜ with hO
  have hOopen : IsOpen O :=
    ((isClosed_times hc.1 isClosed_Iic).union (isClosed_times hc.1 isClosed_Ici)).isOpen_compl
  have h1 : volume (c.η '' Icc a b ∩ c.η '' Iic a) = 0 := by
    refine measure_mono_null (t := ⋃ n : ℕ, c.interval (a - n) a ∩ c.interval a b) ?_
      (measure_iUnion_null fun n =>
        N34_3.volume_past_future hc (by linarith [n.cast_nonneg (α := ℝ)]) hab.le)
    rintro y ⟨hy, t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (a - t)
    exact mem_iUnion.2 ⟨n, ⟨t, ⟨by linarith, ht⟩, rfl⟩, hy⟩
  have h2 : volume (c.η '' Icc a b ∩ c.η '' Ici b) = 0 := by
    refine measure_mono_null (t := ⋃ n : ℕ, c.interval a b ∩ c.interval b (b + n)) ?_
      (measure_iUnion_null fun n =>
        N34_3.volume_past_future hc hab.le (by linarith [n.cast_nonneg (α := ℝ)]))
    rintro y ⟨hy, t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t - b)
    exact mem_iUnion.2 ⟨n, hy, t, ⟨ht, by linarith⟩, rfl⟩
  have hne : O.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have hsub : c.η '' Icc a b ⊆
        (c.η '' Icc a b ∩ c.η '' Iic a) ∪ (c.η '' Icc a b ∩ c.η '' Ici b) := by
      intro y hy
      have : y ∉ O := by simp [h0]
      rcases not_not.1 this with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have h := measure_mono_null hsub (measure_union_null h1 h2)
    change volume (c.interval a b) = 0 at h
    rw [hc.2.2 _ _ hab.le, ENNReal.ofReal_eq_zero] at h
    linarith
  obtain ⟨n, hn⟩ := hD.exists_mem_open hOopen hne
  have hin : ∀ t, c.η t = D n → t ∈ Ioo a b := by
    intro t ht
    refine ⟨lt_of_not_ge fun h => hn (Or.inl ⟨t, h, ht⟩),
      lt_of_not_ge fun h => hn (Or.inr ⟨t, h, ht⟩)⟩
  have hq : c.through (D n) ∈ c.η ⁻¹' {D n} :=
    (isClosed_singleton.preimage hc.1.1).csInf_mem (hc.2.1 (D n))
      ⟨a, fun t ht => (hin t ht).1.le⟩
  have hq' : c.η (c.through (D n)) = D n := hq
  refine ⟨_, Ioo_subset_Icc_self (hin _ hq'), fun hV hU => ?_⟩
  rw [hq'] at hV hU
  exact hmiss n hV hU

/-- **Convexity of a component.** The contour between two visits of the component `U` of `V` is
in `U` whenever it is in `V`. -/
theorem between_visits {c : Contour} (hc : c.atArea) {V U : Set ℂ} (hV : IsOpen V)
    (hU : IsComp V U) (hgood : goodTimes c V U)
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
  obtain ⟨q, hq, hd⟩ := hgood (r-ε) (r+ε) (by linarith)
  have hqI := hsub hq
  replace hd := hd hqI.1.1 (fun h => hqI.1.2 (subset_closure h))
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

/-- Room convexity on the side curve: three ordered times of the outward half contour. -/
theorem run_between {c : Contour} (hc : c.atArea) (z : ℂ) (e : Side) {V U : Set ℂ}
    (hV : IsOpen V) (hU : IsComp V U) (hgood : goodTimes c V U)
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
    · refine between_visits hc hV hU hgood (r1 := c.through z + e.sign*a/(1-a))
        (r2 := c.through z + e.sign*d/(1-d)) ?_ ?_ haU hdU hbV
      · rw [h, one_mul, one_mul]
        linarith
      · rw [h, one_mul, one_mul]
        linarith
    · refine between_visits hc hV hU hgood (r1 := c.through z + e.sign*d/(1-d))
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

/-- **Room convexity** from good times for every room. -/
theorem room_convex_of_good (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hg : ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)))
    (hgood : ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea →
      ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      goodTimes (ordinaryContour k (h x))
        (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z))) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ t ∈ Icc s u,
        ((ordinaryContour k (h x)).outward z e).run t
          ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
        ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  filter_upwards [ae_atArea k ⟨hk, hu⟩ P z h L (π/2) h32_2 hl, hg, hgood] with x ha hgx hmx
  intro e l hle s hs u hus t ht htV
  have htI : t ∈ unitInterval := ⟨hs.1.1.trans ht.1, ht.2.trans hus.1.2⟩
  exact run_between ha z e (V := points ((ordinaryContour k (h x)).openSide z e))
    (U := points (l.window z)) ((ordinaryContour k (h x)).openSide z e).isOpen (hgx e l hle)
    (hmx ha e l hle) hs.1 htI hus.1 ht.1 ht.2 hs.2 hus.2 htV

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
  refine room_convex_of_good h32_2 k P z h L R hk hu hl hg ?_
  filter_upwards [hmiss] with x hmx ha e l hle
  refine goodTimes_of_ae ha ?_
  filter_upwards [hmx] with w hw h1 h2 using hw e l hle h1 h2

/-- **Room convexity** from the statement on the branches at each fixed mark. -/
theorem room_convex_of_point (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hg : ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)))
    (hpoint : ∀ w : ℂ, ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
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
  refine room_convex_of_good h32_2 k P z h L R hk hu hl hg ?_
  have hall := ae_all_iff.2 fun n => hpoint (TopologicalSpace.denseSeq ℂ n)
  filter_upwards [hall] with x hx ha e l hle
  exact goodTimes_of_dense ha (TopologicalSpace.denseRange_denseSeq ℂ) fun n => hx n e l hle

end IGBlueprint.Lib.N34_4
