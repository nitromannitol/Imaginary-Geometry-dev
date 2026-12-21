import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Spec.Sec7.Lemma71PTrace
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.SB2VrRad
import InteractingSLE.Spec.Supplement.SB2VrVis
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_2Path
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.FlowLocal
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1ClosedStageForce
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Restart.RetAux79Zone
import InteractingSLE.Spec.Sec7.SideHeightGeom
import IGBlueprint.Lib.N4_1SurvivingMean


/-! The inverse chart at a closed positive horizon, including the natural
lifetime. Its continuous extension reads the actual terminal trace tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedChart

open InteractingSLE N6_3Inv
open QuantumZipper (Hbar fwdMapInv)

/-- Boundary limits and the bounded displacement of the inverse map give
continuity of the same spherical chart used at strictly alive times. -/
theorem continuous_uzChart_of_bdry {W : ℝ → ℝ} {t : ℝ}
    (hW : Continuous W) (h0 : W 0 = 0) (ht : 0 ≤ t)
    (hb : InteractingSLE.HasBdryLimits (fwdMapInv W t)) : Continuous (uzChart W t) := by
  let F := extendFrom QuantumZipper.H (fwdMapInv W t)
  have hFc : ContinuousOn F Hbar := hb.continuousOn
  obtain ⟨C,hC⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hW h0 ht
  have hbound (z : ℂ) (hz : z ∈ Hbar) : ‖F z-z‖ ≤ C := by
    have hzc : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    refine le_of_tendsto (((hb.tendsto hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm) ?_
    exact eventually_nhdsWithin_of_forall fun u hu => hC u hu
  refine OnePoint.continuous_map (hFc.comp_continuous continuous_foldI foldI_mem) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - C ≤ ‖F (foldI z)‖
  have h1 := hbound (foldI z) (foldI_mem z)
  have h2 := norm_sub_norm_le (foldI z) (F (foldI z))
  rw [norm_sub_rev,norm_foldI] at h2
  linarith

/-- At a finite closed positive horizon the actual stage has the same
selected chart, including the terminal tip and the pole. -/
theorem zipChart_closed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (hl : (t:ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
    EqOn (a.zipChart t) (uzChart a.toDrive.realDriver t) (closure half) := by
  let W := a.toDrive.realDriver
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun s : ℝ => a.η s.toNNReal) (Icc 0 (t:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hl
  have htp : 0 < (t:ℝ) := NNReal.coe_pos.2 ht
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hc hz htp hηc
  have hcontinuous := continuous_uzChart_of_bdry hc hz htp.le hb
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ H, f (pt z) = pt (a.unzip t z) :=
    ⟨uzChart W t,hcontinuous.continuousOn,fun z hz' => uzChart_pt hc hz htp.le hz'⟩
  have hh : ContinuousOn (a.zipChart t) (closure half) ∧
      ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z) := Classical.epsilon_spec he
  have hEq : EqOn (a.zipChart t) (uzChart W t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hh.1 hcontinuous.continuousOn subset_closure le_rfl
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz',uzChart_pt hc hz htp.le hz']
  have hm : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hc hz htp.le hz',rfl⟩
  have hzero : pt (0:ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  refine ⟨hh.1,hm.closure_of_continuousOn hh.1,hh.2,?_,?_,hEq⟩
  · rw [hEq hzero,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0:ℂ) ∈ Hbar),
      TraceClose.extendFrom_zero_eq hη hc hz htp hηc]
    simp only [Real.toNNReal_coe]
  · rw [hEq N1_1.pole_mem_closure_half]
    rfl

end IGBlueprint.Lib.N42_1ClosedChart

#print axioms IGBlueprint.Lib.N42_1ClosedChart.continuous_uzChart_of_bdry
#print axioms IGBlueprint.Lib.N42_1ClosedChart.zipChart_closed


/-! The boundary of a closed stopped hull. The half-disc argument for an
alive real inverse value works at the closed lifetime using the actual
closed filling and boundary limits. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedBoundary

open InteractingSLE QuantumZipper

/-- A boundary value off the compact generating trace has a neighborhood
missing the filled hull, since it is approached from the unbounded
component. This uses the filling of the closed trace. -/
theorem disjoint_ball_of_off_trace {W : ℝ → ℝ} {T : ℝ} {A : Set ℂ}
    (hA : IsCompact A) (hne : A.Nonempty) (hfill : fwdHull W T = fillH A)
    {p : ℂ} (hp : p ∈ closure (H \ fwdHull W T)) (hnot : p ∉ A) :
    ∃ r > 0, Disjoint (ball p r) (fwdHull W T) := by
  set r := infDist p A with hr
  have hr0 : 0 < r := (hA.isClosed.notMem_iff_infDist_pos hne).1 hnot
  obtain ⟨z₀,hz₀,hz₀b⟩ := Metric.mem_closure_iff.1 hp r hr0
  let B := ball p r ∩ H
  have hBc : IsPreconnected B := ((convex_ball p r).inter convex_H).isPreconnected
  have hBA : B ⊆ H \ A := fun w hw => ⟨hw.2,fun hwA => by
    have h1 := infDist_le_dist_of_mem hwA (x := p)
    have h2 := mem_ball.1 hw.1
    rw [dist_comm] at h2
    linarith⟩
  have hz₀B : z₀ ∈ B := ⟨mem_ball.2 (by rwa [dist_comm]),hz₀.1⟩
  have hBsub : B ⊆ connectedComponentIn (H \ A) z₀ := hBc.subset_connectedComponentIn hz₀B hBA
  have hunb : ¬ IsBounded (connectedComponentIn (H \ A) z₀) := by
    intro hb
    apply hz₀.2
    rw [hfill]
    exact ⟨hz₀.1,Or.inr (by rwa [hA.isClosed.closure_eq])⟩
  refine ⟨r,hr0,Set.disjoint_left.2 ?_⟩
  intro w hw hwK
  rw [hfill] at hwK
  have hwB : w ∈ B := ⟨hw,hwK.1⟩
  rcases hwK.2 with hc | hbd
  · rw [hA.isClosed.closure_eq] at hc
    exact (hBA hwB).2 hc
  · rw [hA.isClosed.closure_eq] at hbd
    change IsBounded (connectedComponentIn (H \ A) w) at hbd
    rw [← connectedComponentIn_eq (hBsub hwB)] at hbd
    exact hunb hbd

/-- A real input to the closed inverse can never map to an interior point
of the active domain. -/
theorem boundary_not_active {W : ℝ → ℝ} {T : ℝ}
    (hW : Continuous W) (hz : W 0 = 0) (hT : 0 ≤ T)
    (hb : HasBdryLimits (fwdMapInv W T)) (x : ℝ) :
    extendFrom H (fwdMapInv W T) (x:ℂ) ∉ H \ fwdHull W T := by
  let F := extendFrom H (fwdMapInv W T)
  intro hp
  have hxH : (x:ℂ) ∈ Hbar := by simp [Hbar]
  have hlim := hb.tendsto hxH
  have hlim' : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝[H \ fwdHull W T] (F x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,eventually_nhdsWithin_of_forall fun w hw =>
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hz hT hw⟩
  have hf : Tendsto (fwdMap W T) (𝓝[H \ fwdHull W T] (F x)) (𝓝 (fwdMap W T (F x))) :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hT).continuousOn _ hp
  have h1 := hf.comp hlim'
  have h2 : Tendsto (fun y => fwdMap W T (fwdMapInv W T y)) (𝓝[H] (x:ℂ)) (𝓝 (x:ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (QuantumZipper.RS.fwdMap_fwdMapInv hW hz hT hy).symm)
  haveI : (𝓝[H] (x:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by change (x:ℂ) ∈ closure QuantumZipper.H; rw [closure_H]; exact hxH)
  have he := tendsto_nhds_unique h1 h2
  have hmem := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hT hp
  rw [he] at hmem
  change 0 < (x:ℂ).im at hmem
  simp at hmem

/-- The exact terminal inverse has just two kinds of boundary values:
points of the closed trace, or nonzero real points with a surviving
forward solution that ends at the original coordinate. -/
theorem inverse_real_cases {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}
    (hW : Continuous W) (hz : W 0 = 0) (hT : 0 < T)
    (hη : IsLoewnerTraceLT W T η) (hc : ContinuousOn η (Icc 0 T)) (x : ℝ) :
    let p := extendFrom H (fwdMapInv W T) (x:ℂ)
    p ∈ η '' Icc 0 T ∨ (p.im = 0 ∧ p.re ≠ 0 ∧ ∃ u : ℝ → ℂ,
      IsForwardSol W (p.re:ℂ) T u ∧ u T = (x:ℂ)) := by
  intro p
  by_cases hmem : p ∈ η '' Icc 0 T
  · exact Or.inl hmem
  right
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hW hz hT hc
  have hfill := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hW hz hT hc
  have hxH : (x:ℂ) ∈ Hbar := by simp [Hbar]
  haveI : (𝓝[H] (x:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by change (x:ℂ) ∈ closure QuantumZipper.H; rw [closure_H]; exact hxH)
  have hlim : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝 p) := hb.tendsto hxH
  have hpcl : p ∈ closure (H \ fwdHull W T) := mem_closure_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun y hy => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hz hT.le hy)
  have hηne : (η '' Icc 0 T).Nonempty := ⟨η 0,0,⟨le_rfl,hT.le⟩,rfl⟩
  obtain ⟨r,hr,hball⟩ := disjoint_ball_of_off_trace (isCompact_Icc.image_of_continuousOn hc)
    hηne hfill hpcl hmem
  have hpK : p ∉ fwdHull W T := fun hk => Set.disjoint_left.1 hball (mem_ball_self hr) hk
  have hpH : p ∈ Hbar := by
    have hs : closure (H \ fwdHull W T) ⊆ closure H := closure_mono diff_subset
    change closure (H \ fwdHull W T) ⊆ closure QuantumZipper.H at hs
    rw [closure_H] at hs
    exact hs hpcl
  have hpnot := boundary_not_active hW hz hT.le hb x
  have hzero : p.im = 0 := le_antisymm (le_of_not_gt fun hp' => hpnot ⟨hp',hpK⟩) hpH
  have hpr : p = (p.re:ℂ) := Complex.ext (by simp) (by simp [hzero])
  have hp0 : p.re ≠ 0 := fun h => hmem ⟨0,⟨le_rfl,hT.le⟩,by rw [hη.1,hpr,h]; simp⟩
  have hb' : Disjoint (ball (p.re:ℂ) r) (fwdHull W T) := by rwa [← hpr]
  obtain ⟨u,hu⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW hz hp0 hT.le hr hb'
  refine ⟨hzero,hp0,u,hu,?_⟩
  have h1 : Tendsto (fwdMap W T) (𝓝[H] (p.re:ℂ)) (𝓝 (u T)) :=
    tendsto_fwdMap_of_isForwardSol hW hT.le hu
  have h2 : Tendsto (fwdMapInv W T) (𝓝[H] (x:ℂ)) (𝓝[H] (p.re:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← hpr]; exact hlim,
      eventually_nhdsWithin_of_forall fun y hy => QuantumZipper.RS.fwdMapInv_mem_H hW hz hT.le hy⟩
  have h3 : Tendsto (fun y => fwdMap W T (fwdMapInv W T y)) (𝓝[H] (x:ℂ)) (𝓝 (x:ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (QuantumZipper.RS.fwdMap_fwdMapInv hW hz hT.le hy).symm)
  exact tendsto_nhds_unique (h1.comp h2) h3

end IGBlueprint.Lib.N42_1ClosedBoundary

#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.disjoint_ball_of_off_trace
#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.boundary_not_active
#print axioms IGBlueprint.Lib.N42_1ClosedBoundary.inverse_real_cases


/-! The exact lifetime criterion at closed real contacts of arbitrary
labelled force words. A strictly alive positive-time contact has outward
weight above −2; a finite natural stop has outward weight at most −2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Threshold

open InteractingSLE Theorem14.SB

/-- The left cumulative uses the original signed real coordinate. -/
theorem left_read {w : Word} (hw : w.ordered) {x : ℝ} (hx : x ≤ 0) :
    Vq.wL w.xL w.ρL x = w.cum .left |x| := by
  unfold Vq.wL
  rw [Finset.sum_filter]
  change (∑ i : Fin w.left.length, if x ≤ w.xL i then w.ρL i else 0) =
    ∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0
  simp_rw [abs_of_nonpos hx,abs_of_nonpos (hw.2.1 _),neg_le_neg_iff]

/-- The right cumulative uses the original positive coordinate. -/
theorem right_read {w : Word} (hw : w.ordered) {x : ℝ} (hx : 0 ≤ x) :
    Vq.wR w.xR w.ρR x = w.cum .right |x| := by
  unfold Vq.wR
  rw [Finset.sum_filter]
  change (∑ i : Fin w.right.length, if w.xR i ≤ x then w.ρR i else 0) =
    ∑ i : Fin w.right.length, if |w.xR i| ≤ |x| then w.ρR i else 0
  simp_rw [abs_of_nonneg hx,abs_of_nonneg (hw.2.2.2 _)]

/-- At any nonzero real point the upstream bad set reads exactly the
frozen word's cumulative on its side. -/
theorem bad_iff {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    Vq.IsBadPoint w.xL w.xR w.ρL w.ρR (x:ℂ) ↔ w.cum s |x| ≤ -2 := by
  cases s with
  | left =>
    have h : x < 0 := by simpa [Side.ray,Side.sign] using hx
    simp only [Vq.IsBadPoint,Complex.ofReal_im,Complex.ofReal_re,true_and]
    rw [left_read hw h.le]
    simp [not_le.2 h,h.le]
  | right =>
    have h : 0 < x := by simpa [Side.ray,Side.sign] using hx
    simp only [Vq.IsBadPoint,Complex.ofReal_im,Complex.ofReal_re,true_and]
    rw [right_read hw h.le]
    simp [not_le.2 h,h.le]

/-- The ready word yields a strictly positive lifetime on an actual run.
Every real visit is strictly above the threshold before that lifetime;
when the lifetime is finite, the terminal point lies on the real line
and its own outward cumulative is at most −2. -/
theorem ae_threshold_read {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, 0 < (X ω).life ∧
      (∀ t : ℝ≥0, (t:ℝ≥0∞) < (X ω).life → ∀ (s : Side) (x : ℝ), x ∈ s.ray →
        (X ω).η t = (x:ℂ) → -2 < w.cum s |x|) ∧
      ((X ω).life ≠ ⊤ → ∃ (s : Side) (x : ℝ), x ∈ s.ray ∧ (X ω).η (X ω).life.toNNReal = (x:ℂ) ∧
        w.cum s |x| ≤ -2) := by
  have hI := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  obtain ⟨-,⟨F,B,-,hE⟩,hae⟩ := hR
  filter_upwards [hI,hae,hE.2.2.2.2,hE.1.1.cont] with ω hi hg hp hb
  have hp0 : 0 < (X ω).life := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzero, -⟩ := hp
    exact pos_iff_ne_zero.2 fun hz => hw.2 (hzero hz)
  refine ⟨hp0,?_,?_⟩
  · intro t ht s x hs he
    by_contra! hbad
    have hn : (x:ℂ) ≠ 0 := by
      intro hz
      have hz' : x=0 := by exact_mod_cast hz
      subst x
      cases s <;> simp [Side.ray,Side.sign] at hs
    exact (Vr.trace_ne_of_bad hp hg.2.1 ht ((bad_iff hw.1 hs).2 hbad) hn) he
  · intro hfin
    let T := (X ω).life.toNNReal
    have hTl : (T:ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin
    have hT : 0 < T := by
      change (0:ℝ≥0) < T
      exact ENNReal.coe_lt_coe.1 (by rw [hTl]; exact hp0)
    have hBad : Vq.IsBadPoint w.xL w.xR w.ρL w.ρR ((X ω).η T) := by
      apply Vr.tip_bad_of_isGeneratingTrace hT (β := fun t => B t ω)
      · rw [hTl]; exact hp
      · rw [hTl]; exact hg.2.1
      · exact hb.continuousAt
    have htipne : (X ω).η T ≠ 0 := by
      intro hz
      have he := hi (le_of_eq hTl) (show (0:ℝ≥0∞) ≤ (X ω).life from bot_le) (hz.trans hg.2.1.1.symm)
      exact hT.ne' he
    let x := ((X ω).η T).re
    have he : (X ω).η T = (x:ℂ) := Complex.ext (by simp [x]) (by simp [hBad.1])
    have hx : x ≠ 0 := fun h => htipne (by rw [he,h,Complex.ofReal_zero])
    rcases lt_or_gt_of_ne hx with h | h
    · have hs : x ∈ Side.left.ray := by simp [Side.ray,Side.sign]; linarith
      refine ⟨.left,x,hs,he,(bad_iff hw.1 hs).1 ?_⟩
      rwa [← he]
    · have hs : x ∈ Side.right.ray := by simpa [Side.ray,Side.sign] using h
      refine ⟨.right,x,hs,he,(bad_iff hw.1 hs).1 ?_⟩
      rwa [← he]

end IGBlueprint.Lib.N42_1Threshold

#print axioms IGBlueprint.Lib.N42_1Threshold.bad_iff
#print axioms IGBlueprint.Lib.N42_1Threshold.ae_threshold_read


/-! The simultaneous closed-lifetime boundary avoidance for every labelled
ordinary word, by reducing to its canonical boundary heights and using the
already proved GB7a comparison. Passive and coincident marks are preserved
in the asserted exclusion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Avoid

open InteractingSLE

/-- The canonical force word of the original heights, coupled on the actual
sample space, is a zero-angle flow line of the original height data. -/
theorem normalized_flow {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling k (N7_1N.fw k w) e.law X h ∧
      IsGFFWithBoundaryData e.law h (w.heights k) w.marks ∧
      IsFlowLine k (w.heights k) (N7_1H.marksF w) 0 0 e.law h
        (fun ω => (X ω).η) (fun ω => (X ω).life) := by
  let v := N7_1N.fw k w
  obtain ⟨hv,hcum,_⟩ := N7_1N.norm_word hk hw
  obtain ⟨e,X,h,hC,_,_⟩ := N4_1.coupled_spec hk hv
  have hC' := hC
  obtain ⟨hm,⟨F,B,hP,hHull,hgen⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have he : v.heights k = w.heights k :=
    N14_1.heights_eq_of_cum hv hw fun s r _ => hcum s r
  have hg : IsGFFWithBoundaryData e.law h (w.heights k) w.marks := by
    refine ⟨hHull.2.1,fun u hu => ?_⟩
    have hvmean := N7_1F.mean_spec k v
    have hvmean' : IsBoundedHarmonicExtension (w.heights k) (w.marks ∪ v.marks) (v.mean k) := by
      rw [← he]
      exact RLC.isBoundedHarmonicExtension_mono hvmean subset_union_right
    have hue := RLC.isBoundedHarmonicExtension_mono hu (subset_union_left : w.marks ⊆ w.marks ∪ v.marks)
    have heq := Impl.eqOn_of_isBoundedHarmonicExtension
      ((N7_1H.finite_marks w).union (N7_1H.finite_marks v)) hue hvmean'
    have heval : (fun φ (ω : e.space) => h ω φ - ∫ z, u z * φ z) =
        fun φ ω => h ω φ - ∫ z, v.mean k z * φ z := by
      funext φ ω
      rw [N7_1F.integral_congr_H heq φ]
    rw [heval]
    exact hHull.2.2.1 _ hvmean
  refine ⟨e,X,h,hC',hg,h,F,(fun t ω => (X ω).W t),
    (fun i t ω => (X ω).toDrive.left v (Fin.cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm i) t),
    (fun i t ω => (X ω).toDrive.right v (Fin.cast (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm i) t),B,?_,?_,?_⟩
  · intro ω φ φ' hφ
    have eφ : φ' = φ := DFunLike.ext _ _ fun z => by rw [hφ z, Complex.ofReal_zero,add_zero]
    rw [eφ,zero_mul,zero_mul,add_zero]
  · have hCast := N5_2.hull_cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm
      (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm hHull
    simpa only [N7_1N.fw,N5_2.word_xL,N5_2.word_xR,N5_2.word_ρL,N5_2.word_ρR,Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self,N7_1H.stepsOf] using hCast
  · filter_upwards [hgen] with ω hη
    simpa only [Complex.ofReal_zero,sub_zero] using hη

/-- All protected unmarked real points form an open subset of the real line. -/
def protectedReal (k : ℝ) (w : Word) : Set ℝ :=
  {x | x ∉ w.marks ∧ ((0 < x ∧ avoid k ≤ Sec4.cumWeightRight k (w.heights k x)) ∨
    (x < 0 ∧ avoid k ≤ Sec4.cumWeightLeft k (w.heights k x)))}

theorem isOpen_protectedReal (k : ℝ) (w : Word) : IsOpen (protectedReal k w) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hxJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hconst := N7_1H.stepsOf_valid k w x hxJ
  have hmarks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hx.1
  rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
  · filter_upwards [hconst,hmarks,Ioi_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inl ⟨hys,by change avoid k ≤ Sec4.cumWeightRight k (w.heights k y); rw [hy]; exact hv⟩⟩
  · filter_upwards [hconst,hmarks,Iio_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inr ⟨hys,by change avoid k ≤ Sec4.cumWeightLeft k (w.heights k y); rw [hy]; exact hv⟩⟩

/-- The image of any open real set is exhausted by compact rational intervals.
Consequently avoiding it is a measurable curve event. -/
theorem measurableSet_avoid_real {A : Set ℝ} (hA : IsOpen A) :
    MeasurableSet {c : Curve | Disjoint c.trace (realPt '' A)} := by
  have he : {c : Curve | Disjoint c.trace (realPt '' A)} =
      ⋂ q : ℚ × ℚ, {c : Curve | Icc (q.1:ℝ) (q.2:ℝ) ⊆ A →
        Disjoint c.trace (realPt '' Icc (q.1:ℝ) (q.2:ℝ))} := by
    ext c
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h q hq
      exact h.mono_right (image_mono hq)
    · intro h
      rw [Set.disjoint_left]
      rintro _ hc ⟨x,hx,rfl⟩
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hA x hx
      obtain ⟨l,hl,hxL⟩ := exists_rat_btwn (show x-ε<x by linarith)
      obtain ⟨r,hxR,hr⟩ := exists_rat_btwn (show x<x+ε by linarith)
      have hq : Icc (l:ℝ) (r:ℝ) ⊆ A := by
        intro y hy
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact Set.disjoint_left.1 (h (l,r) hq) hc ⟨x,⟨hxL.le,hxR.le⟩,rfl⟩
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : Icc (q.1:ℝ) (q.2:ℝ) ⊆ A
  · simpa only [h,true_implies] using N4_1.measurableSet_disjoint_trace
      (isCompact_Icc.image N61_1.continuous_realPt : IsCompact (realPt '' Icc (q.1:ℝ) (q.2:ℝ)))
  · simp [h]

/-- The chordal law of every ordered word avoids all the protected points
on both real rays, including the terminal point. -/
theorem ae_avoid_chord {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace (realPt '' protectedReal k w) := by
  obtain ⟨e,X,h,hC,hG,hFlow⟩ := normalized_flow hk.1 hw
  let v := N7_1N.fw k w
  obtain ⟨hv,_,hLaw⟩ := N7_1N.norm_word hk.1 hw
  obtain ⟨hm,⟨F,B,hP,hHull,_⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have hG' : IsGFFWithBoundaryData e.law h (w.heights k) (N7_1H.marksF w : Set ℝ) := by
    rw [N7_1H.coe_marksF]; exact hG
  have hAvoid := Supp8.gb7aFlowStatement.ae_forall hk.1 hk.2 (N7_1H.stepsOf_valid k w) hG' hFlow
  have hR : Runs k v e.law X := ⟨hm,⟨F,B,hP,hHull.1⟩,hae⟩
  have hCm : AEMeasurable (fun ω => (X ω).path) e.law :=
    (PathMeasurable.measurable_path'.comp hm).aemeasurable.congr
      (hae.mono fun ω hh => (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)).symm)
  have hpath : e.law.map (fun ω => (X ω).path) = chordal k w := by
    rw [← hLaw,N6_3.chordal_eq_raw hk.1 hv hR]
    apply Measure.map_congr
    exact hae.mono fun ω hh => PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)
  rw [← hpath]
  apply N4_1.ae_map_of_ae hCm (measurableSet_avoid_real (isOpen_protectedReal k w))
  filter_upwards [hAvoid,hae] with ω hh hg
  rw [Set.disjoint_left]
  rintro _ hc ⟨x,hx,rfl⟩
  have hJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hη (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ (X ω).life) : (X ω).η t ≠ (x:ℂ) := by
    rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
    · exact (hh t ht x hJ).1 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
    · exact (hh t ht x hJ).2 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
  rw [N9_2Path.trace_path hg.2] at hc
  obtain ⟨r,hr,he⟩ := hc
  unfold Stage.fromTime at he
  split_ifs at he with hlt
  · let t := (r/(1-r)).toNNReal
    by_cases hT : (t:ℝ≥0∞) ≤ (X ω).life
    · exact hη t hT (OnePoint.coe_injective he)
    · have hlife : (X ω).life ≠ ⊤ := fun htop => hT (by rw [htop]; exact le_top)
      rw [hg.2.2.2.1 t (le_of_not_ge hT)] at he
      exact hη _ (ENNReal.coe_toNNReal hlife).le (OnePoint.coe_injective he)
  · unfold Stage.endPoint at he
    split_ifs at he with ht
    · exact OnePoint.infty_ne_coe _ he
    · exact hη _ (ENNReal.coe_toNNReal ht).le (OnePoint.coe_injective he)

end IGBlueprint.Lib.N42_1Avoid

#print axioms IGBlueprint.Lib.N42_1Avoid.normalized_flow
#print axioms IGBlueprint.Lib.N42_1Avoid.isOpen_protectedReal
#print axioms IGBlueprint.Lib.N42_1Avoid.measurableSet_avoid_real
#print axioms IGBlueprint.Lib.N42_1Avoid.ae_avoid_chord


/-! New visible banks carry no nonzero cumulative weight at the launch
angle, also at a finite natural threshold. The retained zero labels are
important because they identify the two exact edges of the closed hull. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1NewBank

open InteractingSLE QuantumZipper MartChar.RealFlow
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N15_1M

/-- A nonzero point that has a forward solution through a closed stop
cannot have been visited by the trace up to that stop. -/
theorem alive_off_track {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {T : ℝ≥0} (hTl : (T:ℝ≥0∞) ≤ a.life)
    {p : ℂ} (hp : p ≠ 0) {u : ℝ → ℂ}
    (hu : IsForwardSol a.toDrive.realDriver p T u) : p ∉ a.track T := by
  rintro ⟨s,hs,hp'⟩
  have hs0 : 0 < s := by
    by_contra! he
    have hs' : s=0 := le_antisymm he bot_le
    exact hp (hp'.symm.trans (hs' ▸ hg.1.1))
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hsl : (s:ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hs.2).trans hTl
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hsl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (s:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hsl
  have htip := TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hη hWc hW0
    (NNReal.coe_pos.2 hs0) hηc
  rw [Real.toNNReal_coe,hp'] at htip
  exact Supp8.GB6.not_isForwardSol_of_tip hWc hW0 s.coe_nonneg htip
    ⟨hu.1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs.2)),
      fun r hr => hu.2 r ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.2 hs.2)⟩⟩

/-- Boundary coordinates strictly beyond the right edge are images of
alive real points. -/
theorem right_edge_off {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life)
    {x : ℝ} (hx : rightImg a.toDrive.realDriver 0 T-a.W T < x) :
    extendFrom H (a.unzip T) (x:ℂ) ∉ a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0 (NNReal.coe_pos.2 hT) hηc
  obtain ⟨y,hy,hAlive,hgImg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWc T.coe_nonneg
    (M := x+W T) (by rw [hWT]; linarith)
  have hsol := WangWu.isForwardSol_of_alive hWc hAlive
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0 T.coe_nonneg
    (show (y:ℂ) ∈ Hbar by simp [Hbar]) hsol
  have he' : (cflow W y T:ℂ) = (x:ℂ) := by
    apply congrArg Complex.ofReal
    unfold gImg at hgImg
    linarith
  rw [he'] at he
  change extendFrom H (a.unzip T) (x:ℂ) = (y:ℂ) at he
  rw [he]
  exact alive_off_track hg hW h0 hTl (Complex.ofReal_ne_zero.2 hy.ne') hsol

/-- Boundary coordinates strictly beyond the left edge are images of
alive real points. -/
theorem left_edge_off {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life)
    {x : ℝ} (hx : x < -rightImg (fun r => -a.toDrive.realDriver r) 0 T-a.W T) :
    extendFrom H (a.unzip T) (x:ℂ) ∉ a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0 (NNReal.coe_pos.2 hT) hηc
  obtain ⟨y,hy,hAlive,hgImg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWc.neg T.coe_nonneg
    (M := -x-W T) (by
      change rightImg (fun r => -W r) 0 T < -x-W T
      rw [hWT]
      change x < -rightImg (fun r => -W r) 0 T-a.W T at hx
      linarith)
  have hsol := WangWu.isForwardSol_neg_of_alive hWc hAlive
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0 T.coe_nonneg
    (show -(y:ℂ) ∈ Hbar by simp [Hbar]) hsol
  have he' : -(cflow (fun r => -W r) y T:ℂ) = (x:ℂ) := by
    rw [← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    unfold gImg at hgImg
    change -W T + cflow (fun r => -W r) y T = -x-W T at hgImg
    linarith
  rw [he'] at he
  change extendFrom H (a.unzip T) (x:ℂ) = -(y:ℂ) at he
  rw [he]
  exact alive_off_track hg hW h0 hTl (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hy.ne')) hsol

/-- The reworded cumulatives at every non-marked chart point mapping onto
the newly explored trace are zero. The original word retains both zero
labels, as in `SwitchState.turn`. -/
theorem new_bank_zero {a : Stage} {w : Word} {k : ℝ} {b : ℝ≥0 → ℝ}
    (hw : w.ordered) (hg : a.generated) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b a.life)
    (hLzero : ∃ i, w.xL i=0) (hRzero : ∃ j, w.xR j=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ}
    (hx : x ∈ s.ray) (hm : x ∉ (a.reword w T).sites s)
    (hbank : extendFrom H (a.unzip T) (x:ℂ) ∈ a.track T) :
    (a.reword w T).cum s |x| = 0 := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hT hTl hW (fun _ _ => rfl)
  have hord := (terminal_force_order hf hp hT hTl).1
  have hmarksL (i : Fin (a.reword w T).left.length) : (a.reword w T).xL i ∈ (a.reword w T).sites .left :=
    ⟨(a.reword w T).ρL i,by change (a.reword w T).left.get i ∈ (a.reword w T).left; exact List.get_mem _ _⟩
  have hmarksR (i : Fin (a.reword w T).right.length) : (a.reword w T).xR i ∈ (a.reword w T).sites .right :=
    ⟨(a.reword w T).ρR i,by change (a.reword w T).right.get i ∈ (a.reword w T).right; exact List.get_mem _ _⟩
  cases s with
  | left =>
    have hx' : x < 0 := by simpa [Side.ray,Side.sign] using hx
    obtain ⟨i,hi⟩ := hLzero
    have hpos := hL i ⟨bot_le,le_rfl⟩
    change a.toDrive.left w i T = -rightImg (fun r => -W r) (-w.xL i) T at hpos
    rw [hi,neg_zero] at hpos
    let j : Fin (a.reword w T).left.length := Fin.cast length_left_rw.symm i
    have hpos' : (a.reword w T).xL j = -rightImg (fun r => -W r) 0 T - a.W T := by
      rw [xL_rw]; simpa [j] using congrArg (fun r => r-a.W T) hpos
    have hle : -rightImg (fun r => -W r) 0 T-a.W T ≤ x :=
      le_of_not_gt fun he => left_edge_off hg hW hp.1 hT hTl he hbank
    have hlt : -rightImg (fun r => -W r) 0 T-a.W T < x :=
      lt_of_le_of_ne hle fun he => hm (hpos'.trans he ▸ hmarksL j)
    change (∑ i : Fin (a.reword w T).left.length, if |(a.reword w T).xL i| ≤ |x| then
      (a.reword w T).ρL i else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonpos (hord.2.1 j),abs_of_neg hx']
    have hposj := hL (Fin.cast length_left_rw j) ⟨bot_le,le_rfl⟩
    change a.toDrive.left w (Fin.cast length_left_rw j) T =
      -rightImg (fun r => -W r) (-w.xL (Fin.cast length_left_rw j)) T at hposj
    rw [xL_rw,hposj]
    have hmono := rightImg_mono_index hWc.neg T.coe_nonneg (neg_nonneg.2 (hw.2.1 (Fin.cast length_left_rw j)))
    change rightImg (fun r => -W r) 0 T ≤ rightImg (fun r => -W r) (-w.xL (Fin.cast length_left_rw j)) T at hmono
    linarith
  | right =>
    have hx' : 0 < x := by simpa [Side.ray,Side.sign] using hx
    obtain ⟨i,hi⟩ := hRzero
    have hpos := hR i ⟨bot_le,le_rfl⟩
    change a.toDrive.right w i T = rightImg W (w.xR i) T at hpos
    rw [hi] at hpos
    let j : Fin (a.reword w T).right.length := Fin.cast length_right_rw.symm i
    have hpos' : (a.reword w T).xR j = rightImg W 0 T-a.W T := by
      rw [xR_rw]; simpa [j] using congrArg (fun r => r-a.W T) hpos
    have hle : x ≤ rightImg W 0 T-a.W T :=
      le_of_not_gt fun he => right_edge_off hg hW hp.1 hT hTl he hbank
    have hlt : x < rightImg W 0 T-a.W T :=
      lt_of_le_of_ne hle fun he => hm ((hpos'.trans he.symm) ▸ hmarksR j)
    change (∑ i : Fin (a.reword w T).right.length, if |(a.reword w T).xR i| ≤ |x| then
      (a.reword w T).ρR i else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonneg (hord.2.2.2 j),abs_of_pos hx',xR_rw]
    have hposj := hR (Fin.cast length_right_rw j) ⟨bot_le,le_rfl⟩
    change a.toDrive.right w (Fin.cast length_right_rw j) T =
      rightImg W (w.xR (Fin.cast length_right_rw j)) T at hposj
    rw [hposj]
    have hmono := rightImg_mono_index hWc T.coe_nonneg (hw.2.2.2 (Fin.cast length_right_rw j))
    linarith

end IGBlueprint.Lib.N42_1NewBank

#print axioms IGBlueprint.Lib.N42_1NewBank.alive_off_track
#print axioms IGBlueprint.Lib.N42_1NewBank.right_edge_off
#print axioms IGBlueprint.Lib.N42_1NewBank.left_edge_off
#print axioms IGBlueprint.Lib.N42_1NewBank.new_bank_zero


/-! Real points surviving the closed stop retain the exact old height and
side. Thus an old protected bank keeps its cumulative at every later angle
when it survives in the next active chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SurvivingRead

open QuantumZipper InteractingSLE IGBlueprint.Lib.N4_1

/-- The strict old unmarked real reading survives unchanged as an unmarked
reading in the actual stopped force word. -/
theorem surviving_read {k : ℝ} {a : Stage} {w : Word} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : x ∉ w.marks)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (a.reword w T).heights k (u T).re = w.heights k x ∧
      (u T).re ∉ (a.reword w T).marks ∧ ((u T).re < 0 ↔ x < 0) := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  let V := fun r : ℝ => (u r).re+W r
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact mem_insert _ _)
  obtain ⟨hVc,hV,hV0,hSafe,hSide⟩ := real_forward_closed hWc hW0 (NNReal.coe_pos.2 hT) hx0 hu
  change V 0=x at hV0
  have hL (i : Fin w.left.length) : Continuous (a.toDrive.left w i) := hf.2.1 _ _
  have hR (i : Fin w.right.length) : Continuous (a.toDrive.right w i) := hf.2.1 _ _
  obtain ⟨hLf,hRf⟩ := closed_forces_of_local_path hT (hp.isSLEPathUpTo hTl) hL hR
  have hL0 (i : Fin w.left.length) : a.toDrive.left w i 0 = w.xL i := hp.2.1 i
  have hR0 (i : Fin w.right.length) : a.toDrive.right w i 0 = w.xR i := hp.2.2.1 i
  have hLne (i : Fin w.left.length) : V 0≠a.toDrive.left w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hL0 i]
    intro h
    exact hx (Or.inr (Or.inl ⟨i,h.symm⟩))
  have hRne (i : Fin w.right.length) : V 0≠a.toDrive.right w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hR0 i]
    intro h
    exact hx (Or.inr (Or.inr ⟨i,h.symm⟩))
  have hsg : V T-W T<0 ↔ V 0<0 := by rw [hV0]; exact hSide T ⟨T.coe_nonneg,le_rfl⟩
  obtain ⟨hheight,hmark⟩ := surviving_force_heights hWc hVc hV hSafe
    (fun i => ((hL i).comp continuous_real_toNNReal).continuousOn)
    (fun i => ((hR i).comp continuous_real_toNNReal).continuousOn)
    hLf hRf hLne hRne w.ρL w.ρR k (r:=(T:ℝ)) ⟨T.coe_nonneg,le_rfl⟩ hW0 hsg
  have hVs : V T-W T=(u T).re := add_sub_cancel_right _ _
  change forceBoundaryData k w.ρL w.ρR
    (fun i => a.toDrive.left w i (T:ℝ).toNNReal-W T)
    (fun j => a.toDrive.right w j (T:ℝ).toNNReal-W T) (V T-W T)=
    forceBoundaryData k w.ρL w.ρR (fun i => a.toDrive.left w i (0:ℝ).toNNReal)
      (fun j => a.toDrive.right w j (0:ℝ).toNNReal) (V 0) at hheight
  rw [hVs,hV0] at hheight
  rw [hVs] at hmark hsg
  simp only [Function.comp_apply,Real.toNNReal_coe,Real.toNNReal_zero,hL0,hR0,W,Drive.realDriver] at hheight hmark
  refine ⟨?_,?_,by simpa [hV0] using hsg⟩
  · rw [reword_boundary_data]; exact hheight
  · rw [reword_boundary_marks]; exact hmark

/-- If the old real point is unmarked, its outward cumulative is also
unchanged. This is the input for the protected-angle induction. -/
theorem surviving_cum {k : ℝ} (hk : 0<k) {a : Stage} {w : Word} {β : ℝ≥0 → ℝ}
    (hw : w.ordered) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ}
    (hx : x ∉ w.marks) (hs : x ∈ s.ray) {u : ℝ → ℂ}
    (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (u T).re ∈ s.ray ∧ (u T).re ∉ (a.reword w T).marks ∧
    (a.reword w T).cum s |(u T).re|=w.cum s |x| := by
  obtain ⟨he,hm,hsg⟩ := surviving_read hf hp hT hTl hx hu
  have hord := (terminal_force_order hf hp hT hTl).1
  have hlam : lam k ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk).ne'
  rw [N14_1.heights_of_unmarked_cum hord k hm,N14_1.heights_of_unmarked_cum hw k hx] at he
  cases s with
  | left =>
    have hleft : x < 0 := by simpa [Side.ray,Side.sign] using hs
    have hleft' := hsg.mpr hleft
    rw [if_pos hleft',if_pos hleft] at he
    refine ⟨by simpa [Side.ray,Side.sign] using hleft',hm,?_⟩
    exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hlam) he)
  | right =>
    have hright : 0 < x := by simpa [Side.ray,Side.sign] using hs
    have hn : ¬ (u T).re<0 := mt hsg.mp (not_lt.2 hright.le)
    have hne : (u T).re ≠ 0 := fun h => hm (by rw [h]; exact mem_insert _ _)
    rw [if_neg hn,if_neg (not_lt.2 hright.le)] at he
    refine ⟨by simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt hn) hne.symm,hm,?_⟩
    exact add_left_cancel (mul_left_cancel₀ hlam he)

end IGBlueprint.Lib.N42_1SurvivingRead

#print axioms IGBlueprint.Lib.N42_1SurvivingRead.surviving_read
#print axioms IGBlueprint.Lib.N42_1SurvivingRead.surviving_cum
