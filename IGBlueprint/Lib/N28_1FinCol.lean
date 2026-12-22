import IGBlueprint.Lib.N28_1FinPath
import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N20_1CompactEvent
import IGBlueprint.Lib.N20_2Force

/-! The first collision of the gap with the driver, started at the antipodal
gap: with a uniform probability a fixed ball around the force point is outside
of the domain at that time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1

/-- The tip and the gap of a radial path, on real times. -/
def rtrj (r : Radial) : Traj := fun t => (N20_1T.tipM t.toNNReal r.W,r.oneGap t.toNNReal)

theorem measurable_oneGap (t : ℝ≥0) : Measurable fun r : Radial => r.oneGap t :=
  ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp measurable_V)).sub
    ((measurable_pi_apply t).comp N20_1T.measurable_W)

theorem measurable_rtrj : Measurable rtrj := measurable_pi_iff.2 fun _ =>
  ((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).prodMk (measurable_oneGap _)

/-- The gap is at an end of `[0,2π]`. -/
def Hit (r : Radial) (t : ℝ≥0) : Prop := r.oneGap t = 0 ∨ r.oneGap t = 2*π

theorem mem_colTest_rtrj {r : Radial} (hG : Continuous r.oneGap) {s : ℝ} (hs : 0 ≤ s) :
    rtrj r ∈ colTest 0 s ↔ ∃ t ≤ s.toNNReal, Hit r t := by
  rw [mem_colTest hs (hG.comp continuous_real_toNNReal).continuousOn]
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v.toNNReal,Real.toNNReal_le_toNNReal hv.2,h⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨t,⟨t.coe_nonneg,by rw [←Real.coe_toNNReal s hs]; exact NNReal.coe_le_coe.2 ht⟩,?_⟩
    have h' : r.oneGap t = 0 ∨ r.oneGap t = 2*π := h
    simpa only [rtrj,Real.toNNReal_coe] using h'

theorem exists_first_hit {r : Radial} (hG : Continuous r.oneGap) (h : ∃ t, Hit r t) :
    ∃ τ, Hit r τ ∧ ∀ u < τ, ¬ Hit r u := by
  have hc : IsClosed {t | Hit r t} := (isClosed_eq hG continuous_const).union (isClosed_eq hG continuous_const)
  refine ⟨sInf {t | Hit r t},hc.csInf_mem h (OrderBot.bddBelow _),fun u hu hh => ?_⟩
  exact absurd (csInf_le (OrderBot.bddBelow {t | Hit r t}) hh) (not_le.2 hu)

/-- Dense interior samples test whether the domain avoids a ball. -/
theorem ball_test {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (z : ℂ) (d : ℝ) :
    (∀ y ∈ Sd ∩ D, d ≤ ‖radialInv (N20_1T.toC r.W) s y-z‖) ↔ Disjoint (ball z d) (radialDomain r.W s) := by
  rw [N20_1T.toC_of_continuous hc]
  simp only [ContinuousMap.coe_mk]
  have hbij := RadGen.bijOn_radialInv (RadSew.contW hc s)
  have hinv := (radialInv_differentiableOn (RadSew.contW hc s)).continuousOn
  constructor
  · intro h
    have hbound : ∀ y ∈ D, d ≤ ‖radialInv r.W s y-z‖ := by
      intro y hy
      have hdense : Dense Sd := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2
      have hcl : y ∈ closure (D ∩ Sd) := hdense.open_subset_closure_inter Metric.isOpen_ball hy
      have : NeBot (𝓝[D ∩ Sd] y) := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hlim := ((hinv y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := D ∩ Sd) (a := y))
      exact ge_of_tendsto (hlim.sub (tendsto_const_nhds (x := z))).norm
        (eventually_nhdsWithin_of_forall fun x hx => h x ⟨hx.2,hx.1⟩)
    refine Set.disjoint_left.2 fun y hyb hyc => ?_
    rw [←hbij.image_eq] at hyc
    obtain ⟨x,hx,rfl⟩ := hyc
    exact (not_lt_of_ge (hbound x hx)) (by simpa [dist_eq_norm] using hyb)
  · intro h y hy
    by_contra! hlt
    exact Set.disjoint_left.1 h (by simpa [dist_eq_norm] using hlt) (hbij.mapsTo hy.2)

/-- A collision occurs, and as soon as it has occurred the domain avoids the
ball around the initial force point. -/
def colAvoid (d : ℝ) : Set Radial :=
  {r | (∃ N : ℕ, rtrj r ∈ colTest 0 N) ∧ ∀ s : {s : ℚ // 0 < s}, rtrj r ∈ colTest 0 (s : ℚ) →
    ∀ y ∈ Sd ∩ D, d ≤ ‖radialInv (N20_1T.toC r.W) ((s : ℚ) : ℝ).toNNReal y-cis (r.V 0 0)‖}

theorem measurableSet_colAvoid (d : ℝ) : MeasurableSet (colAvoid d) := by
  have he : colAvoid d = (⋃ N : ℕ, rtrj ⁻¹' colTest 0 N) ∩ ⋂ s : {s : ℚ // 0 < s}, ((rtrj ⁻¹' colTest 0 (s : ℚ))ᶜ ∪
      ⋂ y ∈ Sd ∩ D, {r : Radial | d ≤ ‖radialInv (N20_1T.toC r.W) ((s : ℚ) : ℝ).toNNReal y-cis (r.V 0 0)‖}) := by
    ext r
    simp only [colAvoid,mem_ofPred_eq,mem_inter_iff,mem_iUnion,mem_preimage,mem_iInter,mem_union,mem_compl_iff,
      imp_iff_not_or]
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hz : Measurable fun r : Radial => cis (r.V 0 0) := hcis.measurable.comp ((measurable_pi_apply 0).comp
    ((measurable_pi_apply 0).comp measurable_V))
  have hcount : (Sd ∩ D).Countable := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left
  rw [he]
  refine (MeasurableSet.iUnion fun N => measurable_rtrj (measurableSet_colTest _ _)).inter (MeasurableSet.iInter
    fun s => (measurable_rtrj (measurableSet_colTest _ _)).compl.union (MeasurableSet.biInter hcount fun y hy => ?_))
  exact measurableSet_le measurable_const
    (((((N20_1T.continuous_radialInv_point _ (mem_ball_zero_iff.1 hy.2)).measurable).comp
      (N20_1T.measurable_toC.comp N20_1T.measurable_W)).sub hz).norm)

theorem mem_colAvoid {r : Radial} (hW : Continuous r.W) (hG : Continuous r.oneGap) (d : ℝ) :
    r ∈ colAvoid d ↔ (∃ t, Hit r t) ∧ ∀ s : ℚ, 0 < s → (∃ t ≤ (s : ℝ).toNNReal, Hit r t) →
      Disjoint (ball (cis (r.V 0 0)) d) (radialDomain r.W (s : ℝ).toNNReal) := by
  refine and_congr ⟨?_,?_⟩ ⟨?_,?_⟩
  · rintro ⟨N,hN⟩
    obtain ⟨t,-,ht⟩ := (mem_colTest_rtrj hG N.cast_nonneg).1 hN
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    obtain ⟨N,hN⟩ := exists_nat_ge t
    exact ⟨N,(mem_colTest_rtrj hG N.cast_nonneg).2 ⟨t,by rwa [Real.toNNReal_natCast],ht⟩⟩
  · intro h s hs hh
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    exact (ball_test hW _ _ _).1 (h ⟨s,hs⟩ ((mem_colTest_rtrj hG hs'.le).2 hh))
  · intro h s hh
    have hs' : (0 : ℝ) < (s : ℚ) := by exact_mod_cast s.2
    exact (ball_test hW _ _ _).2 (h s s.2 ((mem_colTest_rtrj hG hs'.le).1 hh))

/-- Points of the domain stay in the domain for a while. -/
theorem domain_right_open {W : Angle} (hA : AllGen W) {τ : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W τ) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ≥0, (s : ℝ) < τ+δ → z ∈ radialDomain W s := by
  rw [(hA.gen0 τ).2.2.2.2.2] at hz
  let J := radialTip W '' Icc 0 τ
  have hJ : IsCompact J := isCompact_Icc.image hA.tip0
  have hO : IsOpen (D \ J) := isOpen_ball.sdiff hJ.isClosed
  have h0 : (0 : ℂ) ∈ D \ J := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hU : IsPathConnected (connectedComponentIn (D \ J) 0) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h0)
  obtain ⟨γ,hγ⟩ := hU.joinedIn 0 (mem_connectedComponentIn h0) z hz
  let K : Set ℂ := range γ
  have hK : IsCompact K := isCompact_range γ.continuous
  have hKs : K ⊆ D \ J := by
    rintro _ ⟨t,rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  have hop : IsOpen (radialTip W ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage hA.tip0
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 hop τ fun h => (hKs h).2 ⟨τ,⟨bot_le,le_rfl⟩,rfl⟩
  refine ⟨δ,hδ,fun s hs => ?_⟩
  rw [(hA.gen0 s).2.2.2.2.2]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0,γ.source⟩ ?_ ⟨1,γ.target⟩
  intro x hx
  refine ⟨(hKs hx).1,?_⟩
  rintro ⟨u,hu,rfl⟩
  rcases le_or_gt u τ with h | h
  · exact (hKs hx).2 ⟨u,⟨bot_le,h⟩,rfl⟩
  · refine hb ?_ hx
    have h1 : (τ : ℝ) < u := NNReal.coe_lt_coe.2 h
    have h2 : (u : ℝ) ≤ s := NNReal.coe_le_coe.2 hu.2
    rw [mem_ball,NNReal.dist_eq,abs_of_pos (sub_pos.2 h1)]
    linarith

/-- The event describes the first collision. -/
theorem colAvoid_spec {r : Radial} (hA : AllGen r.W) (hG : Continuous r.oneGap) {d : ℝ} (h : r ∈ colAvoid d) :
    ∃ τ, Hit r τ ∧ (∀ u < τ, ¬ Hit r u) ∧ Disjoint (ball (cis (r.V 0 0)) d) (closure (radialDomain r.W τ)) := by
  obtain ⟨h1,h2⟩ := (mem_colAvoid hA.cont hG d).1 h
  obtain ⟨τ,hτ,hf⟩ := exists_first_hit hG h1
  refine ⟨τ,hτ,hf,?_⟩
  refine Disjoint.closure_right (Set.disjoint_left.2 fun z hz hzd => ?_) isOpen_ball
  obtain ⟨δ,hδ,hs⟩ := domain_right_open hA hzd
  obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show (τ : ℝ) < τ+δ by linarith)
  have hs0 : (0 : ℝ) < s := τ.coe_nonneg.trans_lt hs1
  have hsc : ((s : ℝ).toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0.le
  exact Set.disjoint_left.1 (h2 s (by exact_mod_cast hs0) ⟨τ,(Real.le_toNNReal_iff_coe_le hs0.le).2 hs1.le,hτ⟩) hz
    (hs _ (by rw [hsc]; exact hs2))

end IGBlueprint.Lib.N28_1Fin
