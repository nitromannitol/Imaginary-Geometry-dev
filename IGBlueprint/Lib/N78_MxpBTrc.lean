import IGBlueprint.Lib.N78_MhdWrd
import IGBlueprint.Lib.N78_1FinRot
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N42_1JoinGeometry

/-!
# Node 78.1, `held_trace`: traces read through the chart of the cut

Taken over from the other group, `IGBlueprint/Lib/N78_1MeansFlow.lean`, commit 82fc11e9, with proofs unchanged but for one thing: the observation of a
success is good because the cut is marked (`obs_good`), so neither `goodOn_of_trueData` nor `TrueData` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- The chart carries the closed strip into the closure of the ring. -/
theorem mapsTo_exp_closure (J : AnnularCut) :
    MapsTo (fun w : ℂ => Complex.exp (w - (J.modulus : ℂ))) (closure J.openStrip) (closure (AnnularCut.ring J.modulus)) :=
  MapsTo.closure (fun w hw => by
    have hw' : w.re ∈ Ioo 0 J.modulus := hw
    have e : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw'.2])
    (Complex.continuous_exp.comp (continuous_id.sub continuous_const))

theorem continuousOn_logPoint (J : AnnularCut) (hJ : J.marked) : ContinuousOn J.logPoint (closure J.openStrip) := by
  have hc : ContinuousOn J.map (closure (pt '' AnnularCut.ring J.modulus)) := hJ.2.2.2.2.1.2
  refine hc.comp (f := fun w : ℂ => pt (Complex.exp (w - (J.modulus : ℂ))))
    (OnePoint.continuous_coe.comp
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn fun w hw => ?_
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, mapsTo_exp_closure J hw, rfl⟩

/-- A crossing read in the region has the image of its points as trace. -/
theorem trace_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).trace = inRegion J c := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set t : ℝ → ℂ := fun s => value (c.run s) with ht
  have hmem : ∀ s ∈ unitInterval, c.run s ∈ c.trace := fun s hs => mem_image_of_mem _ hs
  have hpt : ∀ s ∈ unitInterval, pt (t s) = c.run s := fun s hs => by
    have h : c.run s ≠ pole := fun h => h1 (h ▸ hmem s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    change pt (value (c.run s)) = c.run s
    rw [← hz]
    rfl
  have hcl : ∀ s ∈ unitInterval, t s ∈ closure J.openStrip := by
    have e : pt ⁻¹' closure J.strip = closure J.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' J.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    intro s hs
    rw [← e]
    change pt (t s) ∈ closure J.strip
    rw [hpt s hs]
    exact h2 (hmem s hs)
  have htc : ContinuousOn t unitInterval := by
    rw [hoe.isInducing.continuousOn_iff]
    refine (IGBlueprint.Lib.N1_2.continuousOn_run c).congr fun s hs => ?_
    exact hpt s hs
  have hFc : ContinuousOn (fun s => J.logPoint (t s)) unitInterval :=
    (continuousOn_logPoint J hJ).comp htc hcl
  have e1 : (c.map (J.logPoint ∘ value)).trace = (fun s => J.logPoint (t s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hFc
  rw [e1]
  change _ = (fun s => J.logPoint (value s)) '' (c.run '' unitInterval)
  rw [image_image]

theorem part_trace_le (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part a b).trace ⊆ c.trace := by
  have hmaps : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := by
    intro s hs
    constructor
    · nlinarith [ha.1, hb.1, hs.1, hs.2, mul_nonneg ha.1 (sub_nonneg.2 hs.2), mul_nonneg hb.1 hs.1]
    · nlinarith [ha.2, hb.2, hs.1, hs.2, mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_right hb.2 hs.1]
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).comp (by fun_prop) hmaps
  have e : (c.part a b).trace = (fun s => c.run (a + (b - a) * s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hc
  rw [e]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hmaps hs, rfl⟩

theorem run_firstTime_point (c : Curve) (y : Sph) (h : y ∈ c.trace) : c.run (c.firstTime {y}) = y := by
  set T : Set ℝ := {t ∈ unitInterval | c.run t ∈ ({y} : Set Sph)} with hT
  have hne : T.Nonempty := by
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨t, ht, rfl⟩
  have hcl : IsClosed T :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hm := hcl.csInf_mem hne hbdd
  have e : c.firstTime {y} = sInf T := by
    unfold Curve.firstTime
    rw [← hT, csInf_insert hbdd hne]
    exact min_eq_right hm.1.2
  rw [e]
  exact hm.2

/-- After the crossing the full path only runs on its outer line, outside the region. -/
theorem trace_inter_of_after (F A P : Curve) (R : Set Sph)
    (hap : F.after (F.through {A.start}) = A.join (P.between A.finish pole)) (hfin : A.finish ∈ P.trace)
    (hR : Disjoint R P.trace) (hb : (F.through {A.start}).trace ∩ R ⊆ A.trace) : F.trace ∩ R = A.trace ∩ R := by
  have hft : ∀ (c : Curve) (y : Set Sph), c.firstTime y ∈ unitInterval := fun c y =>
    IGBlueprint.Lib.N15_3G1Cut.firstTime_mem c y
  have hB : (P.between A.finish pole).start = A.finish := by
    unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_start, run_firstTime_point P _ hfin]
  have hBsub : (P.between A.finish pole).trace ⊆ P.trace := part_trace_le P (hft _ _) (hft _ _)
  have hj : (A.join (P.between A.finish pole)).trace = A.trace ∪ (P.between A.finish pole).trace :=
    IGBlueprint.Lib.N42_1JoinGeometry.trace_join hB.symm
  have hF : F.trace = (F.through {A.start}).trace ∪ (F.after (F.through {A.start})).trace := by
    have hex : ∃ c : Curve, ∃ t ∈ unitInterval, F.part 0 t = F.through {A.start} ∧ F.part t 1 = c :=
      ⟨_, F.firstTime {A.start}, hft _ _, rfl, rfl⟩
    obtain ⟨t, ht, h1, h2⟩ : ∃ t ∈ unitInterval, F.part 0 t = F.through {A.start} ∧
        F.part t 1 = F.after (F.through {A.start}) := Classical.epsilon_spec hex
    rw [← h1] at h2 ⊢
    rw [← h2, IGBlueprint.Lib.N15_1.trace_part F le_rfl ht.1 ht.2,
      IGBlueprint.Lib.N15_1.trace_part F ht.1 ht.2 le_rfl, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
    rfl
  rw [hF, hap, hj]
  ext y
  constructor
  · rintro ⟨h | h | h, hy⟩
    · exact ⟨hb ⟨h, hy⟩, hy⟩
    · exact ⟨h, hy⟩
    · exact absurd (hBsub h) (disjoint_left.1 hR hy)
  · rintro ⟨h, hy⟩
    exact ⟨Or.inr (Or.inl h), hy⟩
/-- The crossings of a success do not pass through `∞`. -/
theorem trial_pole (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : Succeeds e δ u D x γ) : pole ∉ (trialMap e δ u D x γ v).crossing.1.trace ∧
      pole ∉ (trialMap e δ u D x γ v).crossing.2.trace := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨-, -, hex, -, -⟩, -⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨-, -, -, -, -, -, hB₀⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I := Classical.epsilon_spec hex
  have hB : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec hB₀
  rw [hT]
  exact ⟨hB.2.1, hB.2.2.1⟩

/-- Every level has a time of the curve where the initial piece of the ray ends (as in `N77_5RayMeas`, which is
not imported here). -/
theorem prefix_nonemptyQ {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- With a single tip, the path up to its first visit of the tip is the stub. -/
theorem through_tip {A : Curve} (h : stubGeometry A) {s : ℝ} (hs : singleTip A s) :
    A.through {(orderedPrefix A s).finish} = orderedPrefix A s := by
  have hg : (coordinateRay A).generated := h.2.1
  obtain ⟨t, ht⟩ := prefix_nonemptyQ h s
  have hfin : (orderedPrefix A s).finish = pt ((coordinateRay A).η s) :=
    IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo hg s
  have hrun : A.run t = (orderedPrefix A s).finish := by
    rw [← IGBlueprint.Lib.N1_1J.part_finish A 0 t, ht.2]
    rfl
  have hone : ∀ v ∈ unitInterval, A.run v = (orderedPrefix A s).finish → v = (coordinateRay A).capTime A s := by
    intro v hv he
    have h1 : v ∈ A.times (pt ((coordinateRay A).η s)) := ⟨hv, he.trans hfin⟩
    have h2 : A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} := hs
    rw [h2] at h1
    exact h1
  have hmem : (orderedPrefix A s).finish ∈ A.trace := ⟨t, ht.1, hrun⟩
  have hf : A.firstTime {(orderedPrefix A s).finish} ∈ unitInterval := by
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le ⟨0, ?_⟩ (mem_insert _ _)⟩
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
    · rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]
  have h3 : A.firstTime {(orderedPrefix A s).finish} = t :=
    (hone _ hf (run_firstTime_point _ _ hmem)).trans (hone t ht.1 hrun).symm
  change A.part 0 (A.firstTime {(orderedPrefix A s).finish}) = orderedPrefix A s
  rw [h3]
  exact ht.2

/-- A path read up to a visit of its start is that point. -/
theorem through_start (c : Curve) : (c.through {c.run 0}).trace ⊆ {c.run 0} := by
  have h0 : c.firstTime {c.run 0} = 0 := by
    refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
    rintro v (rfl | hv)
    exacts [zero_le_one, hv.1.1]
  have hc : ContinuousOn (fun s : ℝ => c.run (0 + (0 - 0) * s)) unitInterval := by
    simp only [sub_zero, zero_mul, add_zero]
    exact continuousOn_const
  have e : (c.part 0 0).trace = (fun s : ℝ => c.run (0 + (0 - 0) * s)) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hc
  change (c.part 0 (c.firstTime {c.run 0})).trace ⊆ _
  rw [h0, e]
  rintro _ ⟨s, -, rfl⟩
  simp
/-- A path read through the logarithmic chart is read continuously. -/
theorem continuousOn_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : ContinuousOn (fun s => (J.logPoint ∘ value) (c.run s)) unitInterval := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set t : ℝ → ℂ := fun s => value (c.run s) with ht
  have hmem : ∀ s ∈ unitInterval, c.run s ∈ c.trace := fun s hs => mem_image_of_mem _ hs
  have hpt : ∀ s ∈ unitInterval, pt (t s) = c.run s := fun s hs => by
    have h : c.run s ≠ pole := fun h => h1 (h ▸ hmem s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    change pt (value (c.run s)) = c.run s
    rw [← hz]
    rfl
  have hcl : ∀ s ∈ unitInterval, t s ∈ closure J.openStrip := by
    have e : pt ⁻¹' closure J.strip = closure J.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' J.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    intro s hs
    rw [← e]
    change pt (t s) ∈ closure J.strip
    rw [hpt s hs]
    exact h2 (hmem s hs)
  have htc : ContinuousOn t unitInterval := by
    rw [hoe.isInducing.continuousOn_iff]
    refine (IGBlueprint.Lib.N1_2.continuousOn_run c).congr fun s hs => ?_
    exact hpt s hs
  have hFc : ContinuousOn (fun s => J.logPoint (t s)) unitInterval :=
    (continuousOn_logPoint J hJ).comp htc hcl
  exact hFc

/-- The start of a path read through the logarithmic chart. -/
theorem start_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).start = J.logPoint (value c.start) :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun (continuousOn_map_logPoint J hJ c h1 h2)

/-- The end of a path read through the logarithmic chart. -/
theorem finish_map_logPoint (J : AnnularCut) (hJ : J.marked) (c : Curve) (h1 : pole ∉ c.trace)
    (h2 : c.trace ⊆ closure J.strip) : (c.map (J.logPoint ∘ value)).finish = J.logPoint (value c.finish) := by
  change (Curve.ofRaw _).finish = _
  rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  exact IGBlueprint.Lib.N1_2.ofFun_spec (continuousOn_map_logPoint J hJ c h1 h2) 1

/-- On a success the observation is good: it is the outer part of a marked cut. -/
theorem obs_good {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) :
    (obs e δ x γ).good := by
  obtain ⟨-, -, hex, -⟩ := h.2.2.1
  obtain ⟨I, hI⟩ := hex
  exact hI.1 ▸ hI.2.2.2.1.1

end IGBlueprint.Lib.N78_MxpB
