import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N1_1Curve

/-! Trace containment through the first cap edge, and the identity launch. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### Traces of curves -/

theorem range_subset_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) :
    range f ⊆ range g := by
  rintro _ ⟨u, rfl⟩
  have hc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost f g < ε by rw [h]; exact hε)
  exact ⟨g (e u), ⟨_, rfl⟩,
    (dist_le_sdist _ _).trans_lt ((le_mc f g e u).trans_lt he)⟩

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, N17_2Chart.run_coe c u⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N17_2Chart.ofRaw_rep _
  have h0 : matchCost (Curve.ofRaw p).rep p = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  rw [trace_eq_range]
  exact Subset.antisymm (range_subset_of_matchCost h0)
    (range_subset_of_matchCost (by rw [matchCost_comm]; exact h0))

theorem firstTime_bdd (c : Curve) (A : Set Sph) :
    BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (firstTime_bdd c A) (mem_insert 1 _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem firstTime_le {c : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ unitInterval)
    (hA : c.run t ∈ A) : c.firstTime A ≤ t :=
  csInf_le (firstTime_bdd c A) (mem_insert_of_mem 1 ⟨ht, hA⟩)

theorem trace_through_subset (c : Curve) (A : Set Sph) :
    (c.through A).trace ⊆ c.run '' Icc 0 (c.firstTime A) := by
  obtain ⟨hT0, hT1⟩ := firstTime_mem c A
  rw [through_eq, trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  have hu0 : (0 : ℝ) ≤ c.firstTime A * u := mul_nonneg hT0 u.2.1
  have hu1 : c.firstTime A * u ≤ c.firstTime A := mul_le_of_le_one_right hT0 u.2.2
  have hmem : c.firstTime A * u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu1.trans hT1⟩
  refine ⟨c.firstTime A * u, ⟨hu0, hu1⟩, ?_⟩
  show c.run (c.firstTime A * u) = c.rep (projIcc 0 1 zero_le_one (c.firstTime A * u))
  rw [N17_2Window.run_eq]

/-! ### The path until the edge of a cap stays in the closed cap -/

theorem pt_mem_closure_half {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hz : z ∈ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    exact h
  rw [hind.closure_eq_preimage_closure_image] at hz
  exact hz

theorem isOpen_onSphere (U : Window) : IsOpen (onSphere U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ U.2

theorem frontier_of_valid {A : Cap} (hA : A.valid) :
    frontier (onSphere A.inside) = A.edge.trace ∪ realPt '' A.flat :=
  hA.2.2.2.2.2.2.1

theorem realPt_mem_closure {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat) :
    realPt x ∈ closure (onSphere A.inside) := by
  apply frontier_subset_closure
  rw [frontier_of_valid hA]
  exact Or.inr ⟨x, hx, rfl⟩

theorem not_mem_onSphere_real {U : Window} (hU : U ≤ hWin) (x : ℝ) : realPt x ∉ onSphere U := by
  rintro ⟨z, hz, hzx⟩
  have hz' : z = (x : ℂ) := OnePoint.coe_injective hzx
  have him : 0 < z.im := hU hz
  rw [hz'] at him
  simp at him

/-- Near a base point of a cap off the edge, the closed upper half-plane lies in the closed cap. -/
theorem nhd_closure_inside {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat)
    (hxE : realPt x ∉ A.edge.trace) :
    ∃ ε > 0, ∀ w : ℂ, w ∈ Metric.ball (x : ℂ) ε → 0 ≤ w.im →
      pt w ∈ closure (onSphere A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  set E := A.edge.trace
  have hEc : IsClosed E := (isCompact_trace _).isClosed
  have hO : IsOpen (((↑) : ℂ → Sph) ⁻¹' Eᶜ) := hEc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (x : ℂ) hxE
  refine ⟨ε, hε, fun w hw hwim => ?_⟩
  set B := Metric.ball (x : ℂ) ε ∩ QuantumZipper.H with hB
  -- a point of the cap in the ball
  have hcl := realPt_mem_closure hA hx
  have hVo : IsOpen (pt '' Metric.ball (x : ℂ) ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨q, hqV, hqU⟩ := mem_closure_iff.1 hcl _ hVo ⟨x, Metric.mem_ball_self hε, rfl⟩
  obtain ⟨z₁, hz₁b, rfl⟩ := hqV
  have hz₁H : z₁ ∈ QuantumZipper.H := by
    obtain ⟨z₂, hz₂, hz₂e⟩ := id hqU
    have : z₂ = z₁ := OnePoint.coe_injective hz₂e
    subst this
    exact inside_le_hWin hA hz₂
  -- the half ball lies in the cap
  have hBpre : IsPreconnected (pt '' B) :=
    ((Convex.inter (convex_ball _ _) (convex_halfSpace_im_gt 0)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn
  have hBsub : pt '' B ⊆ half \ E := by
    rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
  have hBin : pt '' B ⊆ onSphere A.inside := by
    rw [hU]
    have hq : pt z₁ ∈ connectedComponentIn (half \ E) z₀ := by rw [← hU]; exact hqU
    rw [connectedComponentIn_eq hq]
    exact hBpre.subset_connectedComponentIn ⟨z₁, ⟨hz₁b, hz₁H⟩, rfl⟩ hBsub
  -- `w` is a limit of points of the half ball
  have hwB : w ∈ closure B := by
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    have hd : dist w (x : ℂ) < ε := hw
    set s := min δ (ε - dist w (x : ℂ)) / 2 with hs
    have hs0 : 0 < s := by
      have : 0 < min δ (ε - dist w (x : ℂ)) := lt_min hδ (by linarith)
      linarith
    have hsδ : s < δ := by
      have : min δ (ε - dist w (x : ℂ)) ≤ δ := min_le_left _ _
      linarith
    have hsε : s < ε - dist w (x : ℂ) := by
      have : min δ (ε - dist w (x : ℂ)) ≤ ε - dist w (x : ℂ) := min_le_right _ _
      have : 0 < ε - dist w (x : ℂ) := by linarith
      linarith
    have hds : dist w (w + s * Complex.I) = s := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    refine ⟨w + s * Complex.I, ⟨?_, ?_⟩, by rw [hds]; exact hsδ⟩
    · show dist (w + s * Complex.I) (x : ℂ) < ε
      calc dist (w + s * Complex.I) (x : ℂ) ≤ dist (w + s * Complex.I) w + dist w (x : ℂ) :=
            dist_triangle _ _ _
        _ = s + dist w (x : ℂ) := by rw [dist_comm, hds]
        _ < ε := by linarith
    · show 0 < (w + s * Complex.I).im
      have him : (w + s * Complex.I).im = w.im + s := by simp
      rw [him]
      linarith
  have hpw : pt w ∈ closure (pt '' B) :=
    map_mem_closure OnePoint.continuous_coe hwB (mapsTo_image _ _)
  exact closure_mono hBin hpw

/-- **The path until the edge stays in the closed cap.** -/
theorem run_mem_closure {A : Cap} (hA : A.valid) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ c.firstTime A.edge.trace) :
    c.run t ∈ closure (onSphere A.inside) := by
  set F := closure (onSphere A.inside) with hF
  set E := A.edge.trace with hE
  set T := c.firstTime E with hT
  obtain ⟨hT0, hT1⟩ := firstTime_mem c E
  have h0F : c.run 0 ∈ F := by
    rw [show c.run 0 = c.start from rfl, h0]
    exact realPt_mem_closure hA ⟨hA.1.le, hA.2.1.le⟩
  -- local structure of the closed cap off the edge
  have hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F := by
    intro p hpF hpE
    by_cases hpi : p ∈ onSphere A.inside
    · exact ⟨_, isOpen_onSphere _, hpi, fun y hy => subset_closure hy.1⟩
    · have hfr : p ∈ frontier (onSphere A.inside) := by
        rw [(isOpen_onSphere _).frontier_eq]
        exact ⟨hpF, hpi⟩
      rw [frontier_of_valid hA] at hfr
      rcases hfr with hpE' | ⟨x, hx, rfl⟩
      · exact absurd hpE' hpE
      obtain ⟨ε, hε, hεF⟩ := nhd_closure_inside hA hx hpE
      refine ⟨pt '' Metric.ball (x : ℂ) ε,
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
        ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_⟩
      rintro _ ⟨⟨w, hw, rfl⟩, hwh⟩
      exact hεF w hw (N1_1.mem_closure_half hwh)
  set W := ⋃₀ {V : Set Sph | IsOpen V ∧ V ∩ closure half ⊆ F} with hW
  have hWo : IsOpen W := isOpen_sUnion fun V hV => hV.1
  have hWF : W ∩ closure half ⊆ F := by
    rintro y ⟨⟨V, hV, hyV⟩, hyh⟩
    exact hV.2 ⟨hyV, hyh⟩
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, c.run s ∈ closure half := fun s hs => hc ⟨s, hs, rfl⟩
  have hnE : ∀ s ∈ Ico (0 : ℝ) T, c.run s ∉ E := fun s hs hsE =>
    absurd (firstTime_le ⟨hs.1, hs.2.le.trans hT1⟩ hsE) (not_le.2 hs.2)
  set S := c.run '' Ico 0 T with hS
  have hSpre : IsPreconnected S :=
    isPreconnected_Ico.image _ (N17_2Window.continuous_run c).continuousOn
  have hSh : S ⊆ closure half := by
    rintro _ ⟨s, hs, rfl⟩
    exact hrun s ⟨hs.1, hs.2.le.trans hT1⟩
  have hSWF : S ⊆ W ∪ Fᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hsF : c.run s ∈ F
    · obtain ⟨V, hVo, hsV, hVF⟩ := hloc _ hsF (hnE s hs)
      exact Or.inl ⟨V, ⟨hVo, hVF⟩, hsV⟩
    · exact Or.inr hsF
  have hdisj : S ∩ (W ∩ Fᶜ) = ∅ := by
    ext y
    exact ⟨fun ⟨hyS, hyW, hyF⟩ => hyF (hWF ⟨hyW, hSh hyS⟩), fun h => h.elim⟩
  rcases eq_or_lt_of_le hT0 with hT00 | hTpos
  · have : t = 0 := le_antisymm (ht.trans hT00.symm.le) ht0
    rw [this]
    exact h0F
  have hSF : S ⊆ F := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 hSpre) W Fᶜ hWo isClosed_closure.isOpen_compl
      hSWF hdisj with hSW | hSF'
    · exact fun y hy => hWF ⟨hSW hy, hSh hy⟩
    · exact absurd h0F (hSF' ⟨0, ⟨le_rfl, hTpos⟩, rfl⟩)
  rcases eq_or_lt_of_le ht with htT | htT
  · have hcl : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hT0, le_rfl⟩
    have := image_closure_subset_closure_image (N17_2Window.continuous_run c) ⟨T, hcl, rfl⟩
    rw [htT]
    exact (isClosed_closure.closure_subset_iff.2 hSF) this
  · exact hSF ⟨t, ⟨ht0, htT⟩, rfl⟩

theorem through_trace_subset {A : Cap} (hA : A.valid) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    (c.through A.edge.trace).trace ⊆ closure (onSphere A.inside) := by
  refine (trace_through_subset c _).trans ?_
  rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
  exact run_mem_closure hA h0 hc ht0 htT

/-! ### The identity launch -/

/-- The ambient word in its own chart. -/
def idLaunch (w : Word) : Launch := ⟨w, id, fun _ => 0⟩

theorem argOf_zero_one : ArgOf 0 1 := by
  refine ⟨one_ne_zero, ?_⟩
  simp [IGBlueprint.cis]

theorem lift_id (U : Set ℂ) : Lift U (fun z => z) (fun _ => 0) :=
  ⟨continuousOn_const, fun z _ => by simp only [deriv_id'']; exact argOf_zero_one⟩

theorem idLaunch_valid {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) :
    (idLaunch w).valid N := by
  have hsub : N.outer.inside ≤ hWin := inside_le_hWin hN.2.2.1
  refine ⟨hw, rfl, continuousOn_id, injOn_id _, ?_, ?_, ?_, lift_id _, ?_, fun x _ => rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hsub hz, rfl⟩
  · show pole ∉ id '' closure (onSphere N.outer.inside)
    rw [image_id]
    exact hN.2.2.1.2.2.2.2.2.2.2
  · exact differentiableOn_id
  · intro x _ y _ hxy
    exact hxy

theorem idLaunch_matches (N : Nest) (q : ℝ) (w : Word) :
    (idLaunch w).matchesOn N q (idLaunch w) :=
  fun _ _ => ⟨Iff.rfl, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => rfl⟩

/-- Pulling back by the identity, with no added function, is restriction. -/
theorem pullAdd_id {V : Window} (hV : V ≤ hWin) (g : ℂ → ℝ) (hg : ∀ z, g z = 0) (h : HField) :
    pullAdd V (fun z => z) g h = restrictField V h := by
  have hcoe : ∀ φ : Test V, ∀ z, asTest hWin φ z = φ z := fun φ => by
    have hex : ∃ ψ : Test hWin, ∀ z, ψ z = φ z :=
      ⟨incl V hWin φ, fun z => by simp [incl, TestFunction.monoCLM_apply, hV]⟩
    exact Classical.epsilon_spec hex
  have hint : ∀ φ : Test V, ∫ z, g z * φ z = 0 := fun φ => by simp [hg]
  have hP : PullAdd (fun z => z) g h (restrictField V h) := by
    intro φ
    refine ⟨asTest hWin φ, ?_, fun z _ => ?_, ?_⟩
    · rw [image_id']
      have : tsupport (asTest hWin φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
        congr 1
        funext z
        exact hcoe φ z
      rw [this]
      exact φ.tsupport_subset
    · simp only [deriv_id'', norm_one, one_pow, mul_one]
      exact hcoe φ z
    · rw [restrictField_apply hV, hint, add_zero]
  have huniq : ∀ k : Fld V, PullAdd (fun z => z) g h k → k = restrictField V h := by
    intro k hk
    refine N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ, hψs, hψ, hkφ⟩ := hk φ
    rw [image_id'] at hψs
    have hψe : ψ = asTest hWin φ := by
      ext z
      rw [hcoe]
      by_cases hz : z ∈ points V
      · have := hψ z hz
        simp only [deriv_id'', norm_one, one_pow, mul_one] at this
        exact this
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (hψs h')),
          image_eq_zero_of_notMem_tsupport (fun h' => hz (φ.tsupport_subset h'))]
    rw [hkφ, hint, add_zero, hψe, restrictField_apply hV]
  exact huniq _ (Classical.epsilon_spec (p := PullAdd (fun z => z) g h) ⟨_, hP⟩)

theorem localField_id {N : Nest} (hN : N.valid) (q : ℝ) (w : Word) (h : HField) :
    (idLaunch w).localField N q h = restrictField N.middle.inside h := by
  show pullAdd N.middle.inside (fun z => z) (fun _ => -chi q * 0) h = _
  exact pullAdd_id (inside_le_hWin hN.2.1) _ (fun _ => by simp) h

theorem segment_id {N : Nest} (hN : N.valid) (w : Word) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    (idLaunch w).segment N c = c.through N.inner.edge.trace := by
  show (c.through (id '' N.inner.edge.trace)).map
    (InverseOn id (closure (onSphere N.outer.inside))) = _
  rw [image_id]
  have htr : (c.through N.inner.edge.trace).trace ⊆ closure (onSphere N.outer.inside) :=
    (through_trace_subset hN.1 h0 hc).trans
      (closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1))
  have hEq : EqOn (InverseOn id (closure (onSphere N.outer.inside))) id
      (closure (onSphere N.outer.inside)) := fun y hy => by
    have hex : ∃ x, x ∈ closure (onSphere N.outer.inside) ∧ id x = y := ⟨y, hy, rfl⟩
    exact (Classical.epsilon_spec hex).2
  rw [N17_2Chart.map_congr htr hEq]
  exact N1_2.map_eq_self (N4_3Rep.hasRep _) fun _ _ => rfl

end IGBlueprint.Lib.N37_3
