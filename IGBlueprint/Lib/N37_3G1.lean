import IGBlueprint.Inherited
import IGBlueprint.S02Field
import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N25_2CM
import IGBlueprint.Lib.N1_1Curve
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-!
# Node 37.3, G1: the local part of clause one

Clause one of 37.3 asks for a graph `G` of the Gaussian law of mean `u` with four properties. The
last one is local: for every valid nest whose outer base lies in `I`, the law of the edge of `G`
with the restricted field is equivalent to the reference law, and the reference law recovers the
cut path from the restricted field. This file proves that property from the agreement of `G`
with an opening graph (`graph_of`). So clause one reduces to `Core` below: a measurable `G` with
the trace a.e., the kernel at record stops, and on each nest the edge equal a.e. to an opening
graph of the IG I law.

* The opening graph exists (`exists_atOpening`). Apply node 4.1 to the identity launch: its local
  field is the restriction (`pullAdd_id`), and its segment is the cut path
  (`segment_id`, from the cap lemma `through_trace_subset`).
* The restricted laws of the fields are equivalent (`field_equivalent`). This is the corridor
  comparison of node 4.1 with the identity chart; the odd reflection of `u − u₀` across `I` gives
  the matching at the contacts.
* The field of the IG I coupling has law `w.field k` (`paired_snd`), from node 2.3.
-/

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

/-! ### The adjacent word is ready -/

theorem sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) (i₀ : Fin n) : ∑ i, f i = f i₀ := by
  subst hn
  rw [Fin.sum_univ_one]
  exact congrArg f (Subsingleton.elim _ _)

theorem adjacent_ready {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).ready := by
  have hL : ∀ i, (Word.adjacent l r).xL i = 0 := by
    rintro ⟨i, hi⟩
    have : i = 0 := by simp [Word.adjacent] at hi; omega
    subst this
    rfl
  have hR : ∀ i, (Word.adjacent l r).xR i = 0 := by
    rintro ⟨i, hi⟩
    have : i = 0 := by simp [Word.adjacent] at hi; omega
    subst this
    rfl
  refine ⟨⟨fun i j _ => by rw [hL, hL], fun i => (hL i).le, fun i j _ => by rw [hR, hR],
    fun i => (hR i).ge⟩, ?_⟩
  rintro (h | h)
  · rw [Finset.sum_filter, sum_fin_one (n := (Word.adjacent l r).left.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (hL _)] at h
    exact absurd h (not_le.2 hl)
  · rw [Finset.sum_filter, sum_fin_one (n := (Word.adjacent l r).right.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (hR _)] at h
    exact absurd h (not_le.2 hr)

theorem word_ready {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) : d.word.ready :=
  adjacent_ready hd.2.2.2.2.1 hd.2.2.2.2.2.1

/-! ### The IG I coupling (node 2.3) -/

theorem coupled_spec {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsCoupledLaw k w (coupled k w) :=
  Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists

theorem mean_spec (k : ℝ) (w : Word) :
    InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k)
    w.marks) ⟨u, hu⟩

theorem locInt_mean (k : ℝ) (w : Word) : LocallyIntegrableOn (w.mean k) (points hWin) := by
  have h := (mean_spec k w).1
  exact ContinuousOn.locallyIntegrableOn (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem hWin_adm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl

/-- The law of a Gaussian field with a locally integrable mean is `gffLaw`. -/
theorem map_eq_gffLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hG : GFF P h m) :
    P.map h = gffLaw hWin m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hWin_adm hm)
  have e1 := N25_2.map_eq_gffLaw_zero hWin_adm hZ
  have e2 := N25_2.map_eq_gffLaw_zero hWin_adm hZ'
  have hs := N25_2.measurable_sub_fld (W := hWin) (regular hWin m)
  have ha := N25_2.measurable_add_fld (W := hWin) (regular hWin m)
  have e3 : P.map (fun ω => h ω - regular hWin m) =
      (gffLaw hWin m).map (fun T => T - regular hWin m) := by
    rw [e1, ← e2]
    rfl
  calc P.map h = (P.map (fun ω => h ω - regular hWin m)).map (fun T => T + regular hWin m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular hWin m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw hWin m).map (fun T => T - regular hWin m)).map
          (fun T => T + regular hWin m) := by rw [e3]
    _ = gffLaw hWin m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular hWin m) ∘ fun T => T - regular hWin m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem coupled_snd {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.snd = w.field k := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, ⟨-, hhm, hgff, -⟩, -⟩, -⟩, -, hlaw⟩ := coupled_spec hk hw
  have hG : GFF e.law h (w.mean k) := ⟨hP, hhm, hgff _ (mean_spec k w)⟩
  rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)]
  exact map_eq_gffLaw (locInt_mean k w) hG

open PathMeasurable in
/-- Stages whose path is the measurable path, starts at `0` and stays in the closed half-plane. -/
def Good2 : Set (Stage × HField) :=
  {a | a.1 ∈ good ∧ (Curve.ofRaw (raw a.1)).start = pt 0 ∧
    (Curve.ofRaw (raw a.1)).trace ⊆ closure half}

open PathMeasurable in
theorem measurableSet_Good2 : MeasurableSet Good2 := by
  have hm : Measurable fun a : Stage × HField => Curve.ofRaw (raw a.1) :=
    measurable_path'.comp measurable_fst
  refine (measurableSet_good.preimage measurable_fst).inter
    ((hm (N4_3Start.measurableSet_start (pt 0))).inter ?_)
  exact hm (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

theorem im_nonneg {a : Stage} (h : a.generated) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact h.2.1 t ht
  · push_neg at ht
    rw [h.2.2.1 t ht.le]
    exact h.2.1 _ ENNReal.coe_toNNReal_le_self

open PathMeasurable in
theorem good2_of_generated {a : Stage} (h : a.generated) (g : HField) : (a, g) ∈ Good2 := by
  have hg := good_of_generated h
  refine ⟨hg, ?_, ?_⟩
  · rw [← path_eq_raw hg, N4_3Start.path_start h]
    rfl
  · rw [trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [raw_apply, if_pos hg]
    unfold Stage.fromTime
    split_ifs with hu
    · exact pt_mem_closure_half (im_nonneg h _)
    · unfold Stage.endPoint
      split_ifs with hl
      · exact N17_2Chart.pole_mem
      · exact pt_mem_closure_half (im_nonneg h _)

theorem ae_good2 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂coupled k w, a ∈ Good2 := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hXh, hlaw⟩ := coupled_spec hk hw
  rw [← hlaw]
  refine (ae_map_iff hXh measurableSet_Good2).2 ?_
  filter_upwards [hae] with ω hω
  exact good2_of_generated hω.2 (h ω)

open PathMeasurable in
theorem aemeasurable_pathPair {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
  refine ⟨fun a => (Curve.ofRaw (raw a.1), a.2),
    (measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
  filter_upwards [ae_good2 hk hw] with a ha
  rw [path_eq_raw ha.1]

theorem paired_snd {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.snd = w.field k := by
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (aemeasurable_pathPair hk hw)]
  exact coupled_snd hk hw

theorem ae_paired_geom {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂paired k w, x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := by
  have hS : MeasurableSet {x : Curve × HField | x.1.start = pt 0 ∧ x.1.trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst)
  unfold paired
  refine (ae_map_iff (aemeasurable_pathPair hk hw) hS).2 ?_
  filter_upwards [ae_good2 hk hw] with a ha
  show a.1.path.start = pt 0 ∧ a.1.path.trace ⊆ closure half
  rw [PathMeasurable.path_eq_raw ha.1]
  exact ha.2

/-! ### The opening graph (node 4.1 for the identity launch) -/

theorem exists_atOpening {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {N : Nest}
    (hN : N.valid) : ∃ G, atOpening N k w G := by
  obtain ⟨G, hGm, hA, -⟩ := ((n4_1 k hk).1 N (idLaunch w) (idLaunch w) hN
    (idLaunch_valid hN hw) (idLaunch_valid hN hw) (idLaunch_matches N k w)).2
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hA.1, ae_paired_geom hk hw.1] with x hx hg
  rw [← localField_id hN k w, hx]
  exact segment_id hN w hg.1 hg.2

/-- **The reference law recovers the cut path from the restricted field.** -/
theorem reference_recovers (d : RootData) {N : Nest} (hN : N.valid) {f}
    (hf : atOpening N d.k d.word f) : Recovers (d.reference N) Prod.snd Prod.fst := by
  refine ⟨measurable_snd.aemeasurable, f, hf.1, ?_⟩
  have hmeas : AEMeasurable (fun x : Curve × HField =>
      (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
    (MC d.k d.word N hN).prodMk ((measurable_restrict_middle hN).comp measurable_snd).aemeasurable
  unfold RootData.reference
  exact (ae_map_iff (p := fun y : Curve × Fld N.middle.inside => f y.2 = y.1) hmeas
    (measurableSet_eq_fun (hf.1.comp measurable_snd) measurable_fst)).2 hf.2

/-! ### The restricted fields (node 4.1, corridor comparison) -/

theorem mem_closure_points {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat) :
    (x : ℂ) ∈ closure (points A.inside) := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  rw [hind.closure_eq_preimage_closure_image]
  exact realPt_mem_closure hA hx

theorem flat_of_contact {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : (x : ℂ) ∈ closure (points N.middle.inside)) : x ∈ N.outer.flat := by
  have h1 : realPt x ∈ closure (onSphere N.middle.inside) :=
    map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hx (mapsTo_image _ _)
  have h2 : realPt x ∈ closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 h1
  rw [closure_eq_self_union_frontier, frontier_of_valid hN.2.2.1] at h2
  rcases h2 with h | h | ⟨y, hy, hyx⟩
  · exact absurd h (not_mem_onSphere_real (inside_le_hWin hN.2.2.1) x)
  · exact absurd h (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 h1)
  · have : (y : ℂ) = x := OnePoint.coe_injective hyx
    rw [← Complex.ofReal_inj.1 this]
    exact hy

theorem isConnected_points {A : Cap} (hA : A.valid) : IsConnected (points A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hc : IsConnected (onSphere A.inside) := by
    rw [hU]
    exact isConnected_connectedComponentIn_iff.2 hz₀
  obtain ⟨_, z, hz, -⟩ := hc.1
  exact ⟨⟨z, hz⟩, hind.isPreconnected_image.1 hc.2⟩

theorem isCompact_closure_points {A : Cap} (hA : A.valid) :
    IsCompact (closure (points A.inside)) := by
  have hp : pole ∉ closure (onSphere A.inside) := hA.2.2.2.2.2.2.2
  have hn : (closure (onSphere A.inside))ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
    isClosed_closure.isOpen_compl.mem_nhds hp
  obtain ⟨s, ⟨hsc, hsk⟩, hss⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hn
  have hsub : points A.inside ⊆ s := by
    intro z hz
    by_contra hzs
    exact hss (Or.inl ⟨z, hzs, rfl⟩) (subset_closure ⟨z, hz, rfl⟩)
  exact hsk.of_isClosed_subset isClosed_closure (hsc.closure_subset_iff.2 hsub)

/-- The odd reflection of `u − u₀` across `I` matches `u` with `u₀` at the real points of `I`. -/
theorem tendsto_of_reflects {I : Set ℝ} {g : ℂ → ℝ} (hg : reflectsOn I g) {x : ℝ} (hx : x ∈ I) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r), Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, v, hv, hvg, hodd⟩ := hg x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  set s : ℂ := ((t - x : ℝ) : ℂ) with hs
  have hsb : s ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hs, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hst : star s = s := by simp [hs]
  have hv0 : v s = 0 := by
    have := hodd s hsb
    rw [hst] at this
    linarith
  have hcont : ContinuousAt v s :=
    (hv s hsb).1.continuousAt
  have hts : (t : ℂ) - x = s := by rw [hs, Complex.ofReal_sub]
  have hsh : Tendsto (fun z : ℂ => z - x) (𝓝[H] (t : ℂ)) (𝓝 s) := by
    rw [← hts]
    exact ((continuous_id.sub continuous_const).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℂ => v (z - x)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    rw [← hv0]
    exact hcont.tendsto.comp hsh
  refine hlim.congr' ?_
  have hb : ∀ᶠ z : ℂ in 𝓝[H] (t : ℂ), z - (x : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    hsh (Metric.isOpen_ball.mem_nhds hsb)
  filter_upwards [hb, self_mem_nhdsWithin] with z hzb hzH
  have hzim : 0 < z.im := hzH
  have hmem : z - x ∈ halfDisk r := ⟨by
    show 0 < (z - (x : ℂ)).im
    simp [hzim], hzb⟩
  rw [hvg hmem]
  simp

/-- The identity corridor on the middle cap of a nest. -/
def idCorridor (N : Nest) : Corridor :=
  ⟨hWin, N.middle.inside, N.middle.l / 2, N.middle.r / 2, fun z => z, fun _ => 0⟩

theorem idCorridor_fits {N : Nest} (hN : N.valid) : (idCorridor N).fits hWin := by
  have hM := hN.2.1
  have hl : N.middle.l < 0 := hM.1
  have hr : 0 < N.middle.r := hM.2.1
  have hIcc : Icc N.middle.l N.middle.r ⊆ (idCorridor N).contacts :=
    fun x hx => mem_closure_points hM hx
  have hint : Ioo N.middle.l N.middle.r ⊆ interior (idCorridor N).contacts :=
    isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hIcc)
  have hHc : IsConnected QuantumZipper.H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩
  have hx : N.middle.l / 2 ∈ Ioo N.middle.l N.middle.r := ⟨by linarith, by linarith⟩
  have hy : N.middle.r / 2 ∈ Ioo N.middle.l N.middle.r := ⟨by linarith, by linarith⟩
  refine ⟨⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, hWin_adm⟩, ⟨hWin.2, hHc⟩,
    subset_rfl, ⟨N.middle.inside.2, isConnected_points hM⟩, isCompact_closure_points hM,
    inter_subset_right, inside_le_hWin hM, ?_, hint hx, hint hy, differentiableOn_id,
    injOn_id _, fun z hz => hz, lift_id _,
    fun x _ => ⟨1, one_pos, inter_subset_right, fun t _ K hK hKc => ?_⟩⟩
  · show N.middle.l / 2 ≠ N.middle.r / 2
    intro h
    linarith
  · have htK : (t : ℂ) ∉ K := fun h => by
      have h' : (0 : ℝ) < (t : ℂ).im := hK h
      simp at h'
    exact mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds htK)

/-- **The restricted Gaussian laws are equivalent** (node 4.1, corridor comparison). -/
theorem field_equivalent {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {N : Nest} (hN : N.valid)
    (hI : N.outer.flat ⊆ d.I) :
    Equivalent ((gffLaw hWin u).map (restrictField N.middle.inside))
      ((d.word.field d.k).map (restrictField N.middle.inside)) := by
  have hk : 0 < d.k := hd.1.1
  have hmatch : (idCorridor N).matched d.k d.word u := by
    intro x hx
    obtain ⟨r, hr, hlim⟩ := tendsto_of_reflects hd.2.2.2.2.2.2.2 (hI (flat_of_contact hN hx))
    refine ⟨r, hr, fun t ht => ?_⟩
    refine (hlim t ht).congr fun z => ?_
    simp [idCorridor]
  have hcmp := (n4_1 d.k hk).2 (idCorridor N) hWin d.word u (idCorridor_fits hN)
    (word_ready hd).1 hd.2.2.2.2.2.2.1 hmatch
  have e : coordField (idCorridor N).obs (idCorridor N).f (idCorridor N).a (chi d.k) =
      restrictField (U := hWin) N.middle.inside := by
    funext h
    show pullAdd N.middle.inside (fun z => z) (fun _ => -chi d.k * 0) h = _
    exact pullAdd_id (inside_le_hWin hN.2.1) _ (fun _ => by simp) h
  unfold Corridor.comparison at hcmp
  rw [e] at hcmp
  exact hcmp

/-! ### Clause one from the core -/

/-- **The local property of clause one** from the agreement with an opening graph. -/
theorem local_of {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {G : HField → Stage} {N : Nest}
    (hN : N.valid) (hI : N.outer.flat ⊆ d.I) {f : Fld N.middle.inside → Curve}
    (hf : atOpening N d.k d.word f)
    (hcons : ∀ᵐ h ∂gffLaw hWin u, d.edge (G h) N.inner = f (restrictField N.middle.inside h)) :
    Equivalent (d.localLaw u G N) (d.reference N) ∧
      Recovers (d.reference N) Prod.snd Prod.fst := by
  refine ⟨?_, reference_recovers d hN hf⟩
  have hR := measurable_restrict_middle hN
  have hF : Measurable fun φ : Fld N.middle.inside => (f φ, φ) := hf.1.prodMk measurable_id
  have e1 : d.localLaw u G N =
      ((gffLaw hWin u).map (restrictField N.middle.inside)).map fun φ => (f φ, φ) := by
    unfold RootData.localLaw
    rw [Measure.map_map hF hR]
    refine Measure.map_congr ?_
    filter_upwards [hcons] with h hh
    simp only [Function.comp_apply, hh]
  have e2 : d.reference N =
      ((d.word.field d.k).map (restrictField N.middle.inside)).map fun φ => (f φ, φ) := by
    unfold RootData.reference
    rw [← paired_snd hd.1.1 (word_ready hd).1, Measure.map_map hR measurable_snd,
      Measure.map_map hF (hR.comp measurable_snd)]
    refine Measure.map_congr ?_
    filter_upwards [hf.2] with x hx
    simp only [Function.comp_apply, hx]
  rw [e1, e2]
  exact N25_2.equivalent_map hF (field_equivalent hd hN hI)

/-- The remaining construction of clause one: a measurable graph with the trace a.e., the
kernel at record stops, and on every nest the edge equal a.e. to an opening graph. -/
def Core (d : RootData) (u : ℂ → ℝ) : Prop :=
  ∃ G : HField → Stage, Measurable G ∧ (∀ᵐ h ∂gffLaw hWin u, d.trace (G h)) ∧ d.kernel u G ∧
    ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
      ∀ᵐ h ∂gffLaw hWin u, d.edge (G h) N.inner = f (restrictField N.middle.inside h)

/-- **Clause one of 37.3 from the core.** -/
theorem G1_of_core {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) (hC : Core d u) :
    d.graph u (d.version u) := by
  obtain ⟨G, hGm, htr, hker, hcons⟩ := hC
  have hG : d.graph u G := ⟨hGm, htr, hker, fun N hN hI => by
    obtain ⟨f, hf, hfc⟩ := hcons N hN hI
    exact local_of hd hN hI hf hfc⟩
  exact Classical.epsilon_spec (p := d.graph u) ⟨G, hG⟩

end IGBlueprint.Lib.N37_3
