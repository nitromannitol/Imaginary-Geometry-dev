import IGBlueprint.Lib.N16_1FinBank
import InteractingSLE.Spec.ZhanGT4.RealTip
import InteractingSLE.Spec.Sec7.Lemma71BStop
import InteractingSLE.Spec.Restart.RetAux79Zone
import IGBlueprint.Lib.StrongMarkovWord
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N10_7Weights
import IGBlueprint.Lib.N10_7Cover
import InteractingSLE.Spec.Restart.FCAux79MeanFlow
import InteractingSLE.Spec.Sec5.CrossRestartKernelObst
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 11.4: the boundary of the domain after a cut, in the chart of the rest

For a stage `c` cut at time `t`, with segment `y`, chart `ψ = segChart y` and word `c.reword w t`:
a real point `v` of a side is sent either to the trace of `y`, or to a real point `y₀` of the same
side, and then the reading of the new word at `v` is the reading of the old word at `y₀`. A mark of
the new word, other than `0`, is sent to the trace of `y` or to a mark of the old word. No
assumption on the weights: the path may touch the boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4GateGeom

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv fwdHull)

/-! ### One side of the driver -/

/-- Below a live point the right images are the images below its image. -/
theorem rightImg_le_iff {V : ℝ → ℝ} (hV : Continuous V) {t x₀ x' : ℝ} (ht : 0 ≤ t)
    (hx₀ : Alive V x₀ t) : rightImg V x' t ≤ gImg V x₀ t ↔ x' ≤ x₀ := by
  constructor
  · intro h
    by_contra hn
    have hn := not_le.1 hn
    have hx' : Alive V x' t := hx₀.of_le hV hn.le ht
    rw [rightImg_eq_gImg hV ht hx'] at h
    have h2 := (cflow_lt_and_sub_le hV hx₀ hn ht ⟨ht, le_rfl⟩).1
    unfold gImg at h
    linarith
  · intro h
    exact (rightImg_mono_index hV ht h).trans (rightImg_eq_gImg hV ht hx₀).le

/-- A right image equal to the image of a live point with live points below it is its right image. -/
theorem eq_of_rightImg_eq {V : ℝ → ℝ} (hV : Continuous V) {t x₀ x' δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hal : ∀ x ∈ Ioc (x₀ - δ) x₀, Alive V x t) (h : rightImg V x' t = gImg V x₀ t) : x' = x₀ := by
  have hx₀ : Alive V x₀ t := hal x₀ ⟨by linarith, le_rfl⟩
  refine le_antisymm ((rightImg_le_iff hV ht hx₀).1 h.le) ?_
  by_contra hn
  have hn := not_le.1 hn
  set z := max (x₀ - δ / 2) ((x' + x₀) / 2) with hz
  have hz1 : z < x₀ := max_lt (by linarith) (by linarith)
  have hz2 : x' < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hzal : Alive V z t := hal z ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hz1.le⟩
  have h1 : rightImg V x' t ≤ gImg V z t := rightImg_le_gImg hV ht hz2 hzal
  have h2 := (cflow_lt_and_sub_le hV hzal hz1 ht ⟨ht, le_rfl⟩).1
  unfold gImg at h1 h
  linarith

/-- The image of a positive live point is to the right of the driver. -/
theorem le_gImg_of_pos {V : ℝ → ℝ} (hV : Continuous V) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x)
    (hal : Alive V x t) : V t ≤ gImg V x t :=
  (le_rightImg hV 0 ht).trans (rightImg_le_gImg hV ht hx hal)

/-! ### The coordinate of a real boundary value -/

variable {c : Stage} {t : ℝ≥0}

/-- A boundary value with a forward solution is the boundary value of its coordinate. -/
theorem sol_end (hc : c ∈ GoodSt) {v y₀ : ℝ} (he : bext c t v = y₀) {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol c.toDrive.realDriver (y₀ : ℂ) t u) : u t = v := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht := NNReal.coe_nonneg t
  have hη := good_trace hc
  set W := c.toDrive.realDriver with hWd
  set F := extendFrom QuantumZipper.H (fwdMapInv W t) with hF
  have hFc : ContinuousOn F Hbar := (hη.hasBdryLimits hW hW0 ht).continuousOn
  have hv : (v : ℂ) ∈ Hbar := by simp [Hbar]
  have h1 : Tendsto (fun y : ℝ => (v : ℂ) + Complex.I * y) (𝓝[>] 0) (𝓝[Hbar] (v : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
    · have hc' : Continuous (fun y : ℝ => (v : ℂ) + Complex.I * y) := by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    · have : (0 : ℝ) < y := hy
      show 0 ≤ ((v : ℂ) + Complex.I * y).im
      simpa using this.le
  have hH : ∀ y : ℝ, 0 < y → (v : ℂ) + Complex.I * y ∈ QuantumZipper.H := fun y hy => by
    show 0 < ((v : ℂ) + Complex.I * y).im
    simpa using hy
  have he' : F v = (y₀ : ℂ) := he
  have h2 : Tendsto (fun y : ℝ => F ((v : ℂ) + Complex.I * y)) (𝓝[>] 0)
      (𝓝[QuantumZipper.H] (y₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
    · rw [← he']
      exact (hFc _ hv).tendsto.comp h1
    · rw [hF, ZhanGT4.extendFrom_eq_fwdMapInv hW hW0 ht (hH y hy)]
      exact QuantumZipper.RS.fwdMapInv_mem_H hW hW0 ht (hH y hy)
  have h3 := (InteractingSLE.tendsto_fwdMap_of_isForwardSol hW ht hu).comp h2
  have h4 : Tendsto (fun y : ℝ => (v : ℂ) + Complex.I * y) (𝓝[>] 0) (𝓝 (v : ℂ)) :=
    h1.mono_right nhdsWithin_le_nhds
  have h5 : Tendsto (fun y : ℝ => (v : ℂ) + Complex.I * y) (𝓝[>] 0) (𝓝 (u t)) := by
    refine h3.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    show QuantumZipper.fwdMap W t (F ((v : ℂ) + Complex.I * y)) = (v : ℂ) + Complex.I * y
    rw [hF, ZhanGT4.extendFrom_eq_fwdMapInv hW hW0 ht (hH y hy),
      QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht (hH y hy)]
  exact tendsto_nhds_unique h5 h4

/-- A preconnected part of the complement of the segment which meets the closure of the remaining
domain lies in it. -/
theorem sub_comp {X U B : Set Sph} (hU : IsComp X U) (hB : IsPreconnected B) (hBX : B ⊆ X)
    (hne : (B ∩ U).Nonempty) : B ⊆ U := by
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨q, hqB, hqU⟩ := hne
  rw [connectedComponentIn_eq hqU]
  exact hB.subset_connectedComponentIn hqB hBX

/-- The half disc above a point of the plane, on the sphere. -/
theorem halfDisc_pre (z : ℂ) (δ : ℝ) :
    IsPreconnected (pt '' (Metric.ball z δ ∩ QuantumZipper.H)) :=
  ((convex_ball z δ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn

/-- **The boundary value of the chart of the rest, off the segment.** It is a real point off the
hull, and `v` is its coordinate. -/
theorem bank_data (hc : c ∈ GoodSt) (ht : 0 < t) (v : ℝ)
    (hv : segChart (c.segment t) (realPt v) ∉ (c.segment t).trace) :
    ∃ y₀ : ℝ, y₀ ≠ 0 ∧ segChart (c.segment t) (realPt v) = realPt y₀ ∧
      (∃ δ > 0, ∀ x : ℝ, |x - y₀| < δ → (x : ℂ) ∉ closure (fwdHull c.toDrive.realDriver t)) ∧
      bext c t v = y₀ := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have htc : (t : ℝ≥0∞) < c.life := by
    rw [hc.2.1]
    exact ENNReal.coe_lt_top
  obtain ⟨hcont, hmaps, -, h0⟩ :=
    IGBlueprint.Lib.N4_6PostPhys.zipChart_geom hc.1 hc.2.2.1.1 hc.2.2.2 ht htc
  have hsm : realPt v ∈ closure half := IGBlueprint.Lib.N9_8.realPt_mem_closure_half v
  have hseg : EqOn (segChart (c.segment t)) (c.zipChart t) (closure half) := segChart_spec hc ht
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  set p := segChart (c.segment t) (realPt v) with hp
  have hpz : p = c.zipChart t (realPt v) := hseg hsm
  have hpe : p = pt (bext c t v) := seg_real hc ht v
  have hUim : segChart (c.segment t) '' half = U := hch.1.1.2.2.1.image_eq
  -- the value is a limit of the remaining domain
  have hpU : p ∈ closure U := by
    have h1 : p ∈ closure (segChart (c.segment t) '' half) :=
      ContinuousWithinAt.mem_closure_image ((hch.1.2 _ hsm).mono subset_closure) hsm
    rwa [hUim] at h1
  have hclosed : IsClosed (c.segment t).trace := (IGBlueprint.Lib.N4_1.isCompact_trace _).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hclosed.isOpen_compl.preimage OnePoint.continuous_coe) (bext c t v)
    (show pt (bext c t v) ∉ (c.segment t).trace from hpe ▸ hv)
  have hsubU : pt '' (Metric.ball (bext c t v) δ ∩ QuantumZipper.H) ⊆ U := by
    refine sub_comp hU (halfDisc_pre _ _) ?_ ?_
    · rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
      exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
    · have hN : IsOpen (pt '' Metric.ball (bext c t v) δ) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      obtain ⟨q, hqN, hqU⟩ := mem_closure_iff.1 hpU _ hN
        (hpe ▸ ⟨_, Metric.mem_ball_self hδ, rfl⟩)
      obtain ⟨z, hzb, rfl⟩ := hqN
      have hzhalf : pt z ∈ half := by
        obtain ⟨z₀, -, e⟩ := hU
        rw [e] at hqU
        exact (connectedComponentIn_subset _ _ hqU).1
      obtain ⟨z', hz'H, e⟩ := hzhalf
      have hzz : z' = z := pt_injective e
      exact ⟨pt z, ⟨z, ⟨hzb, hzz ▸ hz'H⟩, rfl⟩, hqU⟩
  -- it is not an interior point
  have hpim : (bext c t v).im = 0 := by
    have him : 0 ≤ (bext c t v).im := by
      have h1 : p ∈ closure half := by rw [hpz]; exact hmaps hsm
      rw [hpe] at h1
      have h2 : bext c t v ∈ closure QuantumZipper.H := by
        have e : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
        have h3 : closure half ∩ range (pt : ℂ → Sph) ⊆ pt '' closure QuantumZipper.H := by
          rintro q ⟨hq, z, rfl⟩
          refine ⟨z, ?_, rfl⟩
          have hind : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
          rw [hind.closure_eq_preimage_closure_image]
          exact hq
        obtain ⟨z, hz, e'⟩ := h3 ⟨h1, _, rfl⟩
        rwa [pt_injective e'] at hz
      change bext c t v ∈ closure {z : ℂ | 0 < z.im} at h2
      rw [Complex.closure_setOf_lt_im 0] at h2
      exact h2
    refine le_antisymm (not_lt.1 fun hpos => ?_) him
    have hin : p ∈ U := by
      rw [hpe]
      exact hsubU ⟨_, ⟨Metric.mem_ball_self hδ, hpos⟩, rfl⟩
    rw [← hUim] at hin
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, e⟩ := hin
    have hz₀c : pt z₀ ∈ closure half := subset_closure ⟨z₀, hz₀, rfl⟩
    have hnh : realPt v ∉ half := by
      rintro ⟨z, hz, ez⟩
      have : z = (v : ℂ) := pt_injective ez
      rw [this] at hz
      have h9 : 0 < (v : ℂ).im := hz
      simp at h9
    refine zipChart_ne hc ht hsm hnh hz₀ ?_
    rw [← hpz, ← hseg hz₀c]
    exact e.symm
  set y₀ := (bext c t v).re with hy₀
  have hre : bext c t v = (y₀ : ℂ) := Complex.ext (by simp [hy₀]) (by simp [hpim])
  have hpy : p = realPt y₀ := by rw [hpe, hre]; rfl
  refine ⟨y₀, ?_, hpy, ⟨δ, hδ, fun x hx => ?_⟩, hre⟩
  · intro h
    apply hv
    rw [hpy, h]
    rw [IGBlueprint.Lib.N4_6PrefixGeom.trace_segment_generated hc.1 t]
    refine ⟨c.η 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, ?_⟩
    rw [hc.1.1.1]
    rfl
  · have hdis : Disjoint (Metric.ball (bext c t v) δ) (fwdHull c.toDrive.realDriver t) := by
      rw [disjoint_left]
      intro z hzb hzh
      have hzH : z ∈ QuantumZipper.H := hzh.1
      have hin : pt z ∈ U := hsubU ⟨z, ⟨hzb, hzH⟩, rfl⟩
      rw [← hUim] at hin
      obtain ⟨_, ⟨z₀, hz₀, rfl⟩, e⟩ := hin
      have hz₀c : pt z₀ ∈ closure half := subset_closure ⟨z₀, hz₀, rfl⟩
      rw [hseg hz₀c, (zipChart_spec hc ht).2 z₀ hz₀] at e
      have e' : fwdMapInv c.toDrive.realDriver t z₀ = z := pt_injective e
      have := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 (NNReal.coe_nonneg t) hz₀
      rw [e'] at this
      exact this.2 hzh
    have hxb : (x : ℂ) ∈ Metric.ball (bext c t v) δ := by
      rw [hre, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      exact hx
    intro hcl
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ Metric.isOpen_ball hxb
    exact disjoint_left.1 hdis hz1 hz2

/-- **The two sides of a boundary value off the segment.** -/
theorem bank_side (hc : c ∈ GoodSt) (ht : 0 < t) (v : ℝ)
    (hv : segChart (c.segment t) (realPt v) ∉ (c.segment t).trace) :
    ∃ y₀ : ℝ, segChart (c.segment t) (realPt v) = realPt y₀ ∧
      ((0 < y₀ ∧ 0 ≤ v ∧ (∃ δ > 0, ∀ x ∈ Ioc (y₀ - δ) y₀, Alive c.toDrive.realDriver x t) ∧
          v = gImg c.toDrive.realDriver y₀ t - c.toDrive.realDriver t) ∨
        (y₀ < 0 ∧ v ≤ 0 ∧ (∃ δ > 0, ∀ x ∈ Ioc (-y₀ - δ) (-y₀),
            Alive (fun s => -c.toDrive.realDriver s) x t) ∧
          v = -gImg (fun s => -c.toDrive.realDriver s) (-y₀) t - c.toDrive.realDriver t)) := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht0 := NNReal.coe_nonneg t
  obtain ⟨y₀, hy0, hp, ⟨δ, hδ, hoff⟩, he⟩ := bank_data hc ht v hv
  have sol : ∀ x : ℝ, |x - y₀| < δ → x ≠ 0 →
      ∃ u, QuantumZipper.IsForwardSol c.toDrive.realDriver (x : ℂ) t u := fun x hx hx0 =>
    Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht0 (hoff x hx) hx0
  obtain ⟨u, hu⟩ := sol y₀ (by simpa using hδ) hy0
  have hut := sol_end hc he hu
  refine ⟨y₀, hp, ?_⟩
  rcases Restart.RetAux79.isForwardSol_real_cases hW hW0 ht0 hu with ⟨h0, hal, h⟩ | ⟨h0, hal, h⟩
  · have hvg : v = gImg c.toDrive.realDriver y₀ t - c.toDrive.realDriver t := by
      rw [hut] at h
      exact Complex.ofReal_injective h
    refine Or.inl ⟨h0, ?_, ⟨min δ y₀, lt_min hδ h0, fun x hx => ?_⟩, hvg⟩
    · have := le_gImg_of_pos hW ht0 h0 hal
      linarith
    · have h1 : y₀ - δ < x := by linarith [hx.1, min_le_left δ y₀]
      have h2 : 0 < x := by linarith [hx.1, min_le_right δ y₀]
      have hxd : |x - y₀| < δ := by
        rw [abs_lt]
        constructor <;> linarith [hx.2]
      obtain ⟨u', hu'⟩ := sol x hxd h2.ne'
      rcases Restart.RetAux79.isForwardSol_real_cases hW hW0 ht0 hu' with ⟨-, ha', -⟩ | ⟨h3, -, -⟩
      · exact ha'
      · exact absurd h2 h3.le.not_gt
  · have hvg : v = -gImg (fun s => -c.toDrive.realDriver s) (-y₀) t - c.toDrive.realDriver t := by
      rw [hut] at h
      exact Complex.ofReal_injective h
    have hn0 : 0 < -y₀ := neg_pos.2 h0
    refine Or.inr ⟨h0, ?_, ⟨min δ (-y₀), lt_min hδ hn0, fun x hx => ?_⟩, hvg⟩
    · have h9 : -c.toDrive.realDriver t ≤ gImg (fun s => -c.toDrive.realDriver s) (-y₀) t :=
        le_gImg_of_pos hW.neg ht0 hn0 hal
      linarith
    · have h1 : -y₀ - δ < x := by linarith [hx.1, min_le_left δ (-y₀)]
      have h2 : 0 < x := by linarith [hx.1, min_le_right δ (-y₀)]
      have hxd : |-x - y₀| < δ := by
        rw [abs_lt]
        constructor <;> linarith [hx.2]
      obtain ⟨u', hu'⟩ := sol (-x) hxd (neg_ne_zero.2 h2.ne')
      rcases Restart.RetAux79.isForwardSol_real_cases hW hW0 ht0 hu' with ⟨h3, -, -⟩ | ⟨-, ha', -⟩
      · exact absurd h3 (neg_neg_of_pos h2).le.not_gt
      · rwa [neg_neg] at ha'

/-! ### The force points of a word stage -/

/-- At every time the force points of a word stage are the right images of the word. -/
theorem force_all {w : Word} (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (s : ℝ≥0) :
    (∀ i, c.toDrive.left w i s =
      -rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i) s) ∧
    ∀ j, c.toDrive.right w j s = rightImg c.toDrive.realDriver (w.xR j) s := by
  have hW : Continuous c.W := hc.2.2.1.1
  set I := fun u : ℝ≥0 => InteractingSLE.Theorem14.GW2Sdg.imgState w.xL w.xR c.W u with hI
  have hIc : Continuous I := InteractingSLE.Theorem14.GW2Bh.continuous_imgState _ _ hW
  have hsc : Continuous fun u : ℝ≥0 => imgSt w c u := by
    refine hW.prodMk ((continuous_pi fun i => ?_).prodMk (continuous_pi fun j => ?_))
    · exact hc.2.2.1.2 .left i.val
    · exact hc.2.2.1.2 .right j.val
  have hd : DenseRange fun q : ℚ => ((q : ℝ).toNNReal : ℝ≥0) :=
    (Function.Surjective.denseRange (f := Real.toNNReal) fun x => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have e : (fun u : ℝ≥0 => imgSt w c u) = I := by
    refine hd.equalizer hsc hIc (funext fun q => ?_)
    show imgSt w c _ = I _
    rw [hm q]
    exact InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hW.continuousOn
  have h := congrFun e s
  have hdrv : ∀ r ≤ (s : ℝ), InteractingSLE.frozenDrive c.W s r = c.toDrive.realDriver r := by
    intro r hr
    unfold InteractingSLE.frozenDrive Drive.realDriver
    show c.W (min r (s : ℝ)).toNNReal = c.W r.toNNReal
    rw [min_eq_left hr]
  have hfc : Continuous c.toDrive.realDriver := realDriver_cont hW
  constructor
  · intro i
    have h1 := congrFun (congrArg (fun q => q.2.1) h) i
    refine h1.trans (congrArg Neg.neg ?_)
    exact Sec7.Lemma71B.rightImg_congr hfc.neg s.coe_nonneg
      (fun r hr => congrArg Neg.neg (hdrv r hr.2)) _
  · intro j
    have h1 := congrFun (congrArg (fun q => q.2.2) h) j
    refine h1.trans ?_
    exact Sec7.Lemma71B.rightImg_congr hfc s.coe_nonneg (fun r hr => hdrv r hr.2) _

/-! ### Beyond the image of the tip -/

/-- A boundary value whose coordinate has a forward solution. -/
theorem chart_of_sol (hc : c ∈ GoodSt) (ht : 0 < t) {v y : ℝ} {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol c.toDrive.realDriver (y : ℂ) t u) (hut : u t = v) :
    segChart (c.segment t) (realPt v) = realPt y := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have h := InteractingSLE.Sec5.CrossRestart.extendFrom_eq_of_isForwardSol_real (good_trace hc) hW hW0
    (NNReal.coe_nonneg t) hu
  rw [hut] at h
  rw [seg_real hc ht v]
  show pt (bext c t v) = pt (y : ℂ)
  exact congrArg pt h

/-- The images of the alive points fill the half line beyond the image of `0+`. -/
theorem exists_alive_eq {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {t g : ℝ} (ht : 0 ≤ t)
    (hg : rightImg V 0 t < g) : ∃ x, 0 < x ∧ Alive V x t ∧ gImg V x t = g := by
  obtain ⟨y, hy, hal, hlt⟩ := exists_lt_of_rightImg_lt hV ht hg
  set X := max y g with hX
  have halX : Alive V X t := hal.of_le hV (le_max_left _ _) ht
  have hXle : X ≤ gImg V X t := by
    have h1 := halX.gImg_eq hV (s := t) ⟨ht, le_rfl⟩
    have h2 : 0 ≤ ∫ r in (0 : ℝ)..t, 2 / cflow V X r :=
      intervalIntegral.integral_nonneg ht fun r hr =>
        div_nonneg two_pos.le (halX.cflow_pos hV hr).le
    linarith
  have hlip : LipschitzOnWith 1 (fun z => gImg V z t) (Icc y X) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have key : ∀ a b : ℝ, y ≤ a → a < b → |gImg V a t - gImg V b t| ≤ |a - b| := by
      intro a b hya hab
      have h := cflow_lt_and_sub_le hV (hal.of_le hV hya ht) hab ht (s := t) ⟨ht, le_rfl⟩
      unfold gImg
      rw [abs_sub_comm, abs_sub_comm a, abs_of_pos (by linarith [h.1]), abs_of_pos (by linarith)]
      linarith [h.2]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy a b with h | rfl | h
    · exact key a b ha.1 h
    · simp
    · rw [abs_sub_comm, abs_sub_comm a]
      exact key b a hb.1 h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (le_max_left y g) hlip.continuousOn
    (show g ∈ Icc (gImg V y t) (gImg V X t) from ⟨hlt.le, (le_max_right _ _).trans hXle⟩)
  exact ⟨x, hy.trans_le hx.1, hal.of_le hV hx.1 ht, he⟩

/-- **Beyond the image of the tip the boundary of the chart of the rest lies on the wall.** -/
theorem bank_beyond (hc : c ∈ GoodSt) (ht : 0 < t) (s : Side) (v : ℝ)
    (hv : rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t -
      s.sign * c.toDrive.realDriver t ≤ s.sign * v) :
    segChart (c.segment t) (realPt v) ∈ closure s.physicalRay := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht0 := NNReal.coe_nonneg t
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign, Side.select]
  have hcont : Continuous fun v : ℝ => segChart (c.segment t) (realPt v) := by
    simp_rw [seg_real hc ht]
    exact OnePoint.continuous_coe.comp (continuous_bext hc)
  -- strictly beyond
  have key : ∀ v' : ℝ, s.sign * v < s.sign * v' →
      segChart (c.segment t) (realPt v') ∈ s.physicalRay := by
    intro v' hv'
    obtain ⟨x, hx, hal, he⟩ := exists_alive_eq
      (V := fun r => s.sign * c.toDrive.realDriver r) (continuous_const.mul hW)
      (by simp [hW0]) ht0
      (g := s.sign * v' + s.sign * c.toDrive.realDriver t) (by linarith)
    obtain ⟨u, hu, hut⟩ := InteractingSLE.Restart.FCAux79.exists_isForwardSol_of_alive
      (w := fun r => s.sign * c.toDrive.realDriver r) (continuous_const.mul hW) (by simp [hW0]) ht0 hal
    have hut' : u t = ((s.sign * v' : ℝ) : ℂ) := by
      rw [hut, he]
      congr 1
      ring
    refine ⟨s.sign * x, ?_, (chart_of_sol hc ht (y := s.sign * x) (u := fun r => (s.sign : ℂ) * u r) ?_ ?_).symm⟩
    · show 0 < s.sign * (s.sign * x)
      rw [← mul_assoc, hsq, one_mul]
      exact hx
    · cases s
      · have h9 := InteractingSLE.Certify2426.isForwardSol_neg hu
        simpa [Side.sign, Side.select, neg_mul, one_mul] using h9
      · simpa [Side.sign, Side.select] using hu
    · show (s.sign : ℂ) * u t = v'
      rw [hut']
      push_cast
      rw [← mul_assoc, ← Complex.ofReal_mul, hsq, Complex.ofReal_one, one_mul]
  have hlim : Tendsto (fun e : ℝ => segChart (c.segment t) (realPt (v + s.sign * e))) (𝓝[>] 0)
      (𝓝 (segChart (c.segment t) (realPt v))) := by
    have h : Continuous fun e : ℝ => segChart (c.segment t) (realPt (v + s.sign * e)) :=
      hcont.comp (by fun_prop)
    have h0 := h.tendsto 0
    simp only [mul_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun e he => key _ ?_)
  rw [mul_add, ← mul_assoc, hsq, one_mul]
  have : (0 : ℝ) < e := he
  linarith

/-! ### The reading of the new word -/

/-- **A boundary point off the segment is read by the new word as the old word read it.** -/
theorem bank_reading {w : Word} (hw : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t)
    (s : Side) {v : ℝ} (hsv : 0 < s.sign * v)
    (hv : segChart (c.segment t) (realPt v) ∉ (c.segment t).trace) :
    ∃ x₀ : ℝ, 0 < s.sign * x₀ ∧ segChart (c.segment t) (realPt v) = realPt x₀ ∧
      (c.reword w t).cum s |v| = w.cum s |x₀| := by
  have hW := realDriver_cont hc.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR⟩ := force_all hc hm t
  obtain ⟨y₀, hp, hside⟩ := bank_side hc ht v hv
  cases s with
  | right =>
    have hv0 : 0 < v := by simpa [Side.sign] using hsv
    obtain ⟨hy0, -, ⟨δ, hδ, hal⟩, hvg⟩ | ⟨-, hv1, -, -⟩ := hside
    swap
    · exact absurd hv0 hv1.not_gt
    refine ⟨y₀, by simpa [Side.sign] using hy0, hp, ?_⟩
    have e1 : (c.reword w t).cum .right |v| = ∑ j : Fin (c.reword w t).right.length,
        if |(c.reword w t).xR j| ≤ |v| then (c.reword w t).ρR j else 0 := rfl
    have e2 : w.cum .right |y₀| = ∑ j : Fin w.right.length,
        if |w.xR j| ≤ |y₀| then w.ρR j else 0 := rfl
    rw [e1, e2]
    refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun j => ?_
    rw [N15_1M.xR_rw, N15_1M.ρR_rw, finCongr_apply]
    refine if_congr ?_ rfl rfl
    rw [hR, ← hWt, abs_of_nonneg (sub_nonneg.2 (le_rightImg hW _ ht0)), abs_of_pos hv0,
      abs_of_pos hy0, abs_of_nonneg (hw.2.2.2 _),
      ← rightImg_le_iff hW ht0 (hal y₀ ⟨by linarith, le_rfl⟩), hvg, sub_le_sub_iff_right]
  | left =>
    have hv0 : v < 0 := by
      have : 0 < -v := by simpa [Side.sign] using hsv
      linarith
    obtain ⟨-, hv1, -, -⟩ | ⟨hy0, -, ⟨δ, hδ, hal⟩, hvg⟩ := hside
    · exact absurd hv0 hv1.not_gt
    have hn0 : 0 < -y₀ := neg_pos.2 hy0
    refine ⟨y₀, by simpa [Side.sign] using hn0, hp, ?_⟩
    have e1 : (c.reword w t).cum .left |v| = ∑ i : Fin (c.reword w t).left.length,
        if |(c.reword w t).xL i| ≤ |v| then (c.reword w t).ρL i else 0 := rfl
    have e2 : w.cum .left |y₀| = ∑ i : Fin w.left.length,
        if |w.xL i| ≤ |y₀| then w.ρL i else 0 := rfl
    rw [e1, e2]
    refine Fintype.sum_equiv (finCongr N15_1M.length_left_rw) _ _ fun i => ?_
    rw [N15_1M.xL_rw, N15_1M.ρL_rw, finCongr_apply]
    refine if_congr ?_ rfl rfl
    set i' := Fin.cast N15_1M.length_left_rw i
    have h1 : -c.toDrive.realDriver t ≤
        rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i') t := le_rightImg hW.neg _ ht0
    have h2 : -rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i') t - c.W t ≤ 0 := by linarith
    have h3 : rightImg (fun r => -c.toDrive.realDriver r) (-w.xL i') t ≤
        gImg (fun s => -c.toDrive.realDriver s) (-y₀) t ↔ -w.xL i' ≤ -y₀ :=
      rightImg_le_iff (V := fun r => -c.toDrive.realDriver r) hW.neg ht0 (hal (-y₀) ⟨by linarith, le_rfl⟩)
    rw [hL, abs_of_nonpos h2, abs_of_neg hv0, abs_of_neg hy0, abs_of_nonpos (hw.2.1 _), ← h3, hvg, ← hWt]
    constructor <;> intro h <;> linarith

/-- **A mark of the new word other than the middle one goes to the real line.** -/
theorem mark_off_half {w : Word} (hw : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t)
    {m : ℝ} (hmm : m ∈ (c.reword w t).marks) (hm0 : m ≠ 0) :
    segChart (c.segment t) (realPt m) ∉ half := by
  have hW := realDriver_cont hc.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR⟩ := force_all hc hm t
  have hbey : ∃ s : Side, rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t -
      s.sign * c.toDrive.realDriver t ≤ s.sign * m := by
    rcases hmm with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd rfl hm0
    · refine ⟨Side.left, ?_⟩
      have h1 := rightImg_mono_index (w := fun r => -c.toDrive.realDriver r) hW.neg ht0
        (show (0 : ℝ) ≤ -w.xL (Fin.cast N15_1M.length_left_rw i) from
          neg_nonneg.2 (hw.2.1 _))
      have e : Side.left.sign = -1 := rfl
      simp only [e, neg_one_mul]
      rw [N15_1M.xL_rw, hL, hWt]
      linarith
    · refine ⟨Side.right, ?_⟩
      have h1 := rightImg_mono_index (w := c.toDrive.realDriver) hW ht0
        (show (0 : ℝ) ≤ w.xR (Fin.cast N15_1M.length_right_rw j) from hw.2.2.2 _)
      have e : Side.right.sign = 1 := rfl
      simp only [e, one_mul]
      rw [N15_1M.xR_rw, hR, hWt]
      linarith
  obtain ⟨s, hs⟩ := hbey
  intro hh
  rcases IGBlueprint.Lib.N10_7.closure_physicalRay_sub s (bank_beyond hc ht s m hs) with
    h | ⟨x, -, h⟩
  · exact N15_1.pole_notMem_half (h ▸ hh)
  · have h9 : realPt x ∈ half := by rw [h]; exact hh
    exact N15_1.pt_notMem_half (z := (x : ℂ)) (by simp) h9

/-- **A mark of the new word goes to the segment or to a mark of the old word.** -/
theorem bank_marks {w : Word} (hw : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t)
    {m : ℝ} (hmm : m ∈ (c.reword w t).marks) (hm0 : m ≠ 0) :
    segChart (c.segment t) (realPt m) ∈ (c.segment t).trace ∨
      ∃ m₀ ∈ w.marks, segChart (c.segment t) (realPt m) = realPt m₀ := by
  by_cases hv : segChart (c.segment t) (realPt m) ∈ (c.segment t).trace
  · exact Or.inl hv
  refine Or.inr ?_
  have hW := realDriver_cont hc.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR⟩ := force_all hc hm t
  obtain ⟨y₀, hp, hside⟩ := bank_side hc ht m hv
  rcases hmm with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact absurd rfl hm0
  · have h1 : -c.toDrive.realDriver t ≤ rightImg (fun r => -c.toDrive.realDriver r)
        (-w.xL (Fin.cast N15_1M.length_left_rw i)) t := le_rightImg hW.neg _ ht0
    have hxl : (c.reword w t).xL i =
        -rightImg (fun r => -c.toDrive.realDriver r) (-w.xL (Fin.cast N15_1M.length_left_rw i)) t -
          c.W t := by rw [N15_1M.xL_rw, hL]
    obtain ⟨-, hv1, -, -⟩ | ⟨hy0, -, ⟨δ, hδ, hal⟩, hvg⟩ := hside
    · exact absurd (lt_of_le_of_ne (by rw [hxl]; linarith) hm0) hv1.not_gt
    have he : rightImg (fun r => -c.toDrive.realDriver r) (-w.xL (Fin.cast N15_1M.length_left_rw i)) t
        = gImg (fun r => -c.toDrive.realDriver r) (-y₀) t := by
      rw [hxl, ← hWt] at hvg
      linarith
    have h2 := eq_of_rightImg_eq hW.neg ht0 hδ hal he
    refine ⟨w.xL (Fin.cast N15_1M.length_left_rw i), Or.inr (Or.inl ⟨_, rfl⟩), ?_⟩
    rw [hp, show y₀ = w.xL (Fin.cast N15_1M.length_left_rw i) by linarith]
  · have h1 := le_rightImg hW (w.xR (Fin.cast N15_1M.length_right_rw j)) ht0
    have hxr : (c.reword w t).xR j =
        rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t - c.W t := by
      rw [N15_1M.xR_rw, hR]
    obtain ⟨hy0, -, ⟨δ, hδ, hal⟩, hvg⟩ | ⟨-, hv1, -, -⟩ := hside
    swap
    · exact absurd (lt_of_le_of_ne (by rw [hxr]; linarith) hm0.symm) hv1.not_gt
    have he : rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t
        = gImg c.toDrive.realDriver y₀ t := by
      rw [hxr, ← hWt] at hvg
      linarith
    have h2 := eq_of_rightImg_eq hW ht0 hδ hal he
    refine ⟨w.xR (Fin.cast N15_1M.length_right_rw j), Or.inr (Or.inr ⟨_, rfl⟩), ?_⟩
    rw [hp, h2]

/-- A real point of the chart of the rest which is sent into the upper half plane is sent to the
segment. -/
theorem bank_half (hc : c ∈ GoodSt) (ht : 0 < t) (v : ℝ)
    (hv : segChart (c.segment t) (realPt v) ∈ half) :
    segChart (c.segment t) (realPt v) ∈ (c.segment t).trace := by
  by_contra hn
  obtain ⟨y₀, -, hp, -⟩ := bank_data hc ht v hn
  rw [hp] at hv
  obtain ⟨z, hz, e⟩ := hv
  rw [show z = (y₀ : ℂ) from pt_injective e] at hz
  have h9 : 0 < (y₀ : ℂ).im := hz
  simp at h9

end IGBlueprint.Lib.N11_4GateGeom

end
