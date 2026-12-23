import IGBlueprint.Lib.N27_5KerMoveMap

/-!
# Node 27.5: the kernel `cl` moves with conformal charts

`cl_cov`: for almost every field `y` on the window, the law `cl` on the image windows, read at the field moved
by the chart, and the image of the law `cl` at `y` have the same null sets. `cl_move`: the same for a physical
field `h` whose pull back is the field of the chart, stated for almost sure properties in both directions.
`cl_move_trace`: the curves of both laws stay in the closed windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5KerMove

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N43_1Fin (Pair Conf imW read_back ae_local ch_at imW_around)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq isCompact_pt)
open IGBlueprint.Lib.N24_3Fin (Ctx push push_meas law_img exists_setup img_data flat_flow)

attribute [-instance] IGBlueprint.curveTopology

variable {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- Two joint laws with the same field marginal and the same null sets have fibres with the same null sets. -/
theorem fibres {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {κ κ' : Kernel X Curve} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (h : Equivalent (ν ⊗ₘ κ) (ν ⊗ₘ κ')) : ∀ᵐ y ∂ν, Equivalent (κ y) (κ' y) := by
  filter_upwards [h.1.kernel_of_compProd, h.2.kernel_of_compProd] with y h1 h2 using ⟨h1, h2⟩

/-- **The image of the kernel.** -/
theorem cl_cov {k : ℝ} (hk : flowing k) (C : Conf D V F G A) (hD : Greenian D) {m : ℂ → ℝ}
    (hm : Harmonic (points D) m) (c : ℝ) {z : ℂ} {w : Window × Window} (hw : Pair (points D) w)
    (hz : z ∈ points w.1) : ∀ᵐ y ∂(gffLaw D m).map (restrictField w.2),
      Equivalent ((cl (.flow k 0 0) z c w.1 w.2 y).map (mvC F w.1))
        (cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (mvF F G A (chi k) w.2 y)) ∧
      ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 y, e.trace ⊆ pt '' closure (points w.1) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N26_1Fin.flow_good k hk
  have hDt : D ≠ ⊤ := fun h => C.sc1.ne_univ (by rw [h]; rfl)
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hWO : closure (points w.1) ⊆ points D := hw.ins.2.trans hO2
  have hW2 : points w.1 ⊆ points D := subset_closure.trans hWO
  have hzD : z ∈ points D := hW2 hz
  have hWc : IsCompact (closure (points w.1)) := hw.cpt.of_isClosed_subset isClosed_closure
    (hw.ins.2.trans subset_closure)
  have hDc : IsConnected (points D) := ⟨⟨z, hzD⟩, C.sc1.isPreconnected⟩
  have hdat := N30_2Around.properData_around c hD hDt hDc hm hzD
  have hch := ch_at C hzD
  have hBe := (Pair.exits hw hz).1
  obtain ⟨c1, c2, c3, c4, c5, c6, S, h1, h2⟩ := exists_setup hch hBe.2.2.1 hBe.2.2.2
  have X : Ctx (around D z) (around V (F z)) (fun u => F (u + z) - F z) (fun u => G (u + F z) - z)
    (fun u => -A (G (u + F z))) c1 c2 c3 c4 c5 c6 (around w.1 z) := ⟨S, hBe, h1, h2⟩
  have hlaw := law_img X (flat_flow hk.1) (N27_5FinLR.oneExit hp) hdat
  have hdat' := img_data hch hdat p.σ
  rw [show win ((fun u => F (u + z) - F z) '' points (around w.1 z)) = around (imW F w.1) (F z) from
    imW_around C hW2] at hlaw
  have hw' : Pair (points V) (imW F w.1, imW F w.2) := C.homeo.pair hw
  have hz' : F z ∈ points (imW F w.1) := im_maps C hW2 hz
  have j1 := cl_joint (c := c) hp hdat hw hz
  have j2 := cl_joint (c := c) hp hdat' hw' hz'
  have l1 := law_fld (c := c) hp hD hm hdat hw hz
  have hE := joint_pres hp hdat hBe
  have := hE.1.1
  dsimp only at j2
  rw [hlaw] at j2
  rw [← l1]
  set J := exitJoint p (fun u => m (u + z) + c) (around w.1 z) (around D z)
  set κ := cl p z c w.1 w.2
  set κ' := cl p (F z) c (imW F w.1) (imW F w.2)
  have mk1 : IsMarkovKernel κ := cl_markov hp hw hz c
  have mk2 : IsMarkovKernel κ' := cl_markov hp hw' hz' c
  have mr := meas_rdC (D := D) (z := z) (c := c) (w := w) hO2
  have mr' := meas_rdC (D := V) (z := F z) (c := c) (w := (imW F w.1, imW F w.2)) (im_le C hO2)
  have mT : Measurable (mvF F G A p.σ w.2) := meas_mvF C p.σ hO2
  have mB : Measurable (bkF F A p.σ w.2) := meas_bkF C p.σ hO2
  have mM : Measurable (mvC F w.1) := meas_mvC C hWc hWO
  have mp := push_meas X p.σ
  have had := ae_adm hE
  set ν := J.map fun x => (rdC z c w x).1 with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mr.fst.aemeasurable).2 inferInstance
  -- the reading of the image
  have r1 : (J.map (push X p.σ)).map (rdC (F z) c (imW F w.1, imW F w.2)) =
      (J.map (rdC z c w)).map (Prod.map (mvF F G A p.σ w.2) (mvC F w.1)) := by
    rw [Measure.map_map mr' mp, Measure.map_map (mT.prodMap mM) mr]
    exact Measure.map_congr (had.mono fun x hx => rdC_push C hw hz c p.σ X hx)
  have r2 : ((J.map (push X p.σ)).map fun x => (rdC (F z) c (imW F w.1, imW F w.2) x).1) =
      ν.map (mvF F G A p.σ w.2) := by
    rw [Measure.map_map mr'.fst mp, Measure.map_map mT mr.fst]
    exact Measure.map_congr (had.mono fun x hx => congrArg Prod.fst (rdC_push C hw hz c p.σ X hx))
  rw [r1, r2] at j2
  have mb : Measurable fun y : Fld (imW F w.2) × Curve => (bkF F A p.σ w.2 y.1, id y.2) :=
    (mB.comp measurable_fst).prodMk measurable_snd
  have e1 := compProd_move (ν := ν) (κ := κ') mT mB (fun y => bk_mv C p.σ hO2 y) measurable_id
  have e2 := compProd_move (ν := ν) (κ := κ) measurable_id measurable_id (fun _ => rfl) mM
  rw [Measure.map_id] at e2
  have mc : Measurable fun y : Fld w.2 × Curve => (id y.1, mvC F w.1 y.2) :=
    measurable_fst.prodMk (mM.comp measurable_snd)
  have e3 : ((J.map (rdC z c w)).map (Prod.map (mvF F G A p.σ w.2) (mvC F w.1))).map
      (fun y : Fld (imW F w.2) × Curve => (bkF F A p.σ w.2 y.1, id y.2)) =
      (J.map (rdC z c w)).map fun y : Fld w.2 × Curve => (id y.1, mvC F w.1 y.2) := by
    rw [Measure.map_map mb (mT.prodMap mM)]
    exact congrArg (fun f => (J.map (rdC z c w)).map f) (funext fun y => Prod.ext (bk_mv C p.σ hO2 y.1) rfl)
  have a1 := j1.1.map mc
  have a2 := j1.2.map mc
  have b1 := j2.1.map mb
  have b2 := j2.2.map mb
  rw [e2] at a1 a2
  rw [e1, e3] at b1 b2
  have mk3 : IsMarkovKernel ((κ.comap id measurable_id).map (mvC F w.1)) := Kernel.IsMarkovKernel.map _ mM
  have mk4 : IsMarkovKernel ((κ'.comap (mvF F G A p.σ w.2) mT).map id) :=
    Kernel.IsMarkovKernel.map _ measurable_id
  have q1 := fibres (show Equivalent (ν ⊗ₘ (κ.comap id measurable_id).map (mvC F w.1))
    (ν ⊗ₘ (κ'.comap (mvF F G A p.σ w.2) mT).map id) from ⟨a2.trans b1, b2.trans a1⟩)
  -- the traces
  have t0 : MeasurableSet {y : Fld w.2 × Curve | y.2.trace ⊆ pt '' closure (points w.1)} :=
    measurable_snd (N17_2Chart.isClosed_traceIn (isCompact_pt hWc).isClosed).measurableSet
  have t1 : ∀ᵐ y ∂J.map (rdC z c w), y.2.trace ⊆ pt '' closure (points w.1) :=
    (ae_map_iff mr.aemeasurable t0).2 (had.mono fun x hx => trace_rdC hBe.2.2.1 hz hx)
  have t2 := Measure.ae_ae_of_ae_compProd (j1.2.ae_le t1)
  filter_upwards [q1, t2] with y hy hy'
  refine ⟨?_, hy'⟩
  rw [Kernel.map_apply _ mM, Kernel.map_apply _ measurable_id, Measure.map_id, Kernel.comap_apply,
    Kernel.comap_apply] at hy
  exact hy

/-- The two transfers and the two traces at one field of the window. -/
def Moves (k : ℝ) (F G : ℂ → ℂ) (A : ℂ → ℝ) (z : ℂ) (c : ℝ) (w : Window × Window) (y : Fld w.2) : Prop :=
  Equivalent ((cl (.flow k 0 0) z c w.1 w.2 y).map (mvC F w.1))
      (cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (mvF F G A (chi k) w.2 y)) ∧
    ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 y, e.trace ⊆ pt '' closure (points w.1)

/-- The same on a larger domain and for physical fields. -/
theorem moves_ae {k : ℝ} (hk : flowing k) (C : Conf D V F G A) {X : Window} (hX : Greenian X) (hDX : D ≤ X)
    {m : ℂ → ℝ} (hm : Harmonic (points X) m) (c : ℝ) {z : ℂ} {w : Window × Window}
    (hw : Pair (points D) w) (hz : z ∈ points w.1) : ∀ᵐ g ∂gffLaw X m,
      Moves k F G A z c w (restrictField w.2 g) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hzD : z ∈ points D := hO2 (hw.ins.2 (subset_closure hz))
  have hD : Greenian D := ⟨⟨z, hzD⟩, InteractingSLE.GFF.zbAdmissible_mono hDX hX.2⟩
  have hm0 : Harmonic (points D) (fun _ => (0 : ℝ)) := fun x _ => InnerProductSpace.harmonicAt_const 0
  exact ae_local hX hDX hm hm0 hw.cpt hw.sub ⟨z, hzD⟩
    (ae_of_ae_map (N25_2.measurable_restrictField hO2).aemeasurable (cl_cov hk C hD hm0 c hw hz))

section Read

variable {k c : ℝ} {z : ℂ} {w : Window × Window} {y : Fld w.2}

theorem Moves.trace' (C : Conf D V F G A) (hw : Pair (points D) w) (h : Moves k F G A z c w y) :
    ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (mvF F G A (chi k) w.2 y),
      e.trace ⊆ pt '' closure (points (imW F w.1)) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hWO : closure (points w.1) ⊆ points D := hw.ins.2.trans hO2
  have hWc : IsCompact (closure (points w.1)) := hw.cpt.of_isClosed_subset isClosed_closure
    (hw.ins.2.trans subset_closure)
  refine h.1.2.ae_le ((ae_map_iff (meas_mvC C hWc hWO).aemeasurable
    (N17_2Chart.isClosed_traceIn (isCompact_pt (im_compact C hWc hWO)).isClosed).measurableSet).2 ?_)
  exact h.2.mono fun e he => trace_mvC C hWc hWO he

theorem Moves.back (C : Conf D V F G A) (hw : Pair (points D) w) (h : Moves k F G A z c w y)
    {Q : Curve → Prop} (hQ : ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 y, Q e) :
    ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (mvF F G A (chi k) w.2 y),
      Q (e.map (atInfinity G)) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hWO : closure (points w.1) ⊆ points D := hw.ins.2.trans hO2
  have hWc : IsCompact (closure (points w.1)) := hw.cpt.of_isClosed_subset isClosed_closure
    (hw.ins.2.trans subset_closure)
  obtain ⟨S, hS0, hSm, hS⟩ := IsMeasurablyGenerated.exists_measurable_subset hQ
  have h1 : ∀ᵐ e ∂(cl (.flow k 0 0) z c w.1 w.2 y).map (mvC F w.1), mvC G (imW F w.1) e ∈ S := by
    refine (ae_map_iff (meas_mvC C hWc hWO).aemeasurable (meas_mvC' C hWc hWO hSm)).2 ?_
    filter_upwards [h.2, hS0] with e he he'
    rw [mvC_back C hWc hWO he]; exact he'
  filter_upwards [h.1.2.ae_le h1, h.trace' C hw] with e he he'
  rw [mvC, mapOn_eq he'] at he
  exact hS he

theorem Moves.forth (C : Conf D V F G A) (hw : Pair (points D) w) (h : Moves k F G A z c w y)
    {Q : Curve → Prop} (hQ : ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2)
      (mvF F G A (chi k) w.2 y), Q e) :
    ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 y, Q (e.map (atInfinity F)) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hWO : closure (points w.1) ⊆ points D := hw.ins.2.trans hO2
  have hWc : IsCompact (closure (points w.1)) := hw.cpt.of_isClosed_subset isClosed_closure
    (hw.ins.2.trans subset_closure)
  filter_upwards [ae_of_ae_map (meas_mvC C hWc hWO).aemeasurable (h.1.1.ae_le hQ), h.2] with e he he'
  rw [mvC, mapOn_eq he'] at he
  exact he

end Read

/-- The field of the image window, read from the physical field. -/
theorem read_mv (C : Conf D V F G A) (σ : ℝ) {O U : Window} (hO : points O ⊆ points D) (hU : V ≤ U)
    {y : Fld O} {h : Fld U} (he : y = pullAdd O F (fun v => -σ * A v) h) :
    restrictField (imW F O) h = mvF F G A σ O y := by
  rw [he]; exact (read_back C σ hO hU h).symm

end IGBlueprint.Lib.N27_5KerMove

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_5KerMove

variable {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- **The kernel `cl` moves with a conformal chart**, in both directions, for almost every field. -/
theorem cl_move {k : ℝ} (hk : flowing k) (C : N43_1Fin.Conf D V F G A) {X : Window} (hX : Greenian X) (hDX : D ≤ X)
    {m : ℂ → ℝ} (hm : Harmonic (points X) m) (c : ℝ) {z : ℂ} {w : Window × Window} (hw : N43_1Fin.Pair (points D) w)
    (hz : z ∈ points w.1) : ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
      restrictField w.2 g = pullAdd w.2 F (fun v => -chi k * A v) h → ∀ Q : Curve → Prop,
      ((∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), Q e) →
        ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (N43_1Fin.imW F w.1) (N43_1Fin.imW F w.2) (restrictField (N43_1Fin.imW F w.2) h), Q (e.map (atInfinity G))) ∧
      ((∀ᵐ e ∂cl (.flow k 0 0) (F z) c (N43_1Fin.imW F w.1) (N43_1Fin.imW F w.2) (restrictField (N43_1Fin.imW F w.2) h), Q e) →
        ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), Q (e.map (atInfinity F))) := by
  filter_upwards [moves_ae hk C hX hDX hm c hw hz] with g hg U h hU he Q
  rw [read_mv C (chi k) (subset_closure.trans hw.sub) hU he]
  exact ⟨fun hQ => hg.back C hw hQ, fun hQ => hg.forth C hw hQ⟩

/-- **The curves of both laws stay in the closed windows.** -/
theorem cl_move_trace {k : ℝ} (hk : flowing k) (C : N43_1Fin.Conf D V F G A) {X : Window} (hX : Greenian X)
    (hDX : D ≤ X) {m : ℂ → ℝ} (hm : Harmonic (points X) m) (c : ℝ) {z : ℂ} {w : Window × Window}
    (hw : N43_1Fin.Pair (points D) w) (hz : z ∈ points w.1) :
    ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
      restrictField w.2 g = pullAdd w.2 F (fun v => -chi k * A v) h →
      (∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), e.trace ⊆ pt '' closure (points w.1)) ∧
      (∀ᵐ e ∂cl (.flow k 0 0) (F z) c (N43_1Fin.imW F w.1) (N43_1Fin.imW F w.2)
        (restrictField (N43_1Fin.imW F w.2) h), e.trace ⊆ pt '' closure (points (N43_1Fin.imW F w.1))) := by
  filter_upwards [moves_ae hk C hX hDX hm c hw hz] with g hg U h hU he
  rw [read_mv C (chi k) (subset_closure.trans hw.sub) hU he]
  exact ⟨hg.2, hg.trace' C hw⟩

end IGBlueprint.Lib.N27_5Fin
