import IGBlueprint.Lib.N79_1HitOneLowRoot

/-!
# Node 79.1: two edge lines with real data merge (`LowMerge`)

The proofs of `line_ae` and `merge_ae` for real centres, radii and roots and for any angle: nothing in them needs rational data, only `ready` words.
`rawAt` is the line of `edgeLineAt` before the rotation.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmd

open IGBlueprint AnnularCut IGBlueprint.Root79Line2 IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N79_1Edge (halfD rot)
open scoped NNReal ENNReal Real Classical

/-- The edge line of angle `θ` before the rotation. -/
def rawAt (p : PairParameters) (I : AnnularCut) (θ c ε y : ℝ) (h : Fld I.window) : Curve :=
  Classical.epsilon (EdgeVersionAt p I θ c ε y) (I.edgeField p h c ε)

theorem neg_near {c ε y : ℝ} (hy : |y - c| < ε) : |(-y) + c| < ε := by
  rwa [show (-y) + c = -(y - c) by ring, abs_neg]

/-- The version used by `edgeLineAt` exists. -/
theorem version (p : PairParameters) (hp : p.good) (I : AnnularCut) {θ c ε y : ℝ} (hε : 0 < ε) (hy : |y - c| < ε)
    (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready) :
    EdgeVersionAt p I θ c ε y (Classical.epsilon (EdgeVersionAt p I θ c ε y)) := by
  refine Classical.epsilon_spec (p := EdgeVersionAt p I θ c ε y) ?_
  obtain ⟨F, hF, hae⟩ := IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader ⟨hp.1.1, hp.1.2⟩ (edgeSteps_spec p I c hε).1 (-y) θ
    c ε hready (neg_near hy)
  exact ⟨F, hF, hae⟩

/-- **One line** with real data: simple, and in the closed half disc. -/
theorem raw_ae (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.EdgeFacts p) {θ c ε y : ℝ} (hε : 0 < ε)
    (h2 : 2*ε < min π I.modulus) (hy : |y - c| < ε) (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready) :
    ∀ᵐ h ∂I.gaussian p, (rawAt p I θ c ε y h).Simple ∧ (rawAt p I θ c ε y h).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (rawAt p I θ c ε y h).run t ∈ pt '' Metric.closedBall (-(c : ℂ)) ε := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hT : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  have hF := version p hp I hε hy hready
  set F := Classical.epsilon (EdgeVersionAt p I θ c ε y) with hFd
  have hb := edgeSteps_spec p I c hε
  have hx := neg_near hy
  obtain ⟨s', hopp⟩ := IGBlueprint.Lib.N79Hopp.exists_side hk.1 hb.1 (drv := I.driver) (frc := I.force)
    (lo := c-2*ε) (hi := c+2*ε) hr hT (fun t ht => by
      rw [hb.2 t ht]
      simp only [AnnularCut.leftHeight, IGBlueprint.Lib.N79Hopp.bankH]
      ring) hready
  refine edge_transfer p I hI c hε h2 (fun x => (F x).Simple ∧ (F x).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (F x).run t ∈ pt '' Metric.closedBall (-(c : ℂ)) ε) ?_
  filter_upwards [hF.2, IGBlueprint.Lib.N79Edges.simple_line ⟨hk.1, hk.2.le⟩ hb.1 (-y) θ hready hopp,
    IGBlueprint.Lib.N79Edges.start_lines hk.1 hb.1 (-y) θ] with h h1 h3 h4
  have h0 := (h4 c ε c ε hx hx).1
  rw [h1]
  exact ⟨h3 c ε hx, h0, IGBlueprint.Lib.N79_1Edge.through_mem hx h0⟩

/-- A completed trace with a simple piece has a positive life. -/
theorem life_pos {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {T : ℝ} (hT : T ∈ unitInterval)
    (hs : ((IGBlueprint.completedTrace η ζ).part 0 T).Simple) : 0 < ζ := by
  refine pos_iff_ne_zero.2 fun hz => ?_
  have hconst : IGBlueprint.Lib.N5_2.ctFun η ζ = fun _ => pt (η 0) := by
    funext t
    subst hz
    unfold IGBlueprint.Lib.N5_2.ctFun
    simp
  have hrun : ∀ t, (IGBlueprint.completedTrace η ζ).run t = pt (η 0) := by
    intro t
    have h8 : (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η ζ)).trace = {pt (η 0)} := by
      rw [hconst, IGBlueprint.Lib.N4_1.trace_ofFun_closed continuousOn_const]
      exact (nonempty_of_mem (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)).image_const _
    have h9 : (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η ζ)).run (projIcc 0 1 zero_le_one t) ∈
        (Curve.ofFun (IGBlueprint.Lib.N5_2.ctFun η ζ)).trace := ⟨_, Subtype.coe_prop _, rfl⟩
    rw [h8] at h9
    have h10 : ∀ (C : Curve) (t : ℝ), C.run t = C.run (projIcc (0:ℝ) 1 zero_le_one t) := fun C t => by
      rw [IGBlueprint.Lib.N17_2Window.run_eq, IGBlueprint.Lib.N17_2Window.run_eq, projIcc_val]
    rw [IGBlueprint.Lib.N5_2.completedTrace_eq, h10]
    exact h9
  have h01 : ((IGBlueprint.completedTrace η ζ).part 0 T).run 0 = ((IGBlueprint.completedTrace η ζ).part 0 T).run 1 := by
    rw [IGBlueprint.Lib.N17_1Fin.part_run _ hT ⟨le_rfl, zero_le_one⟩,
      IGBlueprint.Lib.N17_1Fin.part_run _ hT ⟨zero_le_one, le_rfl⟩, hrun, hrun]
  exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01)

/-- **Two lines** with real data, before the rotation. -/
theorem raw_merge (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.EdgeFacts p) {θ c0 ε0 y0 c ε y : ℝ}
    (hε0 : 0 < ε0) (h20 : 2*ε0 < min π I.modulus) (hy0 : |y0 - c0| < ε0) (hr0 : ((I.edgeSteps p c0 ε0).word p.q (-y0) θ).ready)
    (hε : 0 < ε) (h2 : 2*ε < min π I.modulus) (hy : |y - c| < ε) (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready)
    (hnest : |c - c0| + 2*ε ≤ 2*ε0) (hnest1 : |c - c0| + ε ≤ ε0) :
    ∀ᵐ h ∂I.gaussian p, Follows2 (rawAt p I θ c0 ε0 y0 h) (rawAt p I θ c ε y h) (halfD c ε) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hF0 := version p hp I hε0 hy0 hr0
  have hF := version p hp I hε hy hready
  set F0 := Classical.epsilon (EdgeVersionAt p I θ c0 ε0 y0) with hF0d
  set F := Classical.epsilon (EdgeVersionAt p I θ c ε y) with hFd
  have hb0 := edgeSteps_spec p I c0 hε0
  have hb1 := edgeSteps_spec p I c hε
  have hag : ∀ t ∈ Icc (-c - 2*ε) (-c + 2*ε), t ∉ (I.edgeSteps p c ε).changes →
      t ∉ (I.edgeSteps p c0 ε0).changes → (I.edgeSteps p c ε).value t = (I.edgeSteps p c0 ε0).value t := by
    intro t ht ht1 ht2
    have h3 := abs_le.1 (show |c - c0| ≤ 2*ε0 - 2*ε by linarith)
    rw [hb1.2 t ht1, hb0.2 t ht2,
      min_eq_right (show -t ≤ c+2*ε by linarith [ht.1]),
      max_eq_right (show c-2*ε ≤ -t by linarith [ht.2]),
      min_eq_right (show -t ≤ c0+2*ε0 by linarith [ht.1, h3.2]),
      max_eq_right (show c0-2*ε0 ≤ -t by linarith [ht.2, h3.1])]
  have hv := (edgeWords p I hp false).trans _ _ hb1.1 hb0.1 c ε (-y) θ hε (h2.trans_le (min_le_left _ _)) hready
    (neg_near hy) hag F hF.1 hF.2
  set b := I.edgeSteps p c0 ε0 with hbd
  have hpf := steps_field hb0.1
  have := hpf.1
  obtain ⟨η0, ζ0, hfl0, hline0⟩ := IGBlueprint.Lib.N27_3.ae_line_flow hk hb0.1 (-y0) θ
  obtain ⟨η, ζ, hfl, hline⟩ := IGBlueprint.Lib.N27_3.ae_line_flow hk hb0.1 (-y) θ
  have hle : AnnularCut.halfDisc c ε ≤ AnnularCut.halfDisc c0 ε0 := halfDisc_nest hnest1
  have hQ := edge_transfer p I hI c0 hε0 h20
    (fun x => Follows2 (F0 x) (F (restrictField (AnnularCut.halfDisc c ε) x)) (halfD c ε)) ?_
  swap
  · filter_upwards [hF0.2, hv, hline0, hline, flow_facts hk b hfl0, flow_facts hk b hfl,
      IGBlueprint.Lib.N5_2.ae_agree hk hb0.1 hpf.2 hfl0 hfl] with g h1 h2 h3 h4 h5 h6 h7
    rw [restrict_nest hle]
    set X0 := IGBlueprint.completedTrace (η0 g) (ζ0 g) with hX0d
    set X := IGBlueprint.completedTrace (η g) (ζ g) with hXd
    have e0 : F0 (restrictField (AnnularCut.halfDisc c0 ε0) g) = X0.through (halfD c0 ε0)ᶜ := by
      rw [← h3]
      exact h1
    have e1 : F (restrictField (AnnularCut.halfDisc c ε) g) = X.through (halfD c ε)ᶜ := by
      rw [← h4]
      exact h2
    rw [e0, e1]
    have hT0 := IGBlueprint.Lib.N15_3G1Cut.firstTime_mem X0 (halfD c0 ε0)ᶜ
    have hT := IGBlueprint.Lib.N15_3G1Cut.firstTime_mem X (halfD c ε)ᶜ
    intro hE0 hE
    obtain ⟨φ0, hc0⟩ := flowCurve h5.1 h5.2.1 h5.2.2.2 (life_pos hT0 hE0)
    obtain ⟨φ, hc1⟩ := flowCurve h6.1 h6.2.1 h6.2.2.2 (life_pos hT hE)
    refine merge_curves hc0 hc1 h7 hT0 hT (fun z hz => ?_) hE0 hE
    obtain ⟨u, -, rfl⟩ := hz
    exact OnePoint.coe_ne_infty u
  filter_upwards [hQ] with h h1
  rw [edge_restrict p I hI (show ε0 < min π I.modulus by linarith) hle] at h1
  exact h1

/-- `edgeLineAt` is the rotated line. -/
theorem edgeLineAt_eq {p : PairParameters} {I : AnnularCut} {θ c ε y : ℝ} {h : Fld I.window}
    (hE : ∀ t ∈ unitInterval, (rawAt p I θ c ε y h).run t ∈ pt '' Metric.closedBall (-(c : ℂ)) ε) :
    edgeLineAt p I θ c ε y h = (rawAt p I θ c ε y h).map rot :=
  IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE t ht)

/-- Two edge lines of one angle with real data. -/
theorem merge_at (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) {θ c0 ε0 y0 c ε y : ℝ}
    (hε0 : 0 < ε0) (h20 : 2*ε0 < min π I.modulus) (hy0 : |y0 - c0| < ε0) (hr0 : ((I.edgeSteps p c0 ε0).word p.q (-y0) θ).ready)
    (hε : 0 < ε) (h2 : 2*ε < min π I.modulus) (hy : |y - c| < ε) (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready)
    (hnest : |c - c0| + 2*ε ≤ 2*ε0) (hnest1 : |c - c0| + ε ≤ ε0) :
    ∀ᵐ h ∂I.gaussian p, Follows2 (edgeLineAt p I θ c0 ε0 y0 h) (edgeLineAt p I θ c ε y h) (stripD c ε) := by
  have hf : I.EdgeFacts p := edgeFacts_marked p I hI
  filter_upwards [raw_ae p hp I hf hε0 h20 hy0 hr0, raw_ae p hp I hf hε h2 hy hready,
    raw_merge p hp I hf hε0 h20 hy0 hr0 hε h2 hy hready hnest hnest1] with h a0 a1 m
  rw [edgeLineAt_eq a0.2.2, edgeLineAt_eq a1.2.2, ← rot_image_halfD]
  exact follows2_map a0.1 a1.1 m IGBlueprint.Lib.N79_1Edge.continuous_rot IGBlueprint.Lib.N79_1Edge.injective_rot

/-- **`LowMerge`** in its words. -/
theorem lowMerge (p : PairParameters) (hp : p.good) : LowMerge p :=
  fun I hI _ _ _ _ _ _ hε0 h20 hy0 hr0 hε h2 hy hr h1 h3 => merge_at p hp I hI.1 hε0 h20 hy0 hr0 hε h2 hy hr h1 h3

end IGBlueprint.Lib.N79_1Dmd
