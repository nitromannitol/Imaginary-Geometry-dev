import IGBlueprint.Lib.N79_1HitOneLowRoot

/-!
# Node 79.1, `LowLine`: one edge line from real data

The line of any angle from a real height in a real half disc of the left edge. Only the index `refOk` of the paths asks for rational data; the facts on
the half-plane field (`N79HalfDiscLine`, `N79_1Edges`) and the comparison of the fields (`edge_transfer`) do not. `version_at`: the version in the half
disc exists. `raw_at`: the line before the rotation. `line_at`: the line in the strip. `lowLine`: the statement at the angle 0.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmc

open IGBlueprint AnnularCut IGBlueprint.Root79Line2 MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1
open IGBlueprint.Lib.N79_1Edge (halfD rot)
open scoped NNReal ENNReal Real Classical

variable {p : PairParameters} {I : AnnularCut} {θ c ε y : ℝ}

theorem abs_root (h : |y - c| < ε) : |(-y) + c| < ε := by rwa [show (-y) + c = -(y - c) by ring, abs_neg]

/-- The line of angle `θ` has its measurable version in the half disc. -/
theorem version_at (hp : p.good) (hε : 0 < ε) (hy : |y - c| < ε) (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready) :
    EdgeVersionAt p I θ c ε y (Classical.epsilon (EdgeVersionAt p I θ c ε y)) := by
  obtain ⟨F, hF, hae⟩ := HalfDiscLine.exists_stopped_line_reader ⟨hp.1.1, hp.1.2⟩ (edgeSteps_spec p I c hε).1 (-y) θ c ε hready (abs_root hy)
  exact Classical.epsilon_spec (p := EdgeVersionAt p I θ c ε y) ⟨F, hF, hae⟩

/-- The line of angle `θ` on the half-plane field, stopped at its exit from the half disc, is simple and starts at its root. -/
theorem half_at (hp : p.good) (hε : 0 < ε) (hy : |y - c| < ε) (hready : ((I.edgeSteps p c ε).word p.q (-y) θ).ready) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, (((I.edgeSteps p c ε).line p.q (-y) θ g).through (halfD c ε)ᶜ).Simple ∧
      (((I.edgeSteps p c ε).line p.q (-y) θ g).through (halfD c ε)ᶜ).run 0 = pt ((-y : ℝ) : ℂ) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hb := edgeSteps_spec p I c hε
  have hT : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  obtain ⟨s', hopp⟩ := N79Hopp.exists_side hk.1 hb.1 (drv := I.driver) (frc := I.force) (lo := c-2*ε) (hi := c+2*ε) hr hT (fun t ht => by
      rw [hb.2 t ht]
      simp only [AnnularCut.leftHeight, N79Hopp.bankH]
      ring) hready
  filter_upwards [N79Edges.simple_line ⟨hk.1, hk.2.le⟩ hb.1 (-y) θ hready hopp, N79Edges.start_lines hk.1 hb.1 (-y) θ] with g h1 h2
  exact ⟨h1 c ε (abs_root hy), (h2 c ε c ε (abs_root hy) (abs_root hy)).1⟩

/-- The line of a legal word on the half-plane field stays in the closed half plane and ends outside the half disc. -/
theorem exit_at (hp : p.good) (hε : 0 < ε) (hleg : ((I.edgeSteps p c ε).word p.q (-y) θ).legal) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, (((I.edgeSteps p c ε).line p.q (-y) θ g).through (halfD c ε)ᶜ).run 1 ∉ halfD c ε ∧
      ∀ t ∈ unitInterval, (((I.edgeSteps p c ε).line p.q (-y) θ g).through (halfD c ε)ᶜ).run t ∈ closure half := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb := (edgeSteps_spec p I c hε).1
  set b := I.edgeSteps p c ε with hbd
  have hpf := steps_field hb
  have := hpf.1
  obtain ⟨η, ζ, hfl, hline⟩ := N27_3.ae_line_flow hk hb (-y) θ
  filter_upwards [hline, N5_2.ae_life_top hk.1 hleg hfl, flow_facts hk b hfl] with g h2 h3 h4
  obtain ⟨φ, hX⟩ := flowCurve h4.1 h4.2.1 h4.2.2.2 (h3 ▸ ENNReal.zero_lt_top)
  set X := IGBlueprint.completedTrace (η g) (ζ g) with hXd
  rw [show b.line p.q (-y) θ g = X from h2]
  set T := X.firstTime (halfD c ε)ᶜ with hTd
  have hT : T ∈ unitInterval := N15_3G1Cut.firstTime_mem X _
  have hrun : ∀ t ∈ unitInterval, (X.through (halfD c ε)ᶜ).run t = X.run (T*t) := fun t ht => N17_1Fin.part_run X hT ht
  refine ⟨?_, fun t ht => ?_⟩
  swap
  · rw [hrun t ht]
    exact hX.half _ ⟨mul_nonneg hT.1 ht.1, mul_le_one₀ hT.2 ht.1 ht.2⟩
  rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have h1S : X.run 1 ∈ (halfD c ε)ᶜ := by
    rw [hX.top h3]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  set B : Set Sph := pt '' Metric.ball (-((c:ℝ):ℂ)) ε with hB
  have hBo : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hSB : ∀ t ∈ unitInterval, X.run t ∈ (halfD c ε)ᶜ ↔ X.run t ∉ B := by
    intro t ht
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      refine ⟨z, ?_, e⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      exact hz.2
    · rintro ⟨z, hz, e⟩
      refine ⟨z, ⟨im_of_pt_mem (e ▸ hX.half t ht), ?_⟩, e⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
      exact hz
  have hset : insert 1 {t ∈ unitInterval | X.run t ∈ (halfD c ε)ᶜ} = unitInterval ∩ X.run ⁻¹' Bᶜ := by
    ext t
    constructor
    · rintro (rfl | ⟨ht, h⟩)
      · exact ⟨⟨zero_le_one, le_rfl⟩, (hSB 1 ⟨zero_le_one, le_rfl⟩).1 h1S⟩
      · exact ⟨ht, (hSB t ht).1 h⟩
    · rintro ⟨ht, h⟩
      exact Or.inr ⟨ht, (hSB t ht).2 h⟩
  have hcl : IsClosed (unitInterval ∩ X.run ⁻¹' Bᶜ) :=
    isClosed_Icc.inter (hBo.isClosed_compl.preimage (IGBlueprint.Lib.N17_2Window.continuous_run X))
  have hTm : T ∈ unitInterval ∩ X.run ⁻¹' Bᶜ := by
    have h5 : T = sInf (unitInterval ∩ X.run ⁻¹' Bᶜ) := by
      rw [← hset]
      rfl
    rw [h5]
    exact hcl.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, (hSB 1 ⟨zero_le_one, le_rfl⟩).1 h1S⟩
      ⟨0, fun t ht => ht.1.1⟩
  exact (hSB T hT).2 hTm.2

/-- **The line before the rotation**: simple, from `-y`, in the closed upper half disc, with its end outside the half disc. -/
theorem raw_at (hp : p.good) (hI : I.EdgeFacts p) (hε : 0 < ε) (h2 : 2*ε < min π I.modulus) (hy : |y - c| < ε)
    (hleg : ((I.edgeSteps p c ε).word p.q (-y) θ).legal) :
    ∀ᵐ h ∂I.gaussian p, let C := Classical.epsilon (EdgeVersionAt p I θ c ε y) (I.edgeField p h c ε)
      C.Simple ∧ C.run 0 = pt ((-y : ℝ) : ℂ) ∧ (∀ t ∈ unitInterval, C.run t ∈ pt '' Metric.closedBall (-(c : ℂ)) ε) ∧
        C.run 1 ∉ halfD c ε ∧ ∀ t ∈ unitInterval, C.run t ∈ closure half := by
  have hready := N5_2.ready_of_legal hleg
  have hF := version_at (I := I) hp hε hy hready
  set F := Classical.epsilon (EdgeVersionAt p I θ c ε y) with hFd
  refine edge_transfer p I hI c hε h2 (fun x => (F x).Simple ∧ (F x).run 0 = pt ((-y : ℝ) : ℂ) ∧
    (∀ t ∈ unitInterval, (F x).run t ∈ pt '' Metric.closedBall (-(c : ℂ)) ε) ∧ (F x).run 1 ∉ halfD c ε ∧
    ∀ t ∈ unitInterval, (F x).run t ∈ closure half) ?_
  filter_upwards [hF.2, half_at hp hε hy hready, exit_at hp hε hleg] with g h1 h3 h4
  have e : F (restrictField (halfDisc c ε) g) = ((I.edgeSteps p c ε).line p.q (-y) θ g).through (halfD c ε)ᶜ := h1
  rw [e]
  exact ⟨h3.1, h3.2, N79_1Edge.through_mem (abs_root hy) h3.2, h4⟩

/-- **One edge line of any angle from real data.** -/
theorem line_at (hp : p.good) (hI : I.marked) (hε : 0 < ε) (h2 : 2*ε < min π I.modulus) (hy : |y - c| < ε)
    (hleg : ((I.edgeSteps p c ε).word p.q (-y) θ).legal) :
    ∀ᵐ h ∂I.gaussian p, (edgeLineAt p I θ c ε y h).Simple ∧
      (edgeLineAt p I θ c ε y h).run 0 = pt ((y:ℂ)*Complex.I) ∧
      (∀ u ∈ unitInterval, ∃ z : ℂ, (edgeLineAt p I θ c ε y h).run u = pt z ∧ 0 ≤ z.re) ∧
      (edgeLineAt p I θ c ε y h).run 1 ∉ stripD c ε := by
  filter_upwards [raw_at hp (edgeFacts_marked p I hI) hε h2 hy hleg] with h ⟨hs, h0, hb, h1, hc⟩
  unfold edgeLineAt
  set C := Classical.epsilon (EdgeVersionAt p I θ c ε y) (I.edgeField p h c ε) with hC
  rw [N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hb t ht)]
  obtain ⟨φ, -, hφs, h0', h1', hr, hS⟩ := map_clock hs N79_1Edge.continuous_rot N79_1Edge.injective_rot
  have e0 : (C.map rot).run 0 = rot (C.run 0) := by simpa [h0'] using hr 0
  have e1 : (C.map rot).run 1 = rot (C.run 1) := by simpa [h1'] using hr 1
  refine ⟨hS, ?_, fun u hu => ?_, ?_⟩
  · rw [e0, h0]
    exact rot_start_pt y
  · obtain ⟨v, hv⟩ := hφs ⟨u, hu⟩
    have e : (φ v : ℝ) = u := congrArg Subtype.val hv
    obtain ⟨z, -, hz⟩ := hb v v.2
    refine ⟨-Complex.I*z, by rw [← e, hr v, ← hz, N79_1Edge.rot_pt], ?_⟩
    simpa using im_of_pt_mem (hz ▸ hc v v.2)
  · rw [← rot_image_halfD, e1]
    rintro ⟨q, hq, e⟩
    exact h1 (N79_1Edge.injective_rot e ▸ hq)

/-- **`LowLine`**: one line of angle 0 from a real height in a real half disc. -/
theorem lowLine (p : PairParameters) (hp : p.good) : LowLine p :=
  fun _ hI _ _ _ hε h2 hy hleg => line_at hp hI.1 hε h2 hy hleg

end IGBlueprint.Lib.N79_1Dmc
