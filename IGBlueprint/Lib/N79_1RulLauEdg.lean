import IGBlueprint.Lib.N79_1RulCalClk
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N5_2FinD

/-!
# `EdgeFieldStep`: a line of the edge with its stage

`Rich`: the path of a stage with its absolute heights (`Held`), and for the same stage the regularity and the readings at all rational times.
`ae_rich_edge`: so almost every line of the edge is the quarter turn of such a path. `Goes`: the clock along the whole line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec ae_lineIn edge_transfer InHalf edgeLine_rot)
open IGBlueprint.Lib.N79_1RulCal (Held image_clock)
open IGBlueprint.Lib.N79_1Edge (rot)

attribute [-instance] curveTopology

variable {k : ℝ}

/-- A stage with everything which is used of a line of the edge. -/
structure Rich (k x θ : ℝ) (w : Word) (g : HField) (Y : Stage) : Prop where
  held : Held k x θ g Y
  ord : w.ordered
  reg : N42_1Fin.Reg w Y
  reads : ∀ (j : ℚ) (t : ℝ≥0), (j : ℝ).toNNReal = t → 0 < t → (t : ℝ≥0∞) < Y.life →
    Reads k (Y.reword w t) (Y.active k (fromRoot k x θ g) t)
  rides : ∃ τ : ℝ → ℝ≥0, N27_4Fin.Rides (boundaryPassage k 0 Y.path) Y.η Y.life τ ∧ ∀ r ∈ Ico (0 : ℝ) 1, Y.path.run r = pt (Y.η (τ r))

/-- **A line of a half-plane field, with its stage.** -/
theorem ae_rich (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ g ∂b.law, ∃ Y : Stage, Rich k x θ (b.word k x θ) g Y ∧ b.line k x θ g = Y.path.map (translate (x : ℂ)) := by
  have := N42_1Fin.prob_law hk hb
  obtain ⟨S, hS, -⟩ := rigidStep hk
  obtain ⟨E, -, e1, e2⟩ := stageStepD hk S hS
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, hlaw', -⟩ := N5_2Fin.flow_stage hk.1 hF
  have hP : PathOf k (b.word k x θ) b.law h' fun g => (X g).path := by
    have h1 := N4_1.aemeasurable_pathPair hk.1 hw.1
    refine ⟨AEMeasurable.comp_aemeasurable (g := fun a : Stage × HField => (a.1.path, a.2)) (by rw [hlaw.2]; exact h1) hlaw.1, ?_⟩
    unfold paired
    rw [← hlaw.2]
    exact (AEMeasurable.map_map_of_aemeasurable (by rw [hlaw.2]; exact h1) hlaw.1).symm
  have h2 := N79_1PosSta.ae_graph hk hw
  rw [← (N79_1Clo.moved_law hk hb hw).2] at h2
  have h1 := e1 _ hw
  rw [← hlaw.2] at h1
  have a1 := ae_reads hk.1 hw.1
  rw [← hlaw.2] at a1
  have a2 := N40_1Fin.ae_reg hk hw
  rw [← hlaw'.2] at a2
  filter_upwards [ae_of_ae_map hlaw.1 h1, N6_3Fin.ae_graph hk.1 hw.1 hP, ae_of_ae_map (N79_1Clo.moved_law hk hb hw).1 h2,
    ae_of_ae_map hlaw.1 a1, ae_of_ae_map hlaw'.1 a2] with g g1 g2 g3 g5 g6
  have he : fromRoot k x θ g = h' g := N27_4Fin.translate_eq (hT g)
  have hG := (e2 _ g1).toStageGoodC.toStageGood
  have g4 : graphPath k (b.word k x θ) (fromRoot k x θ g) = (X g).path := by rw [he]; exact g2
  refine ⟨X g, ⟨⟨g4 ▸ g3.1, hG.start, hG.upper, hG.finite, hG.leaves, by rw [he]; exact hG.banked⟩, hw.1, g6.1,
    fun j t hj ht0 ht => by rw [he]; exact g5 j t hj ht0 ht, ?_⟩, by rw [← g4]; rfl⟩
  exact stage_clock g6.1 g6.2 k

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c ε y : ℝ}

/-- The edge line is a stopped line of a half-plane field which is the field of the strip in the half disc. -/
def RichEdged (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (f : Fld (halfDisc c ε)) : Prop :=
  ∃ (g : HField) (Y : Stage), restrictField (halfDisc c ε) g = f ∧ Rich p.q (-y) (pathAngle p s) (edgeWord p I s c ε y) g Y ∧
    lineIn p I s c ε y f = (Y.path.map (translate ((-y : ℝ) : ℂ))).through (halfD c ε)ᶜ ∧ InHalf c ε y (lineIn p I s c ε y f)

theorem ae_rich_edge (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I s c ε y).ready) : ∀ᵐ h ∂I.gaussian p, RichEdged p I s c ε y (I.edgeField p h c ε) := by
  refine edge_transfer hI h0 hε ?_
  filter_upwards [ae_rich hp.1 (edgeSteps_spec p I c ε).1 hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g ⟨Y, g1, g2⟩ g3 g4
  exact ⟨g, Y, rfl, g1, by rw [g3, g2], g4⟩

/-- The line `A` of the edge runs along the path of the stage, turned and moved, in the clock `κ`. -/
structure Goes (A : Curve) (Y : Stage) (c ε y : ℝ) (κ : ℝ → ℝ) : Prop where
  zero : κ 0 = 0
  cont : ContinuousOn κ (Ico 0 1)
  mono : StrictMonoOn κ (Ico 0 1)
  time : ∀ r ∈ Ico (0 : ℝ) 1, κ r ∈ Ico (0:ℝ) 1
  pos : ∀ r ∈ Ico (0 : ℝ) 1, value (A.run r) = -Complex.I * (value (Y.path.run (κ r)) + ((-y : ℝ) : ℂ))
  near : ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ (value (Y.path.run (κ r))).im ∧ ‖value (Y.path.run (κ r)) + ((-y : ℝ) : ℂ) + c‖ < ε

/-- **The clock along the whole line of the edge** (as `N79_1RulCal.exists_runs`, for a given stage). -/
theorem exists_goes {k x θ : ℝ} {g : HField} {Y : Stage} (hY : Held k x θ g Y) {h : Fld I.window}
    (e2 : lineIn p I s c ε y (I.edgeField p h c ε) = (Y.path.map (translate ((-y : ℝ) : ℂ))).through (halfD c ε)ᶜ)
    (hin : InHalf c ε y (lineIn p I s c ε y (I.edgeField p h c ε))) : ∃ κ : ℝ → ℝ, Goes (I.edgeLine p s c ε y h) Y c ε y κ := by
  rw [edgeLine_rot hin]
  set M := lineIn p I s c ε y (I.edgeField p h c ε) with hM
  set L := Y.path.map (translate ((-y : ℝ) : ℂ)) with hL
  set T := L.firstTime (halfD c ε)ᶜ with hT
  have hTI : T ∈ unitInterval := N37_3.firstTime_mem L (halfD c ε)ᶜ
  have hrun : ∀ s ∈ unitInterval, M.run s = L.run (T * s) := fun s hs => by rw [e2]; exact N1_1.part_run L hTI hs
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    have h1 : M.run 0 = M.run 1 := by rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, ← h, zero_mul, zero_mul]
    exact zero_ne_one (hin.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  obtain ⟨g₁, a1, b1, c1, m1, t1, r1⟩ := image_clock hin.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot
  obtain ⟨g₂, a2, b2, c2, m2, t2, r2⟩ := image_clock hY.simple (N30_2Trace.continuous_translate _) (HalfDiscLine.translate_injective ((-y : ℝ) : ℂ))
  have i1 : MapsTo g₁ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(t1 ⟨ht.1, ht.2.le⟩).1, b1 ▸ m1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have i2 : MapsTo g₂ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(t2 ⟨ht.1, ht.2.le⟩).1, b2 ▸ m2 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have iT : MapsTo (fun t => T * t) (Ico 0 1) (Ico 0 1) := fun t ht => ⟨mul_nonneg hTI.1 ht.1, (mul_le_of_le_one_left ht.1 hTI.2).trans_lt ht.2⟩
  have hsub : Ico (0:ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have key : ∀ r ∈ Ico (0:ℝ) 1, ∃ ζ : ℂ, value (Y.path.run (g₂ (T * g₁ r))) + ((-y : ℝ) : ℂ) = ζ ∧ 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε ∧
      value ((M.map rot).run r) = -Complex.I * ζ := fun r hr => by
    have h1 := i1 hr
    obtain ⟨ζ, ⟨z1, z2⟩, z3⟩ := hin.live _ h1
    have h2 : L.run (T * g₁ r) = pt ζ := (hrun _ (hsub h1)).symm.trans z3.symm
    have h3 := (r2 _ (hsub (iT h1))).symm.trans h2
    have hne := hY.finite _ (i2 (iT h1))
    refine ⟨ζ, ?_, z1, z2, ?_⟩
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hw] at h3 ⊢
      exact OnePoint.coe_injective h3
    · rw [r1 _ (hsub hr), ← z3, N79_1Edge.rot_pt]; rfl
  refine ⟨fun r => g₂ (T * g₁ r), by simp only [a1, mul_zero, a2], ?_, ?_, fun r hr => i2 (iT (i1 hr)), fun r hr => ?_, fun r hr => ?_⟩
  · exact c2.comp (continuousOn_const.mul (c1.mono hsub)) fun r hr => hsub (iT (i1 hr))
  · intro r hr r' hr' hrr
    exact m2 (hsub (iT (i1 hr))) (hsub (iT (i1 hr'))) (mul_lt_mul_of_pos_left (m1 (hsub hr) (hsub hr') hrr) hT0)
  · obtain ⟨ζ, z1, -, -, z4⟩ := key r hr
    rw [z4, ← z1]
  · obtain ⟨ζ, z1, z2, z3, -⟩ := key r hr
    refine ⟨?_, by rw [z1]; exact z3⟩
    have := congrArg Complex.im z1
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
    rw [this]; exact z2

end IGBlueprint.Lib.N79_1Rul.Lau
