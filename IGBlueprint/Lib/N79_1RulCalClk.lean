import IGBlueprint.Lib.N79_1RulCalLin
import IGBlueprint.Lib.N79_1RulBasRep
import IGBlueprint.Lib.N79_1RulOrdGrf

/-!
# Node 79.1, `CalStep`: a piece of a graph line on an edge line has a clock along the path of a stage

`Runs`: over the times in `[a,b)` the graph line is the quarter turn of the path of the stage `Y`, moved to the root `-y`, inside the half disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N79_1Pos (subarc_eq)
open IGBlueprint.Lib.N79_1Edge (halfD rot)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf edgeLine_rot)

attribute [-instance] curveTopology

/-- The clock of the image of a simple curve, with its continuity. -/
theorem image_clock {L : Curve} (hL : L.Simple) {f : SphereMap} (hf : Continuous f) (hi : Function.Injective f) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ g 1 = 1 ∧ ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, (L.map f).run x = f (L.run (g x)) := by
  obtain ⟨h1, h2, -⟩ := ExtWangWuLevel.map_simple hL hf hi
  obtain ⟨g, g0, g1, gc, gm, gt, gr, -⟩ := N79_1Nest.change_of_time (F := (L.map f).run) (G := f ∘ L.run) zero_le_one zero_le_one
    (N79_1Nest.continuousOn_run _ _) h1 (hf.comp_continuousOn (N79_1Nest.continuousOn_run L _)) (fun x hx y hy e => hL hx hy (hi e))
    (by rw [image_comp]; exact N30_2Trace.trace_map L hf) h2
  exact ⟨g, g0, g1, gc, gm, gt, fun x hx => (gr x hx).symm⟩

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c ε y : ℝ} {h : Fld I.window} {A : Curve} {a b : ℝ}

/-- The graph line runs along the path of the stage, turned and moved. -/
structure Runs (A : Curve) (Y : Stage) (c ε y a b : ℝ) (κ : ℝ → ℝ) : Prop where
  cont : ContinuousOn κ (Ico a b)
  mono : StrictMonoOn κ (Ico a b)
  time : ∀ r ∈ Ico a b, κ r ∈ Ico (0:ℝ) 1
  pos : ∀ r ∈ Ico a b, N79_1Cross.ext A r = -Complex.I * (value (Y.path.run (κ r)) + ((-y : ℝ) : ℂ))
  near : ∀ r ∈ Ico a b, 0 ≤ (value (Y.path.run (κ r))).im ∧ ‖value (Y.path.run (κ r)) + ((-y : ℝ) : ℂ) + c‖ < ε

theorem exists_runs (hA : A.Simple) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hE : Edged p I s c ε y (I.edgeField p h c ε))
    (hs : (A.part a b).subarc (I.edgeLine p s c ε y h)) :
    ∃ (g : HField) (Y : Stage) (κ : ℝ → ℝ), restrictField (halfDisc c ε) g = I.edgeField p h c ε ∧
      Held p.q (-y) (pathAngle p s) g Y ∧ Runs A Y c ε y a b κ := by
  obtain ⟨g, Y, e1, hY, e2, hin⟩ := hE
  refine ⟨g, Y, ?_⟩
  rw [edgeLine_rot hin] at hs
  set M := lineIn p I s c ε y (I.edgeField p h c ε) with hM
  set L := Y.path.map (translate ((-y : ℝ) : ℂ)) with hL
  set T := L.firstTime (halfD c ε)ᶜ with hT
  have hTI : T ∈ unitInterval := N37_3.firstTime_mem L (halfD c ε)ᶜ
  have hrun : ∀ s ∈ unitInterval, M.run s = L.run (T * s) := fun s hs => by rw [e2]; exact N1_1.part_run L hTI hs
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    have h1 : M.run 0 = M.run 1 := by rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, ← h, zero_mul, zero_mul]
    exact zero_ne_one (hin.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  have hMr : (M.map rot).Simple := (ExtWangWuLevel.map_simple hin.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot).1
  obtain ⟨u, v, u0, uv, v1, huv⟩ := subarc_eq hA ha hab hb.le hs
  obtain ⟨g₀, a0, b0, c0, m0, t0, r0, -⟩ := N79_1Nest.change_of_time (F := A.run) (G := (M.map rot).run) hab.le uv.le
    (N79_1Nest.continuousOn_run _ _) (hA.mono (Icc_subset_Icc ha hb.le)) (N79_1Nest.continuousOn_run _ _) (hMr.mono (Icc_subset_Icc u0 v1))
    (by rw [← N15_1.trace_part A ha hab.le hb.le, ← N15_1.trace_part _ u0 uv.le v1, huv])
    (by rw [← N1_1J.part_start A a b, ← huv, N1_1J.part_start])
  obtain ⟨g₁, -, b1, c1, m1, t1, r1⟩ := image_clock hin.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot
  obtain ⟨g₂, -, b2, c2, m2, t2, r2⟩ := image_clock hY.simple (N30_2Trace.continuous_translate _) (HalfDiscLine.translate_injective ((-y : ℝ) : ℂ))
  have i0 : MapsTo g₀ (Ico a b) (Ico 0 1) := fun r hr =>
    ⟨u0.trans (t0 ⟨hr.1, hr.2.le⟩).1, (b0 ▸ m0 ⟨hr.1, hr.2.le⟩ ⟨hab.le, le_rfl⟩ hr.2).trans_le v1⟩
  have i1 : MapsTo g₁ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(t1 ⟨ht.1, ht.2.le⟩).1, b1 ▸ m1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have i2 : MapsTo g₂ (Ico 0 1) (Ico 0 1) := fun t ht => ⟨(t2 ⟨ht.1, ht.2.le⟩).1, b2 ▸ m2 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have iT : MapsTo (fun t => T * t) (Ico 0 1) (Ico 0 1) := fun t ht => ⟨mul_nonneg hTI.1 ht.1, (mul_le_of_le_one_left ht.1 hTI.2).trans_lt ht.2⟩
  have hsub : Ico (0:ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have key : ∀ r ∈ Ico a b, ∃ ζ : ℂ, value (Y.path.run (g₂ (T * g₁ (g₀ r)))) + ((-y : ℝ) : ℂ) = ζ ∧ 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε ∧
      N79_1Cross.ext A r = -Complex.I * ζ := fun r hr => by
    have h1 := i1 (i0 hr)
    obtain ⟨ζ, ⟨z1, z2⟩, z3⟩ := hin.live _ h1
    have h2 : L.run (T * g₁ (g₀ r)) = pt ζ := (hrun _ (hsub h1)).symm.trans z3.symm
    have h3 := (r2 _ (hsub (iT h1))).symm.trans h2
    have h4 : (M.map rot).run (g₀ r) = A.run r := r0 r ⟨hr.1, hr.2.le⟩
    rw [r1 _ (hsub (i0 hr)), ← z3, N79_1Edge.rot_pt] at h4
    have hne := hY.finite _ (i2 (iT h1))
    refine ⟨ζ, ?_, z1, z2, ?_⟩
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hw] at h3 ⊢
      exact OnePoint.coe_injective h3
    · rw [Graph.ext_mid ⟨ha.trans hr.1, hr.2.le.trans hb.le⟩, ← h4]; rfl
  refine ⟨fun r => g₂ (T * g₁ (g₀ r)), e1, hY, ?_, ?_, fun r hr => i2 (iT (i1 (i0 hr))), fun r hr => ?_, fun r hr => ?_⟩
  · refine c2.comp (continuousOn_const.mul (c1.comp (c0.mono Ico_subset_Icc_self) fun r hr => hsub (i0 hr))) fun r hr => hsub (iT (i1 (i0 hr)))
  · intro r hr r' hr' hrr
    exact m2 (hsub (iT (i1 (i0 hr)))) (hsub (iT (i1 (i0 hr')))) (mul_lt_mul_of_pos_left (m1 (hsub (i0 hr)) (hsub (i0 hr'))
      (m0 (Ico_subset_Icc_self hr) (Ico_subset_Icc_self hr') hrr)) hT0)
  · obtain ⟨ζ, z1, -, -, z4⟩ := key r hr
    rw [z4, ← z1]
  · obtain ⟨ζ, z1, z2, z3, -⟩ := key r hr
    refine ⟨?_, by rw [z1]; exact z3⟩
    have := congrArg Complex.im z1
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
    rw [this]; exact z2

end IGBlueprint.Lib.N79_1RulCal
