import IGBlueprint.Lib.N65_3FinSyn
import IGBlueprint.Lib.N65_3FinFit
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N64_4FinCrv

/-!
# Node 65.3: the new part follows the stem up to the joint

`stem_comes`: if the arrival has one chord only and lands on the side of the stage, then the new matching part, seen below the cover, is the image of
the stem in the chart of the fusion up to the joint, and the landing point is the foot.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The inclusion and the chart of the fusion below the covers. -/
theorem upp_out {d : Fusion} (h : glue d) {x : Sph} (hx : x ∈ closure half) :
    coverOut d.u (upp d x) = N64_3Fin.outChart d (coverOut Complex.I ((Fusion.side d).toRight x)) := by
  have h5 := (emb h).2.2.2.2.2.2.2.2 (N63_6Fin.toRight_cl (Fusion.side d) hx)
  exact congrArg exchange (show coverIn d.u (inclusion d ((Fusion.side d).toRight x)) = Fusion.chart d (coverOut Complex.I ((Fusion.side d).toRight x)) from h5)

theorem orient_right (s : Side) : s.orient .right = s := by cases s <;> rfl

theorem stem_comes {d : Fusion} (h : glue d) (hR : Rooted d) {a : Arrival} (hk : N64_4Fin.Known d.K (Fusion.side d) (Fusion.side d) a (intrinsic d (Fusion.side d)))
    (ez : -(a.z)⁻¹ = Complex.I) (hc : a.chosen = Fusion.side d) (h0 : a.turns = 0) :
    coverOut Complex.I ((Fusion.side d).toRight (foot d)) = realPt a.x ∧
    ∃ ν : ℝ → ℝ, ContinuousOn ν (Icc 0 1) ∧ StrictMonoOn ν (Icc 0 1) ∧ ν 1 = 1 ∧ MapsTo ν (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, coverOut d.u ((newPart d .right).run t) = N64_3Fin.outChart d (a.stem.run (ν t)) := by
  set s := Fusion.side d with hs
  set Z := intrinsic d s with hZ
  obtain ⟨t₀, ht₀, v₀, e1, e2, e3, e4, e5, σ, s1, s2, s3, s4, s5⟩ := stem_time hk h0
  rw [hc] at e2 e5
  rw [ez] at e4 s5
  have hl := (N64_4Fin.liftStep _ _ _ _ _ hk).near h0 v₀ (by rw [hc]; exact e2) e3
  rw [hc] at hl
  have hf := N64_4Fin.foot_eq hk.arm e2 e3 hl e5
  have ear : rootedArm d .right = Z.map s.toRight := by
    show (intrinsic d ((Fusion.side d).orient .right)).map _ = _
    rw [orient_right]
  have hrun : ∀ t, (rootedArm d .right).run t = s.toRight (Z.run t) := fun t => by rw [ear]; exact N64_4Fin.run_toRight s Z t
  have ef : s.toRight (foot d) = realPt v₀ := by
    rw [← hf]
    show s.toRight ((rootedArm d .right).run ((rootedArm d .right).firstTime _)) = _
    rw [ear]; rfl
  obtain ⟨r1, -, -, r4⟩ := root_arm hR .right
  have hb := before_mem h .right
  have hq : matchTime d = t₀ := by
    refine r1 ⟨hb.1.le, hb.2⟩ ⟨ht₀.1.le, ht₀.2⟩ ?_
    rw [hrun t₀, e1, ← ef, N1_1.toRight_invol]; rfl
  refine ⟨by rw [ef]; exact e4, ?_⟩
  obtain ⟨χ, h3, -⟩ := new_trk h hR .right
  have hb' : beforeFoot d .right = t₀ := hq
  rw [hb'] at h3
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := inv_clock ht₀.1.le h3.cont h3.mono
  rw [h3.left, h3.right] at k1 k2 k5
  rw [h3.right] at k4
  have km : MapsTo κ (Icc 0 1) (Icc 0 t₀) := fun t ht => (k5 t ht).1
  refine ⟨σ ∘ κ, s1.comp k1 km, s2.comp k2 km, by show σ (κ 1) = 1; rw [k4, s3], s4.comp km, fun t ht => ?_⟩
  have h6 := h3.run _ (km ht)
  rw [(k5 t ht).2] at h6
  have h7 : κ t ∈ Icc (0:ℝ) 1 := ⟨(km ht).1, (km ht).2.trans ht₀.2⟩
  rw [h6, upp_out h (r4 ⟨_, h7, rfl⟩), hrun, N1_1.toRight_invol]
  exact congrArg _ (s5 _ (km ht))

end IGBlueprint.Lib.N65_3Fin
