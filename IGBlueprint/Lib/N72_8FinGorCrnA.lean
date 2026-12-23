import IGBlueprint.Lib.N72_8FinGorDefs
import IGBlueprint.Lib.N72_7FinCrtEnd
import IGBlueprint.Lib.N72_6FinCarWlk

/-!
# Node 72.8, `GoCorner`: the edge walk of a corner

`Edge`: the walk `A` which starts on the wall, runs down to the corner `-1` at the time `v₀`, and goes on; the chart `f` carries it to the bank `X`. `edge_of`: a corner whose field
passes the moved tests of `hitWalk` has it (the construction of `corner_visit` in N72_7FinCrtEnd).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_6Fin.Car (chart_facts)
open IGBlueprint.Lib.N72_7Fin

/-- **The edge walk of a corner.** -/
structure Edge (C : Set Sample) (p : ConeProfile) (x : DiskPair) (X : Curve) (t t₀ h : ℝ) (f : SphereMap) (a : ℂ → ℝ) (A : Curve) (G : HField) (l v₀ w r : ℝ) : Prop where
  op : IsOpen (f '' half)
  sub : f '' half ⊆ half
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  fin : ∀ y ∈ closure half, f y ≠ pole
  cone : InjOn coneProjection (f '' half)
  diff : DifferentiableOn ℂ (localCoord f) H
  at_ : f (realPt (-1)) = realPt t₀
  lift : Lift H (localCoord f) a
  arc : ∀ y : ℝ, y < -1 → ∃ q : ℝ, f (realPt y) = realPt q ∧ p.coverHeight q = h
  flat : ∀ y : ℝ, y < -1 → Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0)
  wall : ∀ y : ℝ, -1 < y → f (realPt y) ∉ range realPt
  simple : A.Simple
  chord : halfChord A
  hv : v₀ ∈ Ioo (0 : ℝ) 1
  hw : w ∈ Ioo v₀ 1
  hl : l ∈ Ioo (0 : ℝ) t
  hr : r ∈ Ioo t 1
  line : A.part 0 v₀ = linePiece 0 (-1)
  before : (A.part 0 v₀).map f = X.part l t
  after : (A.part v₀ w).map f = X.part t r
  fld : restrictField wallWin G = restrictField wallWin (passageField p x f a)
  hit : Hit C (dual p.K) (π / 2) (clean (edgeSteps (dual p.K) h)) (shift G (π / 2 * chi (dual p.K))) A .left v₀ (-1)

variable {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField} {C : Set Sample}

/-- **A corner has an edge walk.** -/
theorem edge_of (hC : Corner p (MovedTests (hitWalk C (dual p.K)) (dual p.K)) x X t t₀ Φ U a h G) :
    ∃ f a A G l v₀ w r, Edge C p x X t t₀ h f a A G l v₀ w r := by
  obtain ⟨y0, ysub, G', hG', eG, Rs, Rh, eR⟩ := hC.mem.2 h rfl rfl
  set R := (Outward.result (dual p.K) (edgeSteps (dual p.K) h) edgePlan G').state.past with hR
  set Y := cornerWalk (dual p.K) h G with hY
  set τ : SphereMap := translate ((-1 : ℝ) : ℂ) with hτ
  have τc : Continuous τ := N30_2Trace.continuous_translate _
  have hf : ContinuousOn (Φ ∘ tr1) (closure half) := hC.cont.comp tr1_cont.continuousOn tr1_cl
  have τs : (Y.map τ).start = realPt (-1) := by
    rw [N53_2Fin.start_map_on τc.continuousOn, y0]
    show pt (0 + ((-1 : ℝ) : ℂ)) = pt _; rw [zero_add]
  have hj : (linePiece 0 (-1)).finish = (Y.map τ).start := by rw [τs, line_finish]
  obtain ⟨v₀, hv₀, s1, s2⟩ := N60_4Fin.join_split hj
  rw [← eR] at s1 s2
  have Rv : R.run v₀ = realPt (-1) := by rw [← N60_4Fin.part_finish R 0 v₀, s1, line_finish]
  have hv0 : 0 < v₀ := hv₀.1.lt_of_ne fun e => by
    rw [← e, show R.run 0 = pt 0 from Rh.1] at Rv
    have := real_inj (show realPt 0 = realPt (-1) from Rv); norm_num at this
  have hv1 : v₀ < 1 := hv₀.2.lt_of_ne fun e => by
    rw [e, show R.run 1 = pole from Rh.2.1] at Rv; exact OnePoint.infty_ne_coe _ Rv
  have Yf : (Y.map τ).finish = pole := by rw [← s2, N60_4Fin.part_finish]; exact Rh.2.1
  have hYne : Y.run 1 ≠ Y.run 0 := fun e => by
    have e1 : τ Y.finish = τ Y.start := congrArg τ e
    rw [← N63_6Fin.finish_mapK τc.continuousOn, ← N53_2Fin.start_map_on τc.continuousOn, Yf, τs] at e1
    exact OnePoint.infty_ne_coe _ e1
  obtain ⟨l, hl, hdown⟩ := hC.down
  obtain ⟨σ, hσ, hσO, r, hr, haway⟩ := hC.away
  obtain ⟨γ₂, T₂⟩ := N72_5Fin.exists_tl (R := Y) (c := 0) (f := τ) ⟨le_rfl, zero_lt_one⟩ hYne τc.continuousOn (N5_2L.translate_injective _).injOn
  rw [part_all] at T₂
  obtain ⟨γ₁, T₁⟩ := N72_5Fin.exists_tl (R := R) (c := v₀) (f := id) ⟨hv0.le, hv1⟩ (by
    rw [show R.run 1 = pole from Rh.2.1, show R.run 0 = pt 0 from Rh.1]; exact OnePoint.infty_ne_coe _) continuousOn_id (injOn_id _)
  rw [s2, N1_1.map_id] at T₁
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
  have g0 : 0 < γ₂ σ := by rw [← T₂.zero]; exact T₂.mono i0 hσI hσ.1
  have g1 : γ₂ σ < 1 := by rw [← T₂.one]; exact T₂.mono hσI i1 hσ.2
  have j0 : v₀ ∈ Icc v₀ 1 := ⟨le_rfl, hv1.le⟩
  obtain ⟨w, hw, ew⟩ : ∃ w ∈ Icc v₀ 1, γ₁ w = γ₂ σ := by
    have := intermediate_value_Icc hv1.le T₁.cont
    rw [T₁.zero, T₁.one] at this
    exact this ⟨g0.le, g1.le⟩
  have w0 : v₀ < w := hw.1.lt_of_ne fun e => by rw [← e, T₁.zero] at ew; exact g0.ne ew
  have w1 : w < 1 := hw.2.lt_of_ne fun e => by rw [e, T₁.one] at ew; exact g1.ne ew.symm
  have piece : R.part v₀ w = (Y.part 0 σ).map τ := by
    have h1 := T₁.part v₀ j0 w hw
    have h2 := T₂.part 0 i0 σ hσI
    rw [T₁.zero, ew, N1_1.map_id] at h1
    rw [T₂.zero] at h2
    exact h1.symm.trans h2
  have Ysub : (Y.part 0 σ).trace ⊆ closure half := by
    rw [N15_1.trace_part Y le_rfl hσ.1.le hσ.2.le]
    rintro _ ⟨u, hu, rfl⟩; exact ysub ⟨u, ⟨hu.1, hu.2.trans hσ.2.le⟩, rfl⟩
  have eΦ : (Φ ∘ tr1) ∘ τ = Φ := funext fun y => congrArg Φ (tr1_back y)
  have e2 : (R.part v₀ w).map (Φ ∘ tr1) = X.part t r := by
    rw [piece, N67_1Fin.map_map' τc.continuousOn (hf.mono (by rintro _ ⟨y, hy, rfl⟩; exact N47_2Fin.Pie.tr_cl _ (Ysub hy))), eΦ]
    exact haway
  have e1 : (R.part 0 v₀).map (Φ ∘ tr1) = X.part l t := by rw [s1, wall_shift hC.cont]; exact hdown
  -- the description at the corner
  obtain ⟨A, T, c, hT, hc, q1, q2, hA, hA0, hA1, hAs, hit⟩ := hG' 0 (by simp [edgePlan]) (π / 2) fun i hi => edge_angle i (by simpa using hi)
  rw [← hR] at q1
  have eT : T = 1 := hA (hc.1.trans hc.2 |> fun h => ⟨h, hT.2⟩) i1 (by
    rw [show A.run 1 = pole from hA1, ← N60_4Fin.part_finish A 0 T, ← q1]; exact Rh.2.1)
  have eA : A = R := by rw [q1, eT, part_all]
  subst eT
  have ec : c = 0 := by
    have h1 : A.run c = A.run 0 := by
      have h2 : A.part 0 c = A.part 0 0 := by rw [← q2, List.take_zero, nil_past, part_nil]; exact congrArg _ hA0.symm
      rw [← N60_4Fin.part_finish A 0 c, h2, N60_4Fin.part_finish]
    exact hA ⟨hc.1, hc.2⟩ i0 h1
  have shr : ∀ y : ℝ, (Φ ∘ tr1) (realPt y) = Φ (realPt (y + 1)) := fun y => by
    show Φ (tr1 (pt y)) = _; rw [tr1_pt]; show Φ (pt _) = Φ (pt _); push_cast; rfl
  have hch : ChordChart (Φ ∘ tr1) U ((Φ ∘ tr1) (pt 0)) ((Φ ∘ tr1) pole) := ⟨shift_ext hC, rfl, rfl⟩
  have him : (Φ ∘ tr1) '' half = U := hch.1.1.2.2.1.image_eq
  refine ⟨Φ ∘ tr1, fun z => a (z + 1), R, G', l, v₀, w, r, by rw [him]; exact hch.1.1.2.1.1, by rw [him]; exact hC.sub, hf,
    hC.inj.comp (N5_2L.translate_injective _).injOn tr1_cl, fun y hy => hC.fin _ (tr1_cl hy), by rw [him]; exact hC.cone, (chart_facts hch hC.sub).2.1, ?_, shift_lift hC,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, Rs, Rh, ⟨hv0, hv1⟩, ⟨w0, w1⟩, hl, hr, s1, e1, e2, by rw [eG]; exact shift_field hC, ?_⟩
  · rw [shr, neg_add_cancel]; exact hC.at_zero
  · obtain ⟨q, k1, -, k2⟩ := hC.arc (y + 1) (by linarith)
    exact ⟨q, by rw [shr]; exact k1, k2⟩
  · refine (hC.flat (y + 1) (by linarith)).2.comp (f := fun z : ℂ => z + 1) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => z + 1) (𝓝 (y : ℂ)) (𝓝 ((y : ℂ) + 1)) := (continuous_id.add continuous_const).tendsto _
      push_cast
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using up_one hz
  · rw [shr]; exact hC.wall _ (by linarith)
  · rw [← eA]
    exact hit v₀ ⟨by rw [ec]; exact hv0, hv1⟩ .left (-1) (by rw [eA]; exact Rv) (by simp [Side.sign])

end IGBlueprint.Lib.N72_8Fin
