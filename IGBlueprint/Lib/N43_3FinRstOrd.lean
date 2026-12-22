import IGBlueprint.Lib.N43_3FinRstDefs
import IGBlueprint.Lib.N43_3FinRstLoc

/-!
# Node 43.3, the restart: the clock of the ray on the two sides of the slit

The slit chart `F` runs the first arc backwards on `[0, seed]` and forwards on `[seed, other]`. `side_time`: on each of the two
open sides, `F t` is the position of the ray at a live time, and the points between the seed and `t` are earlier positions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N17_2Rev (revRaw)
local notation "QH" => QuantumZipper.H

/-! ### Matched curves -/

/-- **Matched curves** cover the same points before and after a pair of matched points. -/
theorem match_all {p g : RawCurve} (hm : matchCost p g = 0) (hi : Function.Injective g) (u : I) :
    ∃ v : I, g v = p u ∧ (∀ u' ≤ u, ∃ v' ≤ v, g v' = p u') ∧ ∀ u', u ≤ u' → ∃ v', v ≤ v' ∧ g v' = p u' := by
  obtain ⟨v, h1, -, h2⟩ := N37_3Ed.exists_match2 hm u
  have hm' : matchCost (revRaw p) (revRaw g) = 0 :=
    le_antisymm ((N17_2Rev.matchCost_revRaw_le p g).trans hm.le) (CurveBorel.matchCost_nonneg _ _)
  obtain ⟨w, h3, -, h4⟩ := N37_3Ed.exists_match2 hm' (unitInterval.symm u)
  have h5 : unitInterval.symm w = v := hi (by
    rw [h1]
    have h6 : g (unitInterval.symm w) = p (unitInterval.symm (unitInterval.symm u)) := h3
    rwa [unitInterval.symm_symm] at h6)
  refine ⟨v, h1, h2, fun u' hu' => ?_⟩
  obtain ⟨w', hw', h7⟩ := h4 (unitInterval.symm u') (unitInterval.symm_le_symm.2 hu')
  refine ⟨unitInterval.symm w', ?_, ?_⟩
  · rw [← h5]; exact unitInterval.symm_le_symm.2 hw'
  · have h8 : g (unitInterval.symm w') = p (unitInterval.symm (unitInterval.symm u')) := h7
    rwa [unitInterval.symm_symm] at h8

/-- The segment from `x` to `y` as a raw curve. -/
def lineSeg (x y : ℝ) : RawCurve := ⟨fun u => realPt (x + u * (y - x)), by
  exact OnePoint.continuous_coe.comp (by fun_prop)⟩

theorem linePiece_seg (x y : ℝ) : linePiece x y = Curve.ofRaw (lineSeg x y) := N17_2Chart.ofFun_eq fun _ => rfl

theorem rev_seg (x y : ℝ) : revRaw (lineSeg x y) = lineSeg y x := by
  refine ContinuousMap.ext fun u => ?_
  show realPt (x + ((unitInterval.symm u : I) : ℝ) * (y - x)) = realPt (y + u * (x - y))
  congr 1
  rw [unitInterval.coe_symm_eq]; ring

theorem seg_mem (x y : ℝ) (u : I) : lineSeg x y u ∈ closure half := by
  show pt ((x + u * (y - x) : ℝ) : ℂ) ∈ _
  exact N4_5.pt_mem_closure_half (by simp)

/-- The image of the segment under the chart. -/
def segF (f : SphereMap) (hf : ContinuousOn f (closure half)) (x y : ℝ) : RawCurve :=
  N17_2Chart.comp f (lineSeg x y) hf (seg_mem x y)

theorem linePiece_map (f : SphereMap) (hf : ContinuousOn f (closure half)) (x y : ℝ) :
    (linePiece x y).map f = Curve.ofRaw (segF f hf x y) := by
  rw [linePiece_seg]
  exact N17_2Chart.map_ofRaw isClosed_closure.isCompact (seg_mem x y) hf

/-! ### The two sides -/

variable {l : ArmSlit} {c : Curve} {z : ℂ} {γ : Ray} {x : ℝ}

/-- The end of the side `d` of the slit: the left side of the ray ends at the second access, the right one at `0`. -/
def ArmSlitEnd (l : ArmSlit) (d : Side) : ℝ := d.select l.other 0

/-- The segment runs along the arc, on both sides. -/
theorem match_side (hg : Good l c) {g : RawCurve} (hc : c = Curve.ofRaw g) (d : Side) :
    matchCost (segF l.f hg.1.2 l.seed (ArmSlitEnd l d)) g = 0 := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h2, h3⟩ := hg
  cases d
  · refine IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq ?_
    rw [← linePiece_map, ← hc]; exact h3
  · have h4 : matchCost (segF l.f h1.2 0 l.seed) (revRaw g) = 0 := by
      refine IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq ?_
      rw [← linePiece_map, h2, hc, N17_2Rev.rev_ofRaw]
    have h5 := le_antisymm ((N17_2Rev.matchCost_revRaw_le _ _).trans h4.le) (CurveBorel.matchCost_nonneg _ _)
    have e1 : revRaw (revRaw g) = g := ContinuousMap.ext fun u => by
      rw [N17_2Rev.revRaw_apply, N17_2Rev.revRaw_apply, unitInterval.symm_symm]
    have e2 : revRaw (segF l.f h1.2 0 l.seed) = segF l.f h1.2 l.seed 0 := ContinuousMap.ext fun u => by
      show l.f (revRaw (lineSeg 0 l.seed) u) = l.f (lineSeg l.seed 0 u)
      rw [rev_seg]
    rw [e1, e2] at h5
    exact h5

/-- The point of the side `d` at the parameter `u`. -/
def sidePt (l : ArmSlit) (d : Side) (u : ℝ) : ℝ := l.seed + u * (ArmSlitEnd l d - l.seed)

/-- **The clock on the sides**, given that the chart is not constant near the seed and near the ends. -/
theorem side_time (hg : Good l c) (hr : Run z γ c x) (hz : z ∈ H)
    (hv : ∀ y : ℂ, 0 ≤ y.im → l.f (pt y) = pt (localCoord l.f y)) (d : Side)
    (hns : ∀ u ∈ Ioo (0 : ℝ) 1, ¬ ∀ u' ∈ Icc 0 u, localCoord l.f (sidePt l d u') = z)
    (hne : ∀ u ∈ Ioo (0 : ℝ) 1, ¬ ∀ u' ∈ Icc u 1, localCoord l.f (sidePt l d u') = x) :
    localCoord l.f l.seed = z ∧ localCoord l.f (ArmSlitEnd l d) = x ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Alive (around hWin z) γ, localCoord l.f (sidePt l d u) = N43_1Fin.pos hWin z γ r ∧
        ∀ u' ∈ Icc 0 u, localCoord l.f (sidePt l d u') = z ∨ ∃ r' ≤ r, localCoord l.f (sidePt l d u') = N43_1Fin.pos hWin z γ r' := by
  obtain ⟨φ, E, hw, hclk, hc, hinj⟩ := hr.walk
  set X := N43_1Fin.pos hWin z γ with hX
  set g := whole z X (realPt x) φ hw with hgd
  have hm := match_side hg hc d
  have hp : ∀ u : I, segF l.f hg.1.2 l.seed (ArmSlitEnd l d) u = pt (localCoord l.f (sidePt l d u)) := fun u =>
    hv _ (by simp)
  have hg0 : ∀ v : I, (v : ℝ) = 0 → g v = pt z := fun v h => by
    show whl z X (realPt x) φ v = _
    rw [h, whl_zero]
  have hg1 : ∀ v : I, (v : ℝ) = 1 → g v = pt (x : ℂ) := fun v h => by
    show whl z X (realPt x) φ v = _
    rw [h, whl_one]; rfl
  have hgm : ∀ v : I, (v : ℝ) ∈ Ioo (0 : ℝ) 1 → g v = pt (X (φ v)) := fun v h => whl_mid h
  have hzx : z ≠ (x : ℂ) := fun h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1; simp at h1
  -- the point `0` of `g` is only met at the seed
  have hzero : ∀ u : I, ∀ v : I, g v = segF l.f hg.1.2 l.seed (ArmSlitEnd l d) u →
      (∀ u' ≤ u, ∃ v' ≤ v, g v' = segF l.f hg.1.2 l.seed (ArmSlitEnd l d) u') → (v : ℝ) = 0 →
      ∀ u' ∈ Icc (0 : ℝ) u, localCoord l.f (sidePt l d u') = z := fun u v h1 h2 h3 u' hu' => by
    obtain ⟨v', hv', h4⟩ := h2 ⟨u', hu'.1, hu'.2.trans u.2.2⟩ hu'.2
    have h5 : (v' : ℝ) = 0 := le_antisymm ((show (v' : ℝ) ≤ v from hv').trans h3.le) v'.2.1
    rw [hg0 v' h5, hp] at h4
    exact (OnePoint.coe_injective h4).symm
  have h00 : localCoord l.f l.seed = z := by
    obtain ⟨v, h1, -, h2⟩ := match_all hm hinj 0
    -- the seed is matched with the start since it is the start of the arc
    have h3 : (segF l.f hg.1.2 l.seed (ArmSlitEnd l d)) 0 = g 0 := by
      have h4 : Curve.ofRaw (segF l.f hg.1.2 l.seed (ArmSlitEnd l d)) = Curve.ofRaw g :=
        Quot.sound hm
      have h5 := congrArg Curve.start h4
      rwa [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h5
    rw [hp, hg0 0 rfl] at h3
    have h6 := OnePoint.coe_injective h3
    simpa [sidePt] using h6
  have h11 : localCoord l.f (ArmSlitEnd l d) = x := by
    have h3 : (segF l.f hg.1.2 l.seed (ArmSlitEnd l d)) 1 = g 1 := by
      have h4 : Curve.ofRaw (segF l.f hg.1.2 l.seed (ArmSlitEnd l d)) = Curve.ofRaw g :=
        Quot.sound hm
      have h5 := congrArg Curve.finish h4
      rwa [N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw] at h5
    rw [hp, hg1 1 rfl] at h3
    have h6 := OnePoint.coe_injective h3
    simpa [sidePt] using h6
  refine ⟨h00, h11, fun u hu => ?_⟩
  set U : I := ⟨u, hu.1.le, hu.2.le⟩ with hU
  obtain ⟨v, h1, h2, h3⟩ := match_all hm hinj U
  have hv0 : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 fun h => hns u hu (hzero U v h1 h2 h.symm)
  have hv1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h => hne u hu fun u' hu' => by
    obtain ⟨v', hv', h4⟩ := h3 ⟨u', hu.1.le.trans hu'.1, hu'.2⟩ hu'.1
    have h5 : (v' : ℝ) = 1 := le_antisymm v'.2.2 (h.symm.le.trans (show (v : ℝ) ≤ v' from hv'))
    rw [hg1 v' h5, hp] at h4
    exact (OnePoint.coe_injective h4).symm
  have hvm : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hv1⟩
  refine ⟨φ v, hclk.maps hvm, ?_, fun u' hu' => ?_⟩
  · rw [hgm v hvm, hp] at h1
    exact (OnePoint.coe_injective h1).symm
  · obtain ⟨v', hv', h4⟩ := h2 ⟨u', hu'.1, hu'.2.trans hu.2.le⟩ hu'.2
    rw [hp] at h4
    rcases v'.2.1.eq_or_lt with h5 | h5
    · rw [hg0 v' h5.symm] at h4
      exact Or.inl (OnePoint.coe_injective h4).symm
    · have h6 : (v' : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h5, (show (v' : ℝ) ≤ v from hv').trans_lt hv1⟩
      rw [hgm v' h6] at h4
      exact Or.inr ⟨φ v', hclk.mono.monotoneOn h6 hvm hv', (OnePoint.coe_injective h4).symm⟩

end IGBlueprint.Lib.N43_3Fin.Rst
