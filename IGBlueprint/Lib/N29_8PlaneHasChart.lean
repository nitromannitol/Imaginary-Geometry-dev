import IGBlueprint.Lib.N29_8PlaneCode

/-!
# Node 29.8, from the plane to the fibres: the chart, the argument and the lines of the code of a lens

`dom_closed`: the domain of a lens is closed off the two lines. `chart_ok`, `arg_ok`, `line_ok`: the map and the
argument of a scaled lens and the log lines of the rays satisfy `ChartOK`, `ArgOK` and `LineOK`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo

variable {p : Seed} {θ : ℝ} {e : PlaneRay} {l : Lens} {n j : ℕ} {k : ℤ}

/-- The domain of a lens does not meet the two lines. -/
theorem dom_off (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) {w : ℂ}
    (hw : w ∈ points l.dom) (t : ℝ) : w ≠ e.tipLog t ∧ w ≠ deck 1 (e.tipLog t) := by
  obtain ⟨h1, h2⟩ := hc.dom_sub hl hw
  have a : w ∈ (range e.tipLog)ᶜ := by rw [← hc.fine.line.sides.2.2.2.1]; exact Or.inl h1
  have b : w ∈ (range (deck 1 ∘ e.tipLog))ᶜ := by rw [← (properLine_deck hc.fine).sides.2.2.2.1]; exact Or.inr h2
  exact ⟨fun h => a ⟨t, h.symm⟩, fun h => b ⟨t, h.symm⟩⟩

/-- **The domain of a lens is closed off the two lines.** -/
theorem dom_closed (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) {w : ℂ}
    (hw : w ∈ closure (points l.dom)) (h : ∀ t, w ≠ e.tipLog t ∧ w ≠ deck 1 (e.tipLog t)) : w ∈ points l.dom := by
  have hsub := hc.dom_sub hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  rw [gap_sheets hc.fine] at hx hU
  obtain ⟨-, a2, a3, a4, -⟩ := hc.fine.line.sides
  obtain ⟨b1, -, b3, b4, -⟩ := (properLine_deck hc.fine).sides
  have hup : w ∈ upSet e.tipLog := by
    have h1 : w ∈ upSet e.tipLog ∪ downSet e.tipLog := by rw [a4]; rintro ⟨t, ht⟩; exact (h t).1 ht.symm
    refine h1.resolve_right fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ a2 h2
    exact Set.disjoint_left.1 a3 (hsub hy').1 hy
  have hdn : w ∈ downSet (deck 1 ∘ e.tipLog) := by
    have h1 : w ∈ upSet (deck 1 ∘ e.tipLog) ∪ downSet (deck 1 ∘ e.tipLog) := by
      rw [b4]; rintro ⟨t, ht⟩; exact (h t).2 ht.symm
    refine h1.resolve_left fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ b1 h2
    exact Set.disjoint_left.1 b3 hy (hsub hy').2
  have hpre : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
  have h3 : IsPreconnected (insert w (points l.dom)) :=
    hpre.subset_closure (subset_insert _ _) (insert_subset hw subset_closure)
  have hxd : x ∈ points l.dom := by rw [hU]; exact mem_connectedComponentIn hx
  have h4 := h3.subset_connectedComponentIn (mem_insert_of_mem _ hxd) (insert_subset
    (show w ∈ N29_5Fin.Gap e.tipLog (deck 1 ∘ e.tipLog) from ⟨hup, hdn⟩) hsub) (mem_insert _ _)
  rw [hU]; exact h4

/-- The map of a lens on the half-plane. -/
def lensF (hL : LiftOK l) : C(Hs, ℂ) :=
  ⟨fun z => l.liftMap z, continuousOn_iff_continuous_domRestrict.1 hL.diff.continuousOn⟩

theorem lensF_ext (hL : LiftOK l) {z : ℂ} (hz : z ∈ H) : ext0 (lensF hL) z = l.liftMap z := ext0_eq _ hz

/-- The image of a compact part of the domain in the half-plane. -/
theorem exists_level (hL : LiftOK l) {S : Set ℂ} (hS : IsCompact S) (hSd : S ⊆ points l.dom) :
    ∃ N : ℕ, ∀ z : Hs, l.liftMap z ∈ S → z ∈ CompactExhaustion.choice Hs N := by
  have hi : InjOn l.liftMap H := hL.inj.mono H_sub
  obtain ⟨hid, -⟩ := InteractingSLE.isConformalBijection_invFunOn isOpen_Hp
    ⟨hL.diff, (⟨hL.maps, hi, hL.surj⟩ : BijOn l.liftMap H (points l.dom))⟩
  have h1 : IsCompact (Function.invFunOn l.liftMap H '' S) := hS.image_of_continuousOn (hid.continuousOn.mono hSd)
  have h2 : IsCompact ((Subtype.val : Hs → ℂ) ⁻¹' (Function.invFunOn l.liftMap H '' S)) := by
    rw [Subtype.isCompact_iff]
    convert h1 using 1
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨_, Function.invFunOn_mem (hL.surj (hSd hw))⟩, rfl⟩
  obtain ⟨N, hN⟩ := (CompactExhaustion.choice Hs).exists_superset_of_isCompact h2
  exact ⟨N, fun z hz => hN ⟨_, hz, hi.leftInvOn_invFunOn z.2⟩⟩

/-- The map of the lens leaves the compact sets only near the lines or near infinity. -/
theorem lens_prop (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hL : LiftOK l) (R m : ℕ) : ∃ N : ℕ, ∀ i : ℕ, denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨
      (R : ℝ) ≤ ‖l.liftMap (denseSeq Hs i)‖ ∨ ∃ t : ℚ, ‖l.liftMap (denseSeq Hs i) - e.tipLog t‖ < 1 / ((m : ℝ) + 1) ∨
        ‖l.liftMap (denseSeq Hs i) - deck 1 (e.tipLog t)‖ < 1 / ((m : ℝ) + 1) := by
  set d : ℝ := 1 / ((m : ℝ) + 1) with hd
  have hd0 : 0 < d := by positivity
  have hL1 : Continuous e.tipLog := hc.fine.cont
  have hL2 : Continuous (deck 1 ∘ e.tipLog) := (properLine_deck hc.fine).cont
  let S : Set ℂ := closure (points l.dom) ∩ ({w | ‖w‖ ≤ R} ∩ ⋂ t : ℝ, {w | d ≤ ‖w - e.tipLog t‖ ∧
    d ≤ ‖w - deck 1 (e.tipLog t)‖})
  have hfar : ∀ a : ℂ, IsClosed {w : ℂ | d ≤ ‖w - a‖} := fun a =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hScl : IsClosed S := by
    refine isClosed_closure.inter ((isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun t => ?_))
    exact (hfar _).inter (hfar _)
  have hSb : S ⊆ closedBall 0 R := fun w hw => mem_closedBall_zero_iff.2 hw.2.1
  have hSc : IsCompact S := (isCompact_closedBall (0 : ℂ) (R : ℝ)).of_isClosed_subset hScl hSb
  have hSd : S ⊆ points l.dom := fun w hw => dom_closed hc hl hw.1 fun t => by
    obtain ⟨h1, h2⟩ := mem_iInter.1 hw.2.2 t
    constructor
    · rintro rfl; rw [sub_self, norm_zero] at h1; exact absurd h1 (not_le.2 hd0)
    · rintro rfl; rw [sub_self, norm_zero] at h2; exact absurd h2 (not_le.2 hd0)
  obtain ⟨N, hN⟩ := exists_level hL hSc hSd
  refine ⟨N, fun i => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  refine c1 (hN _ ⟨subset_closure (hL.maps (denseSeq Hs i).2), c2.le, mem_iInter.2 fun t => ?_⟩)
  refine Rat.denseRange_cast.induction_on (p := fun t : ℝ => d ≤ ‖l.liftMap (denseSeq Hs i) - e.tipLog t‖ ∧
    d ≤ ‖l.liftMap (denseSeq Hs i) - deck 1 (e.tipLog t)‖) t ?_ fun q => c3 q
  exact (isClosed_le continuous_const (continuous_const.sub hL1).norm).inter
    (isClosed_le continuous_const (continuous_const.sub hL2).norm)

/-- **The map of a scaled lens is a chart.** -/
theorem chart_ok (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hs : l.scaled) (hk : Key l n j k) (hL : LiftOK l) : ChartOK n j e.tipLog (lensF hL) := by
  obtain ⟨-, hb, -, -⟩ := hc.chart hl
  refine ⟨hL.diff.congr fun z hz => lensF_ext hL hz, fun z w hzw h => ?_, fun z t => dom_off hc hl (hL.maps z.2) t,
    lens_prop hc hl hL, ?_, fun i hi z h => ?_, ?_⟩
  · exact hzw (Subtype.ext (hb.injOn z.2 w.2 h))
  · obtain ⟨z, hz, h⟩ := hL.surj hk.pt
    exact ⟨⟨z, hz⟩, h⟩
  · exact hk.first i hi (h ▸ hb.mapsTo z.2)
  · obtain ⟨z, hz, h1, h2⟩ := hs
    rw [hk.sInf] at h2
    exact ⟨⟨z, hz⟩, h1, h2⟩

/-- The argument of a lens on the half-plane. -/
def lensA (h : ContinuousOn l.argument H) : C(Hs, ℝ) :=
  ⟨fun z => l.argument z, continuousOn_iff_continuous_domRestrict.1 h⟩

/-- **The argument of a lens.** -/
theorem arg_ok (hc : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hk : Key l n j k) (hL : LiftOK l) (hA : ContinuousOn l.argument H) : ArgOK k (lensF hL) (lensA hA) := by
  refine ⟨fun i => ?_, hk.arg⟩
  obtain ⟨h0, h1⟩ := (lens_arg hc hl).2 _ (denseSeq Hs i).2
  have h2 := quot_tendsto hL.diff (z := denseSeq Hs i) h0
  have h3 : (‖deriv l.liftMap (denseSeq Hs i)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have h4 : deriv l.liftMap (denseSeq Hs i) / (‖deriv l.liftMap (denseSeq Hs i)‖ : ℂ) =
      cis (l.argument (denseSeq Hs i)) := by
    rw [div_eq_iff h3, mul_comm]; exact h1
  rw [h4] at h2
  exact h2

/-- **The log line of a ray.** -/
theorem line_ok {a : RayPath} (hf : Fine (rayDecode a)) : LineOK a ⟨(rayDecode a).tipLog, hf.cont⟩ :=
  ⟨fun t => hf.exp t, (log0_eq hf.gen (hf.ne 0)).symm⟩

end IGBlueprint.Lib.N29_8Plane
