import IGBlueprint.Lib.N42_4FinCod
import IGBlueprint.Lib.N29_8PlaneHasChart

/-!
# Node 42.4: the code of a scaled lens between two lines

`Key2`: the indices of a lens. `chart2_ok`, `ends2_ok`, `arg2_ok`: the map, the ends and the argument of a scaled lens satisfy the
conditions of a code. `arg2_eq`: a code with the map and the indices of the lens has the argument of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls H_sub argument_eq arg_const eq_of_near_turn)
open IGBlueprint.Lib.N29_8Plane (Hs isOpen_Hp ext0 ext0_eq I_mem Key ArgOK lensF lensF_ext lensA exists_level quot_tendsto right)

variable {n j : ℕ} {k : ℤ} {F : C(Hs, ℂ)} {A : C(Hs, ℝ)} {l : Lens} {a c : Passage}

/-- The argument of a lens is a continuous argument of the derivative of its map. -/
theorem lens_arg2 (hv : l.valid) : ContinuousOn l.argument H ∧ ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z) := by
  obtain ⟨Θ, hΘ⟩ := N48_1Fin.lens_diag hv
  have he : ∀ z ∈ H, l.argument z = Θ (z, z) := fun z hz => argument_eq rfl hΘ hz
  refine ⟨ContinuousOn.congr ?_ he, fun z hz => ?_⟩
  · exact hΘ.cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩
  · rw [he z hz, ← dslope_same]; exact hΘ.arg (z, z) ⟨hz, hz⟩

theorem exists_key2 (hL : LiftOK l) (hs : l.scaled) : ∃ n j k, Key l n j k := by
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open l.dom.isOpen ⟨_, hL.maps I_mem⟩
  obtain ⟨z, hz, -, h1⟩ := hs
  have h2 : planeList (sInf {i | planeList i ∈ l.physical}) ∈ l.physical := by
    rw [← h1]; exact ⟨_, hL.maps hz, rfl⟩
  refine ⟨n, _, ⌊l.argument Complex.I / (2 * π)⌋, hn, h2, fun i hi hi' => ?_, ?_, ?_⟩
  · exact absurd (Nat.sInf_le hi') (not_le.2 hi)
  · have := Int.floor_le (l.argument Complex.I / (2 * π))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  · have := Int.lt_floor_add_one (l.argument Complex.I / (2 * π))
    rwa [div_lt_iff₀ (by positivity), mul_comm] at this

/-- **A code with the map of the lens has its argument.** -/
theorem arg2_eq (hv : l.valid) (hk : Key l n j k) (hA : ArgOK k F A) (hd : DifferentiableOn ℂ (ext0 F) H) (hi : InjOn (ext0 F) H)
    (he : ∀ z ∈ H, ext0 F z = l.liftMap z) : ∀ z ∈ H, ext0 A z = l.argument z := by
  obtain ⟨h1, h2⟩ := lens_arg2 hv
  have hAc : ContinuousOn (ext0 A) H := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact A.continuous.congr fun z => (ext0_eq _ z.2).symm
  have hde : ∀ z ∈ H, deriv (ext0 F) z = deriv l.liftMap z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [isOpen_Hp.mem_nhds hz] with w hw using he w hw)
  obtain ⟨m, hm⟩ := arg_const N29_7Fin.convex_H.isPreconnected hAc h1
    (fun z hz => hA.argOf hd hi hz) (fun z hz => by rw [hde z hz]; exact h2 z hz)
  have h3 := hm _ I_mem
  have h4 : ext0 A Complex.I ∈ Ico (2 * π * k) (2 * π * (k + 1)) := by rw [ext0_eq _ I_mem]; exact hA.norm
  have h5 := hk.arg
  have hpi := Real.pi_pos
  have h6 : ext0 A Complex.I = l.argument Complex.I := by
    refine eq_of_near_turn h3 ?_
    rw [abs_lt]; constructor
    · linarith [h4.1, h5.2]
    · linarith [h4.2, h5.1]
  have h7 : (m : ℝ) * (2 * π) = 0 := by linarith
  intro z hz
  rw [hm z hz, h7, add_zero]

/-- **The domain of a lens is closed off the two lines.** -/
theorem dom2_closed (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hl : l.incident a c) {w : ℂ}
    (hw : w ∈ closure (points l.dom)) (h : ∀ t, w ≠ a.pos t ∧ w ≠ c.pos t) : w ∈ points l.dom := by
  have hsub := dom_gap hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  obtain ⟨-, a2, a3, a4, -⟩ := ha.sides
  obtain ⟨b1, -, b3, b4, -⟩ := hc.sides
  have hup : w ∈ upSet a.pos := by
    have h1 : w ∈ upSet a.pos ∪ downSet a.pos := by rw [a4]; rintro ⟨t, ht⟩; exact (h t).1 ht.symm
    refine h1.resolve_right fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ a2 h2
    exact Set.disjoint_left.1 a3 (hsub hy').1 hy
  have hdn : w ∈ downSet c.pos := by
    have h1 : w ∈ upSet c.pos ∪ downSet c.pos := by rw [b4]; rintro ⟨t, ht⟩; exact (h t).2 ht.symm
    refine h1.resolve_left fun h2 => ?_
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hw _ b1 h2
    exact Set.disjoint_left.1 b3 hy (hsub hy').2
  have hpre : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
  have h3 : IsPreconnected (insert w (points l.dom)) :=
    hpre.subset_closure (subset_insert _ _) (insert_subset hw subset_closure)
  have hxd : x ∈ points l.dom := by rw [hU]; exact mem_connectedComponentIn hx
  have h4 := h3.subset_connectedComponentIn (mem_insert_of_mem _ hxd) (insert_subset
    (show w ∈ a.gapRegion c from ⟨hup, hdn⟩) hsub) (mem_insert _ _)
  rw [hU]; exact h4

/-- The map of the lens leaves the compact sets only near the lines or near infinity. -/
theorem lens2_prop (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hl : l.incident a c)
    (hL : LiftOK l) (R m : ℕ) : ∃ N : ℕ, ∀ i : ℕ, denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨
      (R : ℝ) ≤ ‖l.liftMap (denseSeq Hs i)‖ ∨ ∃ t : ℚ, ‖l.liftMap (denseSeq Hs i) - a.pos t‖ < 1 / ((m : ℝ) + 1) ∨
        ‖l.liftMap (denseSeq Hs i) - c.pos t‖ < 1 / ((m : ℝ) + 1) := by
  set d : ℝ := 1 / ((m : ℝ) + 1) with hd
  have hd0 : 0 < d := by positivity
  let S : Set ℂ := closure (points l.dom) ∩ ({w | ‖w‖ ≤ R} ∩ ⋂ t : ℝ, {w | d ≤ ‖w - a.pos t‖ ∧ d ≤ ‖w - c.pos t‖})
  have hfar : ∀ a : ℂ, IsClosed {w : ℂ | d ≤ ‖w - a‖} := fun a =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hScl : IsClosed S := by
    refine isClosed_closure.inter ((isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun t => ?_))
    exact (hfar _).inter (hfar _)
  have hSb : S ⊆ closedBall 0 R := fun w hw => mem_closedBall_zero_iff.2 hw.2.1
  have hSc : IsCompact S := (isCompact_closedBall (0 : ℂ) (R : ℝ)).of_isClosed_subset hScl hSb
  have hSd : S ⊆ points l.dom := fun w hw => dom2_closed ha hc hl hw.1 fun t => by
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
  refine Rat.denseRange_cast.induction_on (p := fun t : ℝ => d ≤ ‖l.liftMap (denseSeq Hs i) - a.pos t‖ ∧
    d ≤ ‖l.liftMap (denseSeq Hs i) - c.pos t‖) t ?_ fun q => c3 q
  exact (isClosed_le continuous_const (continuous_const.sub ha.cont).norm).inter
    (isClosed_le continuous_const (continuous_const.sub hc.cont).norm)

/-- **The map of a scaled lens is a chart.** -/
theorem chart2_ok (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hG : InjOn Complex.exp (a.gapRegion c)) (hl : l.incident a c)
    (hs : l.scaled) (hk : Key l n j k) (hL : LiftOK l) : Chart2 n j a.pos c.pos (lensF hL) := by
  refine ⟨hL.diff.congr fun z hz => lensF_ext hL hz, fun z w hzw h => ?_, fun z t => gap_off ha hc (dom_gap hl (hL.maps z.2)) t,
    lens2_prop ha hc hl hL, ?_, fun i hi z h => ?_, ?_⟩
  · exact hzw (Subtype.ext ((hL.inj.mono H_sub) z.2 w.2 (hG (dom_gap hl (hL.maps z.2)) (dom_gap hl (hL.maps w.2)) h)))
  · obtain ⟨z, hz, h⟩ := hL.surj hk.pt
    exact ⟨⟨z, hz⟩, h⟩
  · exact hk.first i hi (h ▸ ⟨_, hL.maps z.2, rfl⟩)
  · obtain ⟨z, hz, h1, h2⟩ := hs
    rw [hk.sInf] at h2
    exact ⟨⟨z, hz⟩, h1, h2⟩

/-- **The ends of a lens.** -/
theorem ends2_ok (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hl : l.incident a c) (hL : LiftOK l) :
    ∃ e, Ends2 a.pos c.pos (lensF hL) e := by
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, -⟩ := N40_4Fin.cell_of_incident ha hc hac hl
  have hcl := hl.1.2.2.1
  have key : ∀ {u : ℕ → Hs} {x₀ : Sph} {v : ℂ}, x₀ ∈ closure half → Tendsto (fun m => pt (u m)) atTop (𝓝 x₀) → l.chart x₀ = pt v →
      Tendsto (fun m => pk (lensF hL (u m))) atTop (𝓝 v) := fun {u x₀ v} hx hu hv => by
    have h1 := (hcl x₀ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun m => half_cl (u m).2⟩)
    rw [hv] at h1
    exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 (h1.congr fun m => hL.chart _ (H_sub (u m).2))
  refine ⟨((s₀, s₁), (t₀, t₁)), h.s0, h.slt, h.s1, h.t0I, h.t1I, h.opening, h.closing, ?_, ?_⟩
  · exact key (N4_5.pt_mem_closure_half (by simp)) ((OnePoint.continuous_coe.tendsto _).comp dn_lim) hen
  · refine key N4_5.pole_mem_closure_half ?_ hex
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact fr_lim

/-- **The argument of a lens.** -/
theorem arg2_ok (hv : l.valid) (hk : Key l n j k) (hL : LiftOK l) : ArgOK k (lensF hL) (lensA (lens_arg2 hv).1) := by
  refine ⟨fun i => ?_, hk.arg⟩
  obtain ⟨h0, h1⟩ := (lens_arg2 hv).2 _ (denseSeq Hs i).2
  have h2 := quot_tendsto hL.diff (z := denseSeq Hs i) h0
  have h3 : (‖deriv l.liftMap (denseSeq Hs i)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have h4 : deriv l.liftMap (denseSeq Hs i) / (‖deriv l.liftMap (denseSeq Hs i)‖ : ℂ) =
      cis (l.argument (denseSeq Hs i)) := by
    rw [div_eq_iff h3, mul_comm]; exact h1
  rw [h4] at h2
  exact h2

end IGBlueprint.Lib.N42_4Fin
