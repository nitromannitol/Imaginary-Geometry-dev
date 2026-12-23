import IGBlueprint.Lib.N11_4MiddleDomain
import IGBlueprint.Lib.N11_4MiddleGood

/-!
# Node 11.4: the region of the alternative chord has a chart

The region cut out for the record is uniformised by the half plane, continuously up to the boundary,
as soon as the flanks meet the boundary, the completion starts there and ends on `v`, the crossing
starts on `v` and the point at which the region is taken is not cut out.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4BorelChart

theorem hangs_range {f : unitInterval → Sph} (hf : Continuous f)
    (h : (range f ∩ halfᶜ).Nonempty) : Hangs (range f) :=
  ⟨isCompact_range hf, isConnected_range hf, locConn_range hf, h⟩

theorem trace_eq_range (c : Curve) : c.trace = range fun u : unitInterval => c.run u :=
  image_eq_range _ _

theorem continuous_run_unit (c : Curve) : Continuous fun u : unitInterval => c.run u :=
  (N1_2.continuousOn_run c).restrict

theorem vSeg_eq_range (B : EndBox) (s t : ℝ) :
    vSeg B s t = range fun u : unitInterval => vPoint B s t u :=
  image_eq_range _ _

theorem continuous_vPoint_unit {B : EndBox} (hB : B.valid) (s t : ℝ) :
    Continuous fun u : unitInterval => vPoint B s t u :=
  (continuous_vPoint hB).comp (by fun_prop : Continuous fun u : unitInterval => ((s, t), (u : ℝ)))

theorem vPoint_vHeight {B : EndBox} (hB : B.valid) {p : Sph} (hp : p ∈ B.v) :
    (∀ t, vPoint B (vHeight B p) t 0 = p) ∧ ∀ s, vPoint B s (vHeight B p) 1 = p := by
  obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hp
  have hh : vHeight B (B.F z) = z.im := by
    have hm : B.F z ∈ B.area := mem_image_of_mem _ hz
    rw [vHeight, if_pos hm, hB.2.1.leftInvOn_invFunOn hz]
  have hc : max (-4) (min 4 z.im) = z.im := by
    have h := abs_le.1 hz.2
    rw [min_eq_right h.2, max_eq_right h.1]
  have e : (⟨0, z.im⟩ : ℂ) = z := Complex.ext hz0.symm rfl
  constructor
  · intro t
    show B.F ⟨0, max (-4) (min 4 ((1 - 0) * vHeight B (B.F z) + 0 * t))⟩ = B.F z
    rw [hh, sub_zero, one_mul, zero_mul, add_zero, hc, e]
  · intro s
    show B.F ⟨0, max (-4) (min 4 ((1 - 1) * s + 1 * vHeight B (B.F z)))⟩ = B.F z
    rw [hh, sub_self, zero_mul, zero_add, one_mul, hc, e]

/-- The completion, the piece of `v` and the crossing make one hanging piece. -/
theorem hangs_midBase {B : EndBox} (hB : B.valid) {R x : Curve} (hR : R.start ∉ half)
    (hRv : R.finish ∈ B.v) (hx : x.start ∈ B.v) : Hangs (midBase B R x) := by
  have hRc : IsCompact R.trace := by
    rw [trace_eq_range]
    exact isCompact_range (continuous_run_unit R)
  have hxc : IsCompact x.trace := by
    rw [trace_eq_range]
    exact isCompact_range (continuous_run_unit x)
  have hSc := isCompact_vSeg hB (vHeight B R.finish) (vHeight B x.start)
  have hRn : IsConnected R.trace := by
    rw [trace_eq_range]
    exact isConnected_range (continuous_run_unit R)
  have hxn : IsConnected x.trace := by
    rw [trace_eq_range]
    exact isConnected_range (continuous_run_unit x)
  have hSn : IsConnected (vSeg B (vHeight B R.finish) (vHeight B x.start)) := by
    rw [vSeg_eq_range]
    exact isConnected_range (continuous_vPoint_unit hB _ _)
  have hRl : SphereRiemann.LocConn R.trace := by
    rw [trace_eq_range]
    exact locConn_range (continuous_run_unit R)
  have hxl : SphereRiemann.LocConn x.trace := by
    rw [trace_eq_range]
    exact locConn_range (continuous_run_unit x)
  have hSl : SphereRiemann.LocConn (vSeg B (vHeight B R.finish) (vHeight B x.start)) := by
    rw [vSeg_eq_range]
    exact locConn_range (continuous_vPoint_unit hB _ _)
  have h1 : (R.trace ∩ vSeg B (vHeight B R.finish) (vHeight B x.start)).Nonempty :=
    ⟨R.finish, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, (vPoint_vHeight hB hRv).1 _⟩⟩
  have h2 : ((R.trace ∪ vSeg B (vHeight B R.finish) (vHeight B x.start)) ∩ x.trace).Nonempty :=
    ⟨x.start, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, (vPoint_vHeight hB hx).2 _⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  exact
    { compact := (hRc.union hSc).union hxc
      connected := IsConnected.union h2 (IsConnected.union h1 hRn hSn) hxn
      locConn := HydroTrack.locConn_union (hRc.union hSc).isClosed hxc.isClosed
        (HydroTrack.locConn_union hRc.isClosed hSc.isClosed hRl hSl) hxl
      wall := ⟨R.start, Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩), hR⟩ }

theorem Hangs.dilate {T : Set Sph} (h : Hangs T) {r : ℝ} (hr : 0 < r) : Hangs (dilation r '' T) := by
  have hc : Continuous (dilation r) := N17_2Rev.continuous_dilation hr
  have hl : SphereRiemann.LocConn (dilation r '' T) := by
    have : LocallyConnectedSpace T := SphereRiemann.locallyConnectedSpace_of_locConn h.locConn
    have : LocallyConnectedSpace (N14_2.dilationHomeo hr '' T) :=
      ((N14_2.dilationHomeo hr).image T).symm.isOpenEmbedding.locallyConnectedSpace
    exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ (N14_2.dilationHomeo hr '' T) this
  obtain ⟨p, hp, hph⟩ := h.wall
  obtain ⟨t, rfl⟩ : ∃ t, r = Real.exp t := ⟨Real.log r, (Real.exp_log hr).symm⟩
  exact ⟨h.compact.image hc, h.connected.image _ hc.continuousOn, hl,
    ⟨_, mem_image_of_mem _ hp, fun e => hph ((dilation_exp_mem_half _ _).1 e)⟩⟩

/-- **The chart of the region of the alternative chord.** -/
theorem exists_midU_chart (J₀ J₁ : Junction) (κ : Shape) (R : Curve) (z : MidRec)
    (hB : (J₀.box κ).F.box.valid) (hc : ∀ t, ((z.2.1 t).trace ∩ halfᶜ).Nonempty)
    (hR : R.start ∉ half) (hRv : R.finish ∈ (J₀.box κ).F.box.v)
    (hx : z.2.2.start ∈ (J₀.box κ).F.box.v)
    (hu : pt (midBasePoint J₁ κ) ∉ midK J₀ J₁ κ R z) :
    ∃ f : SphereMap, Extended f half (midU J₀ J₁ κ R z) := by
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  let T : Option Side → Set Sph := fun o =>
    o.elim (dilation (Real.exp (midT J₀ J₁ κ z)) '' midBase (J₀.box κ).F.box R z.2.2)
      fun t => dilation (Real.exp (midS J₁ κ z)) '' (z.2.1 t).trace
  have hT : ∀ o, Hangs (T o) := by
    rintro (_ | t)
    · exact (hangs_midBase hB hR hRv hx).dilate (Real.exp_pos _)
    · refine Hangs.dilate ?_ (Real.exp_pos _)
      have h := hc t
      rw [trace_eq_range] at h ⊢
      exact hangs_range (continuous_run_unit _) h
  have e : midK J₀ J₁ κ R z = halfᶜ ∪ ⋃ o, T o := by
    rw [iUnion_option, union_comm (T none), ← union_assoc]
    rfl
  rw [e] at hu
  have h := exists_hanging_chart T hT hu
  rw [← e] at h
  exact h

theorem isRegion_dilation {r : ℝ} (hr : 0 < r) {U : Set Sph} (h : IsRegion U) :
    IsRegion (dilation r '' U) :=
  ⟨(N14_2.dilationHomeo hr).isOpenMap _ h.1,
    h.2.image _ (N17_2Rev.continuous_dilation hr).continuousOn⟩

end Lib.N11_4F
end IGBlueprint
