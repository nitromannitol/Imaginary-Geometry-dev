import IGBlueprint.Lib.N36_1FinDefs

/-!
# Node 36.1: a recorded cap moved by a gate chart

`moved R C c x y z`: the cap of `R` read through `C`, with `c` additional turns and the times `x`, `y`, `z`.
Its pair lift, its argument, its field and its segment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open N6_3Nest (cdisk isCompact_cdisk halfDisk_sub_cdisk cdisk_sub_closure)

/-- The cap moved by the chart. -/
def moved (R : RecordCap) (C : GateChart) (c : ℤ) (x y z : ℝ) : RecordCap where
  chart := ⟨2, fun w => C.map (R.chart.f w),
    fun w w' => R.chart.turn w w' + C.turn (R.chart.f w) (R.chart.f w') + c * fullTurn⟩
  arg := fun w => R.arg w + C.arg (R.chart.f w) + c * fullTurn
  old := x
  incoming := y
  finish := z

variable {R : RecordCap} {C : GateChart} {O : Window} {c : ℤ} {x y z : ℝ}

theorem compact_cap : IsCompact (closure (halfDisk 2)) :=
  (isCompact_cdisk 2).of_isClosed_subset isClosed_closure N27_4Fin.closure_halfDisk_sub

theorem half_sub : halfDisk 2 ⊆ closure (halfDisk 2) := subset_closure

/-- The pair lift of the moved cap. -/
theorem moved_lift {K : Set ℂ} (hR : PairLift K R.chart.f R.chart.turn) (hc : ContinuousOn R.chart.f K)
    (hC : C.good O) (hm : MapsTo R.chart.f K (points C.cap)) :
    PairLift K (moved R C c x y z).chart.f (moved R C c x y z).chart.turn := by
  obtain ⟨h1, h2⟩ := pairLift_comp hR hc hC.2.2.2.2.2.2.1 hm
  refine ⟨h1.add continuousOn_const, fun a ha b hb hab => ?_⟩
  obtain ⟨h3, h4⟩ := h2 a ha b hb hab
  refine ⟨argOf_add_turn h3 c, ?_⟩
  exact congrArg (· + (c : ℝ) * fullTurn) h4

/-- The argument of the moved cap. -/
theorem moved_arg (hr : R.chart.r = 2) (hR : R.chart.withLift R.arg)
    (hd : DifferentiableOn ℂ R.chart.f (halfDisk 2)) (hi : InjOn R.chart.f (halfDisk 2))
    (hC : C.good O) (hm : MapsTo R.chart.f (halfDisk 2) (points C.cap)) :
    (moved R C c x y z).chart.withLift (moved R C c x y z).arg := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hR
  rw [hr] at h1 h2 h3
  obtain ⟨-, -, c1, -, -, c2, -, c3⟩ := hC
  have hO : IsOpen (halfDisk 2) := QuantumZipper.isOpen_H.inter isOpen_ball
  refine ⟨⟨(h1.add (c2.1.comp hd.continuousOn hm)).add continuousOn_const, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have d1 := (hd w hw).differentiableAt (hO.mem_nhds hw)
    have d2 := (c1 _ (hm hw)).differentiableAt (C.cap.isOpen.mem_nhds (hm hw))
    show ArgOf (R.arg w + C.arg (R.chart.f w) + c * fullTurn) (deriv (fun w => C.map (R.chart.f w)) w)
    have h4 : deriv (fun w => C.map (R.chart.f w)) w = deriv R.chart.f w * deriv C.map (R.chart.f w) := by
      rw [show (fun w => C.map (R.chart.f w)) = C.map ∘ R.chart.f from rfl,
        (d2.hasDerivAt.comp w d1.hasDerivAt).deriv, mul_comm]
    rw [h4]
    exact argOf_add_turn (argOf_mul (h2 w hw) (c2.2 _ (hm hw))) c
  · have h4 : Tendsto R.chart.f (𝓝[≠] w) (𝓝[≠] (R.chart.f w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hd w hw).differentiableAt (hO.mem_nhds hw)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hw)] with v hv hv' h5
      exact hv (hi hv' hw h5)
    exact ((h3 w hw).add ((c3 _ (hm hw)).comp h4)).add tendsto_const_nhds

/-- The field of the moved cap. -/
theorem moved_field {k β : ℝ} {V : Window} {h : Fld O} {H' : HField} {b : Passage}
    (hR : ContinuousOn R.arg (halfDisk 2)) (hd : DifferentiableOn ℂ R.chart.f (halfDisk 2))
    (hi : InjOn R.chart.f (halfDisk 2)) (hC : C.good O) (hm : MapsTo R.chart.f (halfDisk 2) (points C.cap))
    (hV : V ≤ O) (hmV : MapsTo (fun w => C.map (R.chart.f w)) (halfDisk 2) (points V))
    (hf : coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H')
    (ho : b.offset + c * period k = -β * chi k) :
    (moved R C c x y z).incidentField k b (restrictField V h) = R.field k β H' := by
  obtain ⟨c0, -, c1, c4, c5, c2, -, -⟩ := hC
  rw [← N5_2Fin.points_hCap] at hR hd hi hm hmV
  have hC0 : C.cap ≤ hWin := c0
  have a1 : ContinuousOn (fun w => -chi k * R.arg w) (points (hCap 2)) := continuousOn_const.mul hR
  have a2 : ContinuousOn (fun w => -chi k * C.arg w) (points C.cap) := continuousOn_const.mul c2.1
  have a3 : ContinuousOn (fun w => -chi k * C.arg (R.chart.f w) + -chi k * R.arg w) (points (hCap 2)) :=
    (a2.comp hd.continuousOn hm).add a1
  have k1 := c1.comp hd hm
  have k2 := c4.comp hi hm
  -- the field without constants
  have e1 : pullAdd (hCap 2) R.chart.f (fun w => -chi k * R.arg w) H' =
      pullAdd (hCap 2) (C.map ∘ R.chart.f) (fun w => -chi k * C.arg (R.chart.f w) + -chi k * R.arg w)
        (restrictField V h) := by
    rw [← N25_6Fin.pullAdd_restr hd hi hm hC0 a1 H', ← hf, N25_6Fin.pullAdd_restr k1 k2 hmV hV a3 h]
    exact N4_6FieldCompose.pullAdd_comp c1 c4 c5 a2 hd hi hm a1 h
  have e2 := N21_2Fin.pullAdd_shift k1 k2 hmV a3 (-b.offset) (chi k * (c * fullTurn))
    (g' := fun w => -chi k * (R.arg w + C.arg (R.chart.f w) + c * fullTurn))
    (fun w _ => by show _ = _ - _; ring) (restrictField V h)
  have e3 := N21_2Fin.pullAdd_shift hd hi (hm.mono_right hC0) a1 (β * chi k) 0
    (g' := fun w => -chi k * R.arg w) (fun w _ => by show _ = _ - _; ring) H'
  show pullAdd (hCap 2) (C.map ∘ R.chart.f) (fun w => -chi k * (R.arg w + C.arg (R.chart.f w) + c * fullTurn))
    (shift (restrictField V h) (-b.offset)) = pullAdd (hCap 2) R.chart.f (fun w => -chi k * R.arg w)
      (shift H' (β * chi k))
  rw [e2, e3, e1]
  congr 1
  rw [N27_3Fin.period_eq_chi] at ho
  linarith

/-- The frozen inverse of a cap. -/
theorem inv_eq (V : Sector) (hr : V.r = 2) (hi : InjOn V.f (closure (halfDisk 2))) :
    ∀ w ∈ closure (halfDisk 2), V.inv (V.f w) = w := fun w hw => by
  have h2 : V.inv (V.f w) ∈ closure (halfDisk V.r) ∧ V.f (V.inv (V.f w)) = V.f w :=
    Classical.epsilon_spec (p := fun z => z ∈ closure (halfDisk V.r) ∧ V.f z = V.f w) ⟨w, by rw [hr]; exact hw, rfl⟩
  rw [hr] at h2
  exact hi h2.1 hw h2.2

/-- The inverse of a cap is continuous on the image. -/
theorem inv_cont (V : Sector) (hr : V.r = 2) (hc : ContinuousOn V.f (closure (halfDisk 2)))
    (hi : InjOn V.f (closure (halfDisk 2))) : ContinuousOn V.inv (V.f '' closure (halfDisk 2)) := by
  have h1 := inv_eq V hr hi
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨V.f '' (closure (halfDisk 2) ∩ t), ?_, ?_⟩
  · exact ((compact_cap.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨hp, w, hw, rfl⟩
      refine ⟨⟨w, ⟨hw, ?_⟩, rfl⟩, w, hw, rfl⟩
      have h2 : V.inv (V.f w) ∈ t := hp
      rwa [h1 w hw] at h2
    · rintro ⟨⟨w, ⟨hw, hwt⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show V.inv (V.f w) ∈ t
      rwa [h1 w hw]

/-- The segment of the moved cap: `σ` is the change of time. -/
theorem moved_segment {b w : Passage} {σ : ℝ → ℝ} (hr : R.chart.r = 2)
    (hc : ContinuousOn R.chart.f (closure (halfDisk 2))) (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hC : InjOn C.map (points C.cap)) (hm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap)) (hyz : y < z)
    (hσ : ContinuousOn σ (Icc y z)) (hσm : StrictMonoOn σ (Icc y z)) (hσy : σ y = R.incoming)
    (hσz : σ z = R.finish) (hb : ∀ q ∈ Icc y z, C.map (w.pos (σ q)) = b.pos q)
    (hw : ContinuousOn w.pos (Icc R.incoming R.finish))
    (hin : MapsTo w.pos (Icc R.incoming R.finish) (R.chart.f '' closure (halfDisk 2))) :
    (moved R C c x y z).segment b = R.segment w := by
  have hlt : R.incoming < R.finish := by
    rw [← hσy, ← hσz]; exact hσm ⟨le_rfl, hyz.le⟩ ⟨hyz.le, le_rfl⟩ hyz
  have hz : 0 < z - y := sub_pos.2 hyz
  have hf : 0 < R.finish - R.incoming := sub_pos.2 hlt
  have i1 := inv_eq R.chart hr hi
  have i2 := inv_cont R.chart hr hc hi
  have j1 := inv_eq (moved R C c x y z).chart rfl fun u hu v hv huv => hi hu hv (hC (hm hu) (hm hv) huv)
  have hq : ∀ u ∈ Icc (0 : ℝ) 1, y + u * (z - y) ∈ Icc y z := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hq' : ∀ u ∈ Icc (0 : ℝ) 1, R.incoming + u * (R.finish - R.incoming) ∈ Icc R.incoming R.finish := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hψ : ∀ u, R.incoming + (σ (y + u * (z - y)) - R.incoming) / (R.finish - R.incoming) *
      (R.finish - R.incoming) = σ (y + u * (z - y)) := fun u => by
    rw [div_mul_cancel₀ _ hf.ne']; ring
  have hmono : MonotoneOn (fun u => (σ (y + u * (z - y)) - R.incoming) / (R.finish - R.incoming)) (Icc 0 1) := by
    intro u hu v hv huv
    have := hσm.monotoneOn (hq u hu) (hq v hv) (by nlinarith)
    exact div_le_div_of_nonneg_right (by linarith) hf.le
  refine N27_4Fin.ofFun_reparam (f := fun u => (moved R C c x y z).chart.inv (b.pos (y + u * (z - y))))
    (g := fun u => R.chart.inv (w.pos (R.incoming + u * (R.finish - R.incoming))))
    (ψ := fun u => (σ (y + u * (z - y)) - R.incoming) / (R.finish - R.incoming)) ?_ hmono ?_ fun u hu => ?_
  · refine i2.comp (hw.comp (by fun_prop) hq') fun u hu => hin (hq' u hu)
  · have hc' : ContinuousOn (fun u => (σ (y + u * (z - y)) - R.incoming) / (R.finish - R.incoming)) (Icc 0 1) :=
      ((hσ.comp (by fun_prop) hq).sub continuousOn_const).div_const _
    have h0 : (σ (y + 0 * (z - y)) - R.incoming) / (R.finish - R.incoming) = 0 := by
      rw [zero_mul, add_zero, hσy, sub_self, zero_div]
    have h1 : (σ (y + 1 * (z - y)) - R.incoming) / (R.finish - R.incoming) = 1 := by
      rw [one_mul, add_sub_cancel, hσz, div_self hf.ne']
    refine subset_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨u, hu, rfl⟩
      constructor
      · rw [← h0]; exact hmono ⟨le_rfl, zero_le_one⟩ hu hu.1
      · rw [← h1]; exact hmono hu ⟨zero_le_one, le_rfl⟩ hu.2
    · exact intermediate_value_Icc zero_le_one hc' (by
        show v ∈ Icc ((σ (y + 0 * (z - y)) - R.incoming) / _) ((σ (y + 1 * (z - y)) - R.incoming) / _)
        rw [h0, h1]; exact hv)
  · show (moved R C c x y z).chart.inv (b.pos (y + u * (z - y))) = R.chart.inv (w.pos (R.incoming +
      (σ (y + u * (z - y)) - R.incoming) / (R.finish - R.incoming) * (R.finish - R.incoming)))
    rw [hψ]
    have h2 : σ (y + u * (z - y)) ∈ Icc R.incoming R.finish := by
      rw [← hσy, ← hσz]
      exact ⟨hσm.monotoneOn ⟨le_rfl, hyz.le⟩ (hq u hu) (hq u hu).1,
        hσm.monotoneOn (hq u hu) ⟨hyz.le, le_rfl⟩ (hq u hu).2⟩
    obtain ⟨ζ, hζ, h3⟩ := hin h2
    rw [← hb _ (hq u hu), ← h3, i1 ζ hζ]
    exact j1 ζ hζ

end IGBlueprint.Lib.N36_1Fin
