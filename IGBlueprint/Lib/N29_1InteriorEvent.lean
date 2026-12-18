import IGBlueprint.Lib.N20_1P
import IGBlueprint.Lib.N29_1RestartFresh

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The driver has a uniformly interior tip on each compact positive time interval,
tested at rational times using the existing measurable tip readout. -/
def InteriorDriverEvent : Set Angle :=
  {g | ∀ m : ℕ, ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (1/((m : ℝ)+1)) ((m : ℝ)+1) →
    ‖N20_1T.tipM (t : ℝ).toNNReal g‖ ≤ 1-1/((n : ℝ)+1)}

theorem measurableSet_interiorDriverEvent : MeasurableSet InteriorDriverEvent := by
  have he : InteriorDriverEvent = ⋂ m : ℕ, ⋃ n : ℕ, ⋂ t : ℚ,
      ⋂ (_ : (t : ℝ) ∈ Icc (1/((m : ℝ)+1)) ((m : ℝ)+1)),
        {g : Angle | ‖N20_1T.tipM (t : ℝ).toNNReal g‖ ≤ 1-1/((n : ℝ)+1)} := by
    ext g
    simp [InteriorDriverEvent]
  rw [he]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (N20_1T.measurable_tipM _).norm measurable_const

/-- Continuity and interiority of the actual radial tip imply the measurable event. -/
theorem mem_interiorDriverEvent {r : Radial} (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    (h : ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D) : r.W ∈ InteriorDriverEvent := by
  have hc : Continuous r.tip := by
    have he : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hl]
    exact continuousOn_univ.1 (he ▸ hv.1)
  let f := fun t : ℝ => ‖r.tip t.toNNReal‖
  have hfc : Continuous f := (hc.comp continuous_real_toNNReal).norm
  intro m
  let L := 1/((m : ℝ)+1)
  let U := (m : ℝ)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 1 ≤ U := by
    dsimp [U]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hLU : L ≤ U := (div_le_one (by dsimp [U]; positivity)).2 hU |>.trans hU
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := L) (b := U)).exists_isMaxOn
    ⟨L, ⟨le_rfl,hLU⟩⟩ hfc.continuousOn
  have hx0 : 0 < x := hL.trans_le hx.1
  have hfx : f x < 1 := by
    have := h x.toNNReal (Real.toNNReal_pos.2 hx0)
    simpa [f,D,Metric.mem_ball,dist_zero_right] using this
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hfx)
  refine ⟨n, fun t ht => ?_⟩
  rw [N20_1T.tipM_eq hW (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))]
  have hle : f (t : ℝ) ≤ f x := hmax ht
  change f (t : ℝ) ≤ 1-1/((n : ℝ)+1)
  linarith

/-- On a valid radial ray the measurable event gives interiority at every
positive real time, by density of the rational tests in their compact windows. -/
theorem interior_of_mem_interiorDriverEvent {r : Radial} (hW : Continuous r.W) (hv : r.valid)
    (hl : r.life = ⊤) (hmem : r.W ∈ InteriorDriverEvent) :
    ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D := by
  have hc : Continuous r.tip := by
    have he : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hl]
    exact continuousOn_univ.1 (he ▸ hv.1)
  let f := fun x : ℝ => ‖r.tip x.toNNReal‖
  have hfc : Continuous f := (hc.comp continuous_real_toNNReal).norm
  intro t ht
  have ht' : 0 < (t : ℝ) := ht
  obtain ⟨m, hm⟩ := exists_nat_gt (max (t : ℝ) (1/(t : ℝ)))
  have hmt : (t : ℝ) < (m : ℝ)+1 := by linarith [le_max_left (t : ℝ) (1/(t : ℝ))]
  have htm : 1/((m : ℝ)+1) < (t : ℝ) := by
    have h1 : 1/(t : ℝ) < (m : ℝ)+1 := by linarith [le_max_right (t : ℝ) (1/(t : ℝ))]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ ht').1 h1
    nlinarith
  obtain ⟨n, hn⟩ := hmem m
  have hbound : f t ≤ 1-1/((n : ℝ)+1) := by
    by_contra hbad
    let V := Ioo (1/((m : ℝ)+1)) ((m : ℝ)+1) ∩ {x | 1-1/((n : ℝ)+1) < f x}
    have hVo : IsOpen V := isOpen_Ioo.inter (isOpen_lt continuous_const hfc)
    have hVne : V.Nonempty := ⟨t, ⟨htm,hmt⟩, lt_of_not_ge hbad⟩
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hVo hVne
    have hle := hn q (Ioo_subset_Icc_self hq.1)
    rw [N20_1T.tipM_eq hW (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))] at hle
    exact (not_lt_of_ge hle) hq.2
  have hpos : 0 < 1/((n : ℝ)+1) := by positivity
  have hf1 : f t < 1 := hbound.trans_lt (sub_lt_self _ hpos)
  have : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  simpa [f, this, D, Metric.mem_ball, dist_zero_right] using hf1

/-- Transfer the measurable interior event to the reciprocal radial word
using the already proved exact equality of driver laws. -/
theorem recip_interior_null {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2*Real.pi) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D)
    {w v : ℝ} (hx : v+2*Real.pi-w ∈ Icc 0 (2*Real.pi)) :
    radial q (-μ) (CircleWord.reciprocal w v ρ)
      ((fun r : Radial => r.W) ⁻¹' InteriorDriverEventᶜ) = 0 := by
  have hm := N20_1R.measurable_W
  have hS := measurableSet_interiorDriverEvent.compl
  calc
    _ = ((radial q (-μ) (CircleWord.reciprocal w v ρ)).map Radial.W) InteriorDriverEventᶜ :=
      (Measure.map_apply hm hS).symm
    _ = ((OneRadial q ρ (-μ) w (v+2*Real.pi-w)).map Radial.W) InteriorDriverEventᶜ := by
      rw [N20_1R.REC q ρ (-μ) w v hρ hx]
    _ = OneRadial q ρ (-μ) w (v+2*Real.pi-w) (Radial.W ⁻¹' InteriorDriverEventᶜ) :=
      Measure.map_apply hm hS
    _ = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hdisk w _ hx, N20_1G.good hq hρ hx] with r hr hg
      exact fun h => h (mem_interiorDriverEvent hg.2.2.1 hg.2.1 hg.1 hr)

/-- Generatedness supplies the good inward radial path at every capacity cut. -/
theorem inward_good_at {a : PlaneRay} (hg : a.generated) (s : ℝ) :
    Continuous (a.inward s).W ∧ (a.inward s).valid ∧ (a.inward s).life = ⊤ := by
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
    ((hg (t+1)).2.1 t (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  have hW : Continuous (a.inward s).W := by
    show Continuous fun t : ℝ≥0 => a.w s - (a.U (s+t)-a.U s)
    fun_prop
  refine ⟨hW, ⟨?_, fun t _ => ?_⟩, rfl⟩
  · have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < (a.inward s).life} = univ := by
      ext t; simp [PlaneRay.inward]
    rw [hu, continuousOn_univ, continuous_iff_continuousAt]
    intro t
    obtain ⟨-, -, -, hs⟩ := hg (s+(t : ℝ)+1)
    have hc := (hs s (by linarith [show (0 : ℝ) ≤ t from t.2])).2.2.1
    refine hc.continuousAt ?_
    have he : {u : ℝ≥0 | s+(u : ℝ) ≤ s+(t : ℝ)+1} = Iic (t+1) := by
      ext u
      change s+(u : ℝ) ≤ s+(t : ℝ)+1 ↔ u ≤ t+1
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
      constructor <;> intro h <;> linarith
    rw [he]
    exact Iic_mem_nhds (lt_add_one t)
  · obtain ⟨-, -, -, hs⟩ := hg (s+(t : ℝ))
    exact ((hs s (by linarith [show (0 : ℝ) ≤ t from t.2])).2.2.2 t le_rfl).1

/-- A stationary whole-plane law with the interior disk property has interior
radial restarts at every rational cut. -/
theorem ae_inward_interior_of_disk {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    (hP : PlaneLaw q ρ μ P)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2*Real.pi) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D) :
    ∀ᵐ a ∂P, ∀ s : ℚ, ∀ t : ℝ≥0, 0 < t → (a.inward (s : ℝ)).tip t ∈ D := by
  obtain ⟨-, hgen, hall⟩ := hP
  refine ae_all_iff.2 fun s => ?_
  obtain ⟨-, -, hR⟩ := hall (s : ℝ)
  obtain ⟨-, -, -, -, hK⟩ := hR
  let B : Set Radial := Radial.W ⁻¹' InteriorDriverEventᶜ
  have hBm : MeasurableSet B := N20_1R.measurable_W measurableSet_interiorDriverEvent.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : P {a | a.inward (s : ℝ) ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward (s : ℝ) ∈ B} =
        {a | a.record ρ (s : ℝ) ∈ univ ∧ a.inward (s : ℝ) ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-, -, -, hs⟩ := ha.1 (s : ℝ)
    have hX := (hs (s : ℝ) le_rfl).1
    have hx : a.v (s : ℝ) + 2*Real.pi - a.w (s : ℝ) ∈ Icc 0 (2*Real.pi) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1, hX.2]
    exact recip_interior_null hq hρ hdisk hx
  have hae : ∀ᵐ a ∂P, a.inward (s : ℝ) ∉ B := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae,hgen] with a ha hg
  obtain ⟨hc,hv,hl⟩ := inward_good_at hg.1 (s : ℝ)
  have hmem : (a.inward (s : ℝ)).W ∈ InteriorDriverEvent := by
    by_contra hn
    exact ha hn
  exact interior_of_mem_interiorDriverEvent hc hv hl hmem

end IGBlueprint.Lib.N29_1
