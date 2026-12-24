import IGBlueprint.Lib.N11_4SchPar
import IGBlueprint.Lib.N11_4SdoPkt
import IGBlueprint.Lib.N11_4SdmSta

/-! # Node 11.4, the middle of a walk: the way along the flank

`wal_mem`: the points of the flank. `leg_facts`: start, end and trace of a way along it. `stroke_cut`: a stroke from a state is a `Cut`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke wal)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdo (LaneV lane_up lane_down)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap}

/-- The lane of the pass. -/
theorem lane_of (hx : Middle x) (B : BedOf Φ x y w φ) : LaneV Φ x y φ (φ '' half) := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨-, rfl⟩ := B.up hi
    exact lane_up hi hx
  · obtain ⟨a, v, hB, -, rfl⟩ := B.down hi
    exact lane_down hi hx hB

theorem arrive_sd (Φ : Strand A) : arriveSide Φ.b (sd Φ) = Φ.s := by
  unfold Strand.b sd endB
  cases Φ.i <;> cases Φ.s <;> rfl

theorem sgn_ray (t : Side) {r : ℝ} (hr : 0 < r) : t.sign * r ∈ t.ray := (N11_4Sdo.ray_sign hr).1

/-- The points of the flank. -/
theorem wal_mem (hx : Middle x) (B : BedOf Φ x y w φ) {r : ℝ} (hr : 0 ≤ r) : fp (sd Φ) φ r ∈ wal Φ y := by
  have H := lane_of hx B
  have e : (flk Φ x y Φ.s).trace = wal Φ y := by unfold wal flk; rw [ite_eq_left rfl, ite_eq_left rfl]
  have pos : ∀ q : ℝ, 0 < q → fp (sd Φ) φ q ∈ wal Φ y := fun q hq => by
    rw [← e]
    have := H.banks (sd Φ) (mem_image_of_mem φ ⟨_, sgn_ray (sd Φ) hq, rfl⟩)
    rwa [arrive_sd] at this
  rcases hr.eq_or_lt with rfl | hr
  · have hc : Continuous fun q : ℝ => fp (sd Φ) φ q :=
      H.chart.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun _ => N7_3Fin.realPt_mem _
    have h1 : Tendsto (fun q : ℝ => fp (sd Φ) φ q) (𝓝[>] 0) (𝓝 (fp (sd Φ) φ 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (N37_3.isCompact_trace _).isClosed.mem_of_tendsto h1 (eventually_mem_nhdsWithin.mono pos)
  · exact pos r hr

/-- Start, end and trace of a way along the flank. -/
theorem leg_facts (t : Side) (hφ : ContinuousOn φ (closure half)) (a b : ℝ) :
    (leg t φ a b).start = fp t φ a ∧ (leg t φ a b).finish = fp t φ b ∧ (a ≤ b → (leg t φ a b).trace = fp t φ '' Icc a b) := by
  let R : RawCurve := ⟨fun s => realPt (t.sign * a + s * (t.sign * b - t.sign * a)), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
    (by fun_prop))⟩
  have e : linePiece (t.sign * a) (t.sign * b) = Curve.ofRaw R := N17_2Chart.ofFun_eq fun u => rfl
  have h0 : (linePiece (t.sign * a) (t.sign * b)).trace ⊆ closure half := by
    rw [e, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact N7_3Fin.realPt_mem _
  obtain ⟨h1, h2, h3⟩ := N7_3Fin.map_facts h0 hφ
  refine ⟨h1.trans ?_, h2.trans ?_, fun hab => ?_⟩
  · rw [e, N4_3Rep.start_ofRaw]
    show φ (realPt (t.sign * a + 0 * _)) = _
    rw [zero_mul, add_zero]; rfl
  · rw [e, N4_3Rep.finish_ofRaw]
    show φ (realPt (t.sign * a + 1 * _)) = _
    rw [one_mul, add_sub_cancel]; rfl
  · show ((linePiece (t.sign * a) (t.sign * b)).map φ).trace = _
    rw [h3, e, N19_2.trace_ofRaw]
    ext q
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨a + u * (b - a), ⟨by nlinarith [u.2.1, sub_nonneg.2 hab], by nlinarith [u.2.2, sub_nonneg.2 hab]⟩, ?_⟩
      show φ (realPt _) = φ (realPt _)
      congr 2; ring
    · rintro ⟨r, hr, rfl⟩
      rcases hab.eq_or_lt with rfl | h
      · refine ⟨_, ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩, ?_⟩
        show φ (realPt (t.sign * a + 0 * _)) = φ (realPt _)
        rw [zero_mul, add_zero, le_antisymm hr.2 hr.1]
      · have h' := sub_pos.2 h
        refine ⟨_, ⟨⟨(r - a) / (b - a), div_nonneg (sub_nonneg.2 hr.1) h'.le, (div_le_one h').2 (by linarith [hr.2])⟩, rfl⟩, ?_⟩
        show φ (realPt (t.sign * a + (r - a) / (b - a) * (t.sign * b - t.sign * a))) = φ (realPt _)
        congr 2
        field_simp
        ring

theorem leg_wal (hx : Middle x) (B : BedOf Φ x y w φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (leg (sd Φ) φ a b).trace ⊆ wal Φ y := by
  rw [(leg_facts (sd Φ) (lane_of hx B).chart.2 a b).2.2 hab]
  rintro _ ⟨r, hr, rfl⟩
  exact wal_mem hx B (ha.trans hr.1)

/-- A stroke from a state which is ready. -/
theorem stroke_cut {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {σ : Curve} (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) :
    Cut Φ z.x z.y z.u z.m σ := by
  have e := N11_4Sdm.join_ok h hi hs
  have eP : z.P = (way z.u z.m).through {z.m.finish} := by unfold Pt.P; rw [← hs.start, ← e]
  exact ⟨hs.simple, e.symm, hs.mid, eP ▸ hs.meet, hs.first, hs.sofar, hs.stop⟩

theorem const_finish (q : Sph) : (Curve.const q).finish = q := by
  have h3 : (Curve.const q).finish ∈ (Curve.const q).trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  rwa [DefectA06.trace_const] at h3

theorem const_not_simple (q : Sph) : ¬(Curve.const q).Simple := fun h => by
  have h1 : ∀ t ∈ unitInterval, (Curve.const q).run t = q := fun t ht => by
    have := mem_image_of_mem (Curve.const q).run ht
    rwa [show (Curve.const q).run '' unitInterval = {q} from DefectA06.trace_const q] at this
  have := h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((h1 0 ⟨le_rfl, zero_le_one⟩).trans (h1 1 ⟨zero_le_one, le_rfl⟩).symm)
  exact zero_ne_one this

end IGBlueprint.Lib.N11_4Sch
