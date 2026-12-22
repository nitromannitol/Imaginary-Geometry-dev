import IGBlueprint.Lib.N47_2FinWalRnd
import IGBlueprint.Lib.N47_2FinTipPts

/-!
# Node 47.2, the two walks: a piece up to its lifetime

`cht_flow`: the chart of the first paper after a piece which runs for its whole finite lifetime. `tips_iff`: the points
of the piece are the images of the points of the strand. `marks_zip`: the marks after a piece at the visible points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE (Chart)
open InteractingSLE.Theorem14.GW1P (PieceRegular)
open InteractingSLE.Exist.StagedLaw (stopDrv stopTime)
open IGBlueprint.Lib.N47_2FinTip (Cht)
open QuantumZipper (fwdMapInv logDerivFwd)

variable {k : ℝ} {c : SwitchState} {ch : Chart} {f : HField} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} {w : Word} {T : ℝ≥0}

/-- The driver of the first paper agrees with the strand up to its lifetime. -/
structure Whole (e : (ℝ≥0 → ℝ) × ℝ≥0∞) (a : Stage) : Prop where
  life : e.2 = a.life
  eq : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → e.1 t = a.W t
  reg : PieceRegular e.1 (min ⊤ e.2)

theorem Whole.eqOn (h : Whole e a) (hT : (T : ℝ≥0∞) ≤ a.life) :
    ∀ r ∈ Icc (0 : ℝ) T, stopDrv ⊤ e r = a.toDrive.realDriver r := by
  intro r hr
  have h1 : ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life :=
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT
  show e.1 (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) (min ⊤ e.2)).toNNReal = a.W r.toNNReal
  rw [min_eq_right le_top, h.life, min_eq_left h1, ENNReal.toNNReal_coe]
  exact h.eq _ h1

theorem Whole.unzip (h : Whole e a) (hr : Reg w a) (hT : (T : ℝ≥0∞) ≤ a.life) :
    fwdMapInv (stopDrv ⊤ e) T = a.unzip T :=
  InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc h.reg.continuous_stoppedReal.1 hr.drv T.coe_nonneg
    (h.eqOn hT)

/-- **The chart after a whole piece.** -/
theorem cht_flow {c d : SwitchState} (h : Cht k c ch f) (hr : Reg w a) (hd : Whole e a) (hT : a.life = T)
    (h1 : d.chart = c.chart ∘ a.zipChart T) (h2 : d.h = a.active k c.h T) :
    Cht k d (ch.loewner (stopDrv ⊤ e) (stopTime ⊤ e)) f := by
  obtain ⟨hU, hU0⟩ := hd.reg.continuous_stoppedReal
  have he : stopTime ⊤ e = T := by
    unfold stopTime
    rw [min_eq_right le_top, hd.life, hT, ENNReal.toNNReal_coe]
  have h0 : 0 ≤ stopTime ⊤ e := NNReal.coe_nonneg _
  have ht : (T : ℝ≥0∞) ≤ a.life := hT.ge
  have hz : fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) = a.unzip T := by
    rw [he]; exact hd.unzip hr ht
  have hL : logDerivFwd (stopDrv ⊤ e) (stopTime ⊤ e) = logDerivFwd a.toDrive.realDriver T := by
    rw [he]
    exact QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn T.coe_nonneg (hd.eqOn ht)
  have hc := N40_1Fin.conf_unzip hr ht
  refine ⟨h.conf.loewner hU hU0 h0, h.conf.continuousOn_loewner_lift h.lift hU hU0 h0, fun z hzH => ?_, ?_⟩
  · rw [h1]
    show c.chart (a.zipChart T (pt z)) = pt (ch.2.1 (fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z))
    rw [hz, (hr.unzip ht).1 z hzH, h.map _ (hc.maps hzH)]
  · rw [h2]
    have hl : ContinuousOn (fun z => chi k * ch.2.2 (ch.2.1 z)) IGBlueprint.H := continuousOn_const.mul h.lift
    rw [N40_1Fin.active_eq, h.fld, (N47_2FinTip.conf_inv h.conf).pullAdd_comp hc hl (N40_1Fin.cont_ad hr _) f]
    refine pullAdd_congr (fun z hzH => ?_) (fun z hzH => ?_) f
    · show ch.2.1 (a.unzip T z) = ch.2.1 (fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)
      rw [hz]
    · show chi k * ch.2.2 (ch.2.1 (a.unzip T z)) + chi k * (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im =
        chi k * ((logDerivFwd (stopDrv ⊤ e) (stopTime ⊤ e) (ch.1 (ch.2.1 (fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)))).im +
          ch.2.2 (ch.2.1 (fwdMapInv (stopDrv ⊤ e) (stopTime ⊤ e) z)))
      rw [hz, hL, h.conf.2.2 _ (hc.maps hzH)]
      ring

/-- The points of the piece. -/
def ptsW (ch : Chart) (e : (ℝ≥0 → ℝ) × ℝ≥0∞) : Set ℂ :=
  ch.tipSet (fun r : ℝ≥0 => e.1 (min (r : ℝ≥0∞) (min ⊤ e.2)).toNNReal) (min ⊤ e.2)

/-- The limit along the vertical ray is the image of the point of the strand. -/
theorem lim_pt (h : Cht k c ch f) (hc : ContinuousOn c.chart (closure half)) (hr : Reg w a) (hd : Whole e a)
    (hT : (T : ℝ≥0∞) ≤ a.life) : Tendsto (fun y : ℝ => pt (ch.2.1 (fwdMapInv (stopDrv ⊤ e) T (y * Complex.I))))
      (𝓝[>] 0) (𝓝 (c.chart (pt (a.η T)))) := by
  have hH : ∀ᶠ y : ℝ in 𝓝[>] 0, a.unzip T (y * Complex.I) ∈ IGBlueprint.H := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hr.unzip hT).2.2.1 (show 0 < ((y : ℂ) * Complex.I).im by simpa using hy)
  have h0 : Tendsto (fun y : ℝ => a.unzip T (y * Complex.I)) (𝓝[>] 0) (𝓝 (a.η T)) :=
    InteractingSLE.Theorem14.CounterflowRange.tendsto_radial_of_le hr.gen.1 hr.fr.1 hr.zero hT
  have h1 : Tendsto (fun y : ℝ => pt (a.unzip T (y * Complex.I))) (𝓝[>] 0) (𝓝[closure half] (pt (a.η T))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp h0, ?_⟩
    filter_upwards [hH] with y hy
    exact subset_closure ⟨_, hy, rfl⟩
  refine ((hc _ (N40_1Fin.pt_half hr hT)).tendsto.comp h1).congr' ?_
  filter_upwards [hH] with y hy
  rw [hd.unzip hr hT]
  exact h.map _ hy

/-- **The points of a whole piece.** -/
theorem tips_iff (h : Cht k c ch f) (hc : ContinuousOn c.chart (closure half)) (hr : Reg w a) (hd : Whole e a)
    {z : ℂ} : z ∈ ptsW ch e ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ pt z = c.chart (pt (a.η t)) := by
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ min ⊤ e.2 ↔ (t : ℝ≥0∞) ≤ a.life := fun t => by
    rw [min_eq_right le_top, hd.life]
  constructor
  · rintro ⟨t, ht, hl⟩
    refine ⟨t, (hle t).1 ht, ?_⟩
    exact tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto z).comp hl) (lim_pt h hc hr hd ((hle t).1 ht))
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, (hle t).2 ht, ?_⟩
    have h1 := lim_pt h hc hr hd ht
    rw [← hz] at h1
    exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 h1

/-- **The marks after a piece at the visible points.** -/
theorem marks_zip (hr : Reg w a) (hw : w.ordered) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {s : Side} {x y : ℝ}
    (hx : x ∈ s.ray) (h1 : a.zipChart T (realPt x) = realPt y) (h2 : realPt y ∉ (a.segment T).trace) :
    y ∈ s.ray ∧ (x ∈ (a.reword w T).marks ↔ y ∈ w.marks) := by
  obtain ⟨W, -, hd, b1, -, -, b4, b5⟩ := hr.alive h0 hT
  rcases b1 s x hx with h6 | ⟨y', hy, h6, h7, h8⟩
  · exact absurd (h1 ▸ h6) h2
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h6.symm.trans h1)
  refine ⟨hy, ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨m', hm', he'⟩ := mark_side (b5 hw) hx hm
    rw [b4, N7_3Fin.atSide_pushed] at hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
    have h9 := eq_of_loc hd hy h7 (he'.trans h8.symm)
    rw [← h9, N7_1H.mem_marks]
    cases s
    · exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
    · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
  · obtain ⟨m, hm', he'⟩ := mark_side hw hy hm
    have h9 : (N7_3Fin.loc s W T m.1, m.2) ∈ (a.reword w T).atSide s := by
      rw [b4, N7_3Fin.atSide_pushed]
      exact List.mem_map.2 ⟨m, hm', rfl⟩
    rw [he', hd.loc_self hy h7, h8] at h9
    rw [N7_1H.mem_marks]
    cases s
    · exact Or.inr (Or.inl ⟨_, h9, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, h9, rfl⟩)

end IGBlueprint.Lib.N47_2Fin.Wal
