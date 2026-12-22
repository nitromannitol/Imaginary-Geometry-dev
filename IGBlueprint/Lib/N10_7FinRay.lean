import IGBlueprint.Lib.N10_7FinGlu
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N42_1FinFlowP
import IGBlueprint.Lib.N10_4FinChart

/-!
# Node 10.7: the chart after a cut on the real line

`zip_rim`: the chart of a complete stage at a time sends each side of the bank into that side and the trace.
`rim_zip`: the points of a side beyond the visits of the trace are images of that side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt trace_segment)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne realPt_inj)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange)
open InteractingSLE

variable {a : Stage} {t : ℝ≥0}

theorem alive_right (ha : a ∈ GoodSt) {y : ℝ} (hy : 0 < y) (h : ∀ u ≤ t, ∀ x : ℝ, y ≤ x → a.η u ≠ x) :
    ∃ v, QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t v := by
  have h1 := Restart.FCPlumb.alive_of_trace_off_global ha.1.1 ha.2.2.1.1 ha.2.2.2
    (by rw [ha.2.1]; exact ENNReal.coe_lt_top) hy h
  exact ⟨_, WangWu.isForwardSol_of_alive (ha.2.2.1.1.comp continuous_real_toNNReal) h1⟩

/-- **A real point without visits beyond it is alive.** -/
theorem alive_beyond (ha : a ∈ GoodSt) (s : Side) {y : ℝ} (hy : 0 < y)
    (h : ∀ u ≤ t, ∀ x : ℝ, y ≤ x → a.η u ≠ ((s.sign * x : ℝ) : ℂ)) :
    Al a.toDrive.realDriver t (s.sign * y) := by
  cases s
  · have h1 := Restart.FCPlumb.alive_of_trace_off_global (t := t) (LP.isGeneratingTrace_reflect ha.1.1)
      ha.2.2.1.1.neg (by simp [ha.2.2.2]) (by rw [ha.2.1]; exact ENNReal.coe_lt_top) hy (fun u hu x hx he => by
        refine h u hu x hx ?_
        have := congrArg LP.reflectC he
        rw [LP.reflectC_reflectC] at this
        rw [this]
        apply Complex.ext <;> simp [LP.reflectC, Side.sign])
    have h2 := WangWu.isForwardSol_of_alive (ha.2.2.1.1.neg.comp continuous_real_toNNReal) h1
    have h3 : Al (fun r => -a.toDrive.realDriver r) t (-(-1 * y)) := by
      rw [neg_mul, one_mul, neg_neg]; exact ⟨_, h2⟩
    exact N7_3Fin.Drv.al_neg.1 h3
  · obtain ⟨v, hv⟩ := alive_right ha hy (fun u hu x hx => by
      have := h u hu x hx
      simpa [Side.sign] using this)
    exact ⟨v, by simpa [Side.sign] using hv⟩

/-- The two alternatives for the value at a point of a side. -/
theorem zip_val (ha : a ∈ GoodSt) (ht : 0 < t) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    a.zipChart t (realPt x) ∈ (a.segment t).trace ∨
      ∃ y ∈ s.ray, a.zipChart t (realPt x) = realPt y := by
  have hcut := cut_of ha ht
  have htr := trace_segment ha ht
  obtain ⟨U, -, ⟨-, h0, hinf⟩⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have h0A : (0 : ℂ) ∈ a.η '' Icc 0 t := ⟨0, ⟨le_rfl, bot_le⟩, ha.1.1.1⟩
  have hZ := (zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).1
  rcases hcut.real_val h0A hinf hZ.maps
      (fun x hx hx' z₀ hz₀ => LiftedFuture.zipChart_ne ha ht hx hx' hz₀)
      (fun x hx he => LiftedFuture.eq_pole ha ht hx he) hx with ⟨z, hz, he⟩ | ⟨y, h1, h2, -⟩
  · exact Or.inl (by rw [htr, he]; exact ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨y, h1, h2⟩

theorem zip_ends (ha : a ∈ GoodSt) (ht : 0 < t) :
    a.zipChart t (pt 0) ∈ (a.segment t).trace ∧ a.zipChart t pole = pole := by
  have hZ := zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
  refine ⟨?_, hZ.2.2.1⟩
  rw [hZ.2.1, mem_seg ha.1]
  exact ⟨t, le_rfl, rfl⟩

/-- **The chart on a side of the bank.** -/
theorem zip_rim (ha : a ∈ GoodSt) (ht : 0 < t) (s : Side) {q : Sph} (hq : q ∈ Rim s) :
    a.zipChart t q ∈ (a.segment t).trace ∨ a.zipChart t q ∈ Rim s := by
  rcases hq with rfl | rfl | ⟨x, hx, rfl⟩
  · exact Or.inl (zip_ends ha ht).1
  · exact Or.inr (Or.inr (Or.inl (zip_ends ha ht).2))
  · rcases zip_val ha ht hx with h | ⟨y, hy, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, h.symm⟩))

/-- **Points beyond the visits are images of the bank.** -/
theorem rim_zip (ha : a ∈ GoodSt) (ht : 0 < t) (s : Side) {y : ℝ} (hy : 0 < y)
    (h : ∀ x : ℝ, y ≤ x → realPt (s.sign * x) ∉ (a.segment t).trace) :
    ∃ q ∈ Rim s, a.zipChart t q = realPt (s.sign * y) := by
  have hal := alive_beyond ha s hy (fun u hu x hx he => h x hx (by
    rw [mem_seg ha.1]; exact ⟨u, hu, by rw [he]; rfl⟩))
  have hcut := cut_of ha ht
  have h1 := hcut.zip hal
  set x := img a.toDrive.realDriver t (s.sign * y) with hx
  refine ⟨realPt x, ?_, h1⟩
  have hsy : 0 < s.sign * (s.sign * y) := by rw [sgn]; exact hy
  have hno : realPt (s.sign * y) ∉ (a.segment t).trace := h y le_rfl
  by_contra hn
  have hx0 : s.sign * x < 0 := not_le.1 fun h2 => hn (rim_real h2)
  have hx' : x ∈ s.opp.ray := by show 0 < s.opp.sign * x; rw [sign_opp]; linarith
  rcases zip_val ha ht hx' with h2 | ⟨y', hy', h2⟩
  · exact hno (h1 ▸ h2)
  · have h3 := N7_3Fin.realPt_inj (h1.symm.trans h2)
    have h4 : 0 < s.opp.sign * y' := hy'
    rw [← h3, sign_opp] at h4
    linarith

/-- A chart in the sense of `Zp` is a chord chart of its image. -/
theorem zp_chord {Φ : SphereMap} (h : Zp Φ) : ChordChart Φ (Φ '' half) (Φ (pt 0)) (Φ pole) := by
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨h.isOpen_image, N1_2.isRegion_half.2.image Φ (h.cont.mono subset_closure)⟩,
    ⟨mapsTo_image _ _, h.injh, surjOn_image _ _⟩, h.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cont⟩, rfl, rfl⟩
  exact (h.diff z (N17_2Chart.mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))

theorem chord_congr {f g : SphereMap} {U : Region} {x y : Sph} (h : ChordChart f U x y)
    (he : EqOn g f (closure half)) : ChordChart g U x y := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩ := h
  have heh := he.mono subset_closure
  refine ⟨⟨⟨h1, h2, h3.congr heh.symm, h4.congr heh, fun z hz hp => ?_⟩, h6.congr he⟩,
    by rw [he (N9_3Fin.rim_sub .left (Or.inl rfl))]; exact h7, by rw [he N17_2Chart.pole_mem]; exact h8⟩
  have h9 := h5 z hz (by rw [← heh hz]; exact hp)
  refine h9.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz)] with w hw
  show value (g (pt w)) = value (f (pt w))
  rw [heh (N17_2Chart.mem_half.2 hw)]

end IGBlueprint.Lib.N10_7Fin
