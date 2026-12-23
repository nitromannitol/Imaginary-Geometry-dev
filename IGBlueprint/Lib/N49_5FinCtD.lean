import IGBlueprint.Lib.N49_5FinCtC
import IGBlueprint.Lib.N49_5FinAsm
import IGBlueprint.Lib.N47_2FinEdgCut
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N57_2FinNr
import IGBlueprint.Lib.N51_1FinKrnSid

/-!
# Node 49.5, `CutStep`: the labels have cuts near the target

`cof_curve`, `cof_lab`: at a label with banks the lift has a cut behind each time (a contact of the banks). `Cof.later`: then the path behind a time
has such cuts too, and it is in the measurable events (`Cof.ev`). `law_side`: the law of the unsigned field on the event of a side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N51_1Fin

variable {K : ℝ} {w : Word} {u v : ℂ} {g : HField}

/-- **A band has contacts at late times of the path**, and each is a cut. -/
theorem cof_curve {Z : BankPair} {X : Curve} (ho : Z.ordered X) (h0 : X.finish = pt 0) (hl : X.times (pt 0) = {1})
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) {a : ℝ} (ha : a < 1) :
    ∃ T ∈ Ioo a 1, 0 ≤ T ∧ ∀ s ∈ Ico 0 T, ∀ t ∈ Ioc T 1, X.run s ≠ X.run t := by
  have hnot : pt 0 ∉ X.run '' Icc 0 (max a 0) := by
    rintro ⟨s, hs, e⟩
    have h1 : s ∈ X.times (pt 0) := ⟨⟨hs.1, hs.2.trans (max_lt ha one_pos).le⟩, e⟩
    rw [hl] at h1
    rw [mem_singleton_iff.1 h1] at hs
    exact absurd hs.2 (not_le.2 (max_lt ha one_pos))
  have hO : IsOpen (X.run '' Icc 0 (max a 0))ᶜ := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed.isOpen_compl
  obtain ⟨b, hb, hbO⟩ := start_time (c := Z .left) hO (by
    show (Z .left).start ∈ _
    rw [(ho.1 .left).2.1, h0]; exact hnot)
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := hc b hb
  have hvis := ho.2.2.2.2.2.2.2.2.1 _ hz
  obtain ⟨T, hT⟩ := encard_eq_one.1 hvis
  have hTm : T ∈ X.times ((Z .left).run x) := by rw [hT]; exact mem_singleton _
  have hTa : max a 0 < T := by
    by_contra h2
    exact hbO x ⟨hx.1.le, hx.2.le⟩ ⟨T, ⟨hTm.1.1, not_lt.1 h2⟩, hTm.2⟩
  have hT1 : T < 1 := by
    refine hTm.1.2.lt_of_ne fun e => ?_
    have h3 : (Z .left).run x = (Z .left).run 0 := by
      show _ = (Z .left).start
      rw [← hTm.2, e, (ho.1 .left).2.1]; rfl
    exact hx.1.ne' ((ho.1 .left).1 ⟨hx.1.le, (hx.2.trans hb.2).le⟩ ⟨le_rfl, zero_le_one⟩ h3)
  refine ⟨T, ⟨(le_max_left _ _).trans_lt hTa, hT1⟩, (le_max_right a 0).trans hTa.le, fun s hs t ht e => ?_⟩
  have h4 := N47_2Fin.cut_split ho hz hTm.1 hTm.2 ⟨hs.1, hs.2.le.trans hT1.le⟩ ⟨hTm.1.1.trans ht.1.le, ht.2⟩ hs.2.le ht.1.le e
  exact hs.2.ne (N47_2Fin.once hvis hTm.1 hTm.2 s ⟨hs.1, hs.2.le.trans hT1.le⟩ h4)

/-- **Cuts of the lift behind each time.** -/
def Coc (r : Radial) : Prop := ∀ N : ℝ≥0, ∃ t, N < t ∧ ∀ s < t, ∀ u, t < u → lc r s ≠ lc r u

theorem cof_lab (h : Lab K w v g) (hw : Whole (radialTarget K w v g)) (hA : AllGen (radialTarget K w v g).W)
    (hs : (radialTarget K w v g).W 0 = 2 * v.arg) : Coc (radialTarget K w v g) := by
  intro N
  have e : fullLift K w v g = liftC (radialTarget K w v g) := trace_eq hw hA v hs
  obtain ⟨κ, k⟩ := exists_kap hw hA
  have h1 := h.shape
  have h2 := h.ord
  obtain ⟨-, h3, h4, -, h5⟩ := h1
  obtain ⟨T, hT, h0, hc⟩ := cof_curve h2 h3 h4 h5.2.2.2.2.2.2 (k.lt N)
  rw [e] at hc
  obtain ⟨t, rfl⟩ := k.surj T ⟨h0, hT.2⟩
  refine ⟨t, k.mono.lt_iff_lt.1 hT.1, fun s hs u hu e => ?_⟩
  refine hc (κ s) ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, k.mono hs⟩ (κ u) ⟨k.mono hu, (k.lt u).le⟩ ?_
  rw [k.run, k.run, e]

theorem Coc.later {r r' : Radial} {T : ℝ≥0} (h : Coc r) (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' T) : Coc r' := by
  intro N
  obtain ⟨t, ht, hc⟩ := h (T + N)
  obtain ⟨t', rfl⟩ := exists_add_of_le ((self_le_add_right T N).trans ht.le)
  refine ⟨t', lt_of_add_lt_add_left ht, fun s hs u hu e => hc (T + s) (add_lt_add_right hs T) (T + u) (add_lt_add_right hu T) ?_⟩
  rw [N57_2Fin.later hA hA' hL, N57_2Fin.later hA hA' hL, e]

theorem Coc.ev {r : Radial} (h : Coc r) (hw : Whole r) (hA : AllGen r.W) {η : ℝ} (hη : 0 < η) : ∃ m : ℕ, r ∈ Evw (1 / ((m : ℝ) + 1)) η := by
  obtain ⟨N, hN⟩ := exp_lim hw hA hη
  obtain ⟨t, ht, hc⟩ := h N
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (Real.exp_pos (-(lc r t).im))
  exact ⟨m, ev_of hw hA (bot_le.trans_lt ht) hc (fun u hu => hN u (ht.le.trans hu)) hm⟩

/-- **The law of the unsigned field on the event of a side.** -/
theorem law_side (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (s : Side) {B : Set HField} (hB : MeasurableSet B) :
    w.field K {g | Fusion.side (fusedAt K w g u) = s ∧ Fusion.unsigned (fusedAt K w g u) ∈ B} =
      w.field K {g | Fusion.side (fusedAt K w g u) = s} * s.rootLaw K B := by
  obtain ⟨Z, _, _, ζ, σ, D, hσ, G, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  have hA : MeasurableSet (σ ⁻¹' {s}) := hσ (measurableSet_singleton s)
  have h1 := G.2.2.2.2 (σ ⁻¹' {s}) B hA hB
  have h3 : NullMeasurableSet (ζ ⁻¹' (σ ⁻¹' {s})) (w.field K) := G.1.nullMeasurableSet_preimage hA
  have h2 : ∫⁻ g in ζ ⁻¹' (σ ⁻¹' {s}), (σ (ζ g)).rootLaw K B ∂w.field K = s.rootLaw K B * w.field K (ζ ⁻¹' (σ ⁻¹' {s})) := by
    rw [← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff'₀ h3).2 (ae_of_all _ fun g hg => ?_))
    have : σ (ζ g) = s := hg
    show (σ (ζ g)).rootLaw K B = _
    rw [this]
  rw [h2] at h1
  have e1 : w.field K {g | Fusion.side (fusedAt K w g u) = s} = w.field K (ζ ⁻¹' (σ ⁻¹' {s})) := by
    refine measure_congr ?_
    filter_upwards [hD] with g hg
    exact propext (by show Fusion.side _ = s ↔ σ (ζ g) = s; rw [(hd g hg).1])
  have e2 : w.field K {g | Fusion.side (fusedAt K w g u) = s ∧ Fusion.unsigned (fusedAt K w g u) ∈ B} =
      w.field K {g | ζ g ∈ σ ⁻¹' {s} ∧ Fusion.unsigned (fusedAt K w g u) ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hD] with g hg
    exact propext (by show (Fusion.side _ = s ∧ _) ↔ (σ (ζ g) = s ∧ _); rw [(hd g hg).1])
  rw [e1, e2, h1, mul_comm]

end IGBlueprint.Lib.N49_5Fin
