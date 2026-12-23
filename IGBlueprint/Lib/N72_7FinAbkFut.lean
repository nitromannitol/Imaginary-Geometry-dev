import IGBlueprint.Lib.N53_2FinChd
import IGBlueprint.Lib.N43_4FinJsf
import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 72.7, `AbsBankN`: the future of a chord stays in the closed pocket of its target

`fut`: in the inward coordinate the chord after the time `σ` lies in the closure of the component of infinity of the half-plane off the past. `fut_out`: the same after
`exchange`, where the target is `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv Past Cell exists_cell isClosed_past usr usr_mem)
open IGBlueprint.Lib.N16_1Fin (Nice)

local notation "I" => unitInterval

/-- **The future of the chord.** -/
theorem fut {a : Stage} (ha : Nice a) {σ t : ℝ} (hσ : σ ∈ I) (ht : t ∈ I) (hst : σ ≤ t) (hp : pole ∉ Past a.path σ) :
    a.path.run t ∈ closure (Sv (Past a.path σ) pole) := by
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked ha
  have hend : a.path.run 1 = pole := by
    have h1 := h.run 1 ⟨zero_le_one, le_rfl⟩
    rw [N33_1FinHo.clock_one h] at h1
    rw [h1]
    simp [Stage.fromTime, Stage.endPoint, ha.2.1]
  have hc := exists_cell (isClosed_past a.path σ) N1_1.pole_mem_closure_half hp
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [hend]; exact hc.mem_closure
  obtain ⟨S, hS, -⟩ := N53_2Fin.time_of h hσ (hst.trans_lt ht1)
  obtain ⟨T, hT, hT'⟩ := N53_2Fin.time_of h ht ht1
  have key : ∀ U : ℝ≥0, S < U → pt (a.η U) ∈ closure (Sv (Past a.path σ) pole) := fun U hU => by
    have h1 := N43_4Fin.later_closure ha.1 ha.2.2.1 ha.2.2.2 hU (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
    have h2 : pt '' (H \ QuantumZipper.fwdHull a.toDrive.realDriver S) ⊆ Sv (Past a.path σ) pole := by
      rintro _ ⟨w, hw, rfl⟩
      have h3 := N50_2Fin.stage_sv ha h S hw.1
      rw [hS] at h3
      by_contra h4
      exact hw.2 (h3.2 h4)
    exact closure_mono h2 (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩)
  rcases lt_or_ge S T with h1 | h1
  · rw [hT']; exact key T h1
  · have h2 : t = σ := by
      refine le_antisymm ?_ hst
      rw [← hT, ← hS]
      refine h.mono (usr_mem T.coe_nonneg).1 (usr_mem S.coe_nonneg).1 ?_
      have h3 : (T : ℝ) ≤ S := by exact_mod_cast h1
      have h4 : (0 : ℝ) ≤ T := T.coe_nonneg
      unfold usr
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h3 : a.path.run t = pt (a.η S) := by
      have h4 := h.run _ (usr_mem S.coe_nonneg).1
      rw [h2, ← hS, h4]
      unfold Stage.fromTime
      rw [ite_eq_left (usr_mem S.coe_nonneg).2, N36_2Fin.usr_inv S.coe_nonneg, Real.toNNReal_coe]
    rw [h3]
    have h5 : Tendsto (fun U : ℝ≥0 => pt (a.η U)) (𝓝[>] S) (𝓝 (pt (a.η S))) :=
      ((OnePoint.continuous_coe.comp ha.cont).tendsto S).mono_left nhdsWithin_le_nhds
    exact isClosed_closure.mem_of_tendsto h5 (by filter_upwards [self_mem_nhdsWithin] with U hU using key U hU)

theorem ex_half {z : Sph} (hz : z ∈ half) : exchange z ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : 0 < w.im := hw
  have h0 : w ≠ 0 := fun e => by rw [e] at hw'; simp at hw'
  rw [N33_1Fin.exchange_pt h0]
  refine ⟨_, ?_, rfl⟩
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw' (Complex.normSq_pos.2 h0)

/-- `exchange` takes the pocket of infinity into the pocket of `0`. -/
theorem ex_cell {C : Set Sph} (hC : IsClosed C) (hp : pole ∉ C) : exchange '' Sv C pole ⊆ Sv (exchange '' C) (pt 0) := by
  have hc := exists_cell hC N1_1.pole_mem_closure_half hp
  have hC' : IsClosed (exchange '' C) := (hC.isCompact.image N17_2Rev.continuous_exchange).isClosed
  have h0 : pt 0 ∈ closure half := by have := N3_2.mapsTo_exchange N1_1.pole_mem_closure_half; rwa [N7_1C.exchange_pole] at this
  have hp' : pt 0 ∉ exchange '' C := by
    rintro ⟨z, hz, e⟩
    rw [← N7_1C.exchange_pole] at e
    exact hp (N7_1C.exchange_injective e ▸ hz)
  have hd := exists_cell hC' h0 hp'
  obtain ⟨N, n1, n2, n3⟩ := hd.near
  have h1 : pt 0 ∈ closure (exchange '' Sv C pole) := by
    rw [← N7_1C.exchange_pole]
    exact image_closure_subset_closure_image N17_2Rev.continuous_exchange ⟨_, hc.mem_closure, rfl⟩
  have h2 : exchange '' Sv C pole ⊆ half \ exchange '' C := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨ex_half (hc.sub hz).1, ?_⟩
    rintro ⟨w, hw, e⟩
    exact (hc.sub hz).2 (N7_1C.exchange_injective e ▸ hw)
  obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 h1 N n1 n2
  rw [hd.comp_eq (n3 ⟨q1, (h2 q2).1⟩)]
  exact (hc.conn.image _ N17_2Rev.continuous_exchange.continuousOn).subset_connectedComponentIn q2 h2

/-- **The future of the outward chord** stays in the closed pocket of `0`. -/
theorem fut_out {a : Stage} (ha : Nice a) {σ t : ℝ} (hσ : σ ∈ I) (ht : t ∈ I) (hst : σ ≤ t) (hp : pt 0 ∉ exchange '' Past a.path σ) :
    exchange (a.path.run t) ∈ closure (Sv (exchange '' Past a.path σ) (pt 0)) := by
  have hp' : pole ∉ Past a.path σ := fun h => hp ⟨_, h, N7_1C.exchange_pole⟩
  exact closure_mono (ex_cell (isClosed_past _ _) hp')
    (image_closure_subset_closure_image N17_2Rev.continuous_exchange ⟨_, fut ha hσ ht hst hp', rfl⟩)

end IGBlueprint.Lib.N72_7Fin.Abk
