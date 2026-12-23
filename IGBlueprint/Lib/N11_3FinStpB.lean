import IGBlueprint.Lib.N11_3FinStp

/-! # Node 11.3: the laws of the arcs up to the first hit of a set -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Rep (meas_sub)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {Z : Set Sph} {Φ : Set Curve}

/-- The chord is almost surely the path of a fine stage. -/
theorem ae_fine_path (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, ∃ a : Stage, IGBlueprint.Lib.N11_1FinDefs.Fine w a ∧ a.path = c ∧ (w.legal → a.life = ⊤) := by
  obtain ⟨Ω, _, hs, Q, hQ, _, _, _, _, β, _, _, hcp⟩ := N11_1FinKer.exists_canon hk.1 hw.1
  obtain ⟨F, X, hG⟩ : ∃ F X, N4_1Parts.Good k w Q F X β := ⟨_, _, N11_1FinKer.good_of_coupling hk.1 hw.1 hcp⟩
  have h2 := N7_2Fin.ae_facts hk hw
  rw [← N11_1Rep.rd_stage hk hw hG] at h2
  rw [← N11_1Rep.pth_law hk hw hG]
  have h3 : ∀ᵐ ω ∂Q, ∃ a : Stage, IGBlueprint.Lib.N11_1FinDefs.Fine w a ∧ a.path = N11_1Rep.pth X ω ∧ (w.legal → a.life = ⊤) := by
    filter_upwards [N11_1Rep.rd_fine hk hw hG, hG.reg, ae_of_ae_map hG.meas.aemeasurable h2] with ω a1 a2 a3
    exact ⟨X ω, a1, (N11_1Rep.pth_eq a2.2).symm, a3.2.2.2.2.2⟩
  -- pass through a standard space
  have h4 := N11_1Rep.rd_fib (μ := Q) (e := N11_1Rep.pth X) (N11_1Rep.pth_meas hG).aemeasurable h3
  filter_upwards [h4] with c ⟨ω, ⟨a, b1, b2, b3⟩, e⟩
  exact ⟨a, b1, b2.trans e, b3⟩

theorem ae_trace_half (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half := by
  filter_upwards [ae_fine_path hk hw] with c ⟨a, ha, e, _⟩
  obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.reg.gen ha.reg.pos
  rw [← e, p.path, N5_2.trace_ofFun p.cont]
  rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv

theorem kp_meas (h : P.valid N B δ) (hΦ : MeasurableSet Φ) : MeasurableSet (Kp P Φ) := by
  have h1 := measurable_mapOnTrace half_compact (phys_cont h) hΦ
  convert (meas_sub (isClosed_closure (s := half))).inter h1 using 1
  ext e
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [mem_preimage, mapOnTrace_apply a]; exact b⟩
  · rintro ⟨a, b⟩
    rw [mem_preimage, mapOnTrace_apply a] at b
    exact ⟨a, b⟩

end IGBlueprint.Lib.N11_3Fin
