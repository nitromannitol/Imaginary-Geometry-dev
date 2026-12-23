import IGBlueprint.Lib.N47_4FinUnq

/-!
# Node 47.4: the cells of a candidate

`cand_strong`: almost surely every cell between the banks of an available candidate has a valid cell with pins at both sides, and every
valid cell has pins at both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate}

/-- **The geometry at the tip of a candidate.** -/
theorem stp_ae (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∃ l,
      Stp d u (d.slit K w g).state.chart (d.slit K w g).state.past (d.walks K w g) ((tipChord (d.slit K w g) K).map exchange) l ∧
      ∃ E : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E → ∀ y, (d.slit K w g).state.chart (realPt t) = realPt y →
        realPt y ∉ (d.slit K w g).state.past.trace →
        (tipB K ((d.slit K w g).state.w, (d.slit K w g).state.last)).value t = (w.outerSteps K).value (y + root d) := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have h5 := slit_ae hK hw hd (ae_path hk hb hd.2.2.1.1 (profile_permits hK hw hd (plan_angles hd)))
  have h6 := slit_ae hK hw hd (slit_state hK hw hd)
  filter_upwards [slitStep K w d hK hw hd, walkStep h42 K w d hK hw hd, h5, h6] with g h2 h3 h5 h6 ha
  have a1 := h2 ha
  obtain ⟨c1, c2, c3⟩ := h3 ha
  have hN : NormAt (dual K) (d.slit K w g) (slitField d K g) := by
    rw [slit_eq, result_eq hk hd.2.2.1.1.2.2 h5]
    exact norm_path h5 _
  obtain ⟨ch, a8, a9, a10⟩ := hN
  have hfar : Far (localCoord (d.slit K w g).state.chart) fun z => -ch.2.2 (ch.2.1 z) := (far_of a8).congr a9
  have hl := live_of_available (K := K) (w := w) h6 ha
  obtain ⟨σ, hσ⟩ := exists_seen (c := tipChord (d.slit K w g) K) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
  exact ⟨_, ⟨hu, hd.1, hd.2.1, a1.geo, a1.hol, a1.tip, a1.off, c3, by rw [hσ.start, c1, N59_2Fin.exchange_zero],
    by rw [hσ.finish, c2, N59_2Fin.exchange_pole], hfar⟩, inh_of hK0 hw.1.1 hd.1 hd.2.1 (h6.live hl).1⟩

/-- **The valid cells of a candidate have pins at both sides.** -/
theorem cand_strong (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ C ∈ (d.banks K w u g).disks, pole ∉ C.U ∧
      (∃ R : RoundCell, R.valid K w u (d.banks K w u g) C) ∧
      ∀ R : RoundCell, R.valid K w u (d.banks K w u g) C → Strong R u (d.banks K w u g) := by
  filter_upwards [stp_ae h42 hK hw hu hd, one_ae hK hw hd] with g h1 h2 ha C hC
  obtain ⟨l, h, hE⟩ := h1 ha
  obtain ⟨hO, ν, hG⟩ := h2 ha
  have hb : d.banks K w u g = BankPair.projected (d.walks K w g) (d.place u ∘ (d.slit K w g).state.chart) := rfl
  rw [hb] at hC ⊢
  rw [disks_eq (pre_map h.pre h.emb)] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  obtain ⟨-, hB, c, hc, rfl⟩ := h.exists_rel hG hD
  obtain ⟨ρ, hρ, hunit⟩ := h.cell_unit hc hD
  obtain ⟨b, hbv, hbb, hbo, hbi⟩ := h.cell_inherits hc hK hρ hE
  obtain ⟨L, hL⟩ := exists_wide h.farx h.gx_cont
  have hp : pole ∉ (c.cham.image (d.place u ∘ (d.slit K w g).state.chart)).U := by
    rintro ⟨x, hx, e⟩
    obtain ⟨z, hz, rfl⟩ := (gap_sub hD).1 hx
    exact (h.emb.conf _ hD z hx).1 e
  have hv : (cellAt d u (d.slit K w g).state.chart L c ρ b).valid K w u (BankPair.projected (d.walks K w g) (d.place u ∘ (d.slit K w g).state.chart))
      (c.cham.image (d.place u ∘ (d.slit K w g).state.chart)) :=
    ⟨h.cell_fits hc hD hρ, hunit L b, h.cell_pins hc hL hρ, hbi L⟩
  have hS := cell_strong (b := b) h hc hB hO hL hρ
  exact ⟨hp, ⟨_, hv⟩, fun R hR => (valid_uniq hp hR hv hS).strong hS⟩

end IGBlueprint.Lib.N47_4Fin
