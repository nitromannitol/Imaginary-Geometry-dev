import IGBlueprint.Lib.N72_7FinFsiExc

/-!
# Node 72.7, the part `SideStep`

`sideStep`: 42.2 gives `SideStep`. A candidate whose tip lies between the visit of `q` and the present time has a right side which goes through `q`
(`Pic.hit`), not before on the line beyond `q` (`Pic.front`); the edge `A` ends with a stretch of the right side (`Pic.near`), run in its direction
(`Pic.excl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests lc fr turn_fr tp Full bs)

/-- The end of a prefix of a simple curve. -/
theorem part_end {L : Curve} (hL : L.Simple) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    ∃ r' ∈ Ico (0 : ℝ) 1, (L.part 0 c).part r' 1 = L.part a c := by
  obtain ⟨κ, -, k1, -, hm, hk⟩ := N60_4Fin.sub_part L 0 c
  have hc0 : 0 < c := ha.trans_lt hac
  have hu : a / c ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha hc0.le, ((div_lt_one hc0).2 hac).le⟩
  have h1 := hk (a / c) 1 hu.1 hu.2 le_rfl
  rw [k1, sub_zero, zero_add, zero_add, mul_one, mul_div_cancel₀ _ hc0.ne'] at h1
  refine ⟨κ (a / c), ⟨(hm hu).1, (hm hu).2.lt_of_ne fun e => ?_⟩, h1⟩
  have h2 := congrArg Curve.trace h1
  rw [e, N15_1.trace_part _ zero_le_one le_rfl le_rfl, N15_1.trace_part _ ha hac.le hc, Icc_self, image_singleton] at h2
  have h3 : L.run a ∈ ({(L.part 0 c).run 1} : Set Sph) := h2 ▸ ⟨a, ⟨le_rfl, hac.le⟩, rfl⟩
  have h4 : L.run c ∈ ({(L.part 0 c).run 1} : Set Sph) := h2 ▸ ⟨c, ⟨hac.le, le_rfl⟩, rfl⟩
  exact hac.ne (hL ⟨ha, hac.le.trans hc⟩ ⟨hc0.le, hc⟩ (h3.trans h4.symm))

/-- **The program follows the edge.** -/
theorem follows_of {K : ℝ} {S : WalkTests} {g : HField} {d : Candidate} (hF : Fac K S g d) (hY : (graphPath K .bare g).trace ⊆ closure half) {q v₀ v₁ : ℝ}
    (hE : Extreme (bp K g) q v₀ v₁) (hτ : (graphPath K .bare g).firstTime {tp d K .bare g} ∈ Ioo v₀ v₁) {A : Curve} (hA : Outer (bp K g) q v₁ A) :
    Follows K g d q A := by
  obtain ⟨c₀, h, hpt⟩ := pic_of_fac hF hY hE hτ
  obtain ⟨c, q', hc⟩ := h.exists_hit
  obtain ⟨m₀, m1, m2, m3, m4⟩ := h.front hc
  obtain ⟨D, r₀, ψ, hN⟩ := h.near hc hA
  refine ⟨c, m₀, q', m1, m2, m3, hc.img, fun m hm hmq => ⟨hF.dn, hmq, hc.run, ⟨c₀, ⟨h.mem.1, hc.mem.1⟩, hpt⟩, hc.mem.2, fun t ht =>
    ⟨(m4 t ht).1, fun y hy => ((m4 t ht).2 y hy).trans_le hm⟩⟩, r₀, hN.mem, ?_⟩
  have hmono : StrictMonoOn ψ (Icc r₀ 1) :=
    (hN.cont.strictMonoOn_of_injOn_Icc' hN.mem.2.le hN.inj).resolve_right fun h1 => h.excl hc hN h1
  have hr0 : r₀ ∈ Icc r₀ 1 := ⟨le_rfl, hN.mem.2.le⟩
  have hr1 : (1 : ℝ) ∈ Icc r₀ 1 := ⟨hN.mem.2.le, le_rfl⟩
  have h2 : ψ r₀ < c := by rw [← hN.one]; exact hmono hr0 hr1 hN.mem.2
  have h3 : 0 ≤ ψ r₀ := h.mem.1.trans (hN.maps hr0).1
  obtain ⟨r', hr', h4⟩ := part_end h.smp h3 h2 hc.mem.2.le
  refine ⟨r', hr', ?_⟩
  rw [h4]
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := lc d K .bare g .right) (turn_fr d.x).cont.continuousOn (turn_fr d.x).inj.injOn
  have hI : MapsTo ψ (Icc r₀ 1) unitInterval := fun s hs => ⟨h.mem.1.trans (hN.maps hs).1, (hN.maps hs).2⟩
  have h5 := N47_2Fin.part_of (d := (lc d K .bare g .right).map (fr d.x)) (G := A.run) (σ := σ ∘ ψ) hN.mem.2.le (hσ.cont.comp_continuousOn hN.cont)
    (fun s hs t ht hst => hσ.mono.monotoneOn (hI hs) (hI ht) (hmono.monotoneOn hs ht hst)) fun s hs => (hσ.run _ (hI hs)).trans (hN.run s hs)
  have h6 := hσ.part (hI hr0) (hI hr1) (hmono hr0 hr1 hN.mem.2).le
  rw [hN.one] at h6
  rw [← h6]
  show _ = Curve.ofFun _
  rw [← h5]
  show _ = ((lc d K .bare g .right).map (fr d.x)).part (σ (ψ r₀)) (σ (ψ 1))
  rw [hN.one]

/-- **`SideStep` holds, if 42.2 holds.** -/
theorem sideStep (h42 : N72_2Fin.Open42_2L) : SideStep := by
  intro K hK
  have hv : (Word.bare).legal := ⟨N1_3.ordered_bare, fun s r _ => by rw [cum_bare]; norm_num⟩
  have hS : Full (dual K) fun _ _ => univ := fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  obtain ⟨B, hBc, hB, hBd⟩ := N72_2Fin.Ch.tipStep h42 K .bare Complex.I pole hK hv N72_2Fin.I_mem rfl (OnePoint.infty_ne_coe _)
  refine ⟨B, hBc, hB, ?_⟩
  have e1 : ∀ᵐ g ∂(Word.bare).field K, ∀ d ∈ B, d.available K .bare g → Fac K (fun _ _ => univ) g d :=
    (ae_ball_iff hBc).2 fun d hd => fac_ae h42 hK (hB d hd).1 (hB d hd).2 hS
  filter_upwards [N49_3Fin.graph_side (by linarith : 0 < K) hv, hBd, e1] with g ⟨_, _, g3⟩ g4 g5 q v₀ v₁ hE A hA
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round (graphPath K .bare g)
  have haI : v₀ ∈ unitInterval := ⟨hE.mem.1.le, (hE.mem.2.1.trans hE.mem.2.2).le⟩
  have hbI : v₁ ∈ unitInterval := ⟨(hE.mem.1.trans hE.mem.2.1).le, hE.mem.2.2.le⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α v₀) (α v₁) (hα.mem haI).1 (hα.mono haI hbI hE.mem.2.1) (hα.mem hbI).2
  have hF := g5 d hd hav
  rw [N72_2Fin.Ch.branch_eq rfl, N72_2Fin.map_round g3, hF.toChd.tip_eq] at hft
  rw [hα.first (hF.toChd.tp_on g3)] at hft
  have hτ := N4_1.firstTime_mem (graphPath K .bare g) {tp d K .bare g}
  exact ⟨d, hd, follows_of hF g3 hE ⟨(hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩ hA⟩

end IGBlueprint.Lib.N72_7Fin.Fot
