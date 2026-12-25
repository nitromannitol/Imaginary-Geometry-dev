import IGBlueprint.Lib.N11_4Rdm2Fms
import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N78_Thn
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S13C1
import MoT.ForTestWall
import MoT.S13C0
import MoT.S15B51D

/-!
# Piece 15.B4, E: a chain without curves is its own sector

`whole_sector`: with no curve the sector `0` is the ordered chain itself. The list has one piece in each bead, with the identity as chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open IGBlueprint.Lib.HydroBdry (isRegion_half')

open MoT.Anc

/-- The time on the ray, as a function of the distance from `0`. -/
theorem ray_clock (s : Side) : ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧ StrictMonoOn u (Ioi 0) ∧ u '' Ioi 0 = Ioo 0 1 ∧
    ∀ x > 0, realPt (s.sign * x) = (rayCurve s).run (u x) := by
  obtain ⟨y, hy, h⟩ := S13C0.ray_run s
  have hex : ∀ x : ℝ, 0 < x → ∃ t ∈ Ioo (0 : ℝ) 1, y t = x := fun x hx => by
    have h1 : realPt (s.sign * x) ∈ (rayCurve s).openTrace := by
      rw [For.rayCurve_eq, N14_1.alongRay_openTrace]
      exact ⟨s.sign * x, (S13C0.ray_mem s hx).1, rfl⟩
    obtain ⟨t, ht, e⟩ := h1
    refine ⟨t, ht, ?_⟩
    have h2 : s.sign * y t = s.sign * x := Complex.ofReal_injective (OnePoint.coe_injective ((h t ht).2.symm.trans e))
    cases s <;> simpa [Side.sign] using h2
  choose! u hu huy using hex
  have hmono : StrictMonoOn u (Ioi 0) := fun a ha b hb hab => (hy.lt_iff_lt (hu a ha) (hu b hb)).1 (by rwa [huy a ha, huy b hb])
  have himg : u '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hu x hx) fun t ht => ⟨y t, (h t ht).1, ?_⟩
    exact hy.injOn (hu _ (h t ht).1) ht (huy _ (h t ht).1)
  refine ⟨u, fun x hx => ?_, hmono, himg, fun x hx => ?_⟩
  · refine (continuousAt_of_monotoneOn_of_image_mem_nhds hmono.monotoneOn (Ioi_mem_nhds hx) ?_).continuousWithinAt
    rw [himg]; exact Ioo_mem_nhds (hu x hx).1 (hu x hx).2
  · rw [(h _ (hu x hx)).2, huy x hx]

theorem half_comp : IsComp (half \ ((rayCurve .left).trace ∪ (rayCurve .right).trace)) half ∧
    ∀ U, IsComp (half \ ((rayCurve .left).trace ∪ (rayCurve .right).trace)) U → U = half := by
  have e : half \ ((rayCurve .left).trace ∪ (rayCurve .right).trace) = half :=
    (disjoint_union_right.2 ⟨For.ray_trace_half _, For.ray_trace_half _⟩).sdiff_eq_left
  rw [e]
  have h2 := isRegion_half'.2
  obtain ⟨z, hz⟩ := h2.nonempty
  exact ⟨⟨z, hz, (h2.isPreconnected.connectedComponentIn hz).symm⟩, fun U ⟨z, hz, hU⟩ => by
    rw [hU, h2.isPreconnected.connectedComponentIn hz]⟩

/-- **The whole half-plane is the only piece.** -/
theorem whole_piece (c : Fin 0 → Curve) : ∃ p : Piece, IsPiece half (walls 0 c) p ∧ p.U = half ∧ p.F = id := by
  choose u h1 h2 h3 h4 using ray_clock
  have hw : ∀ s, walls (0 : Fin 1) c s = rayCurve s := fun s => by cases s <;> simp [walls, Side.select]
  have hid : ChordChart id half (pt 0) pole :=
    ⟨⟨⟨isRegion_half', isRegion_half', bijOn_id _, continuousOn_id, fun _ _ _ => differentiableAt_id⟩, continuousOn_id⟩, rfl, rfl⟩
  refine ⟨⟨half, id, fun _ => 0, fun _ => 1, u⟩, ⟨?_, fun s => ⟨?_, le_rfl, zero_lt_one, le_rfl, h1 s, h2 s, h3 s, fun x hx => ?_⟩⟩, rfl, rfl⟩
  · rw [hw, hw]; exact half_comp.1
  · rw [hw, For.rayCurve_eq]
    show ChordChart id half ((alongRay s).start) ((alongRay s).finish)
    rw [N14_1.alongRay_start, N14_1.alongRay_finish]
    exact hid
  · rw [hw]; exact h4 s x hx

theorem local_id : localCoord id = id := by
  funext z; rfl

/-- **Without curves the sector is the chain.** -/
theorem whole_sector {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {r : RawChain (Dec hWin 0)} (hr : S13C0.Labelled r) :
    sector γ 0 r = plainBeads γ (forget r) := by
  have hgw : ∀ c : Fin 0 → Curve, S13C0.GoodWalls (walls 0 c) := fun c => by
    have h1 : ∀ i, 0 < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
    have := prob_fanLaw hγ h1
    obtain ⟨c', hc'⟩ := (S13C1.walls_geometry hγ _ h1).exists
    rw [Subsingleton.elim c c']; exact hc'.1 0
  obtain ⟨p, hp, hU, hF⟩ := whole_piece Fin.elim0
  have hf : ∀ i, (forget r i).isSome = (r i).isSome := fun i => by simp [forget, RawChain.map]
  have hl : ∀ i, lab (forget r) i = lab r i := fun i => by
    unfold lab forget RawChain.map; cases r i <;> rfl
  refine (S13C0.sector_chain hr 0 fun _ _ _ c _ => hgw c).2 ⟨id, fun _ => p, forget r⟩ ⟨fun m l' g e => ?_, fun m m' _ _ h _ => h, ?_, ?_⟩
  · obtain ⟨⟨l, h, c⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ : l = l' ∧ h = g := by simpa using e2
    refine ⟨l, h, c, e1, by rw [Subsingleton.elim c Fin.elim0]; exact hp, ?_⟩
    rw [hF, local_id, chg_id]
  · intro i l h c e q hq
    refine ⟨i, by rw [hf, e]; rfl, rfl, hU.trans (half_comp.2 _ ?_).symm⟩
    have := hq.1
    simpa [walls, Side.select] using this
  · intro m m' _ _
    rw [hl, hl]
    exact ⟨Or.inl, fun h => h.resolve_right fun h => lt_irrefl _ h.2⟩

end MoT.S15B51
