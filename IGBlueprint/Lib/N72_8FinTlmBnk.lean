import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.8, `LandMark`: the bank on the right of the lap

`bank_wall`: if a whole bank visits the image of a real point `y > 0`, then the wall visits `y`: beyond the seam the bank is on the old band, which meets the closed half-plane in the lap only.
`emb_past`: the embedding is a function of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tlm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_7Fin (Cur lap_old map_tr)

variable {p : ConeProfile} {S : WalkTests} {x x₀ : DiskPair} {d d₀ : IGBlueprint.ConeCollision}

theorem join_sub {X Y : Curve} (h : X.finish = Y.start) : (X.join Y).trace ⊆ X.trace ∪ Y.trace := by
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split h
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t θ with h1 | h1
  · left
    have h2 : (X.join Y).run t ∈ ((X.join Y).part 0 θ).trace := by rw [N60_4Fin.part_tr _ le_rfl hθ.1 hθ.2]; exact ⟨t, ⟨ht.1, h1⟩, rfl⟩
    rwa [e1] at h2
  · right
    have h2 : (X.join Y).run t ∈ ((X.join Y).part θ 1).trace := by rw [N60_4Fin.part_tr _ hθ.1 hθ.2 le_rfl]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩
    rwa [e2] at h2

theorem part_sub {c : Curve} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : (c.part a b).trace ⊆ c.trace := by
  have aff : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2, ha.1, hb.1], by nlinarith [hs.1, hs.2, ha.2, hb.2]⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s : ℝ => c.run (a + (b - a) * s)) ((N17_2Window.continuous_run c).comp_continuousOn (by fun_prop))
  have h1 : (c.part a b).trace = (fun s : ℝ => c.run (a + (b - a) * s)) '' Icc 0 1 := hκ.trace
  rw [h1]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, aff s hs, rfl⟩

theorem join_right {X Y : Curve} (h : X.finish = Y.start) : Y.trace ⊆ (X.join Y).trace := by
  obtain ⟨θ, hθ, -, e2⟩ := N60_4Fin.join_split h
  intro y hy
  rw [← e2, N60_4Fin.part_tr _ hθ.1 hθ.2 le_rfl] at hy
  exact image_mono (Icc_subset_Icc hθ.1 le_rfl) hy

/-- **A bank is on the wall or on the old band.** -/
theorem bank_sub (hd : Cur p S x d) (s : Side) : (banks p x s).trace ⊆ ((d.walls s).map d.embed).trace ∪ (d.old s).trace := by
  obtain ⟨-, -, h1, -, e, h2, e', h3, -⟩ := hd.glu
  have h5 : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  cases s with
  | left => rw [e']; exact join_sub e
  | right =>
    have h6 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).start = d.embed (realPt d.foot) :=
      (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run h3.1)
    have h7 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).finish = d.lap.finish :=
      (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)
    have h8 := join_sub (h7.trans h5.symm)
    have h9 : d.remainder.trace ⊆ (d.old .right).trace := by rw [hd.lap.1]; exact join_right h5.symm
    have ha : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).trace ⊆ d.lap.trace := by
      show (d.lap.part _ _).trace ⊆ _
      exact part_sub (N17_2Step.firstTime_spec h3.1).1 (N17_2Step.firstTime_spec (c := d.lap) (z := d.lap.finish) ⟨1, N47_2Fin.mem1, rfl⟩).1
    rw [h2]
    refine (join_sub (by rw [N72_7Fin.start_join (h7.trans h5.symm), h6]; exact h1)).trans (union_subset_union_right _ (h8.trans (union_subset (ha.trans (lap_old hd.lap h5)) h9)))

/-- **The wall visits the point.** -/
theorem bank_wall (hg : Good p x.1) (hd : Cur p S x d) {s : Side} {y : ℝ} (hy : 0 < y) (h : d.embed (realPt y) ∈ (banks p x s).trace) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, (d.walls s).run τ = realPt y := by
  have hW : (d.walls s).trace ⊆ closure half := (hd.root.walls s).2.2.1.trans hd.root.sub
  have hc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hi := N72_6Fin.emb_inj hg hd.rcd
  rcases bank_sub hd s h with h1 | h1
  · rw [map_tr (hc.mono hW)] at h1
    obtain ⟨w, ⟨τ, hτ, e⟩, h2⟩ := h1
    have h3 : (d.walls s).run τ = realPt y := by rw [e]; exact hi (e ▸ hW ⟨τ, hτ, rfl⟩) (real_cl y) h2
    refine ⟨τ, ⟨hτ.1.lt_of_ne fun h0 => ?_, hτ.2.lt_of_ne fun h0 => ?_⟩, h3⟩
    · rw [← h0] at h3
      exact OnePoint.coe_ne_infty _ (h3.symm.trans (hd.root.walls s).1)
    · rw [h0] at h3
      cases s with
      | left => have := N43_3Fin.realPt_injective (h3.symm.trans hd.root.endL); exact hy.ne' this
      | right => have := N43_3Fin.realPt_injective (h3.symm.trans hd.root.endR); linarith [hd.root.foot.2]
  · obtain ⟨R, hE⟩ := N72_7Fin.Fnr.old_em hg (N72_5Fin.rec_old hg hd.rcd).1
    have he := N72_7Fin.Fnr.emb_em hg hd.rcd
    have h2 : d.embed (realPt y) ∈ d.old.closed ∩ N72_3Fin.Lap.Em x.1 (T p x.1) '' closure half := ⟨Or.inr (by cases s; exacts [Or.inl h1, Or.inr h1]), _, real_cl y, (he (real_cl y)).symm⟩
    rw [hE.meet] at h2
    obtain ⟨_, ⟨y', hy', rfl⟩, h3⟩ := h2
    rw [← he (real_cl y')] at h3
    have := N43_3Fin.realPt_injective (hi (real_cl y') (real_cl y) h3)
    linarith [hy'.2]

/-- **The embedding is known from the past.** -/
theorem emb_past (hg : Good p x.1) (hd : d.record p x) (hg₀ : Good p x₀.1) (hd₀ : d₀.record p x₀) (hT : T p x.1 = T p x₀.1) (hW : ∀ u ≤ T p x₀.1, x.1.W u = x₀.1.W u) (y : ℝ) :
    d.embed (realPt y) = d₀.embed (realPt y) := by
  have h0 : 0 ≤ ((y : ℂ)).im := by simp
  rw [show realPt y = pt (y : ℂ) from rfl, N72_7Fin.Fnr.emb_pt hg hd h0, N72_7Fin.Fnr.emb_pt hg₀ hd₀ h0]
  unfold N72_3Fin.Lap.em
  rw [hT, hW _ le_rfl, N28_1Fin.radialCoverInv_congr (N77_2Fin.inv_congr' fun u hu => by rw [hW u hu])]

end IGBlueprint.Lib.N72_8Fin.Tlm
