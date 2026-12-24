import IGBlueprint.Lib.N69_3FinJhe
import IGBlueprint.Lib.N69_3FinRun

/-!
# Node 69.3, `JunctStep`: the ends of the outward paths

**`way_tail`**: the outward path of the copy `i` ends like the image of its last piece. **`way_head`**: the outward path of the copy `i+1` begins like the image of
its first piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Geo)
open IGBlueprint.Lib.N69_2Fin (clsV gapV Rm_mob Rm_pole Rm_zero gap_ne)
open IGBlueprint.Lib.N62_6Fin.QC (not_finite_image)

variable {a : Arrival} {i : ℕ} {C : SphereMap} {q S W : Curve}

theorem geo_pole (h : Geo C q) {z : Sph} (hz : z ∈ closure half) (e : C z = pole) : z = pole := by
  rcases N7_3Fin.closed_cases hz with h1 | rfl | ⟨x, rfl⟩
  · exact absurd (e ▸ (h.up h1).1) N42_1Fin.pole_not_half
  · rfl
  · exfalso
    by_cases hx : x = 0
    · subst hx
      exact h.fin (e ▸ (h.tip ▸ N7_3Fin.finish_mem q : C (pt 0) ∈ q.trace))
    · obtain ⟨s, hs⟩ := N19_2.exists_side hx
      rcases h.bd s x hs with h1 | ⟨y, -, h1⟩
      · exact h.fin (e ▸ h1)
      · exact N42_1Fin.realPt_ne_pole y (h1.symm.trans e)

section Slit

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
include hz

theorem toO_zero (hi : i ≠ 0) : toO a i (pt 0) = realPt a.x := by
  show a.stem.hydroChart (Rm a i (pt 0)) = _
  rw [Rm_zero fun _ => gap_ne hz.mid]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h2 : srcV a (j+1) ∈ ({a.port .left, a.port .right} : Set ℝ) := by
    rw [jS_src]; cases jS a
    exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
  rw [← hz.tip] at h2; exact h2

theorem toO_pole (hi : i ≠ a.index.natAbs) : toO a i pole = realPt a.x := by
  show a.stem.hydroChart (Rm a i pole) = _
  rw [Rm_pole hi]
  have h2 : clsV a ∈ ({a.port .left, a.port .right} : Set ℝ) := by
    unfold clsV; split_ifs
    exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
  rw [← hz.tip] at h2; exact h2

/-- The landing point has finitely many preimages. -/
theorem toO_fin (i : ℕ) : {p ∈ closure half | toO a i p = realPt a.x}.Finite := by
  have hM := Rm_mob (i := i) (gap_ne hz.mid)
  have hT := N62_7Fin.place_facts hz .right
  have h1 : {y ∈ closure half | a.stem.hydroChart y = realPt a.x}.Finite := by
    refine ((Set.toFinite ({pt 0, realPt (-a.width)} : Set Sph)).image (translate (a.port .right : ℂ))).subset ?_
    rintro y ⟨h2, h3⟩
    have e : translate (a.port .right : ℂ) (translate ((-a.port .right : ℝ) : ℂ) y) = y := by
      rw [trans_trans, add_neg_cancel, N42_1Fin.translate_zero]; rfl
    have h4 : translate ((-a.port .right : ℝ) : ℂ) y ∈ closure half := (N16_1Fin.mob_translate _).closed h2
    refine ⟨_, N63_9Fin.corner_only hz .right h4 ?_, e⟩
    show a.stem.hydroChart (translate (a.port .right : ℂ) (translate _ y)) = _
    rw [e]; exact h3
  refine Set.Finite.of_finite_image (f := Rm a i) (h1.subset ?_) hM.bij.injective.injOn
  rintro _ ⟨p, ⟨h2, h3⟩, rfl⟩
  exact ⟨hM.closed h2, h3⟩

/-- **The end of the outward path.** -/
theorem way_tail (hi : i ≠ a.index.natAbs) (hC : Geo C q) (hS0 : S.start = pt 0) (hS : S.trace ⊆ closure half) (hS1 : S.finish = pole) (hSs : S.Simple)
    (hW : W = q.join (S.map C)) (hWs : W.Simple) (hWc : W.trace ⊆ closure half) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ r ∈ Ico (0:ℝ) 1, (W.map (toO a i)).part r 1 = (S.part t 1).map (toO a i ∘ C) := by
  have hΦ := toO_cont (i := i) hz (gap_ne hz.mid)
  have hCS := hC.cont.mono hS
  have hp1 : ∀ u ∈ Ico (0:ℝ) 1, S.run u ≠ S.run 1 := fun u hu e => hu.2.ne (hSs ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ e)
  have hSm : ∀ u ∈ Icc (0:ℝ) 1, S.run u ∈ closure half := fun u hu => hS ⟨u, hu, rfl⟩
  have e1 : (S.map C).start = C (pt 0) := by rw [N6_4Fin.start_map_on hS hC.cont, hS0]
  have e2 : (S.map C).finish = pole := by rw [N6_4Fin.finish_map_on hS hC.cont, hS1, hC.inf]
  have hne : (S.map C).start ≠ (S.map C).finish := by
    rw [e1, e2, hC.tip]; exact fun e => hC.fin (e ▸ N7_3Fin.finish_mem q)
  obtain ⟨r0, hr0, h0⟩ := tail_join (A := q) (B := S.map C) (by rw [e1, hC.tip]) hne
  obtain ⟨r1, hr1, h1⟩ := tail_img hCS (fun u hu => ⟨u, ⟨le_rfl, hu.2.le⟩, fun e => hp1 u hu (by
    have h3 : S.run 1 = pole := hS1
    rw [h3, hC.inf] at e
    rw [h3]; exact geo_pole hC (hSm u ⟨hu.1, hu.2.le⟩) e)⟩) ht
  rw [← hW] at h0
  obtain ⟨r2, hr2, -, h2⟩ := tail_tail (c := W) hr0 hr1
  rw [h0, ← h1] at h2
  have hWf : W.finish = pole := by
    rw [← e2, ← h0, N59_2Fin.finish_part]
  obtain ⟨r3, hr3, h3⟩ := tail_img (c := W) (hΦ.mono hWc) (fun u hu => by
    by_contra hn
    push Not at hn
    refine not_finite_image hWs hu.1 hu.2 le_rfl ((toO_fin hz i).subset ?_)
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hWc ⟨v, ⟨hu.1.trans hv.1, hv.2⟩, rfl⟩, (hn v hv).trans ?_⟩
    rw [show W.run 1 = pole from hWf, toO_pole hz hi]) hr2
  refine ⟨r3, hr3, ?_⟩
  rw [← h3, ← h2]
  have h4 : (S.part t 1).trace ⊆ S.trace := N67_1Fin.part_sub ht.1 ht.2.le le_rfl
  exact N67_1Fin.map_map' (hCS.mono h4) (hΦ.mono (by rintro _ ⟨p, hp, rfl⟩; exact hC.maps (hS (h4 hp))))

/-- **The beginning of the outward path.** -/
theorem way_head (hi : i ≠ 0) (hS0 : S.start = pt 0) (hS : S.trace ⊆ closure half) (hSs : S.Simple) (hWs : W.Simple) (hWc : W.trace ⊆ closure half) {p s : ℝ}
    (hp : p ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (e : W.part 0 p = S.part 0 s) :
    (∃ p' ∈ Ioc (0:ℝ) 1, ∃ s' ∈ Ioc (0:ℝ) 1, (W.map (toO a i)).part 0 p' = (S.map (toO a i)).part 0 s') ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∃ t' ∈ Ioc (0:ℝ) 1, (S.map (toO a i)).part 0 t' = (S.part 0 t).map (toO a i) := by
  have hΦ := toO_cont (i := i) hz (gap_ne hz.mid)
  have hW0 : W.start = pt 0 := by
    have := congrArg Curve.start e
    rwa [N31_6.start_part, N31_6.start_part, show W.run 0 = W.start from rfl, show S.run 0 = S.start from rfl, hS0] at this
  have key : ∀ c : Curve, c.Simple → c.trace ⊆ closure half → c.start = pt 0 → ∀ u ∈ Ioc (0:ℝ) 1, ∃ r ∈ Icc 0 u, toO a i (c.run r) ≠ toO a i (c.run 0) := by
    intro c h1 h2 h3 u hu
    by_contra hn
    push Not at hn
    refine not_finite_image h1 le_rfl hu.1 hu.2 ((toO_fin hz i).subset ?_)
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨h2 ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, rfl⟩, (hn v hv).trans ?_⟩
    rw [show c.run 0 = pt 0 from h3, toO_zero hz hi]
  obtain ⟨p', hp', e1⟩ := head_img (hΦ.mono hWc) (key W hWs hWc hW0) hp
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨s', hs', e2⟩ := head_img (hΦ.mono hS) (key S hSs hS hS0) hs
    exact ⟨p', hp', s', hs', by rw [← e1, ← e2, e]⟩
  · obtain ⟨t', ht', e2⟩ := head_img (hΦ.mono hS) (key S hSs hS hS0) ht
    exact ⟨t', ht', e2.symm⟩

end Slit

end IGBlueprint.Lib.N69_3Fin
