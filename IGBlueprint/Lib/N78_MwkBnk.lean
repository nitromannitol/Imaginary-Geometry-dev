import IGBlueprint.Lib.N78_MwkTxt
import IGBlueprint.Lib.N78_MomTop

/-!
# Node 78.1, the continuation up to the first contact with the seed line

`bankAgree_of`: where the seed line and the boundary line have merged, the continuation and the rest of the boundary line are equal, or they agree up to a contact with the
seed line in the open half plane. This is the proof of `N78_Mom.contMergeStep_of` without `BankStep`: if there is no common contact, the two never separate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mwk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N79_1Pos (discRay subarc_eq)
open IGBlueprint.Lib.N79_1Cov (discOut)

/-- The new clause for the continuation `contLine`. -/
def BankAgreeStep : Prop := Always fun _ _ _ L X C _ => Merged X L → AgreeToBank (afterEnd X L) C L

/-- **The new clause**, without any statement at the bank. -/
theorem bankAgree_of (h1 : LandStep) (h2 : ShapeStep) (h3 : BeginStep) (h4 : InnerStep) (h5 : RealStep) : BankAgreeStep := by
  intro p hp j z hz
  have hq := hp.1
  have hw := moving_legal hp j
  filter_upwards [h1 p hp j z hz, h2 p hp j z hz, h3 p hp j z hz, h4 p hp j z hz, h5 p hp j z hz, ae_stem (w := movingWord p j) hq hz,
    ae_chordX hq hw, ae_runs hq hw, ae_rays_apart (w := movingWord p j) hq, ae_lines_apart (w := movingWord p j) hq,
    ae_lines_simple (w := movingWord p j) hq] with h a1 a2 a3 a4 a5 hst hX hR n1 n2 n3 hM
  set L := seedCurve p.q (movingWord p j) z 0 h with hLd
  set X := graphPath p.q (movingWord p j) h with hXd
  set a := arr p.q (movingWord p j) z h with had
  by_cases hf : L.finish = pole
  · have hG : ¬ Goes a := fun hG => by
      have e : a.stem.finish = realPt a.x := hG.1.1.2.2
      rw [hst, hf] at e
      exact OnePoint.coe_ne_infty _ e.symm
    refine Or.inl ?_
    rw [after_pole hX.1 hX.2.1 hf]
    have e : contLine p.q (movingWord p j) z h = Curve.const a.stem.finish := by unfold contLine; exact ite_eq_right hG
    rw [e, hst, hf]
  have hG := a1 hM hf
  have a3 := a3 hM hG
  have a4 := a4 hG
  have a5 := a5 hG
  obtain ⟨c1, c2, c3, c4⟩ := a2 hG
  set C := contLine p.q (movingWord p j) z h with hC
  set A := afterEnd X L with hA
  have hLX : L.finish ∈ X.trace := by
    obtain ⟨t, ht, -, hs⟩ := hM
    exact hs (mem_image_of_mem _ ⟨ht.2.le, le_rfl⟩)
  obtain ⟨hτ, hτX⟩ := first_at hLX (by rw [hX.2.1]; exact hf)
  have hAX : A = X.part (X.firstTime {L.finish}) 1 := rfl
  have hAs : A.Simple := hAX ▸ N4_5B.simple_part hX.1 hτ.1 hτ.2 le_rfl
  have hA0 : A.run 0 = L.finish := (N47_3Fin.run_part_zero X _ 1).trans hτX
  have hA1 : A.run 1 = pole := (N47_3Fin.run_part_one X _ 1).trans hX.2.1
  have hAt : A.trace ⊆ closure half := by
    rw [hAX, N15_1.trace_part X hτ.1 hτ.2.le le_rfl]
    exact (image_mono (Icc_subset_Icc_left hτ.1)).trans hX.2.2
  have h0 : A.run 0 = C.run 0 := hA0.trans c2.symm
  by_cases hc : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, A.run s = C.run t ∧ A.run '' Icc 0 s = C.run '' Icc 0 t ∧ A.run s ∈ half ∧ A.run s ∈ L.trace
  · obtain ⟨s, hs, t, ht, e, he, k1, k2⟩ := hc
    exact Or.inr ⟨s, ⟨hs.1, hs.2.le⟩, t, ⟨ht.1, ht.2.le⟩, he, e, k1, k2⟩
  refine Or.inl ?_
  have hgo : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, A.run s = C.run t → A.run '' Icc 0 s = C.run '' Icc 0 t →
      ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, A.run '' Icc s u = C.run '' Icc t v := by
    intro s hs t ht e he
    have hsp : A.run s ≠ pole := fun h => hs.2.ne (hAs ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hA1.symm))
    rcases half_or_real (hAt (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)) hsp with hH | ⟨y, hy⟩
    · by_cases hL : C.run t ∈ L.trace
      · exact absurd ⟨s, hs, t, ht, e, he, hH, e ▸ hL⟩ hc
      obtain ⟨d, hd, x, y, l1, l2, l3, l4, l5⟩ := ray_moves hX.1 hτ hAX hR.1 hs hH
      obtain ⟨d', hd', x', y', l1', l2', l3', l4', l5'⟩ := a4 t ht (e ▸ hH) hL
      obtain ⟨u, v, m1, m2, m3, m4⟩ := subarc_eq hAs l1 (l2.trans l3) l4 l5
      obtain ⟨u', v', m1', m2', m3', m4'⟩ := subarc_eq c1 l1' (l2'.trans l3') l4' l5'
      refine go_on hAs c1 h0 hs ht he l1 l2 l3 l4 l1' l2' l3' l4' ?_
      have h7 := n1 d d' hd hd' u v u' v' m1 m2 m3 m1' m2' m3'
      rw [m4, m4'] at h7
      exact h7 (N4_5B.simple_part hAs l1 (l2.trans l3) l4) (N4_5B.simple_part c1 l1' (l2'.trans l3') l4')
    · obtain ⟨d, r, hr, hd, x, y, l1, l2, l3, l4, l5⟩ := line_moves hX.1 hτ hAX hR.2 hs hy
      obtain ⟨d', r', hr', hd', x', y', l1', l2', l3', l4', l5'⟩ := a5 t ht _ (e.symm.trans hy)
      have s1 := through_simple hAs (n3 d hd) l1 (l2.trans l3) l4 l5
      have s2 := through_simple c1 (n3 d' hd') l1' (l2'.trans l3') l4' l5'
      obtain ⟨u, v, m1, m2, m3, m4⟩ := subarc_eq hAs l1 (l2.trans l3) l4 l5
      obtain ⟨u', v', m1', m2', m3', m4'⟩ := subarc_eq c1 l1' (l2'.trans l3') l4' l5'
      refine go_on hAs c1 h0 hs ht he l1 l2 l3 l4 l1' l2' l3' l4' ?_
      rw [← m4, ← m4']
      exact N79_1PosSho.noBranch_part s1 s2 (n2 d d' _ _ s1 s2) m1 m2 m3 m1' m2' m3'
  have fin : ∀ {A C : Curve}, C.Simple → A.run 1 = pole → C.run 1 = pole → A.Prefix C → A = C := by
    rintro A C hC e1 e2 ⟨t, ht, e⟩
    have e3 : C.run t = pole := by
      rw [← e1, ← e]; exact (N47_3Fin.run_part_one C 0 t).symm
    have e4 : t = 1 := hC ht ⟨zero_le_one, le_rfl⟩ (e3.trans e2.symm)
    rw [← e, e4, N1_1.part_zero_one]
  rcases N79_1Nest.prefix_or_prefix hAs c1 h0 a3 hgo with hP | hP
  · exact (fin c1 hA1 c3 hP).symm
  · exact fin hAs c3 hA1 hP

/-- `ContToBankStep` of `N78_MobTxt`, first form: with the clause "or up to the end". -/
theorem toBank_of (h : BankAgreeStep) : Always fun _ _ _ L X C a => Merged X L → Goes a →
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, (afterEnd X L).run '' Icc 0 u = C.run '' Icc 0 v ∧
      (u = 1 ∨ ((afterEnd X L).run u ∈ half ∧ (afterEnd X L).run u ∈ L.trace)) := by
  intro p hp j z hz
  filter_upwards [h p hp j z hz] with h a1 hM _
  rcases a1 hM with e | ⟨u, hu, v, hv, e, -, k1, k2⟩
  · exact ⟨1, ⟨one_pos, le_rfl⟩, 1, ⟨one_pos, le_rfl⟩, by rw [e], Or.inl rfl⟩
  · exact ⟨u, hu, v, hv, e, Or.inr ⟨k1, k2⟩⟩

end IGBlueprint.Lib.N78_Mwk
