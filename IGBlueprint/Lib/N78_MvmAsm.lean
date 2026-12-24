import IGBlueprint.Lib.N78_MvmGeo
import IGBlueprint.Lib.N78_MvmRec
import IGBlueprint.Lib.N78_Mvr
import IGBlueprint.Lib.N78_MomRst
import IGBlueprint.Lib.N78_MwkTop

/-!
# Node 78.1: `MergeTieStep` from its parts

`mergeTieStep_of`: from `OnceStep`, `TipStep`, `CornerStep` and `PathSidesStep`. For each set `C` of the countable family the line `X` stopped at `C` is put
to the record; at the merge point one of the sets stops `X` soon after the point, and then nothing is added to the removed set. The ties are read on
the line and the seed line alone (`CornerStep`, `joinTie_of`), pass to the larger record (`Follows`), and from there back to the given one (`Same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvm

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvk IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N78_Mct (SetRec)

attribute [local instance] CurveBorel.sph_secondCountable

variable {q : ℝ} {w : Word} {z : ℂ}

/-- The seed line: from inside, inside up to its end, which is on the wall. -/
theorem ae_seed (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, (seedCurve q w z 0 h).trace ⊆ closure half ∧ (seedCurve q w z 0 h).finish ∉ half ∧
    ∀ v ∈ Icc (0 : ℝ) 1, (seedCurve q w z 0 h).run v ≠ (seedCurve q w z 0 h).finish → (seedCurve q w z 0 h).run v ∈ half := by
  have hW := N62_2Fin.ae_wlk (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hW
  filter_upwards [hW] with h ⟨p, h1⟩
  rw [show seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h]
  have hin : ∀ x ∈ (halfPath q 0 (N7_1H.stepsOf q w) z h).trace, x ≠ p → x ∈ half := fun x hx hne => by
    rcases (h1.trace x).1 hx with e | e | ⟨s, hs, e⟩
    · exact absurd e hne
    · exact e ▸ ⟨z, hz, rfl⟩
    · exact e ▸ ⟨_, (N43_2Fin.path_of_fine h1.fine).maps hs, rfl⟩
  refine ⟨fun x hx => ?_, h1.finish ▸ N78_Mvr.frontier_off h1.front, fun v hv hne => hin _ ⟨v, hv, rfl⟩ (h1.finish ▸ hne)⟩
  by_cases e : x = p
  · exact e ▸ h1.front.1
  · exact subset_closure (hin x hx e)

/-- **`MergeTieStep`** from its parts. -/
theorem mergeTieStep_of (hO : OnceStep) (hT : TipStep) (hC : CornerStep) (hP : PathSidesStep) : MergeTieStep := by
  intro q w z hq hw hz K _ F S D hFm hD hsub g R
  have hJ : JoinReadStep := N78_Mwk.joinReadStep
  have hr := N5_2.ready_of_legal hw
  have hchi : chi q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  -- the records
  obtain ⟨gL, RL⟩ := ray_rec (w := w) (θ := 0) N78_Mth.seedThin hq hz
  choose gY RY using fun i => stop_rec hq hr (fam_closed i)
  choose g₀ R₀ using fun i => pair_rec hJ hq (RY i) RL
  choose g₁ R₁ using fun i => pair_rec hJ hq R (R₀ i)
  have a1 := fun i => same_of hJ hq (f := Prod.fst) measurable_fst (R₀ i) (RY i) (fun _ => rfl) fun _ => subset_union_left
  have a2 := fun i => same_of hJ hq (f := Prod.snd) measurable_snd (R₀ i) RL (fun _ => rfl) fun _ => subset_union_right
  have a3 := fun i => same_of hJ hq (f := Prod.snd) measurable_snd (R₁ i) (R₀ i) (fun _ => rfl) fun _ => subset_union_right
  have a4 := fun i => same_of hJ hq (f := Prod.fst) measurable_fst (R₁ i) R (fun _ => rfl) fun _ => subset_union_left
  have a5 := fun i => hT q w hq hr _ (fam_closed i) (gY i) (RY i)
  have a6 := fun i => hP q w hq hr _ (fam_closed i) (gY i) (RY i)
  have : Countable (TopologicalSpace.countableBasis Sph × Bool) := by
    have := (TopologicalSpace.countable_countableBasis Sph).to_subtype
    infer_instance
  filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2, ae_all_iff.2 a3, ae_all_iff.2 a4, ae_all_iff.2 a5, ae_all_iff.2 a6,
    N78_Mvr.raySidesStep q w z 0 hq hw hz gL RL, hO q w z hq hw hz, hsub, N78_Mom.ae_chordX hq hw, N79_1PosSta.ae_graph hq hr, ae_seed (w := w) hq hz,
    seedCurve_eq (w := w) (θ := 0) hq hz] with h b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  rw [b13] at b2 b7
  intro t ht he hne hLX
  set X := graphPath q w h with hXd
  set L := seedCurve q w z 0 h with hLd
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hoff : ∀ v ∈ Ico 0 (X.firstTime (D (F h))), X.run v ∉ L.trace := fun v hv hv' =>
    absurd (time_le ⟨hv.1, hv.2.le.trans (N15_3G1Cut.firstTime_mem X _).2⟩ (b9.1 hv')) (not_le.2 hv.2)
  obtain ⟨c1, c2, c3⟩ := b8 _ (N15_3G1Cut.firstTime_mem X (D (F h))) t ht (by
    rw [he, show (X.through (D (F h))).finish = (X.through (D (F h))).run 1 from rfl, run_through X _ h1I, mul_one]) hoff hne hLX
  have hpole : (pole : Sph) ∉ half := by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
  obtain ⟨i, u, M, e1, e2⟩ := exists_merge b10.1 (b10.2.1 ▸ hpole) (by
    rw [show X.run 0 = pt 0 from b11.2.1]; exact N78_Mse.zero_not_half) b10.2.2 b12.1 b12.2.2 b12.2.1 b9.1 ⟨c1, ht.2⟩ he hne hLX c2 c3
  set Y := X.through (fam i) with hYd
  have hY0 : Y.run u = (X.through (D (F h))).finish := M.hit.trans he
  -- the two lines alone
  have d1 : Same Y.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) (gY i Y) (g₀ i (Y, seedLine q w z 0 h)) := by
    have := (b1 i).1; simp only [b13] at this; exact this
  have d1' : Follows q Y.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) (gY i Y) (g₀ i (Y, seedLine q w z 0 h)) := by
    have := (b1 i).2; simp only [b13] at this; exact this
  have d2 : Same L.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) (gL (seedLine q w z 0 h)) (g₀ i (Y, seedLine q w z 0 h)) :=
    (b2 i).1
  have d2' : Follows q L.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) (gL (seedLine q w z 0 h)) (g₀ i (Y, seedLine q w z 0 h)) :=
    (b2 i).2
  have sL : SideValues q L.finiteTrace (gL (seedLine q w z 0 h)) L 0 := b7.1
  have sY₀ := d1'.side hchi subset_rfl (b6 i).1
  have sL₀ := d2'.side hchi subset_rfl sL
  obtain ⟨k1, k2⟩ := hC q hq Y L u t _ _ _ M (b5 i) sL sY₀ sL₀ d1 d2
  have k3 := joinTie_of M sY₀ sL₀
  -- to the larger record and back
  have hpart : (X.through (D (F h))).finiteTrace ⊆ Y.finiteTrace := by
    rw [← e1]
    rintro x ⟨v, hv, e⟩
    exact ⟨u * v, unitInterval.mul_mem M.mem hv, by rw [← part_at M hv]; exact e⟩
  have hTT : (S (F h) ∪ (X.through (D (F h))).finiteTrace) ∪ (Y.finiteTrace ∪ L.finiteTrace) = S (F h) ∪ (X.through (D (F h))).finiteTrace :=
    union_eq_self_of_subset_right (union_subset (e2.trans (union_subset subset_union_right (b9.2.trans subset_union_left))) (b9.2.trans subset_union_left))
  have f3 : Follows q (Y.finiteTrace ∪ L.finiteTrace) (S (F h) ∪ (X.through (D (F h))).finiteTrace) (g₀ i (Y, seedLine q w z 0 h))
      (g₁ i ((F h, X.through (D (F h))), (Y, seedLine q w z 0 h))) := by
    have := (b3 i).2; simp only [b13] at this; rw [hTT] at this; exact this
  have f4 : Same (S (F h) ∪ (X.through (D (F h))).finiteTrace) (S (F h) ∪ (X.through (D (F h))).finiteTrace) (g (F h, X.through (D (F h))))
      (g₁ i ((F h, X.through (D (F h))), (Y, seedLine q w z 0 h))) := by
    have := (b4 i).1; simp only [b13] at this; rw [hTT] at this; exact this
  rw [e1] at k1 k2 k3
  rw [hY0] at k1 k2 k3
  have m1 : (X.through (D (F h))).finiteTrace ⊆ Y.finiteTrace ∪ L.finiteTrace := hpart.trans subset_union_left
  have m2 : L.finiteTrace ⊆ Y.finiteTrace ∪ L.finiteTrace := subset_union_right
  have n1 : (X.through (D (F h))).finiteTrace ⊆ S (F h) ∪ (X.through (D (F h))).finiteTrace := subset_union_right
  have n2 : L.finiteTrace ⊆ S (F h) ∪ (X.through (D (F h))).finiteTrace := b9.2.trans subset_union_left
  have hz' : ∀ x : ℂ, pt x = (X.through (D (F h))).finish → x ∈ Y.finiteTrace ∪ L.finiteTrace ∨ x.im = 0 := fun x hx => .inl (m1 ⟨1, h1I, hx.symm⟩)
  exact ⟨cusp_back f4 n1 n2 (f3.cusp hchi m1 m2 hz' k1), cusp_back f4 n2 n1 (f3.cusp hchi m2 m1 hz' k2), join_back f4 n1 n2 (f3.join hchi m1 m2 hz' k3)⟩

end IGBlueprint.Lib.N78_Mvm
