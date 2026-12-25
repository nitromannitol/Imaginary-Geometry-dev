import IGBlueprint.Lib.N47_2FinBanGap
import MoT.S28C1B
import MoT.S28C1Def

/-!
# Piece 28.C1, C: the gaps between the library walls `L`, `R` are the pieces between the walls of the text

`runs_along`: a chart runs along its bank as a simple curve does. `gap_piece`: every gap `C` of `L`, `R` gives a piece `p` between
`changeEnds R` (left) and `changeEnds L` (right), with `p.U` the image of `C.U`, from the entrance to the exit of `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S28C1

open MoT.For
open IGBlueprint.Lib.N17_3Fin (onSide right_iff left_iff homeo_comp between_iff)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N17_1Fin (Front)

local notation "I" => unitInterval

/-- **A chart runs along its bank as the curve does.** -/
theorem runs_along {F : SphereMap} {U : Region} {x y : Sph} (hF : StripChart F U x y) {s : Side} {W : Curve} (hW : W.Simple)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hx : W.run a = x) (hbank : bank F s = W.run '' Ioo a b) :
    ∃ u, RunsAlong F s W a b u := by
  have hI : Icc a b ⊆ I := Icc_subset_Icc ha hb
  let g : ℝ≥0 → Sph := fun t => F (realPt (s.sign * t))
  have hcl : ∀ t : ℝ, realPt t ∈ closure half := N9_8.realPt_mem_closure_half
  have hgc : Continuous g := hF.1.1.2.comp_continuous (N14_1.isEmbedding_realPt.continuous.comp (by fun_prop)) fun _ => hcl _
  have hgi : Function.Injective g := fun t r h => by
    have h1 := N14_1.isEmbedding_realPt.injective (hF.2 (hcl _) (hcl _) h)
    exact NNReal.coe_injective (mul_left_cancel₀ (N4_5G.sign_ne s) h1)
  have hg0 : g 0 = W.run a := by
    show F (realPt (s.sign * ((0 : ℝ≥0) : ℝ))) = _
    rw [NNReal.coe_zero, mul_zero, ← N17_1Fin.pt_zero_real, hF.1.2.1, hx]
  have hgb : ∀ t : ℝ≥0, 0 < t → g t ∈ W.run '' Ioo a b := fun t ht => by
    rw [← hbank]
    exact ⟨_, ⟨_, N47_2Fin.sign_ray (NNReal.coe_pos.2 ht), rfl⟩, rfl⟩
  have hgm : ∀ t : ℝ≥0, ∃ r : Icc a b, W.run r = g t := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨⟨a, le_rfl, hab.le⟩, hg0.symm⟩
    · obtain ⟨r, hr, e⟩ := hgb t (pos_iff_ne_zero.2 ht)
      exact ⟨⟨r, hr.1.le, hr.2.le⟩, e⟩
  choose v hv using hgm
  let j : Icc a b → Sph := fun r => W.run r
  have hj : IsEmbedding j := by
    have hc : Continuous j := (N17_2Window.continuous_run W).comp continuous_subtype_val
    exact (hc.isClosedEmbedding fun r r' h => Subtype.ext (hW (hI r.2) (hI r'.2) h)).isEmbedding
  have hvc : Continuous v := hj.isInducing.continuous_iff.2 (hgc.congr fun t => (hv t).symm)
  have hvi : Function.Injective v := fun t r h => hgi (by rw [← hv t, ← hv r, h])
  have hv0 : (v 0 : ℝ) = a := hW (hI (v 0).2) (hI ⟨le_rfl, hab.le⟩) ((hv 0).trans hg0)
  have hmono : StrictMono fun t => (v t : ℝ) := by
    rcases (continuous_subtype_val.comp hvc).strictMono_of_inj (Subtype.val_injective.comp hvi) with h | h
    · exact h
    · have h1 : (v 1 : ℝ) < v 0 := h one_pos
      rw [hv0] at h1; exact absurd (v 1).2.1 (not_le.2 h1)
  refine ⟨fun t => v t.toNNReal, ha, hab, hb, ?_, fun t ht r hr htr => hmono ((Real.toNNReal_lt_toNNReal_iff hr).2 htr), ?_, fun t ht => ?_⟩
  · exact (continuous_subtype_val.comp (hvc.comp continuous_real_toNNReal)).continuousOn
  · refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr, e⟩ := hgb t.toNNReal (Real.toNNReal_pos.2 ht)
      have : r = v t.toNNReal := hW (hI ⟨hr.1.le, hr.2.le⟩) (hI (v _).2) (e.trans (hv _).symm)
      show (v t.toNNReal : ℝ) ∈ _
      rw [← this]; exact hr
    · have h1 : W.run r ∈ bank F s := hbank ▸ mem_image_of_mem _ hr
      obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
      obtain ⟨t, ht', rfl⟩ := N47_2Fin.ray_sign ht
      refine ⟨t, ht', hW (hI (v _).2) (hI ⟨hr.1.le, hr.2.le⟩) ((hv _).trans ?_)⟩
      show F (realPt (s.sign * (t.toNNReal : ℝ))) = _
      rw [Real.coe_toNNReal _ ht'.le]; exact e
  · refine Eq.trans ?_ (hv _).symm
    show _ = F (realPt (s.sign * (t.toNNReal : ℝ)))
    rw [Real.coe_toNNReal _ (le_of_lt ht)]

variable {L R c : Curve} {C : Chamber}

/-- The walls of the text as a family. -/
def swap (L R : Curve) : Curve × Curve := (changeEnds R, changeEnds L)

/-- The wall of the side `s` is the reverse of this one. -/
def orig (L R : Curve) (s : Side) : Curve := s.select R L

theorem pair_swap (L R : Curve) (s : Side) : pair (swap L R) s = changeEnds (orig L R s) := by cases s <;> rfl

theorem orig_good (h : frontierOrder L R c) (s : Side) : Good (orig L R s) := by
  cases s
  · exact ⟨h.2.1, h.2.2.2.1⟩
  · exact ⟨h.1, h.2.2.1⟩

theorem orig_prec (hC : C.gap L R) (s : Side) : (orig L R s).precedes C.leave C.enter := by
  cases s
  · exact hC.2.2.2.1
  · exact hC.2.2.1

theorem gap_ne (hC : C.gap L R) : C.leave ≠ C.enter := (N17_3Fin.marked_ne hC.1).symm

/-- An arc of a wall seen from the other end. -/
theorem arc_ex {W : Curve} (hW : Good W) {x y : Sph} (h : W.precedes x y) (hxy : x ≠ y) :
    (changeEnds W).precedes (exH y) (exH x) ∧ ((changeEnds W).between (exH y) (exH x)).trace = exH '' (W.between x y).trace ∧
      ((changeEnds W).between (exH y) (exH x)).openTrace = exH '' (W.between x y).openTrace := by
  have hg := N6_5Fin.good_changeEnds hW
  exact N15_8Fin.arc_move (K := univ) exH.continuous.continuousOn exH.injective.injOn hW.1 hg.1 (subset_univ _)
    (N6_6Pocket.trace_changeEnds W) (N17_2Ends.start_changeEnds W) h hxy

/-- The arc between two points of a simple curve. -/
theorem arc_run {W : Curve} (hW : W.Simple) {x y : Sph} (h : W.precedes x y) (hxy : x ≠ y) :
    0 ≤ W.firstTime {x} ∧ W.firstTime {x} < W.firstTime {y} ∧ W.firstTime {y} ≤ 1 ∧ W.run (W.firstTime {x}) = x ∧
      W.run (W.firstTime {y}) = y ∧ (W.between x y).trace = W.run '' Icc (W.firstTime {x}) (W.firstTime {y}) ∧
      (W.between x y).openTrace = W.run '' Ioo (W.firstTime {x}) (W.firstTime {y}) := by
  have hx := N17_2Step.firstTime_spec h.1
  have hy := N17_2Step.firstTime_spec h.2.1
  have hlt : W.firstTime {x} < W.firstTime {y} := lt_of_le_of_ne h.2.2 fun e => hxy (by rw [← hx.2, ← hy.2, e])
  exact ⟨hx.1.1, hlt, hy.1.2, hx.2, hy.2, N47_2Fin.trace_between h, N15_1.openTrace_part' hW hx.1.1 hlt hy.1.2⟩

theorem ex_ray (s : Side) : exH '' s.physicalRay = s.opp.physicalRay := by
  have h1 : ∀ s : Side, exH '' s.physicalRay ⊆ s.opp.physicalRay := fun s => by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := N47_2Fin.ray_sign ht
    exact ⟨_, N47_2Fin.sign_ray (inv_pos.2 hr), (N7_4.exchange_realPt_sign hr).symm⟩
  refine (h1 s).antisymm fun q hq => ?_
  have h2 := h1 s.opp (mem_image_of_mem _ hq)
  rw [opp_opp] at h2
  exact ⟨_, h2, exH_exH q⟩

theorem gap_half (hC : C.gap L R) : C.U ⊆ half := by
  obtain ⟨-, ⟨V, ⟨z, -, -, -, rfl⟩, e⟩, -⟩ := hC
  rw [e]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, (connectedComponentIn_subset _ _ hw).1, rfl⟩

/-- The chart of a gap, seen from the other end: from the entrance to the exit, with the walls of the text on its banks. -/
theorem gap_chart (h : frontierOrder L R c) (hC : C.gap L R) : ∃ F, StripChart F (exH '' C.U) (exH C.enter) (exH C.leave) ∧
    ∀ s, bank F s = exH '' ((orig L R s).between C.leave C.enter).openTrace := by
  obtain ⟨f, hf, hl, hr⟩ := N47_2Fin.gap_fits h hC
  have h1 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half (N17_3Fin.mob_strip N16_1Fin.mob_exchange)
    (N15_7Fin.chart_exchange hf) (gap_half hC)
  refine ⟨_, h1, fun s => ?_⟩
  have h2 : bank (exchange ∘ f ∘ exchange) s = exH '' bank f s.opp := by
    show _ = exH '' (f '' s.opp.physicalRay)
    rw [← ex_ray, image_image, image_image]; rfl
  rw [h2]
  cases s
  · exact congrArg _ hr
  · exact congrArg _ hl

/-- The gap as a component off the two walls of the text. -/
theorem gap_comp (hC : C.gap L R) :
    IsComp (half \ ((pair (swap L R) .left).trace ∪ (pair (swap L R) .right).trace)) (exH '' C.U) := by
  obtain ⟨q, h1, -, -, h2⟩ := between_iff.1 hC.2.1
  refine ⟨exH q, ?_, ?_⟩
  · rw [pair_swap, pair_swap, N6_6Pocket.trace_changeEnds, N6_6Pocket.trace_changeEnds, ← image_union]
    exact (exH_diff _).subset (mem_image_of_mem _ h1)
  · rw [pair_swap, pair_swap, N6_6Pocket.trace_changeEnds, N6_6Pocket.trace_changeEnds, ← image_union, h2, homeo_comp exH h1]
    exact congrArg (fun S => connectedComponentIn S (exH q)) (exH_diff _)

/-- **A gap of the library is a piece.** -/
theorem gap_piece (h : frontierOrder L R c) (hC : C.gap L R) : ∃ p, IsPiece half (pair (swap L R)) p ∧ p.U = exH '' C.U := by
  obtain ⟨F, hF, hb⟩ := gap_chart h hC
  have hne := gap_ne hC
  have key : ∀ s, let W := pair (swap L R) s
      W.Simple ∧ W.precedes (exH C.enter) (exH C.leave) ∧ bank F s = (W.between (exH C.enter) (exH C.leave)).openTrace := fun s => by
    intro W
    have e : W = changeEnds (orig L R s) := pair_swap L R s
    have h1 := arc_ex (orig_good h s) (orig_prec hC s) hne
    rw [e]
    exact ⟨(N6_5Fin.good_changeEnds (orig_good h s)).1, h1.1, (hb s).trans h1.2.2.symm⟩
  have hne' : exH C.enter ≠ exH C.leave := fun e => hne (exH.injective e).symm
  have hu : ∀ s, ∃ u, RunsAlong F s (pair (swap L R) s) ((pair (swap L R) s).firstTime {exH C.enter})
      ((pair (swap L R) s).firstTime {exH C.leave}) u := fun s => by
    obtain ⟨k1, k2, k3⟩ := key s
    obtain ⟨a1, a2, a3, a4, -, -, a5⟩ := arc_run k1 k2 hne'
    exact runs_along hF k1 a1 a2 a3 a4 (k3.trans a5)
  choose u hu using hu
  refine ⟨⟨exH '' C.U, F, _, _, u⟩, ⟨gap_comp hC, fun s => ⟨?_, hu s⟩⟩, rfl⟩
  obtain ⟨k1, k2, k3⟩ := key s
  obtain ⟨-, -, -, a4, a5, -⟩ := arc_run k1 k2 hne'
  have e : ChordChart F (exH '' C.U) ((pair (swap L R) s).run ((pair (swap L R) s).firstTime {exH C.enter}))
      ((pair (swap L R) s).run ((pair (swap L R) s).firstTime {exH C.leave})) := by rw [a4, a5]; exact hF.1
  exact e

end MoT.S28C1
