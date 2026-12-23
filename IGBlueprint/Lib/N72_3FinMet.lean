import IGBlueprint.Lib.N72_3FinNor
import IGBlueprint.Lib.N72_3FinRfl
import IGBlueprint.Lib.N68_3FinRot

/-!
# Node 72.3: `MeetStep`

The path after the collision, turned to the angle `0`, is a path of one force; it is independent of the past, and the law of its foot has no null set. So
the foot is not in the null set of the contacts of the lap with the left bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop sib_atCut sib_refl)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N60_4Fin (turnBy turnBy_pt turnBy_cont)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

variable {p : ConeProfile} {r : Radial}

/-- The turned path has the same band. -/
theorem Root.turn {K c : ℝ} {e : Prop} {u : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber} (hw : Whole u) (hA : AllGen u.W) (hC : u ∈ Cset)
    (h : Root K e (nor c u) Y Z q V) : Root K e u Y Z q V := by
  have hW := nor_W (c := c) hC
  have hc := (turnBy_cont (cis (u.W 0)) (N60_2Fin.cis_ne _))
  have h0 : (nor c u).W 0 = 0 := by rw [hW]; ring
  have e1 : u.path = (nor c u).path.map (turnBy (cis (u.W 0))) := by
    have hw' := N68_3Fin.rot_whole hw hA (-u.W 0)
    have e2 : ∀ s, pathF (nor c u) s = pathF (N68_3Fin.rot (-u.W 0) u) s := fun s => by
      unfold pathF Radial.tip
      rw [hW]; rfl
    have hcp : ContinuousOn (pathF (nor c u)) unitInterval := hw'.cont_path.congr fun s _ => e2 s
    rw [path_def (nor c u), N62_7Fin.map_ofFun hcp (hc.comp_continuousOn hcp), path_def]
    refine N1_2.ofFun_congr fun s hs => ?_
    show _ = turnBy _ (pathF (nor c u) s)
    rw [e2]
    unfold pathF
    by_cases h1 : s < 1
    · rw [ite_eq_left h1, ite_eq_left h1, turnBy_pt, N68_3Fin.rot_tip hA, N68_3Fin.cis_back]
    · rw [ite_eq_right h1, ite_eq_right h1, turnBy_pt, mul_zero]
  have hY : ContinuousOn ConeCollision.raw Y.trace := h.cont.mono h.cover
  have hne : ∀ z, ConeCollision.raw z ≠ pole := fun z => by
    unfold ConeCollision.raw; split_ifs <;> exact OnePoint.coe_ne_infty _
  have hF : ∀ a : ℝ, (fun z => pt (cis a * value (ConeCollision.raw z))) = turnBy (cis a) ∘ ConeCollision.raw := fun a => by
    funext z
    obtain ⟨x, hx⟩ : ∃ x : ℂ, ConeCollision.raw z = pt x := by
      unfold ConeCollision.raw; split_ifs <;> exact ⟨_, rfl⟩
    show _ = turnBy (cis a) (ConeCollision.raw z)
    rw [hx]; rfl
  refine { h with path := ?_ }
  rw [e1, ← h.path, h0, hF, hF, N60_4Fin.map_comp ((turnBy_cont _ (N60_2Fin.cis_ne _)).comp_continuousOn hY) hc.continuousOn]
  refine N60_4Fin.map_congr fun x _ => ?_
  obtain ⟨y, hy⟩ : ∃ y : ℂ, ConeCollision.raw x = pt y := by
    unfold ConeCollision.raw; split_ifs <;> exact ⟨_, rfl⟩
  show turnBy _ (ConeCollision.raw x) = turnBy _ (turnBy _ (ConeCollision.raw x))
  rw [hy, turnBy_pt, turnBy_pt, turnBy_pt, cis_0, one_mul]

theorem total_marked (p : ConeProfile) : (markedWord p).total = p.c := by
  have h1 : ∀ a : CircleWord, a.total = (a.data.map fun z => z.2.1).sum := fun a => Fin.sum_univ_fun_getElem a.data fun z => z.2.1
  rw [h1]
  simp only [markedWord, ConeProfile.circular, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.map_map, List.sum_cons, List.sum_nil,
    N8_3Fin.total_eq_sum, Word.atSide, Side.select]
  have e : ∀ l : List (ℝ × ℝ), (List.map ((fun z : ℝ × ℝ × ℤ => z.2.1) ∘ fun z : ℝ × ℝ => (z.1, z.2, (0 : ℤ))) l).sum = (l.map Prod.snd).sum := fun l => rfl
  have e' : (List.map ((fun z : ℝ × ℝ × ℤ => z.2.1) ∘ fun z : ℝ × ℝ => (fullTurn + z.1, z.2, (0 : ℤ))) p.word.left.reverse).sum = (p.word.left.map Prod.snd).sum := by
    rw [List.map_reverse, List.sum_reverse]; rfl
  rw [e, e']
  simp only [reduceCtorEq, ite_true, ite_false]
  ring

/-- The word at the collision. -/
theorem fsd_cut {t : ℝ≥0} (ho : (r.atCut (markedWord p) t).ordered) (hf : r.fullFusion (markedWord p) t) : Fsd p.c (r.atCut (markedWord p) t) := by
  have hl := (sib_atCut (sib_refl (markedWord p)) r t).length
  have hp : 0 < (markedWord p).data.length := by simp [markedWord]
  refine ⟨ho, fun j => ?_, (sib_atCut (sib_refl _) r t).total_eq.trans (total_marked p), by rw [hl]; exact hp, ?_⟩
  · obtain ⟨i, rfl⟩ := (cutLabel r (markedWord p) t).surjective j
    rw [cutLabel_gap]; exact hf i
  · have h1 := cutLabel_offset r (markedWord p) t ⟨0, hp⟩
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · show 2 * π * (((markedWord p).turns ⟨0, hp⟩ : ℤ) : ℝ) = 0
      have : (markedWord p).turns ⟨0, hp⟩ = 0 := (mark_rfl p).flat _ (List.get_mem _ _)
      rw [this]; simp

theorem crit_iff (hp : Fit p) : (p.c = crit p.K) = (p.r = p.a₀) := by
  have hl : 0 < lam p.K := N17_1Fin.lam_pos (hK0 hp)
  have h1 : p.a₀ = (p.K - 4) / 2 * lam p.K := by unfold ConeProfile.a₀; rw [period_eq (hK0 hp)]; ring
  have h2 : p.r = p.r / lam p.K * lam p.K := by field_simp
  rw [h1]
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · unfold ConeProfile.c crit at h
    rw [h2]; congr 1; linarith
  · unfold ConeProfile.c crit
    rw [h, mul_div_assoc, div_self hl.ne', mul_one]; ring

/-- **`MeetStep`.** -/
theorem meetStep : MeetStep := by
  intro sR sS sO p hp
  obtain ⟨D, hD, hO⟩ := sO p hp
  obtain ⟨Q, hQ, hac, hR⟩ := sR p.K p.c (-p.b / √p.K) hp.1.1 (crit_le hp) hp.2.2
  have hP := prob_rad hp
  have ho := marked_ordered hp.1
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sS p hp).mono fun r h => h.life
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / √p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (hlife.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have hS := ae_sol hp hlife
  let R : Set Rec := {z | Fsd p.c z.2.2 ∧ volume {y | (z, y) ∈ D} = 0}
  let N : Set (Rec × Radial) := {x | (x.1, Q (nor p.c x.2)) ∈ D ∨ nor p.c x.2 ∈ N₀}
  have hN : MeasurableSet N :=
    ((measurable_fst.prodMk (hQ.comp ((measurable_nor _).comp measurable_snd))) hD).union (((measurable_nor _).comp measurable_snd) hN₂)
  have h0 : ∀ z ∈ R, ∀ᵐ f ∂radial p.K (-p.b / √p.K) z.2.2, (z, f) ∉ N := by
    rintro z ⟨h1, h2⟩
    have hs : MeasurableSet {f : Radial | (z, Q f) ∉ D ∧ f ∉ N₀} := ((measurable_const.prodMk hQ) hD).compl.inter hN₂.compl
    refine (nor_ae (hK0 hp) (low hp) h1 hs ?_).mono fun f hf => not_or.2 hf
    have h3 := hac h2
    replace h3 := (Measure.map_apply hQ (measurable_prodMk_left hD)).symm.trans h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3, measure_eq_zero_iff_ae_notMem.1 hN₃] with f h4 h5 using ⟨h4, h5⟩
  have hM : ∀ᵐ r ∂rad p, ∀ n : ℕ, (visitStop (meets p) 0 0 n r : ℝ≥0∞) < r.life → r.record (markedWord p) (visitStop (meets p) 0 0 n r) ∈ R →
      (r.record (markedWord p) (visitStop (meets p) 0 0 n r), r.rest (visitStop (meets p) 0 0 n r)) ∉ N := by
    rw [ae_all_iff]
    intro n
    have hτ : RecordStop (rad p) Radial.past (visitStop (meets p) 0 0 n) := recordStop_visitStop (obs_meets p) (hS.mono fun r h => h.meets_cont) 0 zero_le
    have h2 := (radialMarkov_all (μ := -p.b / √p.K) (hK0 hp) ho _ hτ).2
    have hP' : IsProbabilityMeasure (radial p.K (-p.b / √p.K) (markedWord p)) := hP
    exact ae_imp_of_ae_restrict (giv_out h2 hN h0)
  filter_upwards [hO, hS, sS p hp, hM, ae_radial_live_cuts (μ := -p.b / √p.K) (hK0 hp) ho hk] with r a1 a2 a3 a4 a5 hf
  obtain ⟨b1, E, W, X, R', b2, b3⟩ := a1 hf
  obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
  have a6 := a4 n (by rw [a3.life]; exact ENNReal.coe_lt_top)
  rw [a2.visit_eq a3.fuse hn] at a6
  have hd : Fsd p.c (r.atCut (markedWord p) (T p r)) := fsd_cut (a5.2.2 _ (by rw [a3.life]; exact le_top)) hf
  obtain ⟨c1, c2⟩ := not_or.1 (a6 ⟨hd, b1⟩)
  have c3 : ∃ Y Z V, Root p.K (p.c = crit p.K) (nor p.c (r.rest (T p r))) Y Z (Q (nor p.c (r.rest (T p r)))) V := by
    by_contra h; exact c2 (hN₁ h)
  obtain ⟨Y, Z, V, c4⟩ := c3
  rw [crit_iff hp] at c4
  have hw : Whole r := ⟨a3.life, a3.valid, a3.zero, a3.cont⟩
  have hA' : AllGen (r.rest (T p r)).W := N28_1Fin.allGen_shift a3.gen _
  have hC : r.rest (T p r) ∈ Cset := ⟨a2.contW.comp (continuous_const.add continuous_id), fun i => (a2.contV i).comp (continuous_const.add continuous_id)⟩
  refine ⟨E, W, X, R', Y, Z, _, V, b2, c4.turn (N61_2Fin.whole_rest hw a3.gen _) hA' hC, fun h => c1 (b3 _ ?_ h)⟩
  exact ⟨c4.foot.1.le, c4.foot.2.le⟩

end IGBlueprint.Lib.N72_3Fin
