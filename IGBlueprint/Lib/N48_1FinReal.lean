import IGBlueprint.S48BlockData
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N36_2FinWid
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 48.1: the real law of a reversed block

`revSigned` is minus the change of the field under `z ↦ -1/z`, conjugated by the sign. It is an involution and exchanges the laws of the
empty word and of the critical pair. `pairG K G`: the reversed graph of a filling `G`, in the exchanged coordinates. `realG K G` is
`realCritical K` with `G` in place of the chosen filling; `real_of` proves it for each `G` which is measurable and recovers the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

variable {K k : ℝ} {G : HGraph}

/-- The reversed graph of the filling `G`. -/
def pairG (K : ℝ) (G : HGraph) (g : HField) : Curve := ((G (reverseSigned K g)).map exchange).rev

/-- `realCritical` for the filling `G`. -/
def realG (K : ℝ) (G : HGraph) : Prop :=
  let v := criticalPair K
  let P := v.field K
  let T := reverseSigned K
  (∀ s : Side, ∀ x ∈ s.ray, -v.heights K x = -s.sign*(1+crit K)*lam K) ∧
  HasLawOn (Word.bare.field K) T P ∧ HasLawOn P T (Word.bare.field K) ∧
  (∀ᵐ g ∂P, T (T g) = g ∧ -g = exchangeField (dual K) (-T g)) ∧
  Recovers P id (pairG K G) ∧ Recovers P (pairG K G) id

theorem pull_eq {a b : ℂ → ℝ} (h : ∀ z, a z = b z) (g : HField) :
    pullAdd hWin (fun z : ℂ => -z⁻¹) a g = pullAdd hWin (fun z => -z⁻¹) b g := by rw [funext h]

theorem out_exch (k : ℝ) (g : HField) : centeredOut k g = exchangeField k (-g) :=
  pull_eq (fun z => by show _ = 2 * chi k * z.arg - 2 * π * chi k / 2; ring) _

theorem in_exch (k : ℝ) (g : HField) : signedIn k g = -exchangeField k g := by
  refine (N34_5FinDsk.pull_neg (U := hWin) (V := hWin) N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J
    (b := fun z => chi k * (π - 2 * z.arg)) ?_ g).trans (congrArg Neg.neg (pull_eq (fun z => ?_) g))
  · refine ((lift_cont k).neg).congr fun z _ => ?_
    show _ = -(2 * chi k * z.arg - 2 * π * chi k / 2); ring
  · show _ = 2 * chi k * z.arg - 2 * π * chi k / 2; ring

theorem rev_exch (K : ℝ) (g : HField) : reverseSigned K g = -exchangeField (dual K) (-g) := by
  unfold reverseSigned; rw [out_exch]

theorem rev_in (K : ℝ) (g : HField) : reverseSigned K (signedIn (dual K) g) = -g := by
  rw [rev_exch, in_exch, neg_neg, exch_exch]

theorem rev_rev (K : ℝ) (g : HField) : reverseSigned K (reverseSigned K g) = g := by
  rw [rev_exch K (reverseSigned K g), rev_exch, neg_neg, exch_exch, neg_neg]

theorem meas_revSigned (K : ℝ) : Measurable (reverseSigned K) := by
  rw [funext (rev_exch K)]
  exact N7_1F.measurable_neg_fld.comp ((meas_exch _).comp N7_1F.measurable_neg_fld)

/-- The chord coordinates of the reversed block are read from the field of the disk. -/
theorem pair_in (K : ℝ) (G : HGraph) (g : HField) : pairG K G (signedIn (dual K) g) = ((G (-g)).map exchange).rev := by
  unfold pairG; rw [rev_in]

theorem rev_exchange (c : Curve) : (c.map exchange).rev = c.rev.map exchange :=
  N3_2.rev_map isCompact_univ (subset_univ _) N17_2Rev.continuous_exchange.continuousOn

theorem meas_exMap : Measurable fun c : Curve => c.map exchange :=
  N61_1.measurable_cmap N17_2Rev.continuous_exchange

theorem meas_pairG (hG : Measurable G) : Measurable (pairG K G) :=
  N15_8Fin.measurable_rev.comp (meas_exMap.comp
    (hG.comp (meas_revSigned K)))

theorem law_rev (hK : 0 < K) : (Word.bare.field K).map (reverseSigned K) = (criticalPair K).field K := by
  have h1 := exchanged_law (K := K) hK N1_3.ordered_bare
  rw [N36_2Fin.bare_compl] at h1
  rw [funext (rev_exch K)]
  exact h1

theorem law_rev' (hK : 0 < K) : ((criticalPair K).field K).map (reverseSigned K) = Word.bare.field K := by
  rw [← law_rev hK, Measure.map_map (meas_revSigned K) (meas_revSigned K),
    show reverseSigned K ∘ reverseSigned K = id from funext (rev_rev K), Measure.map_id]

theorem pair_heights (K : ℝ) (s : Side) (x : ℝ) (hx : x ∈ s.ray) :
    -(criticalPair K).heights K x = -s.sign * (1 + crit K) * lam K := by
  have ho : (criticalPair K).ordered := N3_2.ordered_adj _ _
  cases s
  · have h : x < 0 := N29_7Fin.mem_ray.2.1 hx
    have e : (criticalPair K).heights K x = -(lam K * (1 + crit K)) := by
      show InteractingSLE.forceBoundaryData K _ _ _ _ x = _
      unfold InteractingSLE.forceBoundaryData
      rw [ite_eq_left h]
      have h1 : ∀ i : Fin (criticalPair K).left.length, (criticalPair K).xL i = 0 ∧ (criticalPair K).ρL i = crit K := fun i => by
        have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
        rw [this]; exact ⟨rfl, rfl⟩
      rw [Finset.filter_true_of_mem fun i _ => by rw [(h1 i).1]; exact h, Finset.sum_congr rfl fun i _ => (h1 i).2]
      show -lam K * (1 + ∑ _i : Fin 1, crit K) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, neg_mul]
    rw [e]; show _ = -(-1 : ℝ) * _ * _; ring
  · have h : 0 < x := N29_7Fin.mem_ray.1.1 hx
    have e : (criticalPair K).heights K x = lam K * (1 + crit K) := by
      show InteractingSLE.forceBoundaryData K _ _ _ _ x = _
      unfold InteractingSLE.forceBoundaryData
      rw [ite_eq_right (not_lt.2 h.le)]
      have h1 : ∀ i : Fin (criticalPair K).right.length, (criticalPair K).xR i = 0 ∧ (criticalPair K).ρR i = crit K := fun i => by
        have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
        rw [this]; exact ⟨rfl, rfl⟩
      rw [Finset.filter_true_of_mem fun i _ => by rw [(h1 i).1]; exact h.le, Finset.sum_congr rfl fun i _ => (h1 i).2]
      show lam K * (1 + ∑ _i : Fin 1, crit K) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    rw [e]; show _ = -(1 : ℝ) * _ * _; ring

/-- **The real law of a reversed block.** -/
theorem real_of (hK : 0 < K) (hG : Measurable G) (hR : Recovers (Word.bare.field K) G id) : realG K G := by
  have hT := meas_revSigned K
  refine ⟨pair_heights K, ⟨hT.aemeasurable, law_rev hK⟩, ⟨hT.aemeasurable, law_rev' hK⟩, ae_of_all _ fun g => ⟨rev_rev K g, ?_⟩,
    ⟨aemeasurable_id, _, meas_pairG hG, ae_of_all _ fun _ => rfl⟩, (meas_pairG hG).aemeasurable, ?_⟩
  · rw [rev_exch, neg_neg, exch_exch]
  · obtain ⟨-, f, hf, he⟩ := hR
    rw [← law_rev' hK] at he
    refine ⟨fun c => reverseSigned K (f ((c.rev).map exchange)), hT.comp (hf.comp
      (meas_exMap.comp N15_8Fin.measurable_rev)), ?_⟩
    filter_upwards [ae_of_ae_map hT.aemeasurable he] with g hg
    show reverseSigned K (f (((((G (reverseSigned K g)).map exchange).rev).rev).map exchange)) = g
    rw [N14_1.rev_rev_curve, N15_8Fin.map_comp N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
      N15_8Fin.map_ident _ (f := exchange ∘ exchange) fun q => N3_2.exchange_exchange q]
    have hg : f (G (reverseSigned K g)) = reverseSigned K g := hg
    rw [hg, rev_rev]

end IGBlueprint.Lib.N48_1Fin
