import IGBlueprint.Lib.N5_2FinO
import IGBlueprint.Lib.N5_2FinE
import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 5.2, final assembly, part P: the countable family of launches and the field of a pocket

* `Local41 k`: the first clause of node 4.1 at `k` (a hypothesis, never proved here);
* `ae_graph`: an almost sure property of the pair of a path and its field, read on the field;
* `exists_fam`: a countable family of launches of a ready word, with common graph maps;
* `agree_other`: every launch matching a member of the family has the same graph map;
* `pocket_law`: the field of a pocket read from a base point has the field law of `pword`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The first clause of node 4.1. -/
def Local41 (k : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N k B →
    Equivalent (A.experiment N k) (B.experiment N k) ∧
    ∃ G, Measurable G ∧ A.agreement N k G ∧ B.agreement N k G

/-- The pair of a path and its field, on the field. -/
theorem graph_pair {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (w.field k).map (fun h => (graphPath k w h, h)) = paired k w := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hw
  have hm : Measurable fun h : HField => (graphPath k w h, h) := hGm.prodMk measurable_id
  rw [← N37_3.paired_snd hk hw, Measure.map_map hm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired k w)]
  exact Measure.map_congr (hG.mono fun p hp => Prod.ext hp rfl)

theorem ae_graph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Q : Curve × HField → Prop}
    (h : ∀ᵐ x ∂paired k w, Q x) : ∀ᵐ h ∂w.field k, Q (graphPath k w h, h) := by
  rw [← graph_pair hk hw] at h
  exact ae_of_ae_map
    ((N15_6.fieldGraph_graphPath hk hw).1.prodMk measurable_id).aemeasurable h

/-! ### The radii -/

/-- The radii of the family. -/
def rad (θ : ℝ) (m : ℕ) : ℝ := 1 - θ / ((m : ℝ) + 2)

theorem rad_lt {θ θ' : ℝ} (h : θ < θ') (m : ℕ) : rad θ' m < rad θ m := by
  unfold rad
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have := div_lt_div_of_pos_right h h2
  linarith

theorem rad_pos {θ : ℝ} (h : θ ≤ 1) (m : ℕ) : 0 < rad θ m := by
  unfold rad
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have : θ / ((m : ℝ) + 2) < 1 := by
    rw [div_lt_one h2]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  linarith

theorem rad_lt_one {θ : ℝ} (h : 0 < θ) (m : ℕ) : rad θ m < 1 := by
  unfold rad
  have : 0 < θ / ((m : ℝ) + 2) := by positivity
  linarith

theorem rad_mono {θ : ℝ} (h : 0 < θ) : Monotone (rad θ) := by
  intro m n hmn
  unfold rad
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have : θ / ((n : ℝ) + 2) ≤ θ / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left h.le (by positivity) (by linarith)
  linarith

theorem rad_exists {x : ℝ} (h : x < 1) : ∃ m, x < rad 1 m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  refine ⟨m, ?_⟩
  unfold rad
  have : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The nests of the family. -/
def nestOf (m : ℕ) : Nest := nst (rad (3 / 4) m) (rad (1 / 2) m) (rad (1 / 4) m)

theorem nestOf_valid (m : ℕ) : (nestOf m).valid :=
  nst_valid (rad_pos (by norm_num) m) (rad_lt (by norm_num) m) (rad_lt (by norm_num) m)

/-! ### The family -/

/-- **A countable family of launches of a ready word**, dense in every nest, with its graph maps. -/
theorem exists_fam {k : ℝ} (h41 : Local41 k) {w : Word} (hw : w.ready) :
    ∃ (q : ℕ → ℕ → ℂ → ℂ) (a : ℕ → ℕ → ℂ → ℝ)
      (G : ∀ m : ℕ, ℕ → Fld (nestOf m).middle.inside → Curve),
      (∀ m n, Sym 1 (q m n)) ∧
      (∀ m, ∀ F : ℂ → ℂ, Sym 1 F → ∀ ε > 0, ∃ n, ∀ z ∈ closedBall (0 : ℂ) (rad (1 / 4) m),
        ‖q m n z - F z‖ < ε) ∧
      (∀ m n, Lift (ball 0 1) (q m n) (a m n)) ∧ (∀ m n, ∀ x : ℝ, |x| < 1 → a m n x = 0) ∧
      (∀ m n, Measurable (G m n)) ∧
      ∀ m n, (lau w (q m n) (a m n)).agreement (nestOf m) k (G m n) := by
  choose q hq hd using fun m : ℕ => exists_family (rad_lt_one (θ := 1 / 4) (by norm_num) m)
  choose a ha ha0 using fun (m n : ℕ) => (hq m n).exists_lift
  have hv : ∀ m n, (lau w (q m n) (a m n)).valid (nestOf m) := fun m n =>
    lau_valid (hq m n) (rad_pos (by norm_num) m) (rad_lt_one (by norm_num) m) hw (ha m n)
  have h := fun m n => (h41 (nestOf m) _ _ (nestOf_valid m) (hv m n) (hv m n)
    (lau_matches (rad_lt_one (by norm_num) m) (ha m n) (ha0 m n) (ha m n) (ha0 m n) k
      fun x _ => ⟨Iff.rfl, fun _ => rfl⟩)).2
  choose G hG1 hG2 hG3 using h
  exact ⟨q, a, G, hq, fun m F hF ε hε => hd m F hF ε hε, ha, ha0, hG1, hG2⟩

/-- **A launch matching a member of the family has the same graph map.** -/
theorem agree_other {k : ℝ} (hk : 0 < k) (h41 : Local41 k) {m : ℕ} {A B : Launch}
    (hA : A.valid (nestOf m)) (hB : B.valid (nestOf m)) (hm : A.matchesOn (nestOf m) k B)
    {G : Fld (nestOf m).middle.inside → Curve} (hG : Measurable G)
    (h : A.agreement (nestOf m) k G) : B.agreement (nestOf m) k G :=
  N4_1.agreement_transfer hG (h41 _ _ _ (nestOf_valid m) hA hB hm).1
    (N4_1.experiment_aemeasurable (nestOf_valid m) hA hk)
    (N4_1.experiment_aemeasurable (nestOf_valid m) hB hk) h

/-! ### The field of a pocket -/

theorem flow_eq_shift (x : ℝ) (h : HField) : InteractingSLE.Exist.flowField x 0 h = shiftField x h := by
  have h1 : InteractingSLE.IsTranslateAddConst 0 0 h h := by
    intro φ φ' hφ
    have : φ' = φ := by
      ext z
      have := hφ z
      simpa using this
    rw [this, zero_mul, add_zero]
  have h2 := eq_shiftField h1 (InteractingSLE.Exist.isTranslateAddConst_flowField x 0 h)
  rwa [sub_zero] at h2

/-- **The law of the pocket field read from a base point.** -/
theorem pocket_law {p : Pocket} {c : Curve} (hp : p.ofChord c) {k : ℝ} (hk : 0 < k) (w : Word)
    (ρ : ℝ) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights w k)
      (p.changes w)) :
    Measurable (p.inPocket k) ∧
    μ.map (fun h => shiftField (p.side.sign * ρ) (p.inPocket k h)) = (pword hp w k ρ).field k := by
  refine ⟨hG.1, ?_⟩
  have hval := pst_valid hp w k
  have hG' : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (pst hp w k).value
      ((pst hp w k).changes : Set ℝ) := by
    have e : ((pst hp w k).changes : Set ℝ) = p.changes w :=
      (N4_5J.changes_finite hp w).coe_toFinset
    rw [e]
    exact hG
  have h1 := InteractingSLE.Exist.isGFFWithBoundaryData_flowField hk hval (p.side.sign * ρ) 0 hG'
  have e : (fun h => InteractingSLE.Exist.flowField (p.side.sign * ρ)
      (0 * QuantumZipper.chiC k) (p.inPocket k h)) =
      fun h => shiftField (p.side.sign * ρ) (p.inPocket k h) := by
    funext h
    rw [zero_mul, flow_eq_shift]
  rw [e] at h1
  refine N14_1.map_eq_word_field_of_boundary h1 k (pword hp w k ρ) ?_ fun y _ => ?_
  · intro y hy
    have h2 : y ∈ insert (0 : ℝ) (range (pword hp w k ρ).xL ∪ range (pword hp w k ρ).xR) := hy
    show y ∈ insert (0 : ℝ) (range _ ∪ range _)
    rcases h2 with h2 | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl h2
    · refine Or.inr (Or.inl ⟨Fin.cast (N5_2.word_left_length _ _ _ _) i, ?_⟩)
      rw [← hi]
      exact (congrFun (N5_2.word_xL (pst hp w k) k (p.side.sign * ρ) 0) i).symm
    · refine Or.inr (Or.inr ⟨Fin.cast (N5_2.word_right_length _ _ _ _) i, ?_⟩)
      rw [← hi]
      exact (congrFun (N5_2.word_xR (pst hp w k) k (p.side.sign * ρ) 0) i).symm
  · exact heights_flow _ _ _ _ _

end IGBlueprint.Lib.N5_2Fin
