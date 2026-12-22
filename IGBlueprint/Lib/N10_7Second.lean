import IGBlueprint.Lib.N10_7Weights
import IGBlueprint.Lib.N10_7Cap
import IGBlueprint.Lib.N7_4SideKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! The weights of both walks of node 10.7 lie in one finite list. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base

theorem finite_range_val (u : Wall) : (range u.val).Finite := by
  refine ((Finset.univ : Finset u.Idx).powerset.image
    fun S => u.bottom + ∑ i ∈ S, u.diff i).finite_toSet.subset ?_
  rintro _ ⟨r, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Finset.univ.filter fun i => u.pos i ≤ r,
    Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩)
  unfold Wall.val
  rw [Finset.sum_filter]

/-- The wall values of the two walks, up to sign. -/
def wallValues (u : Wall) : Set ℝ := insert 0 (range u.val)

/-- One finite list of labels for both walks. -/
def walkLabels (k : ℝ) (u : Wall) : Set ℝ :=
  let T := insert 0 ((fun x => -2 + x) '' (wallValues u ∪ (fun x => -x) '' wallValues u))
  T ∪ insert 0 (insert (avoid k) ((fun x => -2 - x) '' T))

theorem finite_walkLabels (k : ℝ) (u : Wall) : (walkLabels k u).Finite := by
  have h : (wallValues u).Finite := (finite_range_val u).insert _
  have hT := ((h.union (h.image fun x => -x)).image fun x => -2 + x).insert (0 : ℝ)
  exact hT.union (((hT.image _).insert _).insert _)

/-- A walk whose data takes wall values has all its labels in the list. -/
theorem labels_of_data {k : ℝ} {u d : Wall} (hd : d.valid)
    (hval : ∀ y, 0 ≤ y → d.val y ∈ wallValues u ∪ (fun x => -x) '' wallValues u)
    {s : Side} {w : Word} (hl : Labelled k s d w) {r : ℝ} (hr : 0 ≤ r) (e : Side) :
    w.cum e r ∈ walkLabels k u := by
  have hT : tracedLabels k s d ⊆ insert 0 ((fun x => -2 + x) ''
      (wallValues u ∪ (fun x => -x) '' wallValues u)) := by
    rintro x (rfl | ⟨q, rfl⟩)
    · exact Or.inl rfl
    rcases lt_or_ge q 0 with hq | hq
    · left
      unfold Word.cum
      exact Finset.sum_eq_zero fun i _ => if_neg fun h =>
        absurd (lt_of_le_of_lt h hq) (not_lt.2 (abs_nonneg _))
    · exact Or.inr ⟨d.val q, hval q hq, (passWord_cum_self k s hd hq).symm⟩
  have he : e = s ∨ e = s.opp := by
    cases s <;> cases e <;> simp [Side.opp]
  rcases he with rfl | rfl
  · exact Or.inl (hT (hl r hr).1)
  · right
    rcases (hl r hr).2 with h | h | ⟨x, hx, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, hT hx, h⟩)

/-- The wall left by the first walk takes values of the first wall. -/
theorem remaining_val_mem {p : Pass} (h : p.describes p.remaining) {y : ℝ} (hy : 0 ≤ y) :
    p.remaining.val y ∈ wallValues p.data := by
  obtain ⟨z, _, hz, hval⟩ := N7_4.exists_right_of_ae h.1
    (p := fun r => p.remaining.val r = p.exposed r) h.2.2 hy
  rw [← hval, hz]
  unfold Pass.exposed
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- The flipped wall takes the negated values. -/
theorem flip_val_mem {u : Wall} (hu : u.valid) {y : ℝ} (hy : 0 ≤ y) :
    ∃ r, 0 ≤ r ∧ u.flip.val y = -u.val r := by
  obtain ⟨z, hyz, hz, hval⟩ := N7_4.exists_right_of_ae (N7_2Algebra.Wall.valid_flip hu)
    (p := fun z => z ∉ range fun i : u.Idx => (u.pos i)⁻¹)
    (ae_restrict_of_ae ((Set.finite_range _).countable.ae_notMem volume)) hy
  have hz0 : 0 < z := lt_of_le_of_lt hy hyz
  have h := N7_4.Wall.flip_val_of_ne hu (inv_pos.2 hz0) fun i hi => hz ⟨i, by
    show (u.pos i)⁻¹ = z
    rw [hi, inv_inv]⟩
  rw [inv_inv] at h
  exact ⟨z⁻¹, (inv_pos.2 hz0).le, by rw [← hval, h]⟩

/-- Every word of either walk carries labels from one finite list. -/
theorem walks_labelled {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, ∀ n r, 0 ≤ r → ∀ e : Side,
      ((upPass k s v h).cursor n).w.cum e r ∈ walkLabels k v ∧
      ((upPass k s v h).down.cursor n).w.cum e r ∈ walkLabels k v := by
  obtain ⟨_, hP, hgood, hfresh, hdown, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  have := hP
  have hvalid : ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).down.data.valid :=
    hgood.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  filter_upwards [hgood, hvalid,
    walk_labelled hk s (upPass k s v) (fun _ => rfl) (fun _ => rfl) hfresh
      (Eventually.of_forall fun _ => hv),
    walk_labelled hk s.opp (fun h => (upPass k s v h).down) (fun _ => rfl) (fun _ => rfl)
      hdown hvalid] with h hg hd h1 h2 n r hr e
  have hdesc : (upPass k s v h).describes (upPass k s v h).remaining := hg.1.2.2.2.2.2.2.1
  refine ⟨labels_of_data hv (fun y _ => Or.inl (Or.inr ⟨y, rfl⟩)) (h1 n) hr e,
    labels_of_data hd (fun y hy => ?_) (h2 n) hr e⟩
  obtain ⟨q, hq, hfl⟩ := flip_val_mem hdesc.1 hy
  exact Or.inr ⟨_, remaining_val_mem hdesc hq, hfl.symm⟩

end IGBlueprint.Lib.N10_7
