import MoT.Pf.S01_E2
import MoT.Pf.S01_A5

/-!
# Lemma 1.2, node E6: a nondegenerate horizontal of an excursion meets its graph in at most three points

Minima of the excursion over two separated rational intervals are different (1.A5 through 1.E2), so two
times strictly inside the horizontal segment cannot both be on the graph.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E6

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma ciInf_dense {α : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α] {D : Set α}
    (hD : Dense D) {f : α → ℝ} (hf : Continuous f) : ⨅ q : D, f q = ⨅ x, f x := by
  have := hD.nonempty.to_subtype
  have b1 : BddBelow (range f) := (isCompact_range hf).bddBelow
  have b2 : BddBelow (range fun q : D => f q) := b1.mono (range_comp_subset_range _ f)
  refine le_antisymm (le_ciInf fun x => ?_) (le_ciInf fun q => ciInf_le b1 _)
  have hcl : IsClosed {x | ⨅ q : D, f q ≤ f x} := isClosed_le continuous_const hf
  have h := hcl.closure_subset_iff.2 fun q hq => ciInf_le b2 (⟨q, hq⟩ : D)
  rw [hD.closure_eq] at h
  exact h (mem_univ x)

lemma ciInf_shift {B : ℝ≥0 → ℝ} (hB : Continuous B) (c : ℝ) {p x y : ℝ} (hpx : p ≤ x) (hxy : x ≤ y) :
    ⨅ u : Icc x y, (c + B (u.1 - p).toNNReal) = c + sInf (B '' Icc (x - p).toNNReal (y - p).toNNReal) := by
  have : Nonempty (Icc x y) := ⟨⟨x, le_rfl, hxy⟩⟩
  have hle : (x - p).toNNReal ≤ (y - p).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
  have b1 : BddBelow (B '' Icc (x - p).toNNReal (y - p).toNNReal) := (isCompact_Icc.image hB).bddBelow
  have b2 : BddBelow (range fun u : Icc x y => c + B (u.1 - p).toNNReal) :=
    (isCompact_range (by fun_prop)).bddBelow
  have mem : ∀ u : Icc x y, (u.1 - p).toNNReal ∈ Icc (x - p).toNNReal (y - p).toNNReal := fun u =>
    ⟨Real.toNNReal_le_toNNReal (by linarith [u.2.1]), Real.toNNReal_le_toNNReal (by linarith [u.2.2])⟩
  refine le_antisymm ?_ (le_ciInf fun u => by gcongr; exact csInf_le b1 (mem_image_of_mem _ (mem u)))
  rw [← sub_le_iff_le_add']
  refine le_csInf ((nonempty_Icc.2 hle).image B) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ≤ x - p := by linarith
  have h1 : x - p ≤ (t : ℝ) := by
    have := NNReal.coe_le_coe.2 ht.1
    rwa [Real.coe_toNNReal _ h0] at this
  have h2 : (t : ℝ) ≤ y - p := by
    have := NNReal.coe_le_coe.2 ht.2
    rwa [Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ y - p)] at this
  rw [sub_le_iff_le_add']
  refine (ciInf_le b2 (⟨p + t, by linarith, by linarith⟩ : Icc x y)).trans_eq ?_
  simp

/-- Minima of an excursion over two separated compact intervals inside `(0,T)` are different. -/
lemma ae_inf_ne {T : ℝ} {X : ℝ → Ω → ℝ} (hX : MoT.Top.IsBrownianExcursion T X P) {p q r s : ℝ}
    (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs : s < T) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) →
      ⨅ u : Icc p q, X u.1 ω ≠ ⨅ u : Icc r s, X u.1 ω := by
  have h1 : Icc p q ⊆ Icc p s := Icc_subset_Icc le_rfl (hqr.trans hrs).le
  have h2 : Icc r s ⊆ Icc p s := Icc_subset_Icc (hpq.trans hqr).le le_rfl
  have : Nonempty (Icc p q) := ⟨⟨p, le_rfl, hpq.le⟩⟩
  have : Nonempty (Icc r s) := ⟨⟨r, le_rfl, hrs.le⟩⟩
  obtain ⟨D1, c1, d1⟩ := TopologicalSpace.exists_countable_dense (Icc p q)
  obtain ⟨D2, c2, d2⟩ := TopologicalSpace.exists_countable_dense (Icc r s)
  have := c1.to_subtype
  have := c2.to_subtype
  set E : Set (Icc p s → ℝ) :=
    {g | ⨅ u : D1, g (inclusion h1 u.1) = ⨅ u : D2, g (inclusion h2 u.1)} with hE
  have mE : MeasurableSet E :=
    measurableSet_eq_fun (Measurable.iInf fun _ => measurable_pi_apply _)
      (Measurable.iInf fun _ => measurable_pi_apply _)
  have key := MoT.Pf.S01_E2.excursion_ac hp (hpq.trans (hqr.trans hrs)) hs hX mE (by
    intro Ω' _ P' B hB c
    have hne := MoT.Pf.S01_A5.min_ne_of_disjoint_real hB (a := (p - p).toNNReal) (b := (q - p).toNNReal)
      (c := (r - p).toNNReal) (d := (s - p).toNNReal) (Real.toNNReal_le_toNNReal (by linarith))
      ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith))
      (Real.toNNReal_le_toNNReal (by linarith))
    filter_upwards [hne, hB.cont] with ω hω hc hmem
    have e1 := ciInf_dense d1 (f := fun u : Icc p q => c + B (u.1 - p).toNNReal ω)
      (continuous_const.add (hc.comp (continuous_real_toNNReal.comp
        (continuous_subtype_val.sub continuous_const))))
    have e2 := ciInf_dense d2 (f := fun u : Icc r s => c + B (u.1 - p).toNNReal ω)
      (continuous_const.add (hc.comp (continuous_real_toNNReal.comp
        (continuous_subtype_val.sub continuous_const))))
    have e3 := ciInf_shift hc c (p := p) le_rfl hpq.le
    have e4 := ciInf_shift hc c (p := p) (hpq.trans hqr).le hrs.le
    refine hω (add_left_cancel (a := c) ?_)
    rw [← e3, ← e4, ← e1, ← e2]
    exact hmem)
  filter_upwards [key] with ω hω hc heq
  refine hω ?_
  have hsub : Icc p s ⊆ Icc 0 T := Icc_subset_Icc hp.le hs.le
  have e1 := ciInf_dense d1 (f := fun u : Icc p q => X u.1 ω) (hc.mono (h1.trans hsub)).domRestrict
  have e2 := ciInf_dense d2 (f := fun u : Icc r s => X u.1 ω) (hc.mono (h2.trans hsub)).domRestrict
  exact e1.trans (heq.trans e2.symm)

/-- **E6.** A segment `[a,b] × {h}` below the graph of an excursion meets the graph in at most three points. -/
theorem at_most_three {T : ℝ} {X : ℝ → Ω → ℝ} (hT : 0 < T) (hX : MoT.Top.IsBrownianExcursion T X P) :
    ∀ᵐ ω ∂P, ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ X u ω) →
      {t ∈ Icc a b | X t ω = h}.encard ≤ 3 := by
  have hin : ∀ᵐ ω ∂P, ∀ p q r s : ℚ, (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < r → (r : ℝ) < s → (s : ℝ) < T →
      ContinuousOn (fun t => X t ω) (Icc 0 T) →
      ⨅ u : Icc (p : ℝ) q, X u.1 ω ≠ ⨅ u : Icc (r : ℝ) s, X u.1 ω := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 fun r => ae_all_iff.2 fun s => ?_
    by_cases h : (0 : ℝ) < p ∧ (p : ℝ) < q ∧ (q : ℝ) < r ∧ (r : ℝ) < s ∧ (s : ℝ) < T
    · filter_upwards [ae_inf_ne hX h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2] with ω hω _ _ _ _ _ using hω
    · exact ae_of_all _ fun ω h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ h
  filter_upwards [hin, hX.continuousOn] with ω hω hc a b h ha hab hb hle
  set S := {t ∈ Icc a b | X t ω = h} with hS
  have hsub : (S ∩ Ioo a b).Subsingleton := by
    have no : ∀ t ∈ S ∩ Ioo a b, ∀ t' ∈ S ∩ Ioo a b, ¬t < t' := by
      rintro t ⟨⟨-, e1⟩, t1⟩ t' ⟨⟨-, e2⟩, t2⟩ hlt
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn t1.1
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show t < (t + t') / 2 by linarith)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show (t + t') / 2 < t' by linarith)
      obtain ⟨s, s1, s2⟩ := exists_rat_btwn t2.2
      have inf_eq : ∀ x y z : ℝ, a ≤ x → y ≤ b → z ∈ Icc x y → X z ω = h → ⨅ u : Icc x y, X u.1 ω = h := by
        intro x y z hx hy hz e
        have : Nonempty (Icc x y) := ⟨⟨z, hz⟩⟩
        have hm : ∀ u : Icc x y, h ≤ X u.1 ω := fun u => hle _ ⟨hx.trans u.2.1, u.2.2.trans hy⟩
        exact le_antisymm ((ciInf_le ⟨h, forall_mem_range.2 hm⟩ (⟨z, hz⟩ : Icc x y)).trans_eq e)
          (le_ciInf hm)
      refine hω p q r s (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hc ?_
      rw [inf_eq p q t p1.le (by linarith [t2.2]) ⟨p2.le, q1.le⟩ e1,
        inf_eq r s t' (by linarith [t1.1]) s2.le ⟨r2.le, s1.le⟩ e2]
    intro t ht t' ht'
    exact le_antisymm (not_lt.1 (no t' ht' t ht)) (not_lt.1 (no t ht t' ht'))
  have hcov : S ⊆ {a, b} ∪ (S ∩ Ioo a b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1.1 with h1 | h1
    · exact Or.inl (Or.inl h1.symm)
    rcases eq_or_lt_of_le ht.1.2 with h2 | h2
    · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨ht, h1, h2⟩
  calc S.encard ≤ ({a, b} ∪ (S ∩ Ioo a b) : Set ℝ).encard := encard_le_encard hcov
    _ ≤ ({a, b} : Set ℝ).encard + (S ∩ Ioo a b).encard := encard_union_le _ _
    _ ≤ 2 + 1 := add_le_add ((encard_insert_le _ _).trans (by rw [encard_singleton]; rfl))
        (encard_le_one_iff_subsingleton.2 hsub)
    _ = 3 := rfl

end MoT.Pf.S01_E6
