import IGBlueprint.Lib.N76_5FarDom

/-! Lemma 76.5, far field: two beads with the same code have, from that bead on, the same beads up
to one scaling. This is the input of `TailAgreement`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

/-- Equal fields after normalizing by two constants differ by the difference of the constants. -/
theorem field_of_add_eq {f f' : Fld quantumStrip} {a b : ℝ}
    (h : f + regular quantumStrip (fun _ => a) = f' + regular quantumStrip (fun _ => b)) :
    f' = f + regular quantumStrip (fun _ => a - b) := by
  have h0 : ∀ g : Fld quantumStrip, g + regular quantumStrip (fun _ => (0 : ℝ)) = g := by
    intro g
    refine DFunLike.ext _ _ fun φ => ?_
    change g φ + (regular quantumStrip fun _ => (0 : ℝ)) φ = g φ
    rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _)]
    simp
  have h1 := congrArg (fun g => g + regular quantumStrip (fun _ => -b)) h
  simp only [add_assoc, regular_const_add, add_neg_cancel, h0] at h1
  rw [h1.symm, sub_eq_add_neg]

/-- The measure of the rescaled suffix, bead by bead. -/
theorem farSuffix_apply (γ W t j : ℝ) (D : BeadSequence) {B : Set (ℝ × Fld quantumStrip)}
    (hB : MeasurableSet B) :
    farSuffix γ W t j (Lib.N76_4Poisson.beadMeasure D) B = ∑' m, if t < (D m).1 then
      B.indicator 1 (farScale γ W j ((D m).1 - t, (D m).2.field)) else 0 := by
  have hψ := measurable_farShift γ W t j
  rw [farSuffix, Measure.map_apply hψ hB, Measure.restrict_apply (hψ hB),
    Lib.N76_4Poisson.beadMeasure_apply D
      ((hψ hB).inter (measurableSet_Ioi.prod MeasurableSet.univ))]
  refine tsum_congr fun m => ?_
  by_cases h : t < (D m).1
  · rw [if_pos h]
    simp only [indicator, mem_inter_iff, mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true, h,
      Pi.one_apply]
  · rw [if_neg h, indicator_of_notMem fun h' => h h'.2.1]

/-- A bead after `t` in one sequence is a bead after `t'` in the other. -/
theorem far_suffix_mem {γ W t t' j j' : ℝ} {D D' : BeadSequence}
    (h : farSuffix γ W t j (Lib.N76_4Poisson.beadMeasure D)
      = farSuffix γ W t' j' (Lib.N76_4Poisson.beadMeasure D')) {m : ℕ} (hm : t < (D m).1) :
    ∃ m', t' < (D' m').1 ∧ farScale γ W j' ((D' m').1 - t', (D' m').2.field)
      = farScale γ W j ((D m).1 - t, (D m).2.field) := by
  have : StandardBorelSpace (Fld quantumStrip) :=
    LQGMetric.standardBorelSpace_distOn quantumStrip
  set p := farScale γ W j ((D m).1 - t, (D m).2.field) with hp
  have hB : MeasurableSet ({p} : Set (ℝ × Fld quantumStrip)) := measurableSet_singleton p
  have h1 : farSuffix γ W t j (Lib.N76_4Poisson.beadMeasure D) {p} ≠ 0 := by
    rw [farSuffix_apply γ W t j D hB, Ne, ENNReal.tsum_eq_zero, not_forall]
    refine ⟨m, ?_⟩
    rw [if_pos hm, indicator_of_mem (show farScale γ W j ((D m).1 - t, (D m).2.field) ∈
      ({p} : Set (ℝ × Fld quantumStrip)) from rfl)]
    exact one_ne_zero
  rw [h, farSuffix_apply γ W t' j' D' hB, Ne, ENNReal.tsum_eq_zero, not_forall] at h1
  obtain ⟨m', hm'⟩ := h1
  by_cases ht : t' < (D' m').1
  · rw [if_pos ht] at hm'
    have hmem := mem_of_indicator_ne_zero hm'
    exact ⟨m', ht, hmem⟩
  · exact absurd (if_neg ht) hm'

/-- **Equal codes give the input of `TailAgreement`.** -/
theorem far_match {γ W : ℝ} (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    {D D' : BeadSequence} {n n' : ℕ}
    (hinj : Function.Injective fun m => (D m).1) (hinj' : Function.Injective fun m => (D' m).1)
    (hfin : ∀ k, Lib.N76_4Poisson.beadMeasure D (farS N k) < ⊤)
    (hfin' : ∀ k, Lib.N76_4Poisson.beadMeasure D' (farS N k) < ⊤)
    (hsfin : ∀ k, farSuffix γ W (D n).1 (farSize γ (beadPoint D n))
      (Lib.N76_4Poisson.beadMeasure D) (farS N k) < ⊤)
    (hj : 0 < farSize γ (beadPoint D n)) (hj' : 0 < farSize γ (beadPoint D' n'))
    (hcode : farCode γ W N D n = farCode γ W N D' n') :
    ∃ (lam : ℝ) (σ : ℕ → ℕ), 0 < lam ∧
      lam = farSize γ (beadPoint D' n') / farSize γ (beadPoint D n) ∧
      BijOn σ {m | (D n).1 ≤ (D m).1} {m | (D' n').1 ≤ (D' m).1} ∧ σ n = n' ∧
      (∀ m k, (D n).1 ≤ (D m).1 → (D m).1 < (D k).1 → (D' (σ m)).1 < (D' (σ k)).1) ∧
      (∀ m, (D n).1 ≤ (D m).1 → (D' (σ m)).2.field =
        (D m).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam)) ∧
      (beadTotals γ D' (Ioo 0 (D' n').1)).1 - (beadTotals γ D' (Ioo 0 (D' n').1)).2
        = lam * ((beadTotals γ D (Ioo 0 (D n).1)).1 - (beadTotals γ D (Ioo 0 (D n).1)).2) := by
  set j := farSize γ (beadPoint D n) with hjd
  set j' := farSize γ (beadPoint D' n') with hj'd
  set t := (D n).1 with ht
  set t' := (D' n').1 with ht'
  set lam := j' / j with hlam
  have hlam0 : 0 < lam := div_pos hj' hj
  unfold farCode at hcode
  obtain ⟨h12, h3⟩ := Prod.mk.inj hcode
  obtain ⟨h1, h2⟩ := Prod.mk.inj h12
  have hshift : -(2 / γ) * Real.log j - -(2 / γ) * Real.log j' = 2 / γ * Real.log lam := by
    rw [hlam, Real.log_div hj'.ne' hj.ne']; ring
  have hbase : (D' n').2.field
      = (D n).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam) := by
    rw [← hshift]
    exact field_of_add_eq h1
  have hS : farSuffix γ W t j (Lib.N76_4Poisson.beadMeasure D)
      = farSuffix γ W t' j' (Lib.N76_4Poisson.beadMeasure D') := by
    rw [farCnt_eq N _ _ hfin, farCnt_eq N _ _ hfin'] at h3
    exact farCounts_injective N hsfin h3
  have key : ∀ m, t < (D m).1 → ∃ m', t' < (D' m').1 ∧
      farScale γ W j' ((D' m').1 - t', (D' m').2.field)
        = farScale γ W j ((D m).1 - t, (D m).2.field) := fun m hm => far_suffix_mem hS hm
  have key' : ∀ m', t' < (D' m').1 → ∃ m, t < (D m).1 ∧
      farScale γ W j ((D m).1 - t, (D m).2.field)
        = farScale γ W j' ((D' m').1 - t', (D' m').2.field) :=
    fun m hm => far_suffix_mem hS.symm hm
  set σ : ℕ → ℕ := fun m => if h : t < (D m).1 then Classical.choose (key m h) else n' with hσ
  have hσn : σ n = n' := by
    simp only [hσ]
    rw [dif_neg (by rw [← ht]; exact lt_irrefl t)]
  have hσm : ∀ m, t < (D m).1 → t' < (D' (σ m)).1 ∧
      farScale γ W j' ((D' (σ m)).1 - t', (D' (σ m)).2.field)
        = farScale γ W j ((D m).1 - t, (D m).2.field) := by
    intro m hm
    have e : σ m = Classical.choose (key m hm) := by simp only [hσ]; rw [dif_pos hm]
    rw [e]
    exact Classical.choose_spec (key m hm)
  have hcase : ∀ m, t ≤ (D m).1 → m = n ∨ t < (D m).1 := by
    intro m hm
    rcases hm.eq_or_lt with h | h
    · exact Or.inl (hinj h.symm)
    · exact Or.inr h
  have hα : ∀ x : ℝ, 0 < x → 0 < x ^ (-(farAlpha γ W)) := fun x hx => Real.rpow_pos_of_pos hx _
  have htime : ∀ m, t < (D m).1 → j' ^ (-(farAlpha γ W)) * ((D' (σ m)).1 - t')
      = j ^ (-(farAlpha γ W)) * ((D m).1 - t) := fun m hm => congrArg Prod.fst (hσm m hm).2
  have hfield : ∀ m, t ≤ (D m).1 → (D' (σ m)).2.field
      = (D m).2.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam) := by
    intro m hm
    rcases hcase m hm with rfl | hm'
    · rw [hσn]; exact hbase
    · rw [← hshift]
      exact field_of_add_eq (congrArg Prod.snd (hσm m hm').2).symm
  have hge : ∀ m, t ≤ (D m).1 → t' ≤ (D' (σ m)).1 := by
    intro m hm
    rcases hcase m hm with rfl | hm'
    · rw [hσn]
    · exact (hσm m hm').1.le
  have hmono : ∀ m k, t ≤ (D m).1 → (D m).1 < (D k).1 → (D' (σ m)).1 < (D' (σ k)).1 := by
    intro m k hm hmk
    have hk : t < (D k).1 := hm.trans_lt hmk
    rcases hcase m hm with rfl | hm'
    · rw [hσn]; exact (hσm k hk).1
    · have h4 : j' ^ (-(farAlpha γ W)) * ((D' (σ m)).1 - t')
          < j' ^ (-(farAlpha γ W)) * ((D' (σ k)).1 - t') := by
        rw [htime m hm', htime k hk]
        exact mul_lt_mul_of_pos_left (by linarith) (hα j hj)
      have h5 := lt_of_mul_lt_mul_left h4 (hα j' hj').le
      linarith
  refine ⟨lam, σ, hlam0, rfl, ⟨fun m hm => hge m hm, ?_, ?_⟩, hσn, hmono, hfield, ?_⟩
  · intro a ha b hb hab
    refine hinj ?_
    rcases lt_trichotomy (D a).1 (D b).1 with h | h | h
    · exact absurd (hmono a b ha h) (by rw [hab]; exact lt_irrefl _)
    · exact h
    · exact absurd (hmono b a hb h) (by rw [hab]; exact lt_irrefl _)
  · intro m' hm'
    rcases (show t' ≤ (D' m').1 from hm').eq_or_lt with h | h
    · exact ⟨n, le_refl t, hσn.trans (hinj' h)⟩
    · obtain ⟨m, hm, e⟩ := key' m' h
      refine ⟨m, hm.le, hinj' ?_⟩
      have h6 : farScale γ W j' ((D' (σ m)).1 - t', (D' (σ m)).2.field)
          = farScale γ W j' ((D' m').1 - t', (D' m').2.field) := (hσm m hm).2.trans e
      have h7 : (D' (σ m)).1 - t' = (D' m').1 - t' := mul_left_cancel₀ (hα j' hj').ne' (congrArg Prod.fst h6)
      change (D' (σ m)).1 = (D' m').1
      linarith
  · have e : ∀ (E : BeadSequence) (s : ℝ), (beadTotals γ E (Ioo 0 s)).1
        - (beadTotals γ E (Ioo 0 s)).2 = -farGap γ E s := fun E s => by
      change _ = -((totals γ E s).2.toReal - (totals γ E s).1.toReal)
      rw [neg_sub]
      rfl
    rw [e, e]
    have h8 : farGap γ D' t' = lam * farGap γ D t := by
      have h9 : farGap γ D t / j = farGap γ D' t' / j' := h2
      rw [hlam]
      field_simp at h9 ⊢
      linear_combination -h9
    rw [h8, mul_neg]

end IGBlueprint.N765
