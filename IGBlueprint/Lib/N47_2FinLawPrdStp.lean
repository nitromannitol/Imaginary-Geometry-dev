import IGBlueprint.Lib.N47_2FinLawPrdWrd

/-!
# Node 47.2, step `LawStep`: the conditions on the word and the pin are Borel

`wrdOK_rat`: `WordOK` on rational intervals. `meas_wrd`: `WordOK` is Borel. `wrdStep`: **the piece `WrdStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

variable {Ω : Type} [MeasurableSpace Ω] {C : Ω → Cod} {P : Ω → Word × ℝ} {K : ℝ}

/-- The two alternatives of `WordOK` on one interval. -/
def Alt (K : ℝ) (b : Steps) (c : Cod) (s : Side) (p q : ℝ) : Prop :=
  (∀ x ∈ Icc p q, (c.f x).im = 0 ∧ (c.f x).re ∉ b.changes ∧ (c.v.outerSteps K).value x = b.value (c.f x).re) ∨
    ((∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (c.f x).im) ∧
      ∀ x ∈ Icc p q, (c.v.outerSteps K).value x = -s.sign * lam K)

theorem Alt.mono {b : Steps} {c : Cod} {s : Side} {p q p' q' : ℝ} (h : Alt K b c s p q) (hp : p ≤ p') (hq : q' ≤ q) : Alt K b c s p' q' := by
  have hs : Icc p' q' ⊆ Icc p q := Icc_subset_Icc hp hq
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl fun x hx => h x (hs hx)
  · exact Or.inr ⟨fun a a' h3 h4 h5 => h1 a a' (hp.trans h3) h4 (h5.trans hq), fun x hx => h2 x (hs hx)⟩

/-- **Rational intervals suffice.** -/
theorem wordOK_rat {b : Steps} {c : Cod} : WordOK K b c ↔ ∀ s : Side, ∀ p q : ℚ, (p : ℝ) < q → Icc (p : ℝ) q ⊆ s.ray →
    Disjoint (Icc (p : ℝ) q) ((c.v.outerSteps K).changes : Set ℝ) → Alt K b c s p q := by
  refine ⟨fun h s p q => h s p q, fun h s p q hpq hs hd => ?_⟩
  have hU : IsOpen (s.ray ∩ ((c.v.outerSteps K).changes : Set ℝ)ᶜ) := (N14_1.isOpen_ray s).inter (Finset.finite_toSet _).isClosed.isOpen_compl
  have hm : ∀ x ∈ Icc p q, x ∈ s.ray ∩ ((c.v.outerSteps K).changes : Set ℝ)ᶜ := fun x hx => ⟨hs hx, disjoint_left.1 hd hx⟩
  obtain ⟨a, ha, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (nhdsWithin_le_nhds (s := Iio p) (hU.mem_nhds (hm p ⟨le_rfl, hpq.le⟩)))
  obtain ⟨a', ha', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (nhdsWithin_le_nhds (s := Ioi q) (hU.mem_nhds (hm q ⟨hpq.le, le_rfl⟩)))
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show a < p from ha)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show q < a' from ha')
  have h3 : Icc (u : ℝ) v ⊆ s.ray ∩ ((c.v.outerSteps K).changes : Set ℝ)ᶜ := fun x hx => by
    rcases lt_or_ge x p with h4 | h4
    · exact h1 ⟨hu1.trans_le hx.1, h4⟩
    · rcases le_or_gt x q with h5 | h5
      · exact hm x ⟨h4, h5⟩
      · exact h2 ⟨h5, hx.2.trans_lt hv2⟩
  exact (h s u v (hu2.trans (hpq.trans hv1)) (fun x hx => (h3 hx).1) (disjoint_left.2 fun x hx => (h3 hx).2)).mono hu2.le hv1.le

/-- The height of the walks as a random function. -/
theorem meas_outer {V : Ω → Word} (hV : Measurable V) (K : ℝ) (x : ℝ) : Measurable fun ω => ((V ω).outerSteps K).value x :=
  (N42_1Fin.measurable_heights hV K measurable_const).neg.add_const _

theorem meas_tipv (hP : Measurable P) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun ω => (tipB K (P ω)).value (a ω) :=
  (N42_1Fin.measurable_heights hP.fst (dual K) ha).add (hP.snd.neg.mul_const _)

theorem meas_alt (hC : Measurable C) (hP : Measurable P) (s : Side) {p q : ℚ} (hpq : (p : ℝ) < q) :
    MeasurableSet {ω | Disjoint (Icc (p : ℝ) q) (((C ω).v.outerSteps K).changes : Set ℝ) → Alt K (tipB K (P ω)) (C ω) s p q} := by
  have mfx : ∀ x : ℝ, Measurable fun ω => (C ω).f x := fun x => meas_f hC measurable_const
  have m1 : MeasurableSet {ω | ∀ x : ℚ, (x : ℝ) ∈ Ioo (p : ℝ) q → ((C ω).f (x : ℝ)).im = 0} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => measurableSet_eq_fun (Complex.measurable_im.comp (mfx x)) measurable_const
  have m2 : MeasurableSet {ω | ∀ y ∈ (P ω).1.breaks, (ω, y) ∈ {q' : Ω × ℝ | ∃ n : ℕ, ∀ x : ℚ, (x : ℝ) ∈ Ioo (p : ℝ) q →
      1 / ((n : ℝ) + 1) ≤ |((C q'.1).f (x : ℝ)).re - q'.2|}} := by
    refine meas_marks hP.fst ?_
    simp only [ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => measurableSet_le measurable_const
      (((Complex.measurable_re.comp ((mfx x).comp measurable_fst)).sub measurable_snd).abs)
  have m3 : MeasurableSet {ω | ((C ω).v.outerSteps K).value p = (tipB K (P ω)).value ((C ω).f (p : ℝ)).re} :=
    measurableSet_eq_fun (meas_outer (meas_v hC) K _) (meas_tipv hP (Complex.measurable_re.comp (mfx p)))
  have m4 : MeasurableSet {ω | ∀ p' q' : ℚ, (p : ℝ) ≤ p' → (p' : ℝ) < q' → (q' : ℝ) ≤ q →
      ∃ x : ℚ, (x : ℝ) ∈ Ioo (p' : ℝ) q' ∧ 0 < ((C ω).f (x : ℝ)).im} := by
    simp only [ofPred_exists, ofPred_forall]
    refine MeasurableSet.iInter fun p' => MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun x => ?_
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (Complex.measurable_im.comp (mfx x)))
  have m5 : MeasurableSet {ω | ((C ω).v.outerSteps K).value p = -s.sign * lam K} :=
    measurableSet_eq_fun (meas_outer (meas_v hC) K _) measurable_const
  refine ((meas_free (meas_v hC) K (Icc (p : ℝ) q) measurableSet_Icc).compl.union ((m1.inter (m2.inter m3)).union (m4.inter m5))).congr ?_
  ext ω
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or]
  refine imp_congr_right fun hd => ?_
  exact (or_congr (first_iff (tipSteps_valid (k := dual K) (P ω).1 (P ω).2) (outer_valid K (C ω).v) (Cod.f_real (C ω)) hpq hd)
    (second_iff (outer_valid K (C ω).v) (Cod.f_real (C ω)) hpq hd)).symm

/-- **`WordOK` is a Borel condition.** -/
theorem meas_wrd (hC : Measurable C) (hP : Measurable P) : MeasurableSet {ω | WordOK K (tipB K (P ω)) (C ω)} := by
  have h1 : ∀ s : Side, MeasurableSet {ω | ∀ p q : ℚ, (p : ℝ) < q → Icc (p : ℝ) q ⊆ s.ray →
      Disjoint (Icc (p : ℝ) q) (((C ω).v.outerSteps K).changes : Set ℝ) → Alt K (tipB K (P ω)) (C ω) s p q} := fun s => by
    have e : {ω | ∀ p q : ℚ, (p : ℝ) < q → Icc (p : ℝ) q ⊆ s.ray →
        Disjoint (Icc (p : ℝ) q) (((C ω).v.outerSteps K).changes : Set ℝ) → Alt K (tipB K (P ω)) (C ω) s p q} =
        ⋂ p : ℚ, ⋂ q : ℚ, ⋂ _ : (p : ℝ) < q, ⋂ _ : Icc (p : ℝ) q ⊆ s.ray,
          {ω | Disjoint (Icc (p : ℝ) q) (((C ω).v.outerSteps K).changes : Set ℝ) → Alt K (tipB K (P ω)) (C ω) s p q} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ =>
      meas_alt hC hP s h
  refine ((h1 .left).inter (h1 .right)).congr ?_
  ext ω
  show _ ↔ WordOK K (tipB K (P ω)) (C ω)
  rw [wordOK_rat]
  exact ⟨fun h s => by cases s; exacts [h.1, h.2], fun h => ⟨h .left, h .right⟩⟩

/-- **The conditions on the word and the pin are Borel.** -/
theorem wrdStep : WrdStep := fun K _ => by
  have hC : Measurable fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => q.2 := measurable_snd
  have hP : Measurable fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => q.1.1 := measurable_fst.comp measurable_fst
  have hL : Measurable fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => q.1.2.1 := (measurable_snd.comp measurable_fst).fst
  have hR : Measurable fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => q.1.2.2 := (measurable_snd.comp measurable_fst).snd
  refine (((meas_leg (meas_v hC)).inter (meas_fil (meas_v hC) K)).inter ((meas_wrd (K := K) hC hP).inter (meas_pin hL hR hC))).congr ?_
  ext q
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.leg, h.fil⟩, h.wrd, h.pin⟩⟩

end IGBlueprint.Lib.N47_2FinLaw
