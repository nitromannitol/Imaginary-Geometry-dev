import IGBlueprint.Lib.N62_6FinQCPol
import IGBlueprint.Lib.N62_7FinClo
import IGBlueprint.Lib.N62_7FinCht
import IGBlueprint.Lib.N62_5FinAsm
import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N62_7FinStm

/-!
# Node 62.6, `CopiesStep`: the record on the whole law

`exists_tag`: every probability measure lives on a space where a given set is measurable. `exists_seam`: the seam of a random slit is measurable, also when the
landing point is a change of the data. `exists_space`: a space with a field of the given law on which the record is a random variable, also off the regular landings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift BankClock bank_clock)
open IGBlueprint.Lib.N59_2Fin (hf continuous_run)

/-! ### One more measurable set -/

theorem exists_sub {X : Type} [MeasurableSpace X] (μ : Measure X) (N : Set X) :
    ∃ ν : Measure N, (∀ A, MeasurableSet A → ν (Subtype.val ⁻¹' A) = μ (A ∩ N)) ∧ ∀ t : Set N, μ (Subtype.val '' t) ≤ ν t := by
  let m : OuterMeasure N := OuterMeasure.comap Subtype.val μ.toOuterMeasure
  have hm : ∀ t : Set N, m t = μ (Subtype.val '' t) := fun t => rfl
  have hle : (inferInstance : MeasurableSpace N) ≤ m.caratheodory := by
    rintro _ ⟨B, hB, rfl⟩
    refine (OuterMeasure.isCaratheodory_iff _).2 fun t => ?_
    rw [hm, hm, hm, ← measure_inter_add_sdiff (Subtype.val '' t) hB]
    congr 2
    · ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
    · ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
  refine ⟨m.toMeasure hle, fun A hA => ?_, fun t => le_toMeasure_apply m hle t⟩
  rw [toMeasure_apply _ _ (measurable_subtype_coe hA), hm, Subtype.image_preimage_coe, inter_comm]

/-- **A set becomes measurable**, and a set which does not meet a measurable neighbourhood of it stays as large as it was. -/
theorem exists_tag {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (N : Set X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (pj : Ω → X), IsProbabilityMeasure P ∧ Measurable pj ∧ P.map pj = μ ∧
      MeasurableSet (pj ⁻¹' N) ∧ ∀ D, MeasurableSet D → Disjoint N D → ∀ Z ⊆ D, P (pj ⁻¹' Z) = 0 → μ Z = 0 := by
  set M := toMeasurable μ N with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable μ N
  have hNM : N ⊆ M := subset_toMeasurable μ N
  obtain ⟨ν₁, h1, -⟩ := exists_sub μ N
  obtain ⟨ν₂, h2, h3⟩ := exists_sub (μ.restrict Mᶜ) Nᶜ
  let pj : N ⊕ (Nᶜ : Set X) → X := Sum.elim Subtype.val Subtype.val
  have hpj : Measurable pj := measurable_subtype_coe.sumElim measurable_subtype_coe
  let P : Measure (N ⊕ (Nᶜ : Set X)) := ν₁.map Sum.inl + ν₂.map Sum.inr
  have hP : P.map pj = μ := by
    ext A hA
    rw [Measure.map_apply hpj hA, Measure.add_apply, Measure.map_apply measurable_inl (hpj hA), Measure.map_apply measurable_inr (hpj hA)]
    have e1 : ν₁ (Sum.inl ⁻¹' (pj ⁻¹' A)) = μ (A ∩ N) := h1 A hA
    have e2 : ν₂ (Sum.inr ⁻¹' (pj ⁻¹' A)) = μ.restrict Mᶜ (A ∩ Nᶜ) := h2 A hA
    have e3 : A ∩ Nᶜ ∩ Mᶜ = A \ M := by
      ext y; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hy => h.2 (hNM hy)⟩, h.2⟩⟩
    rw [e1, e2, Measure.restrict_apply' hMm.compl, inter_comm A N, ← Measure.measure_toMeasurable_inter hA (measure_ne_top μ N), ← hM, e3,
      inter_comm M A]
    exact measure_inter_add_sdiff A hMm
  refine ⟨_, inferInstance, P, pj, ⟨?_⟩, hpj, hP, ?_, fun D hD hND Z hZ h0 => ?_⟩
  · have : P univ = (P.map pj) univ := by rw [Measure.map_apply hpj MeasurableSet.univ, preimage_univ]
    rw [this, hP]; exact measure_univ
  · have e : pj ⁻¹' N = range Sum.inl := by
      ext x
      rcases x with x | x
      · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => x.2⟩
      · exact ⟨fun h => absurd h x.2, fun ⟨y, hy⟩ => by cases hy⟩
    rw [e]; exact measurableSet_range_inl
  · have h4 : ν₂ (Sum.inr ⁻¹' (pj ⁻¹' Z)) = 0 := by
      have h4 : ν₂.map Sum.inr (pj ⁻¹' Z) ≤ P (pj ⁻¹' Z) := by
        rw [show P (pj ⁻¹' Z) = ν₁.map Sum.inl (pj ⁻¹' Z) + ν₂.map Sum.inr (pj ⁻¹' Z) from Measure.add_apply _ _ _]; exact le_add_self
      exact le_antisymm (((Measure.le_map_apply measurable_inr.aemeasurable _).trans h4).trans h0.le) zero_le
    have h5 : μ.restrict Mᶜ Z = 0 := by
      refine le_antisymm (le_trans ((measure_mono fun z hz => ?_).trans (h3 _)) h4.le) zero_le
      exact ⟨⟨z, fun hn => disjoint_left.1 hND hn (hZ hz)⟩, hz, rfl⟩
    rw [Measure.restrict_apply' hMm.compl] at h5
    have h6 : μ (Z ∩ M) = 0 := by
      refine measure_mono_null (inter_subset_inter_left _ hZ) ?_
      rw [inter_comm, hM, Measure.measure_toMeasurable_inter hD (measure_ne_top μ N), hND.inter_eq, measure_empty]
    refine measure_mono_null (fun z hz => ?_) (measure_union_null h6 h5)
    by_cases h7 : z ∈ M
    · exact Or.inl ⟨hz, h7⟩
    · exact Or.inr ⟨hz, h7⟩

/-! ### The seam of a random slit -/

section Valley

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

/-- The visits of a point of a bank after the time `t`. -/
theorem visit_iff (S : Slit A z x e p) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (hB : BankClock A p (e s) τ σ) {θ t : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : A.hydroChart (realPt (p + θ * (e s - p))) ∈ (A.part t 1).trace ↔ t ≤ σ θ := by
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  rw [N47_3Fin.trace_part _ ht.1 ht.2 le_rfl]
  have hne : e s ≠ p := S.corner_ne s
  have hmem : ∀ θ ∈ Ioo (0 : ℝ) 1, p + θ * (e s - p) ∈ uIoo p (e s) := fun θ h => N62_5Fin.uIoo_mem hne.symm h
  constructor
  · rintro ⟨r, hr, h⟩
    rcases le_or_gt r (σ θ) with h1 | h1
    · exact hr.1.trans h1
    exfalso
    have h2 := hB.maps hθ'
    obtain ⟨θ', h3, h4⟩ := hB.surj (show r ∈ Icc τ 1 from ⟨h2.1.trans h1.le, hr.2⟩)
    have h5 : A.hydroChart (realPt (p + θ' * (e s - p))) = A.hydroChart (realPt (p + θ * (e s - p))) := by rw [hB.run θ' h3, h4, h]
    have h6 : θ < θ' := by
      by_contra h7
      exact absurd (hB.mono h3 hθ' (not_lt.1 h7)) (by rw [h4]; exact not_le.2 h1)
    have key : p + θ' * (e s - p) = p + θ * (e s - p) := by
      rcases h3.2.eq_or_lt with h7 | h7
      · exfalso
        rw [h7, one_mul, add_sub_cancel, (S.corner (e s)).2 (by cases s; exacts [Or.inl rfl, Or.inr rfl])] at h5
        have h8 := hmem θ hθ
        have h9 := S.mid
        rcases (S.corner _).1 h5.symm with h10 | h10 <;> cases s <;> rw [h10] at h8
        · rw [uIoo_of_gt h9.1] at h8; exact lt_irrefl _ h8.1
        · rw [uIoo_of_lt h9.2] at h8; exact absurd (h8.1.trans h9.1) (lt_irrefl _)
        · rw [uIoo_of_gt h9.1] at h8; exact absurd (h8.2.trans h9.2) (lt_irrefl _)
        · rw [uIoo_of_lt h9.2] at h8; exact lt_irrefl _ h8.2
      · have h8 := S.inj s ⟨_, hmem θ' ⟨hθ.1.trans h6, h7⟩, rfl⟩ ⟨_, hmem θ hθ, rfl⟩ h5
        exact Complex.ofReal_injective (OnePoint.coe_injective h8)
    have := mul_right_cancel₀ (sub_ne_zero.2 hne) (add_left_cancel key)
    exact h6.ne' this
  · intro h
    exact ⟨σ θ, ⟨h, (hB.maps hθ').2⟩, (hB.run θ hθ').symm⟩

theorem clock_strict (S : Slit A z x e p) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (hB : BankClock A p (e s) τ σ) {θ θ' : ℝ} (h : 0 < θ) (h1 : θ < θ')
    (h2 : θ' < 1) : σ θ < σ θ' := by
  have m1 : θ ∈ Icc (0 : ℝ) 1 := ⟨h.le, (h1.trans h2).le⟩
  have m2 : θ' ∈ Icc (0 : ℝ) 1 := ⟨(h.trans h1).le, h2.le⟩
  refine lt_of_le_of_ne (hB.mono m1 m2 h1.le) fun he => ?_
  have hne : e s ≠ p := S.corner_ne s
  have h5 : A.hydroChart (realPt (p + θ * (e s - p))) = A.hydroChart (realPt (p + θ' * (e s - p))) := by rw [hB.run _ m1, hB.run _ m2, he]
  have h8 := S.inj s ⟨_, N62_5Fin.uIoo_mem hne.symm ⟨h, h1.trans h2⟩, rfl⟩ ⟨_, N62_5Fin.uIoo_mem hne.symm ⟨h.trans h1, h2⟩, rfl⟩ h5
  have key := Complex.ofReal_injective (OnePoint.coe_injective h8)
  exact h1.ne (mul_right_cancel₀ (sub_ne_zero.2 hne) (add_left_cancel key))

/-- Some rational point west of `q` is left earlier for good than `q`. -/
def Falls (A : Curve) (l q : ℝ) : Prop :=
  ∃ q' t : ℚ, l < q' ∧ (q' : ℝ) < q ∧ (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ A.hydroChart (realPt q') ∉ (A.part t 1).trace ∧ A.hydroChart (realPt q) ∈ (A.part t 1).trace

theorem falls_of_gt (S : Slit A z x e p) (hT : LogLift z A T) {q : ℝ} (h1 : p < q) (h2 : q < e .right) : Falls A (e .left) q := by
  obtain ⟨τ, σ, hB⟩ := bank_clock S hT .right
  obtain ⟨q', h3, h4⟩ := exists_rat_btwn h1
  have hd : 0 < e .right - p := sub_pos.2 S.mid.2
  have hp : ∀ y : ℝ, p + (y - p) / (e .right - p) * (e .right - p) = y := fun y => by rw [div_mul_cancel₀ _ hd.ne']; ring
  have m : ∀ y : ℝ, p < y → y < e .right → (y - p) / (e .right - p) ∈ Ioo (0 : ℝ) 1 := fun y a b =>
    ⟨div_pos (sub_pos.2 a) hd, (div_lt_one hd).2 (by linarith)⟩
  have m1 := m q' h3 (h4.trans h2)
  have m2 := m q h1 h2
  obtain ⟨t, h5, h6⟩ := exists_rat_btwn (clock_strict S hB m1.1 (div_lt_div_of_pos_right (by linarith) hd) m2.2)
  have b1 := hB.maps ⟨m1.1.le, m1.2.le⟩
  have b2 := hB.maps ⟨m2.1.le, m2.2.le⟩
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨(hB.tau.1.trans b1.1).trans h5.le, h6.le.trans b2.2⟩
  refine ⟨q', t, S.mid.1.trans h3, h4, ht, fun h => ?_, ?_⟩
  · rw [← hp q', visit_iff S hB m1 ht] at h; exact absurd h (not_le.2 h5)
  · rw [← hp q, visit_iff S hB m2 ht]; exact h6.le

theorem not_falls (S : Slit A z x e p) (hT : LogLift z A T) {q : ℝ} (h1 : q < p) (h2 : e .left < q) : ¬ Falls A (e .left) q := by
  rintro ⟨q', t, h3, h4, ht, h5, h6⟩
  obtain ⟨τ, σ, hB⟩ := bank_clock S hT .left
  have hd : 0 < p - e .left := sub_pos.2 S.mid.1
  have hp : ∀ y : ℝ, p + (p - y) / (p - e .left) * (e .left - p) = y := fun y => by
    rw [show e .left - p = -(p - e .left) by ring, mul_neg, div_mul_cancel₀ _ hd.ne']; ring
  have m : ∀ y : ℝ, y < p → e .left < y → (p - y) / (p - e .left) ∈ Ioo (0 : ℝ) 1 := fun y a b =>
    ⟨div_pos (sub_pos.2 a) hd, (div_lt_one hd).2 (by linarith)⟩
  have m1 := m q' (h4.trans h1) h3
  have m2 := m q h1 h2
  rw [← hp q', visit_iff S hB m1 ht] at h5
  rw [← hp q, visit_iff S hB m2 ht] at h6
  exact h5 (h6.trans (clock_strict S hB m2.1 (div_lt_div_of_pos_right (by linarith) hd) m1.2).le)

end Valley

section Meas

variable {X : Type} [MeasurableSpace X] {G : Set X} {c : X → Curve} {x p : X → ℝ} {e : X → Side → ℝ} {z : ℂ}

theorem meas_falls (hc : Measurable c) {R : X × ℝ → ℂ} (hR : Measurable R) {l r : X → ℝ} (hl : Measurable l) (hr : Measurable r) (q : ℚ) :
    MeasurableSet {ω | l ω < q ∧ (q : ℝ) < r ω ∧ ∃ q' t : ℚ, l ω < q' ∧ (q' : ℝ) < q ∧ (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      pt (R (ω, (q' : ℝ))) ∉ ((c ω).part t 1).trace ∧ pt (R (ω, (q : ℝ))) ∈ ((c ω).part t 1).trace} := by
  have hm : ∀ q t : ℚ, MeasurableSet {ω | pt (R (ω, (q : ℝ))) ∈ ((c ω).part t 1).trace} := fun q t =>
    N61_2Fin.measurable_mem_trace.preimage ((OnePoint.continuous_coe.measurable.comp (hR.comp (measurable_id.prodMk measurable_const))).prodMk
      ((meas_cut t 1).comp hc))
  refine (measurableSet_lt hl measurable_const).inter ((measurableSet_lt measurable_const hr).inter ?_)
  have e1 : {ω | ∃ q' t : ℚ, l ω < q' ∧ (q' : ℝ) < q ∧ (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      pt (R (ω, (q' : ℝ))) ∉ ((c ω).part t 1).trace ∧ pt (R (ω, (q : ℝ))) ∈ ((c ω).part t 1).trace} =
      ⋃ (q' : ℚ) (t : ℚ), {ω | l ω < q' ∧ (q' : ℝ) < q ∧ (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        pt (R (ω, (q' : ℝ))) ∉ ((c ω).part t 1).trace ∧ pt (R (ω, (q : ℝ))) ∈ ((c ω).part t 1).trace} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
  refine (congrArg MeasurableSet e1).mpr ?_
  exact MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun t => (measurableSet_lt hl measurable_const).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((hm q' t).compl.inter (hm q t))))

/-- **The seam of a random slit is measurable.** -/
theorem exists_seam [StandardBorelSpace X] [Nonempty X] (hG : MeasurableSet G)
    (hc : Measurable c) (hx : Measurable x) (hS : ∀ ω ∈ G, Slit (c ω) z (x ω) (e ω) (p ω)) (hT : ∀ ω ∈ G, ∃ T, LogLift z (c ω) T) :
    ∃ s : X → ℝ, Measurable s ∧ ∀ ω ∈ G, s ω = p ω := by
  obtain ⟨R, hR, hRe⟩ := N62_7Fin.exists_real hG hc fun ω hω => ⟨_, _, _, _, hS ω hω⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := N62_7Fin.exists_corners hG hR hx (fun ω hω => ⟨_, _, hS ω hω⟩) hRe
  obtain ⟨F, hF, hFe⟩ : ∃ F : ℚ → Set X, (∀ q, MeasurableSet (F q)) ∧
      ∀ ω ∈ G, ∀ q : ℚ, ω ∈ F q ↔ e ω .left < q ∧ (q : ℝ) < e ω .right ∧ Falls (c ω) (e ω .left) q := by
    refine ⟨_, fun q => meas_falls hc hR hl hr q, fun ω hω q => ?_⟩
    have h1 : ∀ v : ℝ, pt (R (ω, v)) = (c ω).hydroChart (realPt v) := fun v => by rw [(hS ω hω).f_real, hRe ω hω]
    rw [mem_ofPred_eq, (hlr ω hω).1, (hlr ω hω).2]
    simp only [h1]
    exact Iff.rfl
  classical
  have key : ∀ ω ∈ G, ∀ a : ℝ, p ω < a ↔ ∃ q : {q : ℚ // (q : ℝ) < a}, ω ∈ F q.1 := fun ω hω a => by
    have S := hS ω hω
    obtain ⟨T, hT'⟩ := hT ω hω
    constructor
    · intro h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min h S.mid.2)
      exact ⟨⟨q, h2.trans_le (min_le_left _ _)⟩, (hFe ω hω q).2 ⟨S.mid.1.trans h1, h2.trans_le (min_le_right _ _),
        falls_of_gt S hT' h1 (h2.trans_le (min_le_right _ _))⟩⟩
    · rintro ⟨⟨q, h1⟩, h2⟩
      obtain ⟨h3, h4, h5⟩ := (hFe ω hω q).1 h2
      exact (not_lt.1 fun h6 => not_falls S hT' h6 h3 h5).trans_lt h1
  refine ⟨fun ω => if ω ∈ G then p ω else 0, measurable_of_Iio fun a => ?_, fun ω hω => ite_eq_left hω⟩
  have he : (fun ω => if ω ∈ G then p ω else 0) ⁻¹' Iio a = (G ∩ ⋃ q : {q : ℚ // (q : ℝ) < a}, F q.1) ∪ (Gᶜ ∩ {_ω | 0 < a}) := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [mem_preimage, hω, ite_true, mem_Iio, mem_union, mem_inter_iff, true_and, mem_compl_iff, not_true, false_and, or_false, mem_iUnion]
      exact key ω hω a
    · simp [hω]
  rw [he]
  exact (hG.inter (MeasurableSet.iUnion fun q : {q : ℚ // (q : ℝ) < a} => hF q.1)).union (hG.compl.inter (MeasurableSet.const _))

end Meas

/-! ### The record -/

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The slit of a landing at a real point**, also at a change of the data. -/
theorem ae_slit (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, let a : Arrival := ⟨k, θ, b, z, h⟩
    a.stem.finish ≠ pole → Slit a.stem a.z a.x a.port a.seam ∧ ∃ T, LogLift a.z a.stem T := by
  filter_upwards [N62_2Fin.ae_wlk (θ := θ) hk hb hz, N62_5Fin.ae_pl (θ := θ) hk hb hz, N62_7Fin.liftStep k θ b z hk hb hz] with h ⟨q, hw⟩ hpl hL a hne
  have hw : N62_2Fin.Wlk a.z a.ray a.stem q := hw
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, q = realPt y := by
    rcases N43_3Fin.real_or_pole hw.front with h1 | ⟨y, rfl⟩
    · exact absurd (hw.finish.trans h1) hne
    · exact ⟨y, rfl⟩
  have hx : a.x = y := by show (value a.stem.finish).re = y; rw [hw.finish]; exact Complex.ofReal_re y
  rw [← hx] at hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := N62_1Fin.atCorners_of hz hw
  obtain ⟨p, hp, -, -⟩ := N62_5Fin.seamStep _ _ _ _ _ _ ⟨hz, hw, h2, h1, h3⟩ hpl
  have hs : a.atSeam a.seam := Classical.epsilon_spec ⟨p, hp⟩
  exact ⟨⟨hz, hw.start, hw.open_sub, hw.finish, h2, hs.1, h3, h4, h5, fun s => (hs.2 s).1, fun s => (hs.2 s).2⟩,
    hL a.x hw.clo hw.open_sub hw.finish⟩

/-- Countably many points are missed. -/
theorem ae_miss (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {D : Set ℂ} (hD : D.Countable) (hDH : ∀ w ∈ D, w ∈ H ∧ w ≠ z) :
    ∀ᵐ h ∂b.law, ∀ w ∈ D, pt w ∉ (halfPath k θ b z h).trace := by
  refine (ae_ball_iff hD).2 fun w hw => ?_
  filter_upwards [N62_2Fin.ae_wlk (θ := θ) hk hb hz, N43_4Fin.half_ne (θ := θ) hk hb hz (hDH w hw).2.symm] with h ⟨q, h1⟩ h2 h3
  rcases (h1.trace _).1 h3 with h4 | h4 | ⟨s, hs, h4⟩
  · exact N43_4Fin.frontier_not h1.front (h4 ▸ ⟨w, (hDH w hw).1, rfl⟩)
  · exact (hDH w hw).2 (OnePoint.coe_injective h4)
  · exact h2 s hs (OnePoint.coe_injective h4).symm

/-- **The seam of a stem which ends at the pole** has one of three values. -/
theorem ae_pole (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, let a : Arrival := ⟨k, θ, b, z, h⟩
    a.stem.finish = pole → a.seam ∈ seams := by
  filter_upwards [N62_2Fin.ae_wlk (θ := θ) hk hb hz, ae_miss (θ := θ) hk hb hz (countable_iUnion fun i => tests_countable (fixE i).1.2 z)
    fun w hw => by obtain ⟨i, hi⟩ := mem_iUnion.1 hw; exact ⟨hi.1, hi.2.1⟩] with h ⟨q, h1⟩ h2 a h3
  refine seam_pole (z := z) ⟨h3, fun s hs => ?_⟩ fun i w hw => h2 w (mem_iUnion.2 ⟨i, hw⟩)
  rcases hs.1.eq_or_lt with h4 | h4
  · rw [← h4, show (Arrival.stem ⟨k, θ, b, z, h⟩).run 0 = pt z from h1.start]; exact ⟨z, hz, rfl⟩
  · exact h1.open_sub ⟨s, ⟨h4, hs.2⟩, rfl⟩

end IGBlueprint.Lib.N62_6Fin.QC
