import IGBlueprint.Lib.N43_5FinFil

/-!
# Node 43.5: `FillStep`, assembly

`read_test`: for each test, the mean given the two records and the mean is read from the two records alone. `fillStep` follows, since
the evaluations generate the σ-algebra of the fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open InteractingSLE.WangWu (pouTest)

variable {P : Measure HField} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : HField → Y₁} {F₂ : HField → Y₂}
  {S₁ : Y₁ → Set ℂ} {S₂ : Y₂ → Set ℂ} {T₁ T₂ M : HField → HField}

theorem Kern.meas_tch (k : Kern P F₁ S₁ T₁) (n : ℕ) (i : ℤ × ℤ) :
    MeasurableSet[readSigma P F₁] {h | Tch (S₁ (k.meas.mk F₁ h)) n i} :=
  @MeasurableSet.compl _ _ (readSigma P F₁) (k.miss (isOpen_cel n i) inter_subset_left)

theorem Kern.meas_grpA (k : Kern P F₁ S₁ T₁) (φ : HTest) (z : ℂ) (ρ : ℝ) (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    MeasurableSet[readSigma P F₁] {h | grpA φ z ρ n (S₁ (k.meas.mk F₁ h)) = Q} := by
  have h1 := @meas_filter HField (ℤ × ℤ) (readSigma P F₁) (ind φ n) (fun h i => Tch (ball z ρ) n i ∨ Tch (S₁ (k.meas.mk F₁ h)) n i) (fun i => ?_) Q
  · convert h1 using 1
    ext h
    refine iff_of_eq (congrArg (fun R => R = Q) ?_)
    unfold grpA
    congr
  exact @MeasurableSet.union _ (readSigma P F₁) _ _ (@MeasurableSet.const _ (readSigma P F₁) _) (k.meas_tch n i)

theorem Kern.meas_grpB (k : Kern P F₁ S₁ T₁) (φ : HTest) (z : ℂ) (ρ : ℝ) (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    MeasurableSet[readSigma P F₁] {h | grpB φ z ρ n (S₁ (k.meas.mk F₁ h)) = Q} := by
  have h1 := @meas_filter HField (ℤ × ℤ) (readSigma P F₁) (ind φ n) (fun h i => ¬ Tch (ball z ρ) n i ∧ Tch (S₁ (k.meas.mk F₁ h)) n i) (fun i => ?_) Q
  · convert h1 using 1
    ext h
    refine iff_of_eq (congrArg (fun R => R = Q) ?_)
    unfold grpB
    congr
  exact @MeasurableSet.inter _ (readSigma P F₁) _ _ (@MeasurableSet.const _ (readSigma P F₁) _) (k.meas_tch n i)

/-- The event of a small variance. -/
theorem Kern.meas_small (k : Kern P F₁ S₁ T₁) (φ : HTest) (n : ℕ) {A : HField → Finset (ℤ × ℤ)}
    (hA : ∀ Q, MeasurableSet[readSigma P F₁] {h | A h = Q}) (c : ℝ) :
    MeasurableSet[readSigma P F₁] {h | greenCov (points (k.dom h)) (par φ n (A h)) (par φ n (A h)) ≤ c} := by
  refine @meas_cases HField (Finset (ℤ × ℤ)) (readSigma P F₁) _ A hA
    (fun Q h => greenCov (points (k.dom h)) (par φ n Q) (par φ n Q) ≤ c) fun Q => ?_
  have h1 := (N25_4Fin.measurable_gc (par φ n Q)).comp k.measurable_dom
  exact h1 measurableSet_Iic

theorem meas_pieces {Ω : Type} {G : MeasurableSpace Ω} (I : Finset (ℤ × ℤ)) {A B : Ω → Finset (ℤ × ℤ)} {f g l : ℤ × ℤ → Ω → ℝ}
    (ha : ∀ i, MeasurableSet {h | i ∈ A h}) (hb : ∀ i, MeasurableSet {h | i ∈ B h}) (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) (hl : ∀ i, Measurable (l i)) :
    Measurable fun h => ∑ i ∈ I, if i ∈ A h then f i h else if i ∈ B h then g i h else l i h :=
  Finset.measurable_fun_sum _ fun i _ => Measurable.ite (ha i) (hf i) (Measurable.ite (hb i) (hg i) (hl i))

/-- The error of the approximation. -/
theorem split_sum (φ : HTest) (n : ℕ) {A B : Finset (ℤ × ℤ)} (hA : A ⊆ ind φ n) (hB : B ⊆ ind φ n) (hdj : Disjoint A B)
    (M T₁ T₂ : HField) {f : ℤ × ℤ → ℝ} (hf : ∀ i ∈ ind φ n, i ∉ A → i ∉ B → M (pouTest φ n i) = f i) :
    M φ - (∑ i ∈ ind φ n, if i ∈ A then T₁ (pouTest φ n i) else if i ∈ B then T₂ (pouTest φ n i) else f i) =
      (M (par φ n A) - T₁ (par φ n A)) + (M (par φ n B) - T₂ (par φ n B)) := by
  have b0 : M φ = ∑ i ∈ ind φ n, M (pouTest φ n i) := by rw [← map_sum, sum_ind]
  have b1 : ∀ (g : ℤ × ℤ → ℝ) (Q : Finset (ℤ × ℤ)), Q ⊆ ind φ n → ∑ i ∈ Q, g i = ∑ i ∈ ind φ n, if i ∈ Q then g i else 0 := fun g Q hQ => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hQ]
  have b2 : ∀ (T : HField) (Q : Finset (ℤ × ℤ)), T (par φ n Q) = ∑ i ∈ Q, T (pouTest φ n i) := fun T Q => by rw [par, map_sum]
  rw [b2, b2, b2, b2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, b1 _ _ hA, b1 _ _ hB, b0, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.1 hdj hiA
    rw [ite_eq_left hiA, ite_eq_left hiA, ite_eq_right hiB, add_zero]
  · by_cases hiB : i ∈ B
    · rw [ite_eq_right hiA, ite_eq_left hiB, ite_eq_right hiA, ite_eq_left hiB, zero_add]
    · rw [ite_eq_right hiA, ite_eq_right hiB, ite_eq_right hiA, ite_eq_right hiB, add_zero, sub_eq_zero]
      exact hf i hi hiA hiB

/-- The final estimate: two small errors and a likely event. -/
theorem small_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} {D D₁ D₂ : Set Ω} {X a b : Ω → ℝ}
    (hD : D ⊆ D₁ ∩ D₂) (hn : P.real Dᶜ ≤ ε / 2) (key : ∀ᵐ h ∂P, h ∈ D → X h = a h + b h)
    (e₁ : P.real {h | h ∈ D₁ ∧ ε / 2 ≤ |a h|} ≤ ε / 4) (e₂ : P.real {h | h ∈ D₂ ∧ ε / 2 ≤ |b h|} ≤ ε / 4) :
    P {h | ε < |X h|} ≤ ENNReal.ofReal ε := by
  set E₁ : Set Ω := {h | h ∈ D₁ ∧ ε / 2 ≤ |a h|}
  set E₂ : Set Ω := {h | h ∈ D₂ ∧ ε / 2 ≤ |b h|}
  have hsub : ({h | ε < |X h|} : Set Ω) ≤ᵐ[P] (Dᶜ ∪ (E₁ ∪ E₂) : Set Ω) := by
    filter_upwards [key] with h hk hh
    have hh : ε < |X h| := hh
    by_cases hg : h ∈ D
    · right
      rw [hk hg] at hh
      by_contra hcon
      have h1 : |a h| < ε / 2 := by
        by_contra h1
        exact hcon (.inl ⟨(hD hg).1, not_lt.1 h1⟩)
      have h2 : |b h| < ε / 2 := by
        by_contra h2
        exact hcon (.inr ⟨(hD hg).2, not_lt.1 h2⟩)
      have := hh.trans_le (abs_add_le _ _)
      linarith
    · exact .inl hg
  refine (measure_mono_ae hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc P.real (Dᶜ ∪ (E₁ ∪ E₂)) ≤ P.real Dᶜ + (P.real E₁ + P.real E₂) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ ε / 2 + (ε / 4 + ε / 4) := add_le_add hn (add_le_add e₁ e₂)
    _ = ε := by ring

/-- For fine meshes the two groups are disjoint and small. -/
theorem groups_small {z : ℂ} (k₁ : Kern P F₁ S₁ T₁) (k₂ : Kern P F₂ S₂ T₂) (hz : ∀ᵐ h ∂P, H ∩ S₁ (F₁ h) ∩ S₂ (F₂ h) ⊆ {z})
    (φ : HTest) {c : ℝ} (hc0 : 0 < c) : ∃ ρ : ℝ, ∀ᵐ h ∂P, ∀ᶠ n in atTop,
      (greenCov (points (k₁.dom h)) (par φ n (grpA φ z ρ n (S₁ (k₁.meas.mk F₁ h)))) (par φ n (grpA φ z ρ n (S₁ (k₁.meas.mk F₁ h)))) ≤ c ^ 2 ∧
        greenCov (points (k₂.dom h)) (par φ n (grpB φ z ρ n (S₂ (k₂.meas.mk F₂ h)))) (par φ n (grpB φ z ρ n (S₂ (k₂.meas.mk F₂ h)))) ≤ c ^ 2) ∧
        Disjoint (grpA φ z ρ n (S₁ (k₁.meas.mk F₁ h))) (grpB φ z ρ n (S₂ (k₂.meas.mk F₂ h))) := by
  obtain ⟨ρ, hρ, hgeo⟩ := geo φ z hc0
  refine ⟨ρ, ?_⟩
  filter_upwards [hz, k₁.isOpen, k₂.isOpen, k₁.meas.ae_eq_mk, k₂.meas.ae_eq_mk, k₁.points_dom, k₂.points_dom] with h a1 a2 a3 a4 a5 a6 a7
  filter_upwards [hgeo _ _ a2 a3 a1] with n ⟨b1, b2, b3⟩
  rw [a6, a7, ← a4, ← a5]
  exact ⟨⟨b1, b2⟩, b3⟩

theorem meas_mem {Ω κ : Type} [Countable κ] {G G' : MeasurableSpace Ω} (hG : G ≤ G') {A : Ω → Finset κ}
    (hA : ∀ Q, MeasurableSet[G] {h | A h = Q}) (i : κ) : MeasurableSet[G'] {h | i ∈ A h} :=
  hG _ (@meas_cases Ω (Finset κ) G _ A hA (fun Q _ => i ∈ Q) fun _ => @MeasurableSet.const _ G _)

theorem meas_eval {Ω : Type} {G G' : MeasurableSpace Ω} (hG : G ≤ G') {T : Ω → HField} (hT : Measurable[G] T) (φ : HTest) :
    Measurable[G'] fun h => T h φ := (N30_2Ker.measurable_eval_fld φ).comp (hT.mono hG le_rfl)

/-- The readable approximation, for given groups of pieces. -/
theorem approx_groups (k₁ : Kern P F₁ S₁ T₁) (k₂ : Kern P F₂ S₂ T₂) (M : HField → HField) (φ : HTest) (n : ℕ)
    {A B : HField → Finset (ℤ × ℤ)} (hA : ∀ Q, MeasurableSet[readSigma P F₁] {h | A h = Q})
    (hB : ∀ Q, MeasurableSet[readSigma P F₂] {h | B h = Q}) (sA : ∀ h, A h ⊆ ind φ n) (sB : ∀ h, B h ⊆ ind φ n)
    {f : ℤ × ℤ → HField → ℝ} (hf : ∀ i, Measurable[readSigma P F₁ ⊔ readSigma P F₂] (f i))
    (hoff : ∀ᵐ h ∂P, ∀ i ∈ ind φ n, i ∉ A h → i ∉ B h → M h (pouTest φ n i) = f i h) :
    ∃ N : HField → ℝ, Measurable[readSigma P F₁ ⊔ readSigma P F₂] N ∧ ∀ᵐ h ∂P, Disjoint (A h) (B h) → M h φ - N h =
      (M h (par φ n (A h)) - T₁ h (par φ n (A h))) + (M h (par φ n (B h)) - T₂ h (par φ n (B h))) := by
  obtain ⟨T₁', m₁, t₁⟩ := k₁.version
  obtain ⟨T₂', m₂, t₂⟩ := k₂.version
  refine ⟨fun h => ∑ i ∈ ind φ n, if i ∈ A h then T₁' h (pouTest φ n i) else if i ∈ B h then T₂' h (pouTest φ n i) else f i h,
    meas_pieces (G := readSigma P F₁ ⊔ readSigma P F₂) (ind φ n)
      (f := fun i h => T₁' h (pouTest φ n i)) (g := fun i h => T₂' h (pouTest φ n i)) (l := f) (meas_mem le_sup_left hA)
      (meas_mem le_sup_right hB)
      (fun i => meas_eval le_sup_left m₁ _) (fun i => meas_eval le_sup_right m₂ _) hf, ?_⟩
  filter_upwards [t₁, t₂, hoff] with h a1 a2 a3 hdj
  rw [← split_sum φ n (sA h) (sB h) hdj (M h) (T₁ h) (T₂ h) (f := fun i => f i h) a3, a1, a2]

/-- The pieces outside both groups are known. -/
theorem approx_off [IsProbabilityMeasure P] (k₁ : Kern P F₁ S₁ T₁) (k₂ : Kern P F₂ S₂ T₂)
    (k : Kern P (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M)
    (hΩ : ∃ Ω₀ : Set HField, (∀ᵐ h ∂P, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, H \ S₁ (F₁ h) = H \ S₁ (F₁ h') →
      H \ S₂ (F₂ h) = H \ S₂ (F₂ h') → T₁ h = T₁ h' → T₂ h = T₂ h' →
      ∀ φ : HTest, tsupport φ ⊆ H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) → M h φ = M h' φ)
    (φ : HTest) (z : ℂ) (ρ : ℝ) (n : ℕ) :
    ∃ f : ℤ × ℤ → HField → ℝ, (∀ i, Measurable[readSigma P F₁ ⊔ readSigma P F₂] (f i)) ∧
      ∀ᵐ h ∂P, ∀ i ∈ ind φ n, i ∉ grpA φ z ρ n (S₁ (k₁.meas.mk F₁ h)) → i ∉ grpB φ z ρ n (S₂ (k₂.meas.mk F₂ h)) →
        M h (pouTest φ n i) = f i h := by
  choose f hf hfM using fun i : ℤ × ℤ => off_known k₁ k₂ k.green.1 hΩ (pouTest φ n i) (isOpen_cel n i) inter_subset_left (piece_cel φ n i)
  refine ⟨f, hf, ?_⟩
  filter_upwards [k₁.meas.ae_eq_mk, k₂.meas.ae_eq_mk, ae_all_iff.2 hfM] with h a3 a4 a5 i hi hiA hiB
  have c1 : ¬ (Tch (ball z ρ) n i ∨ Tch (S₁ (k₁.meas.mk F₁ h)) n i) := fun hc => hiA (Finset.mem_filter.2 ⟨hi, hc⟩)
  have c2 : ¬ (¬ Tch (ball z ρ) n i ∧ Tch (S₂ (k₂.meas.mk F₂ h)) n i) := fun hc => hiB (Finset.mem_filter.2 ⟨hi, hc⟩)
  have c3 := not_or.1 c1
  refine a5 i ?_ ?_
  · rw [a3]; exact not_not.1 c3.2
  · rw [a4]; exact not_not.1 fun hc => c2 ⟨c3.1, hc⟩

/-- **The mean on a test, up to a small error in probability.** -/
theorem read_near {m : ℂ → ℝ} (hfd : GFF P id m) {z : ℂ} (k₁ : Kern P F₁ S₁ T₁) (k₂ : Kern P F₂ S₂ T₂)
    (k : Kern P (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M)
    (hz : ∀ᵐ h ∂P, H ∩ S₁ (F₁ h) ∩ S₂ (F₂ h) ⊆ {z})
    (hΩ : ∃ Ω₀ : Set HField, (∀ᵐ h ∂P, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, H \ S₁ (F₁ h) = H \ S₁ (F₁ h') →
      H \ S₂ (F₂ h) = H \ S₂ (F₂ h') → T₁ h = T₁ h' → T₂ h = T₂ h' →
      ∀ φ : HTest, tsupport φ ⊆ H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) → M h φ = M h' φ)
    (φ : HTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : HField → ℝ, Measurable[readSigma P F₁ ⊔ readSigma P F₂] N ∧ P {h | ε < |M h φ - N h|} ≤ ENNReal.ofReal ε := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hle₁ := N30_2Ker.readSigma_le (P := P) F₁
  have hle₂ := N30_2Ker.readSigma_le (P := P) F₂
  have hr₁ : readSigma P F₁ ≤ readSigma P fun h => ((F₁ h, F₂ h), M h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have hr₂ : readSigma P F₂ ≤ readSigma P fun h => ((F₁ h, F₂ h), M h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  set c : ℝ := ε ^ 2 / 8 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨ρ, hev₀⟩ := groups_small k₁ k₂ hz φ hc0
  -- the groups
  let A : ℕ → HField → Finset (ℤ × ℤ) := fun n h => grpA φ z ρ n (S₁ (k₁.meas.mk F₁ h))
  let B : ℕ → HField → Finset (ℤ × ℤ) := fun n h => grpB φ z ρ n (S₂ (k₂.meas.mk F₂ h))
  have hA : ∀ n Q, MeasurableSet[readSigma P F₁] {h | A n h = Q} := fun n Q => k₁.meas_grpA φ z ρ n Q
  have hB : ∀ n Q, MeasurableSet[readSigma P F₂] {h | B n h = Q} := fun n Q => k₂.meas_grpB φ z ρ n Q
  let D₁ : ℕ → Set HField := fun n => {h | greenCov (points (k₁.dom h)) (par φ n (A n h)) (par φ n (A n h)) ≤ c ^ 2}
  let D₂ : ℕ → Set HField := fun n => {h | greenCov (points (k₂.dom h)) (par φ n (B n h)) (par φ n (B n h)) ≤ c ^ 2}
  have hD₁ : ∀ n, MeasurableSet[readSigma P F₁] (D₁ n) := fun n => k₁.meas_small φ n (hA n) _
  have hD₂ : ∀ n, MeasurableSet[readSigma P F₂] (D₂ n) := fun n => k₂.meas_small φ n (hB n) _
  let D₃ : ℕ → Set HField := fun n => {h | Disjoint (A n h) (B n h)}
  have hD₃ : ∀ n, MeasurableSet (D₃ n) := fun n =>
    meas_cases (A := A n) (fun Q => hle₁ _ (hA n Q)) (p := fun Q h => Disjoint Q (B n h)) fun Q =>
      meas_cases (A := B n) (fun Q' => hle₂ _ (hB n Q')) (p := fun Q' _ => Disjoint Q Q') fun Q' => MeasurableSet.const _
  have hev : ∀ᵐ h ∂P, ∀ᶠ n in atTop, h ∈ D₁ n ∩ D₂ n ∩ D₃ n := hev₀
  obtain ⟨n, hn⟩ := exists_high (D := fun n => D₁ n ∩ D₂ n ∩ D₃ n) (fun n => ((hle₁ _ (hD₁ n)).inter (hle₂ _ (hD₂ n))).inter (hD₃ n)) hev
    (half_pos hε)
  -- the two errors
  have e₁ := near_sum k₁ k hfd hr₁ φ n (A := A n) (fun h => Finset.filter_subset _ _) (hA n) hc0 (half_pos hε) (hD₁ n) (by
    filter_upwards [k₁.points_dom] with h a1 hh
    rw [← a1]; exact hh)
  have e₂ := near_sum k₂ k hfd hr₂ φ n (A := B n) (fun h => Finset.filter_subset _ _) (hB n) hc0 (half_pos hε) (hD₂ n) (by
    filter_upwards [k₂.points_dom] with h a1 hh
    rw [← a1]; exact hh)
  obtain ⟨f, hf, hoff⟩ := approx_off k₁ k₂ k hΩ φ z ρ n
  obtain ⟨N, hN, key⟩ := approx_groups k₁ k₂ M φ n (hA n) (hB n) (fun h => Finset.filter_subset _ _) (fun h => Finset.filter_subset _ _) hf hoff
  refine ⟨N, hN, ?_⟩
  have hq : c / (ε / 2) = ε / 4 := by rw [hc]; field_simp; ring
  rw [hq] at e₁ e₂
  exact small_error (D := D₁ n ∩ D₂ n ∩ D₃ n) (fun h hh => ⟨hh.1.1, hh.1.2⟩) hn (key.mono fun h hh hd => hh hd.2) e₁ e₂

/-- A map into the fields is known if its values on tests are known. -/
theorem known_of_tests {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : Ω → HField}
    (h : ∀ φ : HTest, ∃ N : Ω → ℝ, Measurable[G] N ∧ (fun x => M x φ) =ᵐ[P] N) {B : Set HField} (hB : MeasurableSet B) :
    Known P G (M ⁻¹' B) := by
  have h1 : Measurable[eventuallyMeasurableSpace G (ae P)] M := by
    refine (@N25_2.measurable_fld_iff _ _ (eventuallyMeasurableSpace G (ae P)) _).2 fun φ => ?_
    obtain ⟨N, hN, he⟩ := h φ
    exact Measurable.eventuallyMeasurable_of_eventuallyEq hN he
  obtain ⟨C, hC, h2⟩ := h1 hB
  exact ⟨C, hC, h2.mono fun x hx => iff_of_eq hx⟩

/-- **`FillStep`.** -/
theorem fillStep : FillStep := by
  intro P m z Y₁ Y₂ _ _ F₁ F₂ S₁ S₂ T₁ T₂ M _ hfd k₁ k₂ k hz hΩ B hB
  have hP : IsProbabilityMeasure P := hfd.1
  have hr₁ : readSigma P F₁ ≤ readSigma P fun h => (F₁ h, F₂ h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.1) measurable_fst (ae_of_all _ fun _ => rfl)
  have hr₂ : readSigma P F₂ ≤ readSigma P fun h => (F₁ h, F₂ h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.2) measurable_snd (ae_of_all _ fun _ => rfl)
  refine known_of_tests (fun φ => ?_) hB
  obtain ⟨N, hN, he⟩ := limit_known (P := P) (G := readSigma P F₁ ⊔ readSigma P F₂) (f := fun h => M h φ)
    fun ε hε => read_near hfd k₁ k₂ k hz hΩ φ hε
  exact ⟨N, hN.mono (sup_le hr₁ hr₂) le_rfl, he⟩

end IGBlueprint.Lib.N43_5Fin
