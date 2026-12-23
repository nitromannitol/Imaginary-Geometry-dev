import IGBlueprint.Lib.N43_5FinCel
import IGBlueprint.Lib.N26_1FinTiltB

/-!
# Node 43.5, `FillStep`: reading off the removed sets

`off_known`: if the mean off both removed sets is a function of the two open sets and the two means (as a function on a set of full
measure), then it is measurable for the two records. All spaces are standard Borel, so a Borel function which is constant on the
fibres of a Borel map is a Borel function of this map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

/-- **A Borel function which is constant on the fibres of a Borel map.** -/
theorem factor {X Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] {R : X → Z}
    (hR : Measurable R) {Q : Set X} (hQ : MeasurableSet Q) {g : X → ℝ} (hg : Measurable g)
    (hc : ∀ x ∈ Q, ∀ y ∈ Q, R x = R y → g x = g y) {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ C : Set Z, MeasurableSet C ∧ ∀ x ∈ Q, g x ∈ B ↔ R x ∈ C := by
  have : StandardBorelSpace Q := hQ.standardBorel
  set R' : Q → Z := fun x => R x
  have hR' : Measurable R' := hR.comp measurable_subtype_coe
  set A : Set Q := {x | g x ∈ B}
  have hA : MeasurableSet A := (hg.comp measurable_subtype_coe) hB
  have e : R' ⁻¹' (R' '' A) = A := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y, hy, he⟩
    show g x ∈ B
    rw [← hc y y.2 x x.2 he]
    exact hy
  have h1 := (hR'.measurableSet_preimage_iff_preimage_val (s := R' '' A)).1 (by rw [e]; exact hA)
  obtain ⟨C, hC, h2⟩ := h1
  refine ⟨C, hC, fun x hx => ?_⟩
  have h3 : (⟨R' ⟨x, hx⟩, ⟨_, rfl⟩⟩ : range R') ∈ Subtype.val ⁻¹' C ↔ (⟨R' ⟨x, hx⟩, ⟨_, rfl⟩⟩ : range R') ∈ Subtype.val ⁻¹' (R' '' A) := by
    rw [h2]
  have h4 : (⟨x, hx⟩ : Q) ∈ R' ⁻¹' (R' '' A) ↔ (⟨x, hx⟩ : Q) ∈ A := by rw [e]
  exact h4.symm.trans h3.symm

/-! ### The code of a relatively closed set -/

/-- The rational disks in the half-plane which a set misses. -/
def code (S : Set ℂ) (n : ℕ) : Prop := Disjoint S (H ∩ ball (ratDiscCenter n) (ratDiscRadius n))

theorem isOpen_dn (n : ℕ) : IsOpen (H ∩ ball (ratDiscCenter n) (ratDiscRadius n)) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem code_sub {S S' : Set ℂ} (hS : IsOpen (H \ S)) (h : code S = code S') : H \ S ⊆ H \ S' := by
  intro x hx
  obtain ⟨n, h1, h2⟩ := exists_ratDisc hS hx
  have h3 : code S n := disjoint_left.2 fun y hy hy' => (h2 (ball_subset_closedBall hy'.2)).2 hy
  rw [h] at h3
  exact ⟨hx.1, fun h4 => disjoint_left.1 h3 h4 ⟨hx.1, h1⟩⟩

theorem code_inj {S S' : Set ℂ} (hS : IsOpen (H \ S)) (hS' : IsOpen (H \ S')) (h : code S = code S') : H \ S = H \ S' :=
  Subset.antisymm (code_sub hS h) (code_sub hS' h.symm)

theorem disjoint_iff_sub {S O : Set ℂ} (hO : O ⊆ H) : Disjoint S O ↔ O ⊆ H \ S :=
  ⟨fun h _ hx => ⟨hO hx, fun h' => disjoint_left.1 h h' hx⟩, fun h => disjoint_left.2 fun _ hx hx' => (h hx').2 hx⟩

variable {P : Measure HField} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : HField → Y₁} {F₂ : HField → Y₂}
  {S₁ : Y₁ → Set ℂ} {S₂ : Y₂ → Set ℂ} {T₁ T₂ M : HField → HField}

/-- The event that the removed set misses an open set, for the measurable version of the record. -/
theorem Kern.miss (k : Kern P F₁ S₁ T₁) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) :
    MeasurableSet[readSigma P F₁] {h | Disjoint (S₁ (k.meas.mk F₁ h)) O} :=
  N30_2Ker.measurable_mk_readSigma k.meas (k.sets O hO hOH)

/-- A version of the mean which is measurable for the record. -/
theorem Kern.version (k : Kern P F₁ S₁ T₁) : ∃ T : HField → HField, Measurable[readSigma P F₁] T ∧ T₁ =ᵐ[P] T :=
  N26_1Fin.exists_mean_version k.green

/-- **The mean off both removed sets is read from the two records.** -/
theorem off_known [IsProbabilityMeasure P] (k₁ : Kern P F₁ S₁ T₁) (k₂ : Kern P F₂ S₂ T₂) (hM : AEMeasurable M P)
    (hΩ : ∃ Ω₀ : Set HField, (∀ᵐ h ∂P, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, H \ S₁ (F₁ h) = H \ S₁ (F₁ h') →
      H \ S₂ (F₂ h) = H \ S₂ (F₂ h') → T₁ h = T₁ h' → T₂ h = T₂ h' →
      ∀ φ : HTest, tsupport φ ⊆ H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) → M h φ = M h' φ)
    (ψ : HTest) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) (hψ : tsupport ψ ⊆ O) :
    ∃ f : HField → ℝ, Measurable[readSigma P F₁ ⊔ readSigma P F₂] f ∧
      ∀ᵐ h ∂P, Disjoint (S₁ (F₁ h)) O → Disjoint (S₂ (F₂ h)) O → M h ψ = f h := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨Ω₀, hΩ0, hΩ⟩ := hΩ
  obtain ⟨T₁', m₁, e₁⟩ := k₁.version
  obtain ⟨T₂', m₂, e₂⟩ := k₂.version
  have hle₁ := N30_2Ker.readSigma_le (P := P) F₁
  have hle₂ := N30_2Ker.readSigma_le (P := P) F₂
  -- the data
  let R : HField → (ℕ → Prop) × (ℕ → Prop) × HField × HField := fun h =>
    (code (S₁ (k₁.meas.mk F₁ h)), code (S₂ (k₂.meas.mk F₂ h)), T₁' h, T₂' h)
  have hRG : Measurable[readSigma P F₁ ⊔ readSigma P F₂] R := by
    have c1 : Measurable[readSigma P F₁ ⊔ readSigma P F₂] fun h => code (S₁ (k₁.meas.mk F₁ h)) :=
      @Measurable.of_eval _ _ _ (readSigma P F₁ ⊔ readSigma P F₂) _ _ fun n =>
        (@measurableSet_setOfPred _ (readSigma P F₁ ⊔ readSigma P F₂) _).1 ((le_sup_left : readSigma P F₁ ≤ _) _ (k₁.miss (isOpen_dn n) inter_subset_left))
    have c2 : Measurable[readSigma P F₁ ⊔ readSigma P F₂] fun h => code (S₂ (k₂.meas.mk F₂ h)) :=
      @Measurable.of_eval _ _ _ (readSigma P F₁ ⊔ readSigma P F₂) _ _ fun n =>
        (@measurableSet_setOfPred _ (readSigma P F₁ ⊔ readSigma P F₂) _).1 ((le_sup_right : readSigma P F₂ ≤ _) _ (k₂.miss (isOpen_dn n) inter_subset_left))
    exact c1.prodMk (c2.prodMk ((m₁.mono le_sup_left le_rfl).prodMk (m₂.mono le_sup_right le_rfl)))
  have hR : Measurable R := hRG.mono (sup_le hle₁ hle₂) le_rfl
  -- the function
  let g : HField → ℝ := fun h => if Disjoint (S₁ (k₁.meas.mk F₁ h)) O ∧ Disjoint (S₂ (k₂.meas.mk F₂ h)) O then hM.mk M h ψ else 0
  have hg : Measurable g := Measurable.ite ((hle₁ _ (k₁.miss hO hOH)).inter (hle₂ _ (k₂.miss hO hOH)))
    ((N30_2Ker.measurable_eval_fld ψ).comp hM.measurable_mk) measurable_const
  -- the good set
  have hgood : ∀ᵐ h ∂P, h ∈ Ω₀ ∧ F₁ h = k₁.meas.mk F₁ h ∧ F₂ h = k₂.meas.mk F₂ h ∧ T₁ h = T₁' h ∧ T₂ h = T₂' h ∧ M h = hM.mk M h ∧
      IsOpen (H \ S₁ (F₁ h)) ∧ IsOpen (H \ S₂ (F₂ h)) := by
    filter_upwards [hΩ0, k₁.meas.ae_eq_mk, k₂.meas.ae_eq_mk, e₁, e₂, hM.ae_eq_mk, k₁.isOpen, k₂.isOpen] with h a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hQ : ∀ h ∈ Nᶜ, _ := fun h hh => not_not.1 fun hcon => hh (hN1 hcon)
  have hfac := fun B (hB : MeasurableSet B) => factor hR hN2.compl hg (B := B) (fun h hh h' hh' he => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hQ h hh
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hQ h' hh'
    have c1 : code (S₁ (F₁ h)) = code (S₁ (F₁ h')) := by rw [a2, b2]; exact congrArg Prod.fst he
    have c2 : code (S₂ (F₂ h)) = code (S₂ (F₂ h')) := by rw [a3, b3]; exact congrArg (fun p => p.2.1) he
    have c3 : T₁ h = T₁ h' := by rw [a4, b4]; exact congrArg (fun p => p.2.2.1) he
    have c4 : T₂ h = T₂ h' := by rw [a5, b5]; exact congrArg (fun p => p.2.2.2) he
    have d1 := code_inj a7 b7 c1
    have d2 := code_inj a8 b8 c2
    have i1 : Disjoint (S₁ (F₁ h)) O ↔ Disjoint (S₁ (F₁ h')) O := by rw [disjoint_iff_sub hOH, disjoint_iff_sub hOH, d1]
    have i2 : Disjoint (S₂ (F₂ h)) O ↔ Disjoint (S₂ (F₂ h')) O := by rw [disjoint_iff_sub hOH, disjoint_iff_sub hOH, d2]
    show (if _ then _ else _) = (if _ then _ else _)
    rw [← a2, ← a3, ← b2, ← b3, ← a6, ← b6, i1, i2]
    by_cases hc : Disjoint (S₁ (F₁ h')) O ∧ Disjoint (S₂ (F₂ h')) O
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine hΩ h a1 h' b1 d1 d2 c3 c4 ψ fun x hx => ?_
      have hx' := hψ hx
      exact ⟨hOH hx', fun h3 => h3.elim (fun h4 => disjoint_left.1 (i1.2 hc.1) h4 hx') fun h4 => disjoint_left.1 (i2.2 hc.2) h4 hx'⟩
    · rw [ite_eq_right hc, ite_eq_right hc]) hB
  obtain ⟨q, hq, hgq⟩ := N22_1Fin.known_factor (P := P) (F := R) (M := g) fun B hB => by
    obtain ⟨C, hC, h1⟩ := hfac B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN3] with h hh using h1 h hh
  refine ⟨fun h => q (R h), hq.comp hRG, ?_⟩
  filter_upwards [hgq, hgood] with h h1 ⟨_, a2, a3, _, _, a6, _, _⟩ d1 d2
  rw [← h1]
  show _ = if _ then _ else _
  rw [← a2, ← a3, ite_eq_left ⟨d1, d2⟩, ← a6]

/-- An upper limit of measurable functions. -/
theorem meas_limsup {Ω : Type} {G : MeasurableSpace Ω} {N : ℕ → Ω → ℝ} (hN : ∀ j, Measurable (N j)) :
    Measurable fun x => limsup (fun j => N j x) atTop := Measurable.limsup hN

/-- **Limits in measure of readable functions are readable.** -/
theorem limit_known {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : Ω → ℝ, Measurable[G] N ∧ P {x | ε < |f x - N x|} ≤ ENNReal.ofReal ε) :
    ∃ N : Ω → ℝ, Measurable[G] N ∧ f =ᵐ[P] N := by
  have hε : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  choose N hN hP using fun j : ℕ => h ((1 / 2) ^ j) (hε j)
  refine ⟨fun x => limsup (fun j => N j x) atTop, meas_limsup hN, ?_⟩
  have hs : ∑' j : ℕ, P {x | (1 / 2 : ℝ) ^ j < |f x - N j x|} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hP)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hε j).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with x hx
  have h1 : Tendsto (fun j => N j x) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hx.mono fun j hj => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [Real.dist_eq, abs_sub_comm]
    exact not_lt.1 hj
  exact h1.limsup_eq.symm

end IGBlueprint.Lib.N43_5Fin
