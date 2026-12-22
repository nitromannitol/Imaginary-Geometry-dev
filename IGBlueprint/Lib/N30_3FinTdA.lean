import IGBlueprint.Lib.N30_3FinSplit
import IGBlueprint.Lib.N30_3FinAdv

/-!
# Node 30.3, `TiltDown`: events read from a record, and integrals of the weights

`Rd P Z A`: the event `A` is read from `Z`. For a prolonged run `r'` the integral of `S r'` over an
event read from its record is a sum of integrals of the weights `D (v j)` over the parts on which
`v j` is the first plate (`int_eq`). So two prolonged runs have the same integral over an event which
is read from both records and on which they have the same plates (`int_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinTd

open IGBlueprint IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB

/-! ### Events read from a record -/

section Rd

variable {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H'] {P : Measure Ω}
  {Z : Ω → H} {Z' : Ω → H'} {A B : Set Ω}

/-- The event is read from `Z`. -/
def Rd (P : Measure Ω) (Z : Ω → H) (A : Set Ω) : Prop :=
  ∃ C : Set H, MeasurableSet C ∧ ∀ᵐ x ∂P, x ∈ A ↔ Z x ∈ C

theorem Rd.pre {C : Set H} (hC : MeasurableSet C) : Rd P Z (Z ⁻¹' C) := ⟨C, hC, ae_of_all _ fun _ => Iff.rfl⟩

theorem Rd.congr (h : Rd P Z A) (hAB : ∀ᵐ x ∂P, x ∈ A ↔ x ∈ B) : Rd P Z B := by
  obtain ⟨C, hC, h1⟩ := h
  exact ⟨C, hC, by filter_upwards [h1, hAB] with x h2 h3; rw [← h3, h2]⟩

theorem Rd.compl (h : Rd P Z A) : Rd P Z Aᶜ := by
  obtain ⟨C, hC, h1⟩ := h
  exact ⟨Cᶜ, hC.compl, h1.mono fun x hx => not_congr hx⟩

theorem Rd.inter (h : Rd P Z A) (h' : Rd P Z B) : Rd P Z (A ∩ B) := by
  obtain ⟨C, hC, h1⟩ := h
  obtain ⟨C', hC', h2⟩ := h'
  exact ⟨C ∩ C', hC.inter hC', by filter_upwards [h1, h2] with x h3 h4 using and_congr h3 h4⟩

theorem Rd.iUnion {ι : Type} [Countable ι] {A : ι → Set Ω} (h : ∀ i, Rd P Z (A i)) : Rd P Z (⋃ i, A i) := by
  choose C hC h1 using h
  refine ⟨⋃ i, C i, MeasurableSet.iUnion hC, ?_⟩
  filter_upwards [ae_all_iff.2 h1] with x hx
  simp only [mem_iUnion]
  exact exists_congr hx

theorem Rd.const (p : Prop) : Rd P Z {_x | p} :=
  ⟨{_y | p}, MeasurableSet.const p, ae_of_all _ fun _ => Iff.rfl⟩

theorem Rd.comp {f : H' → H} (hf : Measurable f) (he : ∀ᵐ x ∂P, f (Z' x) = Z x) (h : Rd P Z A) :
    Rd P Z' A := by
  obtain ⟨C, hC, h1⟩ := h
  refine ⟨f ⁻¹' C, hf hC, ?_⟩
  filter_upwards [he, h1] with x h2 h3
  rw [mem_preimage, h2, h3]

theorem Rd.recovers (hr : Recovers P Z' Z) (h : Rd P Z A) : Rd P Z' A := by
  obtain ⟨-, f, hf, he⟩ := hr
  exact h.comp hf he

theorem Rd.null (hZ : AEMeasurable Z P) (h : Rd P Z A) : NullMeasurableSet A P := by
  obtain ⟨C, hC, h1⟩ := h
  exact (hZ.nullMeasurableSet_preimage hC).congr (h1.mono fun x hx => propext hx.symm)

theorem Rd.disjointed {A : ℕ → Set Ω} (h : ∀ i, Rd P Z (A i)) (i : ℕ) : Rd P Z (disjointed A i) := by
  rw [disjointed_eq_inter_compl]
  have h1 : (⋂ j < i, (A j)ᶜ) = (⋃ j : {j // j < i}, A j)ᶜ := by ext x; simp
  rw [h1]
  exact (h i).inter (Rd.iUnion fun j : {j // j < i} => h j).compl

omit [MeasurableSpace Ω] in
theorem mem_disjointed_iff {A : ℕ → Set Ω} {i : ℕ} {x : Ω} :
    x ∈ disjointed A i ↔ x ∈ A i ∧ ∀ j < i, x ∉ A j := by
  rw [disjointed_eq_inter_compl]; simp

end Rd

/-! ### Integrals of the weights -/

variable {n m m' m'' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω}

/-- The hypotheses on the weights, for a sequence of plates. -/
structure Wt (P : Measure Ω) (r : SurveyRun d m Ω) (v : ℕ → zsSub (d.b.U : Set ℂ)) (a : Charges m)
    (D : ℕ → Ω → ℝ≥0∞) (S : ∀ {m' : ℕ}, SurveyRun d m' Ω → Reports n → ℝ≥0∞) : Prop where
  smp : d.samples P r.h r.γ
  pos : ∀ᵐ x ∂P, x ∈ r.positive
  flat : ∀ j l, d.z l ∈ Flat (v j).1
  meas : ∀ {m' : ℕ} (r' : SurveyRun d m' Ω), Ext P r r' → Measurable (S r')
  hit : ∀ {m' : ℕ} (r' : SurveyRun d m' Ω), Ext P r r' → ∀ j, ∀ B : Set (Reports n), MeasurableSet B →
    ∫⁻ x in Hit r r' (v j).1 a ∩ r'.Z ⁻¹' B, S r' (r'.Z x) ∂P =
      ∫⁻ x in Hit r r' (v j).1 a ∩ r'.Z ⁻¹' B, D j x ∂P
  off : ∀ {m' : ℕ} (r' : SurveyRun d m' Ω), Ext P r r' →
    ∀ᵐ x ∂P, (∀ j, x ∉ Hit r r' (v j).1 a) → S r' (r'.Z x) = 0

variable {v : ℕ → zsSub (d.b.U : Set ℂ)} {a : Charges m} {D : ℕ → Ω → ℝ≥0∞}
  {S : ∀ {m' : ℕ}, SurveyRun d m' Ω → Reports n → ℝ≥0∞} {r' : SurveyRun d m' Ω} {r'' : SurveyRun d m'' Ω}
  {A : Set Ω}

theorem Ext.aemZ (h : Ext P r r') : AEMeasurable r'.Z P :=
  N30_2Rec.aemeasurable_record_geometric h.geo

theorem Wt.aem (H : Wt P r v a D S) (h : Ext P r r') : AEMeasurable (fun x => S r' (r'.Z x)) P :=
  (H.meas r' h).comp_aemeasurable (Ext.aemZ h)

/-- On an event on which `v j` is a plate, the weight may be used. -/
theorem Wt.on_hit (H : Wt P r v a D S) (h : Ext P r r') (hA : Rd P r'.Z A) (j : ℕ)
    (hj : ∀ᵐ x ∂P, x ∈ A → x ∈ Hit r r' (v j).1 a) :
    ∫⁻ x in A, S r' (r'.Z x) ∂P = ∫⁻ x in A, D j x ∂P := by
  obtain ⟨C, hC, h1⟩ := hA
  have h2 : A =ᵐ[P] (Hit r r' (v j).1 a ∩ r'.Z ⁻¹' C : Set Ω) := by
    filter_upwards [h1, hj] with x h3 h4
    exact propext ⟨fun h5 => ⟨h4 h5, h3.1 h5⟩, fun h5 => h3.2 h5.2⟩
  rw [setLIntegral_congr h2, setLIntegral_congr h2]
  exact H.hit r' h j C hC

/-- The integral as a sum over the first plate. -/
theorem Wt.int_eq (H : Wt P r v a D S) (h : Ext P r r') (hA : Rd P r'.Z A)
    (hH : ∀ j, Rd P r'.Z (Hit r r' (v j).1 a)) : ∫⁻ x in A, S r' (r'.Z x) ∂P =
      ∑' j, ∫⁻ x in A ∩ disjointed (fun j => Hit r r' (v j).1 a) j, D j x ∂P := by
  set K : ℕ → Set Ω := fun j => A ∩ disjointed (fun j => Hit r r' (v j).1 a) j with hK
  have hR : ∀ j, Rd P r'.Z (K j) := fun j => hA.inter (Rd.disjointed hH j)
  have hN : ∀ j, NullMeasurableSet (K j) P := fun j => (hR j).null (Ext.aemZ h)
  have h1 : ∀ j, ∫⁻ x in K j, D j x ∂P = ∫⁻ x in K j, S r' (r'.Z x) ∂P := fun j =>
    (H.on_hit h (hR j) j (ae_of_all _ fun x hx => (mem_disjointed_iff.1 hx.2).1)).symm
  have hd : Pairwise (Function.onFun (AEDisjoint P) K) := fun i j hij =>
    (((disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right).aedisjoint)
  rw [tsum_congr h1, ← lintegral_iUnion₀ hN hd]
  have hU : (⋃ j, K j) = A ∩ ⋃ j, Hit r r' (v j).1 a := by
    rw [hK, ← inter_iUnion, iUnion_disjointed]
  have hNU := NullMeasurableSet.iUnion hN
  rw [← lintegral_indicator₀ (hA.null (Ext.aemZ h)), ← lintegral_indicator₀ hNU]
  refine lintegral_congr_ae ?_
  filter_upwards [H.off r' h] with x hx
  by_cases h2 : x ∈ ⋃ j, K j
  · rw [indicator_of_mem h2, indicator_of_mem (hU ▸ h2 : x ∈ A ∩ _).1]
  · rw [indicator_of_notMem h2]
    by_cases h3 : x ∈ A
    · rw [indicator_of_mem h3]
      exact hx fun j hj => h2 (hU ▸ ⟨h3, mem_iUnion.2 ⟨j, hj⟩⟩)
    · rw [indicator_of_notMem h3]

/-- **The same integral** over an event read from both records, on which the plates are the same. -/
theorem Wt.int_same (H : Wt P r v a D S) (h' : Ext P r r') (h'' : Ext P r r'') (hA' : Rd P r'.Z A)
    (hA'' : Rd P r''.Z A) (hH' : ∀ j, Rd P r'.Z (Hit r r' (v j).1 a))
    (hH'' : ∀ j, Rd P r''.Z (Hit r r'' (v j).1 a))
    (hs : ∀ᵐ x ∂P, x ∈ A → ∀ j, (x ∈ Hit r r' (v j).1 a ↔ x ∈ Hit r r'' (v j).1 a)) :
    ∫⁻ x in A, S r' (r'.Z x) ∂P = ∫⁻ x in A, S r'' (r''.Z x) ∂P := by
  rw [H.int_eq h' hA' hH', H.int_eq h'' hA'' hH'']
  refine tsum_congr fun j => setLIntegral_congr ?_
  filter_upwards [hs] with x hx
  refine propext (and_congr_right fun h1 => ?_)
  have h2 := hx h1
  show x ∈ disjointed _ j ↔ x ∈ disjointed _ j
  rw [mem_disjointed_iff, mem_disjointed_iff, h2 j]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => not_congr (h2 i)

end IGBlueprint.Lib.N30_3FinTd
