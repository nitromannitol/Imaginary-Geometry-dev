import IGBlueprint.Lib.N30_5FinMixDefs
import IGBlueprint.Lib.N30_4FinJoiClosed

/-!
# Node 30.5, `Rep`: a request which is decided on an event

`exists_atoms`: a time which on an event is compared with the rational times by measurable events has countably many atoms
on it. `glue_cases`: functions of a record for countably many cases, which are read from it, give one function.
`exists_cut`: a time which on an event `E` is decided by the present, and which comes there before the exit from a window,
is on `E` the time of a compact geometric request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd
  IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5FinHel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The atoms of a time on an event** are countable, also if the event is not measurable. -/
theorem exists_atoms [IsFiniteMeasure P] {A : ℚ → Set Ω} (hA : ∀ q, NullMeasurableSet (A q) P) {E : Set Ω} {τ : Ω → ℝ}
    (h : ∀ q : ℚ, ∀ᵐ x ∂P, x ∈ E → (τ x ≤ q ↔ x ∈ A q)) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ t ∉ C, ∀ᵐ x ∂P, x ∈ E → τ x ≠ t := by
  let T : Ω → EReal := fun x => ⨅ q : ℚ, ⨅ _ : x ∈ A q, ((q : ℝ) : EReal)
  have hT : NullMeasurable T P := by
    refine measurable_of_Iio (α := EReal) (δ := NullMeasurableSpace Ω P) fun c => ?_
    have e : T ⁻¹' Iio c = ⋃ q : {q : ℚ // ((q : ℝ) : EReal) < c}, A q := by
      ext x
      simp only [T, mem_preimage, mem_Iio, iInf_lt_iff, exists_prop, mem_iUnion]
      exact ⟨fun ⟨q, h1, h2⟩ => ⟨⟨q, h2⟩, h1⟩, fun ⟨q, h1⟩ => ⟨q.1, h1, q.2⟩⟩
    show NullMeasurableSet (T ⁻¹' Iio c) P
    rw [e]
    exact NullMeasurableSet.iUnion fun q => hA q
  have hTE : ∀ᵐ x ∂P, x ∈ E → T x = τ x := by
    filter_upwards [ae_all_iff.2 h] with x h1 hx
    refine le_antisymm (ereal_le_of_rat fun q hq => ?_) ?_
    · exact (iInf_le _ q).trans (iInf_le _ ((h1 q hx).1 (EReal.coe_lt_coe_iff.1 hq).le))
    · exact le_iInf fun q => le_iInf fun hq => EReal.coe_le_coe_iff.2 ((h1 q hx).2 hq)
  have hc := Measure.countable_meas_level_set_pos₀ hT
  refine ⟨(fun t : ℝ => (t : EReal)) ⁻¹' {c | 0 < P {x | T x = c}},
    hc.preimage EReal.coe_injective, fun t ht => ?_⟩
  have h0 : P {x | T x = (t : EReal)} = 0 := not_not.1 fun h2 => ht (pos_iff_ne_zero.2 h2)
  filter_upwards [hTE, measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2 hx h3
  exact h2 ((h1 hx).trans (by rw [h3]))

/-- **One function from the functions for countably many cases.** -/
theorem glue_cases {ι X Y : Type} [Countable ι] [Nonempty ι] [MeasurableSpace X] [MeasurableSpace Y] {Z : Ω → X}
    {R : Ω → Y} {E : Set Ω} {D : ι → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hE : ∀ᵐ x ∂P, x ∈ E → ∃ i, Z x ∈ D i)
    (h : ∀ i, ∃ F : X → Y, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E ∩ Z ⁻¹' D i → F (Z x) = R x) :
    ∃ F : X → Y, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E → F (Z x) = R x := by
  choose F hF hFe using h
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let p : ℕ → X → Prop := fun k L => L ∈ D (e k) ∨ L ∉ ⋃ i, D i
  have hp : ∀ L, ∃ k, p k L := fun L => by
    by_cases hL : L ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hL
      obtain ⟨k, rfl⟩ := he i
      exact ⟨k, Or.inl hi⟩
    · exact ⟨0, Or.inr hL⟩
  refine ⟨fun L => F (e (Nat.find (hp L))) L, Measurable.find (p := p) (fun k => hF (e k))
    (fun k => (hD (e k)).union (MeasurableSet.iUnion hD).compl) hp, ?_⟩
  filter_upwards [hE, ae_all_iff.2 hFe] with x h1 h2 hx
  have h3 := Nat.find_spec (hp (Z x))
  exact h2 _ ⟨hx, h3.resolve_right fun h4 => h4 (mem_iUnion.2 (h1 hx))⟩

variable {n m : ℕ} {d : Survey n} {r : SurveyRun d m Ω}

/-- The exhausting windows are exit windows. -/
theorem exit_Wx (hs : d.samples P r.h r.γ) (k : ℕ) (i : Fin n) :
    exitWindow (Wx d.b.U d.z k i) (around d.b.U (d.z i)) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x, hx⟩ := (N30_2FinG.ae_rays hs).2.exists
  exact ((hx i).ex.1 k).1

/-- **A time which is decided on an event** and which comes there before the exit from the window number `N`: on the event it
is the time of a compact geometric request. -/
theorem exists_cut [NeZero n] (hr : Geo P r) (l : Fin n) (N : ℕ) (E : Set Ω) (τ : Ω → ℝ) (B : ℝ → Set Ω)
    (hB : ∀ t, Rd P (snocRun r (fun _ => l) fun _ => .cut t).Z (B t))
    (hE : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E → (x ∈ B t ↔ τ x ≤ t))
    (hN : ∀ᵐ x ∂P, x ∈ E → τ x < ex d.b.U d.z (Wx d.b.U d.z) (r.γ x) l N) :
    ∃ c : Ω → RayCut, Kn P r (fun _ => l) c ∧ ∀ᵐ x ∂P, x ∈ E → c x = .cut (τ x) := by
  have hP : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  have hrg := (N30_2FinG.ae_rays hr.1).2
  have hZ : AEMeasurable r.Z P := aemeasurable_record_geometric hr.2.1
  have hX : ∀ t : ℝ, AEMeasurable (snocRun r (fun _ => l) fun _ => .cut t).Z P := fun t =>
    aem_rec hr.1 hZ aemeasurable_const aemeasurable_const
  obtain ⟨T, h1, h2, h3⟩ := exists_stop (Z := fun t => (snocRun r (fun _ => l) fun _ => .cut t).Z) hX
    (fun a b hab A h => rec_mono hrg hab h) E (fun x => (τ x : EReal)) B hB
    (fun t => (hE t).mono fun x hx h => (hx h).trans EReal.coe_le_coe_iff.symm)
    (ae_of_all _ fun x _ => EReal.bot_lt_coe _)
  let ζ : Ω → ℝ := fun x => ex d.b.U d.z (Wx d.b.U d.z) (r.γ x) l N
  let σ : Ω → ℝ := fun x => (min (T x) (ζ x : EReal)).toReal
  have hσ : ∀ᵐ x ∂P, (σ x : EReal) = min (T x) (ζ x) := h3.mono fun x hx =>
    EReal.coe_toReal ((min_le_right _ _).trans_lt (EReal.coe_lt_top _)).ne (lt_min hx (EReal.bot_lt_coe _)).ne'
  refine ⟨fun x => .cut (σ x), ⟨⟨hZ, fun _ => l, measurable_const, ae_of_all _ fun _ => rfl⟩,
    (Rd.const False).congr (ae_of_all _ fun x => by simp), fun t => ?_, ae_of_all _ fun x => by simp, ?_⟩, ?_⟩
  · refine (rd_union (h1 t) (rd_exit hrg (exit_Wx hr.1) N t)).congr (hσ.mono fun x hx => ?_)
    show (T x ≤ t ∨ ζ x ≤ t) ↔ (RayCut.cut (σ x) = .seed ∨ σ x ≤ t)
    rw [or_iff_right (a := RayCut.cut (σ x) = .seed) (by simp), ← EReal.coe_le_coe_iff (x := σ x), hx, min_le_iff,
      EReal.coe_le_coe_iff]
  · filter_upwards [hrg, hσ] with x h4 h5
    refine live_mono (live_xt (h4 l) (exit_Wx hr.1 N l)) (EReal.coe_le_coe_iff.1 ?_)
    rw [h5]
    exact min_le_right _ _
  · filter_upwards [hσ, h2, hN] with x h4 h5 h6 hx
    refine congrArg RayCut.cut (EReal.coe_eq_coe_iff.1 ?_)
    rw [h4, h5 hx]
    exact min_eq_left (EReal.coe_le_coe_iff.2 (h6 hx).le)

end IGBlueprint.Lib.N30_5FinMix
