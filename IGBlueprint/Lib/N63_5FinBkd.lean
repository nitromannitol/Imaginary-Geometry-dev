import IGBlueprint.Lib.N63_5FinMsr

/-!
# Node 63.5: the set of the paths with banks is null measurable

`relC_analytic`: the relation is analytic. `Bkd`: the paths which end at the target and have banks. `bkd_null`: the set is measurable for the completion of each finite law.
`ae_prod_null`: a property of a pair which holds for each fixed first part holds for the product law, if it is null measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Wrb Ot rgs mem_rgs RelB meas_not meas_co closed_ex open_ex open_O1 cont_x cont_P cPt repW meas_repW rel_analytic trace_rep finite_side)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

theorem m_injF : MeasurableSet {w : Wrb | ∀ z z' : Sph, z ∉ Ot (range w.1) → z' ∉ Ot (range w.1) → z ∉ rgs w.2 → z' ∉ rgs w.2 → Fc z = Fc z' → z = z'} := by
  refine meas_not (meas_co (C := {p : Wrb × (Sph × Sph) | (p.2.1 ∉ Ot (range p.1.1) ∧ p.2.2 ∉ Ot (range p.1.1)) ∧ (p.2.1 = pt 0 ∨ p.2.2 = pt 0 ∨ Fc p.2.1 = Fc p.2.2)})
    (O := {p | (p.2.1 ∉ rgs p.1.2 ∧ p.2.2 ∉ rgs p.1.2) ∧ (p.2.1 ≠ pt 0 ∧ p.2.2 ≠ pt 0) ∧ p.2.1 ≠ p.2.2}) ?_ ?_) fun w => ?_
  · exact ((closed_in.preimage (f := fun p : Wrb × (Sph × Sph) => (p.1, p.2.1)) (by fun_prop)).inter
      (closed_in.preimage (f := fun p : Wrb × (Sph × Sph) => (p.1, p.2.2)) (by fun_prop))).inter (closed_K.preimage continuous_snd)
  · exact ((open_off.preimage (f := fun p : Wrb × (Sph × Sph) => (p.1, p.2.1)) (by fun_prop)).inter
      (open_off.preimage (f := fun p : Wrb × (Sph × Sph) => (p.1, p.2.2)) (by fun_prop))).inter
      (((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))).inter (isOpen_ne_fun (by fun_prop) (by fun_prop)))
  · refine ⟨fun h ⟨p, ⟨⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, c3⟩ => c3 (h _ _ a1 a2 b1 b2 ((a3.resolve_left c1).resolve_left c2)), fun h z z' a1 a2 b1 b2 e => ?_⟩
    by_contra hne
    by_cases c1 : z = pt 0
    · exact hne (c1.trans (fc_zero.1 (e ▸ fc_zero.2 c1)).symm)
    by_cases c2 : z' = pt 0
    · exact c1 (fc_zero.1 (e.trans (fc_zero.2 c2)))
    exact h ⟨(z, z'), ⟨⟨a1, a2⟩, .inr (.inr e)⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, hne⟩

theorem m_offF (s : Side) : MeasurableSet {w : Wrb | ∀ (z : Sph) (t : I), z ∉ Ot (range w.1) → z ∉ rgs w.2 → Fc z ≠ Fc (w.2 s t)} := by
  have c1 : Continuous fun p : Wrb × (Sph × I) => (p.2.1, p.1.2 s p.2.2) := (continuous_fst.comp continuous_snd).prodMk (cp s (by fun_prop))
  refine meas_not (meas_co (C := {p : Wrb × (Sph × I) | p.2.1 ∉ Ot (range p.1.1) ∧ (p.2.1 = pt 0 ∨ p.1.2 s p.2.2 = pt 0 ∨ Fc p.2.1 = Fc (p.1.2 s p.2.2))})
    (O := {p | p.2.1 ∉ rgs p.1.2 ∧ p.2.1 ≠ pt 0 ∧ p.1.2 s p.2.2 ≠ pt 0}) ?_ ?_) fun w => ?_
  · exact (closed_in.preimage (f := fun p : Wrb × (Sph × I) => (p.1, p.2.1)) (by fun_prop)).inter (closed_K.preimage c1)
  · exact (open_off.preimage (f := fun p : Wrb × (Sph × I) => (p.1, p.2.1)) (by fun_prop)).inter
      ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_ne.preimage (cp s (by fun_prop))))
  · refine ⟨fun h ⟨p, ⟨a1, a3⟩, b1, c1, c2⟩ => h _ _ a1 b1 ((a3.resolve_left c1).resolve_left c2), fun h z t a1 b1 e => ?_⟩
    have hr := mem_rgs w.2 s t
    by_cases c1 : z = pt 0
    · have h2 : w.2 s t = pt 0 := fc_zero.1 (e ▸ fc_zero.2 c1)
      rw [h2, ← c1] at hr; exact b1 hr
    by_cases c2 : w.2 s t = pt 0
    · exact c1 (fc_zero.1 (e.trans (fc_zero.2 c2)))
    exact h ⟨(z, t), ⟨a1, .inr (.inr e)⟩, b1, c1, c2⟩

theorem m_int (s : Side) (c : ℝ) : MeasurableSet {w : Wrb | ∀ t : I, 0 < t → (t : ℝ) ≤ c → w.2 s t ∈ half} := by
  refine meas_not (meas_co (C := {p : Wrb × I | (p.2 : ℝ) ≤ c ∧ p.1.2 s p.2 ∈ halfᶜ}) (O := {p | 0 < p.2})
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter (N1_1.isOpen_half.isClosed_compl.preimage (cont_P s))) (isOpen_lt continuous_const continuous_snd)) fun w =>
      ⟨fun h ⟨t, ⟨h1, h2⟩, h3⟩ => h2 (h t h3 h1), fun h t h3 h1 => by by_contra h2; exact h ⟨t, ⟨h1, h2⟩, h3⟩⟩

theorem m_acc (c : ℝ) : MeasurableSet {w : Wrb | ∃ t t' : I, (0 < t ∧ (t : ℝ) < c) ∧ w.2 .left t = w.2 .right t'} := by
  have h := meas_co (C := {p : Wrb × (I × I) | p.1.2 .left p.2.1 = p.1.2 .right p.2.2}) (O := {p | 0 < p.2.1 ∧ (p.2.1 : ℝ) < c})
    (isClosed_eq (cp _ (by fun_prop)) (cp _ (by fun_prop))) ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const))
  refine (congrArg MeasurableSet (Set.ext fun w => ?_)).mpr h
  exact ⟨fun ⟨t, t', a, b⟩ => ⟨(t, t'), b, a⟩, fun ⟨p, b, a⟩ => ⟨p.1, p.2, a, b⟩⟩

/-- **The conditions besides `RelB` are Borel.** -/
theorem meas_rest : ∃ E : Set Wrb, MeasurableSet E ∧ ∀ w, RelC w.1 w.2 ↔ RelB w.1 w.2 ∧ w ∈ E := by
  have e : ∀ (s : Side) (u v : I), MeasurableSet {w : Wrb | w.2 s u = w.1 v} := fun s u v =>
    (isClosed_eq (cPt s u) (cont_x.comp (g := fun p : Wrb × I => p.1.1 p.2) (f := fun w : Wrb => (w, v)) (by fun_prop))).measurableSet
  have e1 : MeasurableSet {w : Wrb | w.1 1 = pt 0} :=
    (isClosed_eq (cont_x.comp (g := fun p : Wrb × I => p.1.1 p.2) (f := fun w : Wrb => (w, 1)) (by fun_prop)) continuous_const).measurableSet
  have k1 := MeasurableSet.iInter fun s : Side => ((e s 0 1).inter (e s 1 0)).inter (((m_inj s).inter (m_sub s)).inter (((m_bk s).inter (m_clo s)).inter ((m_offF s).inter
    ((MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ : denseSeq I n < denseSeq I m => m_free s (denseSeq I n) (denseSeq I m)).inter
      (MeasurableSet.iUnion fun n : ℕ => m_int s (1 / ((n : ℝ) + 2)))))))
  have k2 := (e1.inter m_once).inter (m_injF.inter ((MeasurableSet.iInter fun n : ℕ => MeasurableSet.iUnion fun m : ℕ => m_con (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))).inter
    (MeasurableSet.iInter fun n : ℕ => m_acc (1 / ((n : ℝ) + 1)))))
  refine ⟨_, k1.inter k2, fun w => ?_⟩
  simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h.rel, fun s => ⟨⟨h.st s, h.fi s⟩, ⟨h.inj s, h.sub s⟩, ⟨h.bk s, h.clo s⟩, fun z t => h.offF z s t, h.free s, h.int s⟩, ⟨h.fin, h.once⟩, h.injF, h.con, h.acc⟩
  · rintro ⟨h0, h1, ⟨h2, h3⟩, h4, h5, h6⟩
    exact ⟨h0, fun s => (h1 s).1.1, fun s => (h1 s).1.2, h2, fun s => (h1 s).2.1.1, fun s => (h1 s).2.2.2.2.1, fun s => (h1 s).2.1.2, fun s => (h1 s).2.2.1.1, h3,
      fun s => (h1 s).2.2.1.2, h5, h4, fun z s t => (h1 s).2.2.2.1 z t, fun s => (h1 s).2.2.2.2.2, h6⟩

/-- The paths which have banks. -/
def Bkd : Set RawCurve := {x | ∃ Z : BankPair, RelC x (fun s => (Z s).rep)}

theorem bkd_analytic : AnalyticSet Bkd := by
  obtain ⟨E, hE, h⟩ := meas_rest
  have h1 : AnalyticSet {q : RawCurve × BankPair | RelC q.1 (fun s => (q.2 s).rep)} := by
    have h2 := N29_12Fin.analytic_inter (rel_analytic (φ := repW) meas_repW) (MeasurableSet.analyticSet (meas_repW hE))
    refine (congrArg AnalyticSet (Set.ext fun q => ?_)).mpr h2
    exact h (repW q)
  have h3 := h1.image_of_continuous continuous_fst
  refine (congrArg AnalyticSet (Set.ext fun x => ?_)).mpr h3
  exact ⟨fun ⟨Z, h⟩ => ⟨(x, Z), h, rfl⟩, fun ⟨q, h, e⟩ => ⟨q.2, e ▸ h⟩⟩

theorem bkd_null (μ : Measure RawCurve) [IsFiniteMeasure μ] : NullMeasurableSet Bkd μ :=
  QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet bkd_analytic μ

/-- **A null measurable property of a pair.** -/
theorem ae_prod_null {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {p : A × B → Prop}
    (h : NullMeasurableSet {x | p x} (μ.prod ν)) (h1 : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, p (a, b)) : ∀ᵐ x ∂μ.prod ν, p x := by
  obtain ⟨E, hE, e⟩ := h
  have h2 : ∀ᵐ x ∂μ.prod ν, (p x ↔ x ∈ E) := e.mono fun x hx => iff_of_eq hx
  have h3 := Measure.ae_ae_of_ae_prod h2
  have h4 : ∀ᵐ x ∂μ.prod ν, x ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae hE).2 ?_
    filter_upwards [h1, h3] with a a1 a2
    filter_upwards [a1, a2] with b b1 b2
    exact b2.1 b1
  filter_upwards [h2, h4] with x x1 x2
  exact x1.2 x2

end IGBlueprint.Lib.N63_5Fin
