import IGBlueprint.Lib.N30_2FinPairNear
import IGBlueprint.Lib.N30_2FinOne
import IGBlueprint.Lib.N30_2SplitConditional
import IGBlueprint.S26Reflection

/-!
# Node 30.2: almost every sample is good
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin

/-- The frozen statement of node 30.1. -/
def Input30_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (_hf : d.samples P h γ),
    ∀ᵐ x ∂P, ∀ (l : ℕ) (s : Schedule n l), d.cutsFit (γ x) s →
      (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z (γ x) s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc (γ x) ∘ s) V A

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A proper field with the law of the background. -/
theorem gff_mk [IsProbabilityMeasure P] {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hm : Harmonic (points U) m) {h : Ω → Fld U}
    (hh : HasLawOn P h (gffLaw U m)) : GFF P (hh.1.mk h) m := by
  have hml : LocallyIntegrableOn m (points U) :=
    (show ContinuousOn m (points U) from fun w hw => (hm w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn
      U.isOpen.measurableSet
  refine gff_map hml (N25_2.gff_gffLaw hU.2 hml) inferInstance hh.1.measurable_mk ?_
  rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2, Measure.map_id]

omit mΩ in
/-- **Logarithmic bounds in a proper window.** -/
theorem ae_log_proper {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {m : ℂ → ℝ} (hU : Greenian U) (hm : Harmonic (points U) m) {h M : Ω → Fld U} {A : Ω → Window} {K : Ω → Set ℂ}
    (hG : G ≤ mΩ) (hA : ∀ᵐ x ∂P, A x ≤ U) (hh : HasLawOn P h (gffLaw U m))
    (hs : letI := mΩ; SplitMean (.proper U m) P G h A M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, ∀ L ⊆ points U, IsCompact L → ∀ g r, bankChart (points U \ K x) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue (M x) ∘ g) r := by
  have hg := gff_mk hU hm hh
  have hs' : letI := mΩ; SplitMean (.proper U m) P G (hh.1.mk h) A M :=
    splitMean_congr (mΩ := mΩ) (G := G) hh.1.ae_eq_mk.symm hs
  have hC : ConditionalField G P (hh.1.mk h) M := ⟨hG, hs'.2.2.1, fun φ =>
    (N30_2SplitConditional.splitMean_eval_condExp (b := .proper U m) rfl hU.2 hG hA hg hs' φ).symm⟩
  filter_upwards [IGBlueprint.n26_2.1 G U P (hh.1.mk h) M K m hU hm hg hC hK] with x hx L hL hLc g r h1 h2
  exact (hx.1 L hL hLc).2 g r h1 h2

omit mΩ in
/-- **Logarithmic bounds.** -/
theorem ae_log {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hPM : PlaneMean) {b : Background} {p : Seed} (hf : b.fits p) {h M : Ω → Fld b.U} {A : Ω → Window} {K : Ω → Set ℂ}
    (hG : G ≤ mΩ) (hA : ∀ᵐ x ∂P, A x ≤ b.U ∧ LQGMetric.ZBAdmissible (A x)) (hh : HasLawOn P h b.law)
    (hs : letI := mΩ; SplitMean b P G h A M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points b.U ∧ HarmonicDist (M x) (points b.U \ K x)) :
    ∀ᵐ x ∂P, ∀ L ⊆ points b.U, IsCompact L → ∀ g r, bankChart (points b.U \ K x) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue (M x) ∘ g) r := by
  rcases bg_cases hf with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hh' : HasLawOn P h (gffLaw U m) := by
      have e : (Background.proper U m).law = gffLaw U m := by
        simp only [Background.law, Background.proper]
        exact ite_eq_right hU
      exact e ▸ hh
    exact ae_log_proper (mΩ := mΩ) (G := G) h1 h2 hG (hA.mono fun x hx => hx.1) hh' hs hK
  · have hr : 0 < p.r := by
      rcases hf.1 with h | h
      · exact absurd rfl h.2.1
      · exact h.2.2
    have e : ∀ x, points (⊤ : Window) \ K x = (K x)ᶜ := fun x => (compl_eq_univ_sdiff (K x)).symm
    filter_upwards [hPM G P p.r h M A K hr hG hh (hA.mono fun x hx => hx.2) hs
      (hK.mono fun x hx => ⟨hx.1, e x ▸ hx.2.2⟩) (fun _ => 0)] with x hx L _ hLc g r h1 h2
    exact hx.log L hLc g r (e x ▸ h1) h2

variable {n m : ℕ} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}

/-- The unseen set adds only seeds to the set of the positive requests. -/
theorem wall_sub_cut {γ : Fin n → Ray} {s : Schedule n m}
    (hK : IsCompact (⋃ j, (s j).seen d.b.U d.z γ)) :
    d.b.wall (Schedule.outside d.b.U d.z γ s) ⊆ cutSet d γ s ∪ range d.z := by
  show points d.b.U \ points _ ⊆ _
  rw [points_outside, hK.isClosed.closure_eq, Set.sdiff_sdiff_right_self]
  rintro w ⟨-, hw⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hw
  by_cases hs : (s j).atCut = .seed
  · refine Or.inr ⟨(s j).label, ?_⟩
    unfold Request.seen at hj
    rw [hs] at hj
    exact hj.symm
  · exact Or.inl (mem_iUnion.2 ⟨⟨j, hs⟩, hj⟩)

omit mΩ in
/-- **Almost every sample is good.** -/
theorem ae_fine {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hB : OneRequest d) (hE : ObservedThin d) (hD : SeedsRemovable) (h30 : Input30_1) (hPM : PlaneMean)
    (hs : d.samples P h γ) (hpos : ∀ᵐ x ∂P, Schedule.positive (s x)) (hfull : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hfit : ∀ᵐ x ∂P, d.cutsFit (γ x) (s x)) {M : Ω → Fld d.b.U}
    (hC : Compares (mΩ := mΩ) d.b P h d.z γ (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) M)
    (hG : G ≤ mΩ) (hSM : letI := mΩ; SplitMean d.b P G h (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) M) :
    ∃ (f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U) (μ : Ω → Fin n → ℚ → ℕ → Fld d.b.U),
      ∀ᵐ x ∂P, Fine d f (μ x) (γ x) (s x) (M x) := by
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  choose μ f h1 h2 using fun (i : Fin n) (q : ℚ) (k : ℕ) => one_banks (mΩ := mΩ) hB hE hs hC i (some (q:ℝ)) k
  have h1' := ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun k => h1 i q k
  have h2' := ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun k => h2 i q k
  have hthin := hE P h γ hs
  have hreg := reg_outside (mΩ := mΩ) h21 h22 hs.1 hf hpos
  have hA : ∀ᵐ x ∂P, Schedule.outside d.b.U d.z (γ x) (s x) ≤ d.b.U ∧
      LQGMetric.ZBAdmissible (Schedule.outside d.b.U d.z (γ x) (s x)) := by
    filter_upwards [hreg.le, hreg.adm] with x a b using ⟨a, b⟩
  have hseed := hD G P d.b d.p h M _ hs.1 hf.1 hG hf.2.2.1 hA hSM (range d.z) (finite_range _)
  have hbas : ∀ᵐ x ∂P, IsCompact (cutSet d (γ x) (s x)) ∧ cutSet d (γ x) (s x) ⊆ points d.b.U ∧
      HarmonicDist (M x) (points d.b.U \ cutSet d (γ x) (s x)) := by
    filter_upwards [hthin, hfull, hfit, hseed] with x a1 a2 a3 a4
    obtain ⟨l, e, -, he⟩ := exists_cuts (d := d) (s x) a2
    obtain ⟨b1, b2, -⟩ := a1 l (s x ∘ e) (fun a => a3 (e a)) (fun a => a2 (e a))
    have hc : IsCompact (cutSet d (γ x) (s x)) := by rw [he]; exact b1
    exact ⟨hc, by rw [he]; exact b2, a4 _ hc.isClosed (wall_sub_cut (a1 m (s x) a3 a2).1)⟩
  have hlog := ae_log (mΩ := mΩ) (G := G) hPM hf.1 (K := fun x => cutSet d (γ x) (s x)) hG hA hf.2.2.1 hSM hbas
  refine ⟨f, fun x i q k => μ i q k x, ?_⟩
  filter_upwards [ae_rg (mΩ := mΩ) h21 h22 hs.1 hf, hfit, hfull, hpos, hthin, h30 d P h γ hs, h1', h2', hbas, hlog]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact { rg := a1, fits := a2, full := a3, pos := a4, thin := a5, exc := a6, form := a7
          harm₁ := fun i q k => (a8 i q k).1, bank := fun i q k => (a8 i q k).2, harm := a9.2.2, log := a10 }

end IGBlueprint.Lib.N30_2Fin
