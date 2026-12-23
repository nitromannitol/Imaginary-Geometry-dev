import IGBlueprint.Lib.N48_3FinCelMea

/-!
# Node 48.3, the last clause: slices

`Chd K G ℓ w`: the last clause at the labels `ℓ` and `w` for one signed field, without the condition on the scale. `chd_ae`: it holds for almost every
value of the data off the disk, with the labels of the marks `q m` and `q a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin

/-- A conditional law on two parts. -/
theorem given_add {Ω X T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T] {P Q : Measure Ω} {F : Ω → X} {G : Ω → T} {κ : X → Measure T}
    (hκ : Measurable κ) (hp : ∀ x, IsProbabilityMeasure (κ x)) (h : Given P F G κ) (h' : Given Q F G κ) : Given (P + Q) F G κ := by
  refine ⟨h.1.add_measure h'.1, h.2.1.add_measure h'.2.1, hκ.aemeasurable, ae_of_all _ hp, fun A B hA hB => ?_⟩
  rw [Measure.add_apply, h.2.2.2.2 A B hA hB, h'.2.2.2.2 A B hA hB, Measure.restrict_add, lintegral_add_measure]

theorem flag_meas {Z T : Type} [MeasurableSpace Z] [MeasurableSpace T] (μ : Measure T) (t : T) :
    Measurable fun s : Z × Bool => if s.2 = true then μ else Measure.dirac t :=
  Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const

theorem flag_prob {Z T : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (t : T) (s : Z × Bool) :
    IsProbabilityMeasure (if s.2 = true then μ else Measure.dirac t) := by
  by_cases h : s.2 = true
  · rw [ite_eq_left h]; infer_instance
  · rw [ite_eq_right h]; infer_instance

/-- A law on an event, extended by a trivial value off the event. -/
theorem given_glue {Ω X Z T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : NullMeasurableSet E P) {x : Ω → X} (hx : AEMeasurable x P) {Z₁ : Ω → Z} {F : Ω → T} {μ : Measure T} [IsProbabilityMeasure μ] (c : Z)
    (t : T) (h : Given (P.restrict E) (fun ω => (x ω, Z₁ ω)) F fun _ => μ) :
    Given P (fun ω => (x ω, if ω ∈ E then (Z₁ ω, true) else (c, false))) (fun ω => if ω ∈ E then F ω else t)
      fun z => (fun s : Z × Bool => if s.2 = true then μ else Measure.dirac t) z.2 := by
  have hs : P = P.restrict E + P.restrict Eᶜ := by
    obtain ⟨u, -, hu, hue⟩ := hE.exists_measurable_superset_ae_eq
    rw [← Measure.restrict_congr_set hue, ← Measure.restrict_congr_set hue.compl, Measure.restrict_add_restrict_compl hu]
  rw [hs]
  refine given_add ((flag_meas μ t).comp measurable_snd) (fun z => flag_prob μ t z.2) ?_ ?_
  · have h1 : Given (P.restrict E) (fun ω => (x ω, (Z₁ ω, true))) F fun z : X × Z × Bool => if z.2.2 = true then μ else Measure.dirac t := by
      refine ⟨(measurable_fst.comp_aemeasurable h.1).prodMk ((measurable_snd.comp_aemeasurable h.1).prodMk aemeasurable_const), h.2.1,
        ((flag_meas μ t).comp measurable_snd).aemeasurable, ae_of_all _ fun z => flag_prob μ t z.2, fun A B hA hB => ?_⟩
      have m : Measurable fun z : X × Z => (z.1, (z.2, true)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      refine (h.2.2.2.2 _ B (m hA) hB).trans (lintegral_congr fun ω => ?_)
      show _ = (if true = true then μ else Measure.dirac t) B
      rw [ite_eq_left rfl]
    refine RMk.given_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_mem₀ hE] with ω hω
      rw [ite_eq_left hω]
    · filter_upwards [ae_restrict_mem₀ hE] with ω hω
      rw [ite_eq_left hω]
  · have h1 : Given (P.restrict Eᶜ) (fun ω => (x ω, (c, false))) (fun _ => t) fun z : X × Z × Bool => if z.2.2 = true then μ else Measure.dirac t := by
      refine ⟨hx.restrict.prodMk aemeasurable_const, aemeasurable_const,
        ((flag_meas μ t).comp measurable_snd).aemeasurable, ae_of_all _ fun z => flag_prob μ t z.2, fun A B hA hB => ?_⟩
      have e : ∀ ω, (if (x ω, (c, false)).2.2 = true then μ else Measure.dirac t) B = (Measure.dirac t) B := fun ω => by
        rw [ite_eq_right (by simp)]
      rw [lintegral_congr e, lintegral_const, Measure.restrict_apply_univ, Measure.dirac_apply' _ hB]
      by_cases ht : t ∈ B
      · simp only [ht, and_true, indicator_of_mem, Pi.one_apply, one_mul]; rfl
      · simp [ht]
    refine RMk.given_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_mem₀ hE.compl] with ω hω
      rw [ite_eq_right hω]
    · filter_upwards [ae_restrict_mem₀ hE.compl] with ω hω
      rw [ite_eq_right hω]

/-- The converse: the law on the event. -/
theorem given_unglue {Ω Z T : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace T] {P : Measure Ω}
    {E : Set Ω} {Z₁ : Ω → Z} {F : Ω → T} {μ : Measure T} [IsProbabilityMeasure μ] {c : Z} {t : T}
    (h : Given P (fun ω => if ω ∈ E then (Z₁ ω, true) else (c, false)) (fun ω => if ω ∈ E then F ω else t)
      fun s : Z × Bool => if s.2 = true then μ else Measure.dirac t) : NullMeasurableSet E P ∧ Given (P.restrict E) Z₁ F fun _ => μ := by
  have hiff : ∀ ω, ω ∈ E ↔ (if ω ∈ E then (Z₁ ω, true) else (c, false)).2 = true := fun ω => by
    by_cases hω : ω ∈ E
    · rw [ite_eq_left hω]; simp [hω]
    · rw [ite_eq_right hω]; simp [hω]
  have hA : MeasurableSet {s : Z × Bool | s.2 = true} := measurable_snd (measurableSet_singleton true)
  have hE : NullMeasurableSet E P := by
    have := h.1.nullMeasurable hA
    rwa [show (fun ω => if ω ∈ E then (Z₁ ω, true) else (c, false)) ⁻¹' {s : Z × Bool | s.2 = true} = E from Set.ext fun ω => (hiff ω).symm] at this
  refine ⟨hE, ?_⟩
  have h1 := N37_3Kl.given_restrictK h hA hE (ae_of_all _ hiff)
  have h2 : Given (P.restrict E) (fun ω => (Z₁ ω, true)) F fun s : Z × Bool => if s.2 = true then μ else Measure.dirac t :=
    RMk.given_congr h1 ((ae_restrict_mem₀ hE).mono fun ω hω => ite_eq_left hω) ((ae_restrict_mem₀ hE).mono fun ω hω => ite_eq_left hω)
  refine ⟨measurable_fst.comp_aemeasurable h2.1, h2.2.1, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  refine (h2.2.2.2.2 (Prod.fst ⁻¹' A) B (measurable_fst hA) hB).trans (lintegral_congr fun ω => ?_)
  show (if true = true then μ else Measure.dirac t) B = _
  rw [ite_eq_left rfl]

/-- The code of a record. -/
def cdr' (z : (Curve × Patch) × Bool) : (Curve × N2_3.PCode) × Bool := ((z.1.1, N2_3.pcode z.1.2), z.2)
def ucr' (z : (Curve × N2_3.PCode) × Bool) : (Curve × Patch) × Bool := ((z.1.1, N2_3.pdec z.1.2), z.2)

theorem cdr'_meas : Measurable cdr' :=
  ((measurable_fst.comp measurable_fst).prodMk (N2_3.measurable_pcode.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
theorem ucr'_meas : Measurable ucr' :=
  ((measurable_fst.comp measurable_fst).prodMk (N2_3.measurable_pdec.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
theorem ucr'_cdr' (z : (Curve × Patch) × Bool) : ucr' (cdr' z) = z := Prod.ext (Prod.ext rfl (N2_3.pdec_pcode _)) rfl

/-- The field off the component of `w`. -/
def Pw (K : ℝ) (G : HGraph) (ℓ w : ℂ) (g : HField) : Patch := ⟨win (H \ closure (pt ⁻¹' (Ap K G ℓ g).offCell w)), restrictField _ g⟩

/-- The field in the chart. -/
def Xw (K : ℝ) (G : HGraph) (ℓ : ℂ) (f : Curve → SphereMap) (α : Curve → ℂ → ℝ) (g : HField) : HField :=
  coordField hWin (localCoord (f (Ap K G ℓ g))) (α (Ap K G ℓ g)) (chi K) g

/-- **The last clause at the labels `ℓ` and `w`, without the condition on the scale.** -/
def Chd (K : ℝ) (G : HGraph) (ℓ w : ℂ) : Prop :=
  ∃ (f : Curve → SphereMap) (α : Curve → ℂ → ℝ), Measurable f ∧ Measurable α ∧
    NullMeasurableSet {g | (Ap K G ℓ g).detachedAt w} (JJ K) ∧
    Given ((JJ K).restrict {g | (Ap K G ℓ g).detachedAt w}) (fun g => (Ap K G ℓ g, Pw K G ℓ w g)) (Xw K G ℓ f α) (fun _ => Word.bare.field K) ∧
    ∀ᵐ g ∂JJ K, (Ap K G ℓ g).detachedAt w → ChordChart (f (Ap K G ℓ g)) ((Ap K G ℓ g).offCell w)
        ((pairG K G g).inBlock ((Ap K G ℓ g).offCell w)).start ((pairG K G g).inBlock ((Ap K G ℓ g).offCell w)).finish ∧
      Lift H (localCoord (f (Ap K G ℓ g))) (α (Ap K G ℓ g)) ∧
      (pairG K G g).inBlock ((Ap K G ℓ g).offCell w) = (G (Xw K G ℓ f α g)).map (f (Ap K G ℓ g)) ∧
      (∀ p ∉ closure half, f (Ap K G ℓ g) p = lim (⊥ : Filter Sph)) ∧ ∀ z ∉ H, α (Ap K G ℓ g) z = 0

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The event of a detached mark in terms of the data and the signed field. -/
def Dd (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (i m a : ℕ) (y : Dat) : Set HField :=
  {g | q a ∈ points ((dk K b q i y).window (q i)) ∧ (Ap K G (lm K b q i m y) g).detachedAt (lm K b q i a y)}

variable (E : Env K G F q L R) (hP : Proj K G) {b i : ℕ} (hi : q i = 0)
include E hP hi

theorem dd_iff (m a : ℕ) : ∀ᵐ h ∂PE K b q L R i m, h ∈ EQ K G b q L R i m a ↔ gG K b q L R i h ∈ Dd K G b q i m a (bas (dual K) (q b) q L R i h) := by
  filter_upwards [ae_restrict_mem₀ (E.ee_null b i m), ae_restrict_of_ae (cel_ae E hP b i hi m a), ae_restrict_of_ae (eq_ae E hP b i hi m)] with h h1 h2 h3
  exact ⟨fun h4 => ⟨h4.2.1.2, (h2 h4).det⟩, fun h4 => h3 h1 a ⟨h1.1, h4.1⟩ h4.2⟩

/-- **The last clause in almost every slice.** -/
theorem chd_ae (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (m a : ℕ) : ∀ᵐ h ∂PE K b q L R i m, q a ∈ points ((lE K b q L R i h).window (q i)) →
    Chd K G (lm K b q i m (bas (dual K) (q b) q L R i h)) (lm K b q i a (bas (dual K) (q b) q L R i h)) := by
  have := E.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := N2_3.standardBorelSpace_pcode
  have : MeasurableSpace.CountablyGenerated Patch := N30_4FinCap.countablyGenerated_patch
  have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  obtain ⟨φ, ψ, hφ, hψ, hr⟩ := read_all E hP (b := b) hi (m := m) (a := a) hq
  have h1 := E.given_pe b i m
  have hcel := cel_law E hP (b := b) hi (m := m) (a := a) hq
  have hdd := dd_iff E hP (b := b) hi m a
  have hEn : NullMeasurableSet (EQ K G b q L R i m a) (PE K b q L R i m) := (eq_null E b i m a).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hres : (PE K b q L R i m).restrict (EQ K G b q L R i m a) = PQ K G b q L R i m a := Measure.restrict_restrict_of_subset fun h h1 => h1.1
  set Bs := bas (dual K) (q b) q L R i with hBs
  let f : Dat → Curve → SphereMap := fun y A => φ (enD y, A)
  let α : Dat → Curve → ℂ → ℝ := fun y A => ψ (enD y, A)
  have hX : ∀ᵐ h ∂PQ K G b q L R i m a, Xw K G (lm K b q i m (Bs h)) (f (Bs h)) (α (Bs h)) (gG K b q L R i h) = Fq K q L R m a h := by
    filter_upwards [hr, pq_good E hP (b := b) hi (m := m) (a := a)] with h h2 h3
    rw [← h3.2.field]
    show coordField hWin (localCoord (φ (enD (Bs h), AA K G b q L R i m h))) (ψ (enD (Bs h), AA K G b q L R i m h)) _ _ = _
    rw [h2.1, h2.2]
  have c1 := RMk.given_congr hcel (ae_of_all _ fun _ => rfl) (hX.mono fun h h => h.symm)
  rw [← hres] at c1
  have c2 := given_glue hEn h1.1 (default : Curve × Patch) (0 : HField) c1
  have s1 := slice h1 (pe_std b i m) (E.bas_std b i m) (a := cdr') (b := ucr') cdr'_meas ucr'_meas ucr'_cdr' (a' := id) (b' := id) measurable_id measurable_id (fun _ => rfl)
    (Z₂ := fun y g => if g ∈ Dd K G b q i m a y then ((Ap K G (lm K b q i m y) g, Pw K G (lm K b q i m y) (lm K b q i a y) g), true) else (default, false))
    (F₂ := fun y g => if g ∈ Dd K G b q i m a y then Xw K G (lm K b q i m y) (f y) (α y) g else 0)
    (κ := fun s : (Curve × Patch) × Bool => if s.2 = true then Word.bare.field K else Measure.dirac 0) (flag_meas _ _) (flag_prob _ _)
    (RMk.given_congr c2 (hdd.mono fun h h2 => Prod.ext rfl (if_congr h2 rfl rfl)) (hdd.mono fun h h2 => if_congr h2 rfl rfl))
  have s2 := E.slice_ae b i m (p := fun y g => g ∈ Dd K G b q i m a y → ChordChart (f y (Ap K G (lm K b q i m y) g)) ((Ap K G (lm K b q i m y) g).offCell (lm K b q i a y))
        ((pairG K G g).inBlock ((Ap K G (lm K b q i m y) g).offCell (lm K b q i a y))).start
        ((pairG K G g).inBlock ((Ap K G (lm K b q i m y) g).offCell (lm K b q i a y))).finish ∧
      Lift H (localCoord (f y (Ap K G (lm K b q i m y) g))) (α y (Ap K G (lm K b q i m y) g)) ∧
      (pairG K G g).inBlock ((Ap K G (lm K b q i m y) g).offCell (lm K b q i a y)) = (G (Xw K G (lm K b q i m y) (f y) (α y) g)).map (f y (Ap K G (lm K b q i m y) g)) ∧
      (∀ p ∉ closure half, f y (Ap K G (lm K b q i m y) g) p = lim (⊥ : Filter Sph)) ∧ ∀ z ∉ H, α y (Ap K G (lm K b q i m y) g) z = 0) (by
    have a1 := (ae_restrict_iff'₀ hEn).1 (hres ▸ (hr.and ((pq_good E hP (b := b) hi (m := m) (a := a)).and hX)))
    filter_upwards [a1, hdd] with h b1 b2 b3
    obtain ⟨⟨e1, e2⟩, ⟨-, C⟩, e3⟩ := b1 (b2.2 b3)
    refine ⟨?_, ?_, ?_, fun p hp => ?_, fun z hz => ?_⟩
    · show ChordChart (φ (enD (Bs h), AA K G b q L R i m h)) _ _ _
      rw [e1]; exact C.chart
    · show Lift H (localCoord (φ (enD (Bs h), AA K G b q L R i m h))) (ψ (enD (Bs h), AA K G b q L R i m h))
      rw [e1, e2]; exact C.lift
    · rw [e3]
      show _ = (G _).map (φ (enD (Bs h), AA K G b q L R i m h))
      rw [e1]; exact C.block
    · show φ (enD (Bs h), AA K G b q L R i m h) p = _
      rw [e1]; exact Tq_off hp
    · show ψ (enD (Bs h), AA K G b q L R i m h) z = _
      rw [e2]; exact ite_eq_right hz)
  filter_upwards [ae_of_ae_map h1.1 s1, s2] with h t1 t2 t3
  have hD : Dd K G b q i m a (Bs h) = {g | (Ap K G (lm K b q i m (Bs h)) g).detachedAt (lm K b q i a (Bs h))} :=
    Set.ext fun g => ⟨fun h => h.2, fun h => ⟨t3, h⟩⟩
  have t4 := given_unglue t1
  rw [hD] at t4 t2
  exact ⟨f (Bs h), α (Bs h), hφ.comp (measurable_const.prodMk measurable_id), hψ.comp (measurable_const.prodMk measurable_id), t4.1, t4.2, t2⟩

end IGBlueprint.Lib.N48_3Fin
