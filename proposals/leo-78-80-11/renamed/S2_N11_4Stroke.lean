import IGBlueprint.Lib.S2_N11_4TransitionW
import IGBlueprint.Lib.N11_3FinMea

/-!
# Node 11.4: assembly of a stroke from its comparisons

`Stroke.ValidW` asks for the two continuation kernels `L₁`, `L₂` of the domain Markov property.
Both exist by disintegration, so what has to be supplied is only the identification of ANY version
of them: the continuation after the crossing is the chord law of the slit domain, and the
continuation after the middle record follows the completed law of the far end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- The law of the crossing and of the continuation. -/
def splitW (F : BoxData) (d : ChordData) (k : ℝ) : Measure (Curve × Curve) :=
  ((d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)

/-- The stroke of the given comparisons. `sd u` is the chord of the slit domain after the crossing
`u`, `ι` takes the continuation into its coordinates, `rd` reads the middle record, `Kp` is the test
on the middle, `tail` is what is left after the record, and `E` the test on it. -/
theorem stroke_of_data {n : ℕ} (F G : BoxData) (k : ℝ) (r r' : Side → ℝ) (N : ℕ) (B δ H : ℝ)
    (hF : F.box.valid)
    (dep : Comparison 1) (hdep : departureW F dep r N B δ H)
    [IsFiniteMeasure (dep.before.d.law k)]
    (cmp : Curve → Comparison n) (hsf : ∀ u, SFinite ((cmp u).law k false))
    (R : Kernel Curve Curve) [IsFiniteKernel R]
    (sd : Curve → ChordData) (ι : Curve → Curve) (hι : Measurable ι)
    (rd tail : Curve × Curve → Curve) (hrd : Measurable rd) (htail : Measurable tail)
    (Kp : Set (Curve × Curve)) (hKp : MeasurableSet Kp)
    (far : Curve → Curve → Comparison 2) (Dref : Curve → Curve → ChordData)
    (E : Set Curve) (hE : MeasurableSet E)
    (hmid : ∀ᵐ u ∂((dep.before.d.law k).restrict F.startEvent).map F.box.toW,
      Comparison.validW (cmp u) N B δ ∧ (cmp u).law k true = R (F.box.crossing u) ∧
      (cmp u).law k false =
        (((sd u).law k).restrict {c | (u, c) ∈ Kp}).map (fun c => rd (u, c)))
    (hfirst : ∀ L : Kernel Curve Curve, IsFiniteKernel L →
      splitW F dep.before.d k = (((dep.before.d.law k).restrict F.startEvent).map F.box.toW) ⊗ₘ L →
      ∀ᵐ u ∂((dep.before.d.law k).restrict F.startEvent).map F.box.toW,
        (L u).map ι = (sd u).law k)
    (hfar : ∀ᵐ u ∂((dep.before.d.law k).restrict F.startEvent).map F.box.toW,
      ∀ L : Kernel Curve Curve, IsFiniteKernel L →
        (((sd u).law k).restrict {c | (u, c) ∈ Kp}).map (fun c => (rd (u, c), tail (u, c))) =
          (cmp u).law k false ⊗ₘ L →
        ∀ᵐ m ∂(cmp u).law k false,
          arrivalW G (far u m) r' N B δ H ∧ (far u m).alt.d = Dref (F.box.crossing u) m ∧
          (L m).restrict E = G.outer.complete (far u m).before.d k) :
    ∃ T : Stroke n, T.ValidW F G k r r' N B δ H ∧ T.d = dep.before.d ∧ T.dep = dep ∧
      T.Dref = Dref ∧ T.mrec = (fun u c => rd (u, ι c)) ∧ T.rest = (fun u c => tail (u, ι c)) ∧
      T.keep = {p | (p.1, ι p.2) ∈ Kp} ∧ T.E = (fun _ => E) ∧ T.cmp = cmp ∧ T.R = R := by
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hF
  have mF : Measurable F.box.fromW := N11_3Fin.meas_fromW hF
  set ρ := splitW F dep.before.d k with hρ
  have : IsFiniteMeasure ρ := by unfold splitW at hρ; rw [hρ]; infer_instance
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set L₁ := ρ.condKernel with hL₁
  have hfst : ρ.fst = ((dep.before.d.law k).restrict F.startEvent).map F.box.toW :=
    Measure.fst_map_prodMk mW mF
  have h1 : ρ = (((dep.before.d.law k).restrict F.startEvent).map F.box.toW) ⊗ₘ L₁ := by
    rw [← hfst]; exact (ρ.disintegrate L₁).symm
  set g : Curve × Curve → Curve × Curve := fun p => (rd (p.1, ι p.2), tail (p.1, ι p.2)) with hg
  have mι : Measurable fun p : Curve × Curve => (p.1, ι p.2) :=
    measurable_fst.prodMk (hι.comp measurable_snd)
  have mg : Measurable g := (hrd.comp mι).prodMk (htail.comp mι)
  set S : Set (Curve × Curve) := {p | (p.1, ι p.2) ∈ Kp} with hS
  have mS : MeasurableSet S := mι hKp
  set κ : Kernel Curve (Curve × Curve) :=
    ((Kernel.deterministic id measurable_id ×ₖ L₁).restrict mS).map g with hκ
  have κ_apply : ∀ u, κ u =
      ((L₁ u).restrict {c | (u, c) ∈ S}).map (fun c => g (u, c)) := by
    intro u
    rw [hκ, Kernel.map_apply _ mg, Kernel.restrict_apply, Kernel.prod_apply,
      Kernel.deterministic_apply, id_eq, Measure.dirac_prod,
      Measure.restrict_map measurable_prodMk_left mS, Measure.map_map mg measurable_prodMk_left]
    rfl
  have : IsFiniteKernel κ := by rw [hκ]; exact Kernel.IsFiniteKernel.map _ _
  set L₂ := κ.condKernel with hL₂
  have h2 : ∀ u, κ u = κ.fst u ⊗ₘ L₂.comap (Prod.mk u) measurable_prodMk_left := by
    intro u
    conv_lhs => rw [← κ.disintegrate L₂]
    exact Kernel.compProd_apply_eq_compProd_sectR _ _ _
  have mid2 : ∀ᵐ u ∂((dep.before.d.law k).restrict F.startEvent).map F.box.toW,
      κ.fst u = (cmp u).law k false ∧
        κ u = (((sd u).law k).restrict {c | (u, c) ∈ Kp}).map
          (fun c => (rd (u, c), tail (u, c))) := by
    filter_upwards [hmid, hfirst L₁ inferInstance h1] with u hu hl
    have mKu : MeasurableSet {c | (u, c) ∈ Kp} := measurable_prodMk_left hKp
    have e : κ u = (((sd u).law k).restrict {c | (u, c) ∈ Kp}).map
        (fun c => (rd (u, c), tail (u, c))) := by
      have m2 : Measurable fun c => (rd (u, c), tail (u, c)) :=
        (hrd.comp measurable_prodMk_left).prodMk (htail.comp measurable_prodMk_left)
      rw [κ_apply u, ← hl, Measure.restrict_map hι mKu, Measure.map_map m2 hι]
      rfl
    refine ⟨?_, e⟩
    rw [Kernel.fst_apply, e, Measure.map_map measurable_fst, hu.2.2]
    · rfl
    · exact (hrd.comp measurable_prodMk_left).prodMk (htail.comp measurable_prodMk_left)
  let T : Stroke n :=
    { d := dep.before.d
      dep := dep
      cmp := cmp
      far := far
      Dref := Dref
      R := R
      L₁ := L₁
      L₂ := L₂
      mrec := fun u c => rd (u, ι c)
      rest := fun u c => tail (u, ι c)
      keep := S
      E := fun _ => E
      finR := inferInstance
      fin₁ := inferInstance
      fin₂ := inferInstance }
  refine ⟨T, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { dep := hdep
      dom := rfl
      sfin_d := (inferInstance : SFinite (dep.before.d.law k))
      sfin_mid := hsf
      meas_rec := hrd.comp mι
      meas_rest := htail.comp mι
      meas_keep := mS
      meas_E := measurable_snd hE
      mid := by
        filter_upwards [hmid] with u hu
        exact ⟨hu.1, hu.2.1⟩
      far := by
        filter_upwards [hfar, mid2] with u hu hm
        refine hu (L₂.comap (Prod.mk u) measurable_prodMk_left) inferInstance ?_
        rw [← hm.2, ← hm.1]
        exact h2 u
      markov₁ := h1
      markov₂ := by
        filter_upwards [mid2] with u hm
        show ((L₁ u).restrict {c | (u, c) ∈ S}).map (fun c => g (u, c)) = _
        rw [← κ_apply u, ← hm.1]
        exact h2 u }

end IGBlueprint.Lib.N11_4
