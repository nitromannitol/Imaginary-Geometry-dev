import IGBlueprint.Lib.N25_6FinMem
import IGBlueprint.Lib.N25_6FinExt
import IGBlueprint.Lib.N24_1FinFib

/-!
# Node 25.6, general openings: the exit fibre of a surviving disk pair

A disk pair which passes the survival tests of a legal word gives, through a valid opening, the data
`ExitFibre` of the converse, whose trace leaves the region exactly at its clock.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open QuantumZipper (H fwdHull)

variable {o : Tub}

theorem ae_gd {q b C : ℝ} (hq : 0 < q) (hv : o.valid) {J : Measure DiskPair}
    (g : Ge o) (hS : Surv g.toGeo q b C J) : ∀ᵐ r ∂J.map Prod.fst, Gd q (b / Real.sqrt q) o r := by
  have hl : Measurable fun r : Radial => r.life := N20_1T.measurable_tuple.snd.snd.fst
  have h1 : ∀ᵐ r ∂J.map Prod.fst, r.life = ⊤ :=
    (ae_map_iff measurable_fst.aemeasurable (hl (measurableSet_singleton ⊤))).2 hS.life
  have h2 := N21_1Pair.ae_radial_valid_all (μ := b / Real.sqrt q) hq hv.1.1
  have h3 := ae_solves (μ := b / Real.sqrt q) hq hv.1.1 (not_killed_of_legal hv.1)
  rw [← hS.fst] at h2 h3
  filter_upwards [h1, h2, h3] with r r1 r2 r3
  exact ⟨⟨⟨r2.1, r1, r3.1, r3.2.1⟩⟩, r3.2.2⟩

/-- **The exit fibre of the opening.** -/
def fib {q b C : ℝ} (hq : 0 < q) (g : Ge o) {J : Measure DiskPair} (hS : Surv g.toGeo q b C J)
    (A : GSet q (b / Real.sqrt q) o J) :
    ExitFibre DiskPair o.word.xL o.word.xR o.word.ρL o.word.ρR where
  P := J
  prob := hS.prob
  κ := q
  κ_pos := hq
  ordered := word_ordered o.toOpening g.z_pos g.marks g.ordered
  W := Wd A
  zero := Wd_zero A g
  continuous := Wd_cont A g
  e := ed A
  frozen := Wd_frozen A g
  killed := killed_Wd A g
  T := (letI := hS.prob; exists_announcing A g).choose
  announcing := (letI := hS.prob; exists_announcing A g).choose_spec
  threshold := ae_threshold A g
  F := Fo g q b
  N := o.N
  O₀ := univ
  cut := ⟨g.N_open, fun _ _ _ => mem_univ _, fun _ _ _ => rfl, g.dens_N _ b⟩
  bound := by
    obtain ⟨K, hK⟩ := (Fo g q b).compact.exists_bound_of_continuous (Fo g q b).smooth.continuous
    exact ⟨K, fun z => by simpa [Real.norm_eq_abs] using hK z⟩
  buffer := o.N
  buffer_open := g.N_open
  zero_mem := g.zero_N
  buffer_sub := subset_rfl
  hull_buffer := by
    filter_upwards [A.ae] with x hx t ht
    have h := (A.good _ hx).reg
    have e : Ito.rpath (Wd A · x) = Do o x.1 := by
      funext s; rw [Ito.rpath, Wd_of A x hx, h.Do_toNNReal g]
    rw [e]
    exact (closure_minimal (h.hull_K' g ((lt_ec' A t hx).1 ht).le) g.K_compact.isClosed).trans g.K_N
  field0 := fun x => F0 g.toGeo q C x.2
  gff := gff_F0 g.toGeo hS.snd
  u0 := o.word.mean q
  u0_ext := N37_3.mean_spec q o.word
  field := fun x => XF g q b C x.2
  field_eq := fun x φ => XF_eq g q b C x.2 φ
  𝓜 := MM A g
  𝓜_le := MM_le A g
  raw_le := raw_le A g
  rawKernel := fun n k ψ => kernel_eq A g hS _ ψ
  members := members_F0 A g hS

theorem fib_trace {q b C : ℝ} (hq : 0 < q) (g : Ge o) {J : Measure DiskPair}
    (hS : Surv g.toGeo q b C J) (A : GSet q (b / Real.sqrt q) o J) :
    ExitTrace (fib hq g hS A) o.E (fun x v => ηo o x.1 v) where
  closed := g.E_closed
  trace := ae_trace A g
  fin := ae_of_all _ (ed_ne_top A)
  inside := ae_inside A g
  exit := ae_exit A g

/-- **The disk pair is, up to an equivalent law, a stopped coupling of the chordal word.** -/
theorem exists_stage_disk {q b C : ℝ} (hq : 0 < q) (g : Ge o) {J : Measure DiskPair}
    (hS : Surv g.toGeo q b C J) (A : GSet q (b / Real.sqrt q) o J) :
    ∃ (Q : Measure DiskPair) (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (π : Ω' → DiskPair) (X : Ω' → Stage),
      Q ≪ J ∧ J ≪ Q ∧ Measurable X ∧ Measurable π ∧ P'.map π = Q ∧
      (∀ N : Set DiskPair, (∀ᵐ p ∂P', π p ∈ N) → ∀ᵐ x ∂Q, x ∈ N) ∧
      coupled q o.word = P'.map (fun p => (X p, XF g q b C (π p).2)) ∧
      ∀ᵐ p ∂P', (X p).generated ∧ ed A (π p) ≤ (X p).life ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ed A (π p) → (X p).η t = ηo o (π p).1 t := by
  obtain ⟨Ω', mΩ', P', hP', π, X, h0, h1, h2, h3, h4, h5⟩ :=
    Exit.exists_stage (w := o.word) (word_ordered o.toOpening g.z_pos g.marks g.ordered)
      (fib hq g hS A) (fib_trace hq g hS A)
  exact ⟨(fib hq g hS A).tilt, Ω', mΩ', P', hP', π, X, (fib hq g hS A).tilt_ac, (fib hq g hS A).ac_tilt,
    h0, h1, h2, h3, h4, h5⟩

end IGBlueprint.Lib.N25_6Fin.Tube
