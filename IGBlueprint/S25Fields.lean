import IGBlueprint.S25FieldsData
import IGBlueprint.Gauges
import IGBlueprint.Lib.N25_2Two
import IGBlueprint.Lib.N25_3
import IGBlueprint.Lib.N25_4Fin
import IGBlueprint.Lib.N25_7Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 25.2. Equivalence in a fixed interior window and variation
convergence on fixed balls under arbitrary containing exhaustions. -/
theorem n25_2 (g : Gauge) (hg : g.plane) :
    (∀ U V m, Greenian U → Harmonic (points U) m → insideCompactly V U →
      Equivalent (g.properLaw U m V) (g.planeLaw V)) ∧
    ∀ z : ℂ, ∀ r : ℝ, 0 < r → ∀ (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ),
      (∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧
        Metric.ball z (R n) ⊆ points (U n)) →
      Tendsto R atTop atTop → (∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C) →
        Tendsto (fun n => tv (g.properLaw (U n) (m n) (ballWin z r))
          (g.planeLaw (ballWin z r))) atTop (𝓝 0) := by
  exact ⟨fun U V m hU hm hVU => Lib.N25_2.clause_one hg hU hm hVU,
    fun z r hr U m R hU hR hC => Lib.N25_2.clause_two hg z r hr U m R hU hR hC⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- 25.3. The set code is its relatively open complement. -/
theorem n25_3 (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (hb : b.valid) (hp : IsProbabilityMeasure P) (hh : HasLawOn P h b.law) :
    (∀ A : Ω → Window, AEMeasurable A P → (∀ᵐ x ∂P, b.allowed (A x)) →
      (LocalExperiment b P h A ↔ Containment b P h A)) ∧
    ∀ (n : ℕ) (A : Ω → Fin n → Window), IndependentOver P h A →
      (∀ i, (∀ᵐ x ∂P, b.allowed (A x i)) ∧ Containment b P h (fun x => A x i)) →
        Containment b P h (fun x => leaveOpen b.U (A x)) := by
  exact Lib.N25_3.n25_3 b P h hb hp hh

/-- 25.4. The excluded set is F₁ minus F₂. The closure test
includes the case of an empty difference. -/
theorem n25_4 (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (A : Ω → Fin 2 → Window) (M M₂ : Ω → Fld b.U)
    (hb : b.valid) (hU : b.U = ⊤) (hp : IsProbabilityMeasure P)
    (hh : HasLawOn P h b.law) (hi : IndependentOver P h A)
    (hs : ∀ i, ∀ᵐ x ∂P, singleWall b (A x i))
    (hl : ∀ i, LocalExperiment b P h (fun x => A x i))
    (hm : LocalMean b P h (fun x => leaveOpen b.U (A x)) M)
    (hm₂ : LocalMean b P h (fun x => A x 1) M₂) :
    ∀ᵐ x ∂P, ∀ z ∈ b.wall (A x 1),
      z ∉ closure (b.wall (A x 0) \ b.wall (A x 1)) →
        Tendsto (hvalue (M x - M₂ x)) (𝓝[points (leaveOpen b.U (A x))] z) (𝓝 0) := by
  exact Lib.N25_4Fin.n25_4 b P h A M M₂ hb hU hp hh hi hs hl hm hm₂

/-- 25.7. Compare the entire exterior, with both fixed insertions
removed. This is convergence in almost every conditional law. -/
theorem n25_7 (p : Seed) (hp : p.good) (τ : PlaneRay → ℝ)
    (hs : RecordStop p.rayLaw PlaneRay.past τ) :
    Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun _ μ => Tendsto (fun R : ℝ =>
        tv (μ.map (fun h => h.part (remote R)))
          ((wpField p.r).map (fun h => h.part (remote R)))) atTop (𝓝 0)) := by
  exact Lib.N25_7Fin.n25_7 p hp τ hs

end IGBlueprint
