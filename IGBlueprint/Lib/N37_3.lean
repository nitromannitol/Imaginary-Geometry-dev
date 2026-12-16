import IGBlueprint.Inherited
import IGBlueprint.Lib.CurveBorel

/-!
# Node 37.3: locality of the inherited graph

"This construction is local on buffered caps with the same real data." The reference law of a
nest depends only on `k`, `l`, `r` and the nest (`reference_eq`). If both data carry graphs
(clause one of 37.3), the measurable recovery map of the common reference law serves as the
opening graph `G`: an event null for the reference law is null for both local laws by their
equivalence (`clause_two`). This needs the two observation maps to be almost everywhere
measurable (the path cut at the inner edge with the restricted field, under `paired`; the edge
with the restricted field, under each Gaussian law).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3

open IGBlueprint

/-! ### Restriction of fields -/

theorem measurable_fld_iff {U : Window} {α : Type} [MeasurableSpace α] {f : α → Fld U} :
    Measurable f ↔ ∀ φ : Test U, Measurable fun a => f a φ := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ)
    MeasurableSpace.pi) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff]
  rfl

/-- The inclusion of test functions, `𝓓(V) ⊆ 𝓓(U)`. -/
def incl (V U : Window) : Test V →L[ℝ] Test U :=
  TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := U)

theorem asTest_eq {U V : Window} (hVU : V ≤ U) (φ : Test V) : asTest U φ = incl V U φ := by
  have hval : ∀ z, (incl V U φ) z = φ z := fun z => by
    simp [incl, TestFunction.monoCLM_apply, hVU]
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z := ⟨_, hval⟩
  have hs := Classical.epsilon_spec hex
  ext z
  exact (hs z).trans (hval z).symm

theorem restrictField_apply {U V : Window} (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    restrictField V h φ = h (asTest U φ) := by
  have hex : ∃ k : Fld V, ∀ φ : Test V, k φ = h (asTest U φ) :=
    ⟨h.comp (incl V U), fun φ => by
      show h (incl V U φ) = h (asTest U φ)
      rw [asTest_eq hVU]⟩
  exact Classical.epsilon_spec hex φ

theorem measurable_restrictField {U V : Window} (hVU : V ≤ U) :
    Measurable (restrictField V : Fld U → Fld V) := by
  refine measurable_fld_iff.2 fun φ => ?_
  have e : (fun h : Fld U => restrictField V h φ) = fun h => h (asTest U φ) :=
    funext fun h => restrictField_apply hVU h φ
  rw [e]
  exact measurable_fld_iff.1 measurable_id _

/-- The inside of a valid cap lies in `hWin`. -/
theorem inside_le_hWin {A : Cap} (hA : A.valid) : A.inside ≤ hWin := by
  obtain ⟨-, -, -, -, -, ⟨z, hz, hU⟩, -⟩ := hA
  intro w hw
  have hmem : pt w ∈ onSphere A.inside := ⟨w, hw, rfl⟩
  rw [hU] at hmem
  obtain ⟨⟨y, hy, hyw⟩, -⟩ := connectedComponentIn_subset _ _ hmem
  have : y = w := OnePoint.coe_injective hyw
  subst this
  exact hy

theorem measurable_restrict_middle {N : Nest} (hN : N.valid) :
    Measurable (restrictField N.middle.inside : HField → Fld N.middle.inside) :=
  measurable_restrictField (inside_le_hWin hN.2.1)

/-! ### Locality -/

theorem reference_eq {d e : RootData} (N : Nest) (hk : d.k = e.k) (hl : d.l = e.l)
    (hr : d.r = e.r) : d.reference N = e.reference N := by
  unfold RootData.reference RootData.word
  rw [hk, hl, hr]

theorem measurableSet_ne {V : Window} {f : Fld V → Curve} (hf : Measurable f) :
    MeasurableSet {y : Curve × Fld V | f y.2 ≠ y.1} :=
  (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).compl

/-- An event null for the reference law is null under a law with an equivalent local law. -/
theorem ae_of_reference {d : RootData} {u : ℂ → ℝ} {G : HField → Stage} {N : Nest}
    {f : Fld N.middle.inside → Curve} (hf : Measurable f)
    (hEq : Equivalent (d.localLaw u G N) (d.reference N))
    (hnull : d.reference N {y | f y.2 ≠ y.1} = 0)
    (hm : AEMeasurable (fun h => (d.edge (G h) N.inner, restrictField N.middle.inside h))
      (gffLaw hWin u)) :
    ∀ᵐ h ∂gffLaw hWin u, f (restrictField N.middle.inside h) = d.edge (G h) N.inner := by
  have h0 : d.localLaw u G N {y | f y.2 ≠ y.1} = 0 := hEq.1 hnull
  unfold RootData.localLaw at h0
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_ne hf)] at h0
  rw [ae_iff]
  exact h0

/-- **Clause two of 37.3 from clause one.** -/
theorem clause_two (d e : RootData) (u v : ℂ → ℝ) (N : Nest) (hN : N.valid)
    (hdI : N.outer.flat ⊆ d.I) (heI : N.outer.flat ⊆ e.I)
    (hk : d.k = e.k) (hl : d.l = e.l) (hr : d.r = e.r)
    (gd : d.graph u (d.version u)) (ge : e.graph v (e.version v))
    (mc : AEMeasurable (fun x : Curve × HField => x.1.through N.inner.edge.trace)
      (paired d.k d.word))
    (md : AEMeasurable (fun h => d.edge (d.version u h) N.inner) (gffLaw hWin u))
    (me : AEMeasurable (fun h => e.edge (e.version v h) N.inner) (gffLaw hWin v)) :
    ∃ G, atOpening N d.k d.word G ∧
      (∀ᵐ h ∂gffLaw hWin u, G (restrictField N.middle.inside h) =
        d.edge (d.version u h) N.inner) ∧
      ∀ᵐ h ∂gffLaw hWin v, G (restrictField N.middle.inside h) =
        e.edge (e.version v h) N.inner := by
  have hR := measurable_restrict_middle hN
  have mφ : AEMeasurable (fun x : Curve × HField =>
      (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
    mc.prodMk (hR.comp measurable_snd).aemeasurable
  obtain ⟨hEd, -, f, hf, hfae⟩ := gd.2.2.2 N hN hdI
  have hEe := (ge.2.2.2 N hN heI).1
  have hnull : d.reference N {y | f y.2 ≠ y.1} = 0 := by
    rw [ae_iff] at hfae
    exact hfae
  have hnull' : e.reference N {y | f y.2 ≠ y.1} = 0 := by
    rw [← reference_eq N hk hl hr]
    exact hnull
  refine ⟨f, ⟨hf, ?_⟩, ae_of_reference hf hEd hnull (md.prodMk hR.aemeasurable),
    ae_of_reference hf hEe hnull' (me.prodMk hR.aemeasurable)⟩
  unfold RootData.reference at hnull
  rw [Measure.map_apply_of_aemeasurable mφ (measurableSet_ne hf)] at hnull
  rw [ae_iff]
  exact hnull

end IGBlueprint.Lib.N37_3
