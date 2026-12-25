import MoT.Sk08f
import MoT.Sk08g
import MoT.S08E
import MoT.S08S1BMain

/-!
# Section 8, the join: the numbered results from the pieces

* Lemma 8.1 (`anc_8_1`) is piece 8e with `k = γ²`.
* Corollary 8.2 (`anc_8_2`) is 8l (chord, `Sk08f`) and 8m (ray, `Sk08g`), which are proved from the pieces 8e2, 8h1 to 8h3, 8i, 8j, 8k4,
  8l1, 8l2 and Theorem 6.3 (`anc_6_3`).
* `GEN.coneCut_eq` (`SrfOpen`) is `S08S1.slit_pieces`; `n8_S1` collects 8.S1 for both laws of the slit, with `S08S1B.comps_are_pieces` (no component is missed).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

/-- **Lemma 8.1** from piece 8e. -/
theorem join_8_1 : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, ∀ l : ℝ → ℂ, Continuous l → Function.Injective l →
      (∀ t, Complex.exp (l t) = a.η t) → ∀ s₀ u₀ s₁ u₁, MoT.Anc8.Consecutive l s₀ u₀ s₁ u₁ →
      s₁ ≠ u₁ ∧ (∃ Ψ x₁ x₂, MoT.Anc8.LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) ∧
      ∀ Ψ x₁ x₂, MoT.Anc8.LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
        (∀ v ∈ Ioo (Max.max s₀ u₀) (Max.max s₁ u₁),
          let r := a.inward v
          let rest : ℝ → ℝ≥0 := fun s => (s - v).toNNReal
          ∃ F : ℂ → ℂ,
            (∀ z ∈ MoT.Anc8.S, F z ∈ D ∧ MoT.Anc7.rayChart a (-v) (F z) = Complex.exp (Ψ z)) ∧
            ((∀ s ∈ Ioo v (Max.max s₁ u₁), s ∉ MoT.Anc8.collisions a) ∧ Max.max s₁ u₁ ∈ MoT.Anc8.collisions a ∧
              IsComp (D \ r.tip '' Icc 0 (rest (Max.max s₁ u₁))) (F '' MoT.Anc8.S) ∧ (0 : ℂ) ∉ F '' MoT.Anc8.S ∧
              ∀ s ∈ Ioo v (Max.max s₁ u₁), F '' MoT.Anc8.S ⊆ r.dom (rest s)) ∧
            ((∀ s ∈ Ioo s₀ s₁, (s ≤ v → ∃ ζ ∈ circle, Tendsto F (MoT.Anc8.edge (x₁ s) 0) (𝓝 ζ)) ∧
                (v < s → Tendsto F (MoT.Anc8.edge (x₁ s) 0) (𝓝 (r.tip (rest s))))) ∧
              (∀ u ∈ Ioo u₀ u₁, (u ≤ v → ∃ ζ ∈ circle, Tendsto F (MoT.Anc8.edge (x₂ u) π) (𝓝 ζ)) ∧
                (v < u → Tendsto F (MoT.Anc8.edge (x₂ u) π) (𝓝 (r.tip (rest u))))) ∧
              (∀ s ∈ Ioo v (Max.max s₁ u₁), r.tip (rest s) ∈ D) ∧
              InjOn (fun s => r.tip (rest s)) (Ico v (Max.max s₁ u₁))) ∧
            Anc6.FreeEnd .disk (fun z => F (z + MoT.Anc8.cutCoord x₁ x₂ s₁ u₁ v))
              (MoT.Anc7.rayTip a (-v)) (MoT.Anc7.rayForce a (-v)) ∧
            Tendsto F MoT.Anc8.endNeg (𝓝 (r.tip (rest (Max.max s₁ u₁))))) ∧
        MoT.Anc8.Runs (MoT.Anc8.cutCoord x₁ x₂ s₁ u₁) (Max.max s₀ u₀) (Max.max s₁ u₁) := fun {γ w} hγ hw _ =>
  S08E.component_in_disk (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw

/-- **Corollary 8.2** from the pieces 8l and 8m. -/
theorem join_8_2 : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω},
    (∀ (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField), MoT.Anc8.ChordPair γ w P a ℓ h →
      ∀ (u : ℝ≥0) (ρ : Test hWin), 0 < u → ∫ z, ρ z = 1 →
      let T : Ω → ℝ≥0 := fun ω => Lev.invR (ℓ ω) u
      let back : Ω → ℂ → ℂ := fun ω => QuantumZipper.fwdMapInv (a ω).realDriver (T ω)
      let hp : Ω → HField := fun ω => MoT.Anc8.pinIn γ (back ω) ρ (h ω)
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω) (r : Ω' → RawChain HField)
        (Λ : Ω' → ℝ≥0) (e : ∀ ω', MoT.Anc8.ArcGap (a (q ω')) (T (q ω')) → ℕ),
        MeasurePreserving q P' P ∧ HasLawOn P' r (thinRaw γ w) ∧
        IndepFun (fun ω' => chg γ hWin (back (q ω')) (hp (q ω'))) r P' ∧
        ∀ᵐ ω' ∂P', MoT.Anc6.Initial (r ω') (Λ ω') (range (e ω')) ∧
          (∀ g : MoT.Anc8.ArcGap (a (q ω')) (T (q ω')), ∃ F x y, MoT.Anc8.ArcChart g F x y) ∧
          ∀ (F : MoT.Anc8.ArcGap (a (q ω')) (T (q ω')) → ℂ → ℂ) (x y : MoT.Anc8.ArcGap (a (q ω')) (T (q ω')) → ℝ → ℝ),
            (∀ g, MoT.Anc8.ArcChart g (F g) (x g) (y g)) →
            let f := fun g => MoT.Anc8.chartField γ (hp (q ω')) (F g)
            MoT.Anc6.SitsIn MoT.Anc8.ArcGap.before (fun g => Bead.of γ (f g)) (r ω') (e ω') ∧
            (∃ lam : ℝ≥0 → ℝ≥0, Continuous lam ∧ Antitone lam ∧ lam (T (q ω')) = 0 ∧
              (∀ g : MoT.Anc8.ArcGap (a (q ω')) (T (q ω')), ∀ v ∈ Icc g.1.1 g.1.2,
                (lam v : ℝ) = lab (r ω') (e ω' g)) ∧
              ∀ m, MoT.Anc8.BackClock γ w f m lam) ∧
            ∀ g, bankTotal γ (f g) .left = qLen γ (hp (q ω')) (Ioo g.p g.q) ∧
              ∀ s : ℝ, bankLen γ (f g) .left (Ioo 0 (Real.exp s)) =
                qLen γ (hp (q ω')) (Ioo (y g s) g.q)) ∧
    ∀ (a : Ω → PlaneRay) (h : Ω → PlaneField), MoT.Anc7.InwardPair γ w P a h →
      ∀ ρ : Test dWin, ∫ z, ρ z = 1 →
      let hp : Ω → PlaneField := fun ω => MoT.Anc8.pinIn γ (MoT.Anc7.rayChart (a ω) 0) ρ (h ω)
      ∃ C : Ω → Chain (Bead γ), HasLawOn P C (wedge γ w) ∧
        ∀ᵐ ω ∂P, (∀ g : MoT.Anc8.RayGap (a ω), ∃ f, g.IsField γ (hp ω) f) ∧
          ∀ f : MoT.Anc8.RayGap (a ω) → HField, (∀ g : MoT.Anc8.RayGap (a ω), g.IsField γ (hp ω) (f g)) →
            MoT.Anc6.IsChainOf MoT.Anc8.RayGap.before (fun g => Bead.of γ (f g)) (C ω) := fun {_ _} hγ hw hw' {_} _ {_} =>
  ⟨n8l hγ hw hw', n8m hγ hw hw'⟩

/-- **8.S1**, for both laws of the slit (`false`: outward, 16.2; `true`: inward, read backwards, 9.1): almost surely a list of the pieces
exists, `coneCut` is the chain of each list, and each component of the slit plane is in each list; and `coneCut` is measurable. -/
theorem n8_S1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (b : Bool) :
    (∀ᵐ q ∂(coneField γ w).prod (oneCurve (slitLaw γ w b)),
      (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
        coneCut γ q = plainBeads γ d.out ∧
        ∀ U, IsComp (planeRegion \ (q.2 0).trace) U → ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
    AEMeasurable (coneCut γ) ((coneField γ w).prod (oneCurve (slitLaw γ w b))) := by
  have h1 : ∀ᵐ c ∂oneCurve (slitLaw γ w b),
      ∀ U, IsComp (planeRegion \ (c 0).trace) U → ∃ p, IsPiece planeRegion (slitWalls c) p ∧ p.U = U := by
    have e : MeasurableEmbedding fun (c : Curve) (_ : Fin 1) => c :=
      (MeasurableEquiv.funUnique (Fin 1) Curve).symm.measurableEmbedding
    unfold oneCurve
    rw [e.ae_map_iff]
    exact MoT.S08S1B.comps_are_pieces hγ hw b
  have key : (∀ᵐ q ∂(coneField γ w).prod (oneCurve (slitLaw γ w b)),
      (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → coneCut γ q = plainBeads γ d.out) ∧
      AEMeasurable (coneCut γ) ((coneField γ w).prod (oneCurve (slitLaw γ w b))) := by
    cases b
    · exact S08S1.slit_pieces hγ hw
    · exact S08S1.slit_pieces_oriented hγ hw
  have : IsFiniteMeasure (slitLaw γ w b) := by
    have := isProbabilityMeasure_wpTrace hγ hw
    cases b
    · change IsFiniteMeasure (wpTrace (γ ^ 2) (w - 2) 0); infer_instance
    · change IsFiniteMeasure (zipperOrientedLaw γ w); unfold zipperOrientedLaw thinInwardLaw; infer_instance
  have : SFinite (oneCurve (slitLaw γ w b)) := by unfold oneCurve; infer_instance
  refine ⟨?_, key.2⟩
  filter_upwards [key.1, Measure.quasiMeasurePreserving_snd.ae h1] with q h2 hq
  refine ⟨h2.1, fun d hd => ⟨h2.2 d hd, fun U hU => ?_⟩⟩
  obtain ⟨p, hp, rfl⟩ := hq U hU
  obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
  exact ⟨m, hm, e⟩

/-- The open obligation `GEN.coneCut_eq` of `SrfOpen`. -/
theorem join_coneCut_eq : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ q ∂coneSlit γ W, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
        coneCut γ q = plainBeads γ d.out := fun {_ _} hγ hW => (S08S1.slit_pieces hγ hW).1

end MoT.Sk08
