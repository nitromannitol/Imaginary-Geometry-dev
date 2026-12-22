import IGBlueprint.Lib.N27_1RouteReader
import IGBlueprint.Lib.N27_1SimpleAE

/-! Node 27.1 (board draft, igc-c2): **the corridor route carries (e2).**

The chordal curves are simple almost surely (original 23.1), so on the chordal side the state
event `allSimple` (all decoded curves simple) is conull. Intersecting the target event `B` with it
therefore keeps the chordal positivity (`measure_preimage_inter_of_ae`). The corridor route
(`RouteReader.positive_of_corridor_reader`) then gives ray-side positivity of
`X₁ ⁻¹' (B ∩ allSimple)`. On the ray side, when the curve coordinate of the state is the decoded
geometry, `allSimple` gives freshness at every live time almost surely
(`SimpleLink.ae_fresh_of_allSimple`). So the route yields positivity of `B` *together with*
freshness: `positive_fresh_of_corridor_reader`. The chordal simplicity enters as a named
premise `hsimp₂`, the form in which original 23.1 supplies it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RouteFresh

/-- Intersecting the target with an almost sure event does not change the measure. -/
theorem measure_preimage_inter_of_ae {Ω β : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → β} {A B : Set β} (h : ∀ᵐ x ∂μ, X x ∈ A) :
    μ (X ⁻¹' (B ∩ A)) = μ (X ⁻¹' B) := by
  apply measure_congr
  filter_upwards [h] with x hx
  exact propext ⟨fun h' => h'.1, fun h' => ⟨h', hx⟩⟩

/-- **The corridor route with freshness.** -/
theorem positive_fresh_of_corridor_reader (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ)
    [IsFiniteMeasure (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m))]
    {V : Window} {mV : ℂ → ℝ} {R : MaxPair (around hWin Complex.I) → Fld V}
    (hR : Measurable R)
    (hlaw : (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)).map R = gffLaw V mV)
    (hharm : Harmonic (points V) mV)
    {C : Corridor} {w : Word} [IsFiniteMeasure (coupled k w)] (hfits : C.fits V)
    (hw : w.ordered) (hmatch : C.matched k w mV)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {X₁ : MaxPair (around hWin Complex.I) → ℕ → Curve × ℤ}
    {X₂ : Stage × HField → ℕ → Curve × ℤ}
    (hX₁ : ∀ n, Measurable fun x => X₁ x n) (hX₂ : ∀ n, Measurable fun x => X₂ x n)
    (hgeo : ∀ y n, (X₁ y n).1 = Ray.geometry hWin Complex.I y.1 n)
    {S₀ : Set (Fld C.obs × (Curve × ℤ))} (hS₀ : MeasurableSet S₀)
    (hU₀ : ∀ z ∈ S₀, ∀ z' ∈ S₀, z.1 = z'.1 → z.2 = z'.2)
    (h10 : ∀ᵐ x ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m),
      (coordField C.obs C.f C.a (chi k) (R x), X₁ x 0) ∈ S₀)
    (h20 : ∀ᵐ x ∂coupled k w, (restrictField C.obs x.2, X₂ x 0) ∈ S₀)
    {S : ℕ → Set ((Fld C.obs × (Curve × ℤ)) × (Curve × ℤ))} (hS : ∀ n, MeasurableSet (S n))
    (hU : ∀ n, ∀ z ∈ S n, ∀ z' ∈ S n, z.1 = z'.1 → z.2 = z'.2)
    (h1s : ∀ n, ∀ᵐ x ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m),
      ((coordField C.obs C.f C.a (chi k) (R x), X₁ x n), X₁ x (n + 1)) ∈ S n)
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, ((restrictField C.obs x.2, X₂ x n), X₂ x (n + 1)) ∈ S n)
    (hsimp₂ : ∀ᵐ x ∂coupled k w, X₂ x ∈ SimpleLink.allSimple)
    {B : Set (ℕ → Curve × ℤ)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m))
      (X₁ ⁻¹' B ∩ {y | ∀ s : ℝ, Ray.live (around hWin Complex.I) y.1 s →
        Ray.fresh hWin Complex.I y.1 s}) := by
  letI : StandardBorelSpace (Curve × ℤ) := StandardBorelSpace.prod
  have hpos' : 0 < coupled k w (X₂ ⁻¹' (B ∩ SimpleLink.allSimple)) := by
    rw [measure_preimage_inter_of_ae hsimp₂]
    exact hpos
  obtain ⟨E, hE, hEsub, hEpos⟩ := RouteReader.positive_of_corridor_reader hk hR hlaw hharm
    hfits hw hmatch hcoord hX₁ hX₂ hS₀ hU₀ h10 h20 hS hU h1s h2s
    (hB.inter SimpleLink.measurableSet_allSimple) hpos'
  have hF := SimpleLink.ae_fresh_of_allSimple h22 hk m hgeo
  obtain ⟨Nt, hNt, hNtm, hNt0⟩ := exists_measurable_superset_of_null (ae_iff.1 hF)
  refine ⟨E \ Nt, hE.diff hNtm, fun y hy => ?_, ?_⟩
  · have hyE := hEsub hy.1
    have hyP : X₁ y ∈ SimpleLink.allSimple → ∀ s : ℝ, Ray.live (around hWin Complex.I) y.1 s →
        Ray.fresh hWin Complex.I y.1 s := by
      by_contra hc
      exact hy.2 (hNt hc)
    exact ⟨hyE.1, hyP hyE.2⟩
  · rw [measure_sdiff_null hNt0]
    exact hEpos

end RouteFresh

end IGBlueprint.Lib.N27_1
