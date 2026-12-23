import IGBlueprint.Lib.N14_1FinTrcRed

/-!
# Node 11.4 for models without returns: the backward comparison from strokes

The left test is taken with a free region `U` for the exterior parts. `ShortU lextS` is `Short` and `BwdU lextS` is `Bwd`.

* `StrokesB U k w`: for two right curves with the same record and each compact family of crossings the two laws are linked.
  This is the geometric part of the backward comparison.
* **`bwd_of_strokes`**: it gives `BwdU U k w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A region for the exterior parts, read from the numbers `σ`, `a`, the model and the box. -/
abbrev ExtRegion := ℝ → ℝ → Curve → EndBox → Region

/-- The left test with the region `U` for the exterior parts. -/
def ShortU (U : ExtRegion) (a σ : ℝ) (γ : End → Curve) (G : End → EndBox) (n : ℕ) : Set Curve :=
  {x | ∀ e, Pass (G e) (U σ a (turn e (γ e)) (G e)) (cen n e x) ∧
    ((G e).fromW (cen n e (reading n G x))).trace ⊆ lrec σ a (turn e (γ e)) (G e)}

theorem shortU_lextS (a σ : ℝ) (γ : End → Curve) (G : End → EndBox) (n : ℕ) : ShortU lextS a σ γ G n = Short a σ γ G n := rfl

/-- The backward comparison for the test with the region `U`. -/
def BwdU (U : ExtRegion) (k : ℝ) (w : Word) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (M : ℝ≥0∞) (N : ℕ), M ≠ ∞ ∧ ∀ n, N ≤ n →
      ∀ y ∈ RightT a θ n, ∀ y' ∈ RightT a θ n, Rgt y → Rgt y' → recR θ n y = recR θ n y' →
        ((lawL k w y).restrict (ShortU U a σ γ G n)).map (reading n G) ≤
          M • ((lawL k w y').restrict (ShortU U a σ γ G n)).map (reading n G)

theorem bwdU_lextS (k : ℝ) (w : Word) : BwdU lextS k w ↔ Bwd k w := Iff.rfl

/-- The crossing of the lower box. -/
def crB (n : ℕ) (G : End → EndBox) (x : Curve) : Curve := (G .bottom).crossing (cen n .bottom x)

/-- **The geometric part of the backward comparison.** The numbers are chosen before the level, the right curves and the
compact family `K` of crossings; the box data and the strokes may depend on everything. -/
def StrokesB (U : ExtRegion) (k : ℝ) (w : Word) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (δ B H : ℝ) (N m : ℕ) (r r₂ : Side → ℝ) (N₀ : ℕ),
      0 < δ ∧ 0 < B ∧ (∀ s, -2 < r s) ∧ (∀ s, -2 < r₂ s) ∧ ∀ n, N₀ ≤ n →
        ∀ y ∈ RightT a θ n, ∀ y' ∈ RightT a θ n, Rgt y → Rgt y' → recR θ n y = recR θ n y' →
          ∀ K : Set Curve, compactCurves K → (∀ c ∈ K, Crs (G .bottom) c) →
            Linked k δ B H N m r r₂
              (((lawL k w y).restrict (ShortU U a σ γ G n ∩ crB n G ⁻¹' K)).map (reading n G))
              (((lawL k w y').restrict (ShortU U a σ γ G n)).map (reading n G))

/-! ### The left curves are simple -/

theorem simple_cen {x : Curve} (hs : x.Simple) (n : ℕ) : (cen n .bottom x).Simple := by
  have h0 : Real.exp (-lev n .bottom) ≠ 0 := (Real.exp_pos _).ne'
  exact N7_4Fin.simple_map' hs (N61_1.continuous_dilation h0).continuousOn (N61_1.dilation_injective h0).injOn

/-- **The left curve given the right curve is simple.** -/
theorem lawL_simple {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) {y : Curve} (hy : Rgt y) :
    ∀ᵐ x ∂lawL k w y, x.Simple := by
  have hc := cfg_left hy
  set Φ := betweenChart (alongRay .left) y with hΦ
  obtain ⟨V, hV⟩ := hc.strip
  obtain ⟨hl, -⟩ := sw_spec (s := .left) hV hc.wall hw
  have hr : (sw .left w Φ).ready := N6_3Fin.ready_of_cum hl.1 fun s => hl.2 s 0 le_rfl
  have hs := N10_7Fin.ae_simple_sub (s := .left) hk hr fun z _ => by
    rw [sw_opp .left w Φ z]
    have := hk.2
    unfold avoid; linarith
  have hfm : AEMeasurable (fun c : Curve => c.map Φ) (chordal k (sw .left w Φ)) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hc.cont (hs.mono fun c h => h.2)
  rw [lawL_eq]
  refine (ae_map_iff hfm N4_5I.measurableSet_simple).2 ?_
  filter_upwards [hs] with c h
  exact N7_4Fin.simple_map' h.1 (hc.cont.mono h.2) (hc.inj.mono h.2)

/-! ### The reduction -/

theorem measurableSet_shortU {U : ExtRegion} (hU : ∀ σ a Γ G, IsOpen (U σ a Γ G)) (a σ : ℝ) (γ : End → Curve)
    {G : End → EndBox} (hG : ∀ e, (G e).valid) (n : ℕ) : MeasurableSet (ShortU U a σ γ G n) :=
  measurableSet_test hG (fun _ => hU _ _ _ _) (fun _ => isOpen_lrec _ _ _ _) n

/-- **The backward comparison from strokes.** -/
theorem bwd_of_strokes {U : ExtRegion} {k : ℝ} {w : Word} (hk : ordinary k)
    (hw : w.legal) (h : StrokesB U k w) : BwdU U k w := by
  obtain ⟨-, κ, hκ, hκL⟩ := kern hk hw
  obtain ⟨a₀, ha₀, h⟩ := h
  refine ⟨a₀, ha₀, fun a ha θ hθ hθ' γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hσ₀, h⟩ := h a ha θ hθ hθ' γ hγ G hG
  refine ⟨σ₀, hσ₀, fun σ hσ hσ' => ?_⟩
  obtain ⟨δ, B, H, N, m, r, r₂, N₀, hδ, hB, hr, hr₂, h⟩ := h σ hσ hσ'
  obtain ⟨M, hM, hL⟩ := linked_le (H := H) k δ B hk hδ hB N m r r₂ hr hr₂
  refine ⟨M, N₀, hM, fun n hn y hy y' hy' hR hR' e => ?_⟩
  have hGv : ∀ e, (G e).valid := fun e => (hG e).valid
  have : IsFiniteMeasure (lawL k w y) := by rw [← hκL y hR]; infer_instance
  refine exhaust (S := {c | Crs (G .bottom) c}) (cr := crB n G)
    (measurableSet_crs (hGv _)) ((N11_3Fin.meas_crossing (hGv _)).comp (measurable_cen n _)) (measurable_reading n hGv)
    ?_ fun K hK hKS => hL _ _ (h n hn y hy y' hy' hR hR' e K hK fun c hc => hKS hc)
  filter_upwards [lawL_simple hk hw hR] with x hx hxA
  exact (hxA .bottom).1.crs (hGv _) (simple_cen hx n)

/-- The step `Bwd` as it is typed now. -/
theorem bwd_typed {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) (h : StrokesB lextS k w) : Bwd k w :=
  (bwdU_lextS k w).1 (bwd_of_strokes hk hw h)

end IGBlueprint.Lib.N14_1FinTrc
