import IGBlueprint.Lib.N72_8FinTsrRun

/-!
# Node 72.8, `SeenReal`: the walk runs along the bank

`runs_of`: the walk runs along the curve up to a constant `n · 2π χ`, with a number `n` of full turns. `clear_of`: if `n = 0`, and the points of the tube over the line go to points of the
circle with one height, which are no marks, it is a clear walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField WalkTests Calibrated)
open IGBlueprint.Lib.N72_8Fin.Lnr (pl pl_valid)
open Goi (plane)

variable {W : Window} {A : ℝ → ℂ} {t a₀ η : ℝ} {v : Word} {Z : Stage} {h : HField} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {N : Set ℂ} {κ : ℝ → ℝ} {l r : ℝ}
  {s : Side} {τ : Tube} {b : Steps} {G : HField} {σ : ℝ → ℝ} {F : SphereMap} {p : ConeProfile} {x : DiskPair} {X : Curve} {S : WalkTests}

theorem pl_angle : ∀ i ∈ (pl s).drop 0, i.θ = s.θ + π - π := fun i hi => by
  obtain rfl := List.mem_singleton.1 hi
  show s.θ = s.θ + π - π
  ring

/-- **The walk runs along the curve, up to a constant.** -/
theorem runs_of (T : Tail (dual p.K) (shift (plane p x W) (s.θ * chi (dual p.K))) A t a₀ η v Z h Ψ α N κ l r) (B : Twin (dual p.K) s v Z h N (κ r) τ b G σ) (E : Ext τ N F)
    (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (hA : ∀ o ∈ Icc l r, X.run o = pt (A o)) (hG : G ∈ S b (pl s)) (hXs : X.Simple) (hXh : halfChord X)
    {t' : ℝ} (ht' : t' ∈ Ioo l r) (hX : X.run t' ∈ half) :
    ∃ n : ℤ, Calibrated (tf Ψ F) (fun z => ta α τ a₀ z + n * fullTurn) X (wlk (dual p.K) s b G) (Ioo l r) (Ioo ((σ ∘ κ) l) ((σ ∘ κ) r)) ∧
      ∀ D : Region, D ⊆ half → Inn.Runs (n * fullTurn * chi (dual p.K)) univ univ D p S x (s.θ + π) X l r := by
  obtain ⟨c1, c2, c3, -⟩ := go T B E
  obtain ⟨O, V, o1, o2, o3, -, o5, o6, o7, o8⟩ := pack T B E hA
  obtain ⟨f1, f2, f3, f4, -⟩ := tf_chart T B.good E hWH hWi
  have hlr : l ≤ r := (T.left.trans T.right).le
  have ml : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have mr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have mt := Ioo_subset_Icc_self ht'
  obtain ⟨g1, g2, -, -⟩ := N72_6Fin.Car.chart_facts f1 f2
  obtain ⟨n, hcal⟩ := Slr.calib_open (f := tf Ψ F) (a := ta α τ a₀) hXs hXh B.simple B.chord f1.1.1.2.2.1.injOn g2 g1 f4 T.low T.high c1 c2 c3 o7 ht'
    (o8 _ ⟨c2.monotoneOn ml mt mt.1, c2.monotoneOn mt mr mt.2⟩ (by rw [o7 t' mt]; exact hX))
  refine ⟨n, hcal, fun D hD => ⟨tf Ψ F '' half, tf Ψ F, fun z => ta α τ a₀ z + n * fullTurn, b, pl s, O, V, G, f1, f2, f3, subset_univ _,
    ⟨f4.1.add continuousOn_const, fun z hz => N27_3Fin.argOf_add_turn (f4.2 z hz) n⟩, B.valid, pl_valid, B.permits, o1, subset_univ _, o2, hG,
    tf_fld T B.good E hWH hWi B.fld o3 _, 0, Nat.zero_lt_one, pl_angle, 0, ⟨le_rfl, zero_le_one⟩, (σ ∘ κ) l, ⟨(c3 ml).1.le, (c3 ml).2.le⟩, (σ ∘ κ) r,
    ⟨c2.monotoneOn ml mr hlr, (c3 mr).2.le⟩, ?_, o5, o6, fun w hw h1 => o8 w hw (hD h1), hcal⟩⟩
  rw [Slr.take_none]; exact Slr.part_none B.chord.1

/-- **The clear walk.** -/
theorem clear_of (T : Tail (dual p.K) (shift (plane p x W) (s.θ * chi (dual p.K))) A t a₀ η v Z h Ψ α N κ l r) (B : Twin (dual p.K) s v Z h N (κ r) τ b G σ) (E : Ext τ N F)
    (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (hA : ∀ o ∈ Icc l r, X.run o = pt (A o)) (hG : G ∈ S b (pl s)) {ω : ℝ}
    (hη : η = ω + s.θ * chi (dual p.K) - chi (dual p.K) * a₀) (hN : ∀ z ∈ N, 0 ≤ z.im → ∀ q : ℝ, Ψ z = q → ¬p.realMark q ∧ p.coverHeight q = ω)
    (hcal : Calibrated (tf Ψ F) (ta α τ a₀) X (wlk (dual p.K) s b G) (Ioo l r) (Ioo ((σ ∘ κ) l) ((σ ∘ κ) r))) :
    N72_6Fin.Clear p S x (s.θ + π) X l r := by
  obtain ⟨c1, c2, c3, -⟩ := go T B E
  obtain ⟨O, V, o1, o2, o3, o4, o5, o6, o7, o8⟩ := pack T B E hA
  obtain ⟨f1, f2, f3, f4, -⟩ := tf_chart T B.good E hWH hWi
  have hlr : l ≤ r := (T.left.trans T.right).le
  have ml : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have mr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have hF := tf_fld T B.good E hWH hWi B.fld o3 0
  simp only [add_zero, zero_mul, N25_2Pin.shift_zero] at hF
  have y0 : ∀ y : ℝ, (0 : ℝ) ≤ (y : ℂ).im := fun y => by simp
  have hr : ∀ y q : ℝ, tf Ψ F (realPt y) = realPt q → ¬p.realMark q ∧ p.coverHeight q = ω := fun y q e => by
    obtain ⟨h1, h2⟩ := E.mem B.good (y0 y)
    exact hN _ h1 h2 q (OnePoint.coe_injective ((tf_pt E (y0 y)).symm.trans e))
  refine ⟨tf Ψ F '' half, tf Ψ F, ta α τ a₀, b, pl s, O, V, G, f1, f2, f3, f4, B.valid, pl_valid, B.permits, fun y hy q e _ => ?_, fun y q e h1 => absurd h1 (hr y q e).1, o4, o1, o2, hG, hF,
    0, Nat.zero_lt_one, pl_angle, 0, ⟨le_rfl, zero_le_one⟩, (σ ∘ κ) l, ⟨(c3 ml).1.le, (c3 ml).2.le⟩, (σ ∘ κ) r, ⟨c2.monotoneOn ml mr hlr, (c3 mr).2.le⟩, ?_, o5, o6, hcal⟩
  · obtain ⟨-, -, -, h1, h2⟩ := tf_real T B E hWH hy e
    refine ⟨h2, ?_⟩
    have h3 : ta α τ a₀ y = a₀ := ite_eq_right (by simp)
    rw [h3, (hr y q e).2]; linarith
  · rw [Slr.take_none]; exact Slr.part_none B.chord.1

end IGBlueprint.Lib.N72_8Fin.Tsn
