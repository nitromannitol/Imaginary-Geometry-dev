import IGBlueprint.Lib.N30_1FinFamily
import IGBlueprint.Lib.N30_1FinClose
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.Lib.N23_1StationaryLawLift

/-!
# The interior rays of one field, without independence

Almost surely all the rays, up to any live times, are whole-plane rays in pairs which obey the pair rule. This is
`ae_family` of node 30.1; its proof does not use the independence of the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV.OneSidedRays

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N30_1Fin

/-- The logarithm of the ray about its start is a simple curve. -/
def SimpleLift (e : PlaneRay) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t

theorem ae_rays {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (z : Fin q → ℂ) (θ : Fin q → ℝ) (γ : Fin q → Ω → Ray)
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) :
    ∀ᵐ x ∂P, ∀ T : Fin q → ℝ, (∀ i, Ray.live (around hWin (z i)) (γ i x) (T i)) →
      ∃ e : Fin q → PlaneRay, (∀ i, Nice (e i)) ∧ (∀ i j, PairRule (pos (e i) (z i)) (pos (e j) (z j))) ∧
        (∀ i, ∀ r ≤ T i, (e i).η r = Lib.N25_6Fin.posAt (around hWin (z i)) (γ i x) r) ∧
        (∀ i, SimpleLift (e i)) ∧ ∀ i j, {c : ℝ × ℝ |
          Lib.N29_11Fin.XP (pos (e j) (z j)) (pos (e i) (z i)) c.1 c.2}.Subsingleton := by
  have hp : (Seed.flow k 0 0).good := Lib.N25_6.ordinary_seed_good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have h27 : Frozen27_5 := @Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := @Lib.N28_2Proof.n28_2
  let d : Survey q := ⟨.proper hWin b.mean, .flow k 0 0, z, θ⟩
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good @h27 h28 hp hq
  have hG := planeGraph_of @h27 h28 hp hq
  have hpairs := ae_pairs rules h27 h28 d hp hq (Or.inl rfl) hF
  have h29 : Lib.N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  have hsl : ∀ᵐ y ∂entrance (Seed.flow k 0 0), SimpleLift y.1 := by
    have h1 := Lib.N23_1.ae_simple_logLift_rayLaw hp hq
    rw [← N24_5.Closed.map_fst_entrance hp] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hsl' : ∀ᵐ g ∂plaw (Seed.flow k 0 0), ∀ i, SimpleLift (rp F (z i) (θ i) g) :=
    ae_all_iff.2 fun i => ae_read hp hF (z i) (θ i * (Seed.flow k 0 0).σ) (Q := fun y => SimpleLift y.1) hsl
  have hfew : ∀ᵐ g ∂plaw (Seed.flow k 0 0), ∀ i j, {c : ℝ × ℝ | Lib.N29_11Fin.XP
      (pos (rp F (z j) (θ j) g) (z j)) (pos (rp F (z i) (θ i) g) (z i)) c.1 c.2}.Subsingleton :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      Lib.N29_11Fin.ae_few h27 h28 h29 hk hF (θ j) (θ i) (z j) (z i)
  have hQ : ∀ᵐ g ∂plaw (Seed.flow k 0 0), (∀ i, Nice (rp F (z i) (θ i) g)) ∧
      (∀ i j, PairRule (pos (rp F (z i) (θ i) g) (z i)) (pos (rp F (z j) (θ j) g) (z j))) ∧
      (∀ i, SimpleLift (rp F (z i) (θ i) g)) ∧ ∀ i j, {c : ℝ × ℝ | Lib.N29_11Fin.XP
        (pos (rp F (z j) (θ j) g) (z j)) (pos (rp F (z i) (θ i) g) (z i)) c.1 c.2}.Subsingleton := by
    filter_upwards [ae_all_iff.2 fun i => ae_rp_nice hp hq hF (z i) (θ i), hpairs, hsl', hfew]
      with g a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  obtain ⟨hHG, hHt, hHc, -⟩ := Lib.N43_1Fin.half_greenian
  have hm : Harmonic (points hWin) b.mean := (Lib.N42_1WordField.steps_mean_spec hb).1
  have hh' : HasLawOn P h (gffLaw hWin b.mean) := hlaw
  filter_upwards [ae_proper (γ := fun x i => γ i x) hp hq hG hF hHG hHt hHc hm hh' hγ (Q := fun e =>
    (∀ i, Nice (e i)) ∧ (∀ i j, PairRule (pos (e i) (z i)) (pos (e j) (z j))) ∧ (∀ i, SimpleLift (e i)) ∧
      ∀ i j, {c : ℝ × ℝ | Lib.N29_11Fin.XP (pos (e j) (z j)) (pos (e i) (z i)) c.1 c.2}.Subsingleton) hQ] with x hx
  intro T hT
  obtain ⟨e, ⟨h4, h5, h7, h8⟩, h6⟩ := hx.2 T hT
  exact ⟨e, h4, h5, h6, h7, h8⟩

end IGBlueprint.PrintedIV.OneSidedRays
