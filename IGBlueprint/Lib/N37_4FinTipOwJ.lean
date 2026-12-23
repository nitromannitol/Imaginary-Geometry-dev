import IGBlueprint.Lib.N37_4FinTipBrs
import IGBlueprint.Lib.N37_4FinTipVfm
import IGBlueprint.Lib.N28_2P2cCode
import IGBlueprint.Lib.N28_2P2cProj
import IGBlueprint.Lib.N28_2P3HlpTail
import IGBlueprint.Lib.N28_2P3HlpPhys

/-!
# Node 37.4: a ray after a rational time is read from the field in the charts of the indices

`own_joint`: for the exit law, almost surely the ray after the time of an index which fits is read from the field in the chart of the index.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Adm Good)
open IGBlueprint.Lib.N27_3Fin (rcdAt Rcd Hp)
open IGBlueprint.Lib.N27_3K2 (GoodR)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)

/-- The segment in the inlay of an index is a Borel function of the curve. -/
theorem Chx.Ok.exists_seg {i : Chx} (hi : i.Ok) : ∃ S : Curve → Curve, Measurable S ∧
    ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half → S c = i.seg c := by
  obtain ⟨β, hI⟩ := hi.inlay
  have hN := hi.valid₀
  have hO : points i.N₀.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hOo : IsOpen (points i.N₀.outer.inside) := i.N₀.outer.inside.isOpen
  have hF : Measurable ((points i.N₀.outer.inside).piecewise i.g fun _ => 0) :=
    ContinuousOn.measurable_piecewise (hi.g_diff.continuousOn.mono hO) continuousOn_const hOo.measurableSet
  have ha : Measurable ((points i.N₀.outer.inside).piecewise β fun _ => 0) :=
    ContinuousOn.measurable_piecewise (hI.lift.1.mono hO) continuousOn_const hOo.measurableSet
  obtain ⟨S, E, hS, -, hSE⟩ := N28_2P2c.exists_launch_code (Ω := Unit) (F := fun _ => (points i.N₀.outer.inside).piecewise i.g fun _ => 0)
    (arg := fun _ => (points i.N₀.outer.inside).piecewise β fun _ => 0) hN 1 (hF.comp measurable_snd) (ha.comp measurable_snd)
  refine ⟨fun c => S ((), c), hS.comp (measurable_const.prodMk measurable_id), fun c h0 hc => ?_⟩
  have hv : (launchOf .bare i.g β).valid i.N₀ := hI.valid hN (by rintro _ ⟨z, hz, rfl⟩; exact hi.chart.maps hz) ready_bare
  exact (hSE () _ hv (fun z hz => piecewise_eq_of_mem _ _ _ hz)
    fun z hz => piecewise_eq_of_mem _ _ _ (N4_1.middle_subset_outer hN hz)).1 c h0 hc

/-- The restriction of a field in new coordinates. -/
theorem restrict_view {U A : Window} (hA : A ≤ hWin) {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H (points U)) (hg : ContinuousOn g H) (h : Fld U) : restrictField A (pullAdd hWin f g h) = pullAdd A f g h := by
  rw [restrict_pull hA]
  have hAH : MapsTo (fun z : ℂ => z) (points A) (points hWin) := fun z hz => hA hz
  have hW := N4_1.points_hWin
  rw [N4_6FieldCompose.pullAdd_comp (V := hWin) (W := A) (g := fun z : ℂ => z) (b := fun _ => 0) (hW ▸ hd) (hW ▸ hi) (hW ▸ hm) (hW ▸ hg) differentiableOn_id (injOn_id _) hAH
    continuousOn_const h]
  exact N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => add_zero _

/-- The records at which the index `i` fits. -/
def FitR (ρ : ℝ) (V : Set ℂ) (i : Chx) : Set Rcd := {r | r ∈ GoodR ∧ r.2.geometricTo r.1 ∧ r.1 = i.s ∧ Fit ρ r.2 V i}

/-- **The field in the chart of an index is a Borel function** of the record and the field, for some choice of the branches. -/
theorem exists_fldIn {p : Seed} {V : Set ℂ} {U : Window} (hVU : V ⊆ points U) {i : Chx} (hi : i.Ok) :
    ∃ (Λ : FitR p.ρ V i → ℂ → ℂ) (α : FitR p.ρ V i → ℂ → ℝ), (∀ t, Brs (i.χ p.ρ t.1.2) (Λ t) (α t)) ∧
      Measurable fun q : FitR p.ρ V i × Fld U => fldIn p i.N₀ (i.χ p.ρ q.1.1.2) (Λ q.1) (α q.1) q.2 := by
  have hK : ∀ t : FitR p.ρ V i, N24_3Fin.Hull (t.1.2.trace i.s) := fun t => N24_3Fin.hull_trace t.2.2.1 t.2.2.2.1.ge
  obtain ⟨f, hf, hfe, -⟩ := N28_2P3.exists_phys (ρ := p.ρ) hi.pole i.E isOpen_univ (T := FitR p.ρ V i) fun y hy => ⟨hy.1, hy.2.1⟩
  have he : ∀ (t : FitR p.ρ V i), ∀ z ∈ H, f (t, i.g z) = i.χ p.ρ t.1.2 z := fun t z hz => by
    have h1 : i.g z ∈ Hp (N28_2P3.opn p.ρ i.r i.E t.1.2 t.1.1) := by rw [t.2.2.2.1]; exact t.2.2.2.2.g_hp hi hz
    rw [hfe t _ h1, t.2.2.2.1]; rfl
  have hg := fun t : FitR p.ρ V i => (t.2.2.2.2.χ_diff hi (hK t))
  have hj := fun t : FitR p.ρ V i => (t.2.2.2.2.χ_inj hi (hK t))
  have hm : ∀ t : FitR p.ρ V i, MapsTo (i.χ p.ρ t.1.2) H (points U) := fun t z hz => hVU (t.2.2.2.2.maps z (Or.inl hz))
  obtain ⟨Λ, α, 𝒳, h𝒳, hb⟩ := exists_view_family (S := FitR p.ρ V i) (Φ := fun t => i.χ p.ρ t.1.2) (G := univ) MeasurableSet.univ (U := U)
    (fun z hz => by
      have h1 : Measurable fun t : FitR p.ρ V i => i.χ p.ρ t.1.2 z := by
        have h2 : Measurable fun t : FitR p.ρ V i => f (t, i.g z) := hf.comp (measurable_id.prodMk measurable_const)
        exact (funext fun t => he t z hz : (fun t : FitR p.ρ V i => f (t, i.g z)) = _) ▸ h2
      exact h1.comp measurable_subtype_coe)
    (fun t _ => ⟨hg t, hj t, hm t, fun z hz => t.2.2.2.2.χ_ne hi (hK t) hz⟩) p 0
  have hB : ∀ t, Brs (i.χ p.ρ t.1.2) (Λ t) (α t) := fun t => ⟨(hb t trivial).1, (hb t trivial).2.1, (hb t trivial).2.2.1⟩
  refine ⟨Λ, α, hB, ?_⟩
  have hA : i.N₀.middle.inside ≤ hWin := N4_1.inside_le_hWin hi.valid₀.2.1
  have h1 : (fun q : FitR p.ρ V i × Fld U => fldIn p i.N₀ (i.χ p.ρ q.1.1.2) (Λ q.1) (α q.1) q.2) =
      fun q => pin p.q i.N₀.middle.inside (restrictField i.N₀.middle.inside (𝒳 q)) := funext fun ⟨t, k⟩ => by
    unfold fldIn
    congr 1
    rw [(hb t trivial).2.2.2 k]
    have h2 : (fun z => 0 * p.σ - p.A * (Λ t z).im - p.b * (Λ t z).re - p.σ * α t z) = brn p (Λ t) (α t) := funext fun z => by
      unfold brn; ring
    rw [h2, restrict_view hA (hg t) (hj t) (hm t) (hB t).cont]
  rw [h1]
  exact measurable_pin.comp ((N2_3R.measurable_restrictField hA).comp h𝒳)

end IGBlueprint.Lib.N37_4Fin
