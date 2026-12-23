import IGBlueprint.Lib.N77_3FinFix
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_9

/-!
# Node 77.3: the third clause for one disk follows from the third clause for two disks

`fix_of_wide`: take `G = B.outer` and `f = B.chart` in `thirdClause`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N17_2Chart (pt_zero_mem pole_mem)

/-- In its own chart the ribbon reads every access at its place. -/
theorem access_self {B : Ribbon} (hB : B.valid) {u : Sph} (hu : u ∈ closure half) {z : Sph} :
    Ribbon.access B B.chart u z ↔ z = u := by
  have h1 : InverseOn B.chart half ∘ B.chart =ᶠ[𝓝[half] u] id := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h2 : InverseOn B.chart half (B.chart x) ∈ half ∧ B.chart (InverseOn B.chart half (B.chart x)) = B.chart x :=
      Classical.epsilon_spec (⟨x, hx, rfl⟩ : ∃ y, y ∈ half ∧ B.chart y = B.chart x)
    exact hB.1.1.1.2.2.1.injOn h2.1 hx h2.2
  have h3 : Tendsto (InverseOn B.chart half ∘ B.chart) (𝓝[half] u) (𝓝 u) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' h1.symm
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  exact ⟨fun h => tendsto_nhds_unique h h3, fun h => by rw [h]; exact h3⟩

/-- The ribbon sits in its own outer part. -/
theorem sitsIn_self {B : Ribbon} (hB : B.valid) : Ribbon.sitsIn B B.chart B.outer := by
  refine ⟨hB.1, subset_rfl, (access_self hB pt_zero_mem).2 rfl, (access_self hB pole_mem).2 rfl, fun u hu z _ hz => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hB.1.1.1.2.2.1.mapsTo hx

/-- Real points go to the frontier. -/
theorem real_front {f : SphereMap} {U : Region} (hf : Extended f half U) (x : ℝ) : f (realPt x) ∈ frontier U := by
  have h1 := ArcNonconstancy.mapsTo_frontier (N60_1Fin.ext_symm hf)
    (show HydroBdry.T (realPt x) ∈ unitCircle by
      rw [N60_1Fin.T_real]; exact ⟨cis (N60_1Fin.ang x), mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), rfl⟩)
  simpa using h1

/-- Large real points are near infinity. -/
theorem real_far (s : Side) : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun r => N2_9.realPt_mem_closure_half _⟩
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_abs_atTop_atTop.congr fun r => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  cases s <;> simp [Side.sign]

/-- **The clause for one disk follows from the clause for two disks.** -/
theorem fix_of_wide {q : ℝ} (h : thirdClause q) : ThirdFix q := by
  intro B U I w v hB he hw hv hU hd hI hl hc
  obtain ⟨O, hO, rfl⟩ := hI
  have hsub : O ∩ frontier B.outer ⊆ U := hl.2.1
  have hex : B.exit ∈ O := by
    have := hl.1.1
    rwa [hB.2.2.2.2.2.2.1] at this
  refine h B B.outer U _ B.chart w v hB he (sitsIn_self hB) hw hv hU hd ⟨O, hO, ?_⟩ hl ?_ ?_
  · ext p; exact ⟨fun hp => ⟨⟨hp.1, hsub hp⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
  · have key : ∀ s : Side, ∀ᶠ r : ℝ in atTop, B.chart (realPt (s.sign * r)) ∈ U ∨ -2 < w.cum s r := fun s => ?_
    · filter_upwards [key .left, key .right] with r h1 h2 s
      cases s
      · exact h1
      · exact h2
    have h1 : Tendsto B.chart (𝓝[closure half] pole) (𝓝 B.exit) := by
      have := hB.1.1.2 pole pole_mem
      rw [← hB.1.2.2]; exact this
    filter_upwards [(h1.comp (real_far s)).eventually (hO.mem_nhds hex)] with r hr
    exact .inl (hsub ⟨hr, real_front hB.1.1 _⟩)
  · intro s r t hr ht hf ha
    have h1 := (access_self hB (N2_9.realPt_mem_closure_half _)).1 ha
    have h2 : s.sign * t = s.sign * r := by exact_mod_cast OnePoint.coe_injective h1
    have h3 : t = r := by cases s <;> simpa [Side.sign] using h2
    rw [h3]
    exact hc s r hr hf

end IGBlueprint.Lib.N77_3Fin
