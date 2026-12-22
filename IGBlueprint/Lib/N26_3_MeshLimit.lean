import IGBlueprint.Lib.N26_3_MeshJets
import IGBlueprint.Lib.N76_1ApproxIdentity
import IGBlueprint.Lib.N76_1TestContinuity

/-! 26.3: ring meshes approximate every test function against every field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open scoped Distributions

theorem mesh_limit {U : Window} {z : ℕ → ℂ} (hd : denseList U z) (φ : Test U) :
    ∃ (d : ℕ → ℝ) (M : ∀ n, RingMesh U z φ (d n)),
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ g : Fld U, Tendsto (fun n => g (M n).approx) atTop (𝓝 (g φ)) := by
  set K : Set ℂ := insert (z 0) (tsupport (⇑φ)) with hKdef
  have hc : IsCompact K := IsCompact.insert φ.hasCompactSupport (z 0)
  have hne : K.Nonempty := insert_nonempty _ _
  have hp : tsupport (⇑φ) ⊆ K := subset_insert _ _
  have hKU : K ⊆ points U := insert_subset (hd.1 (mem_range_self 0)) φ.tsupport_subset
  obtain ⟨ρ, hρ, hL⟩ := hc.exists_cthickening_subset_open U.isOpen hKU
  set L := Metric.cthickening ρ K with hLdef
  set dd : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hdd
  set r : ℕ → ℝ := fun n => min (ρ / 2) (dd n) with hrr
  have hdd0 : ∀ n, 0 < dd n := fun n => by positivity
  have hr0 : ∀ n, 0 < r n := fun n => lt_min (by linarith) (hdd0 n)
  have hdt : Tendsto dd atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hdt (fun n => (hr0 n).le) (fun n => min_le_right _ _)
  choose a F hF hm hn using fun n => small_ring (hr0 n) (hdd0 n)
  have hb : ∀ n, Metric.cthickening (2 * r n) K ⊆ L := fun n => by
    refine Metric.cthickening_mono ?_ K
    have h : r n ≤ ρ / 2 := min_le_left _ _
    linarith
  choose M hMF hMs hMj using fun n =>
    mesh_jets hd hc hne hp hL (hdd0 n) (hb n) (hF n) (hm n) (hn n) n
  refine ⟨dd, M, hdd0, hdt, fun g => ?_⟩
  haveI : ∀ n, IsProbabilityMeasure (ringMeasure (F n)) := fun n => (ring_prob (hF n) (hm n) (hn n)).1
  have hLc : IsCompact L := hc.cthickening
  let LK : TopologicalSpace.Compacts ℂ := ⟨L, hLc⟩
  have hsφ : tsupport (⇑φ) ⊆ L := hp.trans (Metric.self_subset_cthickening K)
  let ψ : ContDiffMapSupportedIn ℂ ℝ (⊤ : ℕ∞) LK :=
    ⟨fun x => φ x, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsφ h)⟩
  let ψn : ℕ → ContDiffMapSupportedIn ℂ ℝ (⊤ : ℕ∞) LK := fun n =>
    ⟨fun x => (M n).approx x, (M n).approx.contDiff,
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hMs n h)⟩
  have hunif : ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ (LK : Set ℂ),
      dist (iteratedFDeriv ℝ i (ψn n) x) (iteratedFDeriv ℝ i ψ x) ≤ ε := by
    intro i ε hε
    have h1 := N76_1ApproxIdentity.uniform_jet (fun n => ringMeasure (F n)) hrt
      (fun n => (ring_prob (hF n) (hm n) (hn n)).2) (F := ⇑φ) φ.contDiff φ.hasCompactSupport
      i (half_pos hε)
    have h2 : Tendsto (fun n => dd n * ∫ y, |φ y|) atTop (𝓝 0) := by
      simpa using hdt.mul_const (∫ y, |φ y|)
    filter_upwards [h1, h2.eventually (ge_mem_nhds (half_pos hε)), eventually_ge_atTop i]
      with n hn1 hn2 hn3 x _
    have h3 := (hMj n i hn3 x).trans hn2
    have h4 := dist_triangle (iteratedFDeriv ℝ i (⇑(M n).approx) x)
      (iteratedFDeriv ℝ i (fun w => ∫ y, φ (w - y) ∂ringMeasure (F n)) x)
      (iteratedFDeriv ℝ i (⇑φ) x)
    show dist (iteratedFDeriv ℝ i (⇑(M n).approx) x) (iteratedFDeriv ℝ i (⇑φ) x) ≤ ε
    linarith [hn1 x]
  have h := N76_1TestContinuity.tendsto_pairing_of_uniform_jets (U := U) (K := LK) hL g
    (φ := ψn) (ψ := ψ) hunif
  have e1 : ∀ n, TestFunction.ofSupportedIn (show (LK : Set ℂ) ⊆ U from hL) (ψn n) = (M n).approx :=
    fun n => TestFunction.ext fun _ => rfl
  have e2 : TestFunction.ofSupportedIn (show (LK : Set ℂ) ⊆ U from hL) ψ = φ :=
    TestFunction.ext fun _ => rfl
  simp only [e1, e2] at h
  exact h

end IGBlueprint.Lib.N26_3
