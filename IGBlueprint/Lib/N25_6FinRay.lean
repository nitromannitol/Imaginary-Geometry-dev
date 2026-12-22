import IGBlueprint.S25InteriorData
import IGBlueprint.S22Data
import IGBlueprint.Lib.N25_6FinTopo
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N30_1ClockConsistency
import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N6_4FinCorr

/-!
# Node 25.6: a live ray in the half-plane never meets the frozen condition `Aimed`

A maximal ray in a proper window is recorded by compact exits, so every live prefix is a compact
subset of the window (`Walks.front`). In `Aimed` the target domain is the component of
`half \ front` at the real landing point. It surrounds the prefix, so it has no half-plane chart
(`not_aimed`). Hence the frozen 25.6 forces every interior ray to miss every prescribed finite
real point (`no_landing`), whatever the boundary heights are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

/-- The exact frozen statement of node 25.6. -/
def Frozen25_6 : Prop := type_of% @IGBlueprint.n25_6

/-- The exact frozen statement of node 22.1. -/
def Frozen22_1 : Prop := type_of% @IGBlueprint.n22_1

/-- The deterministic properties of a maximal ray used here. -/
structure Walks (V : Window) (γ : Ray) : Prop where
  nestedCl : ∀ i, closure (points (exhauster V i)) ⊆ points (exhauster V (i+1))
  atExit : ∀ n, (γ n).η (Ray.endTime V γ n) ∈ closure (points (exhauster V n))
  cons : Ray.consistent (exhauster V) γ
  geo : ∀ n, (γ n).geometricTo (Ray.endTime V γ n)
  inside : ∀ n, ∀ t ≤ Ray.endTime V γ n, (γ n).η t ∈ points V

section Law

variable {p : Seed} {V : Window} {m : ℂ → ℝ}

theorem exhausts_spec (h22 : Frozen22_1) (hp : p.good) (hV : properData V m) :
    Exhausts V (exhauster V) :=
  Classical.epsilon_spec (h22 p V m hp hV).2.1

theorem maximal_spec (h22 : Frozen22_1) (hp : p.good) (hV : properData V m) :
    Maximal p V m (exhauster V) (maximal p V m) :=
  Classical.epsilon_spec ((h22 p V m hp hV).2.2.1 _ (exhausts_spec h22 hp hV)).exists

theorem ae_walks (h22 : Frozen22_1) (hp : p.good) (hV : properData V m) :
    ∀ᵐ y ∂maximal p V m, Walks V y.1 := by
  have hE := exhausts_spec h22 hp hV
  have hM := maximal_spec h22 hp hV
  have hx : ∀ n, ∀ᵐ y ∂maximal p V m, (y.1 n).stoppedAt (exhauster V n) ∧
      (y.1 n).geometricTo (Ray.endTime V y.1 n) := by
    intro n
    have h1 : ExitPrescription p m (exhauster V n) (exitJoint p m (exhauster V n) V) :=
      Classical.epsilon_spec ((h22 p V m hp hV).1 _ (hE.1 n).1).1.exists
    have h2 := h1.2.1
    rw [← (hM.2.2 n).2] at h2
    filter_upwards [ae_of_ae_map (hM.2.2 n).1 h2] with y hy
    exact ⟨hy.1, hy.2.1.1⟩
  filter_upwards [ae_all_iff.2 hx, hM.2.1] with y hy hc
  have hat : ∀ n, (y.1 n).η (Ray.endTime V y.1 n) ∈ closure (points (exhauster V n)) := by
    intro n
    obtain ⟨-, h2, -⟩ := (hy n).1
    have hcont : ContinuousWithinAt (y.1 n).η (Iio (Ray.endTime V y.1 n)) (Ray.endTime V y.1 n) :=
      ((hy n).2.2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self
    exact hcont.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun s hs => h2 s hs
  refine ⟨fun i => (hE.1 i).2.2, hat, hc, fun n => (hy n).2, fun n t ht => ?_⟩
  have hcl : closure (points (exhauster V n)) ⊆ points V := (hE.1 n).1.2.2.2
  obtain ⟨-, h2, -⟩ := (hy n).1
  rcases ht.lt_or_eq with h | rfl
  · exact hcl (subset_closure (h2 t h))
  · exact hcl (hat n)

end Law

theorem Walks.nested {V : Window} {γ : Ray} (h : Walks V γ) (i : ℕ) :
    points (exhauster V i) ⊆ points (exhauster V (i+1)) := subset_closure.trans (h.nestedCl i)

theorem Walks.geo_at {V : Window} {γ : Ray} (h : Walks V γ) {t : ℝ} (ht : Ray.live V γ t) :
    (Ray.atClock V γ t).geometricTo t := N30_1SelectedCut.atClock_geometricTo ht h.geo

theorem Walks.inside_at {V : Window} {γ : Ray} (h : Walks V γ) {t : ℝ} (ht : Ray.live V γ t)
    {s : ℝ} (hs : s ≤ t) : (Ray.atClock V γ t).η s ∈ points V := by
  have hn := N30_1SelectedCut.selected_level_live ht
  have := h.inside _ s (hs.trans hn)
  change (γ (sInf {n | t ≤ Ray.endTime V γ n})).η (min t s) ∈ points V
  rwa [min_eq_right hs]

theorem points_around {U : Window} (hU : U ≠ ⊤) (z : ℂ) :
    points (around U z) = {w | w + z ∈ points U} := by
  unfold around
  rw [ite_eq_right hU]
  exact (IsOpen.preimage (continuous_id.add continuous_const) U.isOpen).interior_eq

theorem hWin_ne_top : (hWin : Window) ≠ ⊤ := by
  intro h
  have h1 : (0 : ℂ) ∈ (hWin : Set ℂ) := by rw [h]; trivial
  exact lt_irrefl (0 : ℝ) h1

theorem mem_around_hWin {z w : ℂ} : w ∈ points (around hWin z) ↔ w + z ∈ H := by
  rw [points_around hWin_ne_top]; rfl

/-- **Every live prefix in the half-plane is a nonempty compact subset of `H`.** -/
theorem Walks.front {z : ℂ} {γ : Ray} (hz : z ∈ H) (h : Walks (around hWin z) γ) {s : ℝ}
    (hs : Ray.live (around hWin z) γ s) :
    IsCompact (Ray.front hWin z γ s).finiteTrace ∧ (Ray.front hWin z γ s).finiteTrace ⊆ H ∧
      (Ray.front hWin z γ s).finiteTrace.Nonempty := by
  have hgeo := h.geo_at hs
  have hT := N30_1RayPrefix.finiteTrace_prefixTo_map hgeo z
  have he := N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  have hT' : (Ray.front hWin z γ s).finiteTrace =
      insert z ((fun t => (Ray.atClock (around hWin z) γ s).η t + z) '' Iic s) := hT
  have hsub : (Ray.front hWin z γ s).finiteTrace ⊆ H := by
    rw [hT']
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact hz
    · exact mem_around_hWin.1 (h.inside_at hs ht)
  refine ⟨?_, hsub, by rw [hT']; exact ⟨z, mem_insert _ _⟩⟩
  have hc : IsCompact (Ray.front hWin z γ s).trace := N19_2.isCompact_trace _
  have hp : pole ∉ (Ray.front hWin z γ s).trace := by
    dsimp only at he
    show pole ∉ (((Ray.atClock (around hWin z) γ s).prefixTo s).map (translate z)).trace
    rw [he, N15_3G1Cut.trace_ofRaw, N30_1PrefixParts.range_prefixRaw]
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty _ hw
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage' hc fun w hw => by
    have hne : w ≠ pole := by rintro rfl; exact hp hw
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨v, hv⟩

/-- **The frozen condition `Aimed` never holds.** -/
theorem not_aimed {k : ℝ} {z : ℂ} {γ : Ray} (hz : z ∈ H) (h : Walks (around hWin z) γ) {x s : ℝ}
    {F : SphereMap} {α : ℂ → ℝ} : ¬ Aimed k z γ x s F α := by
  rintro ⟨hf, hA, hF, -⟩
  obtain ⟨h1, h2, h3⟩ := h.front hz hf.1
  refine no_chart h1 h2 h3 (F := F) (A := F '' half) (x := x) ?_ hF.1 hF.2.2
  have : half \ pt '' (Ray.front hWin z γ s).finiteTrace =
      half \ (Ray.front hWin z γ s).trace := by
    ext u
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hn⟩
      exact ⟨⟨w, hw, rfl⟩, fun hu => hn ⟨w, hu, rfl⟩⟩
    · rintro ⟨hu, hn⟩
      exact ⟨hu, by rintro ⟨w, hw, rfl⟩; exact hn hw⟩
  rw [this]
  exact hA

theorem mean_spec {d : Steps} (hd : d.valid) :
    InteractingSLE.IsBoundedHarmonicExtension d.value (d.changes : Set ℝ) d.mean :=
  Classical.epsilon_spec ((InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension
    hd).imp fun _ h => h.1)

theorem proper_around {m : ℂ → ℝ} (hm : Harmonic H m) {z : ℂ} (hz : z ∈ H) :
    properData (around hWin z) fun u => m (u + z) := by
  have hP := points_around hWin_ne_top z
  have h0 : (0 : ℂ) ∈ points (around hWin z) := mem_around_hWin.2 (by rwa [zero_add])
  refine ⟨⟨⟨0, h0⟩, N30_2Around.zbAdmissible_translate z N6_4Fin.greenian_hWin.2 hP⟩, ?_, h0, ?_, ?_⟩
  · have : points (around hWin z) = (fun w => w + -z) '' H := by
      ext w
      rw [mem_around_hWin]
      constructor
      · intro h; exact ⟨w + z, h, by ring⟩
      · rintro ⟨v, hv, rfl⟩; rwa [neg_add_cancel_right]
    rw [this]
    exact ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _ (by fun_prop)
  · intro h
    have h1 : (-z) ∈ points (around hWin z) := by rw [h]; trivial
    rw [mem_around_hWin, neg_add_cancel] at h1
    exact lt_irrefl (0 : ℝ) h1
  · intro w hw
    exact N30_2Around.harmonicAt_comp_add_const (hm _ (mem_around_hWin.1 hw))

theorem good_flow {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  show (-2 : ℝ) < 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div]; linarith [hk.2]

/-- The law of the third clause of 25.6. -/
def law (k : ℝ) (d : Steps) (z : ℂ) : Measure (MaxPair (around hWin z)) :=
  maximal (.flow k 0 0) (around hWin z) fun u => d.mean (u + z)

theorem proper_steps {d : Steps} (hd : d.valid) {z : ℂ} (hz : z ∈ H) :
    properData (around hWin z) fun u => d.mean (u + z) := proper_around (mean_spec hd).1 hz

/-- **Consequence of the frozen 25.6.** Given 22.1, the frozen 25.6 says that no interior ray
lands at a prescribed finite real point, for all step heights and all variances below four. -/
theorem no_landing (h22 : Frozen22_1) (h : Frozen25_6) {k : ℝ} (hk : flowing k) {d : Steps}
    (hd : d.valid) {z : ℂ} (hz : z ∈ H) (x : ℝ) :
    ∀ᵐ y ∂law k d z, ¬ Ray.lands hWin z y.1 (realPt x) := by
  filter_upwards [(h k hk).2.2 d hd z hz x, ae_walks h22 (good_flow hk) (proper_steps hd hz)]
    with y h1 h2 hl
  obtain ⟨-, ⟨s, F, α, ha⟩, -⟩ := h1 hl
  exact not_aimed hz h2 ha

end IGBlueprint.Lib.N25_6Fin
