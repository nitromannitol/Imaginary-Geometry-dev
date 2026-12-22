import IGBlueprint.Lib.ExtWangWuLevelArc
import IGBlueprint.Lib.ExtWangWuLevelAut
import IGBlueprint.Lib.N6_6Region

/-! # A pocket read in two charts

`m` is the inverse chart of a chamber `C`, `m'` the inverse chart of a smaller chamber, the image
of a pocket `p` of the curve `A` read by `m`. Then the pocket chart is `m⁻¹ ∘ m'` up to a scaling
(`chart_compare`), and another curve `B` read in both charts follows the pocket, with branch the
scaled reading of `B` by `m'` (`follow_pocket`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE

/-- `m` is an inverse chart from the closed half-plane whose interior image is `C`. -/
structure Room (m : ℂ → ℂ) (C : Set ℂ) : Prop where
  cont : ContinuousOn m Hbar
  inj : InjOn m Hbar
  conf : IsConformalBijection m H C

/-- `A'` is the reading of the curve `A` in the inverse chart `m`. -/
structure Reads (m : ℂ → ℂ) (A A' : ℝ≥0 → ℂ) : Prop where
  proper : InteractingSLE.Supp9B.IsProperCurve A'
  zero : A' 0 = 0
  time : ∃ k : ℝ≥0 → ℝ≥0, StrictMono k ∧ ∀ u, m (A' u) = A (k u)
  full : ∀ z ∈ Hbar, m z ∈ range A → z ∈ range A'

theorem Hbar_sub_H {z : ℂ} (hz : z ∈ H) : z ∈ Hbar := le_of_lt (show (0 : ℝ) < z.im from hz)

theorem real_mem_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := show (0 : ℝ) ≤ ((x : ℂ)).im by simp

theorem closure_H' : closure H = Hbar := Complex.closure_setOfPred_lt_im 0

theorem smul_mem_Hbar {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ Hbar) : (a : ℂ) * z ∈ Hbar := by
  show 0 ≤ ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg ha.le hz

theorem smul_mem_H {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ H) : (a : ℂ) * z ∈ H := by
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

theorem mem_trace_chordOf {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) {z : ℂ} :
    pt z ∈ (N15_1.chordOf hγ).trace ↔ z ∈ range γ := by
  have h := N15_1.chordOf_finiteTrace hγ
  exact ⟨fun hz => h ▸ hz, fun hz => by rw [← h] at hz; exact hz⟩

section Pocket

variable {X : Curve} {p : Pocket}

/-- The chart of a pocket is finite at finite points. -/
theorem chart_finite (hp : p.ofChord X) (hX : X.Simple) (hX1 : X.run 1 = pole) {z : ℂ}
    (hz : z ∈ Hbar) : p.chart (pt z) ≠ pole := by
  intro h
  have hzc : pt z ∈ closure half := N4_5.pt_mem_closure_half hz
  have hc : p.chart (pt z) ∈ closure (onSphere p.dom) := by
    rw [← N6_6Branch.closed_image hp]; exact mem_image_of_mem _ hzc
  rw [h] at hc
  rcases N6_6Region.closed_cases hp hc with ⟨w, -, hw⟩ | hb | ⟨t, ht, htp⟩
  · exact OnePoint.coe_ne_infty w hw
  · obtain ⟨x, -, hx⟩ := hp.2.2.2.2.2.1 hb
    exact OnePoint.coe_ne_infty (x : ℂ) hx
  · have ht1 : t = 1 := hX ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩ ⟨zero_le_one, le_rfl⟩
      (htp.trans hX1.symm)
    have hl : p.last = 1 := le_antisymm hp.2.2.1 (ht1 ▸ ht.2)
    have he : p.chart pole = pole := by rw [hp.2.2.2.2.1.1.2.2, hl, hX1]
    exact OnePoint.coe_ne_infty z
      (hp.2.2.2.2.1.2 hzc N4_5.pole_mem_closure_half (h.trans he.symm))

theorem chart_pt' (hp : p.ofChord X) (hX : X.Simple) (hX1 : X.run 1 = pole) {z : ℂ}
    (hz : z ∈ Hbar) : pt (localCoord p.chart z) = p.chart (pt z) :=
  N17_2Chart.pt_value (chart_finite hp hX hX1 hz)

theorem coord_mem_closure (hp : p.ofChord X) (hX : X.Simple) (hX1 : X.run 1 = pole) {z : ℂ}
    (hz : z ∈ Hbar) : pt (localCoord p.chart z) ∈ closure (onSphere p.dom) := by
  rw [chart_pt' hp hX hX1 hz, ← N6_6Branch.closed_image hp]
  exact mem_image_of_mem _ (N4_5.pt_mem_closure_half hz)

theorem coord_mem_Hbar (hp : p.ofChord X) (hX : X.Simple) (hX1 : X.run 1 = pole) {z : ℂ}
    (hz : z ∈ Hbar) : localCoord p.chart z ∈ Hbar :=
  N1_1.mem_closure_half (closure_mono ((N6_6Region.dom_in hp).trans sdiff_subset)
    (coord_mem_closure hp hX hX1 hz))

theorem coord_continuousOn (hp : p.ofChord X) (hX : X.Simple) (hX1 : X.run 1 = pole) :
    ContinuousOn (localCoord p.chart) Hbar := by
  intro z hz
  have h1 : ContinuousWithinAt (fun w : ℂ => p.chart (pt w)) Hbar z :=
    ContinuousWithinAt.comp (hp.2.2.2.2.1.1.1.2 (pt z) (N4_5.pt_mem_closure_half hz))
      OnePoint.continuous_coe.continuousWithinAt fun w hw => N4_5.pt_mem_closure_half hw
  exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => p.chart (pt w)) (x := z)
    (N4_5.continuousAt_value (chart_finite hp hX hX1 hz)) h1

theorem pole_notMem_dom (p : Pocket) : pole ∉ onSphere p.dom := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

theorem coord_conformal (hp : p.ofChord X) :
    IsConformalBijection (localCoord p.chart) H (points p.dom) := by
  have h := N17_2Chart.conformal (pole_notMem_dom p) hp.2.2.2.2.1
  have e : {w | pt w ∈ onSphere p.dom} = points p.dom := by
    ext w
    exact ⟨fun ⟨v, hv, he⟩ => OnePoint.coe_injective he ▸ hv, fun hw => ⟨w, hw, rfl⟩⟩
  rwa [e] at h

theorem dom_subset_H (hp : p.ofChord X) : points p.dom ⊆ H := fun _ hz =>
  (N9_8.dom_subset hp hz).1

theorem sign_cases (s : Side) : s.sign = 1 ∨ s.sign = -1 := by
  cases s
  · right; rfl
  · left; rfl

/-- **A pocket chart against the chart of the image chamber.** -/
theorem chart_compare {m m' : ℂ → ℂ} {C : Set ℂ} {A A' : ℝ≥0 → ℂ} (hm : Room m C)
    (rA : Reads m A A') (hX : X = N15_1.chordOf rA.proper) (hp : p.ofChord X)
    (hm' : Room m' (m '' points p.dom)) (hs : ∀ x : ℝ, 0 < p.side.sign * x → m' x ∉ range A)
    (ho : ∀ x : ℝ, ¬ 0 < p.side.sign * x → m' x ∈ range A) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Hbar, m (localCoord p.chart z) = m' (a * z) := by
  have hXs : X.Simple := hX ▸ N15_1.chordOf_simple rA.proper
  have hX1 : X.run 1 = pole := by rw [hX]; exact N15_1.run_one' rA.proper
  set G := localCoord p.chart with hG
  have hGc := coord_conformal hp
  have hmp : IsConformalBijection m (points p.dom) (m '' points p.dom) :=
    ⟨hm.conf.1.mono (dom_subset_H hp), (hm.conf.2.injOn.mono (dom_subset_H hp)).bijOn_image⟩
  have hinv := isConformalBijection_invFunOn QuantumZipper.isOpen_H hm'.conf
  set φ : ℂ → ℂ := Function.invFunOn m' H ∘ (m ∘ G) with hφ
  have hφc : IsConformalBijection φ H H :=
    isConformalBijection_comp hinv (isConformalBijection_comp hmp hGc)
  have hval : ∀ z ∈ H, m' (φ z) = m (G z) := fun z hz =>
    (Function.invFunOn_pos (hm'.conf.2.surjOn (mem_image_of_mem m (hGc.2.mapsTo hz)))).2
  have hmG : ContinuousOn (fun z => m (G z)) Hbar :=
    hm.cont.comp (coord_continuousOn hp hXs hX1) fun z hz => coord_mem_Hbar hp hXs hX1 hz
  obtain ⟨a, ha, hab⟩ := aut_scale hφc (sign_cases p.side) (by
    intro x y hx hlim
    have hne : (𝓝[H] (x : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_H']; exact real_mem_Hbar x
    have h1 : Tendsto (fun z => m' (φ z)) (𝓝[H] (x : ℂ)) (𝓝 (m' y)) := by
      refine (hm'.cont (y : ℂ) (real_mem_Hbar y)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      exact eventually_nhdsWithin_of_forall fun z hz => Hbar_sub_H (hφc.2.mapsTo hz)
    have h2 : Tendsto (fun z => m' (φ z)) (𝓝[H] (x : ℂ)) (𝓝 (m (G x))) := by
      have h3 := ((hmG (x : ℂ) (real_mem_Hbar x)).mono (fun z hz => Hbar_sub_H hz :
        H ⊆ Hbar)).tendsto
      exact h3.congr' (eventually_nhdsWithin_of_forall fun z hz => (hval z hz).symm)
    have hxy : m' y = m (G x) := tendsto_nhds_unique h1 h2
    have hGx : pt (G x) = p.chart (realPt x) := chart_pt' hp hXs hX1 (real_mem_Hbar x)
    constructor
    · intro hpos
      by_contra hc
      have h4 := ho y hc
      rw [hxy] at h4
      have h5 := rA.full _ (coord_mem_Hbar hp hXs hX1 (real_mem_Hbar x)) h4
      have h6 : p.chart (realPt x) ∈ X.trace := by
        rw [← hGx, hX]; exact (mem_trace_chordOf rA.proper).2 h5
      exact disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_, ⟨x, hpos, rfl⟩, rfl⟩ h6
    · intro hpos
      by_contra hc
      have hopp : x ∈ p.side.opp.ray := by
        rcases N4_5H.ray_cases p.side hx with h | h
        · exact absurd h hc
        · exact h
      have h4 : p.chart (realPt x) ∈ (p.arc X).openTrace := by
        rw [← hp.2.2.2.2.2.2.2.1]; exact ⟨_, ⟨x, hopp, rfl⟩, rfl⟩
      have h5 : pt (G x) ∈ X.trace := by
        rw [hGx]; exact N9_8.openTrace_part_subset X _ _ h4
      rw [hX] at h5
      obtain ⟨u, hu⟩ := (mem_trace_chordOf rA.proper).1 h5
      obtain ⟨k, -, hk⟩ := rA.time
      refine hs y hpos ?_
      rw [hxy, ← hu, hk]
      exact mem_range_self _)
  refine ⟨a, ha, ?_⟩
  have h1 : EqOn (fun z => m (G z)) (fun z => m' ((a : ℂ) * z)) H := fun z hz => by
    show m (G z) = m' ((a : ℂ) * z)
    rw [← hval z hz, hab z hz]
  have h2 : ContinuousOn (fun z => m' ((a : ℂ) * z)) Hbar :=
    hm'.cont.comp (by fun_prop) fun z hz => smul_mem_Hbar ha hz
  exact h1.of_subset_closure hmG h2 (fun z hz => Hbar_sub_H hz) closure_H'.symm.subset

end Pocket

end IGBlueprint.Lib.ExtWangWuLevel
