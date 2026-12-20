import IGBlueprint.Lib.N29_1BankPairing
import IGBlueprint.Lib.N29_1HistoryTransition
import IGBlueprint.Lib.N29_1CutExteriorStep
import IGBlueprint.Lib.N29_1TestSupportMeas
import IGBlueprint.Lib.N29_1TransportTest

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal Classical

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The support check for transport of a fixed old bank into the later
punctured disk, together with the unit mass of the two tests. -/
def historyBankReady (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) (h : History) : Prop :=
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  let ψ := bankTest (hCap (2*radius b)) (bumpIn (unmarkedAnchorInterval (radius b) (anchor b))) n
  let o := PlaneTurn.before (historyW h s) (historyV h s) p.ρ (target a) (radius a) (anchor a)
  mass φ = 1 ∧ mass ψ = 1 ∧ o.f '' tsupport (φ : ℂ → ℝ) ⊆ historyInverse s T h '' points punctured

/-- The readout at any history is an injective holomorphic inverse map on the
punctured disk, since its driving path is the continuously decoded path. -/
theorem historyInverse_punctured (s : ℝ) (T : ℝ≥0) (h : History) :
    DifferentiableOn ℂ (historyInverse s T h) (points punctured) ∧
      InjOn (historyInverse s T h) (points punctured) ∧
      MapsTo (historyInverse s T h) (points punctured) (points punctured) := by
  let W := historyTransition s T h
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (W.continuous.comp continuous_real_toNNReal).continuousOn
  obtain ⟨hd,hi,hm⟩ := radialInv_punctured hW
  have he : EqOn (historyInverse s T h) (radialInv W T) (points punctured) := by
    intro z hz
    rw [PlaneTurn.points_punctured] at hz
    have hzD : z ∈ D := hz.1
    rw [historyInverse,if_pos hzD]
  exact ⟨hd.congr he,fun u hu v hv h => hi hu hv ((he hu).symm.trans (h.trans (he hv))),
    fun z hz => (he hz).symm ▸ hm hz⟩

theorem measurableSet_historyBankReady (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) :
    MeasurableSet {h | historyBankReady p s t T a b n h} := by
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  let ψ := bankTest (hCap (2*radius b)) (bumpIn (unmarkedAnchorInterval (radius b) (anchor b))) n
  let f := fun h : History => (PlaneTurn.before (historyW h s) (historyV h s) p.ρ (target a) (radius a) (anchor a)).f
  let g := historyInverse s T
  have hfc (h : History) : ContinuousOn (f h) (tsupport (φ : ℂ → ℝ)) :=
    (PlaneTurn.opening_chart (historyW h s) (historyV h s) p.ρ (target a) (radius a) (anchor a)
      (opening_parameters a).1 (opening_parameters a).2.1).1.continuousOn.mono φ.tsupport_subset
  have hfm (z : ℂ) : Measurable fun h : History => f h z := by
    change Measurable fun h : History => cis (historyW h s)*star (target a)/(target a)*(z-target a)/(z-star (target a))
    exact ((((N21_2.continuous_cis.measurable.comp (measurable_historyW s)).mul_const _).div_const _).mul_const _).div_const _
  have hG := historyInverse_punctured s T
  have hm := measurableSet_image_subset_chartImage (K := tsupport (φ : ℂ → ℝ)) (V := punctured)
    φ.hasCompactSupport hfc (fun z _ => hfm z) (fun h => (hG h).1) (fun h => (hG h).2.1)
    (fun z _ => (measurable_pi_apply z).comp (measurable_historyInverse s T))
  have he : {h | historyBankReady p s t T a b n h} =
      {h : History | mass φ = 1 ∧ mass ψ = 1} ∩ {h | f h '' tsupport (φ : ℂ → ℝ) ⊆ g h '' points punctured} := by
    ext h
    simp only [historyBankReady,φ,ψ,f,g,mem_setOf_eq,mem_inter_iff,and_assoc]
  rw [he]
  exact (MeasurableSet.const _).inter hm

/-- The earlier test expressed in the later chart can be compared to the
later bank test. If the mass or support condition fails the comparison test
is zero. Every comparison test therefore has mass zero. -/
def historyBankDifferenceFixed (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) (h : History) : Test punctured :=
  if historyBankReady p s t T a b n h then
    puncturedBankTest (historyW h t) (historyV h t) p.ρ b n-
      transferredTest punctured (historyInverse s T h) (puncturedBankTest (historyW h s) (historyV h s) p.ρ a n)
  else 0

theorem historyBankDifferenceFixed_spec {p : Seed} {s t : ℝ} {T : ℝ≥0} {a b : OpeningCode} {n : ℕ} {h : History}
    (hr : historyBankReady p s t T a b n h) :
    let G := historyInverse s T h
    let ψ := puncturedBankTest (historyW h s) (historyV h s) p.ρ a n
    let ψ' := transferredTest punctured G ψ
    (∀ z, ψ' z = (points punctured).indicator (fun w => ‖deriv G w‖^2*ψ (G w)) z) ∧
    mass ψ' = 1 := by
  intro G ψ ψ'
  have hS : tsupport (ψ : ℂ → ℝ) ⊆ G '' points punctured :=
    (diskBankTest_support (historyW h s) (historyV h s) p.ρ a n).trans hr.2.2
  have hU : Bornology.IsBounded (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact Metric.isBounded_ball.subset diff_subset
  obtain ⟨hd,hi,hm⟩ := historyInverse_punctured s T h
  have hspec := transferredTest_spec hU hd hi hm ψ hS
  have hmass : mass ψ = 1 := (bankPush_pairing (historyW h s) (historyV h s) p.ρ p.q p.b a n).2.2.trans hr.1
  exact ⟨hspec.1,hspec.2.1.trans hmass⟩

theorem historyBankDifferenceFixed_mass_zero (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) (h : History) :
    mass (historyBankDifferenceFixed p s t T a b n h) = 0 := by
  unfold historyBankDifferenceFixed
  split_ifs with hr
  · obtain ⟨hval,hm⟩ := historyBankDifferenceFixed_spec hr
    let ψ := puncturedBankTest (historyW h t) (historyV h t) p.ρ b n
    let ψ' := transferredTest punctured (historyInverse s T h) (puncturedBankTest (historyW h s) (historyV h s) p.ρ a n)
    have hm' : mass ψ = 1 := (bankPush_pairing (historyW h t) (historyV h t) p.ρ p.q p.b b n).2.2.trans hr.2.1
    change (∫ z, ψ z-ψ' z) = 0
    rw [integral_sub (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
      (ψ'.continuous.integrable_of_hasCompactSupport ψ'.hasCompactSupport)]
    change mass ψ-mass ψ' = 0
    rw [hm',hm,sub_self]
  · simp [mass]

theorem measurable_historyInverse_derivative (s : ℝ) (T : ℝ≥0) (z : ℂ) (hz : z ∈ points punctured) :
    Measurable fun h : History => deriv (historyInverse s T h) z := by
  have he : (fun h : History => deriv (historyInverse s T h) z) = fun h => derivativeRead (historyInverse s T h) z := funext fun h =>
    (derivativeRead_eq ((historyInverse_punctured s T h).1.differentiableAt (punctured.isOpen.mem_nhds hz))).symm
  rw [he]
  exact (measurable_derivativeRead z).comp (measurable_historyInverse s T)

theorem measurable_eval_at_measurable {Ω : Type} [MeasurableSpace Ω]
    (f : Ω → ℂ → ℝ) (hc : ∀ ω, Continuous (f ω)) (hm : ∀ z, Measurable fun ω => f ω z)
    (g : Ω → ℂ) (hg : Measurable g) : Measurable fun ω => f ω (g ω) := by
  have hF : Measurable (fun p : ℂ × Ω => f p.2 p.1) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact hF.comp (hg.prodMk measurable_id)

set_option maxHeartbeats 400000 in
/-- Every evaluation of the comparison test is measurable in the recorded
history. The support event is Borel and the inverse derivative is read at
interior points by the existing derivative readout. -/
theorem measurable_historyBankDifferenceFixed (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) (z : ℂ) :
    Measurable fun h => historyBankDifferenceFixed p s t T a b n h z := by
  by_cases hz : z ∈ points punctured
  · let G := historyInverse s T
    let ψ := fun h => puncturedBankTest (historyW h s) (historyV h s) p.ρ a n
    let ψt := fun h => puncturedBankTest (historyW h t) (historyV h t) p.ρ b n
    have hψ (w : ℂ) : Measurable fun h => ψ h w := measurable_diskBankTest (measurable_historyW s) (measurable_historyV s) p.ρ a n w
    have hψt : Measurable fun h => ψt h z := measurable_diskBankTest (measurable_historyW t) (measurable_historyV t) p.ρ b n z
    have hgEval : Measurable (fun h : History => G h z) :=
      (measurable_pi_apply z).comp (measurable_historyInverse s T)
    have hψG : Measurable (fun h : History => ψ h (G h z)) :=
      measurable_eval_at_measurable (fun h (u : ℂ) => ψ h u) (fun h => (ψ h).continuous) hψ (fun h => G h z) hgEval
    have hd : Measurable fun h => deriv (G h) z := measurable_historyInverse_derivative s T z hz
    have he (h : History) : historyBankDifferenceFixed p s t T a b n h z =
        if historyBankReady p s t T a b n h then ψt h z-‖deriv (G h) z‖^2*ψ h (G h z) else 0 := by
      unfold historyBankDifferenceFixed
      split_ifs with hr
      · have hh := (historyBankDifferenceFixed_spec hr).1 z
        rw [indicator_of_mem hz] at hh
        change ψt h z-(transferredTest punctured (G h) (ψ h)) z = _
        rw [hh]
      · rfl
    simp_rw [he]
    exact Measurable.ite (measurableSet_historyBankReady p s t T a b n) (hψt.sub ((hd.norm.pow_const 2).mul hψG)) measurable_const
  · have he (h : History) : historyBankDifferenceFixed p s t T a b n h z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hz ((historyBankDifferenceFixed p s t T a b n h).tsupport_subset hs))
    simp_rw [he]
    exact measurable_const

end IGBlueprint.Lib.N29_1
