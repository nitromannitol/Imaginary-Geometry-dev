import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.Marks
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.RMkFlow
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.CompactExits
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData













/-! # Root of the piece `Domination` of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports.
`DiskLimit` and `Domination` are word for word the statements of `board2/lead/pieces/P23_domination.lean`.

Paper, IG.tex l.36924 and after. The stubs of the cuts are pieces of one path from 0. It is read with
its passive marks up to the exit of a small window `V`; with the windowed field it is the exit pair of
the whole-plane path with drift `c`; uniqueness of the exit pair (node 22.1) then gives domination. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The pieces -/

/-- PIECE `DiskLimit` (word for word the skeleton). -/
def DiskLimit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, StrictMono s → Tendsto s atTop atTop →
    ∀ (c : ℝ) (P : Measure (markedHistory M)), IsProbabilityMeasure P →
    (∀ n, Conditional P (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) →
    (∀ᵐ x ∂P, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) →
    (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) →
    HasLawOn P (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0}))))

/-- PIECE `StubExit` (deterministic). The stub of a cut of given modulus leaves a window around 0 that
depends only on the outer observation and the modulus, and it does so after a time on which the whole
path is still in a disk inside that window. -/
def StubExit : Prop :=
  ∀ M : OuterObservation, M.good → ∀ σ : ℝ, 0 < σ →
    ∃ (V : Window) (δ t₂ : ℝ), exitWindow V (win (pt ⁻¹' M.region)) ∧ 0 < δ ∧
      Metric.closedBall 0 δ ⊆ points V ∧
      ∀ I : AnnularCut, I.marked → I.outer = M → I.modulus = σ →
      ∀ e : PlaneRay, e.geometricTo I.time → I.stub = e.prefixTo I.time →
        t₂ ≤ I.time ∧ (∀ s ≤ t₂, ‖e.η s‖ ≤ δ) ∧ ∃ s ≤ I.time, e.η s ∉ points V

/-- PIECE `CanonicalReading`. The path of the chosen ray, up to its exit of `V`, can be read
measurably from the history together with a lifted driver and the passive separator. -/
def CanonicalReading : Prop :=
  ∀ M : OuterObservation, M.good → ∀ V : Window, exitWindow V (win (pt ⁻¹' M.region)) →
    ∀ P : Measure (markedHistory M), IsProbabilityMeasure P →
    (∀ᵐ x ∂P, (x.1 0).marked ∧ (x.1 0).outer = M ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
    ∃ a : markedHistory M → PlaneRay, AEMeasurable a P ∧
      ∀ᵐ x ∂P, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        ∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s

/-- PIECE `ExitField` (the core). On almost every fibre with the disk limit, the path read as above is,
with a field made from the history, the exit pair of the whole-plane path with drift `c`. -/
def ExitField (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (G : markedHistory M → ExitPair (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ AEMeasurable G (L c) ∧
        (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧
        ExitPrescription (p.seed c) m V ((L c).map G)

/-- PIECE `Domination` (word for word the skeleton). -/
def Domination (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ, ∃ t₀ : ℝ, ∀ t ≤ t₀,
      AEMeasurable (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) (L c) ∧
      (L c).map (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) ≪
        (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

/-! ## The last step: from the exit pair to domination -/

theorem ae_bind_fibre {Y : Type} [MeasurableSpace Y] (ζ : Measure ℝ) (L : Kernel ℝ Y) {P : Y → Prop}
    (h : ∀ᵐ x ∂ζ.bind L, P x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, P x := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN L.aemeasurable, lintegral_eq_zero_iff (L.measurable_coe hN)] at h0
  filter_upwards [h0] with c hc
  exact ae_iff.2 (measure_mono_null hsub hc)

theorem rho_gt (p : PairParameters) (hp : p.good) : -2 < p.ρ := by
  have hl : 0 < lam p.q := by
    show 0 < Real.pi / Real.sqrt p.q
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hl
  have h2 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  unfold PairParameters.ρ PairParameters.left PairParameters.right
  linarith

theorem prefixTo_congr {e f : PlaneRay} {t : ℝ} (h : ∀ s ≤ t, e.η s = f.η s) :
    e.prefixTo t = f.prefixTo t := by
  refine N17_2Chart.ofFun_congr fun u => ?_
  by_cases hu : (u : ℝ) ≤ 0
  · simp [hu]
  · have hlog : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos u.2.1 u.2.2
    simp only [hu, ite_false]
    rw [h _ (by linarith)]

/-- The exit law is dominated by the path law, for the stopped trace at an early time. -/
theorem exit_dominated (p : Seed) (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {δ t₂ t : ℝ} (ht : t ≤ t₂) (hball : Metric.closedBall 0 δ ⊆ points V)
    (hnear : ∀ᵐ y ∂J, ∀ s ≤ t₂, ‖y.1.η s‖ ≤ δ)
    (hzero : ∀ᵐ y ∂J, Tendsto y.1.η atBot (𝓝 0)) :
    (∀ᵐ y ∂J, y.1 ∈ N22_1Fin.Starts) ∧
      J.map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) ≪
        p.rayLaw.map (fun e => e.prefixTo t) := by
  obtain ⟨J', hJ', Ω, mΩ, _, _, ν, _, _, Φ, g, hΦ, hg, _, hνJ, hac, hwit⟩ :=
    N22_1.exists_proper_exit_full_witness p hp hU hV
  have hJJ : J = J' := (N22_1.local_exit_unique p hp hU hV).unique hJ hJ'
  have hJm : J = ν.map Φ := hJJ.trans hνJ.symm
  subst hJm
  -- the path law
  have hray : ∀ᵐ e ∂p.rayLaw, e ∈ N22_1Fin.Good ∧ ∀ T, e.geometricTo T := by
    have hlaw : PlaneLaw p.q p.ρ p.μ p.rayLaw :=
      Classical.epsilon_spec (N20_0.exists_planeLaw (μ := p.μ) hp.1 hp.2)
    filter_upwards [hlaw.2.1] with e he
    have hU' : Continuous e.U := continuous_iff_continuousAt.2 fun s =>
      (he.1 (s + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
    have hη : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
      (he.1 (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
    exact ⟨⟨hU', hη, he.2.1⟩, he.1⟩
  have hgω : ∀ᵐ ω ∂ν, g ω ∈ N22_1Fin.Good ∧ ∀ T, (g ω).geometricTo T :=
    ae_of_ae_map hg.aemeasurable (hac.ae_le hray)
  have hstop : ∀ᵐ ω ∂ν, (Φ ω).1.stoppedAt V :=
    ae_of_ae_map hΦ.aemeasurable (hJ.2.1.mono fun y hy => hy.1)
  have hnearQ : ∀ᵐ ω ∂ν, ∀ q : ℚ, (q : ℝ) ≤ t₂ → ‖(Φ ω).1.η q‖ ≤ δ := by
    refine ae_all_iff.2 fun q => ?_
    exact ae_of_ae_map hΦ.aemeasurable (hnear.mono fun y hy => hy q)
  have hzeroω : ∀ᵐ ω ∂ν, Tendsto (Φ ω).1.η atBot (𝓝 0) :=
    ae_of_ae_map hΦ.aemeasurable hzero
  have key : ∀ᵐ ω ∂ν, (Φ ω).1 ∈ N22_1Fin.Starts ∧ g ω ∈ N22_1Fin.Starts ∧
      (Φ ω).1.prefixTo t = (g ω).prefixTo t := by
    filter_upwards [hgω, hstop, hnearQ, hzeroω, hwit] with ω h1 h2 h3 h4 h5
    obtain ⟨hcont, i, hi⟩ := h5
    have hgS : g ω ∈ N22_1Fin.Starts := N22_1Fin.starts_of h1.1 (h1.2 0).1
    have hΦS : (Φ ω).1 ∈ N22_1Fin.Starts := N22_1Fin.starts_of ⟨hcont.1.1, hcont.1.2, hcont.2⟩ h4
    refine ⟨hΦS, hgS, ?_⟩
    -- the bound at all early times
    have hbd : ∀ s ≤ t₂, ‖(Φ ω).1.η s‖ ≤ δ := by
      intro s hs
      have hcl : IsClosed {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} :=
        isClosed_le (continuous_norm.comp hcont.1.2) continuous_const
      have hsub : Iio t₂ ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
        have h6 : Iio t₂ ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
          rintro _ ⟨hq, q, rfl⟩
          exact h3 q (le_of_lt hq)
        have h7 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := t₂))
        exact h7.trans (hcl.closure_subset_iff.2 h6)
      have h8 : Iic t₂ ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
        rw [← closure_Iio]
        exact hcl.closure_subset_iff.2 hsub
      exact h8 hs
    set b := (Φ ω).1 with hb
    set e := N22_1.liftRay (g ω) i with he
    set T := e.exitTime V with hT
    have hbη : ∀ s, b.η s = (g ω).η (min T s) := by
      intro s
      rw [hi]
      rfl
    have hout : b.η (b.exitTime V) ∉ points V := h2.1
    have hfar : t₂ < b.exitTime V := by
      by_contra hcon
      exact hout (hball (mem_closedBall_zero_iff.2 (hbd _ (not_lt.1 hcon))))
    have hTfar : t₂ < T := by
      by_contra hcon
      have hTt : T ≤ t₂ := not_lt.1 hcon
      have h9 : b.η (b.exitTime V) = b.η T := by
        rw [hbη, hbη, min_self, min_eq_left (le_trans hTt hfar.le)]
      exact hout (h9 ▸ hball (mem_closedBall_zero_iff.2 (hbd _ hTt)))
    refine prefixTo_congr fun s hs => ?_
    rw [hbη, min_eq_right (le_trans hs (le_trans ht hTfar.le))]
  have hpc : Measurable (N26_1Fin.prefCurve fun _ => t) := N26_1Fin.measurable_prefCurve measurable_const
  have hF : Measurable (fun y : ExitPair U => N26_1Fin.prefCurve (fun _ => t) y.1) :=
    hpc.comp measurable_fst
  constructor
  · have hS : MeasurableSet {y : ExitPair U | y.1 ∈ N22_1Fin.Starts} :=
      measurable_fst N22_1Fin.measurableSet_starts
    exact (ae_map_iff hΦ.aemeasurable hS).2 (key.mono fun ω h => h.1)
  · have h1 : (ν.map Φ).map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) =
        (ν.map g).map (N26_1Fin.prefCurve fun _ => t) := by
      rw [Measure.map_map hF hΦ, Measure.map_map hpc hg]
      refine Measure.map_congr ?_
      filter_upwards [key] with ω h
      show N26_1Fin.prefCurve (fun _ => t) (Φ ω).1 = N26_1Fin.prefCurve (fun _ => t) (g ω)
      rw [N26_1Fin.prefCurve_eq _ h.1, N26_1Fin.prefCurve_eq _ h.2.1]
      exact h.2.2
    have h2 : p.rayLaw.map (fun e => e.prefixTo t) =
        p.rayLaw.map (N26_1Fin.prefCurve fun _ => t) := by
      refine Measure.map_congr ?_
      filter_upwards [hray] with e he
      exact (N26_1Fin.prefCurve_eq (fun _ => t) (N22_1Fin.starts_of he.1 (he.2 0).1)).symm
    rw [h1, h2]
    exact hac.map hpc

/-! ## The root -/

theorem domination_of (p : PairParameters) (hp : p.good) (hStub : StubExit)
    (hRead : CanonicalReading) (hDisk : DiskLimit p) (hExit : ExitField p) : Domination p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have hfield := hExit M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  -- what holds almost surely for the histories
  obtain ⟨hsmono, hstop, hμ, -⟩ := hs
  obtain ⟨hu1, -, hu3, -⟩ := hR
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p := fun n =>
    (hμ n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hs0 : 0 < s 0 := by
    have := hμp 0
    obtain ⟨I, hI⟩ := (hμae 0).exists
    exact hI.2.2.2.1 ▸ hI.1.2.2.2.1
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) :=
    fun n => (hu1 n).1
  have hev : ∀ n, Measurable (fun x : markedHistory M => x.1 n) := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hGood : ∀ n, ∀ᵐ x ∂R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n := by
    intro n
    have h1 : ∀ᵐ I ∂removeSelection p (μ n), I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n :=
      (withDensity_absolutelyContinuous _ _).ae_le
        ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    rw [← hReval n] at h1
    exact ae_of_ae_map (hev n).aemeasurable h1
  have hsupp : ∀ᵐ x ∂R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
    filter_upwards [ae_all_iff.2 hGood, hu3] with x h1 h2
    exact ⟨h1, h2.2.1, h2.2.2⟩
  have hsuppL := ae_bind_fibre ζ L (hRL ▸ hsupp)
  obtain ⟨V, δ, t₂, hV, hδ, hball, hstub⟩ := hStub M hM (s 0) hs0
  filter_upwards [hfib, hsuppL, hfield] with c hc hsup hf
  obtain ⟨hprob, hlim, hcond, -⟩ := hc
  -- the chosen ray on the fibre
  have hray : ∀ᵐ x ∂L c, (x.1 0).marked ∧ (x.1 0).outer = M ∧ t₂ ≤ (x.1 0).time ∧
      ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
      (∀ s ≤ t₂, ‖((x.1 0).geometricRay).η s‖ ≤ δ) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    filter_upwards [hsup] with x hx
    have h0 := hx.1 0
    have hex : ∃ e : PlaneRay, e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time := by
      obtain ⟨e, he1, he2, -⟩ := h0.1.2.2.2.2.2.2.2.1
      exact ⟨e, he1 _, he2⟩
    have hg : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
    have h1 := hstub (x.1 0) h0.1 h0.2.2.1 h0.2.2.2 _ hg.1 hg.2
    exact ⟨h0.1, h0.2.2.1, h1.1, hg.1, h1.2.1, h1.2.2⟩
  have hlaw := hDisk M hM hm s hsmono hstop c (L c) hprob hcond hsup hlim
  obtain ⟨a, ha, haP⟩ := hRead M hM V hV (L c) hprob
    (hray.mono fun x h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩)
  obtain ⟨m, G, hU, hG, hGη, hJ⟩ := hf hlaw V a hV ha (by
    filter_upwards [haP, hray] with x h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2.2.2.2⟩)
  -- the read path agrees with the chosen ray at early times
  have hagree : ∀ᵐ x ∂L c, ∀ s ≤ t₂, (G x).1.η s = ((x.1 0).geometricRay).η s := by
    filter_upwards [haP, hray, hGη] with x h1 h2 h3 s hs
    have hfar : t₂ < (a x).exitTime V := by
      by_contra hcon
      have hle : (a x).exitTime V ≤ t₂ := not_lt.1 hcon
      have h4 : (a x).η ((a x).exitTime V) ∈ points V := by
        rw [h1.2.2 _ le_rfl]
        exact hball (mem_closedBall_zero_iff.2 (h2.2.2.2.2.1 _ hle))
      exact h1.1.1 h4
    rw [h3]
    exact h1.2.2 s (le_trans hs hfar.le)
  have hηm : ∀ s : ℝ, Measurable fun y : ExitPair (win (pt ⁻¹' M.region)) => ‖y.1.η s‖ := by
    intro s
    have h1 : Measurable fun e : PlaneRay => (e.U, e.X, e.η,
        decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X)) := comap_measurable _
    have h2 : Measurable fun e : PlaneRay => e.η := h1.snd.snd.fst
    exact ((measurable_pi_apply s).comp (h2.comp measurable_fst)).norm
  have hpcG : ∀ᵐ y ∂(L c).map G, y.1 ∈ N20_0.planeCont := by
    obtain ⟨J', hJ', Ω, mΩ, _, _, ν, _, _, Φ, g, hΦ, -, _, hνJ, -, hwit⟩ :=
      N22_1.exists_proper_exit_full_witness (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV
    have hJJ : (L c).map G = J' :=
      (N22_1.local_exit_unique (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV).unique hJ hJ'
    rw [hJJ, ← hνJ]
    have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | y.1 ∈ N20_0.planeCont} :=
      measurable_fst N20_0.measurableSet_planeCont
    exact (ae_map_iff hΦ.aemeasurable hS).2 (hwit.mono fun ω h => h.1)
  have hnear : ∀ᵐ y ∂(L c).map G, ∀ s ≤ t₂, ‖y.1.η s‖ ≤ δ := by
    have hq : ∀ᵐ y ∂(L c).map G, ∀ q : ℚ, (q : ℝ) ≤ t₂ → ‖y.1.η q‖ ≤ δ := by
      refine ae_all_iff.2 fun q => ?_
      by_cases hq : (q : ℝ) ≤ t₂
      · have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | ‖y.1.η q‖ ≤ δ} :=
          measurableSet_le (hηm q) measurable_const
        have h1 : ∀ᵐ y ∂(L c).map G, ‖y.1.η q‖ ≤ δ := by
          refine (ae_map_iff hG hS).2 ?_
          filter_upwards [hagree, hray] with x h2 h3
          rw [h2 _ hq]
          exact h3.2.2.2.2.1 _ hq
        exact h1.mono fun y hy _ => hy
      · exact ae_of_all _ fun y h => absurd h hq
    filter_upwards [hq, hpcG.mono fun y h => h.1.2] with y h1 h2 s hs
    have hcl : IsClosed {s : ℝ | ‖y.1.η s‖ ≤ δ} := isClosed_le (continuous_norm.comp h2) continuous_const
    have hsub : Iio t₂ ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
      have h6 : Iio t₂ ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
        rintro _ ⟨hq', q, rfl⟩
        exact h1 q (le_of_lt hq')
      have h7 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := t₂))
      exact h7.trans (hcl.closure_subset_iff.2 h6)
    have h8 : Iic t₂ ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
      rw [← closure_Iio]
      exact hcl.closure_subset_iff.2 hsub
    exact h8 hs
  have hzero : ∀ᵐ y ∂(L c).map G, Tendsto y.1.η atBot (𝓝 0) := by
    have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | y.1 ∈ N22_1Fin.Starts} :=
      measurable_fst N22_1Fin.measurableSet_starts
    have h1 : ∀ᵐ y ∂(L c).map G, y.1 ∈ N22_1Fin.Starts := by
      refine (ae_map_iff hG hS).2 ?_
      filter_upwards [ae_of_ae_map hG hpcG, hagree, hray] with x h1 h2 h3
      refine N22_1Fin.starts_of ⟨h1.1.1, h1.1.2, h1.2⟩ (h3.2.2.2.1.1.congr' ?_)
      exact (eventually_le_atBot t₂).mono fun s hs => (h2 s hs).symm
    exact h1.mono fun y h => N22_1Fin.Starts.tendsto h
  refine ⟨t₂, fun t ht => ?_⟩
  obtain ⟨hstarts, hdom⟩ := exit_dominated (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV hJ ht hball hnear hzero
  have hF : Measurable (fun y : ExitPair (win (pt ⁻¹' M.region)) =>
      N26_1Fin.prefCurve (fun _ => t) y.1) :=
    (N26_1Fin.measurable_prefCurve measurable_const).comp measurable_fst
  have heq : (fun x => N26_1Fin.prefCurve (fun _ => t) (G x).1) =ᵐ[L c]
      fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t := by
    filter_upwards [hagree, ae_of_ae_map hG hstarts] with x h1 h2
    rw [N26_1Fin.prefCurve_eq _ h2]
    exact prefixTo_congr fun s hs => h1 s (le_trans hs ht)
  refine ⟨(hF.comp_aemeasurable hG).congr heq, ?_⟩
  rw [← Measure.map_congr heq]
  have h1 : (L c).map (fun x => N26_1Fin.prefCurve (fun _ => t) (G x).1) =
      ((L c).map G).map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) :=
    (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hG).symm
  rw [h1]
  exact hdom

end IGBlueprint.Root80_5


/-! # The piece `CanonicalReading` -/

noncomputable section PartsAll
set_option autoImplicit false


section PartSep

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # A passive separator for every continuous driver

The radial gap flow is solved with its drift clamped near `0` and near `2π`; the two clamps are
removed one after the other, both limits being monotone.  The limit flow `F` agrees with every
solution which stays inside `(0, 2π)`, and the separator at time `t` is the increasing limit of
`F a t 0` as `a → -∞`. -/

namespace IGBlueprint.Piece.Sep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N21_3 IGBlueprint.Lib.RMk

theorem cot_pi_half : Real.cot (π / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

/-! ## The clamped drift -/

def drf (n m : ℕ) (z : ℝ) : ℝ :=
  gDrift 1 0 (min (epsK n) (epsK m)) (max (epsK n) (min z (2 * π - epsK m)))

theorem epsK_le_half (n : ℕ) : epsK n ≤ π / 2 := by
  unfold epsK
  have := Real.pi_pos
  have h : (2 : ℝ) ≤ n + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact div_le_div_of_nonneg_left this.le two_pos h

theorem epsK_anti {n n' : ℕ} (h : n ≤ n') : epsK n' ≤ epsK n := by
  unfold epsK
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

theorem clamp_mem (n m : ℕ) (z : ℝ) :
    max (epsK n) (min z (2 * π - epsK m)) ∈ Icc (epsK n) (2 * π - epsK m) := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  have := epsK_le_half n
  have := epsK_le_half m
  have := Real.pi_pos
  linarith

theorem drf_eq (n m : ℕ) (z : ℝ) :
    drf n m z = Real.cot (max (epsK n) (min z (2 * π - epsK m)) / 2) := by
  have h := clamp_mem n m z
  unfold drf
  rw [gDrift_of_mem ⟨(min_le_left _ _).trans h.1, h.2.trans (by
    have := min_le_right (epsK n) (epsK m); linarith)⟩]
  ring

theorem admissible_drf (n m : ℕ) : Admissible (drf n m) := by
  have hε : 0 < min (epsK n) (epsK m) := lt_min (epsK_pos n) (epsK_pos m)
  have hεπ : min (epsK n) (epsK m) < π := (min_le_left _ _).trans_lt (epsK_lt n)
  refine ⟨⟨_, (lipschitzWith_gDrift zero_le_one hε hεπ).comp
    ((LipschitzWith.id.min_const (2 * π - epsK m)).const_max (epsK n))⟩, ⟨_, fun y =>
    abs_gDrift_le zero_le_one hε hεπ _⟩⟩

theorem continuous_drf (n m : ℕ) : Continuous (drf n m) :=
  (admissible_drf n m).1.choose_spec.continuous

theorem antitone_drf (n m : ℕ) : Antitone (drf n m) := by
  have hε : 0 < min (epsK n) (epsK m) := lt_min (epsK_pos n) (epsK_pos m)
  have hεπ : min (epsK n) (epsK m) ≤ π := ((min_le_left _ _).trans_lt (epsK_lt n)).le
  intro x y h
  exact antitone_gDrift zero_le_one hε hεπ (max_le_max le_rfl (min_le_min h le_rfl))

theorem cot_half_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 2 * π) :
    Real.cot (b / 2) ≤ Real.cot (a / 2) :=
  antitoneOn_cot_half' ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab

theorem clamp_Ioo (n m : ℕ) (z : ℝ) :
    0 < max (epsK n) (min z (2 * π - epsK m)) ∧
      max (epsK n) (min z (2 * π - epsK m)) < 2 * π :=
  ⟨(epsK_pos n).trans_le (clamp_mem n m z).1,
    (clamp_mem n m z).2.trans_lt (by have := epsK_pos m; linarith)⟩

theorem drf_mono_left {n n' : ℕ} (h : n ≤ n') (m : ℕ) (z : ℝ) : drf n m z ≤ drf n' m z := by
  rw [drf_eq, drf_eq]
  exact cot_half_anti (clamp_Ioo n' m z).1 (max_le_max (epsK_anti h) le_rfl) (clamp_Ioo n m z).2

theorem drf_anti_right (n : ℕ) {m m' : ℕ} (h : m ≤ m') (z : ℝ) : drf n m' z ≤ drf n m z := by
  rw [drf_eq, drf_eq]
  refine cot_half_anti (clamp_Ioo n m z).1 (max_le_max le_rfl (min_le_min le_rfl ?_))
    (clamp_Ioo n m' z).2
  have := epsK_anti h
  linarith

theorem drf_of_mem {n m : ℕ} {z δ : ℝ} (hn : epsK n ≤ δ) (hm : epsK m ≤ δ)
    (hz : z ∈ Icc δ (2 * π - δ)) : drf n m z = Real.cot (z / 2) := by
  have h1 : min z (2 * π - epsK m) = z := min_eq_left (by have := hz.2; linarith)
  rw [drf_eq, h1, max_eq_right (hn.trans hz.1)]

/-! ## Comparison and last exit -/

theorem integral_sub_split {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    (∫ v in (0 : ℝ)..t, f v) - ∫ v in (0 : ℝ)..r, f v = ∫ v in r..t, f v := by
  have h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ T → IntervalIntegrable f volume a c := fun a c ha hac hc =>
    (hf.mono (Icc_subset_Icc ha hc)).intervalIntegrable_of_Icc hac
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 r le_rfl hr (hrt.trans ht))
    (h r t hr hrt ht)]
  ring

/-- the last time in `[0,t]` with `z ≤ L` -/
theorem last_time {z : ℝ → ℝ} {T : ℝ} (hz : ContinuousOn z (Icc 0 T)) (L : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h : ∃ r ∈ Icc 0 t, z r ≤ L) :
    ∃ r ∈ Icc 0 t, z r ≤ L ∧ ∀ v ∈ Ioc r t, L < z v := by
  have hc : IsCompact (Icc 0 t ∩ z ⁻¹' Iic L) := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hz.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  obtain ⟨r, hr⟩ := hc.exists_isGreatest (by
    obtain ⟨r, hr, hrL⟩ := h
    exact ⟨r, hr, hrL⟩)
  refine ⟨r, hr.1.1, hr.1.2, fun v hv => ?_⟩
  by_contra hc'
  have hv' : v ∈ Icc 0 t ∩ z ⁻¹' Iic L :=
    ⟨⟨hr.1.1.1.trans hv.1.le, hv.2⟩, not_lt.1 hc'⟩
  exact absurd (hr.2 hv') (not_le.2 hv.1)

theorem cmp {b₁ b₂ w X Y : ℝ → ℝ} {x y T : ℝ} (hb₁ : Antitone b₁) (hc₁ : Continuous b₁)
    (hc₂ : Continuous b₂) (h12 : ∀ z, b₁ z ≤ b₂ z) (hxy : x ≤ y)
    (hXc : ContinuousOn X (Icc 0 T)) (hYc : ContinuousOn Y (Icc 0 T))
    (hX : ∀ t ∈ Icc (0 : ℝ) T, X t = x + w t + ∫ s in (0 : ℝ)..t, b₁ (X s))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = y + w t + ∫ s in (0 : ℝ)..t, b₂ (Y s))
    (hw0 : w 0 = 0) : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ Y t := by
  intro t ht
  by_contra hcon
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h0 : X 0 - Y 0 ≤ 0 := by
    rw [hX 0 hT, hY 0 hT, intervalIntegral.integral_same, intervalIntegral.integral_same, hw0]
    linarith
  obtain ⟨r, hr, hrL, hpos⟩ := last_time (z := fun v => X v - Y v) (hXc.sub hYc) 0 ht
    ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have h1 := integral_sub_split (f := fun s => b₁ (X s)) (hc₁.comp_continuousOn hXc) hr.1 hr.2 ht.2
  have h2 := integral_sub_split (f := fun s => b₂ (Y s)) (hc₂.comp_continuousOn hYc) hr.1 hr.2 ht.2
  have hsub : Icc r t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hr.1 ht.2
  have hi1 : IntervalIntegrable (fun s => b₁ (X s)) volume r t :=
    ((hc₁.comp_continuousOn hXc).mono hsub).intervalIntegrable_of_Icc hr.2
  have hi2 : IntervalIntegrable (fun s => b₂ (Y s)) volume r t :=
    ((hc₂.comp_continuousOn hYc).mono hsub).intervalIntegrable_of_Icc hr.2
  have hle : ∫ s in r..t, b₁ (X s) ≤ ∫ s in r..t, b₂ (Y s) := by
    refine intervalIntegral.integral_mono_ae_restrict hr.2 hi1 hi2 ?_
    have hne : ∀ᵐ v ∂volume.restrict (Icc r t), v ≠ r := by
      refine ae_restrict_of_ae ?_
      simp [ae_iff, measure_singleton]
    filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with v hv hvI
    have h := hpos v ⟨lt_of_le_of_ne hvI.1 (Ne.symm hv), hvI.2⟩
    exact (hb₁ (by linarith : Y v ≤ X v)).trans (h12 _)
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
  have e1 := hX t ht
  have e2 := hY t ht
  have e3 := hX r hrT
  have e4 := hY r hrT
  have : X r - Y r ≤ 0 := hrL
  exact hcon (by linarith)

theorem last_exit {b w z : ℝ → ℝ} {x T L C : ℝ} (hb : Continuous b)
    (hzc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc (0 : ℝ) T, z t = x + w t + ∫ s in (0 : ℝ)..t, b (z s)) (hw0 : w 0 = 0)
    (hC : ∀ y, L < y → b y ≤ C) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ r ∈ Icc 0 t, z t ≤ max x L + (w t - w r) + C * (t - r) := by
  intro t ht
  have key : ∀ r ∈ Icc (0 : ℝ) t, (∀ v ∈ Ioc r t, L < z v) →
      ∫ s in r..t, b (z s) ≤ C * (t - r) := by
    intro r hr hpos
    have hi : IntervalIntegrable (fun s => b (z s)) volume r t :=
      ((hb.comp_continuousOn hzc).mono (Icc_subset_Icc hr.1 ht.2)).intervalIntegrable_of_Icc hr.2
    have : ∫ s in r..t, b (z s) ≤ ∫ _ in r..t, C := by
      refine intervalIntegral.integral_mono_ae_restrict hr.2 hi intervalIntegrable_const ?_
      have hne : ∀ᵐ v ∂volume.restrict (Icc r t), v ≠ r := by
        refine ae_restrict_of_ae ?_
        simp [ae_iff, measure_singleton]
      filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with v hv hvI
      exact hC _ (hpos v ⟨lt_of_le_of_ne hvI.1 (Ne.symm hv), hvI.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [mul_comm C (t - r)]
  by_cases h : ∃ r ∈ Icc 0 t, z r ≤ L
  · obtain ⟨r, hr, hrL, hpos⟩ := last_time hzc L ht h
    refine ⟨r, hr, ?_⟩
    have h1 := integral_sub_split (f := fun s => b (z s)) (hb.comp_continuousOn hzc) hr.1 hr.2 ht.2
    have e1 := hz t ht
    have e2 := hz r ⟨hr.1, hr.2.trans ht.2⟩
    have h2 := key r hr hpos
    have h3 := le_max_right x L
    linarith
  · refine ⟨0, ⟨le_rfl, ht.1⟩, ?_⟩
    push Not at h
    have h2 := key 0 ⟨le_rfl, ht.1⟩ fun v hv => h v ⟨hv.1.le, hv.2⟩
    have e1 := hz t ht
    have h3 := le_max_left x L
    rw [hw0]
    linarith

theorem last_exit_lower {b w z : ℝ → ℝ} {x T L C : ℝ} (hb : Continuous b)
    (hzc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc (0 : ℝ) T, z t = x + w t + ∫ s in (0 : ℝ)..t, b (z s)) (hw0 : w 0 = 0)
    (hC : ∀ y, y < L → C ≤ b y) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ r ∈ Icc 0 t, min x L + (w t - w r) + C * (t - r) ≤ z t := by
  intro t ht
  obtain ⟨r, hr, h⟩ := last_exit (b := fun y => -b (-y)) (w := fun v => -w v) (z := fun v => -z v)
    (x := -x) (T := T) (L := -L) (C := -C) (hb.comp continuous_neg).neg hzc.neg
    (fun v hv => by
      simp only [neg_neg, intervalIntegral.integral_neg]
      rw [hz v hv]; ring)
    (by simp [hw0]) (fun y hy => neg_le_neg (hC _ (by linarith))) t ht
  refine ⟨r, hr, ?_⟩
  rw [max_neg_neg] at h
  linarith

/-! ## The clamped flow -/

variable {U : ℝ → ℝ}

def incr (U : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun r => U (s + r) - U s

theorem continuous_incr (hU : Continuous U) (s : ℝ) : Continuous (incr U s) :=
  (hU.comp (continuous_const.add continuous_id)).sub continuous_const

theorem incr_zero (U : ℝ → ℝ) (s : ℝ) : incr U s 0 = 0 := by simp [incr]

def P (U : ℝ → ℝ) (n m : ℕ) (s t x : ℝ) : ℝ := pathSol (drf n m) x (incr U s) (t - s)

theorem P_eq (hU : Continuous U) (n m : ℕ) (s x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    pathSol (drf n m) x (incr U s) r =
      x + incr U s r + ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr U s) v) :=
  pathSol_eq (admissible_drf n m) (continuous_incr hU s) hr

theorem P_cont (hU : Continuous U) (n m : ℕ) (s x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (pathSol (drf n m) x (incr U s)) (Icc 0 T) :=
  continuousOn_pathSol (admissible_drf n m) (continuous_incr hU s) hT

theorem P_self (hU : Continuous U) (n m : ℕ) (s x : ℝ) : P U n m s s x = x := by
  unfold P
  rw [sub_self, P_eq hU n m s x le_rfl, intervalIntegral.integral_same, incr_zero]
  ring

theorem P_lip (hU : Continuous U) (n m : ℕ) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |P U n m s t x - P U n m s t y| ≤ |x - y| :=
  abs_pathSol_sub_le (admissible_drf n m) (antitone_drf n m) (continuous_incr hU s) x y
    (sub_nonneg.2 hst)

theorem P_cmp (hU : Continuous U) {n n' m m' : ℕ} (h : ∀ z, drf n m z ≤ drf n' m' z) {s t x y : ℝ}
    (hst : s ≤ t) (hxy : x ≤ y) : P U n m s t x ≤ P U n' m' s t y := by
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  exact cmp (antitone_drf n m) (continuous_drf n m) (continuous_drf n' m') h hxy
    (P_cont hU n m s x hT) (P_cont hU n' m' s y hT) (fun r hr => P_eq hU n m s x hr.1)
    (fun r hr => P_eq hU n' m' s y hr.1) (incr_zero U s) _ ⟨hT, le_rfl⟩

theorem P_flow (hU : Continuous U) (n m : ℕ) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℝ) :
    P U n m s t x = P U n m u t (P U n m s u x) := by
  unfold P
  have h := pathSol_add (admissible_drf n m) (continuous_incr hU s) x (T := u - s)
    (sub_nonneg.2 hsu) (s := t - u) (sub_nonneg.2 hut)
  rw [show u - s + (t - u) = t - s by ring] at h
  rw [h]
  congr 1
  funext v
  simp only [incr]
  rw [show s + (u - s + v) = u + v by ring, show s + (u - s) = u by ring]
  ring

theorem P_abs (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ∃ B, ∀ n m, |P U n m s t x| ≤ B := by
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).exists_bound_of_continuousOn
    (continuous_incr hU s).continuousOn
  refine ⟨|x| + π + 2 * M, fun n m => ?_⟩
  have hπ := Real.pi_pos
  have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
  have hM' : ∀ r ∈ Icc (0 : ℝ) (t - s), |incr U s r| ≤ M := fun r hr => by
    simpa [Real.norm_eq_abs] using hM r hr
  have h1 := last_exit (L := π) (C := 0) (continuous_drf n m) (P_cont hU n m s x hT)
    (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
      rw [drf_eq]
      have h2 : π ≤ max (epsK n) (min y (2 * π - epsK m)) := by
        refine le_max_of_le_right (le_min hy.le ?_)
        have := epsK_le_half m; linarith
      have := cot_half_anti hπ h2 (clamp_Ioo n m y).2
      rwa [cot_pi_half] at this) _ hmem
  have h3 := last_exit_lower (L := π) (C := 0) (continuous_drf n m) (P_cont hU n m s x hT)
    (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
      rw [drf_eq]
      have h2 : max (epsK n) (min y (2 * π - epsK m)) ≤ π := by
        refine max_le ?_ ((min_le_left _ _).trans hy.le)
        have := epsK_le_half n; linarith
      have := cot_half_anti (clamp_Ioo n m y).1 h2 (by linarith)
      rwa [cot_pi_half] at this) _ hmem
  obtain ⟨r, hr, h1⟩ := h1
  obtain ⟨r', hr', h3⟩ := h3
  have a1 := abs_le.1 (hM' _ hmem)
  have a2 := abs_le.1 (hM' r ⟨hr.1, hr.2⟩)
  have a3 := abs_le.1 (hM' r' ⟨hr'.1, hr'.2⟩)
  have a4 : max x π ≤ |x| + π := max_le (by linarith [le_abs_self x])
    (by linarith [abs_nonneg x])
  have a5 : -(|x|) ≤ min x π := le_min (neg_abs_le x) (by linarith [abs_nonneg x])
  unfold P
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ## The limit flow -/

def F₁ (U : ℝ → ℝ) (m : ℕ) (s t x : ℝ) : ℝ := ⨆ n, P U n m s t x

def F (U : ℝ → ℝ) (s t x : ℝ) : ℝ := ⨅ m, F₁ U m s t x

theorem bddA (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    BddAbove (range fun n => P U n m s t x) := by
  obtain ⟨B, hB⟩ := P_abs hU hst x
  exact ⟨B, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hB n m)⟩

theorem tendsto_F₁ (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Tendsto (fun n => P U n m s t x) atTop (𝓝 (F₁ U m s t x)) :=
  tendsto_atTop_ciSup (fun _ _ h => P_cmp hU (drf_mono_left h m) hst le_rfl) (bddA hU m hst x)

theorem bddB (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    BddBelow (range fun m => F₁ U m s t x) := by
  obtain ⟨B, hB⟩ := P_abs hU hst x
  refine ⟨-B, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (neg_le_of_abs_le (hB 0 m)).trans (le_ciSup (bddA hU m hst x) 0)

theorem tendsto_F (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Tendsto (fun m => F₁ U m s t x) atTop (𝓝 (F U s t x)) :=
  tendsto_atTop_ciInf (fun _ _ h => ciSup_mono (bddA hU _ hst x) fun n =>
    P_cmp hU (drf_anti_right n h) hst le_rfl) (bddB hU hst x)

theorem lim_lip {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n x y, |f n x - f n y| ≤ |x - y|)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {y : ℕ → ℝ} {z : ℝ}
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto (fun n => f n (y n)) atTop (𝓝 (g z)) := by
  have h1 : Tendsto (fun n => f n (y n) - f n z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |y n - z|) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]; exact hf n _ _
    · have := (hy.sub_const z).abs
      simpa using this
  have h2 := h1.add (h z)
  simpa using h2

theorem F₁_lip (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |F₁ U m s t x - F₁ U m s t y| ≤ |x - y| :=
  le_of_tendsto' ((tendsto_F₁ hU m hst x).sub (tendsto_F₁ hU m hst y)).abs
    fun n => P_lip hU n m hst x y

theorem F_lip (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |F U s t x - F U s t y| ≤ |x - y| :=
  le_of_tendsto' ((tendsto_F hU hst x).sub (tendsto_F hU hst y)).abs
    fun m => F₁_lip hU m hst x y

theorem F_mono (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) {x y : ℝ} (h : x ≤ y) :
    F U s t x ≤ F U s t y :=
  le_of_tendsto_of_tendsto' (tendsto_F hU hst x) (tendsto_F hU hst y) fun m =>
    le_of_tendsto_of_tendsto' (tendsto_F₁ hU m hst x) (tendsto_F₁ hU m hst y)
      fun n => P_cmp hU (fun _ => le_rfl) hst h

theorem F_cont (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) : Continuous (F U s t) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact F_lip hU hst x y

theorem F_flow (hU : Continuous U) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℝ) :
    F U s t x = F U u t (F U s u x) := by
  have h1 : ∀ m, F₁ U m s t x = F₁ U m u t (F₁ U m s u x) := fun m => by
    have h := lim_lip (f := fun n => P U n m u t) (g := F₁ U m u t)
      (fun n => P_lip hU n m hut) (tendsto_F₁ hU m hut) (tendsto_F₁ hU m hsu x)
    refine tendsto_nhds_unique (tendsto_F₁ hU m (hsu.trans hut) x) (h.congr fun n => ?_)
    exact (P_flow hU n m hsu hut x).symm
  have h := lim_lip (f := fun m => F₁ U m u t) (g := F U u t)
    (fun m => F₁_lip hU m hut) (tendsto_F hU hut) (tendsto_F hU hsu x)
  exact tendsto_nhds_unique (tendsto_F hU (hsu.trans hut) x) (h.congr fun m => (h1 m).symm)

/-! ## Uniform estimates -/

theorem F_near (hU : Continuous U) {s t x ε O : ℝ} (hst : s ≤ t) (hε : 0 < ε) (hεπ : ε < π)
    (hx : x ∈ Icc 0 (2 * π)) (hO : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |U r - U r'| ≤ O) :
    |F U s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
  have hπ := Real.pi_pos
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  have hC : 0 ≤ Real.cot (ε / 2) := by
    have := cot_half_anti hε hεπ.le (by linarith)
    rwa [cot_pi_half] at this
  have hsmall : ∀ᶠ n in atTop, epsK n ≤ ε :=
    (tendsto_epsK.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  have hP : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      |P U n m s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
    filter_upwards [hsmall] with m hm
    filter_upwards [hsmall] with n hn
    have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
    have hosc : ∀ r ∈ Icc (0 : ℝ) (t - s), |incr U s (t - s) - incr U s r| ≤ O := fun r hr => by
      have h := hO t ⟨hst, le_rfl⟩ (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp only [incr]
      rw [show s + (t - s) = t by ring, sub_sub_sub_cancel_right]
      exact h
    obtain ⟨r, hr, h1⟩ := last_exit (L := ε) (C := Real.cot (ε / 2)) (continuous_drf n m)
      (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
        rw [drf_eq]
        refine cot_half_anti hε (le_max_of_le_right (le_min hy.le ?_)) (clamp_Ioo n m y).2
        have := epsK_le_half m; linarith) _ hmem
    obtain ⟨r', hr', h3⟩ := last_exit_lower (L := 2 * π - ε) (C := -Real.cot (ε / 2))
      (continuous_drf n m) (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1)
      (incr_zero U s) (fun y hy => by
        rw [drf_eq, ← cot_half_two_pi_sub]
        refine cot_half_anti (clamp_Ioo n m y).1 (max_le ?_ ((min_le_left _ _).trans hy.le))
          (by linarith)
        linarith) _ hmem
    have a1 := abs_le.1 (hosc r hr)
    have a2 := abs_le.1 (hosc r' hr')
    have a3 : max x ε ≤ x + ε := max_le (by linarith) (by linarith [hx.1])
    have a4 : x - ε ≤ min x (2 * π - ε) := le_min (by linarith) (by linarith [hx.2])
    have b1 : Real.cot (ε / 2) * (t - s - r) ≤ Real.cot (ε / 2) * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hr.1]) hC
    have b2 : Real.cot (ε / 2) * (t - s - r') ≤ Real.cot (ε / 2) * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hr'.1]) hC
    unfold P
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : ∀ᶠ m in atTop, |F₁ U m s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
    filter_upwards [hP] with m hm
    exact le_of_tendsto ((tendsto_F₁ hU m hst x).sub_const x).abs hm
  exact le_of_tendsto ((tendsto_F hU hst x).sub_const x).abs h2

/-! ## The strip `[0, 2π]` is preserved -/

theorem F_range (hU : Continuous U) {s t x : ℝ} (hst : s ≤ t) (hx : x ∈ Icc 0 (2 * π)) :
    F U s t x ∈ Icc 0 (2 * π) := by
  have hπ := Real.pi_pos
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  have key : ∀ δ > 0, -δ ≤ F U s t x ∧ F U s t x ≤ 2 * π + δ := by
    intro δ hδ
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).exists_bound_of_continuousOn
      (continuous_incr hU s).continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).uniformContinuousOn_of_continuous
      (continuous_incr hU s).continuousOn
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    have hcot : Tendsto (fun k => Real.cot (epsK k / 2)) atTop atTop := by
      have h0 : Tendsto (fun k => epsK k / 2) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_epsK.div_const 2,
          Eventually.of_forall fun k => ?_⟩
        exact div_pos (epsK_pos k) two_pos
      have hs : Tendsto (fun v => Real.sin v) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Real.continuous_sin.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using this
        · filter_upwards [Ioo_mem_nhdsGT hπ] with v hv
          exact Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
      have hc : Tendsto (fun v => Real.cos v) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have := (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have h1 := hc.pos_mul_atTop one_pos hs.inv_tendsto_nhdsGT_zero
      refine (h1.comp h0).congr fun k => ?_
      simp [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
    have hsmall : ∀ᶠ k in atTop, epsK k < π ∧ 2 * M ≤ Real.cot (epsK k / 2) * η :=
      (Eventually.of_forall epsK_lt).and
        ((hcot.atTop_mul_const hη).eventually_ge_atTop (2 * M))
    obtain ⟨k, hkπ, hkM⟩ := hsmall.exists
    set ε := epsK k with hεdef
    have hε : 0 < ε := epsK_pos k
    have hC : 0 ≤ Real.cot (ε / 2) := by
      have := cot_half_anti hε hkπ.le (by linarith)
      rwa [cot_pi_half] at this
    have hsm : ∀ᶠ n in atTop, epsK n ≤ ε :=
      (tendsto_epsK.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
    have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
    have hdrop : ∀ r ∈ Icc (0 : ℝ) (t - s),
        -δ ≤ (incr U s (t - s) - incr U s r) + Real.cot (ε / 2) * (t - s - r) ∧
          (incr U s (t - s) - incr U s r) - Real.cot (ε / 2) * (t - s - r) ≤ δ := by
      intro r hr
      by_cases h : t - s - r < η
      · have h1 := huc (t - s) hmem r hr (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.2])]; exact h)
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : 0 ≤ Real.cot (ε / 2) * (t - s - r) := mul_nonneg hC (by linarith [hr.2])
        constructor <;> linarith [h1.1, h1.2]
      · have h2 : Real.cot (ε / 2) * η ≤ Real.cot (ε / 2) * (t - s - r) :=
          mul_le_mul_of_nonneg_left (not_lt.1 h) hC
        have a1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hM _ hmem :
          |incr U s (t - s)| ≤ M)
        have a2 := abs_le.1 (by simpa [Real.norm_eq_abs] using hM r hr : |incr U s r| ≤ M)
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hlo : ∀ m, ∀ᶠ n in atTop, -δ ≤ P U n m s t x := by
      intro m
      filter_upwards [hsm] with n hn
      obtain ⟨r, hr, h1⟩ := last_exit_lower (L := ε) (C := Real.cot (ε / 2)) (continuous_drf n m)
        (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
          rw [drf_eq]
          refine cot_half_anti (clamp_Ioo n m y).1
            (max_le hn ((min_le_left _ _).trans hy.le)) (by linarith)) _ hmem
      have h2 := (hdrop r hr).1
      have h3 : 0 ≤ min x ε := le_min hx.1 hε.le
      unfold P
      linarith
    have hhi : ∀ᶠ m in atTop, ∀ n, P U n m s t x ≤ 2 * π + δ := by
      filter_upwards [hsm] with m hm
      intro n
      obtain ⟨r, hr, h1⟩ := last_exit (L := 2 * π - ε) (C := -Real.cot (ε / 2)) (continuous_drf n m)
        (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
          rw [drf_eq, ← cot_half_two_pi_sub]
          refine cot_half_anti (by linarith) (le_max_of_le_right (le_min hy.le ?_))
            (clamp_Ioo n m y).2
          linarith) _ hmem
      have h2 := (hdrop r hr).2
      have h3 : max x (2 * π - ε) ≤ 2 * π := max_le hx.2 (by linarith)
      unfold P
      linarith
    constructor
    · refine ge_of_tendsto' (tendsto_F hU hst x) fun m => ?_
      exact ge_of_tendsto (tendsto_F₁ hU m hst x) (hlo m)
    · refine le_of_tendsto (tendsto_F hU hst x) ?_
      filter_upwards [hhi] with m hm
      exact le_of_tendsto' (tendsto_F₁ hU m hst x) hm
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    linarith [(key δ hδ).1]
  · exact le_of_forall_pos_le_add fun δ hδ => (key δ hδ).2

theorem F_self (hU : Continuous U) (s x : ℝ) : F U s s x = x := by
  have h1 : ∀ m, F₁ U m s s x = x := fun m => by
    unfold F₁; simp only [P_self hU, ciSup_const]
  unfold F; simp only [h1, ciInf_const]

/-! ## Exact solutions -/

/-- `z` solves the gap equation on `[s,t]` from `x` and stays inside `(0, 2π)` -/
def Sol (U : ℝ → ℝ) (s t x : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc s t) ∧ (∀ r ∈ Icc s t, z r ∈ Ioo 0 (2 * π)) ∧
    ∀ r ∈ Icc s t, z r = x + (U r - U s) + ∫ v in s..r, Real.cot (z v / 2)

theorem Sol.mono {s t x u : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hu : u ≤ t) : Sol U s u x z :=
  ⟨h.1.mono (Icc_subset_Icc le_rfl hu), fun r hr => h.2.1 r (Icc_subset_Icc le_rfl hu hr),
    fun r hr => h.2.2 r (Icc_subset_Icc le_rfl hu hr)⟩

theorem Sol.margin {s t x : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hst : s ≤ t) :
    ∃ δ > 0, ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ) := by
  have hne : (Icc s t).Nonempty := nonempty_Icc.2 hst
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne h.1
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne h.1
  refine ⟨min (z a) (2 * π - z b), lt_min (h.2.1 a ha).1 (by linarith [(h.2.1 b hb).2]),
    fun r hr => ⟨(min_le_left _ _).trans (hmin hr), ?_⟩⟩
  have h1 : z r ≤ z b := hmax hr
  have h2 := min_le_right (z a) (2 * π - z b)
  linarith

theorem F_sol (hU : Continuous U) {s t x : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hst : s ≤ t) :
    F U s t x = z t := by
  obtain ⟨δ, hδ, hm⟩ := h.margin hst
  have hsm : ∀ᶠ n in atTop, epsK n ≤ δ :=
    (tendsto_epsK.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
  have hP : ∀ n m, epsK n ≤ δ → epsK m ≤ δ → P U n m s t x = z t := by
    intro n m hn hm'
    have hT : 0 ≤ t - s := sub_nonneg.2 hst
    have hmem : ∀ v ∈ Icc (0 : ℝ) (t - s), s + v ∈ Icc s t := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := eq_pathSol (x := x) (admissible_drf n m) (continuous_incr hU s) hT
      (X := fun v => z (s + v))
      (h.1.comp (continuous_const.add continuous_id).continuousOn hmem) (fun r hr => by
        have e := h.2.2 _ (hmem r hr)
        have i : ∫ v in s..s + r, Real.cot (z v / 2) = ∫ v in (0 : ℝ)..r, drf n m (z (s + v)) := by
          have := intervalIntegral.integral_comp_add_left (a := 0) (b := r)
            (fun v => Real.cot (z v / 2)) s
          rw [add_zero] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hr.1] at hv
          exact (drf_of_mem hn hm' (hm _ (hmem v ⟨hv.1, hv.2.trans hr.2⟩))).symm
        rw [e, i]; rfl) (t - s) ⟨hT, le_rfl⟩
    unfold P
    rw [← h1, add_sub_cancel]
  have h1 : ∀ᶠ m in atTop, F₁ U m s t x = z t := by
    filter_upwards [hsm] with m hm'
    refine tendsto_nhds_unique (tendsto_F₁ hU m hst x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsm] with n hn
    exact (hP n m hn hm').symm
  refine tendsto_nhds_unique (tendsto_F hU hst x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1] with m hm' using hm'.symm

theorem F_solr (hU : Continuous U) {s t x r : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z)
    (hr : r ∈ Icc s t) : F U s r x = z r :=
  F_sol hU (h.mono hr.2) hr.1

/-- a solution from a nearby point, with half the margin -/
theorem Sol.near (hU : Continuous U) {s t x m δ : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z)
    (hδ : 0 < δ) (hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ)) (hst : s ≤ t)
    (hxm : |m - x| ≤ δ / 2) :
    ∃ y : ℝ → ℝ, Sol U s t m y ∧ (∀ r ∈ Icc s t, y r ∈ Icc (δ / 2) (2 * π - δ / 2)) ∧
      (x ≤ m → ∀ r ∈ Icc s t, z r ≤ y r) ∧ (m ≤ x → ∀ r ∈ Icc s t, y r ≤ z r) := by
  obtain ⟨n, hn⟩ : ∃ n, epsK n ≤ δ / 4 :=
    ((tendsto_epsK.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))).mono
      fun _ h => h.le).exists
  have hmem : ∀ r ∈ Icc s t, r - s ∈ Icc (0 : ℝ) (t - s) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hPx : ∀ r ∈ Icc s t, P U n n s r x = z r := by
    intro r hr
    have hT : 0 ≤ t - s := sub_nonneg.2 hst
    have hmem' : ∀ v ∈ Icc (0 : ℝ) (t - s), s + v ∈ Icc s t := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := eq_pathSol (x := x) (admissible_drf n n) (continuous_incr hU s) hT
      (X := fun v => z (s + v))
      (h.1.comp (continuous_const.add continuous_id).continuousOn hmem') (fun q hq => by
        have e := h.2.2 _ (hmem' q hq)
        have i : ∫ v in s..s + q, Real.cot (z v / 2) = ∫ v in (0 : ℝ)..q, drf n n (z (s + v)) := by
          have := intervalIntegral.integral_comp_add_left (a := 0) (b := q)
            (fun v => Real.cot (z v / 2)) s
          rw [add_zero] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hq.1] at hv
          exact (drf_of_mem (δ := δ) (hn.trans (by linarith)) (hn.trans (by linarith))
            (hm _ (hmem' v ⟨hv.1, hv.2.trans hq.2⟩))).symm
        rw [e, i]; rfl) (r - s) (hmem r hr)
    unfold P
    rw [← h1, add_sub_cancel]
  have hPm : ∀ r ∈ Icc s t, P U n n s r m ∈ Icc (δ / 2) (2 * π - δ / 2) := by
    intro r hr
    have h1 := (P_lip hU n n hr.1 m x).trans hxm
    rw [hPx r hr, abs_le] at h1
    have h2 := hm r hr
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  set y : ℝ → ℝ := fun r => P U n n s r m with hy
  have hyc : ContinuousOn y (Icc s t) :=
    (P_cont hU n n s m (sub_nonneg.2 hst)).comp (continuous_id.sub continuous_const).continuousOn
      hmem
  refine ⟨y, ⟨hyc, fun r hr => ?_, fun r hr => ?_⟩, hPm, fun hle r hr => ?_, fun hle r hr => ?_⟩
  · have := hPm r hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have e := P_eq hU n n s m (r := r - s) (sub_nonneg.2 hr.1)
    have i : ∫ v in s..r, Real.cot (y v / 2) =
        ∫ v in (0 : ℝ)..r - s, drf n n (pathSol (drf n n) m (incr U s) v) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := r - s)
        (fun v => Real.cot (y v / 2)) s
      rw [add_zero, add_sub_cancel] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (sub_nonneg.2 hr.1)] at hv
      have hv' : s + v ∈ Icc s t := ⟨by linarith [hv.1], by linarith [hv.2, hr.2]⟩
      have h1 := hPm _ hv'
      have h2 : P U n n s (s + v) m = pathSol (drf n n) m (incr U s) v := by
        unfold P; rw [add_sub_cancel_left]
      show Real.cot (P U n n s (s + v) m / 2) = _
      rw [h2] at h1 ⊢
      exact (drf_of_mem (δ := δ / 2) (hn.trans (by linarith)) (hn.trans (by linarith)) h1).symm
    rw [i]
    show pathSol (drf n n) m (incr U s) (r - s) = _
    rw [e]
    simp only [incr, add_sub_cancel]
  · rw [← hPx r hr]
    exact P_cmp hU (fun _ => le_rfl) hr.1 hle
  · rw [← hPx r hr]
    exact P_cmp hU (fun _ => le_rfl) hr.1 hle

theorem Sol.strict {s t x x' δ : ℝ} {z z' : ℝ → ℝ} (h : Sol U s t x z) (h' : Sol U s t x' z')
    (hst : s ≤ t) (hδ : 0 < δ) (hδπ : δ < π) (hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ))
    (hm' : ∀ r ∈ Icc s t, z' r ∈ Icc δ (2 * π - δ)) (hle : ∀ r ∈ Icc s t, z r ≤ z' r)
    (hx : x < x') : z t < z' t := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun v => Real.cot (v / 2)) (Icc δ (2 * π - δ)) :=
    ⟨_, lipschitzOnWith_cot_half hδ hδπ⟩
  set D : ℝ → ℝ := fun r => z' r - z r with hD
  set g : ℝ → ℝ := fun r => Real.cot (z' r / 2) - Real.cot (z r / 2) with hg
  have hcot : ∀ w : ℝ → ℝ, ContinuousOn w (Icc s t) → (∀ r ∈ Icc s t, w r ∈ Icc δ (2 * π - δ)) →
      ContinuousOn (fun r => Real.cot (w r / 2)) (Icc s t) := fun w hw hwm =>
    hK.continuousOn.comp hw hwm
  have hgc : ContinuousOn g (Icc s t) := (hcot z' h'.1 hm').sub (hcot z h.1 hm)
  have hDeq : ∀ r ∈ Icc s t, D r = (x' - x) + ∫ v in s..r, g v := by
    intro r hr
    have i1 : IntervalIntegrable (fun v => Real.cot (z' v / 2)) volume s r :=
      ((hcot z' h'.1 hm').mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    have i2 : IntervalIntegrable (fun v => Real.cot (z v / 2)) volume s r :=
      ((hcot z h.1 hm).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    simp only [hD, hg]
    rw [intervalIntegral.integral_sub i1 i2, h.2.2 r hr, h'.2.2 r hr]
    ring
  set E : ℝ → ℝ := fun r => ((x' - x) + ∫ v in s..r, g v) * Real.exp (K * r) with hE
  have hder : ∀ r ∈ Ioo s t, HasDerivAt E ((g r + K * D r) * Real.exp (K * r)) r := by
    intro r hr
    have hrI : r ∈ Icc s t := Ioo_subset_Icc_self hr
    have hn : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have h1 : HasDerivAt (fun r => ∫ v in s..r, g v) (g r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hgc.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hgc.continuousAt hn)
    have h2 : HasDerivAt (fun r => Real.exp (K * r)) (Real.exp (K * r) * K) r := by
      have := ((hasDerivAt_id r).const_mul (K : ℝ)).exp
      simpa using this
    have h3 := (h1.const_add (x' - x)).mul h2
    refine h3.congr_deriv ?_
    rw [hDeq r hrI]
    ring
  have hEc : ContinuousOn E (Icc s t) := by
    refine ContinuousOn.mul (continuousOn_const.add ?_) (Continuous.continuousOn (by fun_prop))
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := s)
      (b := t) (by rw [uIcc_of_le hst]; exact hgc.integrableOn_Icc)
    rwa [uIcc_of_le hst] at this
  have hmono : MonotoneOn E (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => (g r + K * D r) * Real.exp (K * r))
      (convex_Icc s t) hEc (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Icc] at hr ⊢
      exact (hder r hr).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have hrI : r ∈ Icc s t := Ioo_subset_Icc_self hr
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have h1 := hK.dist_le_mul _ (hm' r hrI) _ (hm r hrI)
      have h2 := hle r hrI
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)] at h1
      have := neg_le_of_abs_le h1
      simp only [hg, hD]
      linarith
  have h1 := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have h2 : 0 < E s := by
    simp only [hE, intervalIntegral.integral_same, add_zero]
    exact mul_pos (sub_pos.2 hx) (Real.exp_pos _)
  have h3 : 0 < D t * Real.exp (K * t) := by
    have h4 := hDeq t ⟨hst, le_rfl⟩
    rw [h4]
    exact h2.trans_le h1
  exact sub_pos.1 (pos_of_mul_pos_left h3 (Real.exp_pos _).le)

/-! ## The separator -/

def cutv (U : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ n : ℕ, F U (t - n) t 0

theorem zero_mem : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩

theorem F0_anti (hU : Continuous U) {r r' t : ℝ} (h : r ≤ r') (h' : r' ≤ t) :
    F U r' t 0 ≤ F U r t 0 := by
  rw [F_flow hU h h' 0]
  exact F_mono hU h' (F_range hU h zero_mem).1

theorem tendsto_cutv (hU : Continuous U) (t : ℝ) :
    Tendsto (fun n : ℕ => F U (t - n) t 0) atTop (𝓝 (cutv U t)) := by
  have hn : ∀ n : ℕ, t - n ≤ t := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine tendsto_atTop_ciSup (fun a b hab => ?_) ⟨2 * π, ?_⟩
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact F0_anti hU (by linarith) (hn a)
  · rintro _ ⟨n, rfl⟩
    exact (F_range hU (hn n) zero_mem).2

theorem cutv_mem (hU : Continuous U) (t : ℝ) : cutv U t ∈ Icc 0 (2 * π) := by
  refine isClosed_Icc.mem_of_tendsto (tendsto_cutv hU t) (Eventually.of_forall fun n => ?_)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact F_range hU (by linarith) zero_mem

theorem cutv_flow (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) :
    cutv U t = F U s t (cutv U s) := by
  have hn : ∀ n : ℕ, s - n ≤ s := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1 : Tendsto (fun n : ℕ => F U (s - n) t 0) atTop (𝓝 (F U s t (cutv U s))) := by
    refine (((F_cont hU hst).tendsto _).comp (tendsto_cutv hU s)).congr fun n => ?_
    exact (F_flow hU (hn n) hst 0).symm
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto' (tendsto_cutv hU t) fun k => ?_
    refine ge_of_tendsto h1 ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    filter_upwards [eventually_ge_atTop ⌈(k : ℝ) + s - t⌉₊] with n hn'
    have := (Nat.le_ceil ((k : ℝ) + s - t)).trans (Nat.cast_le.2 hn')
    exact F0_anti hU (by linarith) (by linarith)
  · refine le_of_tendsto' h1 fun k => ?_
    refine ge_of_tendsto (tendsto_cutv hU t) ?_
    filter_upwards [eventually_ge_atTop ⌈(k : ℝ) + t - s⌉₊] with n hn'
    have := (Nat.le_ceil ((k : ℝ) + t - s)).trans (Nat.cast_le.2 hn')
    exact F0_anti hU (by linarith) ((hn k).trans hst)

theorem continuous_cutv (hU : Continuous U) : Continuous (cutv U) := by
  have hπ := Real.pi_pos
  refine Metric.continuous_iff.2 fun t₀ δ hδ => ?_
  set ε := min (δ / 4) 1 with hε
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hεπ : ε < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hC : 0 ≤ Real.cot (ε / 2) := by
    have := cot_half_anti hε0 hεπ.le (by linarith)
    rwa [cot_pi_half] at this
  obtain ⟨η, hη, hU'⟩ := Metric.continuous_iff.1 hU t₀ (δ / 8) (by positivity)
  set η' := min (η / 2) (δ / (4 * (Real.cot (ε / 2) + 1))) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  refine ⟨η', hη'0, fun t ht => ?_⟩
  have key : ∀ a b : ℝ, a ≤ b → |a - t₀| < η' ∨ a = t₀ → |b - t₀| < η' ∨ b = t₀ → b - a < η' →
      |cutv U b - cutv U a| < δ := by
    intro a b hab ha hb hlen
    have hin : ∀ c, |c - t₀| < η' ∨ c = t₀ → t₀ - η' ≤ c ∧ c ≤ t₀ + η' := by
      rintro c (hc | rfl)
      · rw [abs_lt] at hc; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · exact ⟨by linarith, by linarith⟩
    have hosc : ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, |U r - U r'| ≤ δ / 4 := by
      intro r hr r' hr'
      have hclose : ∀ c ∈ Icc a b, |U c - U t₀| < δ / 8 := by
        intro c hc
        have h1 := (hin a ha).1
        have h2 := (hin b hb).2
        have h3 : η' ≤ η / 2 := min_le_left _ _
        have := hU' c (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        rwa [Real.dist_eq] at this
      have h1 := abs_lt.1 (hclose r hr)
      have h2 := abs_lt.1 (hclose r' hr')
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h1 := F_near hU hab hε0 hεπ (cutv_mem hU a) hosc
    rw [← cutv_flow hU hab] at h1
    have h2 : Real.cot (ε / 2) * (b - a) ≤ δ / 4 := by
      have h3 : b - a ≤ δ / (4 * (Real.cot (ε / 2) + 1)) := hlen.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith [sub_nonneg.2 hab]
    have h4 : ε ≤ δ / 4 := min_le_left _ _
    linarith
  rw [Real.dist_eq] at ht ⊢
  rcases le_total t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at ht
    exact key t₀ t h (Or.inr rfl) (Or.inl (by rwa [abs_of_nonneg (sub_nonneg.2 h)])) ht
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at ht
    rw [abs_sub_comm]
    exact key t t₀ h (Or.inl (by rwa [abs_of_nonpos (sub_nonpos.2 h)])) (Or.inr rfl) (by linarith)

/-! ## Passivity -/

theorem oldPoint_of_sol (hU : Continuous U) {e : PlaneRay} (he : e.U = U) {s t x : ℝ} {z : ℝ → ℝ}
    (h : Sol U s t x z) (hst : s ≤ t) : e.oldPoint s t x (z t) := by
  have hcot : ContinuousOn (fun v => Real.cot (z v / 2)) (Icc s t) := by
    obtain ⟨δ, hδ, hm⟩ := h.margin hst
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have hδπ : min δ 1 < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
    refine (lipschitzOnWith_cot_half hδ' hδπ).continuousOn.comp h.1 fun r hr => ?_
    have := hm r hr
    have := min_le_left δ 1
    exact ⟨by linarith [(hm r hr).1], by linarith [(hm r hr).2]⟩
  set g : ℝ → ℝ := fun r => x - U s + ∫ v in s..r, Real.cot (z v / 2) with hg
  have hgz : ∀ r ∈ Icc s t, g r + U r = z r := fun r hr => by
    rw [h.2.2 r hr]; simp only [hg]; ring
  refine ⟨g, ?_, ?_, fun r hr => ?_⟩
  · simp only [hg, he, intervalIntegral.integral_same]; ring
  · rw [he]; exact hgz t ⟨hst, le_rfl⟩
  · rw [he, hgz r hr]
    refine ⟨h.2.1 r hr, ?_⟩
    have : Fact (r ∈ Icc s t) := ⟨hr⟩
    refine HasDerivWithinAt.const_add _ ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hcot.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1)
      (hcot.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hcot r hr)

theorem sol_of_oldPoint (hU : Continuous U) {e : PlaneRay} (he : e.U = U) {s t x y : ℝ}
    (h : e.oldPoint s t x y) (hst : s ≤ t) : ∃ z, Sol U s t x z ∧ z t = y := by
  obtain ⟨g, hs, ht, hg⟩ := h
  rw [he] at hs ht hg
  have hgc : ContinuousOn g (Icc s t) := fun r hr => (hg r hr).2.continuousWithinAt
  have hzc : ContinuousOn (fun r => g r + U r) (Icc s t) := hgc.add hU.continuousOn
  have hcot : ContinuousOn (fun r => Real.cot ((g r + U r) / 2)) (Icc s t) := by
    intro r hr
    have h1 := (hg r hr).1
    have hsin : Real.sin ((g r + U r) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1])
        (by have := h1.2; unfold fullTurn at this; linarith)).ne'
    have : ContinuousAt Real.cot ((g r + U r) / 2) := by
      have e1 : Real.cot = fun v => Real.cos v / Real.sin v := by
        funext v; exact Real.cot_eq_cos_div_sin v
      rw [e1]
      exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin
    have h2 : ContinuousWithinAt (fun v => (g v + U v) / 2) (Icc s t) r := (hzc r hr).div_const 2
    exact this.comp_continuousWithinAt (f := fun v => (g v + U v) / 2) h2
  refine ⟨fun r => g r + U r, ⟨hzc, fun r hr => (hg r hr).1, fun r hr => ?_⟩, ht⟩
  have h1 : ∫ v in s..r, Real.cot ((g v + U v) / 2) = g r - g s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hgc.mono (Icc_subset_Icc le_rfl hr.2)) (fun v hv => ?_)
      ((hcot.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1)
    have hv' : v ∈ Ioo s t := ⟨hv.1, hv.2.trans_le hr.2⟩
    exact (hg v (Ioo_subset_Icc_self hv')).2.hasDerivAt (Icc_mem_nhds hv'.1 hv'.2)
  dsimp only
  rw [h1]
  linarith

theorem sol_limit (hU : Continuous U) {s t x η : ℝ} (hst : s ≤ t) (hη : 0 < η) (hηπ : η < π)
    {a : ℕ → ℝ} {y : ℕ → ℝ → ℝ} (hy : ∀ k, Sol U s t (a k) (y k))
    (hm : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η (2 * π - η))
    (ha : ∀ r ∈ Icc s t, Tendsto (fun k => y k r) atTop (𝓝 (F U s r x)))
    (hax : Tendsto a atTop (𝓝 x)) : Sol U s t x (fun r => F U s r x) := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun v => Real.cot (v / 2)) (Icc η (2 * π - η)) :=
    ⟨_, lipschitzOnWith_cot_half hη hηπ⟩
  have hGm : ∀ r ∈ Icc s t, F U s r x ∈ Icc η (2 * π - η) := fun r hr =>
    isClosed_Icc.mem_of_tendsto (ha r hr) (Eventually.of_forall fun k => hm k r hr)
  have hint : ∀ r ∈ Icc s t, Tendsto (fun k => ∫ v in s..r, Real.cot (y k v / 2)) atTop
      (𝓝 (∫ v in s..r, Real.cot (F U s v x / 2))) := by
    intro r hr
    have hsub : uIoc s r ⊆ Icc s t := by
      rw [uIoc_of_le hr.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.cot (η / 2)) (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => Eventually.of_forall fun v hv => ?_)
      intervalIntegrable_const (Eventually.of_forall fun v hv => ?_)
    · exact ((hK.continuousOn.comp (hy k).1 (hm k)).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · rw [Real.norm_eq_abs]
      exact abs_cot_half_le_of_mem hη hηπ (hm k v (hsub hv))
    · exact (hK.continuousOn.continuousWithinAt (hGm v (hsub hv))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨ha v (hsub hv), Eventually.of_forall fun k =>
          hm k v (hsub hv)⟩)
  have heq : ∀ r ∈ Icc s t, F U s r x = x + (U r - U s) + ∫ v in s..r, Real.cot (F U s v x / 2) := by
    intro r hr
    refine tendsto_nhds_unique (ha r hr) (((hax.add_const _).add (hint r hr)).congr fun k => ?_)
    exact ((hy k).2.2 r hr).symm
  refine ⟨?_, fun r hr => ?_, heq⟩
  · have hu : TendstoUniformlyOn (fun k r => y k r) (fun r => F U s r x) atTop (Icc s t) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
      have hax' := Metric.tendsto_nhds.1 hax δ hδ
      filter_upwards [hax'] with k hk
      intro r hr
      rw [Real.dist_eq, abs_sub_comm, ← F_solr hU (hy k) hr]
      rw [Real.dist_eq] at hk
      exact (F_lip hU hr.1 (a k) x).trans_lt hk
    exact hu.continuousOn (Eventually.of_forall fun k => (hy k).1).frequently
  · have := hGm r hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- the images of the surviving points accumulate at the image of `c` -/
theorem closure_images (hU : Continuous U) {s t c : ℝ} (hst : s ≤ t) (hc : c ∈ Icc 0 (2 * π))
    (hne : {x | ∃ z, Sol U s t x z}.Nonempty) :
    F U s t c ∈ closure (F U s t '' {x | ∃ z, Sol U s t x z}) := by
  have hπ := Real.pi_pos
  set dom := {x | ∃ z, Sol U s t x z} with hdom
  by_cases hcd : c ∈ closure dom
  · exact image_closure_subset_closure_image (F_cont hU hst) ⟨c, hcd, rfl⟩
  have hopen : IsOpen dom := by
    refine Metric.isOpen_iff.2 fun x ⟨z, hz⟩ => ?_
    obtain ⟨δ, hδ, hm⟩ := hz.margin hst
    refine ⟨δ / 2, by positivity, fun m hm' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hm'
    obtain ⟨y, hy, -⟩ := hz.near hU hδ hm hst hm'.le
    exact ⟨y, hy⟩
  have hcn : c ∉ dom := fun h => hcd (subset_closure h)
  obtain ⟨x0, z0, hz0⟩ := hne
  obtain ⟨δ0, hδ0, hm0⟩ := hz0.margin hst
  set η := min δ0 1 with hη
  have hη0 : 0 < η := lt_min hδ0 one_pos
  have hηπ : η < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hm0' : ∀ r ∈ Icc s t, z0 r ∈ Icc η (2 * π - η) := fun r hr =>
    ⟨(min_le_left _ _).trans (hm0 r hr).1, (hm0 r hr).2.trans (by
      have := min_le_left δ0 1; linarith)⟩
  -- it suffices to find a boundary point `b` of `dom` which `c` merges with
  have fin : ∀ b : ℝ, b ∈ closure dom →
      (∀ δ > 0, ∃ r ∈ Icc s t, |F U s r c - F U s r b| ≤ δ) → F U s t c ∈ closure (F U s t '' dom) := by
    intro b hb h
    have he : F U s t c = F U s t b := by
      refine eq_of_forall_dist_le fun δ hδ => ?_
      obtain ⟨r, hr, h1⟩ := h δ hδ
      rw [Real.dist_eq, F_flow hU hr.1 hr.2 c, F_flow hU hr.1 hr.2 b]
      exact (F_lip hU hr.2 _ _).trans h1
    rw [he]
    exact image_closure_subset_closure_image (F_cont hU hst) ⟨b, hb, rfl⟩
  rcases lt_trichotomy c x0 with hlt | rfl | hgt
  swap; · exact absurd ⟨z0, hz0⟩ hcn
  · have hK : IsCompact (Icc c x0 ∩ domᶜ) := isCompact_Icc.inter_right hopen.isClosed_compl
    obtain ⟨b, hb⟩ := hK.exists_isGreatest ⟨c, ⟨le_rfl, hlt.le⟩, hcn⟩
    have hbx : b < x0 := lt_of_le_of_ne hb.1.1.2 fun h => hb.1.2 (h ▸ ⟨z0, hz0⟩)
    have hin : ∀ x, b < x → x ≤ x0 → x ∈ dom := fun x h1 h2 => by
      by_contra h
      exact absurd (hb.2 ⟨⟨hb.1.1.1.trans h1.le, h2⟩, h⟩) (not_le.2 h1)
    set a : ℕ → ℝ := fun k => b + (x0 - b) / (k + 1) with ha
    have haI : ∀ k, b < a k ∧ a k ≤ x0 := by
      intro k
      have h1 : 0 < (x0 - b) / (k + 1) := div_pos (sub_pos.2 hbx) (by positivity)
      have h2 : (x0 - b) / (k + 1) ≤ x0 - b :=
        div_le_self (sub_pos.2 hbx).le (by simp)
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    have halim : Tendsto a atTop (𝓝 b) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x0 - b)
      simp only [mul_one_div, mul_zero] at this
      simpa [ha] using this.const_add b
    have hbcl : b ∈ closure dom :=
      mem_closure_of_tendsto halim (Eventually.of_forall fun k => hin _ (haI k).1 (haI k).2)
    refine fin b hbcl fun δ hδ => ?_
    have hdie : ∃ r ∈ Icc s t, F U s r b < δ := by
      by_contra hcon
      push Not at hcon
      set η' := min η δ with hη'
      have hη'0 : 0 < η' := lt_min hη0 hδ
      choose y hy using fun k => hin _ (haI k).1 (haI k).2
      have hym : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η' (2 * π - η') := by
        intro k r hr
        rw [← F_solr hU (hy k) hr]
        constructor
        · exact (min_le_right _ _).trans ((hcon r hr).trans (F_mono hU hr.1 (haI k).1.le))
        · refine (F_mono hU hr.1 (haI k).2).trans ?_
          rw [F_solr hU hz0 hr]
          exact (hm0' r hr).2.trans (by have := min_le_left η δ; linarith)
      have hsol : Sol U s t b (fun r => F U s r b) := by
        refine sol_limit hU hst hη'0 ((min_le_left _ _).trans_lt hηπ) hy hym (fun r hr => ?_) halim
        exact (((F_cont hU hr.1).tendsto b).comp halim).congr fun k => F_solr hU (hy k) hr
      exact hb.1.2 ⟨_, hsol⟩
    obtain ⟨r, hr, h1⟩ := hdie
    refine ⟨r, hr, ?_⟩
    have h2 := F_mono hU hr.1 hb.1.1.1
    have h3 := (F_range hU hr.1 hc).1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hK : IsCompact (Icc x0 c ∩ domᶜ) := isCompact_Icc.inter_right hopen.isClosed_compl
    obtain ⟨b, hb⟩ := hK.exists_isLeast ⟨c, ⟨hgt.le, le_rfl⟩, hcn⟩
    have hbx : x0 < b := lt_of_le_of_ne hb.1.1.1 fun h => hb.1.2 (h ▸ ⟨z0, hz0⟩)
    have hin : ∀ x, x0 ≤ x → x < b → x ∈ dom := fun x h1 h2 => by
      by_contra h
      exact absurd (hb.2 ⟨⟨h1, h2.le.trans hb.1.1.2⟩, h⟩) (not_le.2 h2)
    set a : ℕ → ℝ := fun k => b - (b - x0) / (k + 1) with ha
    have haI : ∀ k, x0 ≤ a k ∧ a k < b := by
      intro k
      have h1 : 0 < (b - x0) / (k + 1) := div_pos (sub_pos.2 hbx) (by positivity)
      have h2 : (b - x0) / (k + 1) ≤ b - x0 :=
        div_le_self (sub_pos.2 hbx).le (by simp)
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    have halim : Tendsto a atTop (𝓝 b) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - x0)
      simp only [mul_one_div, mul_zero] at this
      simpa [ha] using this.const_sub b
    have hbcl : b ∈ closure dom :=
      mem_closure_of_tendsto halim (Eventually.of_forall fun k => hin _ (haI k).1 (haI k).2)
    refine fin b hbcl fun δ hδ => ?_
    have hdie : ∃ r ∈ Icc s t, 2 * π - δ < F U s r b := by
      by_contra hcon
      push Not at hcon
      set η' := min η δ with hη'
      have hη'0 : 0 < η' := lt_min hη0 hδ
      choose y hy using fun k => hin _ (haI k).1 (haI k).2
      have hym : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η' (2 * π - η') := by
        intro k r hr
        rw [← F_solr hU (hy k) hr]
        constructor
        · refine le_trans ?_ (F_mono hU hr.1 (haI k).1)
          rw [F_solr hU hz0 hr]
          exact (min_le_left _ _).trans (hm0' r hr).1
        · refine (F_mono hU hr.1 (haI k).2.le).trans ((hcon r hr).trans ?_)
          have := min_le_right η δ; linarith
      have hsol : Sol U s t b (fun r => F U s r b) := by
        refine sol_limit hU hst hη'0 ((min_le_left _ _).trans_lt hηπ) hy hym (fun r hr => ?_) halim
        exact (((F_cont hU hr.1).tendsto b).comp halim).congr fun k => F_solr hU (hy k) hr
      exact hb.1.2 ⟨_, hsol⟩
    obtain ⟨r, hr, h1⟩ := hdie
    refine ⟨r, hr, ?_⟩
    have h2 := F_mono hU hr.1 hb.1.1.2
    have h3 := (F_range hU hr.1 hc).2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

theorem passive (hU : Continuous U) (e : PlaneRay) (he : e.U = U)
    (hX : e.X = fun s => fullTurn - cutv U s) (T : ℝ) : e.passiveTo T := by
  have hπ := Real.pi_pos
  have hcut : ∀ s, e.cut s = cutv U s := fun s => by
    unfold PlaneRay.cut; rw [hX]; ring
  have himg : ∀ {s t x y : ℝ}, s ≤ t → e.oldPoint s t x y →
      y = F U s t x ∧ ∃ z, Sol U s t x z := by
    intro s t x y hst h
    obtain ⟨z, hz, hzt⟩ := sol_of_oldPoint hU he h hst
    exact ⟨by rw [F_sol hU hz hst, hzt], z, hz⟩
  refine ⟨fun s t hst _ x y h => ?_, fun s t hst _ hne => ?_⟩
  · have hst' := hst.le
    obtain ⟨hy, z, hz⟩ := himg hst' h
    obtain ⟨δ0, hδ0, hm0⟩ := hz.margin hst'
    set δ := min δ0 1 with hδ
    have hδ' : 0 < δ := lt_min hδ0 one_pos
    have hδπ : δ < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
    have hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ) := fun r hr =>
      ⟨(min_le_left _ _).trans (hm0 r hr).1, (hm0 r hr).2.trans (by
        have := min_le_left δ0 1; linarith)⟩
    have hm2 : ∀ r ∈ Icc s t, z r ∈ Icc (δ / 2) (2 * π - δ / 2) := fun r hr =>
      ⟨by linarith [(hm r hr).1], by linarith [(hm r hr).2]⟩
    have hyz : y = z t := by rw [hy, F_sol hU hz hst']
    rw [hcut, hcut, cutv_flow hU hst']
    constructor
    · intro hx
      set m := min ((x + cutv U s) / 2) (x + δ / 2) with hm'
      have h1 : x < m := lt_min (by linarith) (by linarith)
      have h2 : m ≤ cutv U s := (min_le_left _ _).trans (by linarith)
      have h3 : |m - x| ≤ δ / 2 := by
        rw [abs_of_pos (sub_pos.2 h1)]
        linarith [min_le_right ((x + cutv U s) / 2) (x + δ / 2)]
      obtain ⟨w, hw, hwm, hge, -⟩ := hz.near hU hδ' hm hst' h3
      have h4 := hz.strict hw hst' (by positivity) (by linarith) hm2 hwm (hge h1.le) h1
      rw [hyz]
      refine h4.trans_le ?_
      rw [← F_sol hU hw hst']
      exact F_mono hU hst' h2
    · intro hx
      set m := max ((x + cutv U s) / 2) (x - δ / 2) with hm'
      have h1 : m < x := max_lt (by linarith) (by linarith)
      have h2 : cutv U s ≤ m := le_trans (by linarith) (le_max_left _ _)
      have h3 : |m - x| ≤ δ / 2 := by
        rw [abs_of_neg (sub_neg.2 h1)]
        linarith [le_max_right ((x + cutv U s) / 2) (x - δ / 2)]
      obtain ⟨w, hw, hwm, -, hle⟩ := hz.near hU hδ' hm hst' h3
      have h4 := hw.strict hz hst' (by positivity) (by linarith) hwm hm2 (hle h1.le) h1
      rw [hyz]
      refine lt_of_le_of_lt ?_ h4
      rw [← F_sol hU hw hst']
      exact F_mono hU hst' h2
  · have hst' := hst.le
    have hS : {y | ∃ x, e.oldPoint s t x y} = F U s t '' {x | ∃ z, Sol U s t x z} := by
      ext y
      constructor
      · rintro ⟨x, h⟩
        obtain ⟨hy, hz⟩ := himg hst' h
        exact ⟨x, hz, hy.symm⟩
      · rintro ⟨x, ⟨z, hz⟩, rfl⟩
        rw [F_sol hU hz hst']
        exact ⟨x, oldPoint_of_sol hU he hz hst'⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hS, hcut, cutv_flow hU hst']
      refine closure_images hU hst' (cutv_mem hU s) ?_
      rw [hS] at hne
      exact hne.of_image
    · rw [hcut] at hy ⊢
      rw [cutv_flow hU hst']
      exact (himg hst' hy).1.symm

/-! ## Measurability -/

theorem measurable_P {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ → ℝ) (hc : ∀ ω, Continuous (W ω))
    (hm : ∀ t, Measurable fun ω => W ω t) (n m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Measurable fun ω => P (W ω) n m s t x := by
  set B : ℝ≥0 → Ω → ℝ := fun r ω => incr (W ω) s r with hB
  have hBm : ∀ r, Measurable (B r) := fun r => (hm _).sub (hm _)
  have hBc : ∀ ω, Continuous (B · ω) := fun ω =>
    (continuous_incr (hc ω) s).comp NNReal.continuous_coe
  have hadm := admissible_drf n m
  obtain ⟨K, hK⟩ := hadm.1
  obtain ⟨M, hM⟩ := hadm.2
  set Up : ℝ≥0 → Ω → ℝ := fun r ω => pathSol (drf n m) x (incr (W ω) s) r with hUp
  have hU : ∀ ω (r : ℝ≥0), Up r ω = x + (∫ v in (0 : ℝ)..r, drf n m (Up v.toNNReal ω)) +
      B r ω • (1 : ℝ) := by
    intro ω r
    simp only [hUp, hB, smul_eq_mul, mul_one]
    rw [pathSol_eq hadm (continuous_incr (hc ω) s) r.coe_nonneg]
    have : ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr (W ω) s) v) =
        ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr (W ω) s) (v.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le r.coe_nonneg] at hv
      simp only [Real.coe_toNNReal _ hv.1]
    rw [this]; ring
  have hUc : ∀ ω, Continuous (Up · ω) := fun ω =>
    (continuousOn_pathSol_Ici hadm (continuous_incr (hc ω) s)).comp_continuous
      NNReal.continuous_coe fun r => r.coe_nonneg
  have hmeas := QuantumZipper.Dynkin.measurable_of_integralEq
    (InteractingSLE.Bessel.natFilt hBm) (InteractingSLE.Bessel.natFilt_adapted hBm) hBc
    (b := drf n m) hK (fun y => by rw [Real.norm_eq_abs]; exact hM y) hU hUc (t - s).toNNReal
  have h := hmeas.mono ((InteractingSLE.Bessel.natFilt hBm).le _) le_rfl
  have e : (fun ω => P (W ω) n m s t x) = Up (t - s).toNNReal := by
    funext ω
    simp only [hUp, P, Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  rw [e]; exact h

theorem measurable_cutv {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ → ℝ)
    (hc : ∀ ω, Continuous (W ω)) (hm : ∀ t, Measurable fun ω => W ω t) (t : ℝ) :
    Measurable fun ω => cutv (W ω) t := by
  refine Measurable.iSup fun k => ?_
  have hk : t - k ≤ t := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine Measurable.iInf fun m => Measurable.iSup fun n => ?_
  exact measurable_P W hc hm n m hk 0

/-- **A passive separator exists for every continuous driver, measurably in the driver.** -/
theorem separator_exists :
    ∃ S : (ℝ → ℝ) → ℝ → ℝ,
      (∀ (Ω : Type) [MeasurableSpace Ω] (W : Ω → ℝ → ℝ), (∀ ω, Continuous (W ω)) →
        (∀ t, Measurable fun ω => W ω t) → ∀ t, Measurable fun ω => S (W ω) t) ∧
      ∀ U : ℝ → ℝ, Continuous U → Continuous (S U) ∧ (∀ s, S U s ∈ Icc 0 fullTurn) ∧
        ∀ e : PlaneRay, e.U = U → e.X = S U → ∀ T, e.passiveTo T := by
  refine ⟨fun U s => fullTurn - cutv U s, fun Ω _ W hc hm t => ?_, fun U hU => ⟨?_, fun s => ?_,
    fun e he hX T => passive hU e he hX T⟩⟩
  · exact (measurable_cutv W hc hm t).const_sub _
  · exact continuous_const.sub (continuous_cutv hU)
  · have h := cutv_mem hU s
    unfold fullTurn
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

end IGBlueprint.Piece.Sep

end PartSep

section PartRay

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal Real

/-! # Reading a generated ray from its stub

A stub `e.prefixTo T` determines the time `T`, the trace of `e` before `T` and the circle driver of
`e` before `T`, all three measurably. -/

namespace IGBlueprint.Piece.Ray

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- The initial piece of a path, with the starting point. -/
def initial (η : ℝ → ℂ) (q : ℝ) : Set ℂ := insert 0 (η '' Iic q)

/-- The paths which start at `0`. -/
def Starts : Set C(ℝ, ℂ) := {η | Tendsto η atBot (𝓝 0)}

theorem measurableSet_starts : MeasurableSet Starts := by
  have h1 : Starts =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext η
    simp only [Starts, mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      obtain ⟨a, ha⟩ := eventually_atBot.1 h0
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, fun t ht => ha t (by linarith)⟩
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with t ht
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hN t ht) hm
  have hc (t : ℝ) : Continuous (fun η : C(ℝ, ℂ) => ‖η t‖) := (continuous_eval_const t).norm
  rw [h1]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (hc t) continuous_const).measurableSet

/-! ## The initial pieces as compact sets -/

def run (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_run {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (run η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [if_pos (le_of_lt hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        rw [if_pos (mem_Iic.1 hy)]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [if_pos le_rfl]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [if_neg (not_le.2 hy)]
        rfl
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [if_neg (not_le.2 hy)]
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold run
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, this]

theorem range_run (η : ℝ → ℂ) (q : ℝ) : range (run η q) = initial η q := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    unfold run
    split_ifs with hu
    · exact mem_insert _ _
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have := Real.log_nonpos hpos.le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp [run]⟩
    · have hle : Real.exp (t - q) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mem_Iic.1 ht
        linarith
      refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle⟩, ?_⟩
      unfold run
      rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
      congr 1
      ring

theorem isCompact_initial {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    IsCompact (initial η q) := by
  rw [← range_run]
  exact isCompact_range (continuous_run hη h0 q)

def piece (q : ℝ) (η : Starts) : NonemptyCompacts ℂ :=
  ⟨⟨initial η.1 q, isCompact_initial η.1.continuous η.2 q⟩, ⟨0, mem_insert _ _⟩⟩

def stretch (q : ℝ) (n : ℕ) (η : C(ℝ, ℂ)) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (η '' Icc (q - n) q), (isCompact_Icc.image η.continuous).insert 0⟩,
    ⟨0, mem_insert _ _⟩⟩

theorem continuous_stretch (q : ℝ) (n : ℕ) : Continuous (stretch q n) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto id (𝓝 η) (𝓝 η))) (Icc (q - n) q) isCompact_Icc
  have h := (Metric.tendstoUniformlyOn_iff.1 hu) (ε / 2) (by positivity)
  filter_upwards [h] with ζ hζ
  have hd : dist (stretch q n ζ) (stretch q n η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · refine ⟨η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩
        rw [dist_comm]
        exact (hζ t ht).le
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · exact ⟨ζ t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hζ t ht).le⟩
  exact lt_of_le_of_lt hd (by linarith)

theorem tendsto_stretch (q : ℝ) (η : Starts) :
    Tendsto (fun n => stretch q n η.1) atTop (𝓝 (piece q η)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhds.1 η.2 (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  obtain ⟨N, hN⟩ := exists_nat_ge (q - a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : dist (stretch q n η.1) (piece q η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, ?_, by rw [dist_self]; positivity⟩
      exact insert_subset_insert (image_mono (fun t ht => mem_Iic.2 ht.2)) hx
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · by_cases hq : q - n ≤ t
        · exact ⟨η.1 t, mem_insert_of_mem _ ⟨t, ⟨hq, ht⟩, rfl⟩, by rw [dist_self]; positivity⟩
        · refine ⟨0, mem_insert _ _, (ha t ?_).le⟩
          linarith [not_le.1 hq]
  exact lt_of_le_of_lt hd (by linarith)

theorem measurable_piece0 (q : ℝ) : Measurable (piece q) := by
  refine measurable_of_tendsto_metrizable (f := fun n (η : Starts) => stretch q n η.1)
    (fun n => ((continuous_stretch q n).comp continuous_subtype_val).measurable) ?_
  exact tendsto_pi_nhds.2 fun η => tendsto_stretch q η

/-- the path run from time `q` -/
def shift (q : ℝ) (η : Starts) : Starts :=
  ⟨η.1.comp ⟨fun x => x + q, by fun_prop⟩, η.2.comp (tendsto_atBot_add_const_right _ q tendsto_id)⟩

theorem piece_eq_shift (q : ℝ) (η : Starts) : piece q η = piece 0 (shift q η) := by
  refine NonemptyCompacts.ext ?_
  show initial η.1 q = initial (shift q η).1 0
  unfold initial
  congr 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - q, mem_Iic.2 (by linarith [mem_Iic.1 ht]), ?_⟩
    show η.1 (t - q + q) = η.1 t
    rw [sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + q, mem_Iic.2 (by linarith [mem_Iic.1 ht]), rfl⟩

theorem continuous_shift : Continuous fun p : ℝ × Starts => shift p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun x : (ℝ × Starts) × ℝ => x.1.2.1 (x.2 + x.1.1)
  exact ContinuousEval.continuous_eval.comp
    (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.add (continuous_fst.comp continuous_fst)))

theorem measurable_piece {α : Type*} [MeasurableSpace α] {q : α → ℝ} {η : α → Starts}
    (hq : Measurable q) (hη : Measurable η) : Measurable fun a => piece (q a) (η a) := by
  have h : (fun a => piece (q a) (η a)) = fun a => piece 0 (shift (q a) (η a)) :=
    funext fun a => piece_eq_shift _ _
  rw [h]
  exact (measurable_piece0 0).comp (continuous_shift.measurable.comp (hq.prodMk hη))

theorem measurable_eval {α : Type*} [MeasurableSpace α] {q : α → ℝ} {η : α → Starts}
    (hq : Measurable q) (hη : Measurable η) : Measurable fun a => (η a).1 (q a) := by
  have h : Continuous fun p : ℝ × Starts => p.2.1 p.1 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  exact h.measurable.comp (hq.prodMk hη)

/-! ## The stub as a raw curve -/

/-- Curves at matching cost zero have the same initial images. -/
theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (s : unitInterval) :
    ∃ σ : unitInterval, f '' Iic s = g '' Iic σ := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (f u) (g (e u)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : matchCost f g < 1 / ((n : ℝ) + 1) := by rw [h]; positivity
    unfold matchCost at hlt
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ e : unitInterval ≃o unitInterval,
        r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty from
        ⟨_, OrderIso.refl _, rfl⟩) hlt
    refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
    exact ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  choose e he using hex
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n s)
    fun _ => mem_univ _
  have hlim : ∀ (u : ℕ → unitInterval) (a b : unitInterval) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto u atTop (𝓝 a) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 b) → f a = g b := by
    intro u a b ψ hψ hu hv
    have h1 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop
        (𝓝 (dist (f a) (g b))) :=
      ((f.continuous.tendsto a).comp hu).dist ((g.continuous.tendsto b).comp hv)
    have h2 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_trans (CurveBorel.dist_le_sdist _ _) (le_trans (he (ψ n) (u n)).le ?_)
      have : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, -, ψ, hψ, hb⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u)
      fun _ => mem_univ _
    have hbσ : b ≤ σ := le_of_tendsto_of_tendsto' hb (hσ.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    refine ⟨b, hbσ, ?_⟩
    exact (hlim (fun _ => u) u b (φ ∘ ψ) (hφ.comp hψ) tendsto_const_nhds hb).symm
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_eq_of_le (mem_Iic.1 hv) with hlt | heq
    · have hev : ∀ᶠ n in atTop, v ≤ e (φ n) s :=
        (hσ.eventually (Ioi_mem_nhds hlt)).mono fun _ hn => le_of_lt hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm v with hu
      have hus : ∀ n, u n ≤ s := by
        intro n
        have := (e (φ (n + N))).symm.monotone (hN (n + N) (by omega))
        simpa [hu] using this
      obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (x := u) fun _ => mem_univ _
      have has : a ≤ s := le_of_tendsto' ha fun n => hus _
      refine ⟨a, has, ?_⟩
      refine hlim (u ∘ ψ) a v (fun n => φ (ψ n + N)) (fun i j hij => hφ ?_) ha ?_
      · have := hψ hij; omega
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hu]
    · subst heq
      exact ⟨s, mem_Iic.2 le_rfl, hlim (fun _ => s) s v φ hφ tendsto_const_nhds hσ⟩

/-- A Borel version of the capacity. -/
def cap : NonemptyCompacts ℂ → ℝ := Classical.choose N24_3.exists_measurable_hullCapacity

theorem measurable_cap : Measurable cap :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).1

theorem cap_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull) :
    cap K = N23_1.hullCapacity K :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).2 hK

theorem piece_mem {η : Starts} {q : ℝ} (hn : ∃ t : ℝ, t ≤ q ∧ η.1 t ≠ 0) :
    piece q η ∈ N23_1.ExteriorHull := by
  have hc := continuous_run η.1.continuous η.2 q
  have hcp : Continuous fun u => (pt (run η.1 q u) : Sph) := OnePoint.continuous_coe.comp hc
  have himg : pt '' (piece q η : Set ℂ) = range fun u => pt (run η.1 q u) := by
    change pt '' initial η.1 q = _
    rw [← range_run, ← range_comp]
    rfl
  refine N23_1.mem_exteriorHull_of_continuum (mem_insert _ _) ?_ ?_ ?_
  · rw [himg]
    exact isConnected_range hcp
  · obtain ⟨t, ht, h0⟩ := hn
    refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, pt (η.1 t), ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩,
      fun h => h0 (OnePoint.coe_injective h).symm⟩
  · rw [himg]
    have hq : IsQuotientMap (rangeFactorization fun u => pt (run η.1 q u)) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hcp.subtype_mk _)
    haveI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem capacity_mono {K L : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull)
    (hL : L ∈ N23_1.ExteriorHull) (h : (K : Set ℂ) ⊆ L) :
    N23_1.hullCapacity K ≤ N23_1.hullCapacity L := by
  have hsub : unboundedComp (L : Set ℂ) ⊆ unboundedComp (K : Set ℂ) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))
  rcases hsub.eq_or_ssubset with he | hs
  · have h1 := N23_1.reciprocal_hullChart hK
    have h2 := N23_1.reciprocal_hullChart hL
    have h1' : reciprocalDisk (L : Set ℂ) (N23_1.hullCapacity K) (N23_1.hullChart K) := by
      unfold reciprocalDisk at h1 ⊢
      rwa [he]
    exact (N26_1.reciprocalDisk_time_unique hL.1 h1' h2).le
  · exact (N24_3.hullCapacity_lt hK hL hs).le

/-- the stub coded by the time `p.1` and the path `p.2` -/
def raw (p : ℝ × Starts) : RawCurve :=
  ⟨fun u => pt (run p.2.1 p.1 u),
    OnePoint.continuous_coe.comp (continuous_run p.2.1.continuous p.2.2 p.1)⟩

theorem measurable_raw : Measurable raw := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun p : ℝ × Starts => (pt (run p.2.1 p.1 u) : Sph)
  refine OnePoint.continuous_coe.measurable.comp ?_
  unfold run
  split_ifs
  · exact measurable_const
  · exact measurable_eval (measurable_fst.add_const _) measurable_snd

theorem raw_image (p : ℝ × Starts) (q : ℝ) (v : unitInterval) (hv : (v : ℝ) = Real.exp q)
    (hq : q ≤ 0) : raw p '' Iic v = pt '' initial p.2.1 (p.1 + q) := by
  have hv0 : 0 < (v : ℝ) := hv ▸ Real.exp_pos q
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨run p.2.1 p.1 u, ?_, rfl⟩
    unfold run
    split_ifs with h0
    · exact mem_insert _ _
    · have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm h0)
      refine mem_insert_of_mem _ ⟨_, mem_Iic.2 ?_, rfl⟩
      have huv : (u : ℝ) ≤ v := hu
      have := Real.log_le_log hu0 huv
      rw [hv, Real.log_exp] at this
      linarith
  · rintro _ ⟨z, (rfl | ⟨t, ht, rfl⟩), rfl⟩
    · refine ⟨0, v.2.1, ?_⟩
      show pt (run p.2.1 p.1 0) = pt 0
      simp [run]
    · have htq : t - p.1 ≤ q := by linarith [mem_Iic.1 ht]
      have h1 : Real.exp (t - p.1) ≤ 1 := Real.exp_le_one_iff.2 (htq.trans hq)
      refine ⟨⟨Real.exp (t - p.1), (Real.exp_pos _).le, h1⟩, ?_, ?_⟩
      · show Real.exp (t - p.1) ≤ (v : ℝ)
        rw [hv]
        exact Real.exp_le_exp.2 htq
      · show pt (run p.2.1 p.1 _) = pt (p.2.1 t)
        unfold run
        rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
        congr 2
        ring

/-- The codes: the path stops at the time `p.1`, and its initial pieces have the right capacity. -/
def Codes : Set (ℝ × Starts) :=
  {p | (∀ s : ℝ, p.2.1 (max s p.1) = p.2.1 p.1) ∧ ∀ q : ℚ, q ≤ 0 →
    (∃ t : ℚ, t ≤ q ∧ p.2.1 (p.1 + t) ≠ 0) ∧ cap (piece (p.1 + q) p.2) = p.1 + q}

theorem measurableSet_codes : MeasurableSet Codes := by
  have h : Codes = {p : ℝ × Starts | ∀ s : ℝ, p.2.1 (max s p.1) = p.2.1 p.1} ∩
      ⋂ q : ℚ, ⋂ _ : q ≤ 0, (⋃ t : ℚ, ⋃ _ : t ≤ q, {p : ℝ × Starts | p.2.1 (p.1 + t) ≠ 0}) ∩
        {p : ℝ × Starts | cap (piece (p.1 + q) p.2) = p.1 + q} := by
    ext p
    simp [Codes]
  have hev : ∀ f : ℝ × Starts → ℝ, Continuous f → Continuous fun p : ℝ × Starts => p.2.1 (f p) :=
    fun f hf => ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk hf)
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · rw [setOf_forall]
    refine (isClosed_iInter fun s => ?_).measurableSet
    exact isClosed_eq (hev _ (continuous_const.max continuous_fst)) (hev _ continuous_fst)
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun (hev _ (continuous_fst.add continuous_const))
      continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp
      (measurable_piece (measurable_fst.add_const _) measurable_snd))
      (measurable_fst.add_const _)

theorem eq_of_raw {p p' : ℝ × Starts} (hp : p ∈ Codes) (hp' : p' ∈ Codes)
    (h : Curve.ofRaw (raw p) = Curve.ofRaw (raw p')) : p = p' := by
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hmc' := matchCost_eq_zero_of_ofRaw_eq h.symm
  have hm : ∀ p : ℝ × Starts, p ∈ Codes → ∀ q : ℚ, q ≤ 0 →
      piece (p.1 + q) p.2 ∈ N23_1.ExteriorHull ∧
        N23_1.hullCapacity (piece (p.1 + q) p.2) = p.1 + q := by
    intro p hp q hq
    obtain ⟨⟨t, ht, h0⟩, hc⟩ := hp.2 q hq
    have ht' : (t : ℝ) ≤ q := by exact_mod_cast ht
    have hmem := piece_mem (η := p.2) (q := p.1 + q) ⟨p.1 + t, by linarith, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans hc⟩
  -- an initial piece of one is an initial piece of the other
  have hpiece : ∀ p p' : ℝ × Starts, p ∈ Codes → matchCost (raw p) (raw p') = 0 →
      ∀ q : ℚ, q ≤ 0 → ∃ σ : ℝ, σ ≤ 0 ∧ initial p.2.1 (p.1 + q) = initial p'.2.1 (p'.1 + σ) := by
    intro p p' hp hmc q hq
    have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    set u : unitInterval := ⟨Real.exp q, (Real.exp_pos _).le, Real.exp_le_one_iff.2 hq'⟩ with hu
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [raw_image p q u rfl hq'] at hv
    have hv0 : 0 < (v : ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      obtain ⟨⟨t, ht, hne⟩, -⟩ := hp.2 q hq
      have ht' : (t : ℝ) ≤ q := by exact_mod_cast ht
      have : pt (p.2.1 (p.1 + t)) ∈ raw p' '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨p.1 + t, mem_Iic.2 (by linarith), rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w : ℝ) = 0 := by
        have h1 : (w : ℝ) ≤ v := hw
        exact le_antisymm (h1.trans h0.symm.le) w.2.1
      change pt (run p'.2.1 p'.1 w) = _ at hwz
      unfold run at hwz
      rw [if_pos hw0] at hwz
      exact hne (OnePoint.coe_injective hwz).symm
    have hσ : Real.log v ≤ 0 := Real.log_nonpos v.2.1 v.2.2
    rw [raw_image p' (Real.log v) v (Real.exp_log hv0).symm hσ] at hv
    exact ⟨Real.log v, hσ, OnePoint.coe_injective.image_injective hv⟩
  have h0 : (0 : ℚ) ≤ 0 := le_rfl
  have hT : p.1 = p'.1 ∧ initial p.2.1 p.1 = initial p'.2.1 p'.1 := by
    obtain ⟨σ, hσ, e1⟩ := hpiece p p' hp hmc 0 h0
    obtain ⟨σ', hσ', e2⟩ := hpiece p' p hp' hmc' 0 h0
    simp only [Rat.cast_zero, add_zero] at e1 e2
    have mono : ∀ (ξ : Starts) (a b : ℝ), a ≤ b → initial ξ.1 a ⊆ initial ξ.1 b := fun ξ a b hab =>
      insert_subset_insert (image_mono (Iic_subset_Iic.2 hab))
    have heq : initial p.2.1 p.1 = initial p'.2.1 p'.1 := by
      refine Subset.antisymm ?_ ?_
      · rw [e1]; exact mono _ _ _ (by linarith)
      · rw [e2]; exact mono _ _ _ (by linarith)
    refine ⟨?_, heq⟩
    have c1 := (hm p hp 0 h0).2
    have c2 := (hm p' hp' 0 h0).2
    simp only [Rat.cast_zero, add_zero] at c1 c2
    have : piece p.1 p.2 = piece p'.1 p'.2 := NonemptyCompacts.ext heq
    rw [this, c2] at c1
    exact c1.symm
  obtain ⟨hT, -⟩ := hT
  have hsame : ∀ q : ℚ, q ≤ 0 → initial p.2.1 (p.1 + q) = initial p'.2.1 (p.1 + q) := by
    intro q hq
    have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    obtain ⟨σ, hσ, e1⟩ := hpiece p p' hp hmc q hq
    have hσq : σ = q := by
      obtain ⟨hmem, hc⟩ := hm p hp q hq
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        have hr0 : r ≤ 0 := by
          have : (r : ℝ) ≤ 0 := hr2.le.trans hσ
          exact_mod_cast this
        obtain ⟨hmr, hcr⟩ := hm p' hp' r hr0
        have hsub : (piece (p'.1 + r) p'.2 : Set ℂ) ⊆ piece (p.1 + q) p.2 := by
          change initial p'.2.1 (p'.1 + r) ⊆ initial p.2.1 (p.1 + q)
          rw [e1]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        linarith
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        have hr0 : r ≤ 0 := by
          have : (r : ℝ) ≤ 0 := hr2.le.trans hq'
          exact_mod_cast this
        obtain ⟨hmr, hcr⟩ := hm p' hp' r hr0
        have hsub : (piece (p.1 + q) p.2 : Set ℂ) ⊆ piece (p'.1 + r) p'.2 := by
          change initial p.2.1 (p.1 + q) ⊆ initial p'.2.1 (p'.1 + r)
          rw [e1]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        linarith
    rw [e1, hσq, hT]
  have hlt : ∀ s : ℝ, s < p.1 → p.2.1 s = p'.2.1 s := by
    intro s hs
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 (p.2.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 (p'.2.1.continuous.continuousAt (x := s))
      (ε / 2) (by positivity)
    set d := min (min d1 d2) (p.1 - s) with hd
    have hd0 : 0 < d := lt_min (lt_min hd1 hd2) (sub_pos.2 hs)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - p.1 - d < s - p.1 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s - p.1 < s - p.1 + d by linarith)
    have hdle : d ≤ p.1 - s := min_le_right _ _
    have hb0 : b ≤ 0 := by
      have : (b : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have ha0 : a ≤ 0 := by
      have : (a : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hne : ¬ initial p.2.1 (p.1 + b) ⊆ initial p.2.1 (p.1 + a) := by
      intro hsub
      have h3 := capacity_mono (hm p hp b hb0).1 (hm p hp a ha0).1 hsub
      rw [(hm p hp b hb0).2, (hm p hp a ha0).2] at h3
      linarith
    obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
    have hfind : ∀ ξ : Starts, z ∈ initial ξ.1 (p.1 + b) → z ∉ initial ξ.1 (p.1 + a) →
        ∃ t : ℝ, p.1 + a < t ∧ t ≤ p.1 + b ∧ ξ.1 t = z := by
      intro ξ hb ha
      rcases hb with rfl | ⟨t, ht, rfl⟩
      · exact absurd (mem_insert _ _) ha
      · exact ⟨t, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨t, hle, rfl⟩), ht, rfl⟩
    obtain ⟨t, hta, htb, htz⟩ := hfind p.2 hzb hza
    obtain ⟨t', hta', htb', htz'⟩ := hfind p'.2 (hsame b hb0 ▸ hzb) (hsame a ha0 ▸ hza)
    have hclose : ∀ r : ℝ, p.1 + a < r → r ≤ p.1 + b → dist r s < min d1 d2 := by
      intro r hr1 hr2
      have : d ≤ min d1 d2 := min_le_left _ _
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have e1 := h1 (lt_of_lt_of_le (hclose t hta htb) (min_le_left _ _))
    have e2 := h2 (lt_of_lt_of_le (hclose t' hta' htb') (min_le_right _ _))
    rw [htz, dist_comm] at e1
    rw [htz'] at e2
    calc dist (p.2.1 s) (p'.2.1 s) ≤ dist (p.2.1 s) z + dist z (p'.2.1 s) := dist_triangle _ _ _
      _ ≤ ε := by linarith
  have hle : ∀ s : ℝ, s ≤ p.1 → p.2.1 s = p'.2.1 s := by
    have hcl : IsClosed {s : ℝ | p.2.1 s = p'.2.1 s} :=
      isClosed_eq p.2.1.continuous p'.2.1.continuous
    intro s hs
    have := hcl.closure_subset_iff.2 (fun x hx => hlt x hx : Iio p.1 ⊆ _)
    rw [closure_Iio] at this
    exact this hs
  refine Prod.ext hT (Subtype.ext (ContinuousMap.ext fun s => ?_))
  rcases le_total s p.1 with hs | hs
  · exact hle s hs
  · have h1 := hp.1 s
    have h2 := hp'.1 s
    rw [max_eq_left hs] at h1
    rw [← hT, max_eq_left hs] at h2
    rw [h1, h2]
    exact hle _ le_rfl

/-! ## Generated rays -/

theorem continuous_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem continuousU_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.U :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem reciprocal_of_generated {e : PlaneRay} (he : e.generated) (s : ℝ) :
    reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  ((he s).2.2.2 s le_rfl).2.1.1

theorem reciprocal_of_geometric {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) {s : ℝ}
    (hs : s ≤ T) : reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  (he.2.2.2 s hs).2.1.1

/-- the path of a ray, stopped at `T` -/
def stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) : Starts :=
  ⟨⟨fun s => e.η (min s T), he.2.2.1.comp_continuous (continuous_id.min continuous_const)
      fun s => min_le_right s T⟩,
    he.1.congr' (by
      filter_upwards [eventually_le_atBot T] with s hs
      show e.η s = e.η (min s T)
      rw [min_eq_left hs])⟩

theorem initial_stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) (q : ℝ) (hq : q ≤ T) :
    initial (stopped e T he).1 q = initial e.η q := by
  unfold initial
  congr 1
  refine image_congr fun s hs => ?_
  show e.η (min s T) = e.η s
  rw [min_eq_left ((mem_Iic.1 hs).trans hq)]

theorem codes_stopped (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) :
    (T, stopped e T he) ∈ Codes := by
  refine ⟨fun s => ?_, fun q hq => ?_⟩
  · show e.η (min (max s T) T) = e.η (min T T)
    rw [min_eq_right (le_max_right _ _), min_self]
  have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
  have hrec : ∀ s : ℝ, s ≤ T → reciprocalDisk (piece s (stopped e T he) : Set ℂ) s
      (exteriorInverse (piece s (stopped e T he) : Set ℂ) s) := by
    intro s hs
    change reciprocalDisk (initial (stopped e T he).1 s) s
      (exteriorInverse (initial (stopped e T he).1 s) s)
    rw [initial_stopped e T he s hs]
    exact reciprocal_of_geometric he hs
  have hTq : T + q ≤ T := by linarith
  have hnt : ∃ t : ℚ, t ≤ q ∧ (stopped e T he).1 (T + t) ≠ 0 := by
    by_contra hno
    push Not at hno
    set c : C(ℝ, ℂ) := (stopped e T he).1 with hc
    have hzero : ∀ s : ℝ, s ≤ T + q → initial c s = {0} := by
      intro s hs
      have hz : ∀ t : ℝ, t ≤ T + q → c t = 0 := by
        have hcl : IsClosed {t : ℝ | c (T + t) = 0} :=
          isClosed_eq (c.continuous.comp (continuous_const.add continuous_id)) continuous_const
        have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
        have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | c (T + t) = 0} := by
          refine hcl.closure_subset_iff.2 ?_
          rintro _ ⟨hx, r, rfl⟩
          have : (r : ℝ) < q := hx
          exact hno r (le_of_lt (by exact_mod_cast this))
        have h3 := closure_mono (hsub.trans h2)
        rw [closure_Iio, hcl.closure_eq] at h3
        intro t ht
        have := h3 (show t - T ∈ Iic (q : ℝ) from mem_Iic.2 (by linarith))
        simpa using this
      apply Subset.antisymm
      · rintro z (rfl | ⟨t, ht, rfl⟩)
        · rfl
        · exact hz t (le_trans ht hs)
      · rintro z rfl
        exact mem_insert _ _
    have h1 : reciprocalDisk ({0} : Set ℂ) (T + q)
        (exteriorInverse (piece (T + q) (stopped e T he) : Set ℂ) (T + q)) := by
      have := hrec _ hTq
      change reciprocalDisk (initial c (T + q)) _ _ at this
      rwa [hzero _ le_rfl] at this
    have h2 : reciprocalDisk ({0} : Set ℂ) (T + q - 1)
        (exteriorInverse (piece (T + q - 1) (stopped e T he) : Set ℂ) (T + q - 1)) := by
      have := hrec (T + q - 1) (by linarith)
      change reciprocalDisk (initial c (T + q - 1)) _ _ at this
      rwa [hzero _ (by linarith)] at this
    have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
    linarith
  refine ⟨hnt, ?_⟩
  have hmem : piece (T + q) (stopped e T he) ∈ N23_1.ExteriorHull :=
    ⟨mem_insert _ _, T + q, hrec _ hTq⟩
  exact (cap_eq hmem).trans (N27_1.hullCapacity_eq (hrec _ hTq) (mem_insert _ _))

theorem prefix_eq (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) :
    e.prefixTo T = Curve.ofRaw (raw (T, stopped e T he)) := by
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, raw (T, stopped e T he) u =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) u := by
    intro u
    show pt (run (stopped e T he).1 T u) = if (u : ℝ) ≤ 0 then pt 0 else pt (e.η (T + Real.log u))
    unfold run
    by_cases h : (u : ℝ) = 0
    · rw [if_pos h, if_pos h.le]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => h (le_antisymm hle u.2.1)
      rw [if_neg h, if_neg h0]
      show pt (e.η (min (T + Real.log u) T)) = _
      rw [min_eq_left (by have := Real.log_nonpos u.2.1 u.2.2; linarith)]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- **The time and the path are Borel functions of the stub.** -/
theorem exists_code :
    ∃ ψ : Curve → ℝ × C(ℝ, ℂ), Measurable ψ ∧ ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T →
      (ψ (e.prefixTo T)).1 = T ∧ ∀ s, (ψ (e.prefixTo T)).2 s = e.η (min s T) := by
  haveI : StandardBorelSpace Starts := measurableSet_starts.standardBorel
  haveI : StandardBorelSpace Codes := measurableSet_codes.standardBorel
  have hf : Measurable fun c : Codes => Curve.ofRaw (raw c.1) :=
    CurveBorel.continuous_ofRaw.measurable.comp (measurable_raw.comp measurable_subtype_coe)
  have hinj : Function.Injective fun c : Codes => Curve.ofRaw (raw c.1) := fun c c' h =>
    Subtype.ext (eq_of_raw c.2 c'.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨ψ, hψ, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun c : Codes => (c.1.1, (c.1.2.1 : C(ℝ, ℂ))))
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)))
    (fun _ => ⟨(0, 0)⟩)
  refine ⟨ψ, hψ, fun e T he => ?_⟩
  have h := congrFun hcomp ⟨(T, stopped e T he), codes_stopped e T he⟩
  have h' : ψ (e.prefixTo T) = (T, (stopped e T he).1) := by
    rw [prefix_eq e T he]; exact h
  rw [h']
  exact ⟨rfl, fun s => rfl⟩

/-! ## The circle driver -/

/-- a measurable choice of the zero of `f a` on the closed half disk -/
def half : Set ℂ := closedBall 0 (1 / 2)

instance : Nonempty half := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩

def dseq (k : ℕ) : ℂ := (TopologicalSpace.denseSeq half k).1

theorem exists_zero {α : Type*} [MeasurableSpace α] (f : α → ℂ → ℝ)
    (hf : ∀ w, Measurable fun a => f a w) :
    ∃ Z : α → ℂ, Measurable Z ∧ ∀ a, ContinuousOn (f a) half → (∀ w, 0 ≤ f a w) →
      ∀ w₀ ∈ half, f a w₀ = 0 → (∀ w ∈ half, f a w = 0 → w = w₀) → Z a = w₀ := by
  classical
  have hex : ∀ (n : ℕ) (a : α), ∃ k : ℕ, f a (dseq k) < 1 / (n + 1) ∨
      ∀ j, ¬ f a (dseq j) < 1 / (n + 1) := by
    intro n a
    by_cases h : ∃ j, f a (dseq j) < 1 / (n + 1)
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  set κ : ℕ → α → ℕ := fun n a => Nat.find (hex n a) with hκ
  have hκm : ∀ n, Measurable (κ n) := by
    intro n
    refine measurable_find (hex n) fun k => ?_
    refine (measurableSet_lt (hf _) measurable_const).union ?_
    show MeasurableSet {a | ∀ j, ¬ f a (dseq j) < 1 / ((n : ℝ) + 1)}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => (measurableSet_lt (hf _) measurable_const).compl
  have hd : ∀ n, Measurable fun a => dseq (κ n a) := fun n =>
    (measurable_from_nat (f := dseq)).comp (hκm n)
  refine ⟨fun a => ⟨limsup (fun n => (dseq (κ n a)).re) atTop,
    limsup (fun n => (dseq (κ n a)).im) atTop⟩, ?_, ?_⟩
  · have h1 : Measurable fun a => limsup (fun n => (dseq (κ n a)).re) atTop :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hd n)
    have h2 : Measurable fun a => limsup (fun n => (dseq (κ n a)).im) atTop :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hd n)
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
  intro a hc h0 w₀ hw₀ hz huniq
  have hsmall : ∀ n : ℕ, f a (dseq (κ n a)) < 1 / (n + 1) := by
    intro n
    have hj : ∃ j, f a (dseq j) < 1 / (n + 1) := by
      have h1 := (hc w₀ hw₀)
      have h2 : ∀ᶠ w in 𝓝[half] w₀, f a w < 1 / (n + 1) :=
        h1.eventually (gt_mem_nhds (by rw [hz]; positivity))
      obtain ⟨u, hu, husub⟩ := mem_nhdsWithin.1 h2
      have hopen : IsOpen (Subtype.val ⁻¹' u : Set half) := hu.preimage continuous_subtype_val
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq half).exists_mem_open hopen
        ⟨⟨w₀, hw₀⟩, husub.1⟩
      exact ⟨k, husub.2 ⟨hk, (TopologicalSpace.denseSeq half k).2⟩⟩
    rcases Nat.find_spec (hex n a) with h | h
    · exact h
    · obtain ⟨j, hj⟩ := hj
      exact absurd hj (h j)
  have hlim : Tendsto (fun n => dseq (κ n a)) atTop (𝓝 w₀) := by
    have hcomp : IsCompact half := isCompact_closedBall _ _
    have hmem : ∀ n, dseq (κ n a) ∈ half := fun n => (TopologicalSpace.denseSeq half _).2
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun w hw hcl => ?_
    refine huniq w hw ?_
    obtain ⟨φ, hφ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
    have h1 : Tendsto (fun n => f a (dseq (κ (φ n) a))) atTop (𝓝 (f a w)) :=
      (hc w hw).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hmem _⟩)
    have h2 : Tendsto (fun n => f a (dseq (κ (φ n) a))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => h0 _) (fun n => (hsmall (φ n)).le.trans ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact tendsto_nhds_unique h1 h2
  have h1 : limsup (fun n => (dseq (κ n a)).re) atTop = w₀.re :=
    ((Complex.continuous_re.tendsto w₀).comp hlim).limsup_eq
  have h2 : limsup (fun n => (dseq (κ n a)).im) atTop = w₀.im :=
    ((Complex.continuous_im.tendsto w₀).comp hlim).limsup_eq
  exact Complex.ext h1 h2

/-- the radial solutions do not decrease in modulus -/
theorem norm_diskSol_mono {W : Angle} {t : ℝ≥0} {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W t z y)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) : ‖y u‖ ≤ ‖y t‖ := by
  have hD : ∀ v ∈ Icc (0 : ℝ) t, ‖y v‖ < 1 := fun v hv => mem_ball_zero_iff.1 (h.2.1 hv)
  have hyc : ContinuousOn y (Icc 0 (t : ℝ)) := fun v hv => (h.2.2 v hv).continuousWithinAt
  have hre : ∀ ξ : ℂ, ‖ξ‖ < 1 → 0 ≤ (radQ ξ).re := by
    intro ξ hξ
    have e : (radQ ξ).re = (1 - Complex.normSq ξ) / Complex.normSq (1 - ξ) := by
      unfold radQ
      rw [Complex.div_re, ← add_div]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.normSq_apply]
      ring
    rw [e]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ξ]
  set N : ℝ → ℝ := fun v => (y v).re * (y v).re + (y v).im * (y v).im with hN
  have hNn : ∀ v, N v = ‖y v‖ ^ 2 := fun v => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hmono : MonotoneOn N (Icc 0 (t : ℝ)) := by
    set d : ℝ → ℂ := fun v => y v * radQ (y v * cis (-W v.toNNReal)) with hd
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun v => (d v).re * (y v).re + (y v).re * (d v).re +
        ((d v).im * (y v).im + (y v).im * (d v).im))
      (convex_Icc _ _) ?_ (fun v hv => ?_) (fun v hv => ?_)
    · exact ((Complex.continuous_re.comp_continuousOn hyc).mul
        (Complex.continuous_re.comp_continuousOn hyc)).add
        ((Complex.continuous_im.comp_continuousOn hyc).mul
          (Complex.continuous_im.comp_continuousOn hyc))
    · have hv' := interior_subset hv
      have h1 := (h.2.2 v hv').mono (interior_subset (s := Icc (0 : ℝ) t))
      have r : HasDerivWithinAt (fun v => (y v).re) (d v).re (interior (Icc (0 : ℝ) t)) v :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt v h1
      have i : HasDerivWithinAt (fun v => (y v).im) (d v).im (interior (Icc (0 : ℝ) t)) v :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt v h1
      exact (r.mul r).add (i.mul i)
    · have hv' := interior_subset hv
      set ξ := y v * cis (-W v.toNNReal) with hξ
      have h2 : ‖ξ‖ < 1 := by rw [hξ, norm_mul, norm_cis, mul_one]; exact hD v hv'
      have e : (d v).re * (y v).re + (y v).re * (d v).re +
          ((d v).im * (y v).im + (y v).im * (d v).im) =
          2 * ((y v).re * (y v).re + (y v).im * (y v).im) * (radQ ξ).re := by
        simp only [hd, ← hξ, Complex.mul_re, Complex.mul_im]
        ring
      rw [e]
      have := hre ξ h2
      have : 0 ≤ (y v).re * (y v).re + (y v).im * (y v).im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      positivity
  have h1 := hmono hu ⟨t.coe_nonneg, le_rfl⟩ hu.2
  rw [hNn, hNn] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

def z0 : ℂ := 1 / 2

theorem norm_z0 : ‖z0‖ = 1 / 2 := by simp [z0]

theorem z0_mem : z0 ∈ D := mem_ball_zero_iff.2 (by rw [norm_z0]; norm_num)

/-- **The radial field at time `0` read from the preimages of `z0`.** -/
theorem tendsto_preimage {W : Angle} (hW : Continuous W) {t : ℕ → ℝ≥0} (ht0 : ∀ n, 0 < t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 0)) {w : ℕ → ℂ} {y : ℕ → ℝ → ℂ}
    (hy : ∀ n, DiskSol W (t n) (w n) (y n)) (hend : ∀ n, y n (t n) = z0) :
    Tendsto (fun n => (z0 - w n) / (t n : ℝ)) atTop (𝓝 (z0 * radQ (z0 * cis (-W 0)))) := by
  set G : ℂ → ℝ≥0 → ℂ := fun v u => v * radQ (v * cis (-W u)) with hG
  have hle : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖y n u‖ ≤ 1 / 2 := fun n u hu => by
    have := norm_diskSol_mono (hy n) hu
    rwa [hend n, norm_z0] at this
  have hQ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 2 → ‖radQ ξ‖ ≤ 3 := by
    intro ξ hξ
    have h1 : 1 / 2 ≤ ‖1 - ξ‖ := by
      have := norm_sub_norm_le (1 : ℂ) ξ
      rw [norm_one] at this
      linarith
    unfold radQ
    rw [norm_div, div_le_iff₀ (by linarith)]
    have := norm_add_le (1 : ℂ) ξ
    rw [norm_one] at this
    linarith
  have hbd : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖G (y n u) u.toNNReal‖ ≤ 3 / 2 := by
    intro n u hu
    have h1 := hle n u hu
    have h2 := hQ (y n u * cis (-W u.toNNReal)) (by rwa [norm_mul, norm_cis, mul_one])
    simp only [hG, norm_mul]
    nlinarith [norm_nonneg (y n u), norm_nonneg (radQ (y n u * cis (-W u.toNNReal)))]
  have hderiv : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n),
      HasDerivWithinAt (y n) (G (y n u) u.toNNReal) (Icc 0 (t n : ℝ)) u := fun n u hu =>
    (hy n).2.2 u hu
  have hnear : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖y n u - z0‖ ≤ 3 / 2 * (t n : ℝ) := by
    intro n u hu
    have htm : (t n : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨(t n).coe_nonneg, le_rfl⟩
    have h1 := (convex_Icc (0 : ℝ) (t n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hderiv n) (hbd n) htm hu
    rw [hend n] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
    linarith [hu.1]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hcont : ContinuousAt (fun p : ℂ × ℝ => p.1 * radQ (p.1 * cis (-W p.2.toNNReal))) (z0, 0) := by
    have hc : Continuous fun p : ℂ × ℝ => cis (-W p.2.toNNReal) := by
      unfold cis
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hW.comp (continuous_real_toNNReal.comp continuous_snd)).neg).mul continuous_const)
    have h1 : Continuous fun p : ℂ × ℝ => p.1 * cis (-W p.2.toNNReal) := continuous_fst.mul hc
    refine continuousAt_fst.mul ?_
    unfold radQ
    refine (continuousAt_const.add h1.continuousAt).div
      (continuousAt_const.sub h1.continuousAt) ?_
    intro h
    have h2 : ‖z0 * cis (-W (0 : ℝ).toNNReal)‖ = 1 / 2 := by rw [norm_mul, norm_cis, mul_one, norm_z0]
    rw [sub_eq_zero] at h
    rw [show z0 * cis (-W (0 : ℝ).toNNReal) = 1 from h.symm, norm_one] at h2
    norm_num at h2
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (δ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have htn : (0 : ℝ) < t n := by exact_mod_cast ht0 n
  have hsmall : (t n : ℝ) < δ / 2 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos htn] at this
  set L := z0 * radQ (z0 * cis (-W 0)) with hL
  have hclose : ∀ u ∈ Icc (0 : ℝ) (t n), ‖G (y n u) u.toNNReal - L‖ ≤ ε / 2 := by
    intro u hu
    have h1 : dist ((y n u, u) : ℂ × ℝ) (z0, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        exact (hnear n u hu).trans_lt (by linarith)
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        linarith [hu.2]
    have h2 := hc h1
    rw [dist_eq_norm] at h2
    simp only [Real.toNNReal_zero] at h2
    exact h2.le
  have htm : (t n : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨(t n).coe_nonneg, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨le_rfl, (t n).coe_nonneg⟩
  have h1 := (convex_Icc (0 : ℝ) (t n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => y n u - (u : ℂ) * L) (f' := fun u => G (y n u) u.toNNReal - L) (C := ε / 2)
    (fun u hu => by
      have h2 : HasDerivWithinAt (fun u : ℝ => (u : ℂ) * L) L (Icc 0 (t n : ℝ)) u := by
        have := ((hasDerivWithinAt_id u (Icc 0 (t n : ℝ))).ofReal_comp).mul_const L
        simpa using this
      exact (hderiv n u hu).sub h2) hclose h0m htm
  simp only [hend n, (hy n).1, Complex.ofReal_zero, zero_mul, sub_zero] at h1
  rw [Real.norm_of_nonneg (t n).coe_nonneg] at h1
  have htc : ((t n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
  rw [dist_eq_norm]
  have e : (z0 - w n) / ((t n : ℝ) : ℂ) - L = (z0 - (t n : ℝ) * L - w n) / ((t n : ℝ) : ℂ) := by
    field_simp
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (t n).coe_nonneg, div_lt_iff₀ htn]
  refine h1.trans_lt ?_
  have := mul_pos hε htn
  nlinarith

theorem cis_of_quot {a q : ℂ} (ha : ‖a‖ < 1) (hq : q = radQ a) : (q - 1) / (q + 1) = a := by
  have h1 : (1 : ℂ) - a ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at ha
    exact lt_irrefl _ ha
  have e1 : q - 1 = 2 * a / (1 - a) := by rw [hq]; unfold radQ; field_simp; ring
  have e2 : q + 1 = 2 / (1 - a) := by rw [hq]; unfold radQ; field_simp; ring
  rw [e1, e2]
  field_simp

/-- **The circle driver is a Borel function of the time and the path.** -/
theorem exists_driver :
    ∃ u : ℝ × Starts → ℝ → ℂ, (∀ s, Measurable fun p => u p s) ∧
      ∀ e : PlaneRay, ∀ he : e.generated, ∀ T s : ℝ,
        u (T, stopped e T (he T)) s = cis (e.U (min s T)) := by
  obtain ⟨G, hG, hGread⟩ := N27_1.exists_hull_chart
  -- the preimage of `z0` under the radial map from `q` to `q + h`
  have hsel : ∀ q h : ℝ × Starts → ℝ, Measurable q → Measurable h →
      ∃ Z : ℝ × Starts → ℂ, Measurable Z ∧ ∀ e : PlaneRay, ∀ he : e.generated, ∀ T : ℝ,
        ∀ r : ℝ≥0, (r : ℝ) = h (T, stopped e T (he T)) →
          q (T, stopped e T (he T)) + h (T, stopped e T (he T)) ≤ T →
          Z (T, stopped e T (he T)) = radialInv (e.inward (q (T, stopped e T (he T)))).W r z0 := by
    intro q h hq hh
    set f : ℝ × Starts → ℂ → ℝ := fun p w =>
      dist (G (piece (q p) p.2, w)) (G (piece (q p + h p) p.2, z0)) with hf
    have hfm : ∀ w, Measurable fun p => f p w := by
      intro w
      refine Measurable.dist ?_ ?_
      · exact hG.comp ((measurable_piece hq measurable_snd).prodMk measurable_const)
      · exact hG.comp ((measurable_piece (hq.add hh) measurable_snd).prodMk measurable_const)
    obtain ⟨Z, hZ, hZu⟩ := exists_zero f hfm
    refine ⟨Z, hZ, fun e he T r hr hle => ?_⟩
    set p : ℝ × Starts := (T, stopped e T (he T)) with hp
    set s := q p with hs
    have hsr : s + (r : ℝ) ≤ T := by rw [hr]; exact hle
    have hsT : s ≤ T := le_trans (by linarith [r.coe_nonneg]) hsr
    have hK : ∀ q' ≤ T, (piece q' p.2 : Set ℂ) = e.trace q' := fun q' hq' =>
      initial_stopped e T (he T) q' hq'
    have hstep := (((he T).2.2.2 s hsT).2.2.2 r hsr)
    have hat := ((he T).2.2.2 s hsT).2.1.1
    set W := (e.inward s).W with hW
    have hWc : Continuous fun v : ℝ => W v.toNNReal := by
      show Continuous fun v : ℝ => e.w s - (e.U (s + v.toNNReal) - e.U s)
      exact continuous_const.sub (((continuousU_of_generated he).comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)
    set w₀ := radialInv W r z0 with hw₀
    have hw₀D : ‖w₀‖ ≤ 1 / 2 := by
      have h1 := N20_1.norm_radialInv_le (W := W) (T := r) hWc.continuousOn (r := 1 / 2)
        (by norm_num) (z := z0) norm_z0.le
      refine h1.trans ?_
      have : Real.exp (-((r : ℝ) * (1 - 1 / 2) / (1 + 1 / 2))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
          (mul_nonneg r.coe_nonneg (by norm_num)) (by norm_num)))
      nlinarith
    have hw₀h : w₀ ∈ half := mem_closedBall_zero_iff.2 hw₀D
    have hsub : half ⊆ D := fun w hw =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num))
    have hGs : ∀ w ∈ half, G (piece s p.2, w) = e.inv s (pt w) := fun w hw =>
      hGread e he s _ (hK s hsT) w (subset_closure (hsub hw))
    have hGt : G (piece (s + h p) p.2, z0) = e.inv s (pt w₀) := by
      rw [← hr, hGread e he (s + r) _ (hK _ hsr) z0 (subset_closure z0_mem)]
      exact hstep.2.2 z0 (subset_closure z0_mem)
    have hfs : ∀ w, f p w = dist (G (piece s p.2, w)) (e.inv s (pt w₀)) := fun w => by
      simp only [hf, ← hs, hGt]
    have hcont : ContinuousOn (fun w => e.inv s (pt w)) half := by
      refine hat.1.2.comp OnePoint.continuous_coe.continuousOn fun w hw => ?_
      exact subset_closure ⟨w, hsub hw, rfl⟩
    have hinj : InjOn (e.inv s) disc := hat.1.1.2.2.1.injOn
    refine hZu p ?_ (fun w => dist_nonneg) w₀ hw₀h ?_ ?_
    · have hd : ContinuousOn (fun w => dist (e.inv s (pt w)) (e.inv s (pt w₀))) half :=
        fun w hw => (hcont w hw).dist continuousWithinAt_const
      refine hd.congr fun w hw => ?_
      rw [hfs, hGs w hw]
    · rw [hfs, hGs w₀ hw₀h, dist_self]
    · intro w hw h0
      rw [hfs, hGs w hw, dist_eq_zero] at h0
      exact OnePoint.coe_injective (hinj ⟨w, hsub hw, rfl⟩ ⟨w₀, hsub hw₀h, rfl⟩ h0)
  -- the driver before the time `T`
  have hbefore : ∀ q : ℝ × Starts → ℝ, Measurable q →
      ∃ v : ℝ × Starts → ℂ, Measurable v ∧ ∀ e : PlaneRay, ∀ he : e.generated, ∀ T : ℝ,
        q (T, stopped e T (he T)) < T → v (T, stopped e T (he T)) = cis (e.U (q (T, stopped e T (he T)))) := by
    intro q hq
    set h : ℕ → ℝ × Starts → ℝ := fun n p => (p.1 - q p) / (n + 1) with hh
    have hhm : ∀ n, Measurable (h n) := fun n => (measurable_fst.sub hq).div_const _
    choose Z hZ hZr using fun n => hsel q (h n) hq (hhm n)
    set Q : ℕ → ℝ × Starts → ℂ := fun n p => (z0 - Z n p) / ((h n p : ℝ) : ℂ) / z0 with hQ
    set v : ℕ → ℝ × Starts → ℂ := fun n p => (Q n p - 1) / (Q n p + 1) / z0 with hv
    have hvm : ∀ n, Measurable (v n) := by
      intro n
      have hQm : Measurable (Q n) :=
        ((measurable_const.sub (hZ n)).div
          (Complex.measurable_ofReal.comp (hhm n))).div_const _
      exact ((hQm.sub_const _).div (hQm.add_const _)).div_const _
    refine ⟨fun p => ⟨limsup (fun n => (v n p).re) atTop, limsup (fun n => (v n p).im) atTop⟩,
      ?_, fun e he T hlt => ?_⟩
    · have h1 : Measurable fun p => limsup (fun n => (v n p).re) atTop :=
        Measurable.limsup fun n => Complex.measurable_re.comp (hvm n)
      have h2 : Measurable fun p => limsup (fun n => (v n p).im) atTop :=
        Measurable.limsup fun n => Complex.measurable_im.comp (hvm n)
      exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
    set p : ℝ × Starts := (T, stopped e T (he T)) with hp
    set s := q p with hs
    have hpos : ∀ n, 0 < h n p := fun n => div_pos (sub_pos.2 hlt) (by positivity)
    set r : ℕ → ℝ≥0 := fun n => (h n p).toNNReal with hr
    have hrc : ∀ n, (r n : ℝ) = h n p := fun n => Real.coe_toNNReal _ (hpos n).le
    have hsr : ∀ n, s + h n p ≤ T := by
      intro n
      have : h n p ≤ T - s := div_le_self (sub_pos.2 hlt).le (by simp)
      linarith
    set W := (e.inward s).W with hW
    have hWc : Continuous W := by
      show Continuous fun x : ℝ≥0 => e.w s - (e.U (s + x) - e.U s)
      exact continuous_const.sub (((continuousU_of_generated he).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hsol : ∀ n, ∃ y, DiskSol W (r n) (Z n p) y ∧ y (r n) = z0 := by
      intro n
      have hstep := (((he T).2.2.2 s hlt.le).2.2.2 (r n) (by rw [hrc]; exact hsr n))
      have hdg := hstep.1
      have e1 : Z n p = radialInv W (r n) z0 := hZr n e he T (r n) (hrc n) (hsr n)
      have hmem : Z n p ∈ radialDomain W (r n) := by rw [e1]; exact hdg.2.2.1.mapsTo z0_mem
      have hmap : radialMap W (r n) (Z n p) = z0 := by rw [e1]; exact hdg.2.2.2.1.1 z0_mem
      have hy : DiskSol W (r n) (Z n p) (Classical.epsilon (DiskSol W (r n) (Z n p))) :=
        Classical.epsilon_spec (p := DiskSol W (r n) (Z n p)) hmem
      exact ⟨_, hy, hmap⟩
    choose y hy hend using hsol
    have htend : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T - s)
      simp only [mul_one_div, mul_zero] at this
      exact this.congr fun n => (hrc n).symm
    have hlim := tendsto_preimage hWc (fun n => by
      have := hpos n
      rw [← hrc n] at this
      exact_mod_cast this) htend hy hend
    have hz : z0 ≠ 0 := by simp [z0]
    have hQlim : Tendsto (fun n => Q n p) atTop (𝓝 (radQ (z0 * cis (-W 0)))) := by
      have h1 := hlim.div_const z0
      rw [mul_div_cancel_left₀ _ hz] at h1
      refine h1.congr fun n => ?_
      simp only [hQ, hrc]
    have ha : ‖z0 * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one, norm_z0]; norm_num
    have hQ1 : radQ (z0 * cis (-W 0)) + 1 ≠ 0 := by
      intro h0
      have h1 : (1 : ℂ) - z0 * cis (-W 0) ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h, norm_one] at ha
        exact lt_irrefl _ ha
      unfold radQ at h0
      rw [div_add_one h1, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rw [show (1 : ℂ) + z0 * cis (-W 0) + (1 - z0 * cis (-W 0)) = 2 by ring] at h0
        norm_num at h0
      · exact h1 h0
    have hvlim : Tendsto (fun n => v n p) atTop (𝓝 (cis (-W 0))) := by
      have h1 := ((hQlim.sub_const 1).div (hQlim.add_const 1) hQ1).div_const z0
      rw [cis_of_quot ha rfl, mul_div_cancel_left₀ _ hz] at h1
      exact h1
    have hcis : cis (-W 0) = cis (e.U s) := by
      have h0 : -W 0 = -(e.w s) := by
        show -(e.w s - (e.U (s + (0 : ℝ≥0)) - e.U s)) = _
        simp
      rw [h0]
      unfold PlaneRay.w fracTurn
      rw [neg_neg]
      have h1 := Complex.norm_mul_exp_arg_mul_I (cis (e.U s))
      rw [norm_cis, Complex.ofReal_one, one_mul] at h1
      exact h1
    have h1 : limsup (fun n => (v n p).re) atTop = (cis (e.U s)).re := by
      rw [← hcis]
      exact ((Complex.continuous_re.tendsto _).comp hvlim).limsup_eq
    have h2 : limsup (fun n => (v n p).im) atTop = (cis (e.U s)).im := by
      rw [← hcis]
      exact ((Complex.continuous_im.tendsto _).comp hvlim).limsup_eq
    exact Complex.ext h1 h2
  -- all times
  choose v0 hv0m hv0 using fun s : ℝ => hbefore (fun _ => s) measurable_const
  choose v1 hv1m hv1 using fun n : ℕ =>
    hbefore (fun p => p.1 - 1 / (n + 1)) (measurable_fst.sub_const _)
  set vT : ℝ × Starts → ℂ := fun p =>
    ⟨limsup (fun n => (v1 n p).re) atTop, limsup (fun n => (v1 n p).im) atTop⟩ with hvT
  have hvTm : Measurable vT := by
    have h1 : Measurable fun p => limsup (fun n => (v1 n p).re) atTop :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hv1m n)
    have h2 : Measurable fun p => limsup (fun n => (v1 n p).im) atTop :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hv1m n)
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
  refine ⟨fun p s => if s < p.1 then v0 s p else vT p, fun s => ?_, fun e he T s => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hv0m s) hvTm
  by_cases hs : s < T
  · show (if s < T then _ else _) = _
    rw [if_pos hs, min_eq_left hs.le]
    exact hv0 s e he T hs
  · show (if s < T then _ else _) = _
    rw [if_neg hs, min_eq_right (not_lt.1 hs)]
    have hlim : Tendsto (fun n => v1 n (T, stopped e T (he T))) atTop (𝓝 (cis (e.U T))) := by
      have hc : Continuous fun x => cis (e.U x) := by
        unfold cis
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuousU_of_generated he)).mul continuous_const)
      have h1 : Tendsto (fun n : ℕ => T - 1 / ((n : ℝ) + 1)) atTop (𝓝 T) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub T
      refine ((hc.tendsto T).comp h1).congr fun n => ?_
      refine (hv1 n e he T ?_).symm
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show T - 1 / ((n : ℝ) + 1) < T
      linarith
    refine Complex.ext ?_ ?_
    · exact ((Complex.continuous_re.tendsto _).comp hlim).limsup_eq
    · exact ((Complex.continuous_im.tendsto _).comp hlim).limsup_eq

/-- **A ray is read from its stub up to the stub time.** -/
theorem ray_reading :
    ∃ (τ : Curve → ℝ) (H u : Curve → ℝ → ℂ), Measurable τ ∧ (∀ s, Measurable fun c => H c s) ∧
      (∀ s, Measurable fun c => u c s) ∧ (∀ c, Continuous (H c)) ∧
      (∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → τ (e.prefixTo T) = T ∧
        ∀ s, H (e.prefixTo T) s = e.η (min s T)) ∧
      ∀ e : PlaneRay, e.generated → ∀ T s : ℝ, u (e.prefixTo T) s = cis (e.U (min s T)) := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_code
  obtain ⟨u, hu, hue⟩ := exists_driver
  classical
  have hzero : (0 : C(ℝ, ℂ)) ∈ Starts := tendsto_const_nhds
  have hmem : ∀ c : Curve, (if (ψ c).2 ∈ Starts then (ψ c).2 else 0) ∈ Starts := fun c => by
    split_ifs with h
    · exact h
    · exact hzero
  set φ : Curve → Starts := fun c => ⟨if (ψ c).2 ∈ Starts then (ψ c).2 else 0, hmem c⟩ with hφ
  have hφm : Measurable φ :=
    (Measurable.ite (measurableSet_starts.preimage (measurable_snd.comp hψ))
      (measurable_snd.comp hψ) measurable_const).subtype_mk
  refine ⟨fun c => (ψ c).1, fun c => (ψ c).2, fun c s => u ((ψ c).1, φ c) s,
    measurable_fst.comp hψ, fun s => ?_, fun s => ?_, fun c => (ψ c).2.continuous,
    fun e T he => ?_, fun e he T s => ?_⟩
  · exact ((continuous_eval_const s).measurable.comp (measurable_snd.comp hψ))
  · exact (hu s).comp ((measurable_fst.comp hψ).prodMk hφm)
  · obtain ⟨h1, h2⟩ := hψe e T he
    exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hψe e T (he T)
  have h3 : (ψ (e.prefixTo T)).2 = (stopped e T (he T)).1 := ContinuousMap.ext h2
  have h4 : φ (e.prefixTo T) = stopped e T (he T) := by
    have h5 : (ψ (e.prefixTo T)).2 ∈ Starts := by rw [h3]; exact (stopped e T (he T)).2
    refine Subtype.ext ?_
    show (if (ψ (e.prefixTo T)).2 ∈ Starts then (ψ (e.prefixTo T)).2 else 0) = _
    rw [if_pos h5]
    exact h3
  show u ((ψ (e.prefixTo T)).1, φ (e.prefixTo T)) s = _
  rw [h1, h4]
  exact hue e he T s

end IGBlueprint.Piece.Ray


end PartRay

section PartAssemble
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Piece.Assemble

open IGBlueprint IGBlueprint.Lib

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fracTurn_add {a k : ℝ} (hk : cis k = 1) : fracTurn (a + k) = fracTurn a := by
  unfold fracTurn
  rw [cis_add', hk, mul_one]

/-- A ray which agrees up to `T` with a geometric ray, the driver up to a whole number of turns,
is geometric up to `T`. -/
theorem geometric_congr {b e : PlaneRay} {T k : ℝ} (he : e.geometricTo T) (hk : cis k = 1)
    (hU : ∀ s ≤ T, b.U s = e.U s + k) (hη : ∀ s ≤ T, b.η s = e.η s)
    (hX : ∀ s ≤ T, b.X s ∈ Icc 0 fullTurn) (hUc : Continuous b.U) (hηc : Continuous b.η) :
    b.geometricTo T := by
  refine ⟨he.1.congr' ?_, hUc.continuousOn, hηc.continuousOn, fun s hs => ?_⟩
  · filter_upwards [eventually_le_atBot T] with s hs using (hη s hs).symm
  have htrace : ∀ s ≤ T, b.trace s = e.trace s := fun s hs => by
    unfold PlaneRay.trace
    congr 1
    exact image_congr fun v hv => hη v ((mem_Iic.1 hv).trans hs)
  have hinv : ∀ s ≤ T, b.inv s = e.inv s := fun s hs => by
    unfold PlaneRay.inv
    rw [htrace s hs]
  have hw : b.w s = e.w s := by
    unfold PlaneRay.w
    rw [hU s hs, fracTurn_add hk]
  have hW : ∀ t : ℝ≥0, s + t ≤ T → EqOn (b.inward s).W (e.inward s).W (Iic t) := by
    intro t ht v hv
    have hv' : s + v ≤ T := by
      have : (v : ℝ) ≤ t := by exact_mod_cast (mem_Iic.1 hv)
      linarith
    show b.w s - (b.U (s + v) - b.U s) = e.w s - (e.U (s + v) - e.U s)
    rw [hw, hU _ hv', hU s hs]
    ring
  obtain ⟨-, hat, htip, hstep⟩ := he.2.2.2 s hs
  refine ⟨hX s hs, ?_, ?_, fun t ht => ?_⟩
  · unfold PlaneRay.atTip
    rw [htrace s hs, hinv s hs, hw, hη s hs]
    exact hat
  · refine htip.congr fun t ht => ?_
    exact N27_1.DiskCongr.radialTip_congr (hW t ht) le_rfl
  obtain ⟨h1, h2, h3⟩ := hstep t ht
  have htip' : (b.inward s).tip t = (e.inward s).tip t :=
    N27_1.DiskCongr.radialTip_congr (hW t ht) le_rfl
  have hinv' : (b.inward s).inv t = (e.inward s).inv t :=
    N27_1.DiskCongr.radialInv_congr (hW t ht)
  refine ⟨N27_1.DiskCongr.diskGenerated_congr (hW t ht).symm h1, ?_, fun z hz => ?_⟩
  · rw [hinv s hs, htip', hη _ ht]
    exact h2
  · rw [hinv _ ht, hinv s hs, hinv']
    exact h3 z hz

theorem passive_congr {b e : PlaneRay} {T : ℝ} (hU : ∀ s ≤ T, b.U s = e.U s)
    (hX : ∀ s ≤ T, b.X s = e.X s) (h : e.passiveTo T) : b.passiveTo T := by
  have hcut : ∀ s ≤ T, b.cut s = e.cut s := fun s hs => by
    unfold PlaneRay.cut
    rw [hX s hs]
  have hold : ∀ s t, s < t → t ≤ T → ∀ x y, b.oldPoint s t x y ↔ e.oldPoint s t x y := by
    intro s t hst ht x y
    have hle : ∀ v ∈ Icc s t, b.U v = e.U v := fun v hv => hU v (hv.2.trans ht)
    have hs := hle s ⟨le_rfl, hst.le⟩
    have ht' := hle t ⟨hst.le, le_rfl⟩
    constructor <;> rintro ⟨g, h1, h2, h3⟩
    · refine ⟨g, hs ▸ h1, ht' ▸ h2, fun v hv => ?_⟩
      rw [← hle v hv]
      exact h3 v hv
    · refine ⟨g, hs.symm ▸ h1, ht'.symm ▸ h2, fun v hv => ?_⟩
      rw [hle v hv]
      exact h3 v hv
  refine ⟨fun s t hst ht x y hxy => ?_, fun s t hst ht => ?_⟩
  · rw [hcut s (hst.le.trans ht), hcut t ht]
    exact h.1 s t hst ht x y ((hold s t hst ht x y).1 hxy)
  have hS : {y | ∃ x, b.oldPoint s t x y} = {y | ∃ x, e.oldPoint s t x y} := by
    ext y
    exact exists_congr fun x => hold s t hst ht x y
  intro S hne
  have h' := h.2 s t hst ht
  simp only [S] at hne ⊢
  rw [hS] at hne ⊢
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hcut t ht]
    exact (h' hne).1
  · rw [hcut t ht]
    rw [hcut s (hst.le.trans ht)] at hy
    exact (h' hne).2 y ((hold s t hst ht _ y).1 hy)

theorem measurable_lift {α : Type} [MeasurableSpace α] (z : α → ℝ → ℂ)
    (hz : ∀ s, Measurable fun x => z x s) (a r : ℝ) :
    Measurable fun x => N21_3.liftInc (z x) a r := by
  have hy : Measurable fun x => fun s => (z x s, (0 : ℂ)) :=
    measurable_pi_iff.2 fun s => (hz s).prodMk measurable_const
  have h := (N21_3.measurable_liftInc a r).comp hy
  simpa only [Function.comp_def] using h

/-- **A measurable choice of the ray up to its exit.** -/
theorem assemble {α : Type} [MeasurableSpace α] {P : Measure α} {V : Window}
    (hV0 : (0 : ℂ) ∈ points V) (c : α → Curve) (hc : Measurable c) (g : α → ℝ → ℂ)
    (h : ∀ᵐ x ∂P, ∃ (e₀ e₁ : PlaneRay) (T : ℝ), e₀.generated ∧ e₁.geometricTo T ∧
      c x = e₀.prefixTo T ∧ c x = e₁.prefixTo T ∧ g x = e₁.η ∧ ∃ s ≤ T, e₁.η s ∉ points V) :
    ∃ a : α → PlaneRay, AEMeasurable a P ∧ ∀ᵐ x ∂P, (a x).stoppedAt V ∧
      (a x).canonicalTo ((a x).exitTime V) ∧ ∀ s ≤ (a x).exitTime V, (a x).η s = g x s := by
  classical
  have hVo : IsOpen (points V) := V.isOpen
  set good : α → Prop := fun x => ∃ (e₀ e₁ : PlaneRay) (T : ℝ), e₀.generated ∧ e₁.geometricTo T ∧
      c x = e₀.prefixTo T ∧ c x = e₁.prefixTo T ∧ g x = e₁.η ∧ ∃ s ≤ T, e₁.η s ∉ points V
    with hgood
  set E : Set α := (toMeasurable P {x | ¬ good x})ᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEg : ∀ x ∈ E, good x := fun x hx => by
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  have hEae : ∀ᵐ x ∂P, x ∈ E := by
    refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  obtain ⟨τ₀, H, u, -, hH, hu, hHc, hread, hreadu⟩ := Ray.ray_reading
  obtain ⟨S, hSm, hS⟩ := Sep.separator_exists
  set H' : α → ℝ → ℂ := fun x s => if x ∈ E then H (c x) s else 0 with hH'
  set z : α → ℝ → ℂ := fun x s => if x ∈ E then u (c x) s else 1 with hz
  set Φ : α → ℝ → ℝ := fun x s => Complex.arg (z x 0) +
    (if 0 ≤ s then N21_3.liftInc (z x) 0 s else -(N21_3.liftInc (z x) s (-s))) with hΦ
  set W : α → ℝ → ℝ := fun x s => if x ∈ E then Φ x s else 0 with hW
  have hzm : ∀ s, Measurable fun x => z x s := fun s =>
    Measurable.ite hEm ((hu s).comp hc) measurable_const
  have hlm : ∀ a r : ℝ, Measurable fun x => N21_3.liftInc (z x) a r := by
    exact measurable_lift z hzm
  have hWm : ∀ s, Measurable fun x => W x s := by
    intro s
    refine Measurable.ite hEm ?_ measurable_const
    refine ((Complex.measurable_arg.comp (hzm 0))).add ?_
    by_cases hs : 0 ≤ s
    · simp only [if_pos hs]; exact hlm _ _
    · simp only [if_neg hs]; exact (hlm _ _).neg
  have hH'm : ∀ s, Measurable fun x => H' x s := fun s =>
    Measurable.ite hEm ((hH s).comp hc) measurable_const
  have hH'c : ∀ x, Continuous (H' x) := by
    intro x
    by_cases hx : x ∈ E
    · have : H' x = H (c x) := funext fun s => if_pos hx
      rw [this]; exact hHc _
    · have : H' x = fun _ => 0 := funext fun s => if_neg hx
      rw [this]; exact continuous_const
  -- what is known at a good point
  have key : ∀ x ∈ E, ∃ (e₀ e₁ : PlaneRay) (T k : ℝ), e₀.generated ∧ g x = e₁.η ∧ cis k = 1 ∧
      (∀ s, W x s = e₀.U (min s T) + k) ∧ (∀ s, H' x s = e₀.η (min s T)) ∧
      (∀ s, H' x s = e₁.η (min s T)) ∧ ∃ s ≤ T, e₁.η s ∉ points V := by
    intro x hx
    obtain ⟨e₀, e₁, T, h0, h1, hc0, hc1, hg, hex⟩ := hEg x hx
    have hUc : Continuous e₀.U := Ray.continuousU_of_generated h0
    set Vf : ℝ → ℝ := fun s => e₀.U (min s T) with hVf
    have hVc : Continuous Vf := hUc.comp (continuous_id.min continuous_const)
    have hzx : z x = fun s => cis (Vf s) := funext fun s => by
      show (if x ∈ E then u (c x) s else 1) = _
      rw [if_pos hx, hc0]
      exact hreadu e₀ h0 T s
    set k := Complex.arg (cis (Vf 0)) - Vf 0 with hk
    have hk1 : cis k = 1 := by
      have e1 : cis (Complex.arg (cis (Vf 0))) = cis (Vf 0) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (cis (Vf 0))
        rw [norm_cis, Complex.ofReal_one, one_mul] at h1
        exact h1
      have e2 : cis k * cis (Vf 0) = 1 * cis (Vf 0) := by
        rw [← cis_add', one_mul, hk, sub_add_cancel]
        exact e1
      refine mul_right_cancel₀ ?_ e2
      intro h0
      have := norm_cis (Vf 0)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    refine ⟨e₀, e₁, T, k, h0, hg, hk1, fun s => ?_, fun s => ?_, fun s => ?_, hex⟩
    · show (if x ∈ E then Φ x s else 0) = Vf s + k
      rw [if_pos hx]
      simp only [hΦ, hzx]
      split_ifs with hs
      · rw [N21_3.liftInc_eq hVc 0 hs, zero_add, hk]; ring
      · rw [N21_3.liftInc_eq hVc s (by linarith : (0 : ℝ) ≤ -s), add_neg_cancel, hk]; ring
    · show (if x ∈ E then H (c x) s else 0) = _
      rw [if_pos hx, hc0]
      exact (hread e₀ T (h0 T)).2 s
    · show (if x ∈ E then H (c x) s else 0) = _
      rw [if_pos hx, hc1]
      exact (hread e₁ T h1).2 s
  have hWc : ∀ x, Continuous (W x) := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨e₀, -, T, k, h0, -, -, hWx, -⟩ := key x hx
      have : W x = fun s => e₀.U (min s T) + k := funext hWx
      rw [this]
      exact ((Ray.continuousU_of_generated h0).comp (continuous_id.min continuous_const)).add
        continuous_const
    · have : W x = fun _ => 0 := funext fun s => if_neg hx
      rw [this]; exact continuous_const
  set τ : α → ℝ := fun x => if x ∈ E then sInf {s | H' x s ∉ points V} else 0 with hτ
  -- the exit
  have hexit : ∀ x ∈ E, H' x (τ x) ∉ points V ∧ (∀ s < τ x, H' x s ∈ points V) ∧
      (∀ r, τ x ≤ r ↔ ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ≤ r ∧
        infDist (H' x q) (points V)ᶜ < 1 / ((n : ℝ) + 1)) ∧
      True := by
    intro x hx
    obtain ⟨e₀, e₁, T, k, h0, -, -, -, h0', h1, s₁, hs₁, hns⟩ := key x hx
    set Z : Set ℝ := {s | H' x s ∉ points V} with hZ
    have hτx : τ x = sInf Z := if_pos hx
    have hs₁Z : s₁ ∈ Z := by
      show H' x s₁ ∉ points V
      rw [h1, min_eq_left hs₁]
      exact hns
    have hVne : (points V)ᶜ.Nonempty := ⟨_, hs₁Z⟩
    have hδ : 0 < infDist 0 (points V)ᶜ :=
      (hVo.isClosed_compl.notMem_iff_infDist_pos hVne).1 (not_not.2 hV0)
    have h00 : Tendsto (H' x) atBot (𝓝 0) := by
      have h2 : Tendsto e₀.η atBot (𝓝 0) := (h0 0).1
      refine h2.congr' ?_
      filter_upwards [eventually_le_atBot T] with s hs
      show e₀.η s = H' x s
      rw [h0', min_eq_left hs]
    have hfar : ∀ᶠ s in atBot, infDist 0 (points V)ᶜ / 2 < infDist (H' x s) (points V)ᶜ :=
      (((continuous_infDist_pt _).tendsto 0).comp h00).eventually (lt_mem_nhds (by linarith))
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.1 hfar
    have hbdd : BddBelow Z := by
      refine ⟨M₀, fun s hs => ?_⟩
      by_contra hlt
      have h2 := hM₀ s (not_le.1 hlt).le
      rw [infDist_zero_of_mem (show H' x s ∈ (points V)ᶜ from hs)] at h2
      linarith
    have hcl : IsClosed Z := hVo.isClosed_compl.preimage (hH'c x)
    have hmem : τ x ∈ Z := hτx ▸ hcl.csInf_mem ⟨_, hs₁Z⟩ hbdd
    have hbefore : ∀ s < τ x, H' x s ∈ points V := fun s hs => by
      by_contra hn
      exact absurd (csInf_le hbdd (show s ∈ Z from hn)) (not_le.2 (hτx ▸ hs))
    have hd : Continuous fun s => infDist (H' x s) (points V)ᶜ :=
      (continuous_infDist_pt _).comp (hH'c x)
    refine ⟨hmem, hbefore, fun r => ⟨fun hr n => ?_, fun hq => ?_⟩, trivial⟩
    · have h2 : ∀ᶠ s in 𝓝 (τ x), infDist (H' x s) (points V)ᶜ < 1 / ((n : ℝ) + 1) :=
        (hd.tendsto _).eventually (gt_mem_nhds (by
          rw [infDist_zero_of_mem (show H' x (τ x) ∈ (points V)ᶜ from hmem)]
          positivity))
      obtain ⟨d, hd0, hball⟩ := Metric.eventually_nhds_iff.1 h2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ x - d < τ x by linarith)
      refine ⟨q, hq2.le.trans hr, hball ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    · choose q hqr hqd using hq
      have hlow : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ∈ Icc M₀ r := by
        have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < infDist 0 (points V)ᶜ / 2 :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds (by linarith))
        filter_upwards [h2] with n hn
        refine ⟨?_, hqr n⟩
        by_contra hlt
        have h3 := hM₀ _ (not_le.1 hlt).le
        exact absurd ((hqd n).trans (hn.trans h3)) (lt_irrefl _)
      obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hlow.frequently
      have h4 : infDist (H' x s) (points V)ᶜ = 0 := by
        have h5 : Tendsto (fun n => infDist (H' x (q (φ n))) (points V)ᶜ) atTop
            (𝓝 (infDist (H' x s) (points V)ᶜ)) := (hd.tendsto s).comp hlim
        refine tendsto_nhds_unique h5 (squeeze_zero (fun _ => infDist_nonneg) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat)
        have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
        exact (hqd (φ n)).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      have h6 : s ∈ Z := (hVo.isClosed_compl.mem_iff_infDist_zero hVne).2 h4
      exact hτx ▸ (csInf_le hbdd h6).trans hs.2
  have hτm : Measurable τ := by
    refine measurable_of_Iic fun r => ?_
    have e : τ ⁻¹' Iic r = (E ∩ ⋂ n : ℕ, ⋃ q : ℚ, {x | (q : ℝ) ≤ r ∧
        infDist (H' x q) (points V)ᶜ < 1 / ((n : ℝ) + 1)}) ∪ (Eᶜ ∩ {_x | 0 ≤ r}) := by
      ext x
      by_cases hx : x ∈ E
      · have h1 := (hexit x hx).2.2.1 r
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hx, true_and, mem_iInter,
          mem_iUnion, mem_setOf_eq, mem_compl_iff, not_true, false_and, or_false]
        exact h1
      · have h1 : τ x = 0 := if_neg hx
        simp [hx, h1]
    rw [e]
    refine (hEm.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_)).union
      (hEm.compl.inter (MeasurableSet.const _))
    exact (MeasurableSet.const _).inter (measurableSet_lt
      ((continuous_infDist_pt _).measurable.comp (hH'm _)) measurable_const)
  have hXm : ∀ s, Measurable fun x => S (W x) s := hSm α W hWc hWm
  have hXc : ∀ x, Continuous (S (W x)) := fun x => (hS _ (hWc x)).1
  set a : α → PlaneRay := fun x =>
    ⟨fun s => W x (min s (τ x)), fun s => S (W x) (min s (τ x)), fun s => H' x (min s (τ x))⟩
    with ha
  have hjoint : ∀ {β : Type} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
      [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] (F : α → ℝ → β), (∀ x, Continuous (F x)) →
      (∀ s, Measurable fun x => F x s) → ∀ s : ℝ, Measurable fun x => F x (min s (τ x)) := by
    intro β _ _ _ _ _ F hFc hFm s
    have h1 : StronglyMeasurable (Function.uncurry fun (v : ℝ) (x : α) => F x v) := by
      exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hFc
        fun v => (hFm v).stronglyMeasurable
    exact h1.measurable.comp ((measurable_const.min hτm).prodMk measurable_id)
  have ham : Measurable a := by
    refine measurable_comap_iff.2 ?_
    have f1 : ∀ x, Continuous (a x).U ∧ Continuous (a x).η := fun x =>
      ⟨(hWc x).comp (continuous_id.min continuous_const),
        (hH'c x).comp (continuous_id.min continuous_const)⟩
    have f2 : ∀ x, Continuous (a x).X := fun x =>
      (hXc x).comp (continuous_id.min continuous_const)
    refine (measurable_pi_iff.2 fun s => hjoint W hWc hWm s).prodMk
      ((measurable_pi_iff.2 fun s => hjoint (fun x => S (W x)) hXc hXm s).prodMk
        ((measurable_pi_iff.2 fun s => hjoint H' hH'c hH'm s).prodMk (Measurable.prodMk ?_ ?_)))
    · convert measurable_const (a := true) using 1
      funext x
      exact decide_eq_true (f1 x)
    · convert measurable_const (a := true) using 1
      funext x
      exact decide_eq_true (f2 x)
  refine ⟨a, ham.aemeasurable, ?_⟩
  filter_upwards [hEae] with x hx
  obtain ⟨hout, hbefore, -, -⟩ := hexit x hx
  obtain ⟨e₀, e₁, T, k, h0, hg, hk, hWx, h00, h1, s₁, hs₁, hns⟩ := key x hx
  have hτT : τ x ≤ T := by
    refine le_trans (not_lt.1 fun hlt => ?_) hs₁
    have h2 := hbefore s₁ hlt
    rw [h1, min_eq_left hs₁] at h2
    exact hns h2
  have hexa : (a x).exitTime V = τ x := by
    have e : {s | (a x).η s ∉ points V} = Ici (τ x) := by
      ext s
      show H' x (min s (τ x)) ∉ points V ↔ τ x ≤ s
      refine ⟨fun hn => ?_, fun hs => ?_⟩
      · by_contra hlt
        rw [min_eq_left (not_le.1 hlt).le] at hn
        exact hn (hbefore s (not_le.1 hlt))
      · rwa [min_eq_right hs]
    unfold PlaneRay.exitTime
    rw [e, csInf_Ici]
  have hη : ∀ s ≤ τ x, (a x).η s = H' x s := fun s hs => by
    show H' x (min s (τ x)) = _
    rw [min_eq_left hs]
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · unfold PlaneRay.stoppedAt
    simp only [hexa]
    refine ⟨?_, fun s hs => ?_, ?_⟩
    · rw [hη _ le_rfl]; exact hout
    · rw [hη _ hs.le]; exact hbefore s hs
    · unfold PlaneRay.exitRay PlaneRay.absolute
      rw [hexa]
      have e : ∀ v, min (min (τ x) v) (τ x) = min v (τ x) := fun v => by
        rw [min_eq_left ((min_le_left _ _).trans le_rfl), min_comm]
      simp only [ha, Function.comp_def, e]
  · rw [hexa]
    have hU : ∀ s ≤ τ x, (a x).U s = e₀.U s + k := fun s hs => by
      show W x (min s (τ x)) = _
      rw [min_eq_left hs, hWx, min_eq_left (hs.trans hτT)]
    refine ⟨geometric_congr (h0 (τ x)) hk hU (fun s hs => ?_) (fun s _ => ?_)
      ((hWc x).comp (continuous_id.min continuous_const))
      ((hH'c x).comp (continuous_id.min continuous_const)), ?_⟩
    · rw [hη s hs, h00, min_eq_left (hs.trans hτT)]
    · exact (hS _ (hWc x)).2.1 _
    · have hp : (⟨W x, S (W x), H' x⟩ : PlaneRay).passiveTo (τ x) :=
        (hS _ (hWc x)).2.2 _ rfl rfl _
      refine passive_congr (fun s hs => ?_) (fun s hs => ?_) hp
      · show W x (min s (τ x)) = W x s
        rw [min_eq_left hs]
      · show S (W x) (min s (τ x)) = S (W x) s
        rw [min_eq_left hs]
  · rw [hexa] at hs
    rw [hη s hs, h1, min_eq_left (hs.trans hτT), hg]

end IGBlueprint.Piece.Assemble

end PartAssemble


end PartsAll

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

theorem canonicalReading_holds : CanonicalReading := by
  intro M _ V hV P _ hae
  have hstub : Measurable fun x : markedHistory M => (x.1 0).stub := by
    have h0 : Measurable fun x : markedHistory M => x.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have h1 : Measurable fun I : AnnularCut => I.stub := by
      have h2 : Measurable fun I : AnnularCut =>
          (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
        comap_measurable _
      exact measurable_fst.comp (measurable_snd.comp h2)
    exact h1.comp h0
  refine Piece.Assemble.assemble (P := P) (V := V) hV.1 (fun x => (x.1 0).stub) hstub
    (fun x => ((x.1 0).geometricRay).η) ?_
  filter_upwards [hae] with x hx
  obtain ⟨hm, -, s, hs, hns⟩ := hx
  obtain ⟨e₀, hg, hst, -⟩ := hm.2.2.2.2.2.2.2.1
  have h1 : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
      (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time :=
    Classical.epsilon_spec (p := fun e : PlaneRay => e.geometricTo (x.1 0).time ∧
      (x.1 0).stub = e.prefixTo (x.1 0).time) ⟨e₀, hg _, hst⟩
  exact ⟨e₀, (x.1 0).geometricRay, (x.1 0).time, hg, h1.1, hst, h1.2, rfl, s, hs, hns⟩

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.canonicalReading_holds
