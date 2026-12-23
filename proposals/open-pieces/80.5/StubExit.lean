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
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N17_2Chart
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


/-! # The piece `StubExit` -/

namespace IGBlueprint.Root80_5
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib Metric Real
open scoped NNReal ENNReal Real Classical

lemma ring_isOpen (s : ℝ) : IsOpen (AnnularCut.ring s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma subring_preconnected {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      Complex.exp '' (Complex.re ⁻¹' Ioo (Real.log a) (Real.log b)) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (ha.trans h1)
      refine ⟨Complex.log z, ?_, Complex.exp_log hz⟩
      rw [mem_preimage, Complex.log_re]
      exact ⟨Real.log_lt_log ha h1, Real.log_lt_log (ha.trans h1) h2⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_ofPred_eq, Complex.norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp ha).1 h1, (Real.lt_log_iff_exp_lt hb).1 h2⟩
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected.image _
    Complex.continuous_exp.continuousOn

lemma ring_preconnected (s : ℝ) : IsPreconnected (AnnularCut.ring s) :=
  subring_preconnected (Real.exp_pos _) one_pos

lemma sphere_subset_ring {s r : ℝ} (h1 : Real.exp (-s) < r) (h2 : r < 1) :
    sphere (0:ℂ) r ⊆ AnnularCut.ring s := fun z hz => by
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩

/-- Inverse of an injective holomorphic function on a connected open set. -/
lemma inv_holo {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    (∀ O ⊆ U, IsOpen O → IsOpen (f '' O)) ∧ ContinuousOn (Function.invFunOn f U) (f '' U) ∧
      DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  have hop : ∀ O ⊆ U, IsOpen O → IsOpen (f '' O) := by
    rcases (hf.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨c, hc⟩ | h
    · intro O hO hOo
      rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · exfalso
        have hsing : O = {x} := Subset.antisymm
          (fun y hy => hi (hO hy) (hO hx) (by rw [hc y (hO hy), hc x (hO hx)]))
          (singleton_subset_iff.2 hx)
        exact not_isOpen_singleton x (hsing ▸ hOo)
    · exact h
  have hfU : IsOpen (f '' U) := hop U Subset.rfl hU
  have hm : MapsTo (Function.invFunOn f U) (f '' U) U := fun w hw => Function.invFunOn_mem hw
  have hr : ∀ w ∈ f '' U, f (Function.invFunOn f U w) = w := fun w hw => Function.invFunOn_eq hw
  have hc : ∀ w ∈ f '' U, ContinuousAt (Function.invFunOn f U) w := by
    intro w hw S hS
    obtain ⟨o, hos, ho, hwo⟩ := _root_.mem_nhds_iff.1 hS
    have h1 : IsOpen (f '' (o ∩ U)) := hop _ inter_subset_right (ho.inter hU)
    have h2 : w ∈ f '' (o ∩ U) := ⟨_, ⟨hwo, hm hw⟩, hr w hw⟩
    rw [mem_map]
    refine mem_of_superset (h1.mem_nhds h2) ?_
    rintro y ⟨x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx.2]
    exact hos hx.1
  refine ⟨hop, fun w hw => (hc w hw).continuousWithinAt, fun w hw => ?_⟩
  have h1 : HasDerivAt f (deriv f (Function.invFunOn f U w)) (Function.invFunOn f U w) :=
    (hf.differentiableAt (hU.mem_nhds (hm hw))).hasDerivAt
  have h2 := HasDerivAt.of_local_left_inverse (hc w hw) h1
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi (hm hw))
    (by filter_upwards [hfU.mem_nhds hw] with y hy using hr y hy)
  exact h2.differentiableAt.differentiableWithinAt

lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  set I := ∫ x in a..b, f x with hI
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ => sq_nonneg _
  have e : (∫ x in a..b, (f x - m) ^ 2) = (∫ x in a..b, f x ^ 2) - 2 * m * I + (b - a) * m ^ 2 := by
    have : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have hba : 0 < b - a := sub_pos.2 hab
  have hI' : I = m * (b - a) := by rw [hm]; field_simp
  have : 0 ≤ (b - a) * ∫ x in a..b, (f x - m) ^ 2 := mul_nonneg hba.le h0
  rw [e, hI'] at this
  rw [hI']
  nlinarith [this]

lemma length_area {s : ℝ} (hs : 0 < s) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (AnnularCut.ring s))
    (hi : InjOn h (AnnularCut.ring s)) (hm : MapsTo h (AnnularCut.ring s) (ball 0 1)) {d : ℝ}
    (hd : 0 ≤ d) (hL : ∀ r, Real.exp (-s) < r → r < 1 →
      d ≤ 2 * ∫ θ in -π..π, r * ‖deriv h (circleMap 0 r θ)‖) :
    d ^ 2 * s ≤ 8 * π ^ 2 := by
  have hdc : ContinuousOn (deriv h) (AnnularCut.ring s) :=
    (hh.deriv (ring_isOpen s)).continuousOn
  have hmem : ∀ r, Real.exp (-s) < r → r < 1 → ∀ θ, circleMap (0:ℂ) r θ ∈ AnnularCut.ring s := by
    intro r h1 h2 θ
    exact sphere_subset_ring h1 h2
      (circleMap_mem_sphere _ ((Real.exp_pos _).trans h1).le θ)
  have key : ∀ a b, Real.exp (-s) < a → a ≤ b → b < 1 → d ^ 2 * Real.log (b / a) ≤ 8 * π ^ 2 := by
    intro a b ha hab hb
    have ha0 : 0 < a := (Real.exp_pos _).trans ha
    have hb0 : 0 < b := ha0.trans_le hab
    set g : ℝ × ℝ → ℝ := fun p => p.1 * ‖deriv h (circleMap 0 p.1 p.2)‖ ^ 2 with hg
    have hgc : ContinuousOn g (Icc a b ×ˢ Icc (-π) π) := by
      refine continuousOn_fst.mul ((ContinuousOn.comp hdc ?_ ?_).norm.pow 2)
      · unfold circleMap; fun_prop
      · exact fun p hp => hmem _ (ha.trans_le hp.1.1) (hp.1.2.trans_lt hb) _
    have hg0 : ∀ p ∈ Icc a b ×ˢ Icc (-π) π, 0 ≤ g p := fun p hp =>
      mul_nonneg (ha0.le.trans hp.1.1) (sq_nonneg _)
    -- the area bound
    have harea : (∫ p in Icc a b ×ˢ Icc (-π) π, g p) ≤ π := by
      have hint : IntegrableOn g (Icc a b ×ˢ Icc (-π) π) :=
        hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hmeas : MeasurableSet (Icc a b ×ˢ Icc (-π) π) := measurableSet_Icc.prod measurableSet_Icc
      have hae : (Icc a b ×ˢ Icc (-π) π : Set (ℝ×ℝ)) =ᵐ[volume] (Icc a b ×ˢ Ioo (-π) π : Set (ℝ×ℝ)) := by
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Icc.symm
      have hl : ENNReal.ofReal (∫ p in Icc a b ×ˢ Icc (-π) π, g p)
          ≤ volume (h '' AnnularCut.ring s) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hg0)),
          setLIntegral_congr hae]
        set G : ℂ → ENNReal := (AnnularCut.ring s).indicator
          fun z => ENNReal.ofReal (‖deriv h z‖ ^ 2) with hG
        have harea : (∫⁻ z, G z) = volume (h '' AnnularCut.ring s) := by
          have hD : ∀ z ∈ AnnularCut.ring s, HasFDerivWithinAt h
              ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ)
              (AnnularCut.ring s) z := fun z hz =>
            (((hh.differentiableAt ((ring_isOpen s).mem_nhds hz)).hasDerivAt.hasFDerivAt
              ).restrictScalars ℝ).hasFDerivWithinAt
          have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            (ring_isOpen s).measurableSet hD hi (fun _ => (1:ENNReal))
          rw [setLIntegral_one] at this
          rw [this, hG, lintegral_indicator (ring_isOpen s).measurableSet]
          refine setLIntegral_congr_fun (ring_isOpen s).measurableSet fun z _ => ?_
          have hdet : (((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ :
              ℂ →L[ℝ] ℂ)).det = ‖deriv h z‖ ^ 2 := by
            have e : ((((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ :
                ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) =
                (LinearMap.toSpanSingleton ℂ ℂ (deriv h z)).restrictScalars ℝ := rfl
            rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars,
              Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
            congr 2
            rw [LinearMap.det_ring, LinearMap.toSpanSingleton_apply, one_smul]
          simp only [mul_one, hdet]
          rw [abs_of_nonneg]
          positivity
        rw [← harea, ← Complex.lintegral_comp_polarCoord_symm G]
        have hsub : Icc a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
          ⟨ha0.trans_le hp.1.1, hp.2⟩
        refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
        refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) fun p hp => ?_
        have hp0 : 0 ≤ p.1 := ha0.le.trans hp.1.1
        have e : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
          rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
          push_cast; ring
        have hin : circleMap (0:ℂ) p.1 p.2 ∈ AnnularCut.ring s :=
          hmem _ (ha.trans_le hp.1.1) (hp.1.2.trans_lt hb) _
        simp only [e, hG, indicator_of_mem hin, smul_eq_mul, hg]
        rw [ENNReal.ofReal_mul hp0]
      have hv : volume (h '' AnnularCut.ring s) ≤ ENNReal.ofReal π := by
        refine (measure_mono hm.image_subset).trans_eq ?_
        rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul]
        exact ENNReal.coe_nnreal_eq _ ▸ by simp
      exact (ENNReal.ofReal_le_ofReal_iff pi_pos.le).1 (hl.trans hv)
    have hint2 : IntegrableOn g (Icc a b ×ˢ Icc (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, setIntegral_prod g hint2] at harea
    -- the length bound on each circle
    set A : ℝ → ℝ := fun r => ∫ θ in Icc (-π) π, g (r, θ) with hA
    have hrow : ∀ r ∈ Icc a b, d ^ 2 * r⁻¹ ≤ 8 * π * A r := by
      intro r hr
      have h1 : Real.exp (-s) < r := ha.trans_le hr.1
      have h2 : r < 1 := hr.2.trans_lt hb
      have hr0 : 0 < r := (Real.exp_pos _).trans h1
      have hcn : Continuous fun θ => ‖deriv h (circleMap 0 r θ)‖ :=
        (hdc.comp_continuous (continuous_circleMap _ _) (hmem r h1 h2)).norm
      have hA' : A r = r * ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖ ^ 2 := by
        rw [hA]; dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
          ← intervalIntegral.integral_const_mul]
      have hlen := hL r h1 h2
      rw [intervalIntegral.integral_const_mul] at hlen
      have hcs := sq_integral_le hcn (show -π < π by linarith [pi_pos])
      set J := ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖
      set K := ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖ ^ 2
      have h4 : d ^ 2 ≤ (2 * (r * J)) ^ 2 := pow_le_pow_left₀ hd hlen 2
      have h5 : d ^ 2 ≤ 8 * π * r ^ 2 * K := by
        have : J ^ 2 ≤ 2 * π * K := by
          have e : π - -π = 2 * π := by ring
          rwa [e] at hcs
        nlinarith [sq_nonneg r]
      rw [← div_eq_mul_inv, div_le_iff₀ hr0, hA']
      nlinarith
    have hAi : IntegrableOn A (Icc a b) := by
      have := hgc.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, ← Measure.prod_restrict] at this
      exact this.integral_prod_left
    have hinv : IntegrableOn (fun r : ℝ => d ^ 2 * r⁻¹) (Icc a b) :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
        (ha0.trans_le hx.1).ne')).integrableOn_compact isCompact_Icc
    have hmono := setIntegral_mono_on hinv (hAi.const_mul (8*π)) measurableSet_Icc hrow
    rw [integral_const_mul, integral_const_mul] at hmono
    have hlog : (∫ r in Icc a b, r⁻¹) = Real.log (b / a) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        integral_inv_of_pos ha0 hb0]
    rw [hlog] at hmono
    refine hmono.trans ?_
    have := mul_le_mul_of_nonneg_left harea (show 0 ≤ 8*π by positivity)
    nlinarith [this]
  -- let the radii go to the two edges
  have he : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  by_contra hcon
  rw [not_le] at hcon
  have hd2 : 0 < d ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at hcon
    linarith [sq_nonneg π]
  set L := 8 * π ^ 2 / d ^ 2 with hLd
  have hLs : L < s := by rw [hLd, div_lt_iff₀ hd2]; linarith
  have hL0 : 0 ≤ L := by positivity
  set e := (s - L) / 3 with hedef
  have he0 : 0 < e := by rw [hedef]; linarith
  have h1 : Real.exp (-s) < Real.exp (-s + e) := Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp (-e) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h12 : Real.exp (-s + e) ≤ Real.exp (-e) := Real.exp_le_exp.2 (by rw [hedef]; linarith)
  have := key _ _ h1 h12 h2
  rw [← Real.exp_sub, Real.log_exp] at this
  have hLt : L < -e - (-s + e) := by rw [hedef]; linarith
  have : d ^ 2 * L < 8 * π ^ 2 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hLt hd2) this
  rw [hLd, mul_div_cancel₀ _ hd2.ne'] at this
  exact lt_irrefl _ this



/-- What the chart of a good observation gives in the plane. -/
lemma disk_data {M : OuterObservation} (hM : M.good) :
    DifferentiableOn ℂ (localCoord M.diskChart) (ball 0 1) ∧
    BijOn (localCoord M.diskChart) (ball 0 1) (pt ⁻¹' M.region) ∧
    localCoord M.diskChart 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, pt (localCoord M.diskChart z) = M.diskChart (pt z)) ∧
    BijOn M.diskChart disc M.region ∧ pole ∉ M.region := by
  obtain ⟨h1, -, h00, hext, -⟩ := hM
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -⟩ := hext
  set f := M.diskChart with hf
  set φ := localCoord f with hφdef
  set V : Set ℂ := pt ⁻¹' M.region with hVdef
  have hpr : pole ∉ M.region := fun h => connectedComponentIn_subset _ _ h
    (Or.inl (by rw [← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  have hfin : ∀ z ∈ ball (0 : ℂ) 1, f (pt z) ∈ M.region ∧ pt (φ z) = f (pt z) := by
    intro z hz
    have h2 : f (pt z) ∈ M.region := hbij.mapsTo ⟨z, hz, rfl⟩
    exact ⟨h2, Lib.N17_2Chart.pt_value fun e => hpr (e ▸ h2)⟩
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ fun e => hpr (e ▸ (hfin z hz).1)).differentiableWithinAt
  have hb : BijOn φ (ball 0 1) V := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · change pt (φ z) ∈ M.region
      rw [(hfin z hz).2]; exact (hfin z hz).1
    · have h2 : f (pt z) = f (pt z') := by rw [← (hfin z hz).2, ← (hfin z' hz').2, e]
      exact OnePoint.coe_injective (hbij.injOn ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ h2)
    · obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hbij.surjOn (show pt w ∈ M.region from hw)
      refine ⟨z, hz, ?_⟩
      change value (f (pt z)) = w
      rw [hp]
      rfl
  have h0 : φ 0 = 0 := by
    show value (f (pt 0)) = 0
    rw [h00]
    rfl
  exact ⟨hφ, hb, h0, fun z hz => (hfin z hz).2, hbij, hpr⟩


open IGBlueprint

/-- G1 of 80.1. Capacity time against annular modulus. -/
def Asym (M : OuterObservation) : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
    |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time


/-- A loop in the ring whose image goes once around 0 is not short. -/
lemma loop_long {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (AnnularCut.ring σ)) (hF0 : ∀ w ∈ AnnularCut.ring σ, F w ≠ 0)
    {γ γ' : ℝ → ℂ} (hγ : ∀ θ, HasDerivAt γ (γ' θ) θ) (hγ' : Continuous γ')
    (hγr : ∀ θ, γ θ ∈ AnnularCut.ring σ) (hper : γ π = γ (-π))
    (hFγ : ∀ θ : ℝ, F (γ θ) = (ρ:ℂ) * Complex.exp (θ * Complex.I)) :
    2 * π * Real.exp (-σ) ≤ ∫ θ in -π..π, ‖γ' θ‖ := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun θ => (hγ θ).continuousAt
  have hγ0 : ∀ θ, γ θ ≠ 0 := fun θ =>
    norm_pos_iff.1 ((Real.exp_pos _).trans (hγr θ).1)
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ) (U := univ)
    (show IsSimplyConnected (univ : Set ℝ) from by
      have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
      show SimplyConnectedSpace (univ : Set ℝ)
      infer_instance) isOpen_univ (g := γ) hγc.continuousOn
    (by rintro ⟨θ, -, h⟩; exact hγ0 θ h)
  have hLc' : Continuous L := continuousOn_univ.1 hLc
  have hL' : ∀ θ, Complex.exp (L θ) = γ θ := fun θ => hL (mem_univ θ)
  set S : Set ℂ := Complex.re ⁻¹' Ioo (-σ) 0 with hS
  have hSc : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.reLm
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSne : S.Nonempty := ⟨((-σ/2 : ℝ) : ℂ), by
    show ((-σ/2 : ℝ) : ℂ).re ∈ Ioo (-σ) 0
    rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩⟩
  have hring : ∀ u, u ∈ S ↔ Complex.exp u ∈ AnnularCut.ring σ := by
    intro u
    show u.re ∈ Ioo (-σ) 0 ↔ Real.exp (-σ) < ‖Complex.exp u‖ ∧ ‖Complex.exp u‖ < 1
    rw [Complex.norm_exp, Real.exp_lt_exp, Real.exp_lt_one_iff]
    exact Iff.rfl
  obtain ⟨Φ, hΦc, hΦ⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℂ) (U := S)
    (show IsSimplyConnected S from by
      have := hSc.contractibleSpace hSne
      show SimplyConnectedSpace S
      infer_instance) hSo (g := fun u => F (Complex.exp u))
    (hF.comp Complex.continuous_exp.continuousOn fun u hu => (hring u).1 hu)
    (by rintro ⟨u, hu, h⟩; exact hF0 _ ((hring u).1 hu) h)
  have hLS : ∀ θ, L θ ∈ S := fun θ => (hring _).2 (by rw [hL' θ]; exact hγr θ)
  have hΦL : Continuous fun θ => Φ (L θ) := hΦc.comp_continuous hLc' hLS
  set k : ℝ → ℂ := fun θ => Φ (L θ) - (θ:ℂ) * Complex.I with hk
  have hkc : Continuous k := hΦL.sub (Complex.continuous_ofReal.mul continuous_const)
  have hke : ∀ θ, Complex.exp (k θ) = ρ := by
    intro θ
    have h1 : Complex.exp (Φ (L θ)) = F (Complex.exp (L θ)) := hΦ (hLS θ)
    rw [hk]; dsimp only
    rw [Complex.exp_sub, h1, hL' θ, hFγ θ, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hconst : k π = k (-π) := by
    have hρ' : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have h := Complex.isCoveringMap_exp.eq_of_comp_eq (A := ℝ) (g₁ := k) (g₂ := fun _ => k (-π))
      hkc continuous_const (by
        funext θ
        exact Subtype.ext (show Complex.exp (k θ) = Complex.exp (k (-π)) by rw [hke, hke]))
      (-π) rfl
    exact congrFun h π
  have hLne : L π ≠ L (-π) := by
    intro h
    rw [hk] at hconst; dsimp only at hconst
    rw [h] at hconst
    have h2 := sub_right_inj.1 hconst
    have h3 := mul_right_cancel₀ Complex.I_ne_zero h2
    have h4 := Complex.ofReal_injective h3
    linarith [Real.pi_pos]
  have hbig : 2 * π ≤ ‖L π - L (-π)‖ := by
    have h1 : Complex.exp (L π) = Complex.exp (L (-π)) := by rw [hL', hL', hper]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have hn0 : n ≠ 0 := fun h => hLne (by rw [hn, h]; simp)
    rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    exact le_mul_of_one_le_left (by positivity) this
  have hderiv : ∀ θ, HasDerivAt L (γ' θ / γ θ) θ := by
    intro θ0
    have hev : ∀ᶠ θ in 𝓝 θ0, L θ = L θ0 + Complex.log (γ θ / γ θ0) := by
      have h1 : Tendsto (fun θ => (L θ - L θ0).im) (𝓝 θ0) (𝓝 0) := by
        have := (Complex.continuous_im.comp
          (hLc'.sub (continuous_const : Continuous fun _ : ℝ => L θ0))).tendsto θ0
        simpa [Function.comp_def, Pi.sub_apply] using this
      filter_upwards [h1.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)]
        with θ hθ
      rw [← hL' θ, ← hL' θ0, ← Complex.exp_sub, Complex.log_exp hθ.1 hθ.2.le]
      ring
    have h2 : HasDerivAt (fun θ => γ θ / γ θ0) (γ' θ0 / γ θ0) θ0 := (hγ θ0).div_const _
    have h3 := (h2.clog_real (by rw [div_self (hγ0 θ0)]; exact Complex.one_mem_slitPlane)).const_add
      (L θ0)
    rw [div_self (hγ0 θ0), div_one] at h3
    exact h3.congr_of_eventuallyEq hev
  have hqc : Continuous fun θ => γ' θ / γ θ := hγ'.div hγc hγ0
  have hftc : (∫ θ in -π..π, γ' θ / γ θ) = L π - L (-π) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      (hqc.intervalIntegrable _ _)
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hmono : (∫ θ in -π..π, ‖γ' θ / γ θ‖) ≤ ∫ θ in -π..π, Real.exp σ * ‖γ' θ‖ := by
    refine intervalIntegral.integral_mono_on hπ (hqc.norm.intervalIntegrable _ _)
      ((continuous_const.mul hγ'.norm).intervalIntegrable _ _) fun θ _ => ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hγ0 θ))]
    have h1 : 1 ≤ Real.exp σ * ‖γ θ‖ := by
      have := mul_le_mul_of_nonneg_left (hγr θ).1.le (Real.exp_pos σ).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc ‖γ' θ‖ = 1 * ‖γ' θ‖ := (one_mul _).symm
      _ ≤ (Real.exp σ * ‖γ θ‖) * ‖γ' θ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = Real.exp σ * ‖γ' θ‖ * ‖γ θ‖ := by ring
  have hfin : 2 * π ≤ Real.exp σ * ∫ θ in -π..π, ‖γ' θ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine hbig.trans (le_trans ?_ hmono)
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hπ
  have h := mul_le_mul_of_nonneg_left hfin (Real.exp_pos (-σ)).le
  rw [← mul_assoc (Real.exp (-σ)) (Real.exp σ), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  linarith

/-- **StubExit.** -/
theorem stubExit : StubExit := by
  intro M hM σ hσ
  obtain ⟨hφ, hb, h0, hpφ, hbij, hpr⟩ := disk_data hM
  set V0 : Set ℂ := pt ⁻¹' M.region with hV0
  have hreg : IsOpen M.region := by
    obtain ⟨-, -, -, hext, -⟩ := hM
    exact hext.1.2.1.1
  have hV0o : IsOpen V0 := hreg.preimage OnePoint.continuous_coe
  have h0V : (0:ℂ) ∈ V0 := by
    have := hb.mapsTo (mem_ball_self one_pos : (0:ℂ) ∈ ball 0 1)
    rwa [h0] at this
  have hwin : points (win V0) = V0 := hV0o.interior_eq
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV0o 0 h0V
  set Λ : ℝ := Real.exp (2 * σ) with hΛ
  have hΛ0 : 0 < Λ := Real.exp_pos _
  set ρ : ℝ := R * Real.exp (-Λ) with hρ
  have hρ0 : 0 < ρ := mul_pos hR (Real.exp_pos _)
  have hρR : ρ < R := mul_lt_of_lt_one_right hR (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hΛ0))
  have hpts : points (win (ball (0:ℂ) ρ)) = ball (0:ℂ) ρ := isOpen_ball.interior_eq
  refine ⟨win (ball 0 ρ), ρ/2, Real.log (ρ/2/4), ?_, half_pos hρ0, ?_, ?_⟩
  · refine ⟨by rw [hpts]; exact mem_ball_self hρ0, by
      rw [hpts]; exact (convex_ball _ _).isConnected ⟨0, mem_ball_self hρ0⟩, ?_⟩
    rw [insideCompactly, hpts, hwin, closure_ball _ hρ0.ne']
    exact ⟨isCompact_closedBall _ _, (closedBall_subset_ball hρR).trans hRV⟩
  · rw [hpts]; exact closedBall_subset_ball (half_lt_self hρ0)
  intro I hI hout hmod e he hstub
  subst hout
  obtain ⟨-, -, -, -, hmap, -⟩ := hI
  rw [hmod] at hmap
  set T := I.time with hT
  have htr : I.stub.finiteTrace = e.trace T := by
    rw [hstub]; exact Lib.N26_1Fin.finiteTrace_prefix he
  have h4 : ∀ s ≤ T, ‖e.η s‖ ≤ 4 * Real.exp s := by
    intro s hs
    have hf : reciprocalDisk (e.trace s) s (e.inv s) := (he.2.2.2 s hs).2.1.1
    have h0T : (0:ℂ) ∈ e.trace s := mem_insert _ _
    refine (Lib.KoebeAreaBound.exterior_estimates hf h0T).1 _ fun h => ?_
    have hsub : unboundedComp (e.trace s) ⊆ (pt '' e.trace s)ᶜ := connectedComponentIn_subset _ _
    exact hsub h ⟨e.η s, mem_insert_of_mem _ ⟨s, self_mem_Iic, rfl⟩, rfl⟩
  have hexit : ∃ s ≤ T, e.η s ∉ ball (0:ℂ) ρ := by
    by_contra hcon
    push Not at hcon
    have htrb : e.trace T ⊆ ball (0:ℂ) ρ := by
      refine insert_subset (mem_ball_self hρ0) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hcon s hs
    -- the outer part is not filled
    set E : Set ℂ := {z | ρ ≤ ‖z‖} with hE
    have hEc : IsPreconnected E := by
      have h : E = Complex.exp '' (Complex.re ⁻¹' Ici (Real.log ρ)) := by
        ext z; constructor
        · intro h1
          have hz : z ≠ 0 := norm_pos_iff.1 (hρ0.trans_le h1)
          refine ⟨Complex.log z, ?_, Complex.exp_log hz⟩
          rw [mem_preimage, Complex.log_re]
          exact Real.log_le_log hρ0 h1
        · rintro ⟨w, h1, rfl⟩
          show ρ ≤ ‖Complex.exp w‖
          rw [Complex.norm_exp]
          exact (Real.log_le_iff_le_exp hρ0).1 h1
      rw [h]
      exact ((convex_Ici _).linear_preimage Complex.reLm).isPreconnected.image _
        Complex.continuous_exp.continuousOn
    have hpole : pole ∈ closure (pt '' E) := by
      have h1 : Tendsto (fun x : ℝ => pt (x:ℂ)) atTop (𝓝 pole) := by
        have h2 : Tendsto (fun x : ℝ => (x:ℂ)) atTop (Filter.coclosedCompact ℂ) := by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
            ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_abs_atTop_atTop.congr fun x => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
        exact (OnePoint.tendsto_coe_infty.comp h2)
      refine mem_closure_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop ρ] with x hx
      refine ⟨(x:ℂ), ?_, rfl⟩
      show ρ ≤ ‖(x:ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx.trans (le_abs_self x)
    have hout : insert pole (pt '' E) ⊆ connectedComponentIn I.stub.traceᶜ pole := by
      refine IsPreconnected.subset_connectedComponentIn ?_ (mem_insert _ _) ?_
      · exact (hEc.image pt OnePoint.continuous_coe.continuousOn).subset_closure
          (subset_insert _ _) (insert_subset hpole subset_closure)
      · refine insert_subset ?_ ?_
        · intro h
          have h' : pole ∈ I.stub.trace := h
          have : pole ∈ pt '' e.trace T := by
            have h2 : (e.prefixTo T).trace = pt '' e.trace T := by
              rw [Lib.N26_1Fin.prefix_eq_raw he, Lib.N15_3G1Cut.trace_ofRaw]
              have h2 := Lib.N26_1Fin.image_raw he (v := 1) (by norm_num)
              have h3 : (Iic (1 : unitInterval)) = univ := eq_univ_of_forall fun x => x.2.2
              rw [h3, image_univ] at h2
              simpa using h2
            rw [hstub, h2] at h'
            exact h'
          obtain ⟨y, -, hy⟩ := this
          exact OnePoint.coe_ne_infty y hy
        · rintro _ ⟨z, hz, rfl⟩ h
          have : z ∈ e.trace T := by rw [← htr]; exact h
          exact absurd (mem_ball_zero_iff.1 (htrb this)) (not_lt.2 hz)
    set F := localCoord I.map with hF
    obtain ⟨⟨-, -, hmb, -, hmd⟩, -⟩ := hmap
    have hpreg : pole ∉ I.region := fun h => hpr h.1
    have hFpt : ∀ z ∈ AnnularCut.ring σ, I.map (pt z) ∈ I.region ∧ pt (F z) = I.map (pt z) := by
      intro z hz
      have h1 : I.map (pt z) ∈ I.region := hmb.mapsTo (mem_image_of_mem pt hz)
      exact ⟨h1, Lib.N17_2Chart.pt_value fun h => hpreg (h ▸ h1)⟩
    have hFd : DifferentiableOn ℂ F (AnnularCut.ring σ) := fun z hz =>
      (hmd z (mem_image_of_mem pt hz) fun h => hpreg (h ▸ (hFpt z hz).1)).differentiableWithinAt
    have hFi : InjOn F (AnnularCut.ring σ) := by
      intro z hz z' hz' h
      have h2 : I.map (pt z) = I.map (pt z') := by rw [← (hFpt z hz).2, ← (hFpt z' hz').2, h]
      exact OnePoint.coe_injective
        (hmb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') h2)
    have h0fill : pt (0:ℂ) ∈ I.fill := by
      intro h
      have h1 : pt (0:ℂ) ∈ I.stub.traceᶜ := connectedComponentIn_subset _ _ h
      apply h1
      show (0:ℂ) ∈ I.stub.finiteTrace
      rw [htr]; exact mem_insert _ _
    have hF0 : ∀ z ∈ AnnularCut.ring σ, F z ≠ 0 := by
      intro z hz h
      have h1 := (hFpt z hz).1
      rw [← (hFpt z hz).2, h] at h1
      exact h1.2 h0fill
    have hA : ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < R → w ∈ F '' AnnularCut.ring σ := by
      intro w h1 h2
      have hw : pt w ∈ I.region := by
        refine ⟨hRV (mem_ball_zero_iff.2 h2), fun h => h ?_⟩
        exact hout (mem_insert_of_mem _ (mem_image_of_mem pt h1.le))
      obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := hmb.surjOn hw
      refine ⟨z, hz, OnePoint.coe_injective ?_⟩
      exact (hFpt z hz).2.trans h3
    obtain ⟨-, hGc, hGd⟩ := inv_holo (ring_isOpen σ) (ring_preconnected σ) hFd hFi
    set G := Function.invFunOn F (AnnularCut.ring σ) with hG
    have hGm : ∀ w ∈ F '' AnnularCut.ring σ, G w ∈ AnnularCut.ring σ ∧ F (G w) = w :=
      fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
    set h : ℂ → ℂ := fun z => G ((R:ℂ) * z) with hh
    have hRn : ∀ z : ℂ, ‖(R:ℂ) * z‖ = R * ‖z‖ := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hmapA : MapsTo (fun z => (R:ℂ) * z) (AnnularCut.ring Λ) (F '' AnnularCut.ring σ) := by
      intro z hz
      refine hA _ ?_ ?_
      · rw [hRn, hρ]; exact mul_lt_mul_of_pos_left hz.1 hR
      · rw [hRn]; exact mul_lt_of_lt_one_right hR hz.2
    have hhd : DifferentiableOn ℂ h (AnnularCut.ring Λ) :=
      hGd.comp (differentiableOn_id.const_mul _) hmapA
    have hhi : InjOn h (AnnularCut.ring Λ) := by
      intro z hz z' hz' he'
      have h1 := congrArg F he'
      rw [hh] at h1; dsimp only at h1
      rw [(hGm _ (hmapA hz)).2, (hGm _ (hmapA hz')).2] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h1
    have hhm : MapsTo h (AnnularCut.ring Λ) (ball 0 1) := fun z hz =>
      mem_ball_zero_iff.2 (hGm _ (hmapA hz)).1.2
    have hhdc : ContinuousOn (deriv h) (AnnularCut.ring Λ) :=
      (hhd.deriv (ring_isOpen Λ)).continuousOn
    have hlen := length_area hΛ0 hhd hhi hhm (d := 4 * π * Real.exp (-σ)) (by positivity) (by
      intro r hr1 hr2
      have hr0 : 0 < r := (Real.exp_pos _).trans hr1
      have hmem : ∀ θ, circleMap (0:ℂ) r θ ∈ AnnularCut.ring Λ := fun θ =>
        sphere_subset_ring hr1 hr2 (circleMap_mem_sphere _ hr0.le θ)
      have hdc : Continuous fun θ => deriv h (circleMap 0 r θ) :=
        hhdc.comp_continuous (continuous_circleMap 0 r) hmem
      have hγ : ∀ θ, HasDerivAt (fun θ => h (circleMap 0 r θ))
          (deriv h (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) θ := fun θ =>
        ((hhd.differentiableAt ((ring_isOpen Λ).mem_nhds (hmem θ))).hasDerivAt).comp θ
          (hasDerivAt_circleMap 0 r θ)
      have h1 := loop_long hσ (mul_pos hR hr0) hFd.continuousOn hF0 hγ
        (hdc.mul ((continuous_circleMap 0 r).mul continuous_const))
        (fun θ => (hGm _ (hmapA (hmem θ))).1)
        (by
          have : circleMap (0:ℂ) r π = circleMap 0 r (-π) := by
            have := periodic_circleMap (0:ℂ) r (-π)
            rw [show -π + 2 * π = π by ring] at this
            exact this
          simp only [this])
        (fun θ => by
          show F (G ((R:ℂ) * circleMap 0 r θ)) = _
          rw [(hGm _ (hmapA (hmem θ))).2, circleMap_zero, Complex.ofReal_mul]
          ring)
      have h2 : (∫ θ in -π..π, ‖deriv h (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)‖) =
          ∫ θ in -π..π, r * ‖deriv h (circleMap 0 r θ)‖ := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [norm_mul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr0,
          mul_comm]
      rw [h2] at h1
      linarith)
    have hexp : Real.exp (-σ) ^ 2 * Λ = 1 := by
      rw [hΛ, sq, ← Real.exp_add, ← Real.exp_add, show -σ + -σ + 2 * σ = 0 by ring, Real.exp_zero]
    have h16 : (4 * π * Real.exp (-σ)) ^ 2 * Λ = 16 * π ^ 2 := by
      calc (4 * π * Real.exp (-σ)) ^ 2 * Λ = 16 * π ^ 2 * (Real.exp (-σ) ^ 2 * Λ) := by ring
        _ = 16 * π ^ 2 := by rw [hexp, mul_one]
    rw [h16] at hlen
    have : 0 < π ^ 2 := by positivity
    linarith
  obtain ⟨s, hsT, hs⟩ := hexit
  have hsρ : ρ ≤ ‖e.η s‖ := not_lt.1 fun h => hs (mem_ball_zero_iff.2 h)
  have hexpt : 4 * Real.exp (Real.log (ρ/2/4)) = ρ/2 := by
    rw [Real.exp_log (by positivity)]; ring
  have hsmall : ∀ u ≤ Real.log (ρ/2/4), u ≤ T → ‖e.η u‖ ≤ ρ/2 := fun u hu huT =>
    (h4 u huT).trans (hexpt ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu) (by norm_num))
  have ht2 : Real.log (ρ/2/4) ≤ T := by
    by_contra h
    have := hsmall s (hsT.trans (not_le.1 h).le) hsT
    linarith
  exact ⟨ht2, fun u hu => hsmall u hu (hu.trans ht2), s, hsT, by rw [hpts]; exact hs⟩

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.stubExit
