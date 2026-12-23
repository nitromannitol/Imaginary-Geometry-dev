import IGBlueprint.Lib.N27_3FinReader

/-!
# Node 27.3: the reader of a stopped ray

`reader`: for a flow line in a window, stopped at a time or at the exit, and two regions `D'` and `D` at the
tip, the code of the future in `D'` is one measurable function of the past and of the field in `D`; almost
surely this function also gives the codes of the lines of all matching launches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm onGood onGood_eq measurable_onGood)
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (phys Clear)
open IGBlueprint.Lib.N25_6Fin (fx tm)

theorem ae_map_std' {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : StdAe μ) {f : Ω → Y} (hf : AEMeasurable f μ) (hf' : StdAe (μ.map f)) {p : Y → Prop}
    (h : ∀ᵐ ω ∂μ, p (f ω)) : ∀ᵐ y ∂μ.map f, p y := by
  rw [Measure.map_congr hf.ae_eq_mk] at hf' ⊢
  refine N22_1Fin.ae_map_of_ae' hf.measurable_mk hμ hf' ?_
  filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
  rw [← h2]; exact h1

theorem lifted_absolute (e : PlaneRay) (ρ τ : ℝ) : (e.absolute τ).lifted ρ τ = e.lifted ρ τ := by
  have h1 : (e.absolute τ).U τ = e.U τ := by show e.U (min τ τ) = _; rw [min_self]
  have h2 : (e.absolute τ).V τ = e.V τ := by
    show e.U (min τ τ) + e.X (min τ τ) = _; rw [min_self]; rfl
  unfold PlaneRay.lifted; rw [h1, h2]

theorem seat_absolute {V : Window} {e : PlaneRay} {τ ρ : ℝ} {o : Opening} {N : Nest} :
    Seat V (e.absolute τ) τ ρ o N ↔ Seat V e τ ρ o N := by
  have h1 : (e.absolute τ).η τ = e.η τ := by show e.η (min τ τ) = _; rw [min_self]
  constructor
  · rintro ⟨a, b, c, d, f, g⟩
    exact ⟨by rw [a, lifted_absolute], b, c, d, by rwa [trace_absolute] at f, by rwa [h1] at g⟩
  · rintro ⟨a, b, c, d, f, g⟩
    exact ⟨by rw [a, lifted_absolute], b, c, d, by rwa [trace_absolute], by rwa [h1]⟩

/-- There is a small nest for the two regions. -/
def Ready (V : Window) (ρ : ℝ) (D' D : Set ℂ) (e : PlaneRay) (τ : ℝ) : Prop :=
  ∃ o N, Seat V e τ ρ o N ∧ D' \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside ∧
    phys (e.trace τ) o '' points N.middle.inside ⊆ D

theorem ready_absolute {V : Window} {e : PlaneRay} {τ ρ : ℝ} {D' D : Set ℂ} :
    Ready V ρ D' D (e.absolute τ) τ ↔ Ready V ρ D' D e τ := by
  unfold Ready; simp only [seat_absolute, trace_absolute]

theorem aemeas_code {U V : Window} {J : Measure (ExitPair U)} (hg : ∀ᵐ x ∂J, x.1 ∈ Good) (σ : ℝ) {D : Set ℂ}
    (hD : IsOpen D) : AEMeasurable (fun x : ExitPair U => cod x.1.η (capT V σ x.1) D) J := by
  set τ₁ : PlaneRay → ℝ := fun e => min σ (onGood (fun e => e.exitTime V) e)
  have hτ₁ : Measurable τ₁ := measurable_const.min (measurable_onGood (N22_1Fin.measurable_exitTime V))
  refine ⟨fun x => onGood (fun e => cod e.η (τ₁ e) D) x.1, (meas_cod hτ₁ hD).comp measurable_fst, ?_⟩
  filter_upwards [hg] with x hx
  rw [onGood_eq hx]
  show _ = cod x.1.η (min σ (onGood _ x.1)) D
  rw [onGood_eq hx]; rfl

theorem aemeas_read {U V : Window} {J : Measure (ExitPair U)} (hg : ∀ᵐ x ∂J, x.1 ∈ Good) {σ : ℝ}
    (hm : AEMeasurable (recT (U := U) V σ) J) (D : Set ℂ) :
    AEMeasurable (fun x : ExitPair U => readF U D (x.1.trace (capT V σ x.1)) x.2) J := by
  refine ⟨fun x => readF U D (hol (hm.mk _ x).2) x.2, measurable_readF measurable_snd fun C hC =>
    hm.measurable_mk.snd (meas_hol hC), ?_⟩
  filter_upwards [hg, hm.ae_eq_mk] with x h1 h2
  rw [← h2]
  show _ = readF U D (hol (x.1.absolute (capT V σ x.1))) x.2
  rw [hol_absolute h1]

/-- **The reader of a stopped ray.** -/
theorem reader {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (hVU : V ≤ U) (σ : ℝ) {D' D : Set ℂ} (hD' : IsOpen D') (hD : IsOpen D) (hDU : D ⊆ points U) :
    ∃ Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd, Measurable Φ ∧
      ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) m V U,
        Ready V (Seed.flow k 0 0).ρ D' D x.1 (capT V σ x.1) →
        cod x.1.η (capT V σ x.1) D' = Φ (recT V σ x, readF U D (x.1.trace (capT V σ x.1)) x.2) ∧
        ∀ (o : Opening) (N : Nest), Seat V x.1 (capT V σ x.1) (Seed.flow k 0 0).ρ o N →
          D' \ x.1.trace (capT V σ x.1) ⊆ phys (x.1.trace (capT V σ x.1)) o '' points N.inner.inside →
          ∀ (W : Window), points W = D \ x.1.trace (capT V σ x.1) →
          ∀ (B : Launch) (fi : ℂ → ℂ), B.valid N → o.model.matchesOn N k B → DifferentiableOn ℂ fi (points W) →
          MapsTo fi (points W) (points N.middle.inside) →
          (∀ z ∈ points W, phys (x.1.trace (capT V σ x.1)) o (fi z) = z) →
          ∀ᵐ w ∂paired k B.word,
            ccod (phys (x.1.trace (capT V σ x.1)) o) (x.1.η (capT V σ x.1)) D' (B.segment N w.1) =
              Φ (recT V σ x, rd U W (pullAdd W fi
                (fun z => -tm (Seed.flow k 0 0) x.1 (capT V σ x.1) o N (fi z)) (B.localField N k w.2))) := by
  obtain ⟨hJ, -, -, hadm, hm, K, hK, hKx⟩ := own_law hk hU hV σ
  set J := exitJoint (Seed.flow k 0 0) m V U
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun x h => h.1.good
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  have hstd' : StdAe (J.map (recT V σ)) := stdAe_rec (by
    refine (ae_map_iff hm (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hgood] with x hx
    exact N22_1Fin.good_absolute hx _)
  have hrec : ∀ x x' : ExitPair U, recT V σ x' = recT V σ x → capT V σ x'.1 = capT V σ x.1 ∧
      x'.1.absolute (capT V σ x.1) = x.1.absolute (capT V σ x.1) := fun x x' h => by
    have h1 : capT V σ x'.1 = capT V σ x.1 := congrArg Prod.fst h
    have h2 : x'.1.absolute (capT V σ x'.1) = x.1.absolute (capT V σ x.1) := congrArg Prod.snd h
    exact ⟨h1, by rwa [h1] at h2⟩
  have hopen : ∀ᵐ x ∂J, IsOpen (D \ x.1.trace (capT V σ x.1)) := hadm.mono fun x h =>
    hD.sdiff (hull_trace h.1.2.1.1 (min_le_right _ _)).comp.isClosed
  -- one function for all fibres
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_joint' (A := fun y => Ready V (Seed.flow k 0 0).ρ D' D y.2 y.1) hstd hm
    (aemeas_read hgood hm D) (aemeas_code (V := V) hgood σ hD') hK (by
      refine ae_map_std' hstd hm hstd' ?_
      filter_upwards [hadm, hKx, hopen] with x h1 ⟨h2, h3, h4⟩ h5 hA
      obtain ⟨o, N, hS, hc1, hc2⟩ := ready_absolute.1 hA
      have hg : x.1.geometricTo (x.1.exitTime V) := h1.1.2.1.1
      have hτ : capT V σ x.1 ≤ x.1.exitTime V := min_le_right _ _
      have hfib : ∀ᵐ x' ∂K (recT V σ x), capT V σ x'.1 = capT V σ x.1 ∧
          x'.1.absolute (capT V σ x.1) = x.1.absolute (capT V σ x.1) ∧ Adm (Seed.flow k 0 0) V x'.1 := by
        filter_upwards [h3] with x' hx'
        exact ⟨(hrec x x' hx'.1).1, (hrec x x' hx'.1).2, hx'.2⟩
      obtain ⟨g, hg1, hg2⟩ := hS.fibre_fn hk hg hτ hfib
        (h4 o N (by rw [hS.a]; exact (lifted_absolute _ _ _).symm) hS.use hS.unf (by
          have h6 := hS.maps
          intro z hz
          show localCoord ((x.1.absolute (capT V σ x.1)).inv (capT V σ x.1)) (o.f z) ∈ _
          rw [inv_absolute, inv_eq hg hτ]
          exact h6 hz)) hD' hc1 (W := ⟨_, h5⟩) (fun z hz => hDU hz.1) rfl hc2 rfl
      refine ⟨g, hg1, ?_⟩
      filter_upwards [hg2, hfib] with x' a1 ⟨a2, a3, _⟩
      rw [a2, trace_of_past a3]; exact a1)
  refine ⟨Φ, hΦ, ?_⟩
  have hfae := N27_1Fin.fibre_ae hK hΦe
  filter_upwards [hadm, hKx, hopen, hΦe, hfae] with x h1 ⟨h2, h3, h4⟩ h5 h6 h7 hA
  have hA' := ready_absolute.2 hA
  refine ⟨h6 hA', fun o N hS hc1 W hW B fi hB hmat hfi hfm hfe => ?_⟩
  have hg : x.1.geometricTo (x.1.exitTime V) := h1.1.2.1.1
  have hτ : capT V σ x.1 ≤ x.1.exitTime V := min_le_right _ _
  have hfib : ∀ᵐ x' ∂K (recT V σ x), capT V σ x'.1 = capT V σ x.1 ∧
      x'.1.absolute (capT V σ x.1) = x.1.absolute (capT V σ x.1) ∧ Adm (Seed.flow k 0 0) V x'.1 := by
    filter_upwards [h3] with x' hx'
    exact ⟨(hrec x x' hx'.1).1, (hrec x x' hx'.1).2, hx'.2⟩
  have hWU : W ≤ U := fun z (hz : z ∈ points W) => hDU (by rw [hW] at hz; exact hz.1)
  refine hS.fibre_launch hk hg hτ hfib
    (h4 o N (by rw [hS.a]; exact (lifted_absolute _ _ _).symm) hS.use hS.unf (by
      have h6 := hS.maps
      intro z hz
      show localCoord ((x.1.absolute (capT V σ x.1)).inv (capT V σ x.1)) (o.f z) ∈ _
      rw [inv_absolute, inv_eq hg hτ]
      exact h6 hz)) hD' hc1 (D := D) (g := fun s => Φ (recT V σ x, s)) hWU hW rfl hVU ?_
    hB hmat hfi hfm hfe
  filter_upwards [h7, h3, hfib] with x' a1 a2 ⟨a3, a4, _⟩
  rw [a2.1, a3, trace_of_past a4] at a1
  exact a1 hA'

end IGBlueprint.Lib.N27_3Fin
