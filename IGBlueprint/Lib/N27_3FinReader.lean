import IGBlueprint.Lib.N27_3FinSeat

/-!
# Node 27.3: the code of a stopped ray is one function of the past and the nearby field

`Seat.fibre_fn`: in a fibre the code is a measurable function of the reading of the field.
`Seat.fibre_launch`: this function gives the codes of the lines of all matching launches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (phys Clear)
open IGBlueprint.Lib.N25_6Fin (fx tm)

/-- Almost sure properties move along almost everywhere measurable maps from almost standard spaces. -/
theorem ae_map_std {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : StdAe μ) {f : Ω → Y} (hf : AEMeasurable f μ) {p : Y → Prop}
    (h : ∀ᵐ ω ∂μ, p (f ω)) : ∀ᵐ y ∂μ.map f, p y := by
  rw [Measure.map_congr hf.ae_eq_mk]
  refine N22_1Fin.ae_map_of_ae' hf.measurable_mk hμ
    ⟨Y, inferInstance, inferInstance, id, id, measurable_id, measurable_id, .of_forall fun _ => rfl⟩ ?_
  filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
  rw [← h2]; exact h1

/-- A measurable version of the code of a curve. -/
theorem exists_ccod {A₀ : Set ℂ} (hA₀ : IsOpen A₀) (hA₀' : A₀ ⊆ H) {f : ℂ → ℂ} {w₀ : ℂ} (hf : ContinuousOn f A₀)
    (h0 : Tendsto f (𝓝[A₀] 0) (𝓝 w₀)) {D : Set ℂ} (hD : IsOpen D) :
    ∃ Γ : Curve → Cd, Measurable Γ ∧ ∀ q : RawCurve, InH A₀ q → Γ (Curve.ofRaw q) = ccod f w₀ D (Curve.ofRaw q) := by
  obtain ⟨S, hS, hS'⟩ := exists_seen hA₀ hA₀' hf h0 hD
  choose B hB hB' using fun b => exists_seen hA₀ hA₀' hf h0 (O := rb b) isOpen_ball
  refine ⟨fun c b => ∃ t, c.rep t ∈ B b ∧ ∀ s ≤ t, c.rep s ∈ S, measurable_pi_iff.2 fun b =>
    measurableSet_setOfPred.1 (meas_seen (hB b) hS), fun q hq => ?_⟩
  funext b
  have hr : InH A₀ (Curve.ofRaw q).rep := inH_congr (N17_2Chart.ofRaw_rep (Curve.ofRaw q)).symm hq
  refine propext (exists_congr fun t => and_congr ?_ (forall₂_congr fun s _ => ?_))
  · obtain ⟨z, hz, he⟩ := hr t
    rw [he]; exact hB' b z hz
  · obtain ⟨z, hz, he⟩ := hr s
    rw [he]; exact hS' z hz

/-- A field is read back from its values at the generating tests. -/
theorem exists_unread {U W : Window} (hW : W ≤ U) :
    ∃ r : (Ix → ℝ) → Fld W, Measurable r ∧ ∀ u, r (rd U W u) = u := by
  have h1 : MeasurableEmbedding (rd U W) := (measurable_rd U W).measurableEmbedding fun _ _ h => rd_inj hW h
  obtain ⟨r, hr, h2⟩ := h1.exists_measurable_extend (measurable_id : Measurable (id : Fld W → Fld W))
    fun _ => ⟨0⟩
  exact ⟨r, hr, fun u => congrFun h2 u⟩

namespace Seat

variable {V : Window} {e : PlaneRay} {τ ρ T : ℝ} {o : Opening} {N : Nest} (h : Seat V e τ ρ o N)
include h

theorem tip_eq (hg : e.geometricTo T) (hτ : τ ≤ T) : F (e.trace τ) (o.f 0) = e.η τ := by
  have h2 : (e.inward τ).tip 0 = o.f 0 := by
    have h1 := N28_1Fin.inward_W0 e τ
    have h2 : radialTip (e.inward τ).W 0 = cis ((e.inward τ).W 0) :=
      N23_1.radialTip_at_zero ((hg.2.2.2 τ hτ).2.2.2 0 (by simpa using hτ)).1
    show radialTip _ 0 = _
    rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero h.z_pos, h.aw]
    simp
  have h3 := (N27_1Fin.inward_tip_spec (t := 0) hg (by simpa using hτ)).2.2
  rw [h2, NNReal.coe_zero, add_zero] at h3
  exact h3

theorem tip_lim (hg : e.geometricTo T) (hτ : τ ≤ T) : Tendsto (phys (e.trace τ) o) (𝓝[Hp o] 0) (𝓝 (e.η τ)) := by
  rw [← h.tip_eq hg hτ]; exact phys_zero (hull_trace hg hτ) h.z_pos

theorem ccod_meas (hg : e.geometricTo T) (hτ : τ ≤ T) {D : Set ℂ} (hD : IsOpen D) :
    ∃ Γ : Curve → Cd, Measurable Γ ∧ ∀ q : RawCurve, InH (Hp o) q →
      Γ (Curve.ofRaw q) = ccod (phys (e.trace τ) o) (e.η τ) D (Curve.ofRaw q) :=
  exists_ccod (isOpen_Hp o) (Hp_sub o) (phys_cont (hull_trace hg hτ) h.z_pos) (h.tip_lim hg hτ) hD

variable {U : Window} {k σ : ℝ} (hk : flowing k) {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ]
  (hg : e.geometricTo T) (hτ : τ ≤ T)
  (hrec : ∀ᵐ x' ∂κ, capT V σ x'.1 = τ ∧ x'.1.absolute τ = e.absolute τ ∧ Adm (Seed.flow k 0 0) V x'.1)
  (ht : o.tested N k (κ.map (o.fromExit N (Seed.flow k 0 0) τ))) {D' D : Set ℂ} (hD' : IsOpen D')
  (hcov : D' \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside)
  {W : Window} (hW : W ≤ U) (hWD : points W = D \ e.trace τ)
include hk hg hτ hrec ht hD' hcov hW hWD

/-- **The code as a function of the field in the fibre.** -/
theorem fibre_fn (hin : phys (e.trace τ) o '' points N.middle.inside ⊆ D) (hρ : (Seed.flow k 0 0).ρ = ρ) :
    ∃ g : (Ix → ℝ) → Cd, Measurable g ∧ ∀ᵐ x' ∂κ, cod x'.1.η τ D' = g (readF U D (e.trace τ) x'.2) := by
  have hK := hull_trace hg hτ
  obtain ⟨hm, hcode⟩ := h.fibre_code hk hg hτ hrec ht hD' hcov
  obtain ⟨G, hG, hGe, -, -⟩ := ht.2
  obtain ⟨Γ, hΓ, hΓe⟩ := h.ccod_meas hg hτ hD'
  obtain ⟨r, hr, hre⟩ := exists_unread hW
  obtain ⟨hd, hi⟩ := h.conf hg hτ
  have hc := h.tm_cont (good_flow hk) hρ hg hτ
  have hmW : MapsTo (phys (e.trace τ) o) (points N.middle.inside) (points W) := fun z hz => by
    rw [hWD]
    exact ⟨hin ⟨z, hz, rfl⟩, Hull.ext_disjoint (phys_ext hK h.z_pos (h.mid_Hp hz))⟩
  refine ⟨fun s => Γ (G (pullAdd N.middle.inside (phys (e.trace τ) o) (tm (Seed.flow k 0 0) e τ o N) (r s))),
    hΓ.comp (hG.comp ((N25_6Fin.measurable_pull hd hi hmW hc).comp hr)), ?_⟩
  filter_upwards [hcode, ae_of_ae_map hm hGe, hrec] with x' ⟨h1, q, hq, h2⟩ h3 ⟨_, h5, _⟩
  rw [h1, readF_eq hW hWD, hre, N25_6Fin.pullAdd_restr hd hi hmW hW hc, ← read_eq h5 hg hτ, h3, h2]
  exact (hΓe q hq).symm

/-- **The function of a fibre gives the codes of the lines of all matching launches.** -/
theorem fibre_launch (hρ : (Seed.flow k 0 0).ρ = ρ) (hVU : V ≤ U) {g : (Ix → ℝ) → Cd}
    (hgE : ∀ᵐ x' ∂κ, cod x'.1.η τ D' = g (readF U D (e.trace τ) x'.2)) {B : Launch} (hB : B.valid N)
    (hmat : o.model.matchesOn N k B) {fi : ℂ → ℂ} (hfi : DifferentiableOn ℂ fi (points W))
    (hfm : MapsTo fi (points W) (points N.middle.inside)) (hfe : ∀ z ∈ points W, phys (e.trace τ) o (fi z) = z) :
    ∀ᵐ w ∂paired k B.word, ccod (phys (e.trace τ) o) (e.η τ) D' (B.segment N w.1) =
      g (rd U W (pullAdd W fi (fun z => -tm (Seed.flow k 0 0) e τ o N (fi z)) (B.localField N k w.2))) := by
  have hK := hull_trace hg hτ
  obtain ⟨hm, hcode⟩ := h.fibre_code hk hg hτ hrec ht hD' hcov
  obtain ⟨G, hG, hGe, -, hGB⟩ := ht.2
  obtain ⟨hd, hi⟩ := h.conf hg hτ
  have hc := h.tm_cont (good_flow hk) hρ hg hτ
  have hN := h.use.2.1
  have hmU : MapsTo (phys (e.trace τ) o) (points N.middle.inside) (points U) := fun z hz =>
    hVU (h.maps (subset_closure (N4_1.middle_subset_outer hN hz)))
  obtain ⟨c, hc0, hcl, -⟩ := id h.clr
  have hv := N5_2L.launch_valid_id hN (word_ready h.use.1 hc0 hcl)
  have hstd : StdAe κ := N22_1Fin.stdAe_pair (hrec.mono fun x hx => hx.2.2.good)
  set P : Curve × Fld N.middle.inside → Prop := fun u => ccod (phys (e.trace τ) o) (e.η τ) D' (G u.2) =
    g (rd U W (pullAdd W fi (fun z => -tm (Seed.flow k 0 0) e τ o N (fi z)) u.2)) with hP
  have h1 : ∀ᵐ x' ∂κ, P (o.fromExit N (Seed.flow k 0 0) τ x') := by
    filter_upwards [hcode, ae_of_ae_map hm hGe, hrec, hgE] with x' ⟨h1, _⟩ h3 ⟨_, h5, _⟩ h6
    show ccod _ _ _ (G _) = _
    rw [h3, ← h1, h6, readF_eq hW hWD, read_eq h5 hg hτ,
      pull_back hW hd hi hmU hc hfi hfm hfe]
  have h2 : ∀ᵐ u ∂κ.map (o.fromExit N (Seed.flow k 0 0) τ), P u := ae_map_std hstd hm h1
  have h3 : ∀ᵐ u ∂o.model.experiment N k, P u := ht.1.2.ae_le h2
  have h4 : ∀ᵐ u ∂B.experiment N k, P u :=
    ((N4_1Final.n4_1 k hk.1).1 N _ _ hN hv hB hmat).1.2.ae_le h3
  have h5 := ae_of_ae_map (N4_1.experiment_aemeasurable hN hB hk.1) h4
  filter_upwards [h5, (hGB B hB hmat).1] with w h6 h7
  rw [← h7]; exact h6

end Seat

end IGBlueprint.Lib.N27_3Fin
