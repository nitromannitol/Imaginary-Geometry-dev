import IGBlueprint.Lib.N40_4FinBnd
import IGBlueprint.Lib.N40_4FinOdt

/-!
# Node 40.4: the mean of the residual at the sides of the run

`bank_run`: at the sides of the past of the run up to a rational time `q` after its last change, the mean of the field given
the walls and this past has, in the chart of the run, the boundary values of the harmonic function of the word of the run.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (rayCode RayPath)
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (cutExteriorField)

variable {p : Seed} {K θ : ℝ} {u : StrictPlan}

/-- The code of the walls and of the past of the run. -/
def cod (u : StrictPlan) (p : Seed) (q : ℝ) (x : WPField p.r) : Walls × RayPath :=
  (walls p x, rayCode ((run u p (sectorField p x)).e.absolute q))

/-- The residual of the plane field. -/
structure RunRes (u : StrictPlan) (p : Seed) (q : ℝ) (D : WPField p.r → PlaneField) : Prop where
  mD : AEMeasurable D (wpField p.r)
  mc : AEMeasurable (cod u p q) (wpField p.r)
  mg : AEMeasurable (sectorField p) (wpField p.r)
  green : GreenGiven (wpField p.r) (readSigma (wpField p.r) fun x => (cod u p q x, sectorField p x - D x)) D (fun _ => 0)
    (offRun u p q)
  harm : ∀ᵐ x ∂wpField p.r, HarmonicDist (sectorField p x - D x) (offRun u p q x)

theorem exists_runRes (hp : p.sector K) (hu : u.valid) (q : ℝ) : ∃ D, RunRes u p q D := by
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := run_residual hp hu q
  exact ⟨D, h1, h2, h3, h4, h5⟩

theorem RunRes.pair {q : ℝ} {D : WPField p.r → PlaneField} (R : RunRes u p q D) :
    AEMeasurable (fun x => (cod u p q x, sectorField p x - D x)) (wpField p.r) :=
  R.mc.prodMk ((N25_2.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp measurable_fst).sub
      ((N25_2.measurable_eval φ).comp measurable_snd) : Measurable fun y : PlaneField × PlaneField => y.1 - y.2).comp_aemeasurable
        (R.mg.prodMk R.mD))

/-- The residual in the disk at the time `q`. -/
def DD (u : StrictPlan) (p : Seed) (q : ℝ) (D : WPField p.r → PlaneField) (x : WPField p.r) : Fld punctured :=
  pullAdd punctured (localCoord ((run u p (sectorField p x)).e.inv q)) (fun _ => 0) (D x)

/-- The holes of the past are open. -/
theorem isOpen_holes {e : PlaneRay} (hg : e.generated) (s : ℝ) : IsOpen (e.outside s \ e.exterior s) := by
  have hK : IsClosed (pt '' e.trace s) := ((N24_3Fin.hull_trace (hg s) le_rfl).comp.image OnePoint.continuous_coe).isClosed
  have h1 : IsOpen ((pt '' e.trace s)ᶜ \ e.domain s) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    refine mem_of_superset (hK.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ?_
    refine ⟨connectedComponentIn_subset _ y hz, fun hx => hy.2 ?_⟩
    have he := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hz).symm
    show y ∈ connectedComponentIn _ _
    rw [he]
    exact mem_connectedComponentIn hy.1
  have h2 := h1.preimage OnePoint.continuous_coe
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨fun ⟨w, hw, he⟩ => a1 (by rw [← OnePoint.coe_injective he]; exact hw), a2⟩
  · rintro ⟨a1, a2⟩
    exact ⟨fun h => a1 ⟨z, h, rfl⟩, a2⟩

/-- The chart takes the punctured disk onto the exterior. -/
theorem chart_image {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    localCoord (e.inv s) '' points punctured = e.exterior s := by
  rw [N21_2Fin.points_punctured]
  exact N21_3.exterior_eq (gen_disk hg s)

/-- **The plane residual, pulled into the disk.** -/
theorem RunRes.disk (hp : p.sector K) (hu : u.valid) {q : ℚ} {D : WPField p.r → PlaneField} (R : RunRes u p q D) :
    GreenGiven (wpField p.r) (readSigma (wpField p.r) fun x => (cod u p q x, sectorField p x - D x)) (DD u p q D)
      (fun _ => 0) fun x => pre (run u p (sectorField p x)).e q (offRun u p q x) := by
  have hprob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  obtain ⟨f, hf, hfe⟩ := exists_cread p q
  have h0 := run_off hp hu
  let T : Set ((Walls × RayPath) × PlaneField) := {y | ∃ e : PlaneRay, e.generated ∧ e ∈ N22_1Fin.Good ∧ y.1.2 = rayCode (e.absolute q)}
  let F : WPField p.r → (Walls × RayPath) × PlaneField := fun x => (cod u p q x, sectorField p x - D x)
  have hF : AEMeasurable F (wpField p.r) := R.pair
  have hFT : ∀ᵐ x ∂wpField p.r, F x ∈ T := h0.mono fun x ⟨a, b, h⟩ => ⟨_, (h q).hr.gen, (h q).hr.st.1, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hFT.exists
  obtain ⟨g, hg, hgT, hge⟩ := hF.exists_ae_eq_range_subset hFT ⟨_, hx₀⟩
  let F' : WPField p.r → T := fun x => ⟨g x, hgT (mem_range_self x)⟩
  have hF' : Measurable F' := hg.subtype_mk
  have hs : readSigma (wpField p.r) F' = readSigma (wpField p.r) F := by
    refine le_antisymm (fun B hB => ?_) (N26_1Fin.readSigma_mono (f := Subtype.val) measurable_subtype_coe
      (hge.mono fun x hx => hx.symm))
    obtain ⟨h1, C, ⟨C', hC', rfl⟩, h2⟩ := N22_1Fin.mem_readSigma.1 hB
    refine N22_1Fin.mem_readSigma.2 ⟨h1, C', hC', ?_⟩
    filter_upwards [h2, hge] with x a1 a2
    rw [a2]; exact a1
  let A : WPField p.r → Window := fun x => ⟨interior (offRun u p q x), isOpen_interior⟩
  have hA : ∀ᵐ x ∂wpField p.r, points (A x) = offRun u p q x := h0.mono fun x ⟨a, b, h⟩ => (h q).isOpen.interior_eq
  have hrd : ∀ᵐ x ∂wpField p.r, ∀ z ∈ points punctured,
      f (F' x).1.1.2 z = localCoord ((run u p (sectorField p x)).e.inv q) z := by
    filter_upwards [h0, hge] with x ⟨a, b, h⟩ h2 z hz
    show f (g x).1.2 z = _
    rw [← h2]
    exact hfe _ (h q).hr.gen (h q).hr.st.1 z hz
  have hcf : ∀ y : T, DifferentiableOn ℂ (f y.1.1.2) (points punctured) ∧ InjOn (f y.1.1.2) (points punctured) := by
    rintro ⟨y, e, h1, h2, h3⟩
    obtain ⟨k1, k2, -⟩ := N21_2Fin.chart_conf h1 q
    have k3 := hfe e h1 h2
    rw [← h3] at k3
    exact ⟨k1.congr k3, k2.congr fun z hz => (k3 z hz).symm⟩
  have h1 := rand_green (P := wpField p.r) (F := F') (D := D) (A := A) hF'.aemeasurable R.mD (by
      filter_upwards [h0, hA] with x ⟨a, b, h⟩ h2
      have h3 : A x = (h q).pit.op := TopologicalSpace.Opens.ext h2
      exact ⟨h3 ▸ (h q).adm, h2 ▸ (h q).pit.ne⟩)
    (by
      rw [hs]
      refine ⟨R.green.1, R.green.2.1, fun φ => (R.green.2.2 φ).trans ?_⟩
      filter_upwards [hA] with x hx
      show _ = charGaussian _ (greenCov (points (A x)) φ φ)
      rw [hx])
    (V := punctured) (f := fun y => f y.1.1.2) (fun w _ => (hf w).comp (measurable_subtype_coe.fst.snd))
    (ae_of_all _ hcf) (by
      filter_upwards [h0, hA, hrd] with x ⟨a, b, h⟩ h2 h3
      rw [h2, EqOn.image_eq h3, chart_image (h q).hr.gen]
      have : offRun u p q x \ (run u p (sectorField p x)).e.exterior q =
          offRun u p q x ∩ ((run u p (sectorField p x)).e.outside q \ (run u p (sectorField p x)).e.exterior q) := by
        ext z; exact ⟨fun hz => ⟨hz.1, (h q).sub hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
      rw [this]
      exact (h q).isOpen.inter (isOpen_holes (h q).hr.gen q))
  rw [hs] at h1
  have e1 : ∀ᵐ x ∂wpField p.r, pullAdd punctured (f (F' x).1.1.2) (fun _ => 0) (D x) = DD u p q D x :=
    hrd.mono fun x hx => N29_1.pullAdd_eqOn hx (fun _ _ => rfl) _
  refine ⟨h1.2.1, h1.2.2.1, fun φ => ?_⟩
  have e2 : (fun x => cis (DD u p q D x φ)) =ᵐ[wpField p.r] fun x => cis (pullAdd punctured (f (F' x).1.1.2) (fun _ => 0) (D x) φ) :=
    e1.mono fun x hx => by show cis _ = cis _; rw [hx]
  refine (condExp_congr_ae e2).trans ((h1.2.2.2 φ).trans ?_)
  filter_upwards [hA, hrd] with x a1 a2
  have : points punctured ∩ f (F' x).1.1.2 ⁻¹' points (A x) = pre (run u p (sectorField p x)).e q (offRun u p q x) := by
    rw [a1]
    ext z
    refine and_congr_right fun hz => ?_
    rw [mem_preimage, mem_preimage, a2 z hz]
  show charGaussian _ _ = charGaussian _ _
  rw [this]

/-- What the state at the time `q` says of the point `x`. -/
def AtOk (u : StrictPlan) (p : Seed) (q : ℚ) (W : At p (wpField p.r)) (x : WPField p.r) : Prop :=
  let c := run u p (sectorField p x)
  c.done = false ∧ (∀ i ∈ c.stages, i.2 < (q : ℝ)) ∧ ∃ a : ℝ,
    restrictField punctured (W.Y x).2 = shift (cutExteriorField p c.e q (shift (sectorField p x) (c.angle * p.σ))) a ∧
    ∀ z, (W.Y x).1.2.2.2.2.harmonic p.q p.C z = (c.marks q).harmonic p.q p.C z + a

theorem Lw.smul {Ω : Type} [MeasurableSpace Ω] {S : List (ℝ × ℤ)} {j : ℕ} {P : Measure Ω} {X : Ω → St × DiskField}
    (h : Lw p S j P X) (c : ℝ≥0∞) : Lw p S j (c • P) X :=
  ⟨h.meas, Measure.ae_smul_measure h.good c, fun A B hA hB => by
    rw [Measure.smul_apply, h.law A B hA hB, Measure.restrict_smul, lintegral_smul_measure]⟩

/-- **The odd reflection at the circle**, at one chart and one state. -/
theorem RunRes.odd (hp : p.sector K) (hu : u.valid) {q : ℚ} {D : WPField p.r → PlaneField} (R : RunRes u p q D)
    (W : At p (wpField p.r)) (hW : ∀ᵐ x ∂wpField p.r, x ∈ W.E → AtOk u p q W x) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᵐ x ∂wpField p.r, x ∈ W.E → MapsTo (arc a) (halfDisk ρ) (pre (run u p (sectorField p x)).e q (offRun u p q x)) →
      ∀ v ∈ Ioo 0 ρ, oddAcross v (hvalue (rsd p (W.Y x) - DD u p q D x) ∘ arc a) := by
  have hprob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  rcases eq_or_ne ((wpField p.r) W.E) 0 with h0 | h0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx h
    exact absurd h hx
  let P' : Measure (WPField p.r) := ((wpField p.r) W.E)⁻¹ • (wpField p.r).restrict W.E
  have hP' : IsProbabilityMeasure P' := ProbabilityTheory.cond_isProbabilityMeasure h0
  have hc : ((wpField p.r) W.E)⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0)
  have hle : P' ≤ ((wpField p.r) W.E)⁻¹ • (wpField p.r) := by
    refine Measure.le_iff.2 fun s hs => ?_
    show ((wpField p.r) W.E)⁻¹ * _ ≤ ((wpField p.r) W.E)⁻¹ * _
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
  have hlaw := (W.law.smul ((wpField p.r) W.E)⁻¹).green hp.2.2.1.1
  have hX := (W.law.smul ((wpField p.r) W.E)⁻¹).meas
  have hoff := run_off hp hu
  have h1 : ∀ᵐ x ∂P', x ∈ W.E := Measure.ae_smul_measure (ae_restrict_mem W.mE) _
  have hae {Q : WPField p.r → Prop} (h : ∀ᵐ x ∂(wpField p.r), Q x) : ∀ᵐ x ∂P', Q x := Measure.ae_smul_measure (ae_restrict_of_ae h) _
  let A : WPField p.r → Window := fun _ => punctured
  let B : WPField p.r → Window := fun x => ⟨interior (pre (run u p (sectorField p x)).e q (offRun u p q x)), isOpen_interior⟩
  have hB : ∀ᵐ x ∂(wpField p.r), points (B x) = pre (run u p (sectorField p x)).e q (offRun u p q x) := hoff.mono fun x ⟨a, b, h⟩ =>
    (isOpen_pre (h q).hr.gen q (h q).isOpen).interior_eq
  have hBA : ∀ x, B x ≤ A x := fun x => interior_subset.trans inter_subset_left
  have H : Odt (readSigma P' fun ω => (W.Y ω).1) (readSigma (wpField p.r) fun x => (cod u p q x, sectorField p x - D x)) inferInstance
      P' (wpField p.r) (fun x => rsd p (W.Y x)) (DD u p q D) A B (fun _ => arc a) ρ ((wpField p.r) W.E)⁻¹ := by
    refine ⟨N42_1Fin.readSigma_le _, N42_1Fin.readSigma_le _, hc, hle, ae_of_all _ fun x => ⟨hBA x, le_rfl⟩,
      ae_of_all _ fun x => ⟨hBA x, le_rfl⟩, hlaw, ?_, ?_,
      recorded_read (F := fun ω => (W.Y ω).1) hX.fst.aemeasurable (measurable_const (a := arc a)),
      ?_, ae_of_all _ fun _ => arc_chart a hρ hρ1, ae_of_all _ fun _ => arc_chart a hρ hρ1⟩
    · refine ⟨(R.disk hp hu).1, (R.disk hp hu).2.1, fun φ => ((R.disk hp hu).2.2 φ).trans ?_⟩
      filter_upwards [hB] with x hx
      show _ = charGaussian _ (greenCov (points (B x)) φ φ)
      rw [hx]
    · filter_upwards [h1, hae hW, hae hoff, hae R.harm, hae hB] with x k1 k2 ⟨b₁, b₂, k3⟩ ⟨M, k4, k5⟩ k6
      obtain ⟨-, -, a, k7, k8⟩ := k2 k1
      rw [k6]
      have := disk_diff (k3 q).hr.gen (k3 q).isOpen k4 k5 k7 k8
      exact ⟨_, this.1, this.2⟩
    · obtain ⟨m1, m2⟩ := R.disk hp hu
      have hF : AEMeasurable (fun x => (cod u p q x, sectorField p x - D x)) (wpField p.r) := R.pair
      exact recorded_read hF (measurable_const (a := arc a))
  have h2 := odt_of H
  have h3 : ∀ᵐ x ∂(wpField p.r).restrict W.E, MapsTo (arc a) (halfDisk ρ) (points (B x)) →
      ∀ v ∈ Ioo 0 ρ, oddAcross v (hvalue (rsd p (W.Y x) - DD u p q D x) ∘ arc a) :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))).1 h2
  filter_upwards [(ae_restrict_iff' W.mE).1 h3, hB] with x k1 k2 k3 k4
  exact k1 k3 (by rw [k2]; exact k4)

end IGBlueprint.Lib.N40_4Fin
