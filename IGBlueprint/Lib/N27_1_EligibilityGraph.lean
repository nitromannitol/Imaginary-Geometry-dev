import IGBlueprint.Lib.N27_1_ReadFormulas
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_1_InputKernel
import IGBlueprint.Lib.N22_1RayMeas

/-! Node 27.1, piece 13e: eligibility of the receiver, read from its record, has an analytic
graph. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
open ReadFormulas
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}

/-- The stopped positions of the receiver, read from its record as the limit over the levels. -/
def recPos (z : ℂ) (r : Rc) (t : ℝ) : ℂ :=
  limUnder atTop (fun m => (N20_0.planeContinuous (r.1.2 m)).η t) + z

theorem measurable_etaCont :
    Measurable (Function.uncurry fun (t : ℝ) (e : PlaneRay) => (N20_0.planeContinuous e).η t) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (t : ℝ) (e : PlaneRay) => (N20_0.planeContinuous e).η t)
    (fun e => (N20_0.planeContinuous_cont e).1.2)
    (fun t => ((N24_5.measurable_rayη t).comp
      N20_0.measurable_planeContinuous).stronglyMeasurable)).measurable

theorem reads_recPos (z : ℂ) : Reads (fun (x : Rc × Noise) t => recPos z x.1 t) := by
  intro τ hτ
  have h (m : ℕ) : Measurable fun x : Rc × Noise =>
      (N20_0.planeContinuous (x.1.1.2 m)).η (τ x) :=
    measurable_etaCont.comp (hτ.prodMk ((measurable_pi_apply m).comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  unfold recPos
  exact (MeasureTheory.StronglyMeasurable.limUnder (l := atTop)
    (fun m => (h m).stronglyMeasurable)).measurable.add_const z

theorem IsoF_congr {P Q : ℝ → ℂ} {T s : ℝ} (h : ∀ t ≤ T, P t = Q t) (hs : s ≤ T) :
    IsoF P T s ↔ IsoF Q T s := by
  unfold IsoF
  refine forall_congr' fun k => exists_congr fun K => forall_congr' fun q => ?_
  rw [h s hs, h _ ((min_le_left _ _).trans (min_le_left _ _))]
  refine and_congr_right fun _ => imp_congr_right fun hk => ?_
  rw [h _ (max_le hk (min_le_left _ _))]

theorem StraightF_congr {f : Flattening} {P Q : ℝ → ℂ} {T s : ℝ} (h : ∀ t ≤ T, P t = Q t)
    (hs : s ≤ T) : StraightF f P T s ↔ StraightF f Q T s := by
  unfold StraightF
  rw [h s hs]
  refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun hk => ?_
  have hq : ∀ q : ℚ, |(q : ℝ) - s| < r k → P q = Q q := fun q hq =>
    h _ (by have := (abs_lt.1 hq).2; linarith)
  refine and_congr (forall_congr' fun q => imp_congr_right fun h1 => by rw [hq q h1]) ?_
  exact forall_congr' fun q => forall_congr' fun q' => imp_congr_right fun h1 =>
    imp_congr_right fun h2 => by rw [hq q h1, hq q' h2]

/-- The countable form of eligibility, read from the record with the chart `f`. -/
def eligF (d : Exp Ω) (f : Flattening) (p : Rc) : Prop :=
  p.2.2.1 < p.1.1 ∧ IsoF (recPos (d.z 0) p) p.1.1 p.2.2.1 ∧
  recPos (d.z 0) p p.2.2.1 ≠ d.z 0 ∧
  (∀ a b, d.z (p.2.2.2 a) = d.z (p.2.2.2 b) → a = b) ∧ (∀ m, p.2.2.2 m ≠ 0) ∧
  Tendsto (fun m => d.z (p.2.2.2 m)) atTop (𝓝 (recPos (d.z 0) p p.2.2.1)) ∧
  StraightF f (recPos (d.z 0) p) p.1.1 p.2.2.1 ∧
  ∃ N : ℕ, ∀ m, N ≤ m → d.e.sign * (f.F (d.z (p.2.2.2 m))).im < 0

theorem measurable_eligF (d : Exp Ω) {F : Noise → Flattening} (hf : flatFamily F) :
    Measurable fun x : Rc × Noise => eligF d (F x.2) x.1 := by
  have hF : ∀ g : Rc × Noise → ℂ, Measurable g →
      Measurable fun x : Rc × Noise => (F x.2).F (g x) := fun g hg =>
    hf.1.comp (measurable_snd.prodMk hg)
  have hP := reads_recPos (d.z 0)
  have hT : Measurable fun x : Rc × Noise => x.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hs : Measurable fun x : Rc × Noise => x.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hi (m : ℕ) : Measurable fun x : Rc × Noise => x.1.2.2.2 m :=
    (measurable_pi_apply m).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hz (m : ℕ) : Measurable fun x : Rc × Noise => d.z (x.1.2.2.2 m) :=
    (measurable_of_countable d.z).comp (hi m)
  unfold eligF
  refine (meas_lt hs hT).and ((meas_IsoF hP hT hs).and ?_)
  refine (meas_eqC (hP _ hs) measurable_const).not.and ?_
  refine (Measurable.forall fun a => Measurable.forall fun b =>
    (meas_eqC (hz a) (hz b)).imp measurable_const).and ?_
  refine (Measurable.forall fun m =>
    (measurableSet_setOfPred.1 ((hi m) (measurableSet_singleton 0))).not).and ?_
  refine (measurableSet_setOfPred.1
    (measurableSet_tendsto_fun (l := atTop) hz (hP _ hs))).and ?_
  refine (meas_StraightF (f := fun x : Rc × Noise => F x.2) hF hP hT hs).and ?_
  refine Measurable.exists fun N => Measurable.forall fun m => measurable_const.imp ?_
  exact meas_lt (measurable_const.mul (Complex.measurable_im.comp (hF _ (hz m)))) measurable_const

/-- The record reads the positions of the receiver on its whole past. -/
theorem recPos_rc {x : Ω} (h : Transfer.regular d.b.U (d.z 0) (d.γ x 0))
    (hl : Ray.live (around d.b.U (d.z 0)) (d.γ x 0) (d.T x)) {t : ℝ} (ht : t ≤ d.T x) :
    recPos (d.z 0) (d.rc x) t = (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).pos t := by
  obtain ⟨hE, hc, hr, -, hlog⟩ := h
  have ho := fun m => StageOrder hE hc hr m
  have hmono : StrictMono (Ray.endTime (around d.b.U (d.z 0)) (d.γ x 0)) :=
    strictMono_nat_of_lt_succ fun m => (ho m).1
  obtain ⟨M, hM⟩ := hl
  have hlive : Ray.live (around d.b.U (d.z 0)) (d.γ x 0) t := ⟨M, ht.trans hM⟩
  have hstage : ∀ m, M ≤ m → (N20_0.planeContinuous ((d.rc x).1.2 m)).η t =
      (Ray.atClock (around d.b.U (d.z 0)) (d.γ x 0) t).η t := by
    intro m hm
    have hcont : (d.rc x).1.2 m ∈ N20_0.planeCont :=
      history_mem_planeCont (around d.b.U (d.z 0)) (fun i => (hr i).1) (d.T x) m
    rw [planeContinuous_eq_of_mem hcont,
      (ReadLogStage ho (ht.trans (hM.trans (hmono.monotone hm)))).2]
    show (d.γ x 0 m).η (min (d.T x) t) = (d.γ x 0 m).η (min t t)
    rw [min_eq_right ht, min_self]
  have hlim : limUnder atTop (fun m => (N20_0.planeContinuous ((d.rc x).1.2 m)).η t) =
      (Ray.atClock (around d.b.U (d.z 0)) (d.γ x 0) t).η t :=
    (tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun m hm =>
      (hstage m hm).symm)).limUnder_eq
  have hexp := hlog.2.2.2.2.2.2 t hlive
  unfold recPos
  rw [hlim, ← hexp]
  show _ = Complex.exp (deck 0 (Ray.logPath (around d.b.U (d.z 0)) (d.γ x 0) t)) + d.z 0
  simp [deck]

-- 13e
theorem eligibilityGraph (hv : d.valid k) {F : Noise → Flattening} (hf : flatFamily F) :
    ∃ E : Rc → Prop, exhibits E ∧ ∀ᵐ x ∂d.P, E (d.rc x) ↔ d.eligible k x := by
  refine ⟨fun p => ∃ w, eligF d (F w) p,
    ⟨{x | eligF d (F x.2) x.1}, measurableSet_setOfPred.2 (measurable_eligF d hf),
      fun p => Iff.rfl⟩, ?_⟩
  have hγ : AEMeasurable (fun x => d.γ x 0) d.P := (hv.1.2.2.2.2.1 0).2.1
  obtain ⟨hE, hgood⟩ := raySupport hv 0
  filter_upwards [ae_of_ae_map hγ hgood, hv.2.1.2] with x hg hl
  have hreg : Transfer.regular d.b.U (d.z 0) (d.γ x 0) := regular_of_goodRay hE hg
  have hpos : ∀ t ≤ d.T x,
      recPos (d.z 0) (d.rc x) t = (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).pos t :=
    fun t ht => recPos_rc (k := k) hreg hl ht
  have hsees : Sees (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ) (d.z 0)
      (fun m => Ray.endTime (around d.b.U (d.z 0)) (d.γ x 0) m)
      (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).pos
      (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).arg :=
    ⟨fun _ => Iff.rfl, (ArcSample hreg.2.2.2.2 k d.θ).1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hTI : d.T x ∈ (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).I := hl
  constructor
  · rintro ⟨w, hsT, hiso, hpz, hinj, hnz, htend, hstr, N, hN⟩
    change d.s x < d.T x at hsT
    have hps := hpos _ hsT.le
    refine ⟨hsT, (iso_iff hsees hTI hsT).2 ((IsoF_congr hpos hsT.le).1 hiso), ?_, hinj, hnz, ?_⟩
    · exact fun he => hpz (hps.trans he)
    refine ⟨?_, F w, (straight_iff hsees (hf.2.2.1 w) hTI hsT).2
      ((StraightF_congr hpos hsT.le).1 hstr), eventually_atTop.2 ⟨N, hN⟩⟩
    rw [← hps]
    exact htend
  · rintro ⟨hsT, hiso, hpz, hinj, hnz, htend, f, hstr, hev⟩
    have hps := hpos _ hsT.le
    obtain ⟨w, hF, -⟩ := hf.2.2.2 f hstr.1
    have hstrw : (F w).straight (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ) (d.s x) :=
      ⟨hf.2.2.1 w, by rw [hF]; exact hstr.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨w, hsT, (IsoF_congr hpos hsT.le).2 ((iso_iff hsees hTI hsT).1 hiso), ?_, hinj, hnz,
      ?_, (StraightF_congr hpos hsT.le).2
        ((straight_iff hsees (hf.2.2.1 w) hTI hsT).1 hstrw), N, fun m hm => ?_⟩
    · exact fun he => hpz (hps.symm.trans he)
    · change Tendsto (fun m => d.z (d.i x m)) atTop (𝓝 (recPos (d.z 0) (d.rc x) (d.s x)))
      rw [hps]
      exact htend
    · rw [hF]
      exact hN m hm

end Versions
end Items

end IGBlueprint.Lib.N27_1.Q025
