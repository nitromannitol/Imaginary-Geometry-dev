import IGBlueprint.Lib.N30_4FinBanCh
import IGBlueprint.Lib.N30_2FinB1All

/-!
# Node 30.4, banks: the mean given one request, near its bank, in a proper window

`own_proper`: the field given one stopped ray has a mean which, read through any conformal map of a half disc with its
diameter on the stopped ray, minus the individual mean of the ray tends to zero at the diameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N30_2FinB1
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N28_2Fin LQGMetric

/-- What is asked of the mean `M` of the field given the ray `e` around `z`, stopped at `T`. -/
def OwnAt (U : Window) (z : ℂ) (c : ℝ) (p : Seed) (e : PlaneRay) (T : ℝ) (M : Fld U) : Prop :=
  e.hasBanks p T ∧ ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ e.trace T) →
    MapsTo f (halfDisk R) (points U \ (· + z) '' e.trace T) → ∀ y ∈ Ioo (-R) R,
      Tendsto (fun w => hvalue M (f w) - (e.mean p T (f w - z) - c)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

theorem Chart.sub_const {f : ℂ → ℂ} {R : ℝ} (hf : Chart f R) (z : ℂ) : Chart (fun w => f w - z) R :=
  ⟨hf.pos, hf.cont.sub continuousOn_const, fun _ ha _ hb h => hf.inj ha hb (sub_left_injective h),
    hf.diff.sub (differentiableOn_const _)⟩

/-- **A grounded field at the banks of its past.** -/
theorem ground_bank {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {e : PlaneRay}
    {s : ℝ} (hK : IsCompact (e.trace s)) (hKV : e.trace s ⊆ points V) {p : Seed} {N : Fld V}
    (hN : e.grounded p m s N) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ e.trace s) g ∧ Represents N (points V \ e.trace s) g ∧
      ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ e.trace s) →
        MapsTo f (halfDisk R) (points V \ e.trace s) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => g (f w) - e.mean p s (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hKc := hK.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hK hKV
  obtain ⟨g, S, h1, h2, h3⟩ := N27_1Fin.exists_mean hKc hm hV hψ hN
  refine ⟨g, h1, h2, fun f R hf hr hT y hy => ?_⟩
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  let A : Window := ⟨points V \ e.trace s, V.isOpen.sdiff hKc⟩
  have hev : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ halfDisk R ∧ f w ∈ O :=
    Filter.Eventually.and (halfDisk_mem_nhdsWithin hy) ((hf.tendsto hy).eventually (hO.mem_nhds (hKO (hr y hy))))
  obtain ⟨η₀, hη₀, hη₀b⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨η₁, hη₁, hη₁b⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioo (a := -R) (b := R)).mem_nhds hy)
  have hη0 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hsub : ∀ w ∈ IGBlueprint.H ∩ ball (y : ℂ) (min η₀ η₁), w ∈ halfDisk R ∧ f w ∈ O := fun w hw =>
    hη₀b ((mem_ball.1 hw.2).trans_le (min_le_left _ _)) hw.1
  refine N27_1Fin.bank_point (A := A) hV (fun z hz => hz.1) S (W := (points V \ e.trace s) ∩ O)
    (d := fun z => g z - e.mean p s z) inter_subset_left
    (fun z hz => (h1 z hz.1).sub (hN.1.1 z hz.1.2)) (fun φ hφ => ?_) hη0
    (hf.diff.mono fun w hw => (hsub w hw).1) (hf.inj.mono fun w hw => subset_closure (hsub w hw).1)
    (fun w hw => ⟨hT (hsub w hw).1, (hsub w hw).2⟩) fun t ht L hL hLc => ?_
  · refine Eq.trans ?_ (h3 φ (hφ.trans inter_subset_left))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (g z - e.mean p s z) * φ z = (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [hO1 (hφ hz).2]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  · have ht' : t ∈ Ioo (-R) R := hη₁b (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right η₀ η₁
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact (hf.tendsto ht').eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 (hr t ht'))

/-- The value of a field moved back. -/
theorem hvalue_back {U : Window} {z : ℂ} {c : ℝ} {K : Set ℂ} (hK : IsClosed K) {N : Fld (around U z)} {g : ℂ → ℝ}
    (g1 : Harmonic (points (around U z) \ K) g) (g2 : Represents N (points (around U z) \ K) g) {w : ℂ}
    (hw : w ∈ points U \ (· + z) '' K) : hvalue (moveField U (-z) (-c) N) w = g (w - z) - c := by
  have hmv : ∀ w : ℂ, w ∈ points U \ (· + z) '' K ↔ w - z ∈ points (around U z) \ K := by
    intro w
    have e1 : w - z ∈ points (around U z) ↔ w ∈ points U := by rw [N25_1Fin.mem_around, sub_add_cancel]
    have e2 : w ∈ (· + z) '' K ↔ w - z ∈ K :=
      ⟨fun ⟨a, ha, e⟩ => by rw [← e]; simpa using ha, fun h => ⟨_, h, sub_add_cancel w z⟩⟩
    rw [Set.mem_sdiff, Set.mem_sdiff, e1, e2]
  have hKo : IsOpen (points U \ (· + z) '' K) := U.isOpen.sdiff ((Homeomorph.addRight z).isClosedMap _ hK)
  refine N26_2.hvalue_eq hKo sdiff_subset (g := fun w => g (w - z) - c) (fun w hw => ?_) (fun φ hφ => ?_) hw
  · have h3 : InnerProductSpace.HarmonicAt (fun w => g (w + -z)) w :=
      N30_2Around.harmonicAt_comp_add_const (by rw [← sub_eq_add_neg]; exact g1 _ ((hmv w).1 hw))
    simp only [← sub_eq_add_neg] at h3
    exact h3.sub (InnerProductSpace.harmonicAt_const _)
  · rw [back_apply]
    have hs' : tsupport (bk (-z) maps_around φ : Test (around U z)) ⊆ points (around U z) \ K := by
      have e : ((bk (-z) maps_around φ : Test (around U z)) : ℂ → ℝ) = fun w => φ (w + z) := by
        funext w; rw [bk_apply, sub_neg_eq_add]
      rw [e, N25_1Fin.tsupport_mv]
      intro w hw
      have := (hmv _).1 (hφ hw)
      simpa using this
    rw [g2 _ hs']
    have i1 := N27_1Fin.integrable_harm (fun w hw => (g1 w hw).1.continuousAt.continuousWithinAt)
      (bk (-z) maps_around φ) hs'
    have e0 : ∀ w, g (w - z) * bk (-z) (maps_around (U := U) (z := z)) φ (w - z) = g (w - z) * φ w :=
      fun w => by rw [bk_apply]; congr 2; ring
    have e1 : ∫ w, g w * bk (-z) (maps_around (U := U) (z := z)) φ w = ∫ w, g (w - z) * φ w := by
      rw [← integral_sub_right_eq_self (fun w => g w * bk (-z) (maps_around (U := U) (z := z)) φ w) z]
      exact integral_congr_ae (ae_of_all _ e0)
    have i2 : Integrable fun w => g (w - z) * φ w :=
      (i1.comp_sub_right z).congr (ae_of_all _ e0)
    have i3 : Integrable fun w => c * φ w :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    rw [e1, show mass φ = ∫ w, φ w from rfl]
    simp only [sub_mul]
    rw [integral_sub i2 i3, integral_const_mul]
    ring

variable {n : ℕ} {p : Seed} {U W : Window} {m : ℂ → ℝ} {z : Fin n → ℂ} {k : ℕ} {o : Option ℝ} {i : Fin n}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {γ : Ω → Fin n → Ray} {θ : Fin n → ℝ}

/-- **One request in a proper window, with its banks.** -/
theorem own_proper [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i) (hW : (0 : ℂ) ∈ points W)
    (hWk : points W ⊆ points (exhauster (around U (z i)) k)) (o : Option ℝ) :
    ∃ M : Ω → Fld U, SplitMean (.proper U m) P
        (readSigma P fun x => Schedule.record U z (γ x) (oneCut i o W k (γ x)) .all) h
        (fun x => Schedule.outside U z (γ x) (oneCut i o W k (γ x))) M ∧
      ∀ᵐ x ∂P, points (Schedule.outside U z (γ x) (oneCut i o W k (γ x))) =
          points U \ (· + z i) '' (γ x i k).trace (stp o W (γ x i k)) ∧
        OwnAt U (z i) (θ i * p.σ) p (γ x i k) (stp o W (γ x i k)) (M x) := by
  have H := cut_of hp hD hs hW hWk o
  obtain ⟨hR, hpast⟩ := ray_past hp hD hs hW hWk o
  have hE := laws hp hD hs.1 (θ i * p.σ)
  have h1 := stage_law hp hD hs k
  set V := around U (z i) with hVd
  set V₀ := exhauster V k with hV₀
  set T := stp o W with hTd
  set c := θ i * p.σ with hc
  set m' : ℂ → ℝ := fun w => m (w + z i) + c with hm'
  set J := exitJoint p m' V₀ V
  set Φ : Ω → ExitPair V := fun x => (γ x i k, moveField V (z i) c (h x)) with hΦ
  have hV : exitWindow V₀ V := (hE.ex.1 k).1
  have hJ : ExitPrescription p m' V₀ J := hE.pres _ hV
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hst : exitStop V₀ J T := stp_stop hJ hW hWk o
  obtain ⟨N, hN, hNG⟩ := hJ.2.2 T hst
  have hrec : AEMeasurable (fun x : ExitPair V => rcdAt T x.1) J :=
    N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) hst.1.1
  have push : ∀ {q : ExitPair V → Prop}, (∀ᵐ x ∂J, q x) → ∀ᵐ x ∂P, q (Φ x) := fun {q} hq => by
    rw [← h1.2] at hq
    exact ae_of_ae_map h1.1 hq
  have hhul : ∀ x, hul (z i) (rcdAt T (γ x i k)) = (· + z i) '' (γ x i k).trace (T (γ x i k)) :=
    fun x => hul_rcd (z i) T (γ x i k)
  have hA : ∀ᵐ x ∂P, points (Schedule.outside U z (γ x) (oneCut i o W k (γ x))) =
      points U \ (· + z i) '' (γ x i k).trace (T (γ x i k)) := by
    filter_upwards [H.rg, H.le, hpast] with x a b c
    rw [← hhul]
    exact outside_eq a b c.1
  have hAo : ∀ᵐ x ∂P, oneR U (z i) (rcdAt T (γ x i k)) = Schedule.outside U z (γ x) (oneCut i o W k (γ x)) := by
    filter_upwards [hA, hpast] with x a b
    refine SetLike.coe_injective ?_
    show points (oneR U (z i) _) = points (Schedule.outside U z (γ x) (oneCut i o W k (γ x)))
    rw [a, oneR_eq b.1, hhul]
  have hσ : readSigma P (fun x => Schedule.record U z (γ x) (oneCut i o W k (γ x)) .all) =
      readSigma P fun x => rcdAt T (γ x i k) := sigma_eq hD.2.2.1 H
  have pull := N27_3K1.green_pull (F := fun x : ExitPair V => rcdAt T x.1) h1.1 h1.2 hrec measurable_snd hNG
  have back := green_back (z := z i) (c := c) (h := h) (K := fun x => (γ x i k).trace (T (γ x i k)))
    (hpast.mono fun x a => a.1.closed) pull
  have hown : ∀ᵐ x ∂P, HarmonicDist (moveField U (-z i) (-c) (N (Φ x)))
        (points U \ (· + z i) '' (γ x i k).trace (T (γ x i k))) ∧
      OwnAt U (z i) c p (γ x i k) (T (γ x i k)) (moveField U (-z i) (-c) (N (Φ x))) := by
    filter_upwards [hpast, push hN] with x a b
    have hKc : IsCompact ((γ x i k).trace (T (γ x i k))) := (N24_3Fin.hull_trace a.1.geo le_rfl).comp
    obtain ⟨g, g1, g2, g3⟩ := ground_bank hE.data.1.2 hE.data.2.2.2.2 hKc a.1.sub_V b
    refine ⟨harmonic_back ⟨g, g1, g2⟩, b.1, fun f R hf hr hT y hy => ?_⟩
    have hT' : ∀ w ∈ halfDisk R, f w - z i ∈ points V \ (γ x i k).trace (T (γ x i k)) := fun w hw => by
      obtain ⟨h2, h3⟩ := hT hw
      exact ⟨by rw [N25_1Fin.mem_around, sub_add_cancel]; exact h2, fun h => h3 ⟨_, h, sub_add_cancel _ _⟩⟩
    refine (g3 _ R (hf.sub_const (z i)) hr hT' y hy).congr' ?_
    filter_upwards [halfDisk_mem_nhdsWithin hy] with w hw
    rw [hvalue_back a.1.closed g1 g2 (hT hw)]
    ring
  refine ⟨fun x => moveField U (-z i) (-c) (N (Φ x)), ?_, hA.and (hown.mono fun x a => a.2)⟩
  rw [hσ]
  refine split_of_green (N21_3.readSigma_le _ _) hh ?_ ?_ ?_
  · have hm : Measurable (oneR U (z i)) :=
      (meas_restR U fun _ => z i).comp (measurable_pi_iff.2 fun _ => measurable_id)
    refine ⟨(hm.comp_aemeasurable hR).congr hAo, fun B hB => ?_⟩
    refine ⟨(fun x => oneR U (z i) (hR.mk _ x)) ⁻¹' B,
      (hm.comp (N30_2Ker.measurable_mk_readSigma hR)) hB, ?_⟩
    filter_upwards [hR.ae_eq_mk, hAo] with x hx hx'
    rw [mem_preimage, mem_preimage, ← hx, hx']
  · filter_upwards [hA, hown] with x a b
    rw [a]; exact b.1
  · exact N26_1Fin.greenGiven_congr back (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)

end IGBlueprint.Lib.N30_4Fin
