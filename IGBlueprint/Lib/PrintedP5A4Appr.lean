import IGBlueprint.Lib.N30_4FinBanOwn
import IGBlueprint.Lib.PrintedP5A4Odd

/-!
# IG IV, Theorem 1.7: the banks of one ray through every half disc which approaches it

`own_proper` of node 30.4 gives the limit at the banks through conformal half discs which are continuous up to the
diameter. The cell charts of `BankOdd` are only known to approach the wall. The proof gives the limit through these too,
and is repeated here with this conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N30_2FinB1
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N30_4Fin LQGMetric
open IGBlueprint.Lib

/-- `OwnAt` with the half discs which approach the trace. -/
def OwnAppr (U : Window) (z : ℂ) (c : ℝ) (p : Seed) (e : PlaneRay) (T : ℝ) (M : Fld U) : Prop :=
  e.hasBanks p T ∧ ∀ (f : ℂ → ℂ) (R : ℝ), Appr (points U) ((· + z) '' e.trace T) f R → ∀ y ∈ Ioo (-R) R,
    Tendsto (fun w => hvalue M (f w) - (e.mean p T (f w - z) - c)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

/-- **A grounded field at the banks of its past**, through every half disc which approaches the past. -/
theorem ground_appr {V : Window} (hV : ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {e : PlaneRay}
    {s : ℝ} (hK : IsCompact (e.trace s)) (hKV : e.trace s ⊆ points V) {p : Seed} {N : Fld V}
    (hN : e.grounded p m s N) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ e.trace s) g ∧ Represents N (points V \ e.trace s) g ∧
      ∀ (f : ℂ → ℂ) (R : ℝ), Appr (points V) (e.trace s) f R → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => g (f w) - e.mean p s (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hKc := hK.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hK hKV
  obtain ⟨g, S, h1, h2, h3⟩ := N27_1Fin.exists_mean hKc hm hV hψ hN
  refine ⟨g, h1, h2, fun f R hf y hy => ?_⟩
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  let A : Window := ⟨points V \ e.trace s, V.isOpen.sdiff hKc⟩
  have hev : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ halfDisk R ∧ f w ∈ O :=
    Filter.Eventually.and (halfDisk_mem_nhdsWithin hy) (hf.near O hO hKO y hy)
  obtain ⟨η₀, hη₀, hη₀b⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨η₁, hη₁, hη₁b⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioo (a := -R) (b := R)).mem_nhds hy)
  have hη0 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hsub : ∀ w ∈ IGBlueprint.H ∩ ball (y : ℂ) (min η₀ η₁), w ∈ halfDisk R ∧ f w ∈ O := fun w hw =>
    hη₀b ((mem_ball.1 hw.2).trans_le (min_le_left _ _)) hw.1
  refine N27_1Fin.bank_point (A := A) hV (fun z hz => hz.1) S (W := (points V \ e.trace s) ∩ O)
    (d := fun z => g z - e.mean p s z) inter_subset_left
    (fun z hz => (h1 z hz.1).sub (hN.1.1 z hz.1.2)) (fun φ hφ => ?_) hη0
    (hf.diff.mono fun w hw => (hsub w hw).1) (hf.inj.mono fun w hw => (hsub w hw).1)
    (fun w hw => ⟨hf.maps (hsub w hw).1, (hsub w hw).2⟩) fun t ht L hL hLc => ?_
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
    exact hf.near _ hLc.isClosed.isOpen_compl (fun z hz h => (hL h).2 hz) t ht'

variable {n : ℕ} {p : Seed} {U W : Window} {m : ℂ → ℝ} {z : Fin n → ℂ} {k : ℕ} {o : Option ℝ} {i : Fin n}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {γ : Ω → Fin n → Ray} {θ : Fin n → ℝ}

/-- **One request in a proper window**, with its banks through every half disc which approaches the past. -/
theorem own_appr [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i) (hW : (0 : ℂ) ∈ points W)
    (hWk : points W ⊆ points (exhauster (around U (z i)) k)) (o : Option ℝ) :
    ∃ M : Ω → Fld U, SplitMean (.proper U m) P
        (readSigma P fun x => rcdAt (stp o W) (γ x i k)) h
        (fun x => Schedule.outside U z (γ x) (oneCut i o W k (γ x))) M ∧
      ∀ᵐ x ∂P, points (Schedule.outside U z (γ x) (oneCut i o W k (γ x))) =
          points U \ (· + z i) '' (γ x i k).trace (stp o W (γ x i k)) ∧
        HarmonicDist (M x) (points U \ (· + z i) '' (γ x i k).trace (stp o W (γ x i k))) ∧
        OwnAppr U (z i) (θ i * p.σ) p (γ x i k) (stp o W (γ x i k)) (M x) := by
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
  have pull := N27_3K1.green_pull (F := fun x : ExitPair V => rcdAt T x.1) h1.1 h1.2 hrec measurable_snd hNG
  have back := green_back (z := z i) (c := c) (h := h) (K := fun x => (γ x i k).trace (T (γ x i k)))
    (hpast.mono fun x a => a.1.closed) pull
  have hown : ∀ᵐ x ∂P, HarmonicDist (moveField U (-z i) (-c) (N (Φ x)))
        (points U \ (· + z i) '' (γ x i k).trace (T (γ x i k))) ∧
      OwnAppr U (z i) c p (γ x i k) (T (γ x i k)) (moveField U (-z i) (-c) (N (Φ x))) := by
    filter_upwards [hpast, push hN] with x a b
    have hKc : IsCompact ((γ x i k).trace (T (γ x i k))) := (N24_3Fin.hull_trace a.1.geo le_rfl).comp
    obtain ⟨g, g1, g2, g3⟩ := ground_appr hE.data.1.2 hE.data.2.2.2.2 hKc a.1.sub_V b
    refine ⟨harmonic_back ⟨g, g1, g2⟩, b.1, fun f R hf y hy => ?_⟩
    have hf' : Appr (points V) ((γ x i k).trace (T (γ x i k))) (fun w => f w - z i) R := by
      refine ⟨hf.diff.sub_const _, fun _ ha _ hb h => hf.inj ha hb (sub_left_injective h), fun w hw => ?_,
        fun V' hV' hKV' y hy => ?_⟩
      · obtain ⟨h2, h3⟩ := hf.maps hw
        exact ⟨by rw [N25_1Fin.mem_around, sub_add_cancel]; exact h2, fun h => h3 ⟨_, h, sub_add_cancel _ _⟩⟩
      · refine hf.near ((fun w => w - z i) ⁻¹' V') (hV'.preimage (continuous_id.sub continuous_const)) ?_ y hy
        rintro _ ⟨w, hw, rfl⟩
        simpa using hKV' hw
    refine (g3 _ R hf' y hy).congr' ?_
    filter_upwards [halfDisk_mem_nhdsWithin hy] with w hw
    rw [hvalue_back a.1.closed g1 g2 (hf.maps hw)]
    ring
  refine ⟨fun x => moveField U (-z i) (-c) (N (Φ x)), ?_, hA.and hown⟩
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

end IGBlueprint.PrintedP5
