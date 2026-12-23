import IGBlueprint.Lib.N72_7FinCrtCht
import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N72_5FinSec
import IGBlueprint.Lib.N72_7FinGeo

/-!
# Node 72.7, `CriticalStep` from `CornerStep`

`corner_visit`: a corner whose field passes the moved tests gives the passage. The walk is that of `edge_walk`; near the corner it runs in the domain of the chart, and there the
secants are compared (`cal_core`). `criticalStep_of : CornerStep → CriticalStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_5Fin (SecantLift)
open QuantumZipper (Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B R : Curve} {t t₀ h r v₀ w : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

/-- A chord is finite before its end. -/
theorem chord_fin {C : Curve} (hs : C.Simple) (hh : halfChord C) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : C.run v ≠ pole := fun e =>
  hv.2.ne (hs ⟨hv.1, hv.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hh.2.1.symm))

theorem chord_up {C : Curve} (hs : C.Simple) (hh : halfChord C) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : value (C.run v) ∈ Hbar := by
  have h1 : C.run v ∈ closure half := hh.2.2 ⟨v, ⟨hv.1, hv.2.le⟩, rfl⟩
  rw [← N17_2Chart.pt_value (chord_fin hs hh hv)] at h1
  exact N27_4Fin.closure_half_im' h1

/-- **The secants of the walk on the wall and of the bank.** -/
theorem corner_secants (hC : Corner p S x B t t₀ Φ U a h G) (hBs : B.Simple) (hBh : halfChord B) (hRs : R.Simple) (hRh : halfChord R)
    (h0 : 0 < v₀) (hvw : v₀ ≤ w) (hw : w < 1) (ht : 0 < t) (htr : t < r) (hr : r < 1) (hv₀ : R.run v₀ = realPt (-1)) (hpast : ∀ y ∈ Icc (-1 : ℝ) 0, ∃ v ∈ Icc 0 v₀, R.run v = realPt y)
    (e : (R.part v₀ w).map (Φ ∘ tr1) = B.part t r) :
    N72_5Fin.Calibrated (Φ ∘ tr1) (fun z => a (z + 1)) B R (Ioo t r) (Ioo v₀ w) := by
  have hF := corner_flat hC
  have htrc : (R.part v₀ w).trace ⊆ closure half := by
    rw [N15_1.trace_part R h0.le hvw hw.le]
    rintro _ ⟨v, hv, rfl⟩; exact hRh.2.2 ⟨v, ⟨h0.le.trans hv.1, hv.2.trans hw.le⟩, rfl⟩
  obtain ⟨hlt, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock hRs hBs h0.le hvw hw.le ht.le htr hr.le ((hC.cont.comp tr1_cont.continuousOn tr1_cl).mono htrc) e
  have mI : ∀ v ∈ Icc v₀ w, v ∈ Ico (0 : ℝ) 1 := fun v hv => ⟨h0.le.trans hv.1, hv.2.trans_lt hw⟩
  have mR : ∀ v ∈ Icc v₀ w, R.run v ∈ closure half := fun v hv => hRh.2.2 ⟨v, ⟨(mI v hv).1, (mI v hv).2.le⟩, rfl⟩
  have m0 : v₀ ∈ Icc v₀ w := ⟨le_rfl, hvw⟩
  have m1 : w ∈ Icc v₀ w := ⟨hvw, le_rfl⟩
  have κm : ∀ v ∈ Icc v₀ w, κ v ∈ Icc t r := fun v hv => ⟨by rw [← k3]; exact k2 m0 hv hv.1, by rw [← k4]; exact k2 hv m1 hv.2⟩
  have κI : ∀ v ∈ Icc v₀ w, κ v ∈ Ioo (0 : ℝ) 1 := fun v hv => ⟨ht.trans_le (κm v hv).1, (κm v hv).2.trans_lt hr⟩
  have κs : StrictMonoOn κ (Icc v₀ w) := fun u hu v hv huv => by
    refine (k2 hu hv huv.le).lt_of_ne fun e1 => huv.ne ?_
    have e2 : Φ (tr1 (R.run u)) = Φ (tr1 (R.run v)) := by
      have h1 := k5 u hu; have h2 := k5 v hv
      rw [e1] at h1; exact h1.symm.trans h2
    have e3 := hC.inj (tr1_cl (mR u hu)) (tr1_cl (mR v hv)) e2
    have e4 : R.run u = R.run v := N5_2L.translate_injective _ e3
    exact hRs ⟨(mI u hu).1, (mI u hu).2.le⟩ ⟨(mI v hv).1, (mI v hv).2.le⟩ e4
  set X : ℝ → ℂ := fun v => value (R.run v) + 1 with hX
  have eR : ∀ v ∈ Icc v₀ w, R.run v = pt (value (R.run v)) := fun v hv => (N17_2Chart.pt_value (chord_fin hRs hRh (mI v hv))).symm
  have eT : ∀ v ∈ Icc v₀ w, tr1 (R.run v) = pt (X v) := fun v hv => by conv_lhs => rw [eR v hv, tr1_pt]
  have Xu : ∀ v ∈ Icc v₀ w, X v ∈ Hbar := fun v hv => by
    have := chord_up hRs hRh (mI v hv)
    show 0 ≤ (value (R.run v) + 1).im
    rw [Complex.add_im, Complex.one_im, add_zero]; exact this
  have X0 : X v₀ = 0 := by
    show value (R.run v₀) + 1 = 0
    rw [hv₀]; show (((-1 : ℝ)) : ℂ) + 1 = 0; push_cast; ring
  have Xc : ContinuousOn X (Icc v₀ w) := fun v hv =>
    ((WindSwap.continuousAt_value (chord_fin hRs hRh (mI v hv))).comp (N17_2Window.continuous_run R).continuousAt).continuousWithinAt.add continuousWithinAt_const
  have Xi : InjOn X (Icc v₀ w) := fun u hu v hv e1 => by
    have e2 : value (R.run u) = value (R.run v) := add_right_cancel (show value (R.run u) + 1 = value (R.run v) + 1 from e1)
    exact hRs ⟨(mI u hu).1, (mI u hu).2.le⟩ ⟨(mI v hv).1, (mI v hv).2.le⟩ (by rw [eR u hu, eR v hv, e2])
  have eB : ∀ v ∈ Icc v₀ w, value (B.run (κ v)) = localCoord Φ (X v) := fun v hv => by
    rw [k5 v hv]; show value (Φ (tr1 (R.run v))) = value (Φ (pt (X v))); rw [eT v hv]
  -- a shorter piece
  obtain ⟨w', hw', hsm⟩ : ∃ w' ∈ Ioc v₀ w, ∀ v ∈ Icc v₀ w', ‖X v‖ < 1 := by
    have h1 : ∀ᶠ v in 𝓝[Icc v₀ w] v₀, ‖X v‖ < 1 := ((Xc v₀ m0).norm.tendsto).eventually (Iio_mem_nhds (by rw [X0, norm_zero]; exact one_pos))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have a1 := min_le_left (δ / 2) (w - v₀); have a2 := min_le_right (δ / 2) (w - v₀)
    have a3 : 0 < min (δ / 2) (w - v₀) := lt_min (half_pos hδ) (by linarith)
    refine ⟨v₀ + min (δ / 2) (w - v₀), ⟨by linarith, by linarith⟩, fun v hv => h2 ⟨?_, hv.1, by linarith [hv.2]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]
  have sub : Icc v₀ w' ⊆ Icc v₀ w := Icc_subset_Icc le_rfl hw'.2
  have neg : ∀ v ∈ Ioo v₀ w', (X v).im = 0 → (X v).re < 0 := fun v hv hi => by
    by_contra hn
    have hvI := sub (Ioo_subset_Icc_self hv)
    have h1 : (X v).re < 1 := (Complex.re_le_norm _).trans_lt (hsm v (Ioo_subset_Icc_self hv))
    obtain ⟨u, hu, e1⟩ := hpast ((X v).re - 1) ⟨by linarith [not_lt.1 hn], by linarith⟩
    have e2 : R.run v = realPt ((X v).re - 1) := by
      rw [eR v hvI]
      show pt _ = pt _
      congr 1
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]; show _ = (value (R.run v) + 1).re - 1; rw [Complex.add_re, Complex.one_re]; ring
      · rw [Complex.ofReal_im, ← hi]; show _ = (value (R.run v) + 1).im; rw [Complex.add_im, Complex.one_im, add_zero]
    have e3 := hRs ⟨hu.1, hu.2.trans (h0.le.trans hvI.1 |>.trans hvI.2 |> fun _ => (hvw.trans hw.le))⟩ ⟨(mI v hvI).1, (mI v hvI).2.le⟩ (e1.trans e2.symm)
    linarith [hu.2, hv.1]
  -- the secants
  obtain ⟨α, hα, -⟩ := N72_5Fin.chord_sec hBs hBh
  obtain ⟨β, hβ, -⟩ := N72_5Fin.chord_sec hRs hRh
  have dR : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w' → ((o, o') : ℝ × ℝ) ∈ secantDomain (Ico (0 : ℝ) 1) := fun o o' h1 h2 h3 =>
    ⟨mI o (sub ⟨h1, h2.le.trans h3⟩), mI o' (sub ⟨h1.trans h2.le, h3⟩), h2⟩
  have dB : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w' → ((κ o, κ o') : ℝ × ℝ) ∈ secantDomain (Ico (0 : ℝ) 1) := fun o o' h1 h2 h3 =>
    ⟨Ioo_subset_Ico_self (κI o (sub ⟨h1, h2.le.trans h3⟩)), Ioo_subset_Ico_self (κI o' (sub ⟨h1.trans h2.le, h3⟩)), κs (sub ⟨h1, h2.le.trans h3⟩) (sub ⟨h1.trans h2.le, h3⟩) h2⟩
  have real0 : ∀ o ∈ Icc v₀ w', (X o).im = 0 → o < w' → (X o).re ≤ 0 := fun o ho hi hlt => by
    rcases ho.1.eq_or_lt with e1 | e1
    · rw [← e1, X0]; exact le_rfl
    · exact (neg o ⟨e1, hlt⟩ hi).le
  obtain ⟨v, hv, hcal⟩ := cal_core hF hw'.1 (Xc.mono sub) (Xi.mono sub) X0 (fun v hv => Xu v (sub hv)) neg (A := fun o o' => α (κ o) (κ o')) (β := β)
    (hβ.1.1.mono fun q hq => dR q.1 q.2 hq.1 hq.2.1 hq.2.2)
    (hα.1.1.comp (f := fun q : ℝ × ℝ => (κ q.1, κ q.2)) (((k1.mono sub).comp continuousOn_fst fun q hq => ⟨hq.1, hq.2.1.le.trans hq.2.2⟩).prodMk
      ((k1.mono sub).comp continuousOn_snd fun q hq => ⟨hq.1.trans hq.2.1.le, hq.2.2⟩)) fun q hq => dB q.1 q.2 hq.1 hq.2.1 hq.2.2)
    (fun o o' h1 h2 h3 => by
      have := hβ.1.2 _ (dR o o' h1 h2 h3)
      show ArgOf _ (value (R.run o') + 1 - (value (R.run o) + 1))
      rw [add_sub_add_right_eq_sub]; exact this)
    (fun o o' h1 h2 h3 => by
      have := hα.1.2 _ (dB o o' h1 h2 h3)
      rw [← eB o (sub ⟨h1, h2.le.trans h3⟩), ← eB o' (sub ⟨h1.trans h2.le, h3⟩)]; exact this)
    (fun o o' h1 h2 h3 hi => by
      have ho := mI o (sub ⟨h1, h2.le.trans h3⟩)
      refine real_sec hRs hRh hβ ⟨h0.trans_le h1, ho.2⟩ ?_ o' ⟨h2, (mI o' (sub ⟨h1.trans h2.le, h3⟩)).2⟩
      rw [← hi]; show _ = (value (R.run o) + 1).im; rw [Complex.add_im, Complex.one_im, add_zero])
    (fun o o' h1 h2 h3 hi => by
      have hoI : o ∈ Icc v₀ w' := ⟨h1, h2.le.trans h3⟩
      refine real_sec hBs hBh hα (κI o (sub hoI)) ?_ (κ o') ⟨(dB o o' h1 h2 h3).2.2, (dB o o' h1 h2 h3).2.1.2⟩
      rw [eB o (sub hoI), show X o = (((X o).re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hi])]
      exact hF.real _ (real0 o hoI hi (h2.trans_le h3)))
  have hvI : v ∈ Ioo v₀ w := ⟨hv.1, hv.2.trans_le hw'.2⟩
  have hvI' := Ioo_subset_Icc_self hvI
  have hκv : κ v ∈ Ioo t r := ⟨by rw [← k3]; exact κs m0 hvI' hvI.1, by rw [← k4]; exact κs hvI' m1 hvI.2⟩
  refine ⟨α, β, hα, hβ, κ v, hκv, v, hvI, (k5 v hvI').symm, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hsub, hcal⟩ := hcal ε hε
  have a1 := min_le_left δ (min (κ v - t) (r - κ v))
  have a2 := (min_le_right δ (min (κ v - t) (r - κ v))).trans (min_le_left _ _)
  have a3 := (min_le_right δ (min (κ v - t) (r - κ v))).trans (min_le_right _ _)
  refine ⟨min δ (min (κ v - t) (r - κ v)), lt_min hδ (lt_min (by linarith [hκv.1]) (by linarith [hκv.2])), fun s hs s' hs' o ho o' ho' e1 e2 z hz hzv => ?_⟩
  have ho1 : o ∈ Ioo (v - δ) (v + δ) := ⟨by linarith [ho.1], by linarith [ho.2]⟩
  have ho2 : o' ∈ Ioo o (v + δ) := ⟨ho'.1, by linarith [ho'.2]⟩
  have hoI := sub (Ioo_subset_Icc_self (hsub ho1))
  have hoI' := sub (Ioo_subset_Icc_self (hsub ⟨ho1.1.trans ho2.1, ho2.2⟩))
  have s1 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have s2 : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hs'.1], by linarith [hs'.2]⟩
  have q1 : s = κ o := hBs s1 (Ioo_subset_Icc_self (κI o hoI)) (e1.symm.trans (k5 o hoI).symm)
  have q2 : s' = κ o' := hBs s2 (Ioo_subset_Icc_self (κI o' hoI')) (e2.symm.trans (k5 o' hoI').symm)
  rw [q1, q2]
  refine hcal o ho1 o' ho2 (z + 1) (up_one hz) ?_
  show ‖z + 1 - (value (R.run v) + 1)‖ < δ
  rw [add_sub_add_right_eq_sub]; linarith

end IGBlueprint.Lib.N72_7Fin
