import IGBlueprint.Lib.N27_5FinTrans
import IGBlueprint.Lib.N43_1FinBase

/-!
# Node 27.5: the chord without forces, in one cap

`bare_capK`: almost surely every stretch of the chord without forces which stays in a cap is represented, with
positive conditional probability given the field, by any dense list of seeds and any basis of windows. The
proof reads the chord as the tail of a stopped flow line, uses the short helpers there, and returns to the
half-plane. It is the argument of `N43_1Fin.bare_cap`, without determination by the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_1Fin (kcap inest phys)
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N43_1Fin (RepF New Pair Basis kcap_mid receive_core exists_fibre exists_tip bare_facts
  sc_convex conf_of field_chart tmG_flow exit_around ratW ratW_basis imW exists_enum_dense pullW ex_coe ex_partOf
  run_ex)

variable {k : ℝ} {U V : Window} {z : ℂ} {e : PlaneRay} {τ : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {q : ℕ → ℂ} {ι : Type} {wd : ι → Window × Window}

/-- **Stretches of the chord are represented in the physical domain.** -/
theorem receiveK (X : TipX e τ (.flow k 0 0) V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D) (hVU : V ≤ around U z)
    {x : ExitPair (around U z)} (hx : x.1.absolute τ = e.absolute τ) (hA : Adm (.flow k 0 0) V x.1)
    (hτ : τ < x.1.exitTime V) {w : Curve × HField} (hM : Matched e τ (.flow k 0 0) o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w)
    (hs : w.1.Simple) (h0 : w.1.start = pt 0) (hcl : w.1.trace ⊆ closure half) (h1 : w.1.finish = pole)
    (hR : RecvK k U z q wd V x) :
    ∃ h : Fld U, x.2 = moveField (around U z) z 0 h ∧
      ∀ t t', 0 < t → t < t' → t' ≤ 1 → (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D / 4)) →
        ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ points (mid a D) → w.1.run t ∈ pt '' O →
          (w.1.part t t').trace ⊆ pt '' D' →
          HitsK (.flow k 0 0) 0 q wd h ((fun u => phys (e.trace τ) o (G u) + z) '' (O ∩ points (mid a D)))
            ((fun u => phys (e.trace τ) o (G u) + z) '' D')
            ((w.1.part t t').map (atInfinity fun u => phys (e.trace τ) o (G u) + z)) := by
  obtain ⟨h, hh, hR⟩ := hR
  refine ⟨h, hh, fun t t' ht htt ht1 hin O D' hO hD' hDm hrO htr => ?_⟩
  obtain ⟨r, v, hrv, hvT, hnew, hr, hfw, heq⟩ := receive_core (z := z) X hx hA hτ hM hs h0 hcl h1 ht htt ht1 hin
  set c := w.1 with hc
  have hmidH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => mid_up hu
  set Φz : ℂ → ℂ := fun u => phys (e.trace τ) o (G u) + z with hΦz
  have hΦd : DifferentiableOn ℂ Φz (points (mid a D)) := (X.C.phys_diff.mono hmidH).add_const z
  have hΦi : InjOn Φz (points (mid a D)) := fun u hu v hv h2 =>
    X.C.phys_inj (hmidH u hu) (hmidH v hv) (add_right_cancel h2)
  have hop : ∀ S ⊆ points (mid a D), IsOpen S → IsOpen (Φz '' S) := fun S hS hSo =>
    SmallGammaGeodesics.CC.isOpen_image_conf hSo (hΦd.mono hS) (hΦi.mono hS)
  have hcap := kcap_mid (a := a) (D := D) X.hD
  have hcv : ∀ s ∈ Ioc 0 t', value (c.run s) ∈ kcap a (D / 4) ∧ c.run s = pt (value (c.run s)) := fun s hs' => by
    obtain ⟨y, hy, h2⟩ := hin s hs'
    rw [← h2]; exact ⟨hy, rfl⟩
  rw [heq]
  refine hR r v hrv hvT hnew (Φz '' (O ∩ points (mid a D))) (Φz '' D')
    (hop _ inter_subset_right (hO.inter (mid a D).isOpen)) (hop _ hDm hD') ?_ ?_ ?_
  · refine ⟨value (c.run t), ⟨?_, hcap (hcv t ⟨ht, htt.le⟩).1⟩, by show _ + z = x.1.η r + z; rw [hr]⟩
    obtain ⟨y', hy', h7⟩ := hrO
    rw [← h7]; exact hy'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', h4⟩ := hfw y hy
    refine ⟨value (c.run y'), ?_, by show _ + z = x.1.η y + z; rw [h4]⟩
    have h5 : c.run y' ∈ (c.part t t').trace := by
      have hd : 0 < t' - t := sub_pos.2 htt
      have hu : (y' - t) / (t' - t) ∈ unitInterval := ⟨div_nonneg (by linarith [hy'.1]) hd.le,
        (div_le_one hd).2 (by linarith [hy'.2])⟩
      rw [part_eq_partOf, N19_2.trace_ofRaw]
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [← ex_coe, ex_partOf _ hu, run_ex]
      congr 1
      show t + (t' - t) * ((y' - t) / (t' - t)) = y'
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    obtain ⟨y2, hy2, h6⟩ := htr h5
    rw [← h6]; exact hy2
  · rintro _ ⟨u, hu, rfl⟩
    exact N25_1Fin.mem_around.1 (X.mapsV hVU (hDm hu))

/-- **The chord without forces in one cap.** -/
theorem bare_capK {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hM : ClMove k)
    {a D : ℝ} (ha : 0 < a) (hD : 0 < D) {q₀ : ℕ → ℂ} (hq₀ : denseList hWin q₀) {ι₀ : Type} [Countable ι₀]
    {w₀ : ι₀ → Window × Window} (hw₀ : Basis (points hWin) w₀) :
    ∀ᵐ w ∂paired k Word.bare, ∀ t t', 0 < t → t < t' → t' ≤ 1 →
      (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D / 4)) →
      ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ points (mid a D) → w.1.run t ∈ pt '' O →
        (w.1.part t t').trace ⊆ pt '' D' →
        HitsK (.flow k 0 0) 0 q₀ w₀ w.2 O D' (w.1.part t t') := by
  have hbr := bare_ready
  -- the physical domain
  obtain ⟨hUG, hUc, hU0, hUt, hUm⟩ := N26_4Fin.disk_data
  have hexd : ∃ d : ℕ → ℂ, denseList dWin d := by
    have hne : Nonempty (points dWin) := ⟨⟨0, hU0⟩⟩
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (points dWin)
    refine ⟨fun n => (u n : ℂ), ?_, fun x hx => ?_⟩
    · rintro _ ⟨n, rfl⟩; exact (u n).2
    · have h1 : (⟨x, hx⟩ : points dWin) ∈ closure (range u) := hu _
      have h2 := image_closure_subset_closure_image (f := ((↑) : points dWin → ℂ)) continuous_subtype_val
        ⟨_, h1, rfl⟩
      rwa [← range_comp] at h2
  obtain ⟨q, hq⟩ := hexd
  have hwd := ratW_basis (points dWin)
  set V := around halfWin 0 with hVd
  have hVe : exitWindow V (around dWin 0) := exit_around N26_4Fin.half_exit.1 N26_4Fin.half_exit.2.1
    N26_4Fin.half_exit.2.2
  have hVU : V ≤ around dWin 0 := subset_closure.trans hVe.2.2.2
  have hdat := N30_2Around.properData_around (0 : ℝ) hUG hUt hUc hUm hU0
  have hrec := ae_exitK hk hS hUG hUt hUc hUm hU0 hq hwd hVe
  obtain ⟨e, σ, T, hg, hσT, hX, hin, κ, hκ, hκ1, hκ2, hκ3⟩ := exists_fibre hk hdat hVe hrec
  have hgood := N26_1Fin.flow_good k hk
  obtain ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, X⟩ := exists_tip hg hσT (p := .flow k 0 0) hgood.2 hX hin ha hD
  have ht := hκ3 o (inest G k₀ a D) X.w X.usable X.unf X.maps
  have hback := X.to_chord hVU hgood hg hσT hκ1 ht hκ2
  -- the chart
  have hmidH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => mid_up hu
  have hmidle : mid a D ≤ hWin := fun u hu => hmidH u hu
  set Φ : ℂ → ℂ := fun u => phys (e.trace σ) o (G u) with hΦ
  have hLift := X.C.aC_lift X.L
  have hΦd : DifferentiableOn ℂ Φ (points (mid a D)) := X.C.phys_diff.mono hmidH
  have hΦi : InjOn Φ (points (mid a D)) := X.C.phys_inj.mono hmidH
  have hmidc : Convex ℝ (points (mid a D)) := by rw [points_mid]; exact N27_1Fin.convex_kcap _ _
  have hmidn : (points (mid a D)).Nonempty := by
    have h1 := N27_1Fin.kcap_region (h := a) (d := D / 4) ha (by linarith)
    obtain ⟨y, hy⟩ := h1.conn.nonempty
    exact ⟨y, kcap_mid hD hy⟩
  have hmidu : points (mid a D) ≠ univ := fun h => by
    have : (0 : ℂ) ∈ H := hmidH 0 (by rw [h]; exact mem_univ _)
    exact lt_irrefl (0 : ℝ) this
  obtain ⟨hVp, hC⟩ := conf_of (W := mid a D) (f := fun u => Φ u + 0)
    (a := N27_1Fin.aC (e.trace σ) ℓ₁ ℓ₂ ℓ₃) (sc_convex hmidc hmidn hmidu) (hΦd.add_const 0)
    (fun u hu v hv h => hΦi hu hv (add_right_cancel h)) (hLift.1.mono hmidH)
    (fun u hu => by rw [deriv_add_const]; exact hLift.2 u (hmidH u hu))
  set F' : ℂ → ℂ := fun u => Φ u + 0 with hF'
  set V' := imW F' (mid a D) with hV'
  set G' := Function.invFunOn F' (points (mid a D)) with hG'
  have hV'U : V' ≤ dWin := by
    show points V' ⊆ points dWin
    rw [hVp]
    rintro _ ⟨u, hu, rfl⟩
    exact N25_1Fin.mem_around.1 (X.mapsV hVU hu)
  obtain ⟨en, hen⟩ := exists_enum_dense hq hV'U (by rw [hVp]; exact hmidn.image _)
  -- the laws in the half-plane
  have hHG : Greenian hWin := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N4_1.hWin_adm'⟩
  have hHt : hWin ≠ ⊤ := fun h => by
    have h1 : (0 : ℂ) ∈ points hWin := by rw [h]; exact mem_univ _
    exact lt_irrefl (0 : ℝ) h1
  have hHc : IsConnected (points hWin) := ⟨hHG.1, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hHm : Harmonic (points hWin) (Word.bare.mean k) := (N4_1.mean_spec' k Word.bare).1
  have hlaw : (paired k Word.bare).map Prod.snd = gffLaw hWin (Word.bare.mean k) := N4_1.paired_snd' hk.1 hbr.1
  have f1 := ae_chartK (q := q) (e := en) hM hC hHG hmidle hHm (0 * (Seed.flow k 0 0).σ) hwd hV'U
  have f2 : ∀ᵐ g ∂gffLaw hWin (Word.bare.mean k), ∀ n (i : {l // closure (points (ratW (points dWin) l).2) ⊆ points V'}),
      G' (q (en n)) ∈ points (pullW G' (ratW (points dWin)) (points V') i).1 →
      ∀ᵐ s ∂cl (.flow k 0 0) (G' (q (en n))) (0 * (Seed.flow k 0 0).σ)
        (pullW G' (ratW (points dWin)) (points V') i).1 (pullW G' (ratW (points dWin)) (points V') i).2
        (restrictField (pullW G' (ratW (points dWin)) (points V') i).2 g),
        NewK k (0 * (Seed.flow k 0 0).σ) (points hWin) q₀ w₀ g s := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hz : G' (q (en n)) ∈ points (pullW G' (ratW (points dWin)) (points V') i).1
    · filter_upwards [ae_codesK hk hS hHG hHt hHc hHm 0
        (((hC.pull_basis hwd hV'U).pair i).mono (((hC.pull_basis hwd hV'U).pair i).sub.trans hmidle)) hz hq₀ hw₀]
        with g hg _
      exact hg.mono fun s hs => hs.2
    · exact ae_of_all _ fun g hg => absurd hg hz
  rw [← hlaw] at f1 f2
  filter_upwards [hback, bare_facts hk, ae_of_ae_map measurable_snd.aemeasurable f1,
    ae_of_ae_map measurable_snd.aemeasurable f2] with w ⟨x', ⟨x1, x2⟩, ⟨x3, x4⟩, x5⟩ ⟨w1, w2, w3, w4⟩ g1 g2
  intro t t' ht htt ht1 hcap O D' hO hD' hDm hrO htr
  obtain ⟨h, hh, hphys⟩ := receiveK X hVU x3 x4 x2 x5 w1 w2 w3 w4 x1
  have hch : ChartK k (0 * (Seed.flow k 0 0).σ) (mid a D) V' F' G' q en (ratW (points dWin)) w.2 h :=
    g1 dWin h hV'U fun O' _ hO' => field_chart hΦd hΦi (X.mapsV hVU) (hLift.1.mono hmidH)
      (fun u _ => tmG_flow hk.1 _ _ _ _ u) hh hmidle x5.2 (subset_closure.trans hO')
  have h1 := hphys t t' ht htt ht1 hcap O D' hO hD' hDm hrO htr
  replace h1 : HitsK (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q (ratW (points dWin)) h
      (F' '' (O ∩ points (mid a D))) (F' '' D') ((w.1.part t t').map (atInfinity F')) := by
    rw [zero_mul]; exact h1
  suffices hs : HitsK (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q₀ w₀ w.2 O D' (w.1.part t t') by
    rwa [zero_mul] at hs
  -- the stretch is compact in the cap
  set K := (fun s => value (w.1.run s)) '' Icc t t' with hK
  have hcv : ∀ s ∈ Icc t t', value (w.1.run s) ∈ kcap a (D / 4) ∧ w.1.run s = pt (value (w.1.run s)) :=
    fun s hs => by
      obtain ⟨y, hy, h2⟩ := hcap s ⟨ht.trans_le hs.1, hs.2⟩
      rw [← h2]; exact ⟨hy, rfl⟩
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run w.1).continuousOn (s := Icc t t')).congr
      fun y hy => (hcv y hy).2.symm)
  have hKm : K ⊆ points (mid a D) := by
    rintro _ ⟨y, hy, rfl⟩; exact kcap_mid hD (hcv y hy).1
  have hKT : (w.1.part t t').trace ⊆ pt '' K := by
    rw [part_eq_partOf, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    have hu : t + (t' - t) * (u : ℝ) ∈ Icc t t' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, ← run_ex]
    exact ⟨_, ⟨_, hu, rfl⟩, (hcv _ hu).2.symm⟩
  exact (hch.pull hC hwd hV'U hen hKc hKm hKT hDm h1).comp hO hD' (hDm.trans hmidle) htr g2

end IGBlueprint.Lib.N27_5Fin
