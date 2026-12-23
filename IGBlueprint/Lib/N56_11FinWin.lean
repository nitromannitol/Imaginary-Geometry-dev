import IGBlueprint.Lib.N56_11FinDefs
import IGBlueprint.Lib.N56_1FinRst
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N51_4FinGrm
import IGBlueprint.Lib.N20_1ForceFlow

/-!
# Node 56.11: from the chord to the disk path

`window_two`: in one half-plane window the disk path has no triple point and has a double point inside the disk. `live_all`: up to every finite
time some circle point is alive, by `AliveStep` for the force. `two_neg`: the reflection of the angle. `windowStep`: `WindowStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.N38_3Fin (Pair Live live_rat radStep)
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **One window.** -/
theorem window_two {W : Angle} {T : ℝ} {θ A C c : ℝ → ℝ} {W₀ U₀ : ℝ≥0 → ℝ} (hT : 0 < T)
    (hw : IsWindow W T θ A C c) (hs : chordDriver A C θ W c T 0 = 0) (hD : Dbl W₀ U₀)
    (hd : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v) :
    (∀ s t u : ℝ≥0, s < t → t < u → (u : ℝ) ≤ T → radialTip W s = radialTip W t → radialTip W t = radialTip W u → False) ∧
      ∃ s t : ℝ≥0, s < t ∧ radialTip W s = radialTip W t ∧ radialTip W s ∈ D := by
  obtain ⟨η, hη, hc, h3, h2⟩ := hD
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
  have hm := hw.strictMonoOn_u
  have hcm : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T → 0 ≤ c t := fun {t} ht => by
    have h := hm.monotoneOn (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩ t.2
    rwa [hw.u_zero] at h
  have hcT : 0 < c T := by
    have h := hm (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨hT.le, le_rfl⟩ hT
    rwa [hw.u_zero] at h
  have hW0 : W₀ 0 = 0 := by rw [hd 0 (by simpa using hcT.le), NNReal.coe_zero, hs, neg_zero]
  have him : ∀ u, 0 ≤ (η u).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn hW0
  have htip : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T →
      radialTip W t = mobInv (A 0) (C 0) (cis (θ 0)) (LP.reflectC (η (c t).toNNReal)) := fun {t} ht => by
    obtain ⟨h2, h3⟩ := RadialChordal.window_trace hw (Wc := -W₀)
      (fun v hv => by rw [Pi.neg_apply, hd v hv, neg_neg]) (LP.isGeneratingTrace_reflect hη)
    exact hw.radialTip_eq hs h2 h3 ht
  have him' : ∀ u, 0 ≤ (LP.reflectC (η u)).im := fun u => by simpa [LP.reflectC] using him u
  have hiff : ∀ {s t : ℝ≥0}, (s : ℝ) ≤ T → (t : ℝ) ≤ T → (radialTip W s = radialTip W t ↔ η (c s).toNNReal = η (c t).toNNReal) :=
    fun {s t} hs ht => by
      rw [htip hs, htip ht, (RadialChordal.injOn_mobInv hA (cis_ne_zero _)).eq_iff (him' _) (him' _), LP.reflectC_injective.eq_iff]
  have hlt : ∀ {s t : ℝ≥0}, (s : ℝ) ≤ T → (t : ℝ) ≤ T → ((c s).toNNReal < (c t).toNNReal ↔ s < t) := fun {s t} hs ht => by
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (hcm hs)]
    exact (hm.lt_iff_lt (⟨s.2, hs⟩ : (s : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩).trans NNReal.coe_lt_coe
  have hsurj : ∀ {v : ℝ≥0}, (v : ℝ) ≤ c T → ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ (c t).toNNReal = v := fun {v} hv => by
    have h1 : (v : ℝ) ∈ c '' Icc 0 T := by
      rw [RadialChordal.u_image hw ⟨hT.le, le_rfl⟩]; exact ⟨v.2, hv⟩
    obtain ⟨t, ht, he⟩ := h1
    exact ⟨⟨t, ht.1⟩, ht.2, by show (c t).toNNReal = v; rw [he, Real.toNNReal_coe]⟩
  constructor
  · intro s t u hst htu hu e1 e2
    have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 htu.le).trans hu
    have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hst.le).trans htT
    exact h3 _ _ _ ((hlt hsT htT).2 hst) ((hlt htT hu).2 htu) ((hiff hsT htT).1 e1) ((hiff htT hu).1 e2)
  · obtain ⟨s', t', hst, ht', he, hi⟩ := h2 (c T).toNNReal (Real.toNNReal_pos.2 hcT)
    have ht1 : (t' : ℝ) ≤ c T := by
      have := NNReal.coe_le_coe.2 ht'
      rwa [Real.coe_toNNReal _ hcT.le] at this
    obtain ⟨t, ht, rfl⟩ := hsurj ht1
    obtain ⟨s, hs, rfl⟩ := hsurj ((NNReal.coe_le_coe.2 hst.le).trans ht1)
    refine ⟨s, t, (hlt hs ht).1 hst, (hiff hs ht).2 he, ?_⟩
    rw [htip hs]
    exact mem_ball_zero_iff.2 (SW.norm_mobInv_lt hA (norm_cis _) (by simpa [LP.reflectC] using hi))

/-- From windows for all times. -/
theorem two_of_windows {W : Angle} (hA : AllGen W)
    (h : ∀ T : ℝ, 0 ≤ T → ∃ T', T ≤ T' ∧
      (∀ s t u : ℝ≥0, s < t → t < u → (u : ℝ) ≤ T' → radialTip W s = radialTip W t → radialTip W t = radialTip W u → False) ∧
      ∃ s t : ℝ≥0, s < t ∧ radialTip W s = radialTip W t ∧ radialTip W s ∈ D) : DiskTwo W := by
  constructor
  · obtain ⟨T, -, -, s, t, hst, he, hD⟩ := h 0 le_rfl
    refine ⟨_, hD, N51_4Fin.tip_ne (r := ⟨W, fun _ => W, ⊤⟩) hA s, ![s, t], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i
      · rfl
      · exact he.symm
  · rintro z - ⟨t, ht, hz⟩
    obtain ⟨T, hT, h1, -⟩ := h (t 2) (t 2).2
    exact h1 (t 0) (t 1) (t 2) (ht (by decide)) (ht (by decide)) hT ((hz 0).trans (hz 1).symm) ((hz 1).trans (hz 2).symm)

/-- **Living points up to every time.** -/
theorem live_all (hal : AliveStep) {r : Radial} (hW : Continuous r.W) (hV : Continuous (r.V 0)) (hG : Continuous r.oneGap)
    (hf : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.V 0 0 + cotInt r.oneGap t) (h0 : r.V 0 0 = r.W 0 + 2 * π) (ho : Opn r) :
    ∀ T : ℝ, 0 ≤ T → ∃ a, Live r.W a T := by
  refine hal r.W (r.V 0) hW hV h0 (fun t ht => ho t ht) fun t ht => ?_
  have hs : 0 < (t / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
  have h1 := N20_1.force_deriv_on_segment hG hf (T := t.toNNReal) hs (fun u _ => ho _ (hs.trans_le le_self_add)) (t / 2)
    ⟨by linarith, by rw [Real.coe_toNNReal _ ht.le]; linarith⟩
  have h2 := h1.hasDerivAt (Icc_mem_nhds (by linarith) (by rw [Real.coe_toNNReal _ ht.le]; linarith))
  have e : ∀ x : ℝ, t / 2 ≤ x → (t / 2).toNNReal + (x - t / 2).toNNReal = x.toNNReal := fun x hx => by
    rw [← Real.toNNReal_add (by linarith) (by linarith)]; congr 1; ring
  have h3 : HasDerivAt (fun x : ℝ => r.V 0 ((t / 2).toNNReal + (x - t / 2).toNNReal))
      (Real.cot ((r.V 0 t.toNNReal - r.W t.toNNReal) / 2)) t := by
    rw [show t / 2 = t - t / 2 by ring] at h2
    have h4 := h2.comp_sub_const t (t / 2)
    rw [show t - t / 2 = t / 2 by ring] at h4
    rwa [show (t / 2).toNNReal + (t / 2).toNNReal = t.toNNReal by rw [← Real.toNNReal_add (by linarith) (by linarith), add_halves]] at h4
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with x hx
  rw [e x (le_of_lt hx)]

/-- **The reflection.** -/
theorem two_neg {W : Angle} (hA : AllGen W) (h : DiskTwo fun t => -W t) : DiskTwo W := by
  have hA' := N66_2Fin.allGen_neg hA
  have ht : ∀ t, radialTip (fun t => -W t) t = conj (radialTip W t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
  have hc : ∀ {z : ℂ}, conj z ∈ D ↔ z ∈ D := fun {z} => by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, mem_ball_zero_iff, N20_2.norm_conj']
  have hv : ∀ {k z}, Vis (fun t => -W t) k (conj z) ↔ Vis W k z := fun {k z} =>
    exists_congr fun t => and_congr_right fun _ => forall_congr' fun i => by rw [ht]; exact (starRingEnd ℂ).injective.eq_iff
  constructor
  · obtain ⟨z, h1, h2, h3⟩ := h.some
    rw [← Complex.conj_conj z] at h1 h3
    exact ⟨conj z, hc.1 h1, by rwa [Ne, map_eq_zero], hv.1 h3⟩
  · exact fun z hz hv' => h.none (conj z) (hc.2 hz) (hv.2 hv')

theorem windowStep : WindowStep := by
  intro hop hal K ρ μ w v hK ha hv hP
  have hK0 : 0 < K := by linarith [hK.1]
  have hρ : -2 < ρ := by unfold avoid at ha; linarith
  have full : ∀ μ w, ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, DiskTwo r.W := fun μ w => by
    have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
    filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hρ hx, radStep K ρ μ w hK0 hρ _ hP, hop K ρ μ w fullTurn hK0 hρ ha hx,
      N20_1.ae_force_regularity (μ := μ) (w := w) hK0 hρ hx, IGBlueprint.Lib.N20_1.ae_V_zero (q := K) (μ := μ) (w := w) hρ hx,
      N56_1Fin.ae_W_zero (μ := μ) (w := w) hK0 hρ hx] with r hA hr ho hf hV0 hW0
    refine two_of_windows hA fun T hT => ?_
    obtain ⟨a, hL⟩ := live_all hal hA.cont hf.1 hf.2.1 hf.2.2 (by rw [hV0, hW0]; rfl) ho T hT
    obtain ⟨a', T', hT', θ, h3, h4, h5⟩ := live_rat hA.cont hT hL
    have hT0 : (0 : ℝ) < T' := hT.trans_lt hT'
    obtain ⟨A, C, c, W₀, U₀, k1, k2, k3, k4, -⟩ := hr a' T' θ (by exact_mod_cast hT0) h3 h4 h5
    exact ⟨T', hT'.le, window_two hT0 k1 k2 k3 k4⟩
  rcases hv with rfl | rfl
  · exact full μ w
  · have hx : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, by positivity⟩
    have h := full (-μ) (-w)
    rw [show fullTurn = 2 * π - 0 by unfold fullTurn; ring] at h
    filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hρ hx, N56_7Fin.ae_reflect (p := DiskTwo) hK0 hρ hx h] with r h1 h2
    exact two_neg h1 h2

end IGBlueprint.Lib.N56_11Fin
