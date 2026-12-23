import IGBlueprint.Lib.N31_1FinN2Ch
import IGBlueprint.Lib.N31_1FinN2Mx

/-!
# Node 31.1, piece N2: separated windows of a Gaussian field do not fail together

`windowTrials : WindowTrials`. The centred disc field, read through the charts `wch (y j)` on the half discs of radius
`Λ`, splits into independent zero boundary fields `Z j` and harmonic remainders `K j` (`split`). Outside an event of
probability `2 m exp (-c Λ²)` all remainders have energy at most `1` (`tail`), and then each reader succeeds with
conditional probability at least `p'` (`model`, `trl_good`), independently in the windows (`mix`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Classical Filter
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- The trial in a window: the reader of the sum of the independent field `z`, the remainder `k` and the mean `g`. -/
def trl {Λ : ℝ} (G : Fld (hCap 2) → ℝ≥0∞) (g : ℂ → ℝ) (z k : Fld (hCap Λ)) : ℝ≥0∞ :=
  G (restrictField (hCap 2) z + restrictField (hCap 2) k + regular (hCap 2) g)

theorem trl_meas {Λ : ℝ} (hΛ : 2 ≤ Λ) {G : Fld (hCap 2) → ℝ≥0∞} (hG : Measurable G) (g : ℂ → ℝ) :
    Measurable (Function.uncurry (trl (Λ := Λ) G g)) := by
  have hadd := N25_2.measurableAdd₂_fld (U := hCap 2)
  have hR : Measurable (restrictField (hCap 2) : Fld (hCap Λ) → Fld (hCap 2)) :=
    N25_2.measurable_restrictField (hcap_le hΛ)
  have h1 : Measurable fun q : Fld (hCap Λ) × Fld (hCap Λ) => restrictField (hCap 2) q.1 + restrictField (hCap 2) q.2 :=
    (hR.comp measurable_fst).add (hR.comp measurable_snd)
  exact hG.comp ((N25_2.measurable_add_fld (regular (hCap 2) g)).comp h1)

/-- **A trial with a good remainder.** The number `p'` is the one of `model`. -/
theorem trl_good {p' Λ q : ℝ} {p : ℝ≥0∞} (hq : 2 + 2 * ar ≤ q)
    (hmod : ∀ (c : ℝ) (G : Fld (hCap 2) → ℝ≥0∞), Measurable G → (∀ u, G u ≤ 1) →
      p ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => c) →
      ∀ a, Harmonic (halfDisk 4) a → Qe a ≤ ENNReal.ofReal q →
      ENNReal.ofReal p' ≤ ∫⁻ T, G (restrictField (hCap 2) T + regular (hCap 2) fun v => a v + c)
        ∂gffLaw (hCap Λ) fun _ => 0)
    {G : Fld (hCap 2) → ℝ≥0∞} (hG : Measurable G) (hG1 : ∀ u, G u ≤ 1) {c : ℝ}
    (hp : p ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => c)) {g : ℂ → ℝ}
    (hg : Harmonic (halfDisk 4) g) (hc : ∀ v ∈ halfDisk 4, |g v - c| ≤ v.im) {K : Fld (hCap Λ)} (hK : Good K) :
    ENNReal.ofReal p' ≤ ∫⁻ z, trl G g z K ∂gffLaw (hCap Λ) fun _ => 0 := by
  obtain ⟨k, hk, hQk, hRk⟩ := hK
  have har := ar_spec.1
  have hsub : points (hCap 2) ⊆ halfDisk 4 := two_sub (by norm_num)
  have hgh : Harmonic (halfDisk 4) fun v => g v + -c := hg.add (InnerProductSpace.harmonicOnNhd_const _)
  have ha : Harmonic (halfDisk 4) fun v => k v + (g v + -c) := hk.add hgh
  have hQg : Qe (fun v => g v + -c) ≤ ENNReal.ofReal ar :=
    Qe_le fun v hv => by rw [← sub_eq_add_neg]; exact hc v hv
  have hQa : Qe (fun v => k v + (g v + -c)) ≤ ENNReal.ofReal q := by
    refine (Qe_add (hcont hk)).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal hq))
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_of_le_one_right zero_le hQk) (mul_le_mul_right hQg 2)
  refine (hmod c G hG hG1 hp _ ha hQa).trans (le_of_eq (lintegral_congr fun z => ?_))
  have h1 : (regular (hCap 2) fun v => k v + (g v + -c) + c) = regular (hCap 2) k + regular (hCap 2) g := by
    rw [← reg_add ((hcont hk).mono hsub) ((hcont hg).mono hsub)]
    congr 1
    funext v; ring
  unfold trl
  rw [hRk, h1, add_assoc]

/-- **Piece N2.** -/
theorem windowTrials : WindowTrials := by
  intro p hp
  have har := ar_spec.1
  obtain ⟨p', Λ₀, h0, h1, h16, hmod⟩ := model hp (q := 2 + 2 * ar) (by positivity)
  refine ⟨p', 1 / (480 * ar), 2, Λ₀, h0, h1, by positivity, two_pos, by linarith, ?_⟩
  intro Λ hΛ m y hy M hM c' L hL hML hc G hG hG1 hpG
  have hΛ16 : 16 ≤ Λ := h16.trans hΛ
  have hd : ∀ j, DifferentiableOn ℂ (wch (y j)) (points (hCap Λ)) := fun j => ex_diff (y j).re (y j).im _
  have hi : ∀ j, InjOn (wch (y j)) (points (hCap Λ)) := fun j => ex_inj (hy.pos j) (hy.small j)
  have hm : ∀ j, MapsTo (wch (y j)) (points (hCap Λ)) (points dWin) := fun j => ex_maps (hy.pos j)
  obtain ⟨Z, K, hK, hZB, hZi, hind, hKh, hs⟩ := split dwin_adm hd hi hm fun i j hij =>
    ex_disj (hy.pos i) (hy.pos j) (hy.disj i j hij)
  have hW := hcap_adm Λ
  have hl2 : hCap 2 ≤ hCap Λ := hcap_le (by linarith)
  have hP := N25_2.isProbabilityMeasure_gffLaw dwin_adm (m := fun _ => 0) locallyIntegrableOn_zero
  have hPW := N25_2.isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hTB := N25_2.isZeroBoundaryGFF_gffLaw_zero dwin_adm
  have hZl : ∀ j, (gffLaw dWin fun _ => 0).map (Z j) = gffLaw (hCap Λ) fun _ => 0 := fun j =>
    N25_2.map_eq_gffLaw_zero hW (hZB j)
  have hMc : ContinuousOn M (points dWin) := fun x hx =>
    (hM x (dwin_coe.subset hx)).1.continuousAt.continuousWithinAt
  have hsub : points (hCap 2) ⊆ halfDisk 4 := two_sub (by norm_num)
  have hbad : ∀ j, (gffLaw dWin fun _ => 0) {T | K j T ∉ {k | Good k}} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / (480 * ar)) * Λ ^ 2)) := fun j => by
    refine tail hΛ16 (hK j) ?_ fun x hx => ?_
    · filter_upwards [hKh j] with T hT
      rwa [show points (hCap Λ) = halfDisk Λ from hcap_coe Λ] at hT
    · refine rem_law dwin_adm hW hTB (hZB j) (hK j) (hind.comp (measurable_pi_apply j) (measurable_pi_apply j))
        (φ := psh dWin (hd j) (hi j) (bmp Λ x)) (fun T => (hs j T _).symm) ?_
      have hle : img (wch (y j)) (hd j) (hi j) ≤ dWin := image_subset_iff.2 (hm j)
      unfold psh
      rw [coe_testIncl hle, dwin_coe, hcap_coe]
      exact cov_disc hΛ16 hx (hy.pos j) (hy.small j) (img_bij (hd j) (hi j)) (dwin_coe ▸ hle)
  have hread : ∀ j T, G j (pullAdd (hCap 2) (wch (y j)) (L j) (T + regular dWin M)) =
      trl (G j) (fun v => M (wch (y j) v) + L j v) (Z j T) (K j T) := fun j T => by
    rw [pull_mean (hd j) (hi j) (hm j) hl2 ((hL j).mono hsub) hMc T (S := Z j T + K j T) fun φ => hs j T φ,
      restr_add hl2]
    rfl
  have hpm : ∀ j, Measurable (pullAdd (hCap 2) (wch (y j)) (L j) : Fld dWin → Fld (hCap 2)) := fun j =>
    N27_1Q8.meas_pull ((hd j).mono hl2) ((hi j).mono hl2) ((hm j).mono_left hl2) ((hL j).mono hsub)
  have hpr : Measurable fun u : Fld dWin => ∏ j, (1 - G j (pullAdd (hCap 2) (wch (y j)) (L j) u)) :=
    Finset.measurable_fun_prod _ fun j _ => by
      have h : Measurable fun u : Fld dWin => G j (pullAdd (hCap 2) (wch (y j)) (L j) u) := (hG j).comp (hpm j)
      exact h.const_sub 1
  rw [← law_add dwin_adm hMc, lintegral_map hpr (N25_2.measurable_add_fld _)]
  simp only [hread]
  refine (mix (F := fun j => trl (G j) fun v => M (wch (y j) v) + L j v) (fun j => (hZB j).measurable) hK hZl hZi hind
    (fun j => trl_meas (by linarith) (hG j) _) (fun j _ _ => hG1 j _) h0.le h1 (by positivity) hbad
    fun j k hk => trl_good le_rfl (hmod Λ hΛ) (hG j) (hG1 j) (hpG j) (hML j) (hc j) hk).trans (le_of_eq ?_)
  congr 1; ring

end IGBlueprint.Lib.N31_1Fin
