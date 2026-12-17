import IGBlueprint.Lib.MathlibAll
import IGBlueprint.Lib.N6_1Word

/-!
# M4 (c3): the deterministic core of the bounded comparison

In the comparison of item `StubEquiv` (IG.tex 8397-8410) the two words agree near the origin, and
the curves are compared while they stay in the ball of radius `r`, where the driver is bounded.
The marks where the words differ lie at distance at least `R > r`. Along a Loewner flow, a real
point to the right of the driver moves right (`ġ = 2/(g - W) > 0`). So its gap to the driver stays
at least `x - M` while the driver stays below `M`, and the drift change it causes has energy at most
`ρ² t/(x - M)²`. This is the uniform energy bound that the bounded Girsanov comparison
(`N6_1Gir.girsanov_energy`) needs.

* `remote_gap`: the gap of a remote point stays at least `x - M`;
* `remote_drift_le`: the drift of a remote mark is at most `|ρ|/(x - M)`;
* `remote_energy_le`: the energy bound `∫₀ᵗ (ρ/(g - W))² ≤ ρ² t/(x - M)²`;
* `rightImg_gap`, `abs_gapInv_le`: the same for the geometric image `rightImg` of a mark of a word
  (no flow hypotheses: `rightImg` is monotone in time and starts at the mark);
* `abs_msum_gapInv_le`, `msum_energy_le`: the right drift of a list of marks beyond `R` is at
  most `absMass l/(R - M)`, with energy at most `(absMass l/(R - M))² t`;
* `abs_msum_left_le`, `msum_left_energy_le`: the mirror images for left marks before `-R`, with the
  left images `limg` and the driver bounded below by `-M`.
-/

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N19_4Gir

variable {W g : ℝ → ℝ} {x M t : ℝ}

/-- A remote point to the right of the driver moves right. -/
theorem remote_mono (hg : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, HasDerivAt g (2 / (g s - W s)) s)
    (hgW : ∀ s ∈ Icc 0 t, 0 < g s - W s) : MonotoneOn g (Icc 0 t) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact (hg' s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hg' s hs).deriv]
    exact (div_pos two_pos (hgW s (Ioo_subset_Icc_self hs))).le

/-- **The gap of a remote point** stays at least `x - M` while the driver stays below `M`. -/
theorem remote_gap (hg : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, HasDerivAt g (2 / (g s - W s)) s)
    (hgW : ∀ s ∈ Icc 0 t, 0 < g s - W s) (h0 : g 0 = x) (hM : ∀ s ∈ Icc 0 t, W s ≤ M) :
    ∀ s ∈ Icc 0 t, x - M ≤ g s - W s := by
  intro s hs
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, hs.1.trans hs.2⟩
  have := remote_mono hg hg' hgW h0t hs hs.1
  rw [h0] at this
  linarith [hM s hs]

/-- **The drift of a remote mark** of weight `ρ` is at most `|ρ|/(x - M)`. -/
theorem remote_drift_le (hg : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, HasDerivAt g (2 / (g s - W s)) s)
    (hgW : ∀ s ∈ Icc 0 t, 0 < g s - W s) (h0 : g 0 = x) (hM : ∀ s ∈ Icc 0 t, W s ≤ M)
    (hxM : M < x) (ρ : ℝ) : ∀ s ∈ Icc 0 t, |ρ / (g s - W s)| ≤ |ρ| / (x - M) := by
  intro s hs
  have hgap := remote_gap hg hg' hgW h0 hM s hs
  have hp := hgW s hs
  rw [abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_left (abs_nonneg ρ) (sub_pos.2 hxM) hgap

/-- **The energy bound** of a remote mark: `∫₀ᵗ (ρ/(g - W))² ≤ ρ² t/(x - M)²`. -/
theorem remote_energy_le (ht : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t))
    (hg : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, HasDerivAt g (2 / (g s - W s)) s)
    (hgW : ∀ s ∈ Icc 0 t, 0 < g s - W s) (h0 : g 0 = x) (hM : ∀ s ∈ Icc 0 t, W s ≤ M)
    (hxM : M < x) (ρ : ℝ) :
    ∫ s in (0 : ℝ)..t, (ρ / (g s - W s)) ^ 2 ≤ ρ ^ 2 * t / (x - M) ^ 2 := by
  have hb : ∀ s ∈ Icc 0 t, (ρ / (g s - W s)) ^ 2 ≤ (|ρ| / (x - M)) ^ 2 := by
    intro s hs
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (remote_drift_le hg hg' hgW h0 hM hxM ρ s hs) 2
  have hint : IntervalIntegrable (fun s => (ρ / (g s - W s)) ^ 2) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (continuousOn_const.div (hg.sub hW) fun s hs => (hgW s hs).ne').pow 2
  calc ∫ s in (0 : ℝ)..t, (ρ / (g s - W s)) ^ 2
      ≤ ∫ _ in (0 : ℝ)..t, (|ρ| / (x - M)) ^ 2 :=
        intervalIntegral.integral_mono_on ht hint intervalIntegrable_const hb
    _ = ρ ^ 2 * t / (x - M) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, sq_abs]
        ring

section Image

open InteractingSLE MartChar.RealFlow IGBlueprint.Lib.N6_1

variable {g : ℝ → ℝ}

/-- The geometric image of a right mark `x ≥ 0` keeps gap at least `x - g s` to the driver. -/
theorem rightImg_gap (hg : Continuous g) (hg0 : g 0 = 0) (hx : 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    x - g s ≤ rightImg g x s - g s := by
  have h := rightImg_mono_time hg x le_rfl hs
  rw [rightImg_zero hg hg0 hx] at h
  linarith

theorem abs_gapInv_le (hg : Continuous g) (hg0 : g 0 = 0) (hx : 0 ≤ x) {s : ℝ} (hs : 0 ≤ s)
    (hM : g s ≤ M) (hxM : M < x) : |gapInv g x s| ≤ 1 / (x - M) := by
  have h := rightImg_gap hg hg0 hx hs
  have hp : 0 < x - M := sub_pos.2 hxM
  have hq : 0 < rightImg g x s - g s := by linarith
  unfold gapInv
  rw [abs_inv, show g s - rightImg g x s = -(rightImg g x s - g s) by ring, abs_neg,
    abs_of_pos hq, one_div]
  exact inv_anti₀ hp (by linarith)

/-- **The right drift of remote marks** is at most `absMass l/(R - M)`. -/
theorem abs_msum_gapInv_le {l : IGBlueprint.Marks} {R : ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hR0 : 0 ≤ R) (hR : ∀ m ∈ l, R ≤ m.1) {s : ℝ} (hs : 0 ≤ s) (hM : g s ≤ M) (hRM : M < R) :
    |msum l (fun y => gapInv g y s)| ≤ absMass l / (R - M) := by
  unfold msum absMass
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hxi : R ≤ (l.get i).1 := hR _ (List.get_mem l i)
  have hb := abs_gapInv_le hg hg0 (hR0.trans hxi) hs hM (hRM.trans_le hxi)
  have hRx : 1 / ((l.get i).1 - M) ≤ 1 / (R - M) :=
    one_div_le_one_div_of_le (sub_pos.2 hRM) (by linarith)
  rw [abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hb.trans hRx) (abs_nonneg _)

/-- **The energy of the right drift of remote marks** on `[0, t]`. -/
theorem msum_energy_le {l : IGBlueprint.Marks} {R : ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hR0 : 0 ≤ R) (hR : ∀ m ∈ l, R ≤ m.1) (ht : 0 ≤ t) (hM : ∀ s ∈ Icc 0 t, g s ≤ M)
    (hRM : M < R) :
    ∫ s in (0 : ℝ)..t, (msum l (fun y => gapInv g y s)) ^ 2 ≤ (absMass l / (R - M)) ^ 2 * t := by
  have hb : ∀ s ∈ Set.uIoc 0 t, ‖(msum l (fun y => gapInv g y s)) ^ 2‖ ≤ (absMass l / (R - M)) ^ 2 := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    have hs' : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_abs _).le.trans (abs_msum_gapInv_le hg hg0 hR0 hR hs'.1 (hM s hs') hRM)) 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- **The left drift of remote marks** is at most `absMass l/(R - M)`. -/
theorem abs_msum_left_le {l : IGBlueprint.Marks} {R : ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hR0 : 0 ≤ R) (hR : ∀ m ∈ l, m.1 ≤ -R) {s : ℝ} (hs : 0 ≤ s) (hM : -M ≤ g s) (hRM : M < R) :
    |msum l (fun y => (g s - limg g y s)⁻¹)| ≤ absMass l / (R - M) := by
  have hn : Continuous fun s => -g s := hg.neg
  have hn0 : (fun s => -g s) 0 = 0 := by simp [hg0]
  have e : msum l (fun y => (g s - limg g y s)⁻¹) =
      -msum (l.map fun m => (-m.1, m.2)) (fun y => gapInv (fun s => -g s) y s) := by
    unfold msum gapInv limg
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
    simp only [finCongr_apply, List.get_eq_getElem, Fin.coe_cast, List.getElem_map]
    rw [show g s - -rightImg (fun s => -g s) (-l[i.1].1) s =
      -(-g s - rightImg (fun s => -g s) (-l[i.1].1) s) by ring, inv_neg]
    ring
  have hm : absMass (l.map fun m => (-m.1, m.2)) = absMass l := by
    unfold absMass
    refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_
    simp only [finCongr_apply, List.get_eq_getElem, Fin.coe_cast, List.getElem_map]
  rw [e, abs_neg, ← hm]
  refine abs_msum_gapInv_le hn hn0 hR0 ?_ hs (by linarith) hRM
  intro m hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 hm'
  have := hR m0 hm0
  show R ≤ -m0.1
  linarith

/-- **The energy of the left drift of remote marks** on `[0, t]`. -/
theorem msum_left_energy_le {l : IGBlueprint.Marks} {R : ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hR0 : 0 ≤ R) (hR : ∀ m ∈ l, m.1 ≤ -R) (ht : 0 ≤ t) (hM : ∀ s ∈ Icc 0 t, -M ≤ g s)
    (hRM : M < R) :
    ∫ s in (0 : ℝ)..t, (msum l (fun y => (g s - limg g y s)⁻¹)) ^ 2 ≤
      (absMass l / (R - M)) ^ 2 * t := by
  have hb : ∀ s ∈ Set.uIoc 0 t,
      ‖(msum l (fun y => (g s - limg g y s)⁻¹)) ^ 2‖ ≤ (absMass l / (R - M)) ^ 2 := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    have hs' : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_abs _).le.trans (abs_msum_left_le hg hg0 hR0 hR hs'.1 (hM s hs') hRM)) 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end Image

end IGBlueprint.Lib.N19_4Gir
