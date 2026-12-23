import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N47_2FinPie
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N62_6FinQCRay
import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N59_1FinInn

/-!
# Node 62.6: a boundary line rides on the rays of its field

`stage_fol`: the path of a stage follows the codes of its interior pieces. `line_fol`: a boundary line follows the rays of its field from a
dense list of seeds. `Ride`, `rides`: near every interior time the line runs along one of these rays, at fresh times of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N61_4Fin (clock_all part_clock lin_mem lin_surj)
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam continuousOn_prefixParam)
open IGBlueprint.Lib.N59_1Fin (trk_clock clock_strict half_open)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_6Fin.QC (rays)

local notation "𝕀" => unitInterval

/-- A simple curve rides on the ray, at fresh times of the ray. This is `N59_1Fin.ride` with one more conclusion. -/
theorem ride_fresh {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (hβ : Trk β z T) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) (hG : ∀ τ ≤ T, pt (β τ) ∈ closure half) (hz : pt z ∈ closure half) {A : Curve} (hA : A.Simple)
    (hAc : A.trace ⊆ closure half) {p q r t : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ 1)
    (heq : (hβ.crv.map f).part r t = (A.map f).part p q) {φ : ℝ → ℝ} (hφ : Clock (A.map f) (f ∘ A.run) φ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : φ x₀ ∈ Ioo p q) (hloc : ∀ τ < T, ∀ᶠ τ' in 𝓝[>] τ, β τ' ≠ β τ)
    (hdis : ∀ y ∈ Ico (0:ℝ) r, (hβ.crv.map f).run y ∉ ((A.map f).part p q).trace) :
    ∃ ε > 0, ∃ σ : ℝ → ℝ, Fol (fun x => value (A.run x)) β (x₀ - ε) (x₀ + ε) σ ∧
      ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), σ x ≤ T ∧ ∀ s < σ x, β s ≠ β (σ x) := by
  set P : ℝ → ℂ := prefixParam β z T with hP
  have hP0 : P 0 = z := by simp [hP, prefixParam]
  have hPp : ∀ x, 0 < x → P x = β (T + Real.log x) := fun x hx => by simp only [hP, prefixParam]; rw [ite_eq_right (not_le.2 hx)]
  have hPcl : ∀ x ∈ 𝕀, pt (P x) ∈ closure half := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, hP0]; exact hz
    · rw [hPp x h]; exact hG _ (by linarith [Real.log_nonpos hx.1 hx.2])
  obtain ⟨χ, hχ⟩ : ∃ χ, Clock (hβ.crv.map f) (fun x => f (pt (P x))) χ := trk_clock hβ hf hPcl
  set M := hβ.crv.map f with hM
  set B := A.map f with hB
  have hAm : ∀ x ∈ 𝕀, A.run x ∈ closure half := fun x hx => hAc ⟨x, hx, rfl⟩
  have hfi : InjOn (f ∘ A.run) 𝕀 := fun x hx y hy e => hA hx hy (hi (hAm x hx) (hAm y hy) e)
  have hφs := clock_strict hφ hfi
  have hBs : B.Simple := hφ.simple hfi
  obtain ⟨φM, cM⟩ := part_clock M hr hrt.le ht
  obtain ⟨φB, cB⟩ := part_clock B hp hpq.le hq
  rw [heq] at cM
  set Q := B.part p q with hQ
  have hqp : 0 < q - p := by linarith
  have htr : 0 < t - r := by linarith
  have hBi : InjOn (fun u => B.run (p + (q - p) * u)) 𝕀 := fun u hu v hv h => by
    have h1 := hBs ⟨hp.trans (lin_mem hpq.le hu).1, (lin_mem hpq.le hu).2.trans hq⟩ ⟨hp.trans (lin_mem hpq.le hv).1, (lin_mem hpq.le hv).2.trans hq⟩ h
    exact mul_left_cancel₀ hqp.ne' (by linarith)
  have hQs : Q.Simple := cB.simple hBi
  have hφB := clock_strict cB hBi
  -- the time of `A` on the common piece
  have hu : ∀ x ∈ 𝕀, φ x ∈ Ioo p q → ∃ u ∈ Ioo (0 : ℝ) 1, p + (q - p) * u = φ x := fun x hx h => by
    refine ⟨(φ x - p) / (q - p), ⟨div_pos (by linarith [h.1]) hqp, (div_lt_one hqp).2 (by linarith [h.2])⟩, ?_⟩
    field_simp; ring
  -- each time of the common piece is a time of the ray
  have hs : ∀ x ∈ 𝕀, φ x ∈ Ioo p q → ∃ τ ≤ T, ∃ w ∈ 𝕀, ∃ u ∈ Ioo (0 : ℝ) 1, p + (q - p) * u = φ x ∧ φM w = φB u ∧
      r + (t - r) * w = χ (Real.exp (τ - T)) ∧ pt (β τ) = A.run x := fun x hx h => by
    obtain ⟨u, hu, e1⟩ := hu x hx h
    have huI : u ∈ 𝕀 := Ioo_subset_Icc_self hu
    obtain ⟨w, hw, e2⟩ := cM.surj (cB.mem huI)
    have hwm := lin_mem hrt.le hw
    obtain ⟨v, hv, e3⟩ := hχ.surj (show r + (t - r) * w ∈ 𝕀 from ⟨hr.trans hwm.1, hwm.2.trans ht⟩)
    have hv0 : 0 < v := hv.1.lt_of_ne fun h0 => by
      rw [← h0, hχ.zero] at e3
      have h1 : w = 0 := by
        rcases hw.1.eq_or_lt with h2 | h2
        · exact h2.symm
        · have := mul_pos htr h2; linarith
      rw [h1, cM.zero, ← cB.zero] at e2
      exact hu.1.ne (hφB.injOn mem0 huI e2)
    have ev : Real.exp (T + Real.log v - T) = v := by rw [add_sub_cancel_left, Real.exp_log hv0]
    refine ⟨T + Real.log v, by linarith [Real.log_nonpos hv.1 hv.2], w, hw, u, hu, e1, e2, by rw [ev, e3], ?_⟩
    refine hi (by rw [← hPp v hv0]; exact hPcl v hv) (hAm x hx) ?_
    have h1 := cM.run w hw
    rw [e2, cB.run u huI, e1, hφ.run x hx, ← e3, hχ.run v hv] at h1
    rw [← hPp v hv0]; exact h1.symm
  -- the ray does not stop
  have hmem : ∀ τ' ≤ T, Real.exp (τ' - T) ∈ 𝕀 := fun τ' h => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hPe : ∀ τ', P (Real.exp (τ' - T)) = β τ' := fun τ' => by
    rw [hPp _ (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hinj : ∀ τ₁ τ₂ : ℝ, τ₁ < τ₂ → τ₂ ≤ T → χ (Real.exp (τ₁ - T)) ∈ Icc r t → χ (Real.exp (τ₂ - T)) ∈ Icc r t → β τ₁ ≠ β τ₂ := by
    intro τ₁ τ₂ h12 h2 m1 m2 he
    have hc : ∀ τ' ∈ Icc τ₁ τ₂, ∃ w ∈ 𝕀, r + (t - r) * w = χ (Real.exp (τ' - T)) ∧ Q.run (φM w) = f (pt (β τ')) := fun τ' h' => by
      have m3 : χ (Real.exp (τ' - T)) ∈ Icc r t := ⟨m1.1.trans (hχ.mono (Real.exp_le_exp.2 (by linarith [h'.1]))),
        (hχ.mono (Real.exp_le_exp.2 (by linarith [h'.2]))).trans m2.2⟩
      obtain ⟨w, hw, e⟩ := lin_surj hrt m3
      refine ⟨w, hw, e, ?_⟩
      rw [cM.run w hw, e, hχ.run _ (hmem τ' (h'.2.trans h2)), hPe]
    obtain ⟨w₁, hw₁, a1, a2⟩ := hc τ₁ ⟨le_rfl, h12.le⟩
    obtain ⟨w₂, hw₂, b1, b2⟩ := hc τ₂ ⟨h12.le, le_rfl⟩
    have h5 : φM w₁ = φM w₂ := hQs (cM.mem hw₁) (cM.mem hw₂) (by rw [a2, b2, he])
    obtain ⟨τ', h6, h7⟩ := ((hloc τ₁ (h12.trans_le h2)).and (Ioo_mem_nhdsGT h12)).exists
    obtain ⟨w', hw', d1, d2⟩ := hc τ' ⟨h7.1.le, h7.2.le⟩
    have l1 : w₁ ≤ w' := le_of_mul_le_mul_left (by linarith [hχ.mono (Real.exp_le_exp.2 (show τ₁ - T ≤ τ' - T by linarith [h7.1]))]) htr
    have l2 : w' ≤ w₂ := le_of_mul_le_mul_left (by linarith [hχ.mono (Real.exp_le_exp.2 (show τ' - T ≤ τ₂ - T by linarith [h7.2]))]) htr
    have h8 : φM w' = φM w₁ := le_antisymm ((cM.mono l2).trans h5.ge) (cM.mono l1)
    rw [h8, a2] at d2
    exact h6 (OnePoint.coe_injective (hi (hG _ (h7.2.le.trans h2)) (hG _ (h12.le.trans h2)) d2.symm))
  -- the window
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhds_iff.1 (inter_mem (hφ.cont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hx₁.1 hx₁.2)) (Ioo_mem_nhds hx₀.1 hx₀.2))
  rw [Real.ball_eq_Ioo] at hw
  have hw' : ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), x ∈ 𝕀 ∧ φ x ∈ Ioo p q := fun x hx =>
    ⟨Ioo_subset_Icc_self (hw ⟨by linarith [hx.1], by linarith [hx.2]⟩).2, (hw ⟨by linarith [hx.1], by linarith [hx.2]⟩).1⟩
  choose! τ τT w wI u uI e1 e2 e3 e4 using fun x (hx : x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2)) => hs x (hw' x hx).1 (hw' x hx).2
  have hmo : ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), ∀ y ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), x < y → τ x < τ y := by
    intro x hx y hy hxy
    have h1 := hφs (hw' x hx).1 (hw' y hy).1 hxy
    have h2 : u x < u y := lt_of_mul_lt_mul_left (by linarith [e1 x hx, e1 y hy]) hqp.le
    have h3 := hφB (Ioo_subset_Icc_self (uI x hx)) (Ioo_subset_Icc_self (uI y hy)) h2
    rw [← e2 x hx, ← e2 y hy] at h3
    have h4 : w x < w y := not_le.1 fun h => (cM.mono h).not_gt h3
    have h5 : χ (Real.exp (τ x - T)) < χ (Real.exp (τ y - T)) := by
      rw [← e3 x hx, ← e3 y hy]; linarith [mul_lt_mul_of_pos_left h4 htr]
    have h6 : Real.exp (τ x - T) < Real.exp (τ y - T) := not_le.1 fun h => (hχ.mono h).not_gt h5
    linarith [Real.exp_lt_exp.1 h6]
  have hl : x₀ - ε / 2 ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2) := ⟨le_rfl, by linarith⟩
  have hu' : x₀ + ε / 2 ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2) := ⟨by linarith, le_rfl⟩
  have hr' : ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), χ (Real.exp (τ x - T)) ∈ Icc r t := fun x hx => by
    rw [← e3 x hx]; exact lin_mem hrt.le (wI x hx)
  have hval : ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), value (A.run x) = β (τ x) := fun x hx => by rw [← e4 x hx]; rfl
  have key : ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (x₀ - ε / 2) (x₀ + ε / 2)) ∧ StrictMonoOn σ (Icc (x₀ - ε / 2) (x₀ + ε / 2)) ∧
      σ (x₀ - ε / 2) = τ (x₀ - ε / 2) ∧ σ (x₀ + ε / 2) ≤ τ (x₀ + ε / 2) ∧
      ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), β (σ x) = value (A.run x) := by
    refine N28_2Fin.follow_of_subset (α := fun x => value (A.run x)) (β := β) (by linarith) (hmo _ hl _ hu' (by linarith)).le ?_ ?_ ?_ ?_
      (hval _ hl) ?_
    · intro x hx
      have h1 : A.run x ≠ pole := by rw [← e4 x hx]; exact OnePoint.coe_ne_infty _
      exact ((N4_5.continuousAt_value h1).comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
    · exact hβ.cont.mono fun y hy => hy.2.trans (τT _ hu')
    · intro x hx y hy h
      simp only at h
      rw [hval x hx, hval y hy] at h
      exact hA (hw' x hx).1 (hw' y hy).1 (by rw [← e4 x hx, ← e4 y hy, h])
    · intro a ha b hb h
      have hab : ∀ y ∈ Icc (τ (x₀ - ε / 2)) (τ (x₀ + ε / 2)), χ (Real.exp (y - T)) ∈ Icc r t := fun y hy =>
        ⟨(hr' _ hl).1.trans (hχ.mono (Real.exp_le_exp.2 (by linarith [hy.1]))), (hχ.mono (Real.exp_le_exp.2 (by linarith [hy.2]))).trans (hr' _ hu').2⟩
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact absurd h (hinj a b h1 (hb.2.trans (τT _ hu')) (hab a ha) (hab b hb))
      · exact h1
      · exact absurd h.symm (hinj b a h1 (ha.2.trans (τT _ hu')) (hab b hb) (hab a ha))
    · intro x hx
      refine ⟨τ x, ⟨?_, ?_⟩, (hval x hx).symm⟩
      · rcases hx.1.eq_or_lt with h | h
        · rw [h]
        · exact (hmo _ hl _ hx h).le
      · rcases hx.2.eq_or_lt with h | h
        · rw [h]
        · exact (hmo _ hx _ hu' h).le
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := key
  have hσT : ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2), τ (x₀ - ε / 2) ≤ σ x ∧ σ x ≤ τ (x₀ + ε / 2) := fun x hx =>
    ⟨s3 ▸ s2.monotoneOn hl hx hx.1, (s2.monotoneOn hx hu' hx.2).trans s4⟩
  refine ⟨ε / 2, by linarith, σ, ⟨s1, s2, s5⟩, fun x hx => ⟨(hσT x hx).2.trans (τT _ hu'), fun s hs h => ?_⟩⟩
  have hxT := (hσT x hx).2.trans (τT _ hu')
  have m2 : χ (Real.exp (σ x - T)) ∈ Icc r t := ⟨(hr' _ hl).1.trans (hχ.mono (Real.exp_le_exp.2 (by linarith [(hσT x hx).1]))),
    (hχ.mono (Real.exp_le_exp.2 (by linarith [(hσT x hx).2]))).trans (hr' _ hu').2⟩
  rcases lt_or_ge (χ (Real.exp (s - T))) r with h1 | h1
  · refine hdis _ ⟨(hχ.mem (hmem s (hs.le.trans hxT))).1, h1⟩ ?_
    have e5 : pt (β s) = A.run x := by rw [h, s5 x hx, ← e4 x hx]; rfl
    rw [hχ.run _ (hmem s (hs.le.trans hxT)), hPe, e5, N15_1.trace_part _ hp hpq.le hq]
    exact ⟨_, Ioo_subset_Icc_self (hw' x hx).2, hφ.run x (hw' x hx).1⟩
  · exact hinj s (σ x) hs hxT ⟨h1, (hχ.mono (Real.exp_le_exp.2 (by linarith))).trans m2.2⟩ m2 h

/-! ### The path of a stage follows the codes -/

theorem mem_pathT {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : pt (a.η t) ∈ closure half :=
  N40_1Fin.pt_half h ht

/-- **The path of a stage follows the codes of its pieces.** -/
theorem stage_fol {ι : Type} {R : ι → Curve} {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) {y : ℝ} {codes : ℕ → OpenPath}
    (hpc : a.interiorPieces (translate (y : ℂ)) codes) (hR : ∀ i n, ∃ j, codes i n = R j) :
    N47_2Fin.Pie.Fol half (a.path.map (translate (y : ℂ))).run R := by
  have hη : Continuous a.η := h.cont
  have hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} := h.inj.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le
  have hf : Continuous (translate (y : ℂ)) := N5_2.continuous_translate _
  have hfi : InjOn (translate (y : ℂ)) half :=
    (Function.LeftInverse.injective (g := translate (-(y : ℂ))) fun q => congrFun (N15_4Fin.translate_back (y : ℂ)) q).injOn
  have hin : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → translate (y : ℂ) (pt (a.η t)) ∈ half → a.η t ∈ H := fun t _ _ hh => by
    obtain ⟨z, hz, e⟩ := hh
    have e1 : z = a.η t + (y : ℂ) := OnePoint.coe_injective e
    have h1 : 0 < z.im := hz
    show 0 < (a.η t).im
    rw [e1] at h1; simpa using h1
  have key : ∀ {F : ℝ → Sph}, ContinuousOn F 𝕀 → ∀ {τ : ℝ → ℝ≥0}, StrictMonoOn τ (Ioo 0 1) → ContinuousOn τ (Ioo 0 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, (τ s : ℝ≥0∞) < a.life) → (∀ s ∈ Ioo (0 : ℝ) 1, F s = pt (a.η (τ s))) →
      N47_2Fin.Pie.Fol half ((Curve.ofFun F).map (translate (y : ℂ))).run R := fun {F} hF {τ} h1 h2 h3 h4 => by
    rw [N5_2.map_ofFun hF hf]
    exact N47_2Fin.Pie.fol_ofFun (hf.comp_continuousOn hF)
      (N47_2Fin.Pie.fol_strand hη hi hf.continuousOn hfi hpc hR h1 h2 h3 (fun s hs => congrArg _ (h4 s hs)) hin)
  rcases lt_or_eq_of_le (le_top : a.life ≤ ⊤) with ht | ht
  · rw [N59_1Fin.path_seg h hl ht]
    set T := a.life.toNNReal with hT
    have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal ht.ne
    have hT0 : 0 < T := by rw [← ENNReal.coe_lt_coe, hTl]; exact hl
    refine key (F := fun x => pt (a.η ((T : ℝ) * x).toNNReal)) (τ := fun x => ((T : ℝ) * x).toNNReal)
      (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx y hy hxy
      exact (Real.toNNReal_lt_toNNReal_iff (mul_pos hT0 hy.1)).2 (mul_lt_mul_of_pos_left hxy hT0)
    · exact (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [← hTl, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe (mul_pos (NNReal.coe_pos.2 hT0) hx.1).le]
      exact mul_lt_of_lt_one_right hT0 hx.2
  · refine key (F := a.fromTime) (τ := fun x => (x / (1 - x)).toNNReal) (N4_3Start.fromTime_continuousOn h.gen) ?_ ?_ ?_ fun x hx => ?_
    · intro x hx y hy hxy
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      refine (Real.toNNReal_lt_toNNReal_iff (div_pos hy.1 h2)).2 ((div_lt_div_iff₀ h1 h2).2 ?_)
      nlinarith
    · refine continuous_real_toNNReal.comp_continuousOn (continuousOn_id.div (by fun_prop) fun x hx => ?_)
      have := hx.2
      show 1 - x ≠ 0
      linarith
    · intro x _
      rw [ht]; exact ENNReal.coe_lt_top
    · exact ite_eq_left hx.2

/-! ### Rides -/

variable {k θ : ℝ} {b : Steps} {d : ℕ → ℂ} {h : HField}

/-- Near the time `t` the curve `x` runs along `β`, at times where `β` is at a new place; `τ` is the time of `β` which belongs to `t`. -/
def Ride (x β : ℝ → ℂ) (L : Set ℝ) (t τ : ℝ) : Prop :=
  ∃ ε > 0, ∃ σ : ℝ → ℝ, σ t = τ ∧ Fol x β (t - ε) (t + ε) σ ∧ ∀ s ∈ Icc (t - ε) (t + ε), σ s ∈ L ∧ ∀ u < σ s, β u ≠ β (σ s)

theorem Ride.germ {x β : ℝ → ℂ} {L : Set ℝ} {t τ : ℝ} (h : Ride x β L t τ) : N28_4Fin.Germ x β t τ := by
  obtain ⟨ε, hε, σ, e, hF, -⟩ := h; exact ⟨ε, hε, σ, e, hF⟩

theorem Ride.mem {x β : ℝ → ℂ} {L : Set ℝ} {t τ : ℝ} (h : Ride x β L t τ) : τ ∈ L := by
  obtain ⟨ε, hε, σ, rfl, -, h1⟩ := h
  exact (h1 t ⟨by linarith, by linarith⟩).1

/-- **A simple curve which follows the rays rides on them.** -/
theorem rides (hd : ∀ i, d i ∈ H) (hf : ∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k θ b (d i) h)) {A : Curve} (hA : A.Simple)
    (hAc : A.trace ⊆ closure half) (hF : N47_2Fin.Pie.Fol half A.run (rays k θ b d h)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh : A.run t ∈ half) :
    ∃ j τ, Ride (fun x => value (A.run x)) (Xr k θ b (d j) h) (Lv k θ b (d j) h) t τ := by
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhds_iff.1 (inter_mem ((N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (half_open.mem_nhds hh))
    (Ioo_mem_nhds ht.1 ht.2))
  rw [Real.ball_eq_Ioo] at hw
  have hw' : ∀ x ∈ Icc (t - ε / 2) (t + ε / 2), A.run x ∈ half ∧ x ∈ Ioo 0 1 := fun x hx => hw ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have m1 := (hw' (t - ε / 2) ⟨le_rfl, by linarith⟩).2
  have m2 := (hw' (t + ε / 2) ⟨by linarith, le_rfl⟩).2
  obtain ⟨j, r, hr, r', hr', e6, e7⟩ := N47_2Fin.Pie.fol_final hF half_open (fun r v hr hv _ => InjOn.mono (s₂ := 𝕀) (Icc_subset_Icc hr.le hv.le) hA)
    m1.1 (show t - ε / 2 < t + ε / 2 by linarith) m2.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hw' x hx).1)
  obtain ⟨hβ, hg⟩ := N43_2Fin.trk_fine (hf j.1) j.2
  have hid : ∀ B : Curve, B.map id = B := N7_4Fin.map_ident
  have hlow : Iic (Ray.endTime (around hWin (d j.1)) (halfRay k θ b (d j.1) h) j.2) ⊆ Lv k θ b (d j.1) h := fun t ht => ⟨j.2, ht⟩
  have hg' : rays k θ b d h j = hβ.crv := hg
  obtain ⟨δ, hδ, σ, h1, h2⟩ := ride_fresh hβ (f := id) continuousOn_id (injOn_id _)
    (fun τ hτ => subset_closure ⟨_, (N43_2Fin.path_of_fine (hf j.1)).maps (hlow hτ), rfl⟩) (subset_closure ⟨_, hd j.1, rfl⟩)
    hA hAc m1.1.le (show t - ε / 2 < t + ε / 2 by linarith) m2.2.le hr.1 hr'.1 hr'.2
    (by rw [hid, hid, ← hg']; exact e6) (φ := id) (by rw [hid]; exact ⟨continuous_id, monotone_id, rfl, rfl, fun _ _ => rfl⟩) (x₀ := t)
    ht ⟨by show t - ε / 2 < t; linarith, by show t < t + ε / 2; linarith⟩ (fun τ hτ => N61_4Fin.ray_moves (hf j.1) (hlow hτ.le))
    (by rw [hid, hid, ← hg']; exact e7)
  exact ⟨j.1, σ t, δ, hδ, σ, rfl, h1, fun s hs => ⟨hlow (h2 s hs).1, (h2 s hs).2⟩⟩

/-- **A boundary line follows the rays of its field.** -/
theorem line_fol (hk : flowing k) (hb : b.valid) (hd : denseList hWin d) {y : ℝ} (hy : y ∉ (b.changes : Set ℝ)) (hφ : |b.value y + θ * chi k| < lam k) :
    ∀ᵐ h ∂b.law, N47_2Fin.Pie.Fol half (b.line k y θ h).run (rays k θ b d h) := by
  filter_upwards [N43_4Fin.chord_stage hk hb hd hy hφ] with h ⟨v, a, h1, h2, h3, _, h4⟩
  rw [h3]
  exact stage_fol h1 h2 h4 fun i n => ⟨(i, n), rfl⟩

theorem ae_fine (hk : flowing k) (hb : b.valid) (hd : ∀ i, d i ∈ H) (θ : ℝ) :
    ∀ᵐ h ∂b.law, ∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k θ b (d i) h) :=
  ae_all_iff.2 fun i => N43_2Fin.ae_fine_half hk hb (hd i)

end IGBlueprint.Lib.N62_6Fin
