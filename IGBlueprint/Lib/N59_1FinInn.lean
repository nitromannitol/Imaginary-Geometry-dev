import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N43_2FinCtc

/-!
# Node 59.1, step 2: a stretch of a walk is a stretch of a ray, with the direction

`ride`: `A` is a simple curve and a piece of its image is a piece of the image of the code of a ray. Then `A` runs near every inner
time of the piece along the ray, in the same direction.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N61_4Fin (clock_all part_clock lin_mem lin_surj)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam continuousOn_prefixParam)

local notation "𝕀" => unitInterval

/-- The clock of the image of the code of a ray. -/
theorem trk_clock {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (hβ : Trk β z T) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hP : ∀ x ∈ 𝕀, pt (prefixParam β z T x) ∈ closure half) :
    ∃ χ, Clock (hβ.crv.map f) (fun x => f (pt (prefixParam β z T x))) χ := by
  have h1 : hβ.crv = Curve.ofFun (fun x => pt (prefixParam β z T x)) := by
    rw [N1_2.ofFun_eq_ofRaw (q := hβ.raw) fun _ => rfl]; rfl
  obtain ⟨φ, h2⟩ := clock_all (γ := fun x => pt (prefixParam β z T x))
    (OnePoint.continuous_coe.comp_continuousOn (continuousOn_prefixParam hβ.cont hβ.bot))
  have h3 : ContinuousOn (f ∘ hβ.crv.run) 𝕀 := hf.comp (N5_2Fin.continuousOn_run _) fun u hu => by
    rw [h1]
    obtain ⟨x, hx, rfl⟩ := h2.surj hu
    rw [h2.run x hx]; exact hP x hx
  obtain ⟨ψ, h4⟩ := clock_all h3
  refine ⟨ψ ∘ φ, h4.cont.comp h2.cont, h4.mono.comp h2.mono, by simp [h2.zero, h4.zero], by simp [h2.one, h4.one], fun x hx => ?_⟩
  show (Curve.ofFun (f ∘ hβ.crv.run)).run (ψ (φ x)) = _
  rw [h4.run _ (h2.mem hx)]
  show f (hβ.crv.run (φ x)) = _
  rw [h1, h2.run x hx]

/-- The clock of an injective function is strictly monotone. -/
theorem clock_strict {c : Curve} {γ : ℝ → Sph} {φ : ℝ → ℝ} (h : Clock c γ φ) (hi : InjOn γ 𝕀) : StrictMonoOn φ 𝕀 := fun x hx y hy hxy =>
  (h.mono hxy.le).lt_of_ne fun e => hxy.ne (hi hx hy (by rw [← h.run x hx, ← h.run y hy, e]))

/-- **A simple curve rides on the ray.** -/
theorem ride {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (hβ : Trk β z T) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) (hG : ∀ τ ≤ T, pt (β τ) ∈ closure half) (hz : pt z ∈ closure half) {A : Curve} (hA : A.Simple)
    (hAc : A.trace ⊆ closure half) {p q r t : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ 1)
    (heq : (hβ.crv.map f).part r t = (A.map f).part p q) {φ : ℝ → ℝ} (hφ : Clock (A.map f) (f ∘ A.run) φ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : φ x₀ ∈ Ioo p q) (hloc : ∀ τ < T, ∀ᶠ τ' in 𝓝[>] τ, β τ' ≠ β τ) :
    ∃ τ ≤ T, Germ (fun x => value (A.run x)) β x₀ τ := by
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
  refine ⟨σ x₀, ?_, ε / 2, by linarith, σ, rfl, s1, s2, s5⟩
  exact (s2.monotoneOn ⟨by linarith, by linarith⟩ hu' (by linarith)).trans (s4.trans (τT _ hu'))

end IGBlueprint.Lib.N59_1Fin
