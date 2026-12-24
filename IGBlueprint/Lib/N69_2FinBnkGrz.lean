import IGBlueprint.Lib.N69_2FinBnkMsq
import IGBlueprint.Lib.N69_2FinTie
import IGBlueprint.Lib.N69_2FinBnkGo
import IGBlueprint.Lib.N40_4FinArg

/-!
# Node 69.2, `BankStep`: the outward chart of a copy near a free real point

`miV`: the inverse of the coordinate change `Rm`. **`exists_mov`**: near a real point which is sent off the slit, the outward chart `toO` of the copy is the inverse of a map `M`
as in `Mov`. The argument of `M` is the argument of `toO` with the other sign, up to the number `turnN` of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Tip Over real_of real_mem trans_eq trans_real trans_diff trans_inj trans_mem trans_mono trans_lift ball_conj)
open IGBlueprint.Lib.N59_2Fin (hf isOpen_uh)
open IGBlueprint.Lib.N69_3Fin (toO)
open QuantumZipper (Hbar)

variable {a : Arrival} {i : ℕ} {y v x : ℝ} {z : ℂ}

/-- The inverse of the coordinate change of a copy. -/
def miV (a : Arrival) (i : ℕ) (z : ℂ) : ℂ :=
  if i = a.index.natAbs then z - srcV a i else gapV a i * (z - srcV a i) / (gapV a i - (z - srcV a i))

/-- The point `z` is not the image of the pole. -/
def okV (a : Arrival) (i : ℕ) (z : ℂ) : Prop := i = a.index.natAbs ∨ (gapV a i : ℂ) - (z - srcV a i) ≠ 0

theorem rm_mi (hg : gapV a i ≠ 0) (h : okV a i z) : Rm a i (pt (miV a i z)) = pt z := by
  have hg' : (gapV a i : ℂ) ≠ 0 := by exact_mod_cast hg
  unfold Rm miV
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]
    show pt (z - srcV a i + srcV a i) = _
    rw [sub_add_cancel]
  · have h0 := h.resolve_left hi
    simp only [ite_eq_right hi]
    show translate _ (targetMap _ (pt _)) = _
    have hne : (gapV a i : ℂ) * (z - srcV a i) / (gapV a i - (z - srcV a i)) ≠ -gapV a i := fun e => by
      rw [div_eq_iff h0] at e
      exact hg' (mul_self_eq_zero.1 (by linear_combination e))
    have h1 : (gapV a i : ℂ) + gapV a i * (z - srcV a i) / (gapV a i - (z - srcV a i)) ≠ 0 := fun e => hne (by linear_combination e)
    rw [N44_2Fin.target_pt hne]
    show pt (_ + (srcV a i : ℂ)) = _
    congr 1
    have h2 : (gapV a i : ℂ) + gapV a i * (z - srcV a i) / (gapV a i - (z - srcV a i)) = gapV a i * gapV a i / (gapV a i - (z - srcV a i)) := by
      field_simp; ring
    rw [h2]; field_simp; ring

theorem coord_mi (hg : gapV a i ≠ 0) (h : okV a i z) : localCoord (Rm a i) (miV a i z) = z := by
  show value (Rm a i (pt (miV a i z))) = z
  rw [rm_mi hg h]; rfl

theorem ok_up (hz : z ∈ H) : okV a i z := Or.inr fun h => by
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at h1
  have : 0 < z.im := hz
  linarith

theorem mi_up (hg : gapV a i ≠ 0) (hz : z ∈ H) : miV a i z ∈ H := by
  have hm := Rm_mob hg (i := i)
  obtain ⟨q, hq, h1⟩ := hm.half.surjOn (N6_6.pt_mem_half hz)
  have h2 := hm.bij.1 (h1.trans (rm_mi hg (ok_up (a := a) (i := i) hz)).symm)
  exact N6_6.mem_of_pt_mem_half (h2 ▸ hq)

theorem mi_diff (h : okV a i z) : DifferentiableAt ℂ (miV a i) z := by
  unfold miV
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; fun_prop
  · simp only [ite_eq_right hi]
    have h0 := h.resolve_left hi
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) h0

theorem ok_real : okV a i (v : ℂ) ↔ i = a.index.natAbs ∨ gapV a i - (v - srcV a i) ≠ 0 := by
  unfold okV; norm_cast

theorem mi_real (v : ℝ) : miV a i (v : ℂ) = ((miV a i v).re : ℂ) := by
  have : ∃ r : ℝ, miV a i (v : ℂ) = r := by
    unfold miV; split_ifs
    · exact ⟨v - srcV a i, by push_cast; ring⟩
    · exact ⟨gapV a i * (v - srcV a i) / (gapV a i - (v - srcV a i)), by push_cast; ring⟩
  obtain ⟨r, hr⟩ := this
  rw [hr, Complex.ofReal_re]

theorem im_mi (hg : gapV a i ≠ 0) (h : okV a i (v : ℂ)) : fin a i (miV a i v).re ∧ imR a i (miV a i v).re = v := by
  have h1 := rm_mi hg h
  rw [mi_real] at h1
  obtain ⟨h2, h3⟩ := fin_of (v := v) h1
  exact ⟨h2, h3.symm⟩

theorem mi_im (hg : gapV a i ≠ 0) (h : fin a i y) : okV a i (imR a i y : ℂ) ∧ (miV a i (imR a i y : ℂ)).re = y := by
  have hok : okV a i (imR a i y : ℂ) := by
    rw [ok_real]
    by_cases hi : i = a.index.natAbs
    · exact Or.inl hi
    · right
      have h0 : gapV a i + y ≠ 0 := fun h1 => h.resolve_left hi (by linarith)
      have h1 : gapV a i - (imR a i y - srcV a i) = gapV a i * gapV a i / (gapV a i + y) := by
        unfold imR; rw [ite_eq_right hi, add_sub_cancel_right]; field_simp; ring
      rw [h1]; exact div_ne_zero (mul_ne_zero hg hg) h0
  refine ⟨hok, ?_⟩
  have h1 := rm_mi hg hok
  rw [mi_real] at h1
  exact N43_3Fin.realPt_injective ((Rm_mob hg).bij.1 (h1.trans (Rm_real h).symm))

theorem mi_mono {v w : ℝ} (hg : gapV a i ≠ 0) (hvw : v < w) (h : i = a.index.natAbs ∨ 0 < (gapV a i - (v - srcV a i)) * (gapV a i - (w - srcV a i))) :
    (miV a i v).re < (miV a i w).re := by
  by_cases hi : i = a.index.natAbs
  · unfold miV; simp only [ite_eq_left hi]; simpa using hvw
  · have h0 := h.resolve_left hi
    have hf : ∀ v : ℝ, (miV a i v).re = gapV a i * (v - srcV a i) / (gapV a i - (v - srcV a i)) := fun v => by
      have : miV a i (v : ℂ) = ((gapV a i * (v - srcV a i) / (gapV a i - (v - srcV a i)) : ℝ) : ℂ) := by
        unfold miV; rw [ite_eq_right hi]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hf, hf]
    have h1 : gapV a i - (v - srcV a i) ≠ 0 := fun h => by rw [h, zero_mul] at h0; exact lt_irrefl _ h0
    have h2 : gapV a i - (w - srcV a i) ≠ 0 := fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0
    have h3 : gapV a i * (w - srcV a i) / (gapV a i - (w - srcV a i)) - gapV a i * (v - srcV a i) / (gapV a i - (v - srcV a i)) =
        gapV a i ^ 2 * (w - v) / ((gapV a i - (v - srcV a i)) * (gapV a i - (w - srcV a i))) := by field_simp; ring
    have h4 : 0 < gapV a i ^ 2 * (w - v) / ((gapV a i - (v - srcV a i)) * (gapV a i - (w - srcV a i))) := div_pos (mul_pos (by positivity) (by linarith)) h0
    linarith

/-- The number of turns is constant near a point which is not sent to the pole. -/
theorem turn_near (h : fin a i y) : ∀ᶠ y' in 𝓝 y, turnN a i y' = turnN a i y := by
  by_cases hi : i = a.index.natAbs
  · exact Eventually.of_forall fun y' => by unfold turnN; simp only [ite_eq_left hi]
  · have h0 : y + gapV a i ≠ 0 := fun h1 => h.resolve_left hi (by linarith)
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [gt_mem_nhds (show y < -gapV a i by linarith)] with y' hy'
      have e1 : ¬ 0 < y' + gapV a i := by linarith
      have e2 : ¬ 0 < y + gapV a i := by linarith
      have e3 : y' + gapV a i < 0 := by linarith
      unfold turnN; simp only [e1, e2, e3, h]
    · filter_upwards [lt_mem_nhds (show -gapV a i < y by linarith)] with y' hy'
      have e1 : 0 < y' + gapV a i := by linarith
      have e2 : ¬ y' + gapV a i < 0 := by linarith
      have e3 : ¬ y + gapV a i < 0 := by linarith
      unfold turnN; simp only [e1, e2, e3, h]

/-- **The outward chart near a free real point.** -/
theorem exists_mov (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hf : fin a i y) (hout : imR a i y ∉ Icc (a.port .left) (a.port .right)) :
    ∃ (y₀ : ℝ) (M : ℂ → ℂ) (η : ℂ → ℝ) (ρ : ℝ), 0 < ρ ∧ toO a i (realPt y) = realPt y₀ ∧ Mov M η y₀ ρ ∧ (M y₀).re = y ∧
      (∀ z ∈ ball (y₀ : ℂ) ρ, z ∈ Hbar → toO a i (pt (M z)) = pt z) ∧
      (∀ z ∈ ball (y₀ : ℂ) ρ ∩ H, η z = fullTurn * turnN a i y - (a.stem.hydroArg (localCoord (Rm a i) (M z)) + alp a i (M z))) ∧
      ∀ x : ℝ, (x : ℂ) ∈ ball (y₀ : ℂ) ρ → fin a i (M x).re ∧ imR a i (M x).re ∉ Icc (a.port .left) (a.port .right) ∧ turnN a i (M x).re = turnN a i y := by
  have hm : a.port .left < a.port .right := hz.mid.1.trans hz.mid.2
  set v₀ := imR a i y with hv₀
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, v₀ - a.port σ ∈ σ.ray := by
    rcases not_and_or.1 hout with h | h
    · exact ⟨.left, show 0 < (-1 : ℝ) * _ by linarith [not_le.1 h]⟩
    · exact ⟨.right, show 0 < (1 : ℝ) * _ by linarith [not_le.1 h]⟩
  have hB := port_tip hz σ
  set fB := fun v : ℂ => N59_2Fin.hf a.stem (a.port σ + v) with hfB
  set θB := fun v : ℂ => a.stem.hydroArg (a.port σ + v) with hθB
  set v₁ := v₀ - a.port σ with hv₁
  have hfree := hB.free v₁ hσ
  obtain ⟨-, h1, -⟩ := hB.free_real hfree
  set y₀ := (fB v₁).re with hy₀
  have e1 : fB v₁ = (y₀ : ℂ) := real_of h1
  have hfr : ∀ t : ℝ, a.stem.hydroChart (realPt t) = pt (N59_2Fin.hf a.stem t) := fun t => hz.f_real t
  have hO : toO a i (realPt y) = realPt y₀ := by
    show a.stem.hydroChart (Rm a i (realPt y)) = _
    rw [Rm_real hf, hfr, ← hv₀]
    have : (v₀ : ℂ) = a.port σ + (v₁ : ℂ) := by rw [hv₁]; push_cast; ring
    rw [this]; exact congrArg pt e1
  obtain ⟨ε, hε, hb⟩ := hB.half_disk e1 (e1 ▸ hfree)
  have hid := N28_2P2.plate_id
  have hOv : Over (fun z => z) fB (ball (y₀ : ℂ) ε) := by
    refine ⟨isOpen_ball, fun z hz => ball_conj hz, fun z hz hz' => hb ⟨hz, hz'⟩, fun v _ => ?_⟩
    rintro ⟨z, hz, he⟩
    have h1 : 0 < (fB z).im := hB.plate.up hz
    rw [he] at h1; simp at h1
  set τ := N59_1Fin.trans (fun z => z) fB with hτ
  have hyb : (y₀ : ℂ) ∈ ball (y₀ : ℂ) ε := mem_ball_self hε
  have hd := trans_diff hid hB.plate hOv
  have τr : ∀ x : ℝ, (x : ℂ) ∈ ball (y₀ : ℂ) ε → τ x = ((τ x).re : ℂ) := fun x hx => real_of (trans_real hid hB.plate hOv hx)
  have τe : ∀ z ∈ ball (y₀ : ℂ) ε, z ∈ Hbar → fB (τ z) = z := fun z hz hz' => trans_eq hid hB.plate hOv hz hz'
  have hτ0 : (τ y₀).re = v₁ := by
    have h2 := τe y₀ hyb (real_mem y₀)
    have h3 := hB.single (z := (((τ y₀).re : ℝ) : ℂ)) (w := v₁) (real_mem _) (real_mem _) (by rw [← τr y₀ hyb, h2, e1]) (by rw [← τr y₀ hyb, h2, ← e1]; exact hfree)
    exact Complex.ofReal_injective h3
  set N : ℂ → ℂ := fun z => a.port σ + τ z with hN
  have Nr : ∀ x : ℝ, (x : ℂ) ∈ ball (y₀ : ℂ) ε → N x = ((a.port σ + (τ x).re : ℝ) : ℂ) := fun x hx => by
    show (a.port σ : ℂ) + τ x = _; rw [τr x hx]; push_cast; simp
  have N0 : a.port σ + (τ y₀).re = v₀ := by rw [hτ0, hv₁]; ring
  have hok0 := (mi_im hg hf).1
  -- a smaller disc
  have cτ : ContinuousAt τ (y₀ : ℂ) := (hd.differentiableAt (isOpen_ball.mem_nhds hyb)).continuousAt
  have cN : ContinuousAt N (y₀ : ℂ) := continuousAt_const.add cτ
  have cM : ContinuousAt (fun z => miV a i (N z)) (y₀ : ℂ) := by
    refine ContinuousAt.comp (g := miV a i) ?_ cN
    rw [Nr y₀ hyb, N0]; exact (mi_diff hok0).continuousAt
  have M0 : (miV a i (N y₀)).re = y := by rw [Nr y₀ hyb, N0]; exact (mi_im hg hf).2
  have ev1 : ∀ᶠ z : ℂ in 𝓝 (y₀ : ℂ), 0 < σ.sign * (τ z).re := by
    have : ContinuousAt (fun z => σ.sign * (τ z).re) (y₀ : ℂ) := continuousAt_const.mul (Complex.continuous_re.continuousAt.comp cτ)
    exact this.eventually (lt_mem_nhds (show 0 < σ.sign * (τ y₀).re by rw [hτ0]; exact hσ))
  have ev2 : ∀ᶠ z : ℂ in 𝓝 (y₀ : ℂ), i = a.index.natAbs ∨ 0 < (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((N z).re - srcV a i)) := by
    by_cases hi : i = a.index.natAbs
    · exact Eventually.of_forall fun _ => Or.inl hi
    · have : ContinuousAt (fun z => (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((N z).re - srcV a i))) (y₀ : ℂ) :=
        continuousAt_const.mul (continuousAt_const.sub ((Complex.continuous_re.continuousAt.comp cN).sub continuousAt_const))
      refine (this.eventually (lt_mem_nhds ?_)).mono fun _ h => Or.inr h
      show 0 < (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((N y₀).re - srcV a i))
      rw [Nr y₀ hyb, N0, Complex.ofReal_re]
      exact mul_self_pos.2 ((ok_real.1 hok0).resolve_left hi)
  have ev3 : ∀ᶠ z : ℂ in 𝓝 (y₀ : ℂ), turnN a i (miV a i (N z)).re = turnN a i y := by
    have : ContinuousAt (fun z => (miV a i (N z)).re) (y₀ : ℂ) := Complex.continuous_re.continuousAt.comp cM
    have h2 : ∀ᶠ y' in 𝓝 (miV a i (N y₀)).re, turnN a i y' = turnN a i y := by rw [M0]; exact turn_near hf
    exact Tendsto.eventually (f := fun z => (miV a i (N z)).re) this h2
  obtain ⟨ρ₀, hρ₀, hbb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and ev3))
  set ρ := min ρ₀ ε with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ hε
  have hs : ball (y₀ : ℂ) ρ ⊆ ball (y₀ : ℂ) ε := ball_subset_ball (min_le_right _ _)
  replace hbb := fun z (h : z ∈ ball (y₀ : ℂ) ρ) => hbb z (ball_subset_ball (min_le_left _ _) h)
  have okR : ∀ x : ℝ, (x : ℂ) ∈ ball (y₀ : ℂ) ρ → okV a i (N x) := fun x hx => by
    have h2 := (hbb x hx).2.1
    rw [Nr x (hs hx)] at h2 ⊢
    rw [ok_real]; rw [Complex.ofReal_re] at h2
    exact h2.imp id fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  have NH : ∀ z ∈ ball (y₀ : ℂ) ρ, z ∈ H → N z ∈ H := fun z hz hz' => by
    have := trans_mem hOv (hs hz) hz'
    show 0 < ((a.port σ : ℂ) + τ z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact this
  have okA : ∀ z ∈ ball (y₀ : ℂ) ρ, okV a i (N z) := fun z hz => by
    by_contra hn
    unfold okV at hn; push Not at hn
    -- a point which is sent to a real number is real
    have h2 : (N z).im = 0 := by
      have := congrArg Complex.im hn.2
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this; linarith
    have h3 : (τ z).im = 0 := by
      have h4 : (N z).im = (τ z).im := by show ((a.port σ : ℂ) + τ z).im = _; rw [Complex.add_im, Complex.ofReal_im, zero_add]
      rw [← h4]; exact h2
    rcases (hbb z hz).2.1 with h4 | h4
    · exact hn.1 h4
    · have h5 := congrArg Complex.re hn.2
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h5
      rw [h5, mul_zero] at h4; exact lt_irrefl _ h4
  have hdM : ∀ z ∈ ball (y₀ : ℂ) ρ, DifferentiableAt ℂ (fun z => miV a i (N z)) z := fun z hz =>
    (mi_diff (okA z hz)).comp z ((differentiableAt_const _).add (hd.differentiableAt (isOpen_ball.mem_nhds (hs hz))))
  have hback : ∀ z ∈ ball (y₀ : ℂ) ρ, localCoord (Rm a i) (miV a i (N z)) = N z := fun z hz => coord_mi hg (okA z hz)
  refine ⟨y₀, fun z => miV a i (N z), fun z => fullTurn * turnN a i y - (a.stem.hydroArg (localCoord (Rm a i) (miV a i (N z))) + alp a i (miV a i (N z))), ρ, hρ0, hO,
    ⟨fun z hz => (hdM z hz).differentiableWithinAt, ?_, fun z hz hz' => mi_up hg (NH z hz hz'), ?_, ?_, ?_, ?_⟩, M0, ?_, fun _ _ => rfl, ?_⟩
  · intro z hz w hw e
    have h2 : N z = N w := by rw [← hback z hz, ← hback w hw]; exact congrArg _ e
    exact trans_inj hid hB.plate hOv (hs hz) (hs hw) (add_left_cancel h2)
  · intro x hx
    show (miV a i (N x)).im = 0
    rw [Nr x (hs hx), mi_real, Complex.ofReal_im]
  · intro v w hv hw hvw
    show (miV a i (N v)).re < (miV a i (N w)).re
    have h2 := (hbb v hv).2.1
    have h3 := (hbb w hw).2.1
    rw [Nr v (hs hv), Complex.ofReal_re] at h2
    rw [Nr w (hs hw), Complex.ofReal_re] at h3
    rw [Nr v (hs hv), Nr w (hs hw)]
    have hI : ∀ {x : ℝ}, (x : ℂ) ∈ ball (y₀ : ℂ) ε → x ∈ Ioo (y₀ - ε) (y₀ + ε) := fun {x} hx => by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 := trans_mono hid hB.plate hOv (x := y₀) subset_rfl (hI (hs hv)) (hI (hs hw)) hvw
    have h4 : (τ v).re < (τ w).re := h4
    refine mi_mono hg (by linarith) ?_
    by_cases hi : i = a.index.natAbs
    · exact Or.inl hi
    · right
      have h5 := mul_pos (h2.resolve_left hi) (h3.resolve_left hi)
      have h6 : 0 < (gapV a i - (v₀ - srcV a i)) ^ 2 := by
        have := (ok_real.1 hok0).resolve_left hi; positivity
      refine pos_of_mul_pos_right (a := (gapV a i - (v₀ - srcV a i)) ^ 2) ?_ h6.le
      calc _ < _ := h5
        _ = _ := by ring
  · have hU : IsOpen (ball (y₀ : ℂ) ρ ∩ H) := isOpen_ball.inter isOpen_uh
    have hMH : MapsTo (fun z => miV a i (N z)) (ball (y₀ : ℂ) ρ ∩ H) H := fun z hz => mi_up hg (NH z hz.1 hz.2)
    have c1 : ContinuousOn (fun z => miV a i (N z)) (ball (y₀ : ℂ) ρ ∩ H) := fun z hz => (hdM z hz.1).continuousAt.continuousWithinAt
    have hA := (N63_6Fin.slit_lift hz).1.1
    refine ⟨continuousOn_const.sub (((slit_arg hz hg).1).comp c1 hMH), fun z hz' => ?_⟩
    have h2 : localCoord (toO a i) ∘ (fun z => miV a i (N z)) =ᶠ[𝓝 z] fun z => z := by
      filter_upwards [hU.mem_nhds hz'] with w hw
      show localCoord (toO a i) (miV a i (N w)) = w
      rw [(toO_pt hz hg (hMH hw)).2]
      show N59_2Fin.hf a.stem (localCoord (Rm a i) (miV a i (N w))) = w
      rw [hback w hw.1]
      exact τe w (hs hw.1) (N59_1Fin.H_sub hw.2)
    have c2 := toO_conf (i := i) hz hg
    have e3 : EqOn (localCoord (toO a i)) (N59_2Fin.hf a.stem ∘ localCoord (Rm a i)) H := fun z hz' => (toO_pt hz hg hz').2
    have h3 := (N43_4Fin.lift_congr (slit_arg (i := i) hz hg) e3).2 _ (hMH hz')
    have h4 := h2.deriv_eq
    have d2 : DifferentiableAt ℂ (localCoord (toO a i)) (miV a i (N z)) := (c2.hol.congr e3).differentiableAt (isOpen_uh.mem_nhds (hMH hz'))
    rw [deriv_comp z d2 (hdM z hz'.1), deriv_id''] at h4
    have h5 : ArgOf (fullTurn * turnN a i y) (1 : ℂ) := by
      have := WindSwap.argOf_add_turn (x := 0) (ζ := (1 : ℂ)) ⟨one_ne_zero, by simp [cis]⟩ (turnN a i y)
      rw [zero_add, mul_comm] at this; exact this
    exact N40_4Fin.argOf_div (by rw [h4]; exact h5) h3
  · intro v hv
    have hv' := hs hv
    have h2 : (τ v).re ∈ σ.ray := (hbb v hv).1
    have nz : (τ v).re ≠ 0 := fun h => by rw [h] at h2; exact absurd (show (0 : ℝ) < σ.sign * 0 from h2) (by simp)
    have h3 := hB.flat _ nz (hB.free _ h2)
    have hin : ∀ᶠ z in 𝓝[H] (v : ℂ), z ∈ ball (y₀ : ℂ) ρ ∩ H := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hv)] with z h h'; exact ⟨h', h⟩
    have t1 : Tendsto τ (𝓝[H] (v : ℂ)) (𝓝[H] (((τ v).re : ℝ) : ℂ)) := by
      rw [← τr v hv']
      refine tendsto_nhdsWithin_iff.2 ⟨(hd.differentiableAt (isOpen_ball.mem_nhds hv')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hin] with z hz; exact trans_mem hOv (hs hz.1) hz.2
    have h4 := h3.comp t1
    obtain ⟨k1, k2⟩ := im_mi hg (Nr v hv' ▸ okR v hv)
    have t2 : Tendsto (fun z => miV a i (N z)) (𝓝[H] (v : ℂ)) (𝓝[H] (((miV a i (N v)).re : ℝ) : ℂ)) := by
      have e : (((miV a i (N v)).re : ℝ) : ℂ) = miV a i (N v) := by rw [Nr v hv', ← mi_real]
      rw [e]
      refine tendsto_nhdsWithin_iff.2 ⟨(hdM v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hin] with z hz; exact mi_up hg (NH z hz.1 hz.2)
    rw [← Nr v hv'] at k1 k2
    have h5 := (alp_lim hg k1).comp t2
    rw [(hbb v hv).2.2] at h5
    have h6 := (tendsto_const_nhds (x := fullTurn * (turnN a i y : ℝ))).sub (h4.add h5)
    rw [zero_add, sub_self] at h6
    refine h6.congr' ?_
    filter_upwards [hin] with z hz
    show _ - (a.stem.hydroArg (a.port σ + τ z) + alp a i (miV a i (N z))) = _ - (a.stem.hydroArg (localCoord (Rm a i) (miV a i (N z))) + _)
    rw [hback z hz.1]
  · intro z hz' hzb
    show a.stem.hydroChart (Rm a i (pt (miV a i (N z)))) = pt z
    rw [rm_mi hg (okA z hz')]
    have hNb : 0 ≤ (N z).im := by
      rcases eq_or_lt_of_le (show 0 ≤ z.im from hzb) with h | h
      · have : z = ((z.re : ℝ) : ℂ) := real_of h.symm
        rw [this] at hz' ⊢
        rw [Nr _ (hs hz'), Complex.ofReal_im]
      · exact (NH z hz' h).le
    rw [hz.f_pt hNb]
    exact congrArg pt (τe z (hs hz') hzb)
  · intro x hx
    have h2 := (hbb x hx)
    obtain ⟨k1, k2⟩ := im_mi hg (Nr x (hs hx) ▸ okR x hx)
    rw [← Nr x (hs hx)] at k1 k2
    refine ⟨k1, ?_, h2.2.2⟩
    show imR a i (miV a i (N x)).re ∉ _
    rw [k2]
    have h3 : 0 < σ.sign * (τ x).re := h2.1
    cases σ
    · have h3 : 0 < (-1 : ℝ) * (τ x).re := h3
      exact fun h => absurd h.1 (not_le.2 (by linarith))
    · have h3 : 0 < (1 : ℝ) * (τ x).re := h3
      exact fun h => absurd h.2 (not_le.2 (by linarith))

end IGBlueprint.Lib.N69_2Fin
