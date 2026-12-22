import IGBlueprint.Lib.N11_1RepConvLog
import IGBlueprint.Lib.N11_1RepConvHid

/-! # Node 11.1, `Conv`: the limit of the angle at a moving marker -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_1Rep

/-- A limit of angles: harmonic, with boundary values off a finite set. -/
structure AngLim (A : ℂ → ℝ) (E : Finset ℝ) (g : ℝ → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd A QuantumZipper.H
  lim : ∀ x : ℝ, x ∉ E → Tendsto A (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (g x))

theorem angLim_const (c : ℝ) : AngLim (fun _ => c) ∅ fun _ => c :=
  ⟨fun _ _ => InnerProductSpace.harmonicAt_const c, fun _ _ => tendsto_const_nhds⟩

theorem angLim_arg (r : ℝ) : AngLim (fun z => (z - r).arg) {r} fun x => if r < x then 0 else Real.pi := by
  refine ⟨harm_arg r, fun x hx => ?_⟩
  rcases lt_or_gt_of_ne (fun e => hx (Finset.mem_singleton.2 e) : x ≠ r) with h | h
  · rw [ite_eq_right h.not_gt]; exact tendsto_arg_right h
  · rw [ite_eq_left h]; exact tendsto_arg_left h

theorem arg_pos_mul (p : ℂ) {c : ℝ} (hc : 0 < c) : (p / c).arg = p.arg := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hc)]

variable {ι : Type*} {F : Filter ι}

theorem arg_far_left {X : Type*} {G : Filter X} {f : X → ℂ} {y : ℂ} {q : X → ℝ} (hf : Tendsto f G (𝓝 y))
    (hq : Tendsto q G atBot) : Tendsto (fun s => (f s - q s).arg) G (𝓝 0) := by
  have h1 : Tendsto (fun s => ((-q s : ℝ) : ℂ)⁻¹) G (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp hq))
    rw [Complex.ofReal_zero] at this
    exact this.congr fun s => by simp [Function.comp]
  have h2 : Tendsto (fun s => f s * ((-q s : ℝ) : ℂ)⁻¹ + 1) G (𝓝 1) := by
    simpa using (hf.mul h1).add_const 1
  have h3 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h2
  rw [Complex.arg_one] at h3
  refine h3.congr' ?_
  filter_upwards [hq.eventually_lt_atBot 0] with s hs
  have h4 : 0 < -q s := neg_pos.2 hs
  rw [Function.comp, ← arg_pos_mul (f s - q s) h4]
  congr 1
  have : ((-q s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4.ne'
  field_simp
  push_cast; ring

theorem arg_far_right {X : Type*} {G : Filter X} {f : X → ℂ} {y : ℂ} {q : X → ℝ} (hf : Tendsto f G (𝓝 y))
    (hi : ∀ᶠ s in G, 0 < (f s).im) (hq : Tendsto q G atTop) : Tendsto (fun s => (f s - q s).arg) G (𝓝 Real.pi) := by
  have h1 := (arg_far_left (hf.neg) (tendsto_neg_atTop_atBot.comp hq)).add_const Real.pi
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hi] with s hs
  have h2 : 0 < (f s - q s).im := by simpa using hs
  have h3 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos h2
  rw [show -(f s - (q s : ℂ)) = -f s - ((-q s : ℝ) : ℂ) by push_cast; ring] at h3
  simp only [Function.comp]
  rw [h3]; ring

theorem marker_lim [F.NeBot] {N : ι → ℂ → ℂ} {Y : ℂ → ℂ} {O : Set ℂ} (hN : TendstoLocallyUniformlyOn N Y F O)
    (hY : ContinuousOn Y O) (hYm : MapsTo Y O QuantumZipper.H) (him : ∀ᶠ s in F, ∀ y ∈ O, 0 < (N s y).im)
    {q : ι → ℝ} {z : ℂ} (hz : z ∈ O) {φ : ℝ} (hφ : Tendsto (fun s => (N s z - q s).arg) F (𝓝 φ)) :
    ∃ A E g, AngLim A E g ∧ TendstoLocallyUniformlyOn (fun s y => (N s y - q s).arg) (fun y => A (Y y)) F O := by
  have hy : 0 < (Y z).im := hYm hz
  have hNz := hN.tendsto_at hz
  have hθ : ∀ᶠ s in F, (N s z - q s).arg ∈ Ioo 0 Real.pi := by
    filter_upwards [him] with s hs
    have h1 : 0 < (N s z - q s).im := by simpa using hs z hz
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩
    exact h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have hq : ∀ᶠ s in F, (N s z).re - q s = (N s z).im * Real.cos (N s z - q s).arg * (Real.sin (N s z - q s).arg)⁻¹ := by
    filter_upwards [hθ] with s hs
    have h1 := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have h2 : (N s z).im = ‖N s z - q s‖ * Real.sin (N s z - q s).arg := by
      rw [Complex.norm_mul_sin_arg]; simp
    have h3 : (N s z).re - q s = ‖N s z - q s‖ * Real.cos (N s z - q s).arg := by
      rw [Complex.norm_mul_cos_arg]; simp
    rw [h3, h2]; field_simp
  have hcs := ((Complex.continuous_im.tendsto _).comp hNz).mul ((Real.continuous_cos.tendsto φ).comp hφ)
  have hsn := (Real.continuous_sin.tendsto φ).comp hφ
  have hsp : ∀ᶠ s in F, 0 < Real.sin (N s z - q s).arg := hθ.mono fun s hs => Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hφI : φ ∈ Icc 0 Real.pi := isClosed_Icc.mem_of_tendsto hφ (hθ.mono fun s hs => Ioo_subset_Icc_self hs)
  have hre := (Complex.continuous_re.tendsto _).comp hNz
  have hqe : ∀ s, q s = (N s z).re - ((N s z).re - q s) := fun s => by ring
  have hj := fun x (hx : x ∈ O) => cc_of hN hY hx
  have hji : ∀ x ∈ O, ∀ᶠ p : ι × ℂ in F ×ˢ 𝓝[O] x, 0 < (N p.1 p.2).im := fun x hx => by
    filter_upwards [prod_mem_prod him self_mem_nhdsWithin] with p hp using hp.1 p.2 hp.2
  have hinv : Real.sin φ = 0 → Tendsto (fun s => (Real.sin (N s z - q s).arg)⁻¹) F atTop := fun h => by
    rw [h] at hsn
    have h1 : Tendsto (fun s => Real.sin (N s z - q s).arg) F (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hsn, hsp⟩
    exact h1.inv_tendsto_nhdsGT_zero
  rcases hφI.1.eq_or_lt with h0 | h0
  · have h1 : Tendsto (fun s => (N s z).re - q s) F atTop := by
      refine Tendsto.congr' (hq.mono fun s hs => hs.symm) ?_
      refine Tendsto.pos_mul_atTop (by rw [← h0, Real.cos_zero, mul_one]; exact hy) hcs (hinv (by rw [← h0, Real.sin_zero]))
    have h2 : Tendsto q F atBot := by
      refine Tendsto.congr (fun s => (hqe s).symm) ?_
      exact hre.add_atBot (tendsto_neg_atTop_atBot.comp h1)
    exact ⟨_, _, _, angLim_const 0, of_cc continuousOn_const fun x hx => arg_far_left (hj x hx) (h2.comp tendsto_fst)⟩
  rcases hφI.2.eq_or_lt with h3 | h3
  · have h1 : Tendsto (fun s => (N s z).re - q s) F atBot := by
      refine Tendsto.congr' (hq.mono fun s hs => hs.symm) ?_
      refine Tendsto.neg_mul_atTop (by rw [h3, Real.cos_pi]; show (Y z).im * -1 < 0; linarith) hcs
        (hinv (by rw [h3, Real.sin_pi]))
    have h2 : Tendsto q F atTop := by
      refine Tendsto.congr (fun s => (hqe s).symm) ?_
      exact hre.add_atTop (tendsto_neg_atBot_atTop.comp h1)
    exact ⟨_, _, _, angLim_const Real.pi, of_cc continuousOn_const fun x hx =>
      arg_far_right (hj x hx) (hji x hx) (h2.comp tendsto_fst)⟩
  · have hs0 : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 h3).ne'
    have h1 := (hre.sub (Tendsto.congr' (hq.mono fun s hs => hs.symm) (hcs.mul (hsn.inv₀ hs0)))).congr fun s => (hqe s).symm
    set r := (Y z).re - (Y z).im * Real.cos φ * (Real.sin φ)⁻¹
    have hsl : ∀ x ∈ O, Y x - r ∈ Complex.slitPlane := fun x hx => Or.inr (by
      have : 0 < (Y x).im := hYm hx
      simpa using this.ne')
    refine ⟨_, _, _, angLim_arg r, of_cc (fun x hx => ?_) fun x hx => ?_⟩
    · have h4 : ContinuousWithinAt (fun y => Y y - (r : ℂ)) O x := (hY x hx).sub continuousWithinAt_const
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun y => Y y - (r : ℂ))
        (Complex.continuousAt_arg (hsl x hx)) h4
    · exact (Complex.continuousAt_arg (hsl x hx)).tendsto.comp ((hj x hx).sub
        (((Complex.continuous_ofReal.tendsto r).comp h1).comp tendsto_fst))

end IGBlueprint.Lib.N11_1Rep
