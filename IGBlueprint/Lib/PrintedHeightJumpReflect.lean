import IGBlueprint.Lib.PrintedHeightJumpExtend
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-! Two conformal maps of half disks with a common piece of boundary differ near a common boundary
point by a conformal map which extends across the real line. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

/-- The Cayley transform of the change of charts has modulus tending to `1` at the real boundary. -/
lemma modulus {r0 : ℝ} {φ ψ S : ℂ → ℂ} (φc : ContinuousOn φ (kd 0 r0))
    (ψd : DifferentiableOn ℂ ψ {z | 0 < z.im})
    (Sm : ∀ z ∈ hd 0 r0, 0 < (S z).im ∧ ψ (S z) = φ z)
    (edge : ∀ x ∈ Ioo (-r0) r0, φ x ∉ ψ '' {z | 0 < z.im}) {x : ℝ} (hx : x ∈ Ioo (-r0) r0) :
    Tendsto (fun z => ‖(S z - I) / (S z + I)‖) (𝓝[hd 0 r0] (x:ℂ)) (𝓝 1) := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  set M : ℂ → ℂ := fun s => (s - I) / (s + I) with hM
  set T : ℂ → ℂ := fun z => M (S z) with hT
  show Tendsto (fun z => ‖T z‖) (𝓝[hd 0 r0] (x:ℂ)) (𝓝 1)
  have Tlt : ∀ z ∈ hd 0 r0, ‖T z‖ < 1 := fun z hz => cayley_lt (Sm z hz).1
  have inv : ∀ s : ℂ, 0 ≤ s.im → I * (1 + M s) / (1 - M s) = s := fun s hs => cayley_inv hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hf
  rw [not_eventually] at hf
  have : NeBot (𝓝[hd 0 r0] (x:ℂ) ⊓ 𝓟 {z | ¬dist ‖T z‖ 1 < ε}) :=
    frequently_mem_iff_neBot.1 hf
  set V := Ultrafilter.of (𝓝[hd 0 r0] (x:ℂ) ⊓ 𝓟 {z | ¬dist ‖T z‖ 1 < ε}) with hV
  have Vle := Ultrafilter.of_le (𝓝[hd 0 r0] (x:ℂ) ⊓ 𝓟 {z | ¬dist ‖T z‖ 1 < ε})
  have Vn : ↑V ≤ 𝓝[hd 0 r0] (x:ℂ) := Vle.trans inf_le_left
  have Vm : ∀ᶠ z in (V : Filter ℂ), z ∈ hd 0 r0 := Vn self_mem_nhdsWithin
  have Vb : ∀ᶠ z in (V : Filter ℂ), ¬dist ‖T z‖ 1 < ε :=
    (Vle.trans inf_le_right) (mem_principal_self _)
  have in_ball : ↑(V.map T) ≤ 𝓟 (closedBall (0:ℂ) (1 - ε)) := by
    rw [le_principal_iff]
    show ∀ᶠ z in (V : Filter ℂ), T z ∈ closedBall (0:ℂ) (1 - ε)
    filter_upwards [Vm, Vb] with z hz hb
    rw [mem_closedBall_zero_iff]
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (Tlt z hz))] at hb
    linarith [not_lt.1 hb]
  obtain ⟨τ, hτ, hle⟩ := (isCompact_closedBall (0:ℂ) (1 - ε)).ultrafilter_le_nhds _ in_ball
  rw [mem_closedBall_zero_iff] at hτ
  have Tt : Tendsto T V (𝓝 τ) := hle
  have τ1 : 1 - τ ≠ 0 := fun e => by
    rw [sub_eq_zero] at e
    rw [← e, norm_one] at hτ; linarith
  set s : ℂ := I * (1 + τ) / (1 - τ) with hs
  have sU : s ∈ U := by
    show 0 < s.im
    have : s.im = (1 - normSq τ) / normSq (1 - τ) := by
      rw [hs, div_im]; simp [normSq_apply]; ring
    rw [this]
    refine div_pos ?_ (normSq_pos.2 τ1)
    rw [normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
    linarith
  have St : Tendsto S V (𝓝 s) := by
    have : Tendsto (fun z => I * (1 + T z) / (1 - T z)) V (𝓝 s) :=
      ((tendsto_const_nhds.add Tt).const_mul I).div (tendsto_const_nhds.sub Tt) τ1
    refine this.congr' ?_
    filter_upwards [Vm] with z hz
    exact inv _ (Sm z hz).1.le
  have ψo : IsOpen U := isOpen_lt continuous_const continuous_im
  have a : Tendsto (fun z => ψ (S z)) V (𝓝 (ψ s)) :=
    ((ψd.differentiableAt (ψo.mem_nhds sU)).continuousAt.tendsto).comp St
  have xk : (x:ℂ) ∈ kd 0 r0 := by
    refine ⟨by simp, ?_⟩
    rw [ofReal_zero, sub_zero, norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2.le⟩
  have b : Tendsto φ V (𝓝 (φ x)) :=
    (φc _ xk).mono_left (Vn.trans (nhdsWithin_mono _ (hd_sub 0 r0)))
  have b' : Tendsto φ V (𝓝 (ψ s)) := a.congr' (by
    filter_upwards [Vm] with z hz
    exact (Sm z hz).2)
  exact edge x hx ⟨s, sU, tendsto_nhds_unique b' b⟩

/-- The change from the first chart to the second extends across the real line near `0`, is real
there and increasing. -/
theorem reflect {r0 : ℝ} (hr0 : 0 < r0) {φ ψ : ℂ → ℂ} (φc : ContinuousOn φ (kd 0 r0))
    (φi : InjOn φ (kd 0 r0)) (φd : DifferentiableOn ℂ φ (hd 0 r0))
    (ψd : DifferentiableOn ℂ ψ {z | 0 < z.im})
    (ψc : ContinuousOn ψ ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    (ψi : InjOn ψ ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    (sub : φ '' hd 0 r0 ⊆ ψ '' {z | 0 < z.im})
    (edge : ∀ x ∈ Ioo (-r0) r0, φ x ∉ ψ '' {z | 0 < z.im})
    {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 r0)) (hm : StrictMonoOn h (Icc 0 r0))
    (h00 : h 0 = 0) (h01 : MapsTo h (Icc 0 r0) (Icc 0 1))
    (he : ∀ x ∈ Icc 0 r0, φ x = ψ (h x)) :
    ∃ ρ > 0, ∃ R : ℂ → ℂ, ContinuousOn R (kd 0 ρ) ∧ R 0 = 0 ∧
      (∀ z ∈ hd 0 ρ, R z ∈ hd 0 r0 ∧ ψ z = φ (R z)) ∧
      (∀ x ∈ Icc (-ρ) ρ, (R x).im = 0 ∧ |(R x).re| < r0) ∧
      StrictMonoOn (fun x : ℝ => (R x).re) (Icc (-ρ) ρ) := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  have ψiU : InjOn ψ U := ψi.mono subset_union_left
  set S : ℂ → ℂ := fun z => Function.invFunOn ψ U (φ z) with hS
  have Sm : ∀ z ∈ hd 0 r0, S z ∈ U ∧ ψ (S z) = φ z := by
    intro z hz
    have : ∃ a ∈ U, ψ a = φ z := sub ⟨z, hz, rfl⟩
    exact Function.invFunOn_pos this
  have Sd : DifferentiableOn ℂ S (hd 0 r0) :=
    (inv_holo ψd ψiU).comp φd fun z hz => sub ⟨z, hz, rfl⟩
  have Si : InjOn S (hd 0 r0) := by
    intro a ha b hb e
    refine φi (hd_sub _ _ ha) (hd_sub _ _ hb) ?_
    rw [← (Sm a ha).2, ← (Sm b hb).2, e]
  set M : ℂ → ℂ := fun s => (s - I) / (s + I) with hM
  set T : ℂ → ℂ := fun z => M (S z) with hT
  have ne_add : ∀ s : ℂ, 0 ≤ s.im → s + I ≠ 0 := fun s hs => add_I_ne hs
  have Tlt : ∀ z ∈ hd 0 r0, ‖T z‖ < 1 := fun z hz => cayley_lt (Sm z hz).1
  have inv : ∀ s : ℂ, 0 ≤ s.im → I * (1 + M s) / (1 - M s) = s := fun s hs => cayley_inv hs
  have Td : DifferentiableOn ℂ T (hd 0 r0) :=
    (Sd.sub_const I).div (Sd.add_const I) fun z hz => ne_add _ (Sm z hz).1.le
  have edge1 : ∀ x ∈ Ioo (-r0) r0, Tendsto (fun z => ‖T z‖) (𝓝[hd 0 r0] (x:ℂ)) (𝓝 1) :=
    fun x hx => modulus φc ψd Sm edge hx
  -- a half disk on which `T` does not vanish
  obtain ⟨r1, r10, r1r, T0⟩ : ∃ r1 > 0, r1 < r0 ∧ ∀ z ∈ hd 0 r1, T z ≠ 0 := by
    have := (edge1 0 ⟨by linarith, hr0⟩).eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
    rw [ofReal_zero, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨d, d0, hd'⟩ := this
    refine ⟨min d (r0/2), lt_min d0 (half_pos hr0),
      (min_le_right _ _).trans_lt (half_lt_self hr0), fun z hz e => ?_⟩
    have zn : ‖z‖ < min d (r0/2) := by simpa using hz.2
    have := hd' (y := z) (by simpa using zn.trans_le (min_le_left _ _))
      ⟨hz.1, by simpa using zn.trans_le ((min_le_right _ _).trans (by linarith))⟩
    rw [e, norm_zero] at this
    norm_num at this
  have r1sub : hd 0 r1 ⊆ hd 0 r0 := fun z hz => ⟨hz.1, hz.2.trans r1r⟩
  obtain ⟨g, gd, gexp⟩ := holo_log r10 (Td.mono r1sub) T0
  set Ξ : ℂ → ℂ := fun z => -I * g z with hΞ
  have Ξim : ∀ z ∈ hd 0 r1, (Ξ z).im = -Real.log ‖T z‖ := by
    intro z hz
    rw [← gexp z hz, norm_exp, Real.log_exp]
    simp [hΞ]
  have HB : QuantumZipper.H ∩ ball (((0:ℝ)) : ℂ) r1 = hd 0 r1 := by
    ext z
    rw [show hd 0 r1 = {z | 0 < z.im ∧ ‖z - ((0:ℝ):ℂ)‖ < r1} from rfl, mem_inter_iff,
      mem_ball, dist_eq_norm]
    exact Iff.rfl
  obtain ⟨G, hG⟩ := InteractingSLE.Sec5.Aux61TwoS.exists_isPosReflect (Ξ := Ξ) (v := 0) r10
    (by rw [HB]; exact gd.const_mul _)
    (by
      rw [HB]; intro z hz
      show 0 < (Ξ z).im
      rw [Ξim z hz, neg_pos]
      exact Real.log_neg (norm_pos_iff.2 (T0 z hz)) (Tlt z (r1sub hz)))
    (by
      rw [HB]; intro a ha b hb e
      have : g a = g b := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e
      have e' : T a = T b := by rw [← gexp a ha, ← gexp b hb, this]
      refine Si (r1sub ha) (r1sub hb) ?_
      rw [← inv _ (Sm a (r1sub ha)).1.le, ← inv _ (Sm b (r1sub hb)).1.le]
      show I * (1 + T a) / (1 - T a) = I * (1 + T b) / (1 - T b)
      rw [e'])
    (by
      intro x hx
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, sub_zero, norm_real, Real.norm_eq_abs] at hx
      have xx : x ∈ Ioo (-r0) r0 :=
        ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
      have le : 𝓝[QuantumZipper.H] (x:ℂ) ≤ 𝓝[hd 0 r1] (x:ℂ) := by
        rw [← HB]
        exact le_of_eq (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
          (isOpen_ball.mem_nhds (by
            rw [mem_ball, dist_eq_norm, ← ofReal_sub, sub_zero, norm_real, Real.norm_eq_abs]
            exact hx)))).symm
      have t1 : Tendsto (fun z => ‖T z‖) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 1) :=
        (edge1 x xx).mono_left (le.trans (nhdsWithin_mono _ r1sub))
      have t2 : Tendsto (fun z => -Real.log ‖T z‖) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0) := by
        have := (t1.log one_ne_zero).neg
        rwa [Real.log_one, neg_zero] at this
      refine t2.congr' ?_
      filter_upwards [le self_mem_nhdsWithin] with z hz
      exact (Ξim z hz).symm)
  set B : Set ℂ := ball (((0:ℝ)) : ℂ) r1 with hB
  set τ : ℂ → ℂ := fun z => Complex.exp (I * G z) with hτ
  have τd : DifferentiableOn ℂ τ B := (hG.diff.const_mul I).cexp
  have τT : ∀ z ∈ hd 0 r1, τ z = T z := by
    intro z hz
    have : G z = Ξ z := hG.eqOn (by rw [HB]; exact hz)
    rw [hτ]; simp only
    rw [this, hΞ]; simp only
    rw [← gexp z hz]; congr 1
    linear_combination (-g z) * I_mul_I
  have memB : ∀ x : ℝ, |x| < r1 → (x:ℂ) ∈ B := by
    intro x hx
    rw [hB, mem_ball, dist_eq_norm, ← ofReal_sub, sub_zero, norm_real, Real.norm_eq_abs]
    exact hx
  have τc : ∀ z ∈ B, ContinuousAt τ z := fun z hz =>
    (τd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  -- the value of `τ` on the right half of the real piece
  have val : ∀ x0 ∈ Ioo 0 r1, τ x0 = M (h x0) := by
    intro x0 hx0
    have x0r : x0 < r0 := hx0.2.trans r1r
    set d : ℝ := min x0 (r1 - x0) / 2 with hdd
    have d0 : 0 < d := by
      have := lt_min hx0.1 (sub_pos.2 hx0.2); positivity
    have dx : d < x0 := by
      have := min_le_left x0 (r1 - x0); have := hx0.1; linarith
    have dr : x0 + d < r1 := by
      have := min_le_right x0 (r1 - x0); have := hx0.2; linarith
    have pick : ∀ n : ℕ, ∃ w ∈ hd x0 (d/(n+1)), ∃ z : ℂ, z ∈ U ∧ ψ z = φ w ∧
        ‖z - h x0‖ ≤ (h (x0 + d/(n+1)) - h x0) + (h x0 - h (x0 - d/(n+1))) := by
      intro n
      have e0 : 0 < d/((n:ℝ)+1) := by positivity
      have ed : d/((n:ℝ)+1) ≤ d := div_le_self d0.le (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      exact meet φc φi φd ψd ψc ψi hc hm h01 he e0 (ed.trans_lt dx) (by linarith)
    choose w hw z hz eq near using pick
    have en : Tendsto (fun n : ℕ => d/((n:ℝ)+1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
      simpa [div_eq_mul_inv] using this
    have wt : Tendsto w atTop (𝓝 (x0:ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hw n).2.le) en
    have hat : ContinuousAt h x0 := hc.continuousAt (Icc_mem_nhds hx0.1 x0r)
    have zt : Tendsto z atTop (𝓝 (h x0 : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) near ?_
      have p : Tendsto (fun n : ℕ => h (x0 + d/((n:ℝ)+1))) atTop (𝓝 (h x0)) :=
        hat.tendsto.comp (by simpa using en.const_add x0)
      have q : Tendsto (fun n : ℕ => h (x0 - d/((n:ℝ)+1))) atTop (𝓝 (h x0)) :=
        hat.tendsto.comp (by simpa using en.const_sub x0)
      simpa using (p.sub_const (h x0)).add (q.const_sub (h x0))
    have wm : ∀ n, w n ∈ hd 0 r1 := by
      intro n
      have le : d/((n:ℝ)+1) ≤ d := div_le_self d0.le (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      refine ⟨(hw n).1, ?_⟩
      have : ‖w n - ((0:ℝ):ℂ)‖ ≤ ‖w n - x0‖ + ‖(x0:ℂ)‖ := by
        simpa using norm_le_norm_sub_add (w n) (x0:ℂ)
      rw [norm_real, Real.norm_of_nonneg hx0.1.le] at this
      linarith [(hw n).2]
    have a : Tendsto (fun n => τ (w n)) atTop (𝓝 (τ x0)) :=
      (τc _ (memB x0 (by rw [abs_of_pos hx0.1]; exact hx0.2))).tendsto.comp wt
    have Sz : ∀ n, S (w n) = z n := by
      intro n
      have m := Sm _ (r1sub (wm n))
      exact ψiU m.1 (hz n) (by rw [m.2, eq n])
    have b : Tendsto (fun n => τ (w n)) atTop (𝓝 (M (h x0))) := by
      have : Tendsto (fun n => M (z n)) atTop (𝓝 (M (h x0))) :=
        (zt.sub_const I).div (zt.add_const I) (ne_add _ (by simp))
      refine this.congr fun n => ?_
      rw [τT _ (wm n), hT]; simp only
      rw [Sz n]
    exact tendsto_nhds_unique a b
  have z0 : (0:ℂ) ∈ B := by rw [hB, ofReal_zero]; exact mem_ball_self r10
  have τ0 : τ 0 = -1 := by
    have a : Tendsto (fun x : ℝ => τ x) (𝓝[>] 0) (𝓝 (τ 0)) := by
      have : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
        (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      exact (τc 0 z0).tendsto.comp this
    have b : Tendsto (fun x : ℝ => τ x) (𝓝[>] 0) (𝓝 (-1)) := by
      have ht : Tendsto h (𝓝[>] 0) (𝓝 0) := by
        have := (hc 0 ⟨le_refl _, hr0.le⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hr0))
        rwa [h00] at this
      have htc : Tendsto (fun x : ℝ => (h x : ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
        (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp ht
      have : Tendsto (fun x : ℝ => M (h x)) (𝓝[>] 0) (𝓝 (((0:ℂ) - I)/(0 + I))) :=
        (htc.sub_const I).div (htc.add_const I) (ne_add 0 (by simp))
      rw [zero_sub, zero_add, neg_div, div_self I_ne_zero] at this
      refine this.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT r10] with x hx
      exact (val x hx).symm
    exact tendsto_nhds_unique a b
  have B0 : B = ball (0:ℂ) r1 := by rw [hB, ofReal_zero]
  have dpos := hG.deriv_pos (y := 0) (mem_ball_self r10)
  rw [ofReal_zero] at dpos
  obtain ⟨ρ, ρ0, R, Rc, R0, Rm, Rr, Rmono⟩ := extend r10 (G := G) (S := S) (B0 ▸ hG.diff)
    (fun z hz => hG.conj_eq z (B0 ▸ hz)) (fun x hx => hG.im_eq_zero (B0 ▸ hx)) dpos.2 τ0
    (fun u hu => (Sm u (r1sub hu)).1) (fun u hu => by
      have : Complex.exp (I * G u) = M (S u) := τT u hu
      rw [this]; exact inv _ (Sm u (r1sub hu)).1.le)
  refine ⟨ρ, ρ0, R, Rc, R0, fun z hz => ?_, fun x hx => ⟨(Rr x hx).1, (Rr x hx).2.trans r1r⟩, Rmono⟩
  obtain ⟨wh, Sw⟩ := Rm z hz
  refine ⟨r1sub wh, ?_⟩
  rw [← (Sm _ (r1sub wh)).2, Sw]

end IGBlueprint.PrintedHeightJump.Wind
