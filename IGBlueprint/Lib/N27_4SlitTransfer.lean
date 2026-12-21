import IGBlueprint.S27Secant
import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_4Secant

/-!
# Node 27.4, part 3: conformal slit-map transfer of lifted secants, `onSide`, and `signed`

Implements IG.tex 11400–11412 & 11427–11428:
* `slit_support_end_lift`: for a continuous inverse slit map `f : H → H` with `PairLift` `L_f`
  normalized at infinity (`Tendsto (L_f (x_L : ℂ)) (atTop along iℝ₊) (𝓝 0)`) and `f x_L = 0`,
  we have `L_f x_L w = (f w).arg - (w - x_L).arg` for all `w ∈ H`.
* `slit_tip_secant_eq`: continuing from `x_L` along the left flank `[x_L, W]` to the tip `W`
  gives `(w - W).arg + L_f W w = a₀.arg r t` for every interior future point `w` with `f w = a₀.pos t`.
* `slit_future_secant_eq`: continuing from the tip `W` along the image curve `a` in `H` gives
  `a.arg s' t' + L_f (a.pos s') (a.pos t') = a₀.arg s t` on the entire post-cut arc.
* `transfer_sector_diff`: under a conformal chart change `ψ : H → U` satisfying the secant
  transport identity for both `a` and `b`, `b.arg v t - V.turn (y v) 0` and `V.difference`
  are invariant, preserving both `RecordCap` angle calibration and `Passage.signed` (via `n27_2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Support-end normalization of the divided-difference lift of a slit map -/

theorem mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')

theorem slit_support_end_lift {f : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ} {x_L : ℝ}
    (hf_cont : ContinuousOn f H)
    (hfH : MapsTo f H H)
    (hL : PairLift (insert (x_L : ℂ) H) f L_f)
    (hf0 : f (x_L : ℂ) = 0)
    (hinf : Tendsto (fun R : ℝ => L_f (x_L : ℂ) ((R : ℂ) * Complex.I)) atTop (𝓝 0))
    (hf_inf : Tendsto (fun R : ℝ => (f ((R : ℂ) * Complex.I)).arg) atTop (𝓝 (Real.pi / 2))) :
    ∀ w ∈ H, L_f (x_L : ℂ) w = (f w).arg - (w - (x_L : ℂ)).arg := by
  have hH_conn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hne : ∀ w ∈ H, (x_L : ℂ) ≠ w := fun w hw h => by
    have : (0 : ℝ) < (x_L : ℂ).im := h ▸ (show (0 : ℝ) < w.im from hw)
    simp at this
  let d : ℂ → ℝ := fun w => L_f (x_L : ℂ) w - ((f w).arg - (w - (x_L : ℂ)).arg)
  have hd_cont : ContinuousOn d H := by
    have hc1 : ContinuousOn (fun w => L_f (x_L : ℂ) w) H :=
      hL.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw =>
        ⟨mem_insert _ _, mem_insert_of_mem _ hw, hne w hw⟩
    have hc2 : ContinuousOn (fun w => (f w).arg) H :=
      Complex.continuousOn_arg.comp hf_cont fun w hw => mem_slitPlane_of_im_pos (hfH hw)
    have hc3 : ContinuousOn (fun w => (w - (x_L : ℂ)).arg) H :=
      Complex.continuousOn_arg.comp (continuousOn_id.sub continuousOn_const) fun w hw =>
        mem_slitPlane_of_im_pos (by have hw' : 0 < w.im := hw; simpa using hw')
    exact hc1.sub (hc2.sub hc3)
  have hd_int : ∀ w ∈ H, ∃ j : ℤ, d w = j * fullTurn := by
    intro w hw
    have hargL := (hL.2 (x_L : ℂ) (mem_insert _ _) w (mem_insert_of_mem _ hw) (hne w hw)).1
    rw [hf0, sub_zero] at hargL
    have hw_ne : w - (x_L : ℂ) ≠ 0 := sub_ne_zero.2 (hne w hw).symm
    have harg_w : ArgOf (w - (x_L : ℂ)).arg (w - (x_L : ℂ)) :=
      ⟨hw_ne, by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I (w - (x_L : ℂ))).symm⟩
    have hprod := N29_1.argOf_product hargL harg_w
    rw [div_mul_cancel₀ _ hw_ne] at hprod
    obtain ⟨j, hj⟩ := N4_5X.argOf_sub_mem_TT hprod
    refine ⟨j, ?_⟩
    have e : (j : ℝ) * fullTurn = (L_f (x_L : ℂ) w + (w - (x_L : ℂ)).arg) - (f w).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hj
    change L_f (x_L : ℂ) w - ((f w).arg - (w - (x_L : ℂ)).arg) = (j : ℝ) * fullTurn
    linarith
  -- Along `R * I` as `R → ∞`, `d (R * I) → 0 - (π/2 - π/2) = 0`.
  have harg_sub_inf : Tendsto (fun R : ℝ => (((R : ℂ) * Complex.I) - (x_L : ℂ)).arg)
      atTop (𝓝 (Real.pi / 2)) := by
    have hre_div : Tendsto (fun R : ℝ => -x_L / ‖(R : ℂ) * Complex.I - (x_L : ℂ)‖) atTop (𝓝 0) := by
      have hnorm_ge : ∀ᶠ R : ℝ in atTop, R ≤ ‖(R : ℂ) * Complex.I - (x_L : ℂ)‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        calc R = |((R : ℂ) * Complex.I - (x_L : ℂ)).im| := by simp [abs_of_pos hR]
          _ ≤ ‖(R : ℂ) * Complex.I - (x_L : ℂ)‖ := Complex.abs_im_le_norm _
      have hnorm_top : Tendsto (fun R : ℝ => ‖(R : ℂ) * Complex.I - (x_L : ℂ)‖) atTop atTop :=
        tendsto_atTop_mono' atTop hnorm_ge tendsto_id
      exact tendsto_const_nhds.div_atTop hnorm_top
    have harccos := (Real.continuous_arccos.tendsto 0).comp hre_div
    rw [Real.arccos_zero] at harccos
    refine harccos.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have him : 0 < ((R : ℂ) * Complex.I - (x_L : ℂ)).im := by simp [hR]
    have hne' : (R : ℂ) * Complex.I - (x_L : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hre : ((R : ℂ) * Complex.I - (x_L : ℂ)).re = -x_L := by simp
    dsimp only [Function.comp_apply]
    rw [← hre, ← arg_eq_arccos_of_im_nonneg him.le hne']
  have hd_lim : Tendsto (fun R : ℝ => d ((R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := hinf.sub (hf_inf.sub harg_sub_inf)
    simpa [d] using h
  intro w hw
  have hconst : ∀ᶠ R : ℝ in atTop, d ((R : ℂ) * Complex.I) = d w := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact N29_1.connected_turn_constant hH_conn hd_cont hd_int (by change 0 < ((R : ℂ) * Complex.I).im; simp [hR]) hw
  have hd0 : d w = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hd_lim
  exact sub_eq_zero.1 hd0

/-! ### Continuation along the flank `[x_L, W]` to the tip `W` and then along the future curve -/

/-- Continuing from the left support end `x_L` (where `f(x_L) = a₀.pos 0 = 0`) along the
left flank `[x_L, W]` (parameterized by `s ↦ u(s)` with `f(u(s)) = a₀.pos s`) to the tip
`W = u(r)` gives `(w - W).arg + L_f W w = a₀.arg r t` for every `w ∈ H` with `f w = a₀.pos t` (`t > r`). -/
theorem slit_tip_secant_eq {f : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ} {a₀ : Passage}
    {x_L W r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hrt : r < t)
    (ha₀_sec : liftedSecants (Ico 0 1) a₀.pos a₀.arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, a₀.arg 0 v = (a₀.pos v - a₀.pos 0).arg)
    (ha₀_0 : a₀.pos 0 = 0)
    (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Icc 0 r))
    (hu0 : u 0 = x_L) (hur : u r = W)
    (K : Set ℂ) (huK : ∀ s ∈ Icc 0 r, (u s : ℂ) ∈ K)
    (w : ℂ) (hwH : w ∈ H) (hwK : w ∈ K)
    (hL : PairLift K f L_f)
    (hfu : ∀ s ∈ Icc 0 r, f (u s : ℂ) = a₀.pos s)
    (hfw : f w = a₀.pos t)
    (hsep : ∀ s ∈ Icc 0 r, f (u s : ℂ) ≠ f w)
    (hLx : L_f (x_L : ℂ) w = (f w).arg - (w - (x_L : ℂ)).arg) :
    (w - (W : ℂ)).arg + L_f (W : ℂ) w = a₀.arg r t := by
  let g : ℝ → ℝ := fun s => (w - (u s : ℂ)).arg + L_f (u s : ℂ) w - a₀.arg s t
  have hne_uw : ∀ s ∈ Icc 0 r, (u s : ℂ) ≠ w := fun s _ h => by
    have : (0 : ℝ) < (u s : ℂ).im := h ▸ (show (0 : ℝ) < w.im from hwH)
    simp at this
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    have hc1 : ContinuousOn (fun s => (w - (u s : ℂ)).arg) (Icc 0 r) :=
      Complex.continuousOn_arg.comp
        (continuousOn_const.sub (Complex.continuous_ofReal.comp_continuousOn hu_cont))
        fun s _ => mem_slitPlane_of_im_pos (by have hw' : 0 < w.im := hwH; simpa using hw')
    have hc2 : ContinuousOn (fun s => L_f (u s : ℂ) w) (Icc 0 r) :=
      hL.1.comp ((Complex.continuous_ofReal.comp_continuousOn hu_cont).prodMk continuousOn_const)
        fun s hs => ⟨huK s hs, hwK, hne_uw s hs⟩
    have hc3 : ContinuousOn (fun s => a₀.arg s t) (Icc 0 r) :=
      ha₀_sec.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
        ⟨⟨hs.1, hs.2.trans_lt hr.2⟩, ⟨ht.1.le, ht.2⟩, hs.2.trans_lt hrt⟩
    exact (hc1.add hc2).sub hc3
  have hg_int : ∀ s ∈ Icc 0 r, ∃ j : ℤ, g s = j * fullTurn := by
    intro s hs
    have harg1 : ArgOf (w - (u s : ℂ)).arg (w - (u s : ℂ)) :=
      ⟨sub_ne_zero.2 (hne_uw s hs).symm,
       by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I (w - (u s : ℂ))).symm⟩
    have harg2 := (hL.2 (u s : ℂ) (huK s hs) w hwK (hne_uw s hs)).1
    have hprod := N29_1.argOf_product harg1 harg2
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hne_uw s hs).symm), hfu s hs, hfw] at hprod
    have harg3 := ha₀_sec.1.2 (s, t) ⟨⟨hs.1, hs.2.trans_lt hr.2⟩, ⟨ht.1.le, ht.2⟩, hs.2.trans_lt hrt⟩
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hprod
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT harg3
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = ((w - (u s : ℂ)).arg + L_f (u s : ℂ) w) - (a₀.pos t - a₀.pos s).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = a₀.arg s t - (a₀.pos t - a₀.pos s).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    change (w - (u s : ℂ)).arg + L_f (u s : ℂ) w - a₀.arg s t = _
    linarith
  have hg0 : g 0 = 0 := by
    change (w - (u 0 : ℂ)).arg + L_f (u 0 : ℂ) w - a₀.arg 0 t = 0
    rw [hu0, hLx, hfw, ha₀_sec.2 t ht, ha₀_0, sub_zero]
    ring
  have heq := N29_1.connected_turn_constant isPreconnected_Icc hg_cont hg_int
    ⟨hr.1.le, le_rfl⟩ ⟨le_rfl, hr.1.le⟩
  have hgr : g r = 0 := heq.trans hg0
  rw [show g r = (w - (W : ℂ)).arg + L_f (W : ℂ) w - a₀.arg r t by simp [g, hur]] at hgr
  exact sub_eq_zero.1 hgr

/-- Continuing from the tip `W` (`a.pos 0 = W`, `a₀.pos r = f W`) along the future arc `a`
gives `a.arg s' t' + L_f (a.pos s') (a.pos t') = a₀.arg (τ s') (τ t')` for all `0 ≤ s' < t' < 1`. -/
theorem slit_future_secant_eq {f : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ} {a a₀ : Passage}
    {τ : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Ico 0 1))
    (hτ_mono : StrictMonoOn τ (Ico 0 1))
    (hτ_mem : MapsTo τ (Ico 0 1) (Ioo 0 1))
    (ha_cont : ContinuousOn a.pos (Ico 0 1))
    (ha_inj : InjOn a.pos (Ico 0 1))
    (ha_sec : liftedSecants (Ico 0 1) a.pos a.arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, a.arg 0 v = (a.pos v - a.pos 0).arg)
    (ha₀_sec : liftedSecants (Ico 0 1) a₀.pos a₀.arg)
    (K : Set ℂ) (haK : MapsTo a.pos (Ico 0 1) K)
    (hL : PairLift K f L_f)
    (hfa : ∀ u ∈ Ico (0 : ℝ) 1, f (a.pos u) = a₀.pos (τ u))
    (htip : ∀ v ∈ Ioo (0 : ℝ) 1, (a.pos v - a.pos 0).arg + L_f (a.pos 0) (a.pos v) =
      a₀.arg (τ 0) (τ v)) :
    ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ p.1) (τ p.2) := by
  let D := secantDomain (Ico (0 : ℝ) 1)
  let g : ℝ × ℝ → ℝ := fun p => a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) - a₀.arg (τ p.1) (τ p.2)
  have hg_cont : ContinuousOn g D := by
    have hc1 := ha_sec.1.1
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => L_f (a.pos p.1) (a.pos p.2)) D :=
      hL.1.comp ((ha_cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (ha_cont.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨haK hp.1, haK hp.2.1, ha_inj.ne hp.1 hp.2.1 hp.2.2.ne⟩
    have hc3 : ContinuousOn (fun p : ℝ × ℝ => a₀.arg (τ p.1) (τ p.2)) D :=
      ha₀_sec.1.comp ((hτ_cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hτ_cont.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨⟨(hτ_mem hp.1).1.le, (hτ_mem hp.1).2⟩, ⟨(hτ_mem hp.2.1).1.le, (hτ_mem hp.2.1).2⟩,
          hτ_mono hp.1 hp.2.1 hp.2.2⟩
    exact (hc1.add hc2).sub hc3
  have hg_int : ∀ p ∈ D, ∃ j : ℤ, g p = j * fullTurn := by
    intro p hp
    have harg1 := ha_sec.1.2 p hp
    have harg2 := (hL.2 (a.pos p.1) (haK hp.1) (a.pos p.2) (haK hp.2.1)
      (ha_inj.ne hp.1 hp.2.1 hp.2.2.ne)).1
    have hprod := N29_1.argOf_product harg1 harg2
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (ha_inj.ne hp.2.1 hp.1 hp.2.2.ne')),
      hfa p.1 hp.1, hfa p.2 hp.2.1] at hprod
    have harg3 := ha₀_sec.2 (τ p.1, τ p.2)
      ⟨⟨(hτ_mem hp.1).1.le, (hτ_mem hp.1).2⟩, ⟨(hτ_mem hp.2.1).1.le, (hτ_mem hp.2.1).2⟩,
       hτ_mono hp.1 hp.2.1 hp.2.2⟩
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hprod
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT harg3
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = (a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2)) -
        (a₀.pos (τ p.2) - a₀.pos (τ p.1)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = a₀.arg (τ p.1) (τ p.2) -
        (a₀.pos (τ p.2) - a₀.pos (τ p.1)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    change a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) - a₀.arg (τ p.1) (τ p.2) = _
    linarith
  intro p hp
  have h0p : (0, p.2) ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, hp.2.1, lt_of_le_of_lt hp.1.1 hp.2.2⟩
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  have h0 : g (0, p.2) = 0 := by
    change a.arg 0 p.2 + L_f (a.pos 0) (a.pos p.2) - a₀.arg (τ 0) (τ p.2) = 0
    rw [ha_sec.2 p.2 hp2, htip p.2 hp2, sub_self]
  have heq := N29_1.connected_turn_constant secantDomain_Ico_convex.isPreconnected
    hg_cont hg_int hp h0p
  exact sub_eq_zero.1 (heq.trans h0)

/-! ### Exact invariance of sector angle differences under conformal transfer -/

/-- If `ψ : H → U` transports `(a, b)` to `(a₀, b₀)` with `PairLift` `L_ψ` satisfying
`a.arg + L_ψ = a₀.arg` and `b.arg + L_ψ = b₀.arg`, then pushing any incident `Sector` `V`
in `H` forward to `V₀ = ⟨V.r, ψ ∘ V.f, V.turn + L_ψ ∘ V.f⟩` leaves BOTH the incoming angle
`b.arg v t - V.turn (y v) 0` and the full `Sector.difference` identically unchanged. -/
theorem sector_diff_invariant {ψ : ℂ → ℂ} {L_ψ : ℂ → ℂ → ℝ} {e : Side}
    {a b a₀ b₀ : Passage} {k s t : ℝ} {τ₁ τ₂ : ℝ → ℝ}
    {V : Sector} {x y : ℝ → ℝ}
    (hVa : ∀ u, V.f (x u) = a.pos u → a.arg s u + L_ψ (a.pos s) (a.pos u) = a₀.arg (τ₁ s) (τ₁ u))
    (hVb : ∀ v, V.f (y v) = b.pos v → b.arg v t + L_ψ (b.pos v) (b.pos t) = b₀.arg (τ₂ v) (τ₂ t))
    (hV0a : V.f 0 = a.pos s) (hV0b : V.f 0 = b.pos t)
    (hoff_a : a.offset = a₀.offset) (hoff_b : b.offset = b₀.offset) :
    let V₀ : Sector := ⟨V.r, ψ ∘ V.f, fun z w => V.turn z w + L_ψ (V.f z) (V.f w)⟩
    (∀ v, V.f (y v) = b.pos v →
      b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - V₀.turn (y v) 0) ∧
    (∀ u v, V.f (x u) = a.pos u → V.f (y v) = b.pos v →
      V.difference e a b k s t x y u v =
        V₀.difference e a₀ b₀ k (τ₁ s) (τ₂ t) (fun _ => x u) (fun _ => y v) (τ₁ u) (τ₂ v)) := by
  intro V₀
  have h1 : ∀ v, V.f (y v) = b.pos v →
      b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - V₀.turn (y v) 0 := by
    intro v hv
    have hb := hVb v hv
    change b.arg v t - V.turn (y v) 0 = b₀.arg (τ₂ v) (τ₂ t) - (V.turn (y v) 0 + L_ψ (V.f (y v)) (V.f 0))
    rw [hv, hV0b]
    linarith
  refine ⟨h1, fun u v hu hv => ?_⟩
  have ha := hVa u hu
  have h2 : a.arg s u - V.turn 0 (x u) = a₀.arg (τ₁ s) (τ₁ u) - V₀.turn 0 (x u) := by
    change a.arg s u - V.turn 0 (x u) = a₀.arg (τ₁ s) (τ₁ u) - (V.turn 0 (x u) + L_ψ (V.f 0) (V.f (x u)))
    rw [hu, hV0a]
    linarith
  unfold Sector.difference straightValue
  rw [hoff_a, hoff_b, h1 v hv, h2]

end IGBlueprint.Lib.N27_4
