import IGBlueprint.Lib.N79_1RulLauGeo
import IGBlueprint.Lib.N79_1RulLauRng

/-!
# `LaunchStep`, assembly: one line and one line of the edge

`level_of_edge`: if the line runs along a line of the edge whose two sides have heights in `gL`, and `gA` has the values of `gL` at the common walls, then
`gA` has the heights of the line, moved by one whole number of turns. `start_zero`: at the start this number is 0. No probability here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {A L : Curve} {s : Bool} {u v a b c ε M : ℝ} {W : ℂ} {τ : ℝ → ℝ} {gA gL : ℂ → ℝ} {S : ℝ → ℝ → ℝ}

theorem Run.mem (hr : Run A L u v a b τ) {x : ℝ} (hx : x ∈ Ioo u v) : τ x ∈ Ico (0 : ℝ) 1 :=
  ⟨hr.a0.trans (hr.maps _ hx).1.le, (hr.maps _ hx).2.trans_le hr.b1⟩

theorem Run.pos (hr : Run A L u v a b τ) {x : ℝ} (hx : x ∈ Ioo u v) : x ∈ Ioo (0 : ℝ) 1 := ⟨hr.u0.trans_lt hx.1, hx.2.trans_le hr.v1⟩

/-- Two turns of the secants of one piece differ by one whole number of turns. -/
theorem one_turn (G : Graph M A W) (hr : Run A L u v a b τ) (hS : liftedSecants (Ico 0 1) (fun t => value (L.run t)) S) :
    ∃ k : ℤ, ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, x < y → logSecants univ (ext A) x y - k * fullTurn = S (τ x) (τ y) := by
  obtain ⟨⟨hSc, hSa⟩, -⟩ := N29_1.logSecants_spec G.proper
  have hval : ∀ x ∈ Ioo u v, ext A x = value (L.run (τ x)) := fun x hx => by
    have h4 := hr.pos hx
    rw [Graph.ext_mid ⟨h4.1.le, h4.2.le⟩, hr.run x hx]
  let d : ℝ × ℝ → ℝ := fun z => logSecants univ (ext A) z.1 z.2 - S (τ z.1) (τ z.2)
  have hmap : MapsTo (fun z : ℝ × ℝ => (τ z.1, τ z.2)) (secantDomain (Ioo u v)) (secantDomain (Ico 0 1)) :=
    fun z hz => ⟨hr.mem hz.1, hr.mem hz.2.1, hr.mono hz.1 hz.2.1 hz.2.2⟩
  have hdc : ContinuousOn d (secantDomain (Ioo u v)) := by
    refine (hSc.mono fun z hz => ⟨mem_univ _, mem_univ _, hz.2.2⟩).sub (hS.1.comp ?_ hmap)
    exact (hr.cont.comp continuousOn_fst fun z hz => hz.1).prodMk (hr.cont.comp continuousOn_snd fun z hz => hz.2.1)
  have hdi : ∀ z ∈ secantDomain (Ioo u v), ∃ j : ℤ, d z = j * fullTurn := fun z hz => by
    have h4 := hSa z ⟨mem_univ _, mem_univ _, hz.2.2⟩
    have h5 := hS.2 _ (hmap hz)
    rw [hval _ hz.1, hval _ hz.2.1] at h4
    obtain ⟨n, hn⟩ := N79_2.argOf_sub h4 h5
    exact ⟨n, hn⟩
  have hc : IsPreconnected (secantDomain (Ioo u v)) := (N28_2Fin.convex_secant (convex_Ioo _ _)).isPreconnected
  have huv := hr.uv
  have h0 : (u + (v - u) / 3, u + 2 * (v - u) / 3) ∈ secantDomain (Ioo u v) :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith⟩
  obtain ⟨k, hk⟩ := hdi _ h0
  refine ⟨k, fun x hx y hy hxy => ?_⟩
  have h6 := N29_1.connected_turn_constant hc hdc hdi (x := (x, y)) ⟨hx, hy, hxy⟩ h0
  rw [hk] at h6
  have h7 : logSecants univ (ext A) x y - S (τ x) (τ y) = k * fullTurn := h6
  linarith

/-- The secants of the line from its start point into the strip. -/
theorem first_turn (G : Graph M A W) (hW : W.re = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hre : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (value (A.run x)).re) :
    |logSecants univ (ext A) 0 t| ≤ π / 2 := by
  obtain ⟨⟨hSc, hSa⟩, hlim⟩ := N29_1.logSecants_spec G.proper
  have e0 : ∀ x < 0, ext A x = W + x := fun x hx => by
    show (if x < 0 then value A.start + x else _) = _
    rw [ite_eq_left hx, G.start]
  have et : ext A t = value (A.run t) := Graph.ext_mid ⟨ht.1.le, ht.2.le⟩
  have hpos : ∀ x < 0, 0 < (ext A t - ext A x).re := fun x hx => by
    rw [e0 x hx, et]
    have := hre t ⟨ht.1.le, ht.2.le⟩
    simp only [Complex.sub_re, Complex.add_re, hW, Complex.ofReal_re, zero_add]; linarith
  have hd : ∀ x < 0, logSecants univ (ext A) x t = (ext A t - ext A x).arg := by
    set d : ℝ → ℝ := fun x => logSecants univ (ext A) x t - (ext A t - ext A x).arg with hd
    have hc1 : ContinuousOn (fun x => logSecants univ (ext A) x t) (Iio 0) :=
      hSc.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨mem_univ _, mem_univ _, (mem_Iio.1 hx).trans ht.1⟩
    have hc2 : ContinuousOn (fun x => (ext A t - ext A x).arg) (Iio 0) := fun x hx => by
      have h1 : ContinuousAt Complex.arg (ext A t - ext A x) := Complex.continuousAt_arg (Or.inl (hpos x hx))
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) h1
        ((continuous_const.sub G.proper.cont).continuousWithinAt)
    have hdi : ∀ x ∈ Iio (0 : ℝ), ∃ j : ℤ, d x = j * fullTurn := fun x hx => by
      have h1 := hSa (x, t) ⟨mem_univ _, mem_univ _, (mem_Iio.1 hx).trans ht.1⟩
      have hne : ext A t - ext A x ≠ 0 := fun h => by have := hpos x hx; rw [h] at this; simp at this
      have h2 : ArgOf (ext A t - ext A x).arg (ext A t - ext A x) := ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      obtain ⟨n, hn⟩ := N79_2.argOf_sub h1 h2
      exact ⟨n, hn⟩
    obtain ⟨x₀, h1, h2⟩ := ((hlim t).and (eventually_lt_atBot 0)).exists
    have h3 : d x₀ = 0 := sub_eq_zero.2 h1
    intro x hx
    have := N29_1.connected_turn_constant isPreconnected_Iio (hc1.sub hc2) hdi (x := x) hx (show x₀ ∈ Iio (0:ℝ) from h2)
    exact sub_eq_zero.1 (this.trans h3)
  have hct : Tendsto (fun x => logSecants univ (ext A) x t) (𝓝[<] 0) (𝓝 (logSecants univ (ext A) 0 t)) := by
    have h1 : ContinuousWithinAt (fun x => logSecants univ (ext A) x t) (Iio t) 0 :=
      (hSc.comp (continuousOn_id.prodMk continuousOn_const) (t := secantDomain univ) (s := Iio t) (f := fun x => (x, t))
        fun x hx => ⟨mem_univ _, mem_univ _, hx⟩) 0 ht.1
    exact h1.mono fun x hx => (mem_Iio.1 hx).trans ht.1
  refine le_of_tendsto hct.abs ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hd x hx]
  exact Complex.abs_arg_le_pi_div_two_iff.2 (hpos x hx).le

/-- **At the start the whole number is 0.** -/
theorem start_zero (G : Graph M A W) (hW : W.re = 0) (hre : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (value (A.run x)).re) (hr : Run A L 0 v 0 b τ)
    (hS : liftedSecants (Ico 0 1) (fun t => value (L.run t)) S) (hS0 : ∀ t ∈ Ioo (0 : ℝ) 1, |S 0 t| ≤ π / 2) {k : ℤ}
    (hk : ∀ x ∈ Ioo 0 v, ∀ y ∈ Ioo 0 v, x < y → logSecants univ (ext A) x y - k * fullTurn = S (τ x) (τ y)) : k = 0 := by
  obtain ⟨⟨hSc, -⟩, -⟩ := N29_1.logSecants_spec G.proper
  have hv := hr.uv
  set y := v / 2 with hy
  have hyv : y ∈ Ioo 0 v := ⟨by linarith, by linarith⟩
  have hty := hr.maps y hyv
  have hty1 : τ y ∈ Ioo (0 : ℝ) 1 := ⟨hty.1, hty.2.trans_le hr.b1⟩
  -- the clock starts at 0
  have hτ : Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have hb : 0 < b := hty.1.trans hty.2
    obtain ⟨x₀, h1, h2⟩ := hr.surj (min (b / 2) (δ / 2)) ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    filter_upwards [Ioo_mem_nhdsGT h1.1] with x hx
    have h3 : x ∈ Ioo 0 v := ⟨hx.1, hx.2.trans h1.2⟩
    have h4 := hr.mono h3 h1 hx.2
    have h5 := (hr.maps x h3).1
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos h5]
    rw [h2] at h4
    linarith [min_le_right (b / 2) (δ / 2)]
  have l1 : Tendsto (fun x => logSecants univ (ext A) x y) (𝓝[>] 0) (𝓝 (logSecants univ (ext A) 0 y)) := by
    have h1 : ContinuousWithinAt (fun x => logSecants univ (ext A) x y) (Iio y) 0 :=
      (hSc.comp (continuousOn_id.prodMk continuousOn_const) (t := secantDomain univ) (s := Iio y) (f := fun x => (x, y))
        fun x hx => ⟨mem_univ _, mem_univ _, hx⟩) 0 hyv.1
    exact (h1.continuousAt (Iio_mem_nhds hyv.1)).tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun x => S (τ x) (τ y)) (𝓝[>] 0) (𝓝 (S 0 (τ y))) := by
    have h1 : ContinuousWithinAt (Function.uncurry S) (secantDomain (Ico 0 1)) (0, τ y) :=
      hS.1 _ ⟨⟨le_rfl, one_pos⟩, ⟨hty1.1.le, hty1.2⟩, hty1.1⟩
    refine Tendsto.comp (g := Function.uncurry S) (f := fun x => (τ x, τ y)) h1
      (tendsto_nhdsWithin_iff.2 ⟨hτ.prodMk_nhds tendsto_const_nhds, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT hyv.1] with x hx
    have h3 : x ∈ Ioo 0 v := ⟨hx.1, hx.2.trans hyv.2⟩
    exact ⟨hr.mem h3, ⟨hty1.1.le, hty1.2⟩, hr.mono h3 hyv hx.2⟩
  have e : logSecants univ (ext A) 0 y - k * fullTurn = S 0 (τ y) := by
    refine tendsto_nhds_unique (l1.sub_const _) (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hyv.1] with x hx
    exact (hk x ⟨hx.1, hx.2.trans hyv.2⟩ y hyv hx.2).symm
  have b1 := abs_le.1 (first_turn G hW ⟨hyv.1, hyv.2.trans_le hr.v1⟩ hre)
  have b2 := abs_le.1 (hS0 _ hty1)
  have hp := Real.pi_pos
  refine Int.abs_lt_one_iff.1 ?_
  have : |(k : ℝ)| < 1 := by
    unfold fullTurn at e
    rw [abs_lt]; constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
  exact_mod_cast this

/-- **One line and one line of the edge.** -/
theorem level_of_edge (hI : I.marked) (hL : Hug I L c ε) (hr : Run A L u v a b τ) {k : ℤ}
    (hk : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, x < y → logSecants univ (ext A) x y - k * fullTurn = S (τ x) (τ y))
    (hlev : ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I L e 0 1 r f → Turns L e 0 1 r f S T α →
      Tendsto (fun w => turned p I gL (f w) - chi p.q * α w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p s e)))
    (hC : ∀ (r : ℝ) (f : ℂ → ℂ), Neat r f → Wall I (off I A) r f → Wall I (off I L) r f →
      Tendsto (fun w => gA (look I (f w)) - gL (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) :
    Level p I s A gA u v (-k) := by
  intro e r f T α b F
  have hr0 := b.1
  obtain ⟨s₀, hs₀, hf0⟩ := b.2.2.2.2.2.1 0 ⟨by linarith, hr0.le⟩
  obtain ⟨δ, hδ, hnear⟩ := off_near hI hL hr hs₀
  rw [← hf0] at hnear
  -- a smaller half disk
  have h0c : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem hr0 ⟨by linarith, hr0.le⟩
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.1 (b.2.1 _ h0c) (min δ 1) (lt_min hδ one_pos)
  set r' := min r (η / 2) with hr'
  have hr1 : 0 < r' := lt_min hr0 (by linarith)
  have hle : r' ≤ r := min_le_left _ _
  have hI' : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hle
  have hcl : closure (halfDisk r') ⊆ closure (halfDisk r) := closure_mono (half_mono hle)
  have b' : Bank I A e u v r' f := b.shrink hr1 hle fun x hx => b.2.2.2.2.2.1 x (hI' hx)
  have F' := F.shrink hle
  have hin : MapsTo f (closure (halfDisk r')) (Metric.ball (f ((0 : ℝ) : ℂ)) (min δ 1)) := fun z hz => by
    refine hball (hcl hz) ?_
    have h4 := (N27_6Fin.clHalf_sub hz).2
    rw [Complex.ofReal_zero, dist_zero_right]
    linarith [min_le_right r (η / 2)]
  have notA : ∀ x ∈ Ioo u v, value (A.run x) ∈ I.openStrip → look I (value (A.run x)) ∉ points (off I A) := fun x hx h =>
    notMem_off hI ⟨(hr.pos hx).1.le, (hr.pos hx).2.le⟩ h
  have hτA : ∀ x ∈ Icc (-r') r', ∀ t ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value (L.run t) →
      ∃ t' ∈ Ioo u v, t = τ t' ∧ f (x : ℝ) = value (A.run t') := fun x hx t ht e' => by
    obtain ⟨t', ht', e1⟩ := b'.2.2.2.2.2.1 x hx
    refine ⟨t', ht', hL.inj ⟨ht.1.le, ht.2.le⟩ ⟨(hr.mem ht').1, (hr.mem ht').2.le⟩ ?_, e1⟩
    show value (L.run t) = value (L.run (τ t'))
    rw [← e', e1, hr.run t' ht']
  have hclear : MapsTo f (halfDisk r') (clear I L) := fun z hz => by
    have h4 := b'.2.2.2.2.1 hz
    refine ⟨h4.1, hnear _ (Metric.ball_subset_ball (min_le_left _ _) (hin (subset_closure hz))) h4.1 fun x hx e' => ?_⟩
    exact notA x hx (e' ▸ h4.1) (e' ▸ h4.2)
  have hrim : Rim I L e 0 1 r' f := by
    refine ⟨hr1, b'.2.1, b'.2.2.1, b'.2.2.2.1, hclear, fun x hx => ?_, fun x hx y hy hxy t ht t₁ ht₁ e1 e2 => ?_⟩
    · obtain ⟨t', ht', e'⟩ := b'.2.2.2.2.2.1 x hx
      exact ⟨τ t', ⟨hr.a0.trans_lt (hr.maps _ ht').1, (hr.mem ht').2⟩, by rw [e', hr.run t' ht']⟩
    · obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
      obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
      have h4 := b'.2.2.2.2.2.2 x hx y hy hxy x' (hr.pos hx') y' (hr.pos hy') e1' e2'
      cases e
      · exact hr.mono hx' hy' h4
      · exact hr.mono hy' hx' h4
  have hturns : Turns L e 0 1 r' f S (fun z w => T z w - k * fullTurn) (fun z => α z - k * fullTurn) := by
    refine ⟨⟨F'.1.1.sub continuousOn_const, fun z hz w hw hzw => ⟨shift_arg (F'.1.2 z hz w hw hzw).1 k, by
      simp only [(F'.1.2 z hz w hw hzw).2]⟩⟩, fun z hz => (F'.2.1 z hz).sub_const _, fun x hx y hy t ht t₁ ht₁ e1 e2 h12 => ?_⟩
    obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
    obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
    have h4 : x' < y' := (hr.mono.lt_iff_lt hx' hy').1 h12
    have h5 := F'.2.2 x hx y hy x' (hr.pos hx') y' (hr.pos hy') e1' e2' h4
    have h6 : logSecants univ (ext A) x' y' = T (x : ℝ) (y : ℝ) + e.select 0 π := h5
    rw [← hk x' hx' y' hy' h4, h6]; ring
  -- the two limits
  have L1 := hlev e r' f _ _ hrim hturns
  have hneat : Neat r' f := ⟨hr1, b'.2.1, b'.2.2.1, b'.2.2.2.1, fun x hx y hy => by
    have h1 := hin hx; have h2 := hin hy
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm (f x - f ((0:ℝ):ℂ))).trans_lt (h1.trans_le (min_le_right _ _)))
    have h4 := abs_lt.1 ((Complex.abs_im_le_norm (f y - f ((0:ℝ):ℂ))).trans_lt (h2.trans_le (min_le_right _ _)))
    rw [Complex.sub_im] at h3 h4
    have h5 := Real.pi_gt_three
    rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]⟩
  have L2 := hC r' f hneat ⟨b'.2.2.2.2.1, fun x hx h => by
      obtain ⟨t', ht', e'⟩ := b'.2.2.2.2.2.1 x hx
      rw [e'] at h ⊢; exact notA t' ht' h⟩
    ⟨hclear, fun x hx h => by
      obtain ⟨t', ht', e'⟩ := hrim.2.2.2.2.2.1 x hx
      rw [e'] at h ⊢; exact notMem_off hI ⟨ht'.1.le, ht'.2.le⟩ h⟩
  have L3 := (L1.add L2).sub_const (chi p.q * (k * fullTurn))
  refine (L3.congr fun w => ?_).trans_eq ?_
  · unfold turned; ring
  · congr 1; push_cast; ring

end IGBlueprint.Lib.N79_1Rul.Lau
