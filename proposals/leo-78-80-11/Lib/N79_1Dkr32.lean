import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr18
import IGBlueprint.Lib.N79_1Dkr22
import IGBlueprint.Lib.N79_1Dkr24
import IGBlueprint.Lib.N79_1Dkr31

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 35216 to 35506. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefEdge.lean -/
section
set_option autoImplicit false

/-! The disk turning angle of a marked cut vanishes uniformly at the whole outer edge (x2). `cut_lift` gives this
limit only at the point `modulus`; here it follows from `left_edge`: the derivative of the disk lift has a positive
limit at every point of the outer edge. -/
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Real Topology
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_2 IGBlueprint.CutRefRot

namespace IGBlueprint.CutRefEdge

lemma strip_add (m : ℝ) {w : ℂ} (hw : w ∈ strip m) (n : ℤ) : w + (n * (2 * π) : ℝ) * I ∈ strip m := by
  simpa [strip] using hw

/-- a function that gains `c` over one period of the strip gains `n c` over `n` periods -/
lemma shift_int {m : ℝ} {f : ℂ → ℂ} {c : ℂ} (h : ∀ w ∈ strip m, f (w + (2 * π : ℝ) * I) = f w + c)
    {w : ℂ} (hw : w ∈ strip m) (n : ℤ) : f (w + (n * (2 * π) : ℝ) * I) = f w + n * c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : w + ((((k : ℤ) + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * I =
        w + ((((k : ℤ) : ℝ) * (2 * π) : ℝ)) * I + (2 * π : ℝ) * I := by push_cast; ring
    rw [e, h _ (strip_add m hw _), ih]
    push_cast; ring
  | pred k ih =>
    have e : w + (((-(k : ℤ) : ℤ) : ℝ) * (2 * π) : ℝ) * I =
        w + (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) : ℝ) * I + (2 * π : ℝ) * I := by push_cast; ring
    rw [e, h _ (strip_add m hw _)] at ih
    have h2 := eq_sub_of_add_eq ih
    rw [h2]
    push_cast; ring

/-- the derivative of the disk lift has a positive limit at every point of the outer edge -/
theorem edge_deriv {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, ∃ c > (0 : ℝ), Tendsto (deriv I.diskLift)
      (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (c : ℂ)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, -, hO, hOc, hpole, hc, h0, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have hDm : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  obtain ⟨⟨hζd, hζe0, hζ0⟩, -⟩ := cut_lift hI
  set m := I.modulus with hmdef
  set F := I.map with hFdef
  set c := I.outer.diskChart with hcdef
  set ζ := I.diskLift with hζdef
  have hζe : ∀ w ∈ strip m, exp (ζ w) = stripDisk m F c w := hζe0
  have hSo := isOpen_strip m
  obtain ⟨-, -, hlt⟩ := stripDisk_props hF hc inter_subset_left h0 hpole
  have h1 : Tendsto (stripDisk m F c) (𝓝[strip m] (m : ℂ)) (𝓝 1) := by
    have h := hζ0.cexp
    rw [exp_zero] at h
    exact h.congr' (eventually_nhdsWithin_of_forall hζe)
  obtain ⟨-, houter⟩ := circles hm hF hO hOc hpole hDm hK hKne hc h1
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, hLV, hLinj, -⟩ := logMap_props hF hV
  have hback (w : ℂ) (hw : w ∈ strip m) : ∃ a ∈ ball (0 : ℂ) 1,
      stripDisk m F c w = a ∧ c (pt a) = F (pt (exp (w - m))) := by
    have hx := (hLV w hw).1
    obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := hc.1.2.2.1.surjOn hx
    have hex : ∃ x, x ∈ disc ∧ c x = pt (logMap m F w) := ⟨pt a, ⟨a, ha, rfl⟩, hax⟩
    have hsp := Classical.epsilon_spec hex
    have h : InverseOn c disc (pt (logMap m F w)) = pt a :=
      hc.1.2.2.1.injOn hsp.1 ⟨a, ha, rfl⟩ (hsp.2.trans hax.symm)
    refine ⟨a, ha, ?_, hax.trans (hLpt w hw)⟩
    show value (InverseOn c disc (pt (logMap m F w))) = a
    rw [h, value_pt]
  have hSinj (w : ℂ) (hw : w ∈ strip m) (w' : ℂ) (hw' : w' ∈ strip m)
      (h : stripDisk m F c w = stripDisk m F c w') :
      ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I := by
    obtain ⟨a, -, ha, hca⟩ := hback w hw
    obtain ⟨b, -, hb, hcb⟩ := hback w' hw'
    refine hLinj w hw w' hw' (OnePoint.coe_injective ?_)
    show pt (logMap m F w) = pt (logMap m F w')
    rw [hLpt w hw, hLpt w' hw', ← hca, ← hcb, ← ha, ← hb, h]
  have hSper (w : ℂ) : stripDisk m F c (w + (2 * π : ℝ) * Complex.I) = stripDisk m F c w :=
    stripDisk_periodic m F c w
  have hrmod : ∀ y : ℝ, Tendsto (fun w => ‖stripDisk m F c w‖)
      (𝓝[strip m] ((m : ℂ) + y * Complex.I)) (𝓝 1) := by
    intro y
    set z0 := exp ((m : ℂ) + y * Complex.I - m) with hz0
    have hn0 : ‖z0‖ = 1 := by
      rw [hz0, add_sub_cancel_left, norm_exp_ofReal_mul_I]
    have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hz0cl : z0 ∈ closure (ringSet m) := mem_closure_ringSet hm ⟨hn0 ▸ he.le, hn0.le⟩
    have hlim : Tendsto (fun w : ℂ => F (pt (exp (w - m)))) (𝓝[strip m] ((m : ℂ) + y * Complex.I))
        (𝓝 (F (pt z0))) := by
      have h2 : Tendsto (fun w : ℂ => exp (w - m)) (𝓝[strip m] ((m : ℂ) + y * Complex.I))
          (𝓝[closure (ringSet m)] z0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous (fun w : ℂ => exp (w - m)) :=
            (continuous_id.sub continuous_const).cexp
          exact (h.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (exp_mem_ringSet hw)
      exact ((continuousOn_ring hF) z0 hz0cl).tendsto.comp h2
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    swap
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hlt w hw).trans hr
    set r' := max r 0 with hr'
    have hr'1 : r' < 1 := max_lt hr one_pos
    set C : Set Sph := (fun z => c (pt z)) '' closedBall 0 r' with hC
    have hCsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr'1
    have hCc : IsCompact C := by
      refine (isCompact_closedBall _ _).image_of_continuousOn ?_
      exact hc.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn
        fun z hz => ⟨z, hCsub hz, rfl⟩
    have hz0C : F (pt z0) ∉ C := by
      rintro ⟨z, hz, hz1⟩
      exact houter z0 hn0 (hz1 ▸ hc.1.2.2.1.mapsTo ⟨z, hCsub hz, rfl⟩)
    filter_upwards [hlim.eventually_mem (hCc.isClosed.isOpen_compl.mem_nhds hz0C),
      self_mem_nhdsWithin] with w hw hwS
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨a, -, ha, hca⟩ := hback w hwS
    rw [ha] at hle
    exact hw ⟨a, mem_closedBall_zero_iff.2 (hle.trans (le_max_left _ _)), hca⟩
  have hrefl {w : ℂ} (hw : w ∈ strip m) : (m : ℂ) - w ∈ strip m := by
    refine ⟨?_, ?_⟩ <;> simp only [sub_re, ofReal_re] <;> linarith [hw.1, hw.2]
  set G : ℂ → ℂ := fun w => stripDisk m F c ((m : ℂ) - w) with hG
  set L : ℂ → ℂ := fun w => ζ ((m : ℂ) - w) with hL
  have hLd : DifferentiableOn ℂ L (strip m) :=
    hζd.comp (differentiableOn_id.const_sub _) fun w hw => hrefl hw
  have hGper : ∀ w ∈ strip m, G (w + (2 * π : ℝ) * Complex.I) = G w := fun w _ => by
    have h := hSper ((m : ℂ) - (w + (2 * π : ℝ) * Complex.I))
    rw [show (m : ℂ) - (w + (2 * π : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I = m - w by ring] at h
    exact h.symm
  have hrefl_tendsto (y : ℝ) : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[strip m] ((y : ℂ) * Complex.I))
      (𝓝[strip m] ((m : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_sub_left (m : ℂ)).tendsto ((y : ℂ) * Complex.I))
      rw [show (m : ℂ) - (y : ℂ) * Complex.I = m + ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hrefl hw
  obtain ⟨θ, θ', -, -, -, -, hθneg, -, -, hθd⟩ := left_edge hm (G := G) (L := L) hLd
    (fun w hw => hζe _ (hrefl hw)) (fun w hw => hlt _ (hrefl hw)) hGper
    (fun w hw w' hw' h => by
      obtain ⟨j, hj⟩ := hSinj _ (hrefl hw) _ (hrefl hw') h
      exact ⟨-j, by push_cast at hj ⊢; linear_combination -hj⟩)
    (fun y => (hrmod (-y)).comp (hrefl_tendsto y))
  intro y
  refine ⟨-(θ' (-y)), by linarith [hθneg (-y)], ?_⟩
  have h := ((hθd (-y)).comp (show Tendsto (fun w : ℂ => (m : ℂ) - w)
      (𝓝[strip m] ((m : ℂ) + y * Complex.I)) (𝓝[strip m] (((-y : ℝ) : ℂ) * Complex.I)) by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_sub_left (m : ℂ)).tendsto ((m : ℂ) + y * Complex.I)
      rw [show (m : ℂ) - (m + y * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hrefl hw)).neg
  rw [ofReal_neg]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hu : (m : ℂ) - ((m : ℂ) - w) = w := by ring
  have hLat : HasDerivAt L (-deriv ζ w) ((m : ℂ) - w) := by
    have h := (hζd.differentiableAt (x := (m : ℂ) - ((m : ℂ) - w))
      (hSo.mem_nhds (by rw [hu]; exact hw))).hasDerivAt
    have h2 := h.comp ((m : ℂ) - w) ((hasDerivAt_id ((m : ℂ) - w)).const_sub (m : ℂ))
    simp only [hu, mul_neg, mul_one] at h2
    exact h2
  simp only [Function.comp_apply, hLat.deriv, neg_neg]

/-- **The disk turning angle vanishes uniformly at the outer edge.** -/
theorem edge_turn {I : AnnularCut} (hI : I.marked) {ε : ℝ} (hε : 0 < ε) :
    ∃ x < I.modulus, ∀ w ∈ strip I.modulus, x < w.re → |I.diskTurn w| < ε := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hπ := Real.pi_pos
  obtain ⟨⟨hζd, -, -⟩, -, -, hlift, h00, -, hper⟩ := cut_lift hI
  have hedge := edge_deriv hI
  set m := I.modulus with hmdef
  set τ := I.diskTurn with hτ
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hloc : ∀ y : ℝ, ∃ k : ℤ, ∃ δ > 0, ∀ w ∈ strip m, w ∈ ball ((m : ℂ) + y * Complex.I) δ →
      |τ w - k * (2 * π)| < η := by
    intro y
    obtain ⟨c, hc, hd⟩ := hedge y
    set p : ℂ := (m : ℂ) + y * Complex.I with hp
    have harg : Tendsto (fun w => (deriv I.diskLift w).arg) (𝓝[strip m] p) (𝓝 0) := by
      have h := (continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto
      rw [arg_ofReal_of_nonneg hc.le] at h
      exact h.comp hd
    have hre : ∀ᶠ w in 𝓝[strip m] p, 0 < (deriv I.diskLift w).re :=
      ((continuous_re.tendsto _).comp hd).eventually_const_lt (by simpa using hc)
    have hsm : ∀ᶠ w in 𝓝[strip m] p, |(deriv I.diskLift w).arg| < η := by
      have h := harg (Metric.ball_mem_nhds 0 hη0)
      filter_upwards [h] with w hw
      simpa [Real.dist_eq] using hw
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hre.and hsm)
    set H := strip m ∩ ball p δ with hH
    have hHc : IsPreconnected H := ((convex_strip m).inter (convex_ball _ _)).isPreconnected
    have hH' : ∀ w ∈ H, 0 < (deriv I.diskLift w).re ∧ |(deriv I.diskLift w).arg| < η :=
      fun w hw => hsub ⟨hw.2, hw.1⟩
    have hac : ContinuousOn (fun w => (deriv I.diskLift w).arg) H := fun w hw =>
      ((continuousAt_arg (Or.inl (hH' w hw).1)).comp
        ((hζd.deriv (isOpen_strip m)).continuousOn.continuousAt
          ((isOpen_strip m).mem_nhds hw.1))).continuousWithinAt
    have hint : ∀ w ∈ H, ∃ n : ℤ, (τ w - (deriv I.diskLift w).arg) - 0 = n * (2 * π) := fun w hw => by
      rw [sub_zero]
      exact CutRefRot.argOf_sub (hlift.2 w hw.1) (arg_argOf (hlift.2 w hw.1).1)
    have hne : (𝓝[strip m] p).NeBot := neBot_edge hm y
    have hmemH : ∀ᶠ w in 𝓝[strip m] p, w ∈ H :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ))
    obtain ⟨w1, hw1⟩ := hmemH.exists
    obtain ⟨k, hk⟩ := hint w1 hw1
    refine ⟨k, δ, hδ, fun w hw hwb => ?_⟩
    have hwH : w ∈ H := ⟨hw, hwb⟩
    have h := const_of_turns hHc (f := fun w => τ w - (deriv I.diskLift w).arg)
      ((hlift.1.mono inter_subset_left).sub hac) (x₀ := 0) hint hwH hw1
    have e : τ w - k * (2 * π) = (deriv I.diskLift w).arg := by
      rw [sub_zero] at hk
      linarith
    rw [e]; exact (hH' w hwH).2
  choose k δ hδ hk using hloc
  -- the integer does not depend on the height
  have hsame : ∀ y y' : ℝ, |y' - y| < δ y → k y' = k y := by
    intro y y' hy
    have hne : (𝓝[strip m] ((m : ℂ) + y' * Complex.I)).NeBot := neBot_edge hm y'
    have h1 : ((m : ℂ) + y' * Complex.I) ∈ ball ((m : ℂ) + y * Complex.I) (δ y) := by
      rw [mem_ball, dist_eq_norm]
      have e : (m : ℂ) + y' * Complex.I - (m + y * Complex.I) = ((y' - y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact hy
    have h2 : ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y' * Complex.I), w ∈ strip m ∧
        w ∈ ball ((m : ℂ) + y * Complex.I) (δ y) ∧ w ∈ ball ((m : ℂ) + y' * Complex.I) (δ y') := by
      have u1 : ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y' * Complex.I), w ∈ ball ((m : ℂ) + y * Complex.I) (δ y) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1)
      have u2 : ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y' * Complex.I), w ∈ ball ((m : ℂ) + y' * Complex.I) (δ y') :=
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hδ y'))
      exact eventually_mem_nhdsWithin.and (u1.and u2)
    obtain ⟨w, hw, hw1, hw2⟩ := h2.exists
    have a := abs_lt.1 (hk y w hw hw1)
    have b := abs_lt.1 (hk y' w hw hw2)
    have hη1 : η ≤ 1 := min_le_right _ _
    have hπ3 := Real.pi_gt_three
    have c1 : ((k y' - k y : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by
      push_cast; nlinarith [a.1, a.2, b.1, b.2]
    have c2 : (-1 : ℝ) * (2 * π) < ((k y' - k y : ℤ) : ℝ) * (2 * π) := by
      push_cast; nlinarith [a.1, a.2, b.1, b.2]
    have d1 : k y' - k y < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right c1 (by positivity)
    have d2 : -1 < k y' - k y := by
      exact_mod_cast lt_of_mul_lt_mul_right c2 (by positivity)
    omega
  have hconst : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun y => ?_
    filter_upwards [Metric.ball_mem_nhds y (hδ y)] with y' hy'
    exact hsame y y' (by simpa [Real.dist_eq] using hy')
  have hk0 : k 0 = 0 := by
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by simpa using neBot_edge hm (0 : ℝ)
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), |τ w| < η := by
      filter_upwards [h00 (Metric.ball_mem_nhds 0 hη0)] with w hw
      simpa [Real.dist_eq] using hw
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), w ∈ strip m ∧ w ∈ ball ((m : ℂ) + (0 : ℝ) * Complex.I) (δ 0) := by
      refine eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds ?_)
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      exact ball_mem_nhds (m : ℂ) (hδ 0)
    obtain ⟨w, hw1, hw, hwb⟩ := (h1.and h2).exists
    have a := abs_lt.1 (hk 0 w hw hwb)
    have b := abs_lt.1 hw1
    have hη1 : η ≤ 1 := min_le_right _ _
    have hπ3 := Real.pi_gt_three
    have c1 : ((k 0 : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by nlinarith [a.1, a.2, b.1, b.2]
    have c2 : (-1 : ℝ) * (2 * π) < ((k 0 : ℤ) : ℝ) * (2 * π) := by nlinarith [a.1, a.2, b.1, b.2]
    have d1 : k 0 < 1 := by exact_mod_cast lt_of_mul_lt_mul_right c1 (by positivity)
    have d2 : -1 < k 0 := by exact_mod_cast lt_of_mul_lt_mul_right c2 (by positivity)
    omega
  have hk00 : ∀ y, k y = 0 := fun y => (hconst.apply_eq_of_preconnectedSpace y 0).trans hk0
  -- compactness over one period
  set K : Set ℂ := (fun y : ℝ => (m : ℂ) + y * Complex.I) '' Icc 0 (2 * π) with hKdef
  have hKc : IsCompact K := isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
  obtain ⟨r, hr, hsub⟩ := hKc.exists_thickening_subset_open (t := ⋃ y : ℝ, ball ((m : ℂ) + y * Complex.I) (δ y))
    (isOpen_iUnion fun _ => isOpen_ball) (by
      rintro _ ⟨y, -, rfl⟩
      exact mem_iUnion.2 ⟨y, mem_ball_self (hδ y)⟩)
  refine ⟨m - r, by linarith, fun w hw hwr => ?_⟩
  set n : ℤ := -⌊w.im / (2 * π)⌋ with hn
  set w' : ℂ := w + (n * (2 * π) : ℝ) * Complex.I with hw'
  have hw'S : w' ∈ strip m := strip_add m hw n
  have hre : w'.re = w.re := by simp [hw']
  have him : w'.im ∈ Icc 0 (2 * π) := by
    have e : w'.im = w.im + n * (2 * π) := by simp [hw']
    have h1 := Int.floor_le (w.im / (2 * π))
    have h2 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [e, hn, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  have hτw : τ w' = τ w := by
    have h := shift_int (m := m) (f := fun z => (τ z : ℂ)) (c := 0)
      (fun z hz => by rw [add_zero, hper z hz]) hw n
    rw [mul_zero, add_zero] at h
    exact_mod_cast h
  have hth : w' ∈ thickening r K := by
    refine mem_thickening_iff.2 ⟨(m : ℂ) + w'.im * Complex.I, ⟨w'.im, him, rfl⟩, ?_⟩
    have e : w' - ((m : ℂ) + w'.im * Complex.I) = ((w'.re - m : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, e, norm_real, Real.norm_eq_abs, abs_lt]
    have := hw'S.2
    exact ⟨by linarith [hre], by linarith⟩
  obtain ⟨y, hy⟩ := mem_iUnion.1 (hsub hth)
  have h := hk y w' hw'S hy
  rw [hk00 y, Int.cast_zero, zero_mul, sub_zero, hτw] at h
  exact h.trans_le (min_le_left _ _)

end IGBlueprint.CutRefEdge

end

end
