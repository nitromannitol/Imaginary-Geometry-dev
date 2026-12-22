import IGBlueprint.Lib.N29_6Arms
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N23_1CoverTip

/-!
The plain case of node 29.6: if no point of the past up to a fresh time is visited twice, then
both sides of the terminal exterior are the whole past, read from the seed to the tip.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N29_6
open N23_1 N22_1

/-- A curve running injectively through an embedded arc from one end to the other is that arc. -/
theorem ofFun_eq_of_mem_arc {P G : ℝ → Sph} (hP : ContinuousOn P I) (hPi : InjOn P I)
    (hG : ContinuousOn G I) (hGi : InjOn G I) (hmem : ∀ u ∈ I, G u ∈ P '' I)
    (h0 : G 0 = P 0) (h1 : G 1 = P 1) : Curve.ofFun G = Curve.ofFun P := by
  let φ : ℝ → ℝ := fun u => invFunOn P I (G u)
  have hφ : ∀ u ∈ I, φ u ∈ I := fun u hu => invFunOn_mem (hmem u hu)
  have heq : ∀ u ∈ I, P (φ u) = G u := fun u hu => invFunOn_eq (hmem u hu)
  have hφc : ContinuousOn φ I := by
    have he : IsClosedEmbedding (Set.restrict I P) :=
      (continuousOn_iff_continuous_restrict.1 hP).isClosedEmbedding (injOn_iff_injective.1 hPi)
    rw [continuousOn_iff_continuous_restrict]
    let g : I → I := fun u => ⟨φ u, hφ u u.2⟩
    have hg : Continuous g := by
      rw [he.isInducing.continuous_iff]
      have h : Set.restrict I P ∘ g = Set.restrict I G := funext fun u => heq u u.2
      rw [h]
      exact continuousOn_iff_continuous_restrict.1 hG
    exact continuous_subtype_val.comp hg
  have hφ0 : φ 0 = 0 :=
    hPi (hφ 0 unitInterval.zero_mem) unitInterval.zero_mem
      (by rw [heq 0 unitInterval.zero_mem, h0])
  have hφ1 : φ 1 = 1 :=
    hPi (hφ 1 unitInterval.one_mem) unitInterval.one_mem
      (by rw [heq 1 unitInterval.one_mem, h1])
  have hφi : InjOn φ I := fun u hu v hv h => hGi hu hv (by rw [← heq u hu, ← heq v hv, h])
  have hmono : StrictMonoOn φ I :=
    hφc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hφ0, hφ1]; exact zero_le_one) hφi
  rw [← StrongMarkov.ofFun_comp' hP hφ hφc hmono.monotoneOn hφ0 hφ1]
  exact N1_2.ofFun_congr fun u hu => (heq u hu).symm

/-- One side of the terminal exterior, read through an earlier rational cut: its values either lie
on the lifted tip of the restart or on the real line, which is mapped into the earlier past. -/
theorem cut_reading {e : PlaneRay} {t : ℝ} (hg : e.generated) (hx : e.X t ∈ Ioo 0 fullTurn)
    (hm : Mesh e t) (hinj : InjOn e.η (Iic t)) {a : ℚ} (ha : (a : ℝ) < t) (s : Side) :
    ∃ (b : ℝ≥0) (κ : ℝ≥0 → ℂ) (H : ℝ → ℂ), (a : ℝ) + b = t ∧ Continuous κ ∧ Continuous H ∧
      InjOn H I ∧
      (∀ u ∈ I, e.inv t (cpt (e.v t + u * (e.X t - s.select 0 fullTurn))) =
        e.inv a (pt (Complex.exp (Complex.I * H u)))) ∧
      (∀ u ∈ I, H u ∈ κ '' Icc 0 b ∨ (H u).im = 0) ∧ H 1 = κ b ∧ (H 0).im = 0 ∧
      (∀ r ≤ b, e.inv a (pt (Complex.exp (Complex.I * κ r))) = pt (e.η (a + r))) ∧
      (∀ z : ℂ, z.im = 0 → e.inv a (pt (Complex.exp (Complex.I * z))) ∈ pt '' e.trace a) := by
  set b : ℝ≥0 := (t - (a : ℝ)).toNNReal with hb
  have hbv : (b : ℝ) = t - a := Real.coe_toNNReal _ (by linarith)
  have hab : (a : ℝ) + b = t := by rw [hbv]; ring
  set W : Angle := (e.inward a).W with hWdef
  set g : Angle := fun r => 2 * π - e.X ((a : ℝ) + r) with hgdef
  have hmesh : PeriodicFrontier W g b := hm a ha
  have Gt := hg t
  have hA := Gt.2.2.2 (a : ℝ) ha.le
  have hstep : ∀ τ : ℝ≥0, τ ≤ b → e.step a τ := fun τ hτ =>
    hA.2.2.2 τ (by
      have : (τ : ℝ) ≤ b := NNReal.coe_le_coe.2 hτ
      linarith)
  have hgen : ∀ τ : ℝ≥0, τ ≤ b → diskGenerated W τ := fun τ hτ => (hstep τ hτ).1
  have hW : Continuous W := continuous_const.sub
    (((N24_5.continuous_U_of_generated hg).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hκ : Continuous (radialCoverTip W) := continuous_inward_coverTip hg a
  obtain ⟨hFc, -, hFim, -, -, hFexp, hFdeck⟩ := radialCoverInv_spec hW (hgen b le_rfl)
  set F : ℝ → ℂ := fun x => radialCoverInv W b x with hFdef
  have hFcont : Continuous F :=
    hFc.comp_continuous Complex.continuous_ofReal fun x => by simp
  set d : ℝ := W b with hd
  set f : ℝ := d + g b with hf
  have hgb : g b = 2 * π - e.X t := by simp only [hgdef, hab]
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hXt : 0 < e.X t ∧ e.X t < 2 * π := by
    have h := hx
    simp only [fullTurn, mem_Ioo] at h
    exact h
  have hdf : d < f := by rw [hf, hgb]; linarith [hXt.2]
  have hfd : f < d + 2 * π := by rw [hf, hgb]; linarith [hXt.1]
  have hd0 : liftedDriver W b 0 = d := by simp [liftedDriver, hd]
  have hd1 : liftedDriver W b (0 + 1) = d + 2 * π := by simp [liftedDriver, hd]
  have hf0 : liftedForce W g b 0 = f := by rw [liftedForce, hd0]
  have hFd : F d = radialCoverTip W b := rfl
  have hFd1 : F (d + 2 * π) = radialCoverTip W b + 2 * π := by
    have h := hFdeck (d : ℂ) 1
    simp only [Int.cast_one, mul_one] at h
    change radialCoverInv W b ((d + 2 * π : ℝ) : ℂ) = _
    push_cast
    exact h
  have hFinj : ∀ x ∈ Icc d (d + 2 * π), ∀ y ∈ Icc d (d + 2 * π), F x = F y → x = y := by
    intro x hx' y hy' h
    have := hmesh.interval_inj 0
    rw [hd0, hd1] at this
    exact this hx' hy' h
  have hKa : IsCompact (e.trace a) :=
    N24_3.compact_trace_of_continuous_prefix Gt.1 Gt.2.2.1 ha.le
  have hExt : Extended (e.inv a) disc (e.domain a) := hA.2.1.1.1
  have hfront : ∀ w ∈ circle, e.inv a (pt w) ∈ pt '' e.trace a := fun w hw =>
    frontier_unboundedComp_subset hKa (ArcNonconstancy.mapsTo_frontier hExt ⟨w, hw, rfl⟩)
  have hsew : ∀ z ∈ closure D, e.inv t (pt z) = e.inv a (pt (radialInv W b z)) := by
    intro z hz
    have h := (hstep b le_rfl).2.2 z hz
    rwa [hab] at h
  have hcis : ∀ z : ℂ, 0 ≤ z.im → Complex.exp (Complex.I * z) ∈ closure D := by
    intro z hz
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
    simpa using hz
  have hcisreal : ∀ x : ℝ, cis x = Complex.exp (Complex.I * x) := fun x => by
    unfold cis
    rw [mul_comm]
  have hterm : ∀ x : ℝ, e.inv t (pt (cis x)) = e.inv a (pt (Complex.exp (Complex.I * F x))) := by
    intro x
    rw [hcisreal, hsew _ (hcis _ (by simp)), ← hFexp (x : ℂ) (by simp)]
  have htip : ∀ ρ : ℝ≥0, ρ ≤ b →
      e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ))) = pt (e.η (a + ρ)) := by
    intro ρ hρ
    rw [radialCoverTip_exp hW (hgen ρ hρ)]
    exact (hstep ρ hρ).2.1
  have hreal : ∀ z : ℂ, z.im = 0 →
      e.inv a (pt (Complex.exp (Complex.I * z))) ∈ pt '' e.trace a := by
    intro z hz
    refine hfront _ ?_
    rw [circle, mem_sphere_zero_iff_norm, Complex.norm_exp]
    simp [hz]
  -- the driver and the force on the circle
  have hwcis : cis d = cis (e.w t) := by
    rw [hd, hWdef, N20_0.inward_cis_exteriorDriver]
    show cis (-e.U ((a : ℝ) + b)) = cis (-fracTurn (e.U t))
    rw [hab]
    have he : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by simp [cis, Complex.exp_neg]
    have hfr : ∀ x : ℝ, cis (fracTurn x) = cis x := fun x => by
      have h := Complex.norm_mul_exp_arg_mul_I (cis x)
      rw [N74_1Full.norm_cis', Complex.ofReal_one, one_mul] at h
      exact h
    rw [he, he, hfr]
  have hper : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by
    simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hcisv : ∀ y : ℝ, cis (e.v t + y) = cis (f + y) := by
    intro y
    have h1 : e.v t + y + (d - e.w t) + 2 * π = f + y := by
      unfold PlaneRay.v
      rw [hf, hgb]
      ring
    have h2 : cis (d - e.w t) = 1 := by
      have h3 : cis (d - e.w t) * cis (e.w t) = cis d := by
        rw [← hper]
        ring_nf
      have h4 : cis (e.w t) ≠ 0 := by
        unfold cis
        exact Complex.exp_ne_zero _
      rw [hwcis] at h3
      exact mul_right_cancel₀ h4 (by rw [h3, one_mul])
    have h5 : cis (2 * π) = 1 := by
      unfold cis
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [← h1, hper _ (2 * π), hper (e.v t + y), h2, h5, mul_one, mul_one]
  -- the strands and the base
  have himg : ∀ x ∈ Icc d (d + 2 * π),
      F x ∈ liftedStrand W b 0 ∨ F x ∈ liftedBase W 0 ∨ F x ∈ liftedStrand W b 1 := by
    intro x hx'
    have h := hmesh.interval_image 0
    rw [hd0, hd1] at h
    rcases h hx' with (h0 | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
  have hsub1 : liftedStrand W b 1 ⊆ liftedRight W b (0 + 1) :=
    liftedStrand_subset_right (by omega)
  have hsub0 : liftedStrand W b 0 ⊆ liftedLeft W b 0 := liftedStrand_subset_left le_rfl
  have hclosed : ∀ j : ℤ, IsClosed (liftedStrand W b j) := fun j =>
    (isCompact_Icc.image (hκ.add continuous_const)).isClosed
  have hbase : IsClosed (liftedBase W 0) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hbefore : ∀ x ∈ Icc d f, F x ∈ liftedStrand W b 0 ∨ F x ∈ liftedBase W 0 := by
    have h1 : Ico d f ⊆ F ⁻¹' (liftedStrand W b 0 ∪ liftedBase W 0) := by
      intro x hx'
      rcases himg x ⟨hx'.1, (hx'.2.trans hfd).le⟩ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hmesh.before_force 0 x (by rw [hd0, hf0]; exact hx') (hsub1 h)).elim
    have h := closure_minimal h1 (((hclosed 0).union hbase).preimage hFcont)
    rwa [closure_Ico hdf.ne] at h
  have hafter : ∀ x ∈ Icc f (d + 2 * π), F x ∈ liftedBase W 0 ∨ F x ∈ liftedStrand W b 1 := by
    have h1 : Ioc f (d + 2 * π) ⊆ F ⁻¹' (liftedBase W 0 ∪ liftedStrand W b 1) := by
      intro x hx'
      rcases himg x ⟨(hdf.trans hx'.1).le, hx'.2⟩ with h | h | h
      · exact (hmesh.after_force 0 x (by rw [hf0, hd1]; exact hx') (hsub0 h)).elim
      · exact Or.inl h
      · exact Or.inr h
    have h := closure_minimal h1 ((hbase.union (hclosed 1)).preimage hFcont)
    rwa [closure_Ioc hfd.ne] at h
  have hstrand0 : ∀ z ∈ liftedStrand W b 0, z ∈ radialCoverTip W '' Icc 0 b := by
    rintro z ⟨r, hr, rfl⟩
    exact ⟨r, hr, by simp⟩
  have hstrand1 : ∀ z ∈ liftedStrand W b 1, z - 2 * π ∈ radialCoverTip W '' Icc 0 b := by
    rintro z ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    push_cast
    ring
  have hbaseim : ∀ z ∈ liftedBase W 0, z.im = 0 := by
    rintro z ⟨y, -, rfl⟩
    simp
  have hfim : (F f).im = 0 := by
    rcases hbefore f (right_mem_Icc.2 hdf.le) with h0 | h0
    swap
    · exact hbaseim _ h0
    rcases hafter f (left_mem_Icc.2 hfd.le) with h1 | h1
    · exact hbaseim _ h1
    obtain ⟨r, hr, h⟩ := hstrand0 _ h0
    obtain ⟨r', hr', h'⟩ := hstrand1 _ h1
    have h3 : e.η (a + r) = e.η (a + r') := by
      refine OnePoint.coe_injective (?_ : pt (e.η (a + r)) = pt (e.η (a + r')))
      rw [← htip r hr.2, ← htip r' hr'.2, h, h']
      congr 2
      rw [show Complex.I * (F f - 2 * π) = Complex.I * F f - 2 * π * Complex.I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hle : ∀ q : ℝ≥0, q ≤ b → (a : ℝ) + q ∈ Iic t := fun q hq => by
      have : (q : ℝ) ≤ b := NNReal.coe_le_coe.2 hq
      exact mem_Iic.2 (by linarith)
    have h4 : r = r' := NNReal.coe_injective (add_left_cancel (hinj (hle r hr.2) (hle r' hr'.2) h3))
    rw [← h4, h] at h'
    have h0 : (2 * π : ℂ) = 0 := by linear_combination h'
    exact (Complex.ofReal_ne_zero.2 h2π.ne' (by push_cast; exact h0)).elim
  -- the two sides
  have hIf0 : Icc d f ⊆ Icc d (d + 2 * π) := Icc_subset_Icc le_rfl hfd.le
  have hIf1 : Icc f (d + 2 * π) ⊆ Icc d (d + 2 * π) := Icc_subset_Icc hdf.le le_rfl
  cases s
  · have hmem : ∀ u ∈ I, f + u * e.X t ∈ Icc f (d + 2 * π) := by
      intro u hu
      have h1 : d + 2 * π = f + e.X t := by rw [hf, hgb]; ring
      rw [h1]
      exact ⟨by nlinarith [hu.1, hXt.1], by nlinarith [hu.2, hXt.1]⟩
    refine ⟨b, radialCoverTip W, fun u => F (f + u * e.X t) - 2 * π, hab, hκ,
      (hFcont.comp (by fun_prop)).sub continuous_const, ?_, ?_, ?_, ?_, ?_, htip, hreal⟩
    · intro u hu v hv h
      have h1 := hFinj _ (hIf1 (hmem u hu)) _ (hIf1 (hmem v hv)) (sub_left_inj.1 h)
      exact mul_right_cancel₀ hXt.1.ne' (add_left_cancel h1)
    · intro u _
      change e.inv t (cpt (e.v t + u * (e.X t - 0))) = _
      rw [sub_zero]
      change e.inv t (pt (cis (e.v t + u * e.X t))) = _
      rw [hcisv, hterm]
      congr 2
      rw [show Complex.I * (F (f + u * e.X t) - 2 * π) =
          Complex.I * F (f + u * e.X t) - 2 * π * Complex.I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    · intro u hu
      rcases hafter _ (hmem u hu) with h | h
      · refine Or.inr ?_
        have := hbaseim _ h
        simpa using this
      · exact Or.inl (hstrand1 _ h)
    · have h1 : f + 1 * e.X t = d + 2 * π := by rw [hf, hgb]; ring
      change F (f + 1 * e.X t) - 2 * π = _
      rw [h1, hFd1]
      ring
    · change (F (f + 0 * e.X t) - 2 * π).im = 0
      rw [zero_mul, add_zero]
      simpa using hfim
  · have hδ : e.X t - 2 * π < 0 := by linarith [hXt.2]
    have hmem : ∀ u ∈ I, f + u * (e.X t - 2 * π) ∈ Icc d f := by
      intro u hu
      have h1 : d = f + (e.X t - 2 * π) := by rw [hf, hgb]; ring
      rw [h1]
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    refine ⟨b, radialCoverTip W, fun u => F (f + u * (e.X t - 2 * π)), hab, hκ,
      hFcont.comp (by fun_prop), ?_, ?_, ?_, ?_, ?_, htip, hreal⟩
    · intro u hu v hv h
      have h1 := hFinj _ (hIf0 (hmem u hu)) _ (hIf0 (hmem v hv)) h
      exact mul_right_cancel₀ hδ.ne (add_left_cancel h1)
    · intro u _
      change e.inv t (pt (cis (e.v t + u * (e.X t - 2 * π)))) = _
      rw [hcisv, hterm]
    · intro u hu
      rcases hbefore _ (hmem u hu) with h | h
      · exact Or.inl (hstrand0 _ h)
      · exact Or.inr (hbaseim _ h)
    · have h1 : f + 1 * (e.X t - 2 * π) = d := by rw [hf, hgb]; ring
      change F (f + 1 * (e.X t - 2 * π)) = _
      rw [h1, hFd]
    · change (F (f + 0 * (e.X t - 2 * π))).im = 0
      rw [zero_mul, add_zero]
      exact hfim

theorem plain {e : PlaneRay} {t : ℝ} (hg : e.generated) (ho : e.ordinaryTo t)
    (hf : e.freshTip t) (hx : e.X t ∈ Ioo 0 fullTurn) (hm : Mesh e t) (hr : Repeats e t = ∅) :
    ∀ s, e.outerArc t s = e.prefixTo t := by
  intro s
  have hne : ∀ r ≤ t, e.η r ≠ 0 := fun r hr' => (ho.2.2 r hr').1
  have hinj : InjOn e.η (Iic t) := by
    intro x hx' y hy' h
    by_contra hxy
    wlog hlt : x < y generalizing x y
    · exact this hy' hx' h.symm (Ne.symm hxy)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy))
    rcases (mem_Iic.1 hy').lt_or_eq with hyt | hyt
    · have h1 : y ∈ Repeats e t := ⟨hyt, x, hlt, h⟩
      rw [hr] at h1
      exact h1
    · exact hf.2 ⟨x, mem_Iio.2 (hyt ▸ hlt), by rw [h, hyt]⟩
  have hδ : e.X t - s.select 0 fullTurn ≠ 0 := by
    have h := hx
    simp only [mem_Ioo] at h
    cases s
    · change e.X t - 0 ≠ 0
      rw [sub_zero]
      exact h.1.ne'
    · change e.X t - fullTurn ≠ 0
      exact (sub_neg.2 h.2).ne
  set G : ℝ → Sph := fun u => e.inv t (cpt (e.v t + u * (e.X t - s.select 0 fullTurn))) with hGdef
  set P : ℝ → Sph := fun τ => if τ ≤ 0 then pt 0 else pt (e.η (t + Real.log τ)) with hPdef
  change Curve.ofFun G = Curve.ofFun P
  have hExtT : Extended (e.inv t) disc (e.domain t) := ((hg t).2.2.2 t le_rfl).2.1.1.1
  -- points that are new after a cut are not in the earlier past
  have hnotold : ∀ a r : ℝ, a < r → r ≤ t → pt (e.η r) ∉ pt '' e.trace a := by
    rintro a r har hrt ⟨q, hq, h⟩
    rw [OnePoint.coe_injective h] at hq
    rcases hq with h0 | ⟨v, hv, hv'⟩
    · exact hne r hrt h0
    · have hva : v ≤ a := hv
      have := hinj (mem_Iic.2 (hva.trans (har.le.trans hrt))) (mem_Iic.2 hrt) hv'
      linarith
  have hold : ∀ p : Sph, (∀ a : ℚ, (a : ℝ) < t → p ∈ pt '' e.trace a) → p = pt 0 := by
    intro p hp
    obtain ⟨a₀, ha₀⟩ := exists_rat_lt t
    obtain ⟨q, -, rfl⟩ := hp a₀ ha₀
    by_contra hq
    have hq0 : q ≠ 0 := fun h => hq (by rw [h])
    obtain ⟨R, hR⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.1 (hg t).1) ‖q‖ (norm_pos_iff.2 hq0))
    obtain ⟨a, ha⟩ := exists_rat_lt (min R t)
    obtain ⟨q', hq', h⟩ := hp a (ha.trans_le (min_le_right _ _))
    rw [OnePoint.coe_injective h] at hq'
    rcases hq' with h0 | ⟨v, hv, hv'⟩
    · exact hq0 h0
    · have hva : v ≤ (a : ℝ) := hv
      have h1 := hR v (hva.trans (ha.le.trans (min_le_left _ _)))
      rw [hv', dist_zero_right] at h1
      exact lt_irrefl _ h1
  have hmono : ∀ a : ℝ, a ≤ t → pt '' e.trace a ⊆ pt '' e.trace t := fun a ha =>
    image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 ha)))
  -- every value is on the past
  have hGtr : ∀ u ∈ I, G u ∈ pt '' e.trace t := by
    intro u hu
    obtain ⟨a, ha⟩ := exists_rat_lt t
    obtain ⟨b, κ, H, hab, -, -, -, hval, hdich, -, -, htip, hreal⟩ :=
      cut_reading hg hx hm hinj ha s
    change e.inv t (cpt (e.v t + u * (e.X t - s.select 0 fullTurn))) ∈ _
    rw [hval u hu]
    rcases hdich u hu with ⟨r, hr', h⟩ | h
    · have : (r : ℝ) ≤ b := NNReal.coe_le_coe.2 hr'.2
      rw [← h, htip r hr'.2]
      exact ⟨_, Or.inr ⟨_, mem_Iic.2 (by linarith), rfl⟩, rfl⟩
    · exact hmono a ha.le (hreal _ h)
  have hG0 : G 0 = pt 0 := by
    refine hold _ fun a ha => ?_
    obtain ⟨b, κ, H, -, -, -, -, hval, -, -, h0, -, hreal⟩ := cut_reading hg hx hm hinj ha s
    change e.inv t (cpt (e.v t + 0 * (e.X t - s.select 0 fullTurn))) ∈ _
    rw [hval 0 unitInterval.zero_mem]
    exact hreal _ h0
  have hG1 : G 1 = pt (e.η t) := by
    have h : cis (e.v t + 1 * (e.X t - s.select 0 fullTurn)) = cis (e.w t) := by
      cases s
      · change cis (e.v t + 1 * (e.X t - 0)) = _
        rw [show e.v t + 1 * (e.X t - 0) = e.w t by unfold PlaneRay.v; ring]
      · change cis (e.v t + 1 * (e.X t - fullTurn)) = _
        rw [show e.v t + 1 * (e.X t - fullTurn) = e.w t - 2 * π by
          unfold PlaneRay.v fullTurn; ring]
        unfold cis
        rw [show ((e.w t - 2 * π : ℝ) : ℂ) * Complex.I =
            (e.w t : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    change e.inv t (pt (cis (e.v t + 1 * (e.X t - s.select 0 fullTurn)))) = _
    rw [h]
    exact ((hg t).2.2.2 t le_rfl).2.1.2
  have hGc : ContinuousOn G I := by
    refine hExtT.2.comp (OnePoint.continuous_coe.comp (by unfold cis; fun_prop)).continuousOn
      fun u _ => ArcNonconstancy.unitCircle_subset ⟨_, ?_, rfl⟩
    rw [circle, mem_sphere_zero_iff_norm]
    exact N74_1Full.norm_cis' _
  -- only the start of the side reads the seed
  have hzero : ∀ u ∈ I, G u = pt 0 → u = 0 := by
    intro u hu h0
    by_contra hu0
    have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hflat : ∀ u' ∈ Ioo (0 : ℝ) u, G u' = pt 0 := by
      intro u' hu'
      have hu'I : u' ∈ I := ⟨hu'.1.le, hu'.2.le.trans hu.2⟩
      refine hold _ fun a ha => ?_
      obtain ⟨b, κ, H, hab, hκ, hHc, hHi, hval, hdich, h1, -, htip, hreal⟩ :=
        cut_reading hg hx hm hinj ha s
      have hle : ∀ r : ℝ≥0, r ≤ b → (a : ℝ) + r ≤ t := fun r hr' => by
        have : (r : ℝ) ≤ b := NNReal.coe_le_coe.2 hr'
        linarith
      have hGu : ∀ z ∈ I, G z = e.inv a (pt (Complex.exp (Complex.I * H z))) := hval
      have huim : (H u).im = 0 := by
        rcases hdich u hu with ⟨r, hr', h⟩ | h
        · have h2 : pt (e.η (a + r)) = pt 0 := by rw [← htip r hr'.2, h, ← hGu u hu, h0]
          exact (hne _ (hle r hr'.2) (OnePoint.coe_injective h2)).elim
        · exact h
      have hu'im : (H u').im = 0 := by
        by_contra him
        have hu'κ := (hdich u' hu'I).resolve_right him
        have h1κ : H 1 ∈ κ '' Icc 0 b := ⟨b, right_mem_Icc.2 zero_le, h1.symm⟩
        have meet : ∀ x y : ℝ, x ≤ y → Icc x y ⊆ I →
            (Icc x y ∩ H ⁻¹' (κ '' Icc 0 b)).Nonempty →
            (Icc x y ∩ H ⁻¹' {z | z.im = 0}).Nonempty → ∃ c ∈ Icc x y, H c = κ 0 := by
          intro x y _ hsub hs1 hs2
          have h := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := x) (b := y))
            (H ⁻¹' (κ '' Icc 0 b)) (H ⁻¹' {z | z.im = 0})
            ((isCompact_Icc.image hκ).isClosed.preimage hHc)
            ((isClosed_eq Complex.continuous_im continuous_const).preimage hHc)
            (fun z hz => hdich z (hsub hz)) hs1 hs2
          obtain ⟨c, hc, ⟨r, hr', h⟩, him0⟩ := h
          refine ⟨c, hc, ?_⟩
          have hr0 : r = 0 := by
            by_contra hr0
            have h2 := hreal _ him0
            rw [← h, htip r hr'.2] at h2
            refine hnotold a (a + r) ?_ (hle r hr'.2) h2
            have : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)
            linarith
          rw [← h, hr0]
        obtain ⟨c₁, hc₁, e₁⟩ := meet u' u hu'.2.le
          (fun z hz => ⟨hu'I.1.trans hz.1, hz.2.trans hu.2⟩)
          ⟨u', left_mem_Icc.2 hu'.2.le, hu'κ⟩ ⟨u, right_mem_Icc.2 hu'.2.le, huim⟩
        obtain ⟨c₂, hc₂, e₂⟩ := meet u 1 hu.2 (fun z hz => ⟨hu.1.trans hz.1, hz.2⟩)
          ⟨1, right_mem_Icc.2 hu.2, h1κ⟩ ⟨u, left_mem_Icc.2 hu.2, huim⟩
        have hc₁I : c₁ ∈ I := ⟨hu'I.1.trans hc₁.1, hc₁.2.trans hu.2⟩
        have hc₂I : c₂ ∈ I := ⟨hu.1.trans hc₂.1, hc₂.2⟩
        have hc12 : c₁ = c₂ := hHi hc₁I hc₂I (e₁.trans e₂.symm)
        have hc1u : c₁ = u := le_antisymm hc₁.2 (hc12 ▸ hc₂.1)
        have h2 : pt (e.η (a + (0 : ℝ≥0))) = pt 0 := by
          rw [← htip 0 zero_le, ← e₁, hc1u, ← hGu u hu, h0]
        exact hne _ (hle 0 zero_le) (OnePoint.coe_injective h2)
      rw [hGu u' hu'I]
      exact hreal _ hu'im
    set δ : ℝ := e.X t - s.select 0 fullTurn with hδdef
    have hflat' : ∀ θ : ℝ, (θ - e.v t) / δ ∈ Ioo 0 u → e.inv t (cpt θ) = pt 0 := by
      intro θ hθ
      have h : e.inv t (cpt (e.v t + (θ - e.v t) / δ * δ)) = pt 0 := hflat _ hθ
      rwa [div_mul_cancel₀ _ hδ, add_sub_cancel] at h
    rcases lt_or_gt_of_ne hδ with h | h
    · refine ArcNonconstancy.not_const_on_arc hExtT (a := e.v t + u * δ) (b := e.v t)
        (by nlinarith) (pt 0) fun θ hθ => hflat' θ ⟨?_, ?_⟩
      · exact div_pos_of_neg_of_neg (by linarith [hθ.2]) h
      · rw [div_lt_iff_of_neg h]
        linarith [hθ.1]
    · refine ArcNonconstancy.not_const_on_arc hExtT (a := e.v t) (b := e.v t + u * δ)
        (by nlinarith) (pt 0) fun θ hθ => hflat' θ ⟨?_, ?_⟩
      · exact div_pos (by linarith [hθ.1]) h
      · rw [div_lt_iff₀ h]
        linarith [hθ.2]
  have hGi : InjOn G I := by
    intro u₁ h1 u₂ h2 heq
    by_cases h0 : G u₁ = pt 0
    · rw [hzero u₁ h1 h0, hzero u₂ h2 (heq ▸ h0)]
    obtain ⟨q, hq, hqG⟩ := hGtr u₁ h1
    rcases hq with hq0 | ⟨r, hr', hrq⟩
    · exact (h0 (by rw [← hqG, show q = 0 from hq0])).elim
    have hrt : r ≤ t := hr'
    obtain ⟨a, har⟩ := exists_rat_lt r
    have ha : (a : ℝ) < t := har.trans_le hrt
    obtain ⟨b, κ, H, hab, -, -, hHi, hval, hdich, -, -, htip, hreal⟩ :=
      cut_reading hg hx hm hinj ha s
    have hGu : ∀ z ∈ I, G z = e.inv a (pt (Complex.exp (Complex.I * H z))) := hval
    have hread : ∀ z ∈ I, G z = pt (e.η r) →
        ∃ ρ : ℝ≥0, (a : ℝ) + ρ = r ∧ H z = κ ρ := by
      intro z hz hzr
      rcases hdich z hz with ⟨ρ, hρ, h⟩ | h
      · refine ⟨ρ, ?_, h.symm⟩
        have h3 : pt (e.η (a + ρ)) = pt (e.η r) := by rw [← htip ρ hρ.2, h, ← hGu z hz, hzr]
        have : (ρ : ℝ) ≤ b := NNReal.coe_le_coe.2 hρ.2
        exact hinj (mem_Iic.2 (by linarith)) hr' (OnePoint.coe_injective h3)
      · have h3 := hreal _ h
        rw [← hGu z hz, hzr] at h3
        exact (hnotold a r har hrt h3).elim
    have hG1r : G u₁ = pt (e.η r) := by rw [← hqG, hrq]
    obtain ⟨ρ₁, e₁, k₁⟩ := hread u₁ h1 hG1r
    obtain ⟨ρ₂, e₂, k₂⟩ := hread u₂ h2 (heq ▸ hG1r)
    have h12 : ρ₁ = ρ₂ := NNReal.coe_injective (add_left_cancel (e₁.trans e₂.symm))
    exact hHi h1 h2 (by rw [k₁, k₂, h12])
  -- the past is an embedded arc
  have hPe : ∀ τ, P τ = pt (N30_1PrefixParts.prefixParam e.η 0 t τ) := by
    intro τ
    simp only [hPdef, N30_1PrefixParts.prefixParam]
    split_ifs <;> rfl
  have hPc : ContinuousOn P I :=
    (OnePoint.continuous_coe.comp_continuousOn
      (N30_1PrefixParts.continuousOn_prefixParam (hg t).2.2.1 (hg t).1)).congr fun τ _ => hPe τ
  have hlog : ∀ τ ∈ I, t + Real.log τ ≤ t := fun τ hτ => by
    have := Real.log_nonpos hτ.1 hτ.2
    linarith
  have hPi : InjOn P I := by
    intro x hx' y hy' h
    simp only [hPdef] at h
    split_ifs at h with h1 h2 h2
    · exact (le_antisymm h1 hx'.1).trans (le_antisymm h2 hy'.1).symm
    · exact (hne _ (hlog y hy') (OnePoint.coe_injective h).symm).elim
    · exact (hne _ (hlog x hx') (OnePoint.coe_injective h)).elim
    · have h3 := hinj (mem_Iic.2 (hlog x hx')) (mem_Iic.2 (hlog y hy')) (OnePoint.coe_injective h)
      exact Real.log_injOn_pos (lt_of_not_ge h1) (lt_of_not_ge h2) (add_left_cancel h3)
  have hPtr : ∀ p ∈ pt '' e.trace t, p ∈ P '' I := by
    rintro p ⟨q, hq | ⟨r, hr', hrq⟩, rfl⟩
    · refine ⟨0, unitInterval.zero_mem, ?_⟩
      simp only [hPdef, le_refl, if_true]
      rw [show q = 0 from hq]
    · have hrt : r ≤ t := hr'
      refine ⟨Real.exp (r - t), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
      · rw [Real.exp_le_one_iff]
        linarith
      · simp only [hPdef, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
        rw [add_sub_cancel, hrq]
  refine ofFun_eq_of_mem_arc hPc hPi hGc hGi (fun u hu => hPtr _ (hGtr u hu)) ?_ ?_
  · rw [hG0]
    simp only [hPdef, le_refl, if_true]
  · rw [hG1]
    simp only [hPdef, if_neg (not_le.2 zero_lt_one), Real.log_one, add_zero]

end IGBlueprint.Lib.N29_6
