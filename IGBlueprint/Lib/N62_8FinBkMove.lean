import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N62_8FinBkOne
import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N25_6FinRed

/-!
# Node 62.8: the flow line heights move with a conformal chart

`banked_carry`: a chart `f` on a window `V` carries the passage `v` near `u` onto the passage `a` near `s`, and the field `h'`
on `V` is the field `h` read through `f`, up to a constant `c`. If `h'` has the flow line heights on `v` at `u`, then `h` has
them on `a` at `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

theorem argOf_cancel {x y : ℝ} {z w : ℂ} (h : ArgOf x (z * w)) (hz : ArgOf y z) : ArgOf (x - y) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul h.1
  obtain ⟨j, hj⟩ := argOf_diff h (argOf_mul hz (argOf_arg hw))
  have := argOf_add_turn (argOf_arg hw) j
  rwa [show w.arg + j * fullTurn = x - y by linarith] at this

/-- The diagonal of the turn of a conformal map is continuous. -/
theorem diag_cont {D : Set ℂ} (hc : Convex ℝ D) (ho : IsOpen D) (hne : D.Nonempty) {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {α : ℂ → ℝ} (hd : DifferentiableOn ℂ Φ D) (hi : InjOn Φ D) (hL : PairLift D Φ L)
    (hα : ∀ z ∈ D, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) : ContinuousOn α D := by
  have hcD : Convex ℝ (D ×ˢ D) := hc.prod hc
  obtain ⟨ℓ, hℓ, hℓe⟩ := N29_5Fin.exists_log_convex hcD (ho.prod ho) (hne.prod hne)
    (N29_5Fin.continuousOn_dslope ho hd) fun p hp => N29_5Fin.dslope_ne_zero ho hd hi hp.1 hp.2
  have hlift : ∀ p ∈ D ×ˢ D, ArgOf (ℓ p).im (dslope Φ p.1 p.2) := fun p hp => by
    refine ⟨N29_5Fin.dslope_ne_zero ho hd hi hp.1 hp.2, ?_⟩
    rw [← hℓe p hp, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hΘ : ContinuousOn (fun p => (ℓ p).im) (D ×ˢ D) := Complex.continuous_im.comp_continuousOn hℓ
  set P : Set (ℂ × ℂ) := {p | p ∈ D ×ˢ D ∧ p.1.im < p.2.im} with hP
  have hPne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp h => by have := hp.2; rw [h] at this; exact lt_irrefl _ this
  have hPc : Convex ℝ P := by
    refine hcD.inter fun p hp q hq a b ha hb hab => ?_
    have h1 : p.1.im < p.2.im := hp
    have h2 : q.1.im < q.2.im := hq
    change (a • p.1 + b • q.1).im < (a • p.2 + b • q.2).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hb]
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (x := fun p : ℂ × ℂ => L p.1 p.2) hPc.isPreconnected
    (hL.1.mono fun p hp => ⟨hp.1.1, hp.1.2, hPne p hp⟩) (hΘ.mono fun p hp => hp.1)
    (fun p hp => by
      rw [dslope_of_ne _ (hPne p hp).symm, slope_def_field]
      exact (hL.2 _ hp.1.1 _ hp.1.2 (hPne p hp)).1) fun p hp => hlift p hp.1
  have h1 : ContinuousOn (fun z => (ℓ (z, z)).im + j * (2 * π)) D :=
    (hΘ.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩).add continuousOn_const
  refine h1.congr fun z hz => ?_
  have h2 : Tendsto (fun y : ℝ => z + y * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun y : ℝ => z + y * Complex.I) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have him : ∀ y : ℝ, (z + y * Complex.I).im = z.im + y := fun y => by simp
  have h3 : Tendsto (fun y : ℝ => z + y * Complex.I) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy he
    have h4 := congrArg Complex.im he
    rw [him] at h4
    have : 0 < y := hy
    linarith
  have h5 : Tendsto (fun y : ℝ => (ℓ (z, z + y * Complex.I)).im + j * (2 * π)) (𝓝[>] 0)
      (𝓝 ((ℓ (z, z)).im + j * (2 * π))) := by
    refine Tendsto.add_const _ (((hΘ (z, z) ⟨hz, hz⟩).continuousAt ((ho.prod ho).mem_nhds ⟨hz, hz⟩)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds h2))
  refine tendsto_nhds_unique (((hα z hz).comp h3).congr' ?_) h5
  filter_upwards [h2.eventually (ho.mem_nhds hz), self_mem_nhdsWithin] with y hy hy'
  exact hj (z, z + y * Complex.I) ⟨⟨hz, hy⟩, by rw [him]; have : 0 < y := hy'; linarith⟩

/-- The pair lift of a chart divided by another. -/
theorem pair_quot {B V : Set ℂ} {f Φ ψ : ℂ → ℂ} {L T : ℂ → ℂ → ℝ} (hL : PairLift B Φ L) (hT : PairLift V f T)
    (hψ : ContinuousOn ψ B) (hm : MapsTo ψ B V) (hf : ∀ z ∈ B, f (ψ z) = Φ z) :
    PairLift B ψ fun z w => L z w - T (ψ z) (ψ w) := by
  have hne : ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ψ z ≠ ψ w := fun z hz w hw hzw he =>
    pairLift_ne hL hz hw hzw (by rw [← hf z hz, ← hf w hw, he])
  refine ⟨hL.1.sub ?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · exact hT.1.comp (f := fun q : ℂ × ℂ => (ψ q.1, ψ q.2))
      ((hψ.comp continuousOn_fst fun q hq => hq.1).prodMk (hψ.comp continuousOn_snd fun q hq => hq.2.1))
      fun q hq => ⟨hm hq.1, hm hq.2.1, hne _ hq.1 _ hq.2.1 hq.2.2⟩
  · have h1 := (hL.2 z hz w hw hzw).1
    have h2 := (hT.2 _ (hm hz) _ (hm hw) (hne z hz w hw hzw)).1
    refine argOf_cancel (z := (f (ψ w) - f (ψ z)) / (ψ w - ψ z)) ?_ h2
    rw [hf z hz, hf w hw, div_mul_div_cancel₀ (sub_ne_zero.2 (hne z hz w hw hzw).symm)]
    exact h1
  · dsimp only
    rw [(hL.2 z hz w hw hzw).2, (hT.2 _ (hm hz) _ (hm hw) (hne z hz w hw hzw)).2]

/-- The passage `v` near `u` is carried onto `a` near `s`; `c` is the constant between the two fields. -/
structure Carries (k c : ℝ) (V : Set ℂ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a v : Passage) (I : Set ℝ) (t : ℝ → ℝ) : Prop where
  sub : I ⊆ a.I
  maps : MapsTo t I v.I
  mono : StrictMonoOn t I
  cont : ContinuousOn t I
  pos : ∀ r ∈ I, v.pos (t r) ∈ V ∧ f (v.pos (t r)) = a.pos r
  arg : ∀ r ∈ I, ∀ w ∈ I, r < w →
    a.offset + c + chi k * a.arg r w = v.offset + chi k * (v.arg (t r) (t w) + T (v.pos (t r)) (v.pos (t w)))

theorem Carries.height {k c : ℝ} {V : Set ℂ} {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {a v : Passage} {I : Set ℝ} {t : ℝ → ℝ}
    (C : Carries k c V f T a v I t) (hT : PairLift V f T) {σ : Side} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ} {ψ : ℂ → ℂ} {x y : ℝ}
    (hx : ρ x ∈ I) (hy : ρ y ∈ I) (hxy : ρ x ≠ ρ y) (px : ψ x = v.pos (t (ρ x))) (py : ψ y = v.pos (t (ρ y)))
    (hne : ψ x ≠ ψ y) :
    bankHeight k v σ (fun z w => L z w - T (ψ z) (ψ w)) (fun x => t (ρ x)) x y - c = bankHeight k a σ L ρ x y := by
  unfold bankHeight
  dsimp only
  rcases lt_or_gt_of_ne hxy with h | h
  · have h1 := C.mono hx hy h
    have h2 := C.arg _ hx _ hy h
    rw [min_eq_left h.le, max_eq_right h.le, min_eq_left h1.le, max_eq_right h1.le, px, py]
    linarith
  · have h1 := C.mono hy hx h
    have h2 := C.arg _ hy _ hx h
    rw [min_eq_right h.le, max_eq_left h.le, min_eq_right h1.le, max_eq_left h1.le,
      (hT.2 _ (px ▸ (C.pos _ hx).1) _ (py ▸ (C.pos _ hy).1) hne).2, px, py]
    linarith

variable {O W V : Window} {h : Fld O} {h' : Fld W} {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {β : ℂ → ℝ} {k c : ℝ}
  {a v : Passage} {s u : ℝ} {I : Set ℝ} {t : ℝ → ℝ}

/-- **The flow line heights move with a chart.** -/
theorem banked_carry (hVW : V ≤ W) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points O)) (hβ : ContinuousOn β (points V)) (hT : PairLift (points V) f T)
    (hdiag : ∀ z ∈ points V, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z)))
    (hf : restrictField V h' = shift (coordField V f β (chi k) h) c)
    (C : Carries k c (points V) f T a v I t) (hI : I ∈ 𝓝 s) (hts : t s = u) (hb : Banked k h' v u) : Banked k h a s := by
  intro σ r Φ L α ρ S hΦ
  have hr := S.pos
  have hs := mem_of_mem_nhds hI
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hO : IsOpen (f '' points V) := N24_3Fin.isOpen_image V.isOpen hd hi
  have hΦ0 : Φ 0 ∈ f '' points V := by
    have := (S.mem 0 h0).2
    rw [Complex.ofReal_zero, S.at_] at this
    rw [this, ← (C.pos s hs).2]; exact mem_image_of_mem _ (C.pos s hs).1
  -- a small radius
  have hb0 : (0 : ℂ) ∈ base r := by have := mem_base h0; rwa [Complex.ofReal_zero] at this
  obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (S.cont 0 hb0 (hO.mem_nhds hΦ0))
  have hρ0 : ContinuousAt ρ 0 := S.time.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhds_iff.1 (hρ0 (by rw [S.at_]; exact hI))
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ > 0, r₀ ≤ r ∧ r₀ ≤ r₁ ∧ r₀ ≤ r₂ :=
    ⟨min r (min r₁ r₂), lt_min hr (lt_min hr₁ hr₂), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hB : base r₀ ⊆ base r := base_mono' hle.1
  have hH : halfDisk r₀ ⊆ halfDisk r := half_mono hle.1
  have hJ : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith [hle.1]) hle.1
  have hin : MapsTo Φ (base r₀) (f '' points V) := fun z hz =>
    h1 ⟨mem_ball_zero_iff.2 (hz.2.trans_le hle.2.1), hB hz⟩
  have hρI : ∀ x ∈ Ioo (-r₀) r₀, ρ x ∈ I := fun x hx => h2 (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1, hle.2.2], by linarith [hx.2, hle.2.2]⟩)
  -- the chart read below
  set g := Function.invFunOn f (points V) with hg
  have g1 : ∀ p ∈ f '' points V, g p ∈ points V := fun p hp => Function.invFunOn_mem hp
  have g2 : ∀ p ∈ f '' points V, f (g p) = p := fun p hp => Function.invFunOn_eq hp
  have g3 : DifferentiableOn ℂ g (f '' points V) := N11_1FinGeo.inv_diff V.isOpen hd hi
  set ψ : ℂ → ℂ := fun z => g (Φ z) with hψ
  have p1 : MapsTo ψ (base r₀) (points V) := fun z hz => g1 _ (hin hz)
  have p2 : ∀ z ∈ base r₀, f (ψ z) = Φ z := fun z hz => g2 _ (hin hz)
  have p3 : ContinuousOn ψ (base r₀) := g3.continuousOn.comp (S.cont.mono hB) hin
  have p4 : DifferentiableOn ℂ ψ (halfDisk r₀) := g3.comp (S.diff.mono hH) (hin.mono_left half_base)
  have p5 : InjOn ψ (base r₀) := fun z hz w hw hzw => S.inj (hB hz) (hB hw) (by rw [← p2 z hz, ← p2 w hw, hzw])
  have p6 : ∀ x ∈ Ioo (-r₀) r₀, ψ x = v.pos (t (ρ x)) := fun x hx => by
    obtain ⟨q1, q2⟩ := C.pos _ (hρI x hx)
    refine hi (p1 (mem_base hx)) q1 ?_
    rw [p2 _ (mem_base hx), q2]; exact (S.mem x (hJ hx)).2
  have S' : SideChart v σ u r₀ ψ (fun z w => L z w - T (ψ z) (ψ w)) (fun z => α z - β (ψ z)) (fun x => t (ρ x)) :=
    { pos := hr₀, cont := p3, inj := p5, diff := p4
      pair := pair_quot (pairLift_mono S.pair hB) hT p3 p1 p2
      diag := fun z hz => by
        refine (S.diag z (hH hz)).sub ((hdiag _ (p1 (half_base hz))).comp ?_)
        have hz' := (half_open r₀).mem_nhds hz
        refine tendsto_nhdsWithin_iff.2 ⟨((p4 z hz).differentiableAt hz').continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hz'] with w hw hw' he
        exact hw (p5 (half_base hw') (half_base hz) he)
      at_ := by rw [S.at_, hts]
      time := C.cont.comp (S.time.mono hJ) hρI
      mono := fun x hx y hy hxy => by
        have h3 := S.mono (hJ hx) (hJ hy) hxy
        dsimp only at h3 ⊢
        cases σ
        · simp only [Side.opp, Side.sign] at h3 ⊢
          have := C.mono (hρI x hx) (hρI y hy) (by linarith)
          linarith
        · simp only [Side.opp, Side.sign] at h3 ⊢
          have := C.mono (hρI y hy) (hρI x hx) (by linarith)
          linarith
      mem := fun x hx => ⟨C.maps (hρI x hx), p6 x hx⟩ }
  obtain ⟨r', hr', hv⟩ := hb σ r₀ ψ _ _ _ S' fun z hz => hVW (p1 (half_base hz))
  refine ⟨r', ⟨hr'.1, hr'.2.trans hle.1⟩, fun x hx y hy hxy => ?_⟩
  have hJ' : Ioo (-r') r' ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (by linarith [hr'.2]) hr'.2
  have hx0 := hJ' hx
  have hy0 := hJ' hy
  have hne : ρ x ≠ ρ y := by
    have h3 := S.mono (hJ hx0) (hJ hy0) hxy
    dsimp only at h3
    exact fun he => by rw [he] at h3; exact lt_irrefl _ h3
  have h3 := bv_shift (c := -c) (hv x hx y hy hxy)
  have hH' : halfDisk r' ⊆ halfDisk r₀ := half_mono hr'.2
  rw [← sub_eq_add_neg, C.height hT (hρI x hx0) (hρI y hy0) hne (p6 x hx0) (p6 y hy0) fun he =>
    hxy.ne (Complex.ofReal_injective (p5 (mem_base hx0) (mem_base hy0) he))] at h3
  -- the fields
  have k1 : DifferentiableOn ℂ ψ (points (hCap r')) := by rw [cap_pts]; exact p4.mono hH'
  have k2 : InjOn ψ (points (hCap r')) := by rw [cap_pts]; exact p5.mono (hH'.trans half_base)
  have k3 : MapsTo ψ (points (hCap r')) (points V) := by
    rw [cap_pts]; exact p1.mono_left (hH'.trans half_base)
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty hr) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag
  have k4 : ContinuousOn (fun z => α z - β (ψ z)) (points (hCap r')) := by
    rw [cap_pts]
    exact (hα.mono (hH'.trans hH)).sub (hβ.comp (p4.mono hH').continuousOn (p1.mono_left (hH'.trans half_base)))
  have e1 : coordField (hCap r') ψ (fun z => α z - β (ψ z)) (chi k) h' =
      shift (coordField (hCap r') Φ α (chi k) h) c := by
    have k5 : ContinuousOn (fun z => -chi k * (α z - β (ψ z))) (points (hCap r')) := continuousOn_const.mul k4
    have q1 := N25_6Fin.pullAdd_restr k1 k2 k3 hVW k5 h'
    have q2 := N21_2.pullAdd_shift_window k1 k2 k3 k5 (coordField V f β (chi k) h) c
    have q3 := N14_1.coordField_comp_on (chi k) hd hi hm hβ k1 k2 k3 k4 (j := Φ) (c := α)
      (fun z hz => p2 z (by rw [cap_pts] at hz; exact half_base (hH' hz))) (fun z _ => by dsimp only; ring) h
    refine q1.symm.trans ?_
    rw [hf]
    exact q2.trans (congrArg (fun x => shift x c) q3)
  rw [e1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at h3
  exact h3

end IGBlueprint.Lib.N62_8Fin
