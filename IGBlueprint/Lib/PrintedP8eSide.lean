import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N72_5FinArg
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.PrintedP8eVals
import IGBlueprint.Lib.PrintedP8eChart

/-!
# Side charts of a line

The turning of a side chart, the times of the line read in it, the constancy of the height, and the
limits of the field along its diameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N4_1Diff IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N62_8Fin InteractingSLE
  QuantumZipper

variable {c : Passage} {σs : Side} {m r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ}
  {a : Stage} {τ : ℝ → ℝ≥0}

theorem real_base {x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ base r := by
  refine ⟨by simp, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx

theorem half_base : halfDisk r ⊆ base r := fun z hz =>
  ⟨le_of_lt (show 0 < z.im from hz.1), mem_ball_zero_iff.1 hz.2⟩

theorem convex_half : Convex ℝ (halfDisk r) := by
  have : halfDisk r = {z : ℂ | 0 < z.im} ∩ ball 0 r := rfl
  rw [this]; exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

/-- The turning of a side chart is continuous and is an argument of its derivative. -/
theorem chart_arg (C : SideChart c σs m r Φ L α ρ) :
    ContinuousOn α (halfDisk r) ∧ ∀ z ∈ halfDisk r, ArgOf (α z) (deriv Φ z) := by
  have ho := N26_2.isOpen_halfDisk r
  have hi : InjOn Φ (halfDisk r) := C.inj.mono half_base
  have hL : PairLift (halfDisk r) Φ L :=
    ⟨C.pair.1.mono fun z hz => ⟨half_base hz.1, half_base hz.2.1, hz.2.2⟩,
      fun z hz w hw h => C.pair.2 z (half_base hz) w (half_base hw) h⟩
  have hne : (halfDisk r).Nonempty := by
    refine ⟨(r / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using C.pos
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [C.pos])]
      linarith [C.pos]
  refine ⟨diag_cont convex_half ho hne C.diff hi hL C.diag, fun z hz => ?_⟩
  have hd : deriv Φ z ≠ 0 := by
    have := N29_5Fin.dslope_ne_zero ho C.diff hi hz hz
    rwa [dslope_same] at this
  have hsl : Tendsto (fun w => (Φ w - Φ z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv Φ z)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1
      (C.diff.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    refine h1.congr fun w => ?_
    rw [slope_def_field]
  refine N72_5Fin.argOf_lim (l := 𝓝[≠] z) ?_ (C.diag z hz) hsl hd
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ halfDisk r := nhdsWithin_le_nhds (ho.mem_nhds hz)
  filter_upwards [h1, self_mem_nhdsWithin] with w hw hne'
  exact (C.pair.2 z (half_base hz) w (half_base hw) (Ne.symm hne')).1

theorem chart_param (A : Rides c a.η a.life τ) (C : SideChart c σs m r Φ L α ρ) {x : ℝ}
    (hx : x ∈ Ioo (-r) r) : ρ x ∈ Ioo (0 : ℝ) 1 ∧ Φ x = a.η (τ (ρ x)) := by
  have h1 := (C.mem x hx).1
  rw [A.I] at h1
  exact ⟨h1, (C.mem x hx).2.trans (A.pos _ (Ioo_subset_Ico_self h1))⟩

theorem chart_order (C : SideChart c σs m r Φ L α ρ) {x y : ℝ} (hx : x ∈ Ioo (-r) r)
    (hy : y ∈ Ioo (-r) r) (hxy : x < y) :
    σs = .left ∧ ρ x < ρ y ∨ σs = .right ∧ ρ y < ρ x := by
  have h := C.mono hx hy hxy
  cases σs
  · left; simp [Side.opp, Side.sign] at h; exact ⟨rfl, h⟩
  · right; simp [Side.opp, Side.sign] at h; exact ⟨rfl, h⟩

theorem chart_rho_inj (C : SideChart c σs m r Φ L α ρ) : InjOn ρ (Ioo (-r) r) := by
  intro x hx y hy h
  rcases lt_trichotomy x y with h1 | h1 | h1
  · rcases chart_order C hx hy h1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd h h2.ne
    · exact absurd h h2.ne'
  · exact h1
  · rcases chart_order C hy hx h1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd h h2.ne'
    · exact absurd h h2.ne

theorem chart_times (A : Rides c a.η a.life τ) (C : SideChart c σs m r Φ L α ρ) :
    ContinuousOn (fun x => τ (ρ x)) (Ioo (-r) r) ∧ InjOn (fun x => τ (ρ x)) (Ioo (-r) r) := by
  have hm : MapsTo ρ (Ioo (-r) r) (Ico 0 1) := fun x hx =>
    Ioo_subset_Ico_self (chart_param A C hx).1
  exact ⟨A.cont.comp C.time hm, A.mono.injOn.comp (chart_rho_inj C) hm⟩

/-- Every interval of the diameter has a point of the line in the half plane. -/
theorem h_point (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (A : Rides c a.η a.life τ) (C : SideChart c σs m r Φ L α ρ) {u v : ℝ} (hu : u ∈ Ioo (-r) r)
    (hv : v ∈ Ioo (-r) r) (huv : u < v) : ∃ x ∈ Ioo u v, 0 < (Φ x).im := by
  have hsub : Icc u v ⊆ Ioo (-r) r := Icc_subset_Ioo hu.1 hv.2
  obtain ⟨hc, hi⟩ := chart_times A C
  have hne : τ (ρ u) ≠ τ (ρ v) := fun h => huv.ne (hi hu hv h)
  have hlt : min (τ (ρ u)) (τ (ρ v)) < max (τ (ρ u)) (τ (ρ v)) := min_lt_max.2 hne
  have hlife : ((max (τ (ρ u)) (τ (ρ v)) : ℝ≥0) : ℝ≥0∞) < a.life := by
    rcases max_choice (τ (ρ u)) (τ (ρ v)) with h | h <;> rw [h]
    · exact A.lt _ (Ioo_subset_Ico_self (chart_param A C hu).1)
    · exact A.lt _ (Ioo_subset_Ico_self (chart_param A C hv).1)
  obtain ⟨t, ht, him⟩ := N7_3Geometry.not_real_interval_of_generated hg hW hW0 hlt hlife
  have h1 : t ∈ (fun x => τ (ρ x)) '' uIcc u v := by
    have h2 := intermediate_value_uIcc (f := fun x => τ (ρ x)) (a := u) (b := v)
      (hc.mono (by rw [uIcc_of_le huv.le]; exact hsub))
    exact h2 ⟨ht.1.le, ht.2.le⟩
  obtain ⟨x, hx, hxt⟩ := h1
  rw [uIcc_of_le huv.le] at hx
  have hxt' : τ (ρ x) = t := hxt
  have hxu : u ≠ x := by
    intro h
    rw [← hxt', ← h] at ht
    rcases min_lt_iff.1 ht.1 with h1 | h1
    · exact h1.false
    rcases lt_max_iff.1 ht.2 with h2 | h2
    · exact h2.false
    exact (h1.trans h2).false
  have hxv : x ≠ v := by
    intro h
    rw [← hxt', h] at ht
    rcases min_lt_iff.1 ht.1 with h1 | h1
    swap; exact h1.false
    rcases lt_max_iff.1 ht.2 with h2 | h2
    swap; exact h2.false
    exact (h1.trans h2).false
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 hxu, lt_of_le_of_ne hx.2 hxv⟩, ?_⟩
  rw [(chart_param A C (hsub hx)).2, hxt']
  exact him

/-- **The height of the line in a side chart is one number.** -/
theorem bank_const (k : ℝ) (A : Rides c a.η a.life τ) (C : SideChart c σs m r Φ L α ρ)
    {x y x' y' : ℝ} (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hxy : x < y)
    (hx' : x' ∈ Ioo (-r) r) (hy' : y' ∈ Ioo (-r) r) (hxy' : x' < y') :
    bankHeight k c σs L ρ x y = bankHeight k c σs L ρ x' y' := by
  set P : Set (ℝ × ℝ) := {p | -r < p.1 ∧ p.1 < p.2 ∧ p.2 < r} with hP
  have hP1 : ∀ p ∈ P, p.1 ∈ Ioo (-r) r ∧ p.2 ∈ Ioo (-r) r := fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, hp.1.trans hp.2.1, hp.2.2⟩
  have hPc : Convex ℝ P := by
    have : P = {p : ℝ × ℝ | -r < p.1} ∩ {p | p.1 - p.2 < 0} ∩ {p | p.2 < r} := by
      ext p; simp [hP, sub_neg, and_assoc]
    rw [this]
    exact ((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear _)).inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
  have hI : ∀ p ∈ P, ρ p.1 ∈ Ico (0 : ℝ) 1 ∧ ρ p.2 ∈ Ico (0 : ℝ) 1 := fun p hp =>
    ⟨Ioo_subset_Ico_self (chart_param A C (hP1 p hp).1).1,
      Ioo_subset_Ico_self (chart_param A C (hP1 p hp).2).1⟩
  have hsec : ∀ p ∈ P, (min (ρ p.1) (ρ p.2), max (ρ p.1) (ρ p.2)) ∈ secantDomain (Ico 0 1) := by
    intro p hp
    have hne : ρ p.1 ≠ ρ p.2 := fun h =>
      hp.2.1.ne (chart_rho_inj C (hP1 p hp).1 (hP1 p hp).2 h)
    refine ⟨?_, ?_, min_lt_max.2 hne⟩
    · rcases min_choice (ρ p.1) (ρ p.2) with h | h <;> rw [h]
      exacts [(hI p hp).1, (hI p hp).2]
    · rcases max_choice (ρ p.1) (ρ p.2) with h | h <;> rw [h]
      exacts [(hI p hp).1, (hI p hp).2]
  set f : ℝ × ℝ → ℝ := fun p => c.arg (min (ρ p.1) (ρ p.2)) (max (ρ p.1) (ρ p.2)) with hf
  set g : ℝ × ℝ → ℝ := fun p => L p.1 p.2 + σs.select 0 π with hg
  set G : ℝ × ℝ → ℂ := fun p => c.pos (max (ρ p.1) (ρ p.2)) - c.pos (min (ρ p.1) (ρ p.2)) with hG
  have hρc : ContinuousOn (fun p : ℝ × ℝ => ρ p.1) P ∧ ContinuousOn (fun p : ℝ × ℝ => ρ p.2) P :=
    ⟨C.time.comp continuousOn_fst fun p hp => (hP1 p hp).1,
      C.time.comp continuousOn_snd fun p hp => (hP1 p hp).2⟩
  have hfc : ContinuousOn f P :=
    ContinuousOn.comp (g := Function.uncurry c.arg)
      (f := fun p : ℝ × ℝ => (min (ρ p.1) (ρ p.2), max (ρ p.1) (ρ p.2)))
      A.sec.1
      ((continuous_min.comp_continuousOn (hρc.1.prodMk hρc.2)).prodMk
        (continuous_max.comp_continuousOn (hρc.1.prodMk hρc.2))) hsec
  have hgc : ContinuousOn g P := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine ContinuousOn.comp (g := Function.uncurry L)
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) C.pair.1
      (((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)).continuousOn) fun p hp => ?_
    exact ⟨real_base (hP1 p hp).1, real_base (hP1 p hp).2, fun h => hp.2.1.ne
      (Complex.ofReal_injective h)⟩
  have h1 : ∀ p ∈ P, ArgOf (f p) (G p) := fun p hp => A.sec.2 _ (hsec p hp)
  have h2 : ∀ p ∈ P, ArgOf (g p) (G p) := by
    intro p hp
    have hne : (p.1 : ℂ) ≠ p.2 := fun h => hp.2.1.ne (Complex.ofReal_injective h)
    have hL := (C.pair.2 _ (real_base (hP1 p hp).1) _ (real_base (hP1 p hp).2) hne).1
    set s : ℂ := (Φ p.2 - Φ p.1) / ((p.2 : ℂ) - p.1) with hs
    have hd : (0 : ℝ) < p.2 - p.1 := sub_pos.2 hp.2.1
    have hsd : Φ p.2 - Φ p.1 = ((p.2 - p.1 : ℝ) : ℂ) * s := by
      rw [hs]; push_cast
      field_simp [sub_ne_zero.2 (Ne.symm hne)]
    have e1 := (C.mem p.1 (hP1 p hp).1).2
    have e2 := (C.mem p.2 (hP1 p hp).2).2
    have hpos : ∀ {t : ℝ} {q : ℂ}, 0 < t → ∀ {β : ℝ}, ArgOf β q → ArgOf β ((t : ℂ) * q) := by
      intro t q ht β h
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') h.1, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      conv_lhs => rw [h.2]
      push_cast; ring
    rcases chart_order C (hP1 p hp).1 (hP1 p hp).2 hp.2.1 with ⟨hside, h3⟩ | ⟨hside, h3⟩
    · have eg : g p = L p.1 p.2 := by
        simp [hg, hside, Side.select]
      have eG : G p = ((p.2 - p.1 : ℝ) : ℂ) * s := by
        simp only [hG, min_eq_left h3.le, max_eq_right h3.le, ← e1, ← e2, hsd]
      rw [eg, eG]; exact hpos hd hL
    · have eg : g p = L p.1 p.2 + π := by
        simp [hg, hside, Side.select]
      have eG : G p = -(((p.2 - p.1 : ℝ) : ℂ) * s) := by
        simp only [hG, min_eq_right h3.le, max_eq_left h3.le, ← e1, ← e2, ← hsd, neg_sub]
      have h4 := hpos hd hL
      rw [eg, eG]
      refine ⟨neg_ne_zero.2 h4.1, ?_⟩
      have h5 : cis (L p.1 p.2 + π) = -cis (L p.1 p.2) := by
        unfold cis
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      rw [norm_neg, h5, mul_neg]
      exact congrArg Neg.neg h4.2
  have hxyP : (x, y) ∈ P := ⟨hx.1, hxy, hy.2⟩
  have hxyP' : (x', y') ∈ P := ⟨hx'.1, hxy', hy'.2⟩
  have key := N27_4Fin.lift_diff hPc.isPreconnected hfc hgc h1 h2 hxyP hxyP'
  simp only [hf, hg] at key
  unfold bankHeight
  have e : c.arg (min (ρ x) (ρ y)) (max (ρ x) (ρ y)) - L x y - σs.select 0 π =
      c.arg (min (ρ x') (ρ y')) (max (ρ x') (ρ y')) - L x' y' - σs.select 0 π := by
    linarith
  rw [e]

/-- A side chart seen from another point of its diameter. -/
theorem chart_shift (C : SideChart c σs m r Φ L α ρ) {x₀ r₁ : ℝ} (hr : 0 < r₁)
    (hx : |x₀| + r₁ ≤ r) :
    SideChart c σs (ρ x₀) r₁ (fun z => Φ (x₀ + z)) (fun z w => L (x₀ + z) (x₀ + w))
      (fun z => α (x₀ + z)) (fun x => ρ (x₀ + x)) := by
  have hb : MapsTo (fun z : ℂ => (x₀ : ℂ) + z) (base r₁) (base r) := by
    intro z hz
    refine ⟨by simpa using hz.1, lt_of_le_of_lt (norm_add_le _ _) ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz.2]
  have hh : MapsTo (fun z : ℂ => (x₀ : ℂ) + z) (halfDisk r₁) (halfDisk r) := by
    intro z hz
    have h1 := hb (half_base hz)
    exact ⟨show 0 < ((x₀ : ℂ) + z).im by simpa using (show 0 < z.im from hz.1),
      mem_ball_zero_iff.2 h1.2⟩
  have hI : MapsTo (fun x => x₀ + x) (Ioo (-r₁) r₁) (Ioo (-r) r) := by
    intro x hx'
    have h1 := abs_le.1 (le_refl |x₀|)
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hinj : Function.Injective fun z : ℂ => (x₀ : ℂ) + z := add_right_injective _
  refine ⟨hr, C.cont.comp (continuous_const.add continuous_id).continuousOn hb,
    fun u hu v hv h => hinj (C.inj (hb hu) (hb hv) h),
    C.diff.comp ((differentiableOn_const _).add differentiableOn_id) hh,
    ⟨?_, fun z hz w hw hne => ?_⟩, fun z hz => ?_, by simp,
    C.time.comp (continuous_const.add continuous_id).continuousOn hI,
    fun u hu v hv h => C.mono (hI hu) (hI hv) (show x₀ + u < x₀ + v by linarith),
    fun x hx' => ?_⟩
  · refine C.pair.1.comp (f := fun p : ℂ × ℂ => ((x₀ : ℂ) + p.1, (x₀ : ℂ) + p.2))
      (((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd)).continuousOn) fun p hp => ?_
    exact ⟨hb hp.1, hb hp.2.1, fun h => hp.2.2 (hinj h)⟩
  · have h1 := C.pair.2 _ (hb hz) _ (hb hw) (fun h => hne (hinj h))
    rw [add_sub_add_left_eq_sub] at h1
    exact h1
  · have h1 := C.diag _ (hh hz)
    have h2 : Tendsto (fun w : ℂ => (x₀ : ℂ) + w) (𝓝[≠] z) (𝓝[≠] ((x₀ : ℂ) + z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto
        z).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using fun h => hw (hinj h)
    exact h1.comp h2
  · have h1 := C.mem _ (hI hx')
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    push_cast at h2
    exact h2

end IGBlueprint.PrintedIV.Segment
