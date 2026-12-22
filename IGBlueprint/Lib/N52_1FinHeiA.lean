import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N29_7FinSec
import IGBlueprint.Lib.N29_5FinCross

/-!
# Node 52.1: the secants of two ordered lines at a common point

`args_along`: let `f` lie weakly below `g` and let `f s = g t`. Join an earlier point of `f` to an earlier point of `g` by a path
off the rest `f '' [s, ∞)`. The difference of the normalized secant arguments is the change of the argument of the secants along
this path. `args_eq`: at an earlier common point the two normalized secant arguments are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet logSecants_spec)

variable {f g : ℝ → ℂ}

theorem tail_unbounded (S : Set ℂ) : ¬ IsBounded (S ∪ (fun y : ℝ => (y : ℂ)) '' Ici 1) := fun hb => by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset subset_union_right)
  have h := hC _ ⟨max 1 (|C| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith [le_max_right 1 (|C| + 1), le_abs_self (max 1 (|C| + 1)), le_abs_self C]

theorem Diam_notMem_ray {w : ℂ} (hw : w ∈ Diam) : w ∉ (fun y : ℝ => (y : ℂ)) '' Ici 1 := by
  rintro ⟨y, hy, rfl⟩
  have h1 := Diam_subset_ball hw
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
  exact absurd ((le_abs_self y).trans_lt h1) (not_lt.2 hy)

/-- The turn of a path which is followed by a second path. -/
theorem turn_two {u : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hu : ContinuousOn u (Icc a c)) {z : ℂ}
    (hz : ∀ t ∈ Icc a c, u t ≠ z) : turn u a c z = turn u a b z + turn u b c z := by
  obtain ⟨L, hL⟩ := exists_liftOn (hab.trans hbc) hu hz
  rw [hL.turn_eq (hab.trans hbc), (hL.mono (Icc_subset_Icc le_rfl hbc)).turn_eq hab,
    (hL.mono (Icc_subset_Icc hab le_rfl)).turn_eq hbc]
  ring

/-- The turn read by a continuous argument of the secants. -/
theorem turn_im {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) {z : ℂ} {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a b)) (h : ∀ r ∈ Icc a b, ArgOf (D r) (z - u r)) : (turn u a b z).im = D b - D a := by
  have hne : ∀ r ∈ Icc a b, u r - z ≠ 0 := fun r hr h0 => (h r hr).1 (by rw [← neg_sub, h0, neg_zero])
  have hL : LiftOn u a b z fun r => (Real.log ‖u r - z‖ : ℂ) + ((D r + π : ℝ) : ℂ) * Complex.I := by
    refine ⟨?_, fun r hr => ?_⟩
    · have h2 : ContinuousOn (fun r => u r - z) (Icc a b) := hu.sub continuousOn_const
      have h3 : ContinuousOn (fun r => Real.log ‖u r - z‖) (Icc a b) := h2.norm.log fun r hr => norm_ne_zero_iff.2 (hne r hr)
      exact (Complex.continuous_ofReal.comp_continuousOn h3).add
        ((Complex.continuous_ofReal.comp_continuousOn (hD.add continuousOn_const)).mul continuousOn_const)
    · have h2 := (h r hr).2
      have h3 : 0 < ‖u r - z‖ := norm_pos_iff.2 (hne r hr)
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h3]
      have h4 : Complex.exp (((D r + π : ℝ) : ℂ) * Complex.I) = -cis (D r) := by
        unfold cis; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [h4, norm_sub_rev, mul_neg, ← h2]; ring
  rw [hL.turn_eq hab]
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  ring

/-- The normalized secant argument of a line is a turn in diamond coordinates. -/
theorem secant_turn (hf : ProperLine f) {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hxs : x < s) :
    logSecants univ f (lt x) (lt s) + pkArg (f (lt x)) (f (lt s)) =
      (lineArc f s + 1).arg + (turn (lineArc f) 0 x (lineArc f s)).im := by
  obtain ⟨K, hK⟩ := exists_rect hf hx.1 hxs hs.2
  rw [← hK.inner hf hx.1 hxs hs.2 x ⟨hx.1, le_rfl⟩ s ⟨le_rfl, hs.2⟩]
  exact hK.turn hf hx.1 hxs hs.2 ⟨hx.1.le, le_rfl⟩ ⟨le_rfl, hs.2.le⟩

/-- The turn in diamond coordinates along a path, from an argument of the secants of the path itself. -/
theorem turn_pk {σ : ℝ → ℂ} {z : ℂ} (hσ : ContinuousOn σ (Icc 0 1)) (hne : ∀ r ∈ Icc (0 : ℝ) 1, σ r ≠ z) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 1)) (hDa : ∀ r ∈ Icc (0 : ℝ) 1, ArgOf (D r) (z - σ r)) (a : ℝ) :
    (turn (fun r => pk (σ (r - a))) a (a + 1) (pk z)).im = (D 1 + pkArg (σ 1) z) - (D 0 + pkArg (σ 0) z) := by
  have hsh : MapsTo (fun r : ℝ => r - a) (Icc a (a + 1)) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hs : ContinuousOn (fun r => σ (r - a)) (Icc a (a + 1)) := hσ.comp (by fun_prop) hsh
  have h3 : ContinuousOn (fun r => (σ (r - a), z)) (Icc a (a + 1)) := hs.prodMk continuousOn_const
  have h4 : ContinuousOn (fun r => pkArg (σ (r - a)) z) (Icc a (a + 1)) :=
    ContinuousOn.comp (f := fun r => (σ (r - a), z)) pkArg_cont h3 fun r hr => hne _ (hsh hr)
  have h5 : ContinuousOn (fun r => D (r - a)) (Icc a (a + 1)) := hD.comp (by fun_prop) hsh
  have h2 := turn_im (z := pk z) (D := fun r => D (r - a) + pkArg (σ (r - a)) z) (by linarith : a ≤ a + 1)
    (continuous_pk.comp_continuousOn hs) (h5.add h4) fun r hr => pkArg_argOf (hne _ (hsh hr)) (hDa _ (hsh hr))
  refine h2.trans ?_
  simp only [add_sub_cancel_left, sub_self]

attribute [local irreducible] pkArg N29_5Fin.turn

/-- **The secants of two ordered lines to a common point**, compared along a path between two earlier points. -/
theorem args_along (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s t x u : ℝ} (hst : f s = g t) (hx : x < s)
    (hu : u < t) {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 = f x) (h1 : σ 1 = g u)
    (hav : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y, s ≤ y → σ r ≠ f y) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1))
    (hDa : ∀ r ∈ Icc (0 : ℝ) 1, ArgOf (D r) (f s - σ r)) :
    logSecants univ g u t - logSecants univ f x s = D 1 - D 0 := by
  obtain ⟨x', hx', rfl⟩ := N29_5Fin.exists_lt x
  obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨u', hu', rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨t', ht', rfl⟩ := N29_5Fin.exists_lt t
  have hxs : x' < s' := (lt_strictMono.lt_iff_lt hx' hs').1 hx
  have hut : u' < t' := (lt_strictMono.lt_iff_lt hu' ht').1 hu
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ef := secant_turn hf hx' hs' hxs
  have eg := secant_turn hg hu' ht' hut
  have hw : lineArc f s' = lineArc g t' := by rw [lineArc_mid hs', lineArc_mid ht', hst]
  set w := lineArc f s' with hwd
  have hwm : w = pk (f (lt s')) := lineArc_mid hs'
  rw [← hw] at eg
  have fc := lineArc_continuousOn hf
  have gc := lineArc_continuousOn hg
  have fi := lineArc_injOn hf
  -- the two paths one after the other
  set v : ℝ → ℂ := fun r => if r ≤ x' then lineArc f r else pk (σ (r - x')) with hv
  have v1 : EqOn v (lineArc f) (Icc 0 x') := fun r hr => ite_eq_left hr.2
  have v2 : EqOn v (fun r => pk (σ (r - x'))) (Icc x' (x' + 1)) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      show (if x' ≤ x' then lineArc f x' else _) = pk (σ (x' - x'))
      rw [ite_eq_left le_rfl, sub_self, h0, lineArc_mid hx']
    · exact ite_eq_right (not_le.2 h)
  have hsh : MapsTo (fun r : ℝ => r - x') (Icc x' (x' + 1)) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have c2 : ContinuousOn (fun r => pk (σ (r - x'))) (Icc x' (x' + 1)) :=
    continuous_pk.comp_continuousOn (hσ.comp (by fun_prop) hsh)
  have hv1 : ContinuousOn v (Icc 0 x') := (fc.mono (Icc_subset_Icc le_rfl hx'.2.le)).congr v1
  have hv2 : ContinuousOn v (Icc x' (x' + 1)) := c2.congr v2
  have hvc : ContinuousOn v (Icc 0 (x' + 1)) := by
    rw [← Icc_union_Icc_eq_Icc hx'.1.le (by linarith : x' ≤ x' + 1)]
    exact hv1.union_of_isClosed hv2 isClosed_Icc isClosed_Icc
  -- the connected set which sees both paths
  set S : Set ℂ := lineArc f '' Icc s' 1 ∪ (fun y : ℝ => (y : ℂ)) '' Ici 1 with hS
  have hSc : IsPreconnected S := by
    refine (isPreconnected_Icc.image _ (fc.mono (Icc_subset_Icc hs'.1.le le_rfl))).union 1 ⟨1, ⟨hs'.2.le, le_rfl⟩, lineArc_one⟩
      ⟨1, mem_Ici.2 le_rfl, by simp⟩ (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
  have hwS : w ∈ S := Or.inl ⟨s', ⟨le_rfl, hs'.2.le⟩, rfl⟩
  have m1 : (-1 : ℂ) ∉ (fun y : ℝ => (y : ℂ)) '' Ici 1 := by
    rintro ⟨y, hy, he⟩
    have h2 := congrArg Complex.re he
    have h3 : (1 : ℝ) ≤ y := hy
    simp at h2; linarith
  have offf : ∀ r ∈ Icc 0 x', lineArc f r ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have := fi ⟨hs'.1.le.trans hy.1, hy.2⟩ ⟨hr.1, hr.2.trans hx'.2.le⟩ he
      linarith [hy.1, hr.2]
    · rcases hr.1.eq_or_lt with h3 | h3
      · rw [← h3, lineArc_zero] at h; exact m1 h
      · exact Diam_notMem_ray (lineArc_mem ⟨h3, hr.2.trans_lt hx'.2⟩) h
  have offg : ∀ r ∈ Icc 0 u', lineArc g r ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le.trans hy.1, hy.2⟩
      have h3 := (contact_le_iff hf hg hfg ⟨hs'.1.le, hs'.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ hy' ⟨hr.1, hr.2.trans hu'.2.le⟩ hw he).1 hy.1
      linarith [hr.2]
    · rcases hr.1.eq_or_lt with h3 | h3
      · rw [← h3, lineArc_zero] at h; exact m1 h
      · exact Diam_notMem_ray (lineArc_mem ⟨h3, hr.2.trans_lt hu'.2⟩) h
  have offσ : ∀ r ∈ Icc (0 : ℝ) 1, pk (σ r) ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le.trans hy.1, hy.2⟩
      have hyo : y ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hy' (he ▸ pk_mem _)
      rw [lineArc_mid hyo] at he
      exact hav r hr (lt y) (lt_strictMono.monotoneOn hs' hyo hy.1) (pk_injective he).symm
    · exact Diam_notMem_ray (pk_mem _) h
  have offv : ∀ r ∈ Icc 0 (x' + 1), v r ∉ S := fun r hr => by
    rcases le_total r x' with h | h
    · rw [v1 ⟨hr.1, h⟩]; exact offf r ⟨hr.1, h⟩
    · rw [v2 ⟨h, hr.2⟩]; exact offσ _ (hsh ⟨h, hr.2⟩)
  have key : turn v 0 (x' + 1) w = turn (lineArc g) 0 u' w := by
    refine turn_eq_of_unbounded (by linarith [hx'.1]) hu'.1.le hvc (gc.mono (Icc_subset_Icc le_rfl hu'.2.le)) ?_ ?_ hSc offv
      offg (tail_unbounded _) hwS
    · rw [v1 ⟨le_rfl, hx'.1.le⟩, lineArc_zero, lineArc_zero]
    · rw [v2 ⟨by linarith, le_rfl⟩]
      show pk (σ (x' + 1 - x')) = _
      rw [add_sub_cancel_left, h1, lineArc_mid hu']
  have hzv : ∀ r ∈ Icc 0 (x' + 1), v r ≠ w := fun r hr h => offv r hr (h ▸ hwS)
  rw [turn_two hx'.1.le (by linarith : x' ≤ x' + 1) hvc hzv, turn_congr hx'.1.le v1] at key
  -- the turn along the second path
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, σ r ≠ f (lt s') := fun r hr => hav r hr _ le_rfl
  have hE : (turn v x' (x' + 1) w).im = (D 1 + pkArg (σ 1) (f (lt s'))) - (D 0 + pkArg (σ 0) (f (lt s'))) := by
    rw [turn_congr (by linarith : x' ≤ x' + 1) v2, hwm]
    exact turn_pk hσ hne hD hDa x'
  have key' := congrArg Complex.im key
  rw [Complex.add_im, hE, h0, h1] at key'
  rw [← hst] at eg
  linarith

/-- **At a common point the normalized secant arguments from an earlier common point are equal.** -/
theorem args_eq (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s t x u : ℝ} (hst : f s = g t) (hxu : f x = g u)
    (hx : x < s) (hu : u < t) : logSecants univ g u t = logSecants univ f x s := by
  have h := args_along hf hg hfg hst hx hu (σ := fun _ => f x) continuousOn_const rfl hxu
    (fun r _ y hy h => absurd (hf.inj h) (hx.trans_le hy).ne) (D := fun _ => (f s - f x).arg) continuousOn_const
    fun r _ => argOf_principal (sub_ne_zero.2 (hf.inj.ne hx.ne'))
  linarith

end IGBlueprint.Lib.N52_1Fin
