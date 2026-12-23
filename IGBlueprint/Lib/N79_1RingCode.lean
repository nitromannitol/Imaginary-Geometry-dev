import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1EdgeLog

/-! The normalized disc chart of two curves and the normalized map of the ring onto the disc without a third curve
are unique, their graph is Borel, and so the values of the ring map on the right edge of the strip depend measurably
on the three curves and the modulus. -/

namespace IGBlueprint.Lib.N79_1RingCode

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : N79_1Cross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [N79_1Cross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ N79_1Cross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ N79_1Cross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : N79_1Cross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : N79_1Cross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Lib.N79_1RingCode
