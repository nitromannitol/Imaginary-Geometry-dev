import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_1Aut

/-!
# Node 1.1, step 1C-b: the restart chart is the hull map up to scale and shift

Let `x` be a finite prefix from `0` in the closed half plane (`Pre x`), `K = Kx x` the fill of
its trace, and `f` a chord chart of a component `U` of `half \ x.trace` with `f ∞ = ∞` (the chart
of a restart statement). Then `U` is the unbounded component `H \ K` (`Pre.U_eq`), and
`f (w) = invExt K (α w + b)` on the closed half plane, `α > 0` (`Pre.chart`): the map
`g_K ∘ f` is a conformal self-map of `H` fixing infinity, hence affine (`affine_of_aut_H`), and the
identity extends to the boundary by continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation

local notation "I" => unitInterval

/-- A finite prefix from `0` in the closed half plane. -/
structure Pre (x : Curve) : Prop where
  start : x.start = pt 0
  sub : x.trace ⊆ closure half
  fin : ∀ s ∈ I, x.run s ≠ pole

/-- The prefix as a path in `ℂ`. -/
def zx (x : Curve) (s : ℝ) : ℂ := value (x.run s)

/-- The fill of the prefix. -/
def Kx (x : Curve) : Set ℂ := fillH (zx x '' Icc 0 1)

variable {x : Curve}

theorem Pre.pt_zx (hx : Pre x) {s : ℝ} (hs : s ∈ I) : pt (zx x s) = x.run s := by
  obtain ⟨w, h⟩ := OnePoint.ne_infty_iff_exists.1 (hx.fin s hs)
  rw [zx, ← h]
  rfl

theorem Pre.cont (hx : Pre x) : ContinuousOn (zx x) (Icc 0 1) := by
  intro s hs
  have h1 := N1_2.continuousOn_run x s hs
  have h2 : ContinuousAt value (x.run s) := by
    rw [← hx.pt_zx hs]
    exact continuousAt_value _
  exact h2.comp_continuousWithinAt h1

theorem Pre.zero (hx : Pre x) : zx x 0 = 0 := by
  show value (x.run 0) = 0
  rw [show x.run 0 = pt 0 from hx.start]
  rfl

theorem Pre.mapsH (hx : Pre x) : MapsTo (zx x) (Icc 0 1) Hbar := fun s hs =>
  mem_closure_half (by rw [hx.pt_zx hs]; exact hx.sub ⟨s, hs, rfl⟩)

theorem Pre.trace_eq (hx : Pre x) : x.trace = pt '' (zx x '' Icc 0 1) := by
  rw [image_image]
  exact (image_congr fun s hs => hx.pt_zx hs).symm

theorem Pre.bdryExt (hx : Pre x) :
    ∃ F : ℂ → ℂ, IsBdryExt (Kx x) (ConformalImage.mapOut (Kx x)) F ∧ EqOn (invExt (Kx x)) F Hbar := by
  obtain ⟨F, hF, -, hFeq⟩ := exists_isBdryExt_invExt zero_le_one hx.cont hx.mapsH hx.zero
  exact ⟨F, hF, hFeq⟩

theorem pole_mem_closure_half : pole ∈ closure half := by
  have := q2_mem_cl (le_refl (0 : ℝ))
  rwa [q2_zero] at this

theorem neBot_cobounded_H : (Bornology.cobounded ℂ ⊓ 𝓟 H).NeBot := by
  rw [inf_principal_neBot_iff]
  intro s hs
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hs
  refine ⟨((|r| + 1 : ℝ) : ℂ) * Complex.I, hr ?_, ?_⟩
  · simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self r]
  · show (0 : ℝ) < (((|r| + 1 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero, mul_one]
    positivity

theorem tendsto_pt_cobounded :
    Tendsto pt (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_pole_of_norm (g := id) (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    exact subset_closure (pt_mem_half_iff.2 hz)

/-- **The component of a restart chart.** -/
theorem Pre.U_eq (hx : Pre x) {U : Region} (hU : IsComp (half \ x.trace) U)
    (hfar : ∀ R : ℝ, ∃ w : ℂ, pt w ∈ U ∧ R < ‖w‖) : U = pt '' (H \ Kx x) := by
  obtain ⟨z0, -, rfl⟩ := hU
  set T := zx x '' Icc 0 1 with hTdef
  have hTc : IsCompact T := isCompact_Icc.image_of_continuousOn hx.cont
  have hclT : closure T = T := hTc.isClosed.closure_eq
  obtain ⟨R, hR, hTR⟩ := exists_closure_subset_ball hTc.isBounded
  rw [hclT] at hTR
  have hC : H \ Kx x = connectedComponentIn (H \ T) (((R + 1 : ℝ) : ℂ) * Complex.I) := by
    have := H_diff_fillH (A := T) hR (by rw [hclT]; exact hTR)
    rw [hclT] at this
    exact this
  have hset : half \ x.trace = pt '' (H \ T) := by
    rw [hx.trace_eq]
    ext p
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hnt⟩
      exact ⟨w, ⟨hw, fun hwT => hnt ⟨w, hwT, rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwT⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro ⟨v, hv, hvw⟩
      have : v = w := OnePoint.coe_injective hvw
      exact hwT (this ▸ hv)
  set U := connectedComponentIn (half \ x.trace) z0 with hUdef
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  -- a far point of `U`
  obtain ⟨w0, hw0U, hw0R⟩ := hfar R
  have hUsub : U ⊆ pt '' (H \ T) := hset ▸ connectedComponentIn_subset _ _
  have hw0T : w0 ∈ H \ T := by
    obtain ⟨v, hv, hvw⟩ := hUsub hw0U
    have : v = w0 := OnePoint.coe_injective hvw
    exact this ▸ hv
  -- `pt ⁻¹' U` lies in the unbounded component
  have hU' : pt ⁻¹' U ⊆ H \ Kx x := by
    have himg : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset fun p hp => by
      obtain ⟨v, -, rfl⟩ := hUsub hp
      exact ⟨v, rfl⟩
    have hpre : IsPreconnected (pt ⁻¹' U) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hsub : pt ⁻¹' U ⊆ H \ T := fun v hv => by
      obtain ⟨u, hu, huv⟩ := hUsub hv
      have : u = v := OnePoint.coe_injective huv
      exact this ▸ hu
    have h1 : pt ⁻¹' U ⊆ connectedComponentIn (H \ T) w0 :=
      hpre.subset_connectedComponentIn hw0U hsub
    have hb : ¬ Bornology.IsBounded (connectedComponentIn (H \ T) w0) := by
      intro hbd
      obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
      obtain ⟨w, hwU, hwM⟩ := hfar M
      have := hM (h1 hwU)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have e := connectedComponentIn_eq_of_not_isBounded hR hTR hb
    rw [hC]
    show pt ⁻¹' U ⊆ connectedComponentIn (QuantumZipper.H \ T) _
    rw [← e]
    exact h1
  apply Subset.antisymm
  · intro p hp
    obtain ⟨v, -, rfl⟩ := hUsub hp
    exact ⟨v, hU' hp, rfl⟩
  · have hpre : IsPreconnected (pt '' (H \ Kx x)) := by
      rw [hC]
      exact isPreconnected_connectedComponentIn.image _ continuous_pt.continuousOn
    have hsub : pt '' (H \ Kx x) ⊆ half \ x.trace := by
      rw [hset, hC]
      exact image_mono (connectedComponentIn_subset _ _)
    have hmem : pt w0 ∈ pt '' (H \ Kx x) := ⟨w0, hU' hw0U, rfl⟩
    have := hpre.subset_connectedComponentIn hmem hsub
    rwa [← connectedComponentIn_eq hw0U] at this

/-- **The restart chart is the hull map up to scale and shift.** -/
theorem Pre.chart (hx : Pre x) {U : Region} {f : SphereMap} (hU : IsComp (half \ x.trace) U)
    (hf : ChordChart f U x.finish pole) :
    ∃ α b : ℝ, 0 < α ∧ ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx x) (α * w + b)) := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, -, hpole⟩ := hf
  have hU_half : U ⊆ half := fun p hp => by
    obtain ⟨z0, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _ hp).1
  set φ := localCoord f with hφdef
  have hfpt : ∀ z ∈ H, f (pt z) = pt (φ z) := fun z hz => by
    obtain ⟨w, -, hwe⟩ := hU_half (hbij.mapsTo (pt_mem_half_iff.2 hz))
    show f (pt z) = pt (value (f (pt z)))
    rw [← hwe]
    rfl
  -- `f` tends to the pole at the pole
  have hflim : Tendsto (fun z => f (pt z)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 pole) := by
    have := (hcont pole pole_mem_closure_half).tendsto
    rw [hpole] at this
    exact this.comp tendsto_pt_cobounded
  have hfarφ : ∀ R : ℝ, ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 H, z ∈ H ∧ R < ‖φ z‖ := fun R => by
    filter_upwards [eventually_far hflim R, mem_inf_of_right (mem_principal_self H)] with z hz hzH
    exact ⟨hzH, hz _ (hfpt z hzH)⟩
  have hfar : ∀ R : ℝ, ∃ w : ℂ, pt w ∈ U ∧ R < ‖w‖ := fun R => by
    haveI := neBot_cobounded_H
    obtain ⟨z, hzH, hz⟩ := (hfarφ R).exists
    refine ⟨φ z, ?_, hz⟩
    rw [← hfpt z hzH]
    exact hbij.mapsTo (pt_mem_half_iff.2 hzH)
  have hUeq := hx.U_eq hU hfar
  have hφm : MapsTo φ H (H \ Kx x) := fun z hz => by
    have h1 : f (pt z) ∈ U := hbij.mapsTo (pt_mem_half_iff.2 hz)
    rw [hUeq, hfpt z hz] at h1
    obtain ⟨v, hv, hvw⟩ := h1
    have : v = φ z := OnePoint.coe_injective hvw
    exact this ▸ hv
  have hφd : DifferentiableOn ℂ φ H := fun z hz => by
    have hp : pt z ∈ half := pt_mem_half_iff.2 hz
    have hne : f (pt z) ≠ pole := fun h =>
      pole_not_mem_half (by rw [← h]; exact hU_half (hbij.mapsTo hp))
    exact (hdiff z hp hne).differentiableWithinAt
  obtain ⟨F, hF, hFeq⟩ := hx.bdryExt
  set g := ConformalImage.mapOut (Kx x)
  have hg : IsMapOut (Kx x) g := hF.isMapOut
  -- the composite `g ∘ φ` is a conformal self-map of `H`
  have hθ : IsConformalBijection (fun z => g (φ z)) H H := by
    refine ⟨hg.1.1.comp hφd hφm, fun z hz => hg.1.2.mapsTo (hφm hz), fun z hz w hw h => ?_,
      fun w hw => ?_⟩
    · have h1 : φ z = φ w := hg.1.2.injOn (hφm hz) (hφm hw) h
      have h2 : f (pt z) = f (pt w) := by rw [hfpt z hz, hfpt w hw, h1]
      exact OnePoint.coe_injective
        (hbij.injOn (pt_mem_half_iff.2 hz) (pt_mem_half_iff.2 hw) h2)
    · obtain ⟨v, hv, hvw⟩ := hg.1.2.surjOn hw
      have hvU : pt v ∈ U := by rw [hUeq]; exact ⟨v, hv, rfl⟩
      obtain ⟨p, hp, hfp⟩ := hbij.surjOn hvU
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨z, hz, ?_⟩
      have : φ z = v := by
        have := hfpt z hz
        rw [hfp] at this
        exact (OnePoint.coe_injective this).symm
      show g (φ z) = w
      rw [this, hvw]
  have hinf : Tendsto (fun z => g (φ z)) (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ) := by
    have hφcob : Tendsto φ (Bornology.cobounded ℂ ⊓ 𝓟 H) (Bornology.cobounded ℂ ⊓ 𝓟 (H \ Kx x)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun R => ?_)
        filter_upwards [hfarφ R] with z hz
        exact hz.2.le
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
        exact hφm hz
    have hd := hg.2.comp hφcob
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun R => ?_)
    filter_upwards [hfarφ (R + 1), hd (Metric.ball_mem_nhds 0 one_pos)] with z hz hz'
    have h1 : ‖g (φ z) - φ z‖ < 1 := by
      have : g (φ z) - φ z ∈ Metric.ball (0 : ℂ) 1 := hz'
      rwa [Metric.mem_ball, dist_zero_right] at this
    have h2 := norm_sub_norm_le (φ z) (φ z - g (φ z))
    rw [sub_sub_cancel, norm_sub_rev] at h2
    linarith [hz.2]
  obtain ⟨α, b, hα, hab⟩ := affine_of_aut_H hθ hinf
  refine ⟨α, b, hα, ?_⟩
  have haffH : ∀ z ∈ H, (α : ℂ) * z + b ∈ H := fun z hz => by
    show (0 : ℝ) < ((α : ℂ) * z + b).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact mul_pos hα hz
  have hint : ∀ z ∈ H, f (pt z) = pt (invExt (Kx x) (α * z + b)) := fun z hz => by
    have hm := hF.mem _ (haffH z hz)
    have heq : φ z = F (α * z + b) :=
      hg.1.2.injOn (hφm hz) hm.1 (by rw [hm.2]; exact hab z hz)
    rw [hfpt z hz, heq, hFeq (H_subset_Hbar (haffH z hz))]
  intro w hw
  rcases hw.lt_or_eq with hw' | hw'
  · exact hint w hw'
  -- boundary points by continuity
  have hwcl : w ∈ closure H := by
    rw [show closure H = Hbar from Complex.closure_setOfPred_lt_im 0]
    exact hw
  haveI : (𝓝[H] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwcl
  have hwHbar : w ∈ Hbar := hw
  have hHHbar : H ⊆ Hbar := H_subset_Hbar
  have L1 : Tendsto (fun z => f (pt z)) (𝓝[H] w) (𝓝 (f (pt w))) :=
    (hcont (pt w) (pt_mem_cl hw)).tendsto.comp
      ((tendsto_pt_within w).mono_left (nhdsWithin_mono _ hHHbar))
  have haffw : (α : ℂ) * w + b ∈ Hbar := by
    show (0 : ℝ) ≤ ((α : ℂ) * w + b).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact mul_nonneg hα.le hw
  have L2 : Tendsto (fun z => pt (invExt (Kx x) (α * z + b))) (𝓝[H] w)
      (𝓝 (pt (invExt (Kx x) (α * w + b)))) := by
    have ha : Tendsto (fun z : ℂ => (α : ℂ) * z + b) (𝓝[H] w) (𝓝[Hbar] ((α : ℂ) * w + b)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.mul continuous_id).add continuous_const).tendsto w |>.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact hHHbar (haffH z hz)
    have hFc := (hF.continuousOn _ haffw).tendsto.comp ha
    rw [← hFeq haffw] at hFc
    have hFc' : Tendsto (fun z => invExt (Kx x) (α * z + b)) (𝓝[H] w)
        (𝓝 (invExt (Kx x) (α * w + b))) := by
      refine hFc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hFeq (hHHbar (haffH z hz))).symm
    exact (continuous_pt.tendsto _).comp hFc'
  refine tendsto_nhds_unique L1 (L2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hint z hz).symm

end IGBlueprint.Lib.N1_1
