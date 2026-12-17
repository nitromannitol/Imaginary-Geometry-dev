import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N1_1Access

/-!
# Node 15.3: one access at the first visit

The deterministic part of the access clause of 15.3. Let `T` be a compact, connected, locally
connected set in the sphere that misses a neighbourhood of `pole`. Suppose it contains the real
point `z = realPt x`, and that `T \ {z}` is connected and meets the closed lower half. Then
`F = halfᶜ ∪ T` is a locally connected continuum, and `half \ T = Fᶜ`. Its component `U`
through the points far up the imaginary axis has `pole` in its closure. The Riemann map onto `U`
extends to the closed disc (`SphereRiemann.exists_extended`). Since `F \ {z}` is connected, `z`
has at most one access (`SectorSeparation.accesses_le`, the clause of 1.4). If `z ∈ closure U`,
it has exactly one (`soleAt_of`).

`SoleAt T z` is the body of `soleAccess` in `S15Shore`, with `T` in place of the trace of the
curve stopped at `z`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_3Acc

open IGBlueprint

/-- The access clause of 15.3 for a set `T` (the trace of the curve stopped at `z`). -/
def SoleAt (T : Set Sph) (z : Sph) : Prop :=
  let V := half \ T
  ∃ U, IsComp V U ∧ pole ∈ closure U ∧
    (∃ f, Extended f disc U) ∧ ∀ f, Extended f disc U → (accesses f z).encard = 1

/-! ### Far points in polar coordinates -/

def polar (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)

theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

theorem isPreconnected_polar (R : ℝ) {S : Set ℝ} (hS : IsPreconnected S) :
    IsPreconnected (polar '' (Ioi R ×ˢ S)) :=
  (isPreconnected_Ioi.prod hS).image _ continuous_polar.continuousOn

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar (r, θ)‖ = r := by
  simp only [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

theorem im_polar (r θ : ℝ) : (polar (r, θ)).im = r * Real.sin θ := by
  simp only [polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem exists_polar_lower {z : ℂ} (hz : z.im ≤ 0) : ∃ θ ∈ Icc (-Real.pi) 0, z = polar (‖z‖, θ) := by
  rcases lt_or_eq_of_le hz with h | h
  · refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, (Complex.arg_neg_iff.2 h).le⟩, ?_⟩
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  · obtain ⟨a, rfl⟩ : ∃ a : ℝ, z = (a : ℂ) := ⟨z.re, Complex.ext rfl (by simp [h])⟩
    have ha : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [ha]
    rcases le_or_gt 0 a with hr | hr
    · refine ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
      rw [abs_of_nonneg hr]
      simp [polar]
    · refine ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [abs_of_neg hr]
      simp only [polar]
      rw [show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      push_cast
      ring

/-- `pole` lies in the closure of the image of an unbounded set. -/
theorem pole_mem_closure {S : Set ℂ} (h : ∀ R : ℝ, ∃ z ∈ S, R < ‖z‖) : pole ∈ closure (pt '' S) := by
  rw [mem_closure_iff_nhds]
  intro O hO
  have hO' : O ∈ 𝓝 (OnePoint.infty : Sph) := hO
  rw [OnePoint.nhds_infty_eq] at hO'
  have h1 : (OnePoint.some ⁻¹' O : Set ℂ) ∈ coclosedCompact ℂ := (mem_sup.1 hO').1
  rw [coclosedCompact_eq_cocompact, mem_cocompact_iff_closedBall_compl_subset 0] at h1
  obtain ⟨R, hR⟩ := h1
  obtain ⟨z, hz, hzR⟩ := h R
  refine ⟨pt z, hR ?_, z, hz, rfl⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  exact hzR

/-- A neighbourhood of `pole` with its far part. -/
theorem nhds_pole_of (R : ℝ) : insert pole (pt '' (closedBall (0 : ℂ) R)ᶜ) ∈ 𝓝 pole := by
  show _ ∈ 𝓝 (OnePoint.infty : Sph)
  rw [OnePoint.nhds_infty_eq]
  refine mem_sup.2 ⟨?_, mem_pure.2 (mem_insert _ _)⟩
  rw [coclosedCompact_eq_cocompact]
  refine mem_map.2 (mem_of_superset (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact ?_)
  intro z hz
  exact Or.inr ⟨z, hz, rfl⟩

theorem far_of_nhds_pole {O : Set Sph} (hO : O ∈ 𝓝 pole) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → pt z ∈ O := by
  have hO' : O ∈ 𝓝 (OnePoint.infty : Sph) := hO
  rw [OnePoint.nhds_infty_eq] at hO'
  have h1 : (OnePoint.some ⁻¹' O : Set ℂ) ∈ coclosedCompact ℂ := (mem_sup.1 hO').1
  rw [coclosedCompact_eq_cocompact, mem_cocompact_iff_closedBall_compl_subset 0] at h1
  obtain ⟨R, hR⟩ := h1
  refine ⟨max R 0, le_max_right _ _, fun z hz => hR ?_⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  exact (le_max_left _ _).trans_lt hz

/-! ### The closed lower half -/

theorem mem_compl_half {z : ℂ} : pt z ∈ halfᶜ ↔ z.im ≤ 0 := by
  rw [mem_compl_iff, N1_1.pt_mem_half_iff, not_lt]

theorem pole_mem_compl_half : pole ∈ halfᶜ := N1_1.pole_not_mem_half

theorem isClosed_compl_half : IsClosed halfᶜ := N1_1.isOpen_half.isClosed_compl

theorem lower_unbounded (R : ℝ) : ∃ z ∈ {z : ℂ | z.im ≤ 0}, R < ‖z‖ := by
  refine ⟨((-(|R| + 1) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show (((-(|R| + 1) : ℝ) : ℂ) * Complex.I).im ≤ 0
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    linarith [abs_nonneg R]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith [abs_nonneg R])]
    linarith [le_abs_self R]

theorem isConnected_compl_half : IsConnected halfᶜ := by
  have hs : IsPreconnected (pt '' {z : ℂ | z.im ≤ 0}) :=
    (convex_halfSpace_im_le 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  refine ⟨⟨pole, pole_mem_compl_half⟩, hs.subset_closure ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_compl_half.2 hz
  · intro p hp
    induction p using OnePoint.rec with
    | infty => exact pole_mem_closure lower_unbounded
    | coe z => exact subset_closure ⟨z, mem_compl_half.1 hp, rfl⟩

/-- The closed lower half minus one real point is connected. -/
theorem isConnected_compl_half_diff (x : ℝ) : IsConnected (halfᶜ \ {realPt x}) := by
  set S : Set ℂ := {z : ℂ | z.im ≤ 0} \ {(x : ℂ)} with hSdef
  have hstar : StarConvex ℝ ((x : ℂ) - Complex.I) S := by
    intro y hy a b ha hb hab
    have hyim : y.im ≤ 0 := hy.1
    have hyx : y ≠ x := hy.2
    have him : (a • ((x : ℂ) - Complex.I) + b • y).im = -a + b * y.im := by
      simp
    refine ⟨show (a • ((x : ℂ) - Complex.I) + b • y).im ≤ 0 by rw [him]; nlinarith,
      fun he => ?_⟩
    have he' : (a • ((x : ℂ) - Complex.I) + b • y).im = 0 := by
      rw [show a • ((x : ℂ) - Complex.I) + b • y = (x : ℂ) from he]
      simp
    rw [him] at he'
    have ha0 : a = 0 := by nlinarith
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, one_smul, zero_add] at he
    exact hyx he
  have hxS : (x : ℂ) - Complex.I ∈ S := by
    refine ⟨show ((x : ℂ) - Complex.I).im ≤ 0 by simp, fun h => ?_⟩
    have := congrArg Complex.im (show ((x : ℂ) - Complex.I) = (x : ℂ) from h)
    simp at this
  have hs : IsPreconnected (pt '' S) :=
    (hstar.isPathConnected hxS).isConnected.isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hunb : ∀ R : ℝ, ∃ z ∈ S, R < ‖z‖ := fun R => by
    refine ⟨((-(|R| + 1) : ℝ) : ℂ) * Complex.I, ⟨?_, fun h => ?_⟩, ?_⟩
    · show (((-(|R| + 1) : ℝ) : ℂ) * Complex.I).im ≤ 0
      simp only [Complex.mul_I_im, Complex.ofReal_re]
      linarith [abs_nonneg R]
    · have := congrArg Complex.im (show ((-(|R| + 1) : ℝ) : ℂ) * Complex.I = (x : ℂ) from h)
      simp only [Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im] at this
      linarith [abs_nonneg R]
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [abs_nonneg R])]
      linarith [le_abs_self R]
  refine ⟨⟨pole, pole_mem_compl_half, fun h => OnePoint.infty_ne_coe _ h⟩,
    hs.subset_closure ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_compl_half.2 hz.1, fun h => hz.2 ?_⟩
    exact OnePoint.coe_injective h
  · intro p hp
    induction p using OnePoint.rec with
    | infty => exact pole_mem_closure hunb
    | coe z =>
      refine subset_closure ⟨z, ⟨mem_compl_half.1 hp.1, fun h => hp.2 ?_⟩, rfl⟩
      rw [mem_singleton_iff.1 h]
      rfl

/-- The closed lower half is locally connected. -/
theorem locConn_compl_half : SphereRiemann.LocConn halfᶜ := by
  intro p hp O hO
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨R, hR0, hR⟩ := far_of_nhds_pole hO
    set A : Set ℂ := polar '' (Ioi R ×ˢ Icc (-Real.pi) 0) with hAdef
    have hA : ∀ z ∈ A, R < ‖z‖ ∧ z.im ≤ 0 := by
      rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr' : R < r := hr
      have hr0 : 0 ≤ r := hR0.trans hr'.le
      refine ⟨by rw [norm_polar hr0]; exact hr', ?_⟩
      rw [im_polar]
      exact mul_nonpos_of_nonneg_of_nonpos hr0
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1)
    have hA' : ∀ z : ℂ, R < ‖z‖ → z.im ≤ 0 → z ∈ A := fun z hz him => by
      obtain ⟨θ, hθ, he⟩ := exists_polar_lower him
      exact ⟨(‖z‖, θ), ⟨hz, hθ⟩, he.symm⟩
    refine ⟨insert pole (pt '' A), ?_, ?_, ?_⟩
    · rintro q (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨pole_mem_compl_half, mem_of_mem_nhds hO⟩
      · exact ⟨mem_compl_half.2 (hA z hz).2, hR z (hA z hz).1⟩
    · have hs : IsPreconnected (pt '' A) :=
        (isPreconnected_polar R isPreconnected_Icc).image _ OnePoint.continuous_coe.continuousOn
      refine hs.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨?_, subset_closure⟩)
      refine pole_mem_closure fun R' => ?_
      have hnorm : ‖((-(max R R' + 1) : ℝ) : ℂ) * Complex.I‖ = max R R' + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith [le_max_left R R', hR0])]
        ring
      refine ⟨((-(max R R' + 1) : ℝ) : ℂ) * Complex.I, hA' _ ?_ ?_, ?_⟩
      · rw [hnorm]
        linarith [le_max_left R R']
      · simp only [Complex.mul_I_im, Complex.ofReal_re]
        linarith [le_max_left R R', hR0]
      · rw [hnorm]
        linarith [le_max_right R R']
    · refine mem_of_superset (inter_mem_nhdsWithin halfᶜ (nhds_pole_of R)) ?_
      rintro q ⟨hq, rfl | ⟨z, hz, rfl⟩⟩
      · exact mem_insert _ _
      · refine Or.inr ⟨z, hA' z ?_ (mem_compl_half.1 hq), rfl⟩
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
        exact hz
  | coe w =>
    have hw : w.im ≤ 0 := mem_compl_half.1 hp
    have hO' : (OnePoint.some ⁻¹' O : Set ℂ) ∈ 𝓝 w :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO'
    refine ⟨pt '' (ball w r ∩ {z : ℂ | z.im ≤ 0}), ?_, ?_, ?_⟩
    · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨mem_compl_half.2 hz2, hball hz1⟩
    · exact ((convex_ball w r).inter (convex_halfSpace_im_le 0)).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn
    · refine mem_nhdsWithin.2 ⟨pt '' ball w r,
        OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball, ⟨w, mem_ball_self hr, rfl⟩, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, hc⟩
      exact ⟨z, ⟨hz, mem_compl_half.1 hc⟩, rfl⟩

/-! ### Components of a connected set -/

theorem componentsOf_eq {A : Set Sph} (hA : IsConnected A) : componentsOf A = {A} := by
  ext U
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hA.isPreconnected.connectedComponentIn hz
  · rintro rfl
    obtain ⟨z, hz⟩ := hA.nonempty
    exact ⟨z, hz, (hA.isPreconnected.connectedComponentIn hz).symm⟩

/-! ### The access count -/

/-- **One access at the first visit.** -/
theorem soleAt_of {T : Set Sph} {x : ℝ} (hTc : IsCompact T) (hTconn : IsConnected T)
    (hTl : SphereRiemann.LocConn T) {R : ℝ} (hR : T ⊆ pt '' closedBall 0 R)
    (hxT : realPt x ∈ T) (hTx : IsConnected (T \ {realPt x})) {p0 : Sph}
    (hp0 : p0 ∈ T \ {realPt x}) (hp0h : p0 ∉ half)
    (hcl : ∀ U, IsComp (half \ T) U → pole ∈ closure U → realPt x ∈ closure U) :
    SoleAt T (realPt x) := by
  set F := halfᶜ ∪ T with hFdef
  have hxh : realPt x ∈ halfᶜ := mem_compl_half.2 (by simp)
  have hFcl : IsClosed F := isClosed_compl_half.union hTc.isClosed
  have hFc : IsCompact F := hFcl.isCompact
  have hFconn : IsConnected F := isConnected_compl_half.union ⟨realPt x, hxh, hxT⟩ hTconn
  have hFn : F.Nontrivial := ⟨pole, Or.inl pole_mem_compl_half, pt (-Complex.I),
    Or.inl (mem_compl_half.2 (by simp)), fun h => OnePoint.infty_ne_coe _ h⟩
  have hFl : LocallyConnectedSpace F := SphereRiemann.locallyConnectedSpace_of_locConn
    (HydroTrack.locConn_union isClosed_compl_half hTc.isClosed locConn_compl_half hTl)
  have hcompl : Fᶜ = half \ T := by
    ext p
    simp only [hFdef, mem_compl_iff, mem_union, not_or, not_not, mem_diff]
  -- the component far up the imaginary axis
  set b : Sph := pt (((|R| + 1 : ℝ) : ℂ) * Complex.I) with hbdef
  have hnotT : ∀ z : ℂ, |R| < ‖z‖ → pt z ∉ T := fun z hz hzT => by
    obtain ⟨v, hv, he⟩ := hR hzT
    have hvz : v = z := OnePoint.coe_injective he
    rw [hvz, mem_closedBall, dist_zero_right] at hv
    linarith [le_abs_self R]
  set Q : Set Sph := pt '' (polar '' (Ioi |R| ×ˢ Ioo 0 Real.pi)) with hQdef
  have hQsub : Q ⊆ half \ T := by
    rintro _ ⟨_, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
    have hr' : |R| < r := hr
    have hr0 : 0 < r := (abs_nonneg R).trans_lt hr'
    refine ⟨N1_1.pt_mem_half_iff.2 ?_, hnotT _ (by rw [norm_polar hr0.le]; exact hr')⟩
    rw [im_polar]
    exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hbQ : b ∈ Q := by
    refine ⟨_, ⟨(|R| + 1, Real.pi / 2), ⟨show |R| < |R| + 1 by linarith,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩, rfl⟩, ?_⟩
    simp only [hbdef, polar]
    congr 1
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hb : b ∈ half \ T := hQsub hbQ
  set U := connectedComponentIn (half \ T) b with hUdef
  have hUc : IsComp (half \ T) U := ⟨b, hb, rfl⟩
  have hUF : IsComp Fᶜ U := by rw [hcompl]; exact hUc
  have hQU : Q ⊆ U :=
    ((isPreconnected_polar |R| isPreconnected_Ioo).image _
      OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hbQ hQsub
  have hpole : pole ∈ closure U := by
    refine closure_mono hQU ?_
    refine pole_mem_closure fun R' => ⟨polar (max |R| R' + 1, Real.pi / 2),
      ⟨(max |R| R' + 1, Real.pi / 2), ⟨show |R| < max |R| R' + 1 by linarith [le_max_left |R| R'],
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩, rfl⟩, ?_⟩
    rw [norm_polar (by linarith [le_max_left |R| R', abs_nonneg R])]
    linarith [le_max_right |R| R']
  refine ⟨U, hUc, hpole, SphereRiemann.exists_extended hFc hFconn hFn hFl hUF, fun f hf => ?_⟩
  -- at most one access
  have hFz : IsConnected (F \ {realPt x}) := by
    have e : F \ {realPt x} = (halfᶜ \ {realPt x}) ∪ (T \ {realPt x}) := by
      rw [hFdef, union_sdiff_distrib]
    rw [e]
    exact (isConnected_compl_half_diff x).union ⟨p0, ⟨hp0h, hp0.2⟩, hp0⟩ hTx
  have hle : (accesses f (realPt x)).encard ≤ 1 := by
    have h := SectorSeparation.accesses_le hFcl hUF hf (realPt x)
      (by rw [componentsOf_eq hFz]; exact finite_singleton _)
    rwa [componentsOf_eq hFz, encard_singleton] at h
  -- at least one access
  have hz : realPt x ∈ closure U := hcl U hUc hpole
  have hcd : IsCompact (closure disc) := isClosed_closure.isCompact
  have hUim : closure U ⊆ f '' closure disc :=
    closure_minimal (hf.1.2.2.1.surjOn.trans (image_mono subset_closure))
      (hcd.image_of_continuousOn hf.2).isClosed
  obtain ⟨u, hu, hfu⟩ := hUim hz
  have hund : u ∉ disc := fun hud => by
    have h1 : f u ∈ U := hf.1.2.2.1.mapsTo hud
    rw [hfu] at h1
    exact (connectedComponentIn_subset _ _ h1).2 hxT
  have hcirc : u ∈ unitCircle := by
    obtain ⟨v, hv, rfl⟩ := SphereRiemann.closure_disc_subset hu
    have hv1 : ‖v‖ ≤ 1 := by rwa [mem_closedBall, dist_zero_right] at hv
    have hv2 : ¬ ‖v‖ < 1 := fun h => hund ⟨v, by rwa [D, mem_ball, dist_zero_right], rfl⟩
    exact ⟨v, by rw [circle, mem_sphere, dist_zero_right]; linarith [not_lt.1 hv2], rfl⟩
  have hge : 1 ≤ (accesses f (realPt x)).encard :=
    one_le_encard_iff_nonempty.2 ⟨u, hcirc, hfu⟩
  exact le_antisymm hle hge

end IGBlueprint.Lib.N15_3Acc
