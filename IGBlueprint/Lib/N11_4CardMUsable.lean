import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.Lib.N12_1FinWk
import IGBlueprint.Lib.N13_3FinGeo
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N1_1LiftMeas
import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# Node 11.4, measurability of `card_M`: the usable pairs of shields are a Borel set

The two orders of a pair of simple chords with disjoint open traces give disjoint analytic sets
whose union is Borel, so each of them is Borel (Souslin).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Bornology MeasureTheory
open scoped Complex

namespace IGBlueprint.Lib.N11_4

open IGBlueprint InteractingSLE.Foundations InteractingSLE.Foundations.ThetaCurve

local instance : BorelSpace Sph := ⟨rfl⟩

-- the metric topology of `CurveBorel` is the one with the standard Borel structure
attribute [-instance] IGBlueprint.curveTopology

/-! ### The sphere map carrying the half plane to a disc -/

/-- `z ↦ 1/(z + i)` on the sphere. -/
def MH : Sph ≃ₜ Sph := N4_5E.Θ.symm

def mz (p : Sph) : ℂ := value (MH p)

def mc : ℂ := -Complex.I / 2

lemma add_I_ne {z : ℂ} (hz : z ≠ -Complex.I) : z + Complex.I ≠ 0 := fun h =>
  hz (eq_neg_of_add_eq_zero_left h)

lemma ne_neg_I {z : ℂ} (hz : 0 ≤ z.im) : z ≠ -Complex.I := by
  intro h
  rw [h] at hz
  simp at hz
  linarith

lemma MH_pt {z : ℂ} (hz : z ≠ -Complex.I) : MH (pt z) = pt ((z + Complex.I)⁻¹) := by
  rw [MH, Homeomorph.symm_apply_eq, N4_5E.Θ_pt (inv_ne_zero (add_I_ne hz)), inv_inv,
    add_sub_cancel_right]

lemma MH_pole : MH pole = pt 0 := by
  rw [MH, Homeomorph.symm_apply_eq, N4_5E.Θ_zero]

lemma mz_pt {z : ℂ} (hz : z ≠ -Complex.I) : mz (pt z) = (z + Complex.I)⁻¹ := by
  rw [mz, MH_pt hz]
  rfl

lemma mz_pole : mz pole = 0 := by
  rw [mz, MH_pole]
  rfl

lemma cl_cases {p : Sph} (hp : p ∈ closure half) : p = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ p = pt z := by
  by_cases h : p ∈ half
  · obtain ⟨z, hz, rfl⟩ := h
    exact Or.inr ⟨z, le_of_lt hz, rfl⟩
  · rcases N17_2Far.frontier_half_cases (N17_2Far.isOpen_half.frontier_eq.symm ▸ ⟨hp, h⟩ : p ∈ frontier half) with h1 | ⟨t, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(t : ℂ), by simp, rfl⟩

lemma MH_ne {p : Sph} (hp : p ∈ closure half) : MH p ≠ pole := by
  rcases cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · rw [MH_pole]
    exact OnePoint.coe_ne_infty _
  · rw [MH_pt (ne_neg_I hz)]
    exact OnePoint.coe_ne_infty _

lemma pt_mz {p : Sph} (hp : p ∈ closure half) : pt (mz p) = MH p :=
  N4_5.pt_value' (MH_ne hp)

lemma Θ_mz {p : Sph} (hp : p ∈ closure half) : N4_5E.Θ (pt (mz p)) = p := by
  rw [pt_mz hp]
  exact N4_5E.Θ.apply_symm_apply p

lemma mz_injOn : InjOn mz (closure half) := by
  intro p hp q hq h
  have := congrArg pt h
  rw [pt_mz hp, pt_mz hq] at this
  exact MH.injective this

lemma mz_cont : ContinuousOn mz (closure half) := fun p hp =>
  ((N4_5.continuousAt_value (MH_ne hp)).comp MH.continuous.continuousAt).continuousWithinAt

lemma norm_sq_mc {z : ℂ} (hz : z ≠ -Complex.I) :
    ‖(z + Complex.I)⁻¹ - mc‖ = ‖z - Complex.I‖ / (2 * ‖z + Complex.I‖) := by
  have h0 := add_I_ne hz
  have e : (z + Complex.I)⁻¹ - mc = Complex.I * (z - Complex.I) / (2 * (z + Complex.I)) := by
    unfold mc
    field_simp
    linear_combination (2 : ℂ) * Complex.I_sq
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul]
  norm_num

lemma norm_sub_le_add {z : ℂ} (hz : 0 ≤ z.im) : ‖z - Complex.I‖ ≤ ‖z + Complex.I‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

lemma mz_mem_closedBall {p : Sph} (hp : p ∈ closure half) : mz p ∈ closedBall mc (1 / 2) := by
  rw [mem_closedBall, dist_eq_norm]
  rcases cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · rw [mz_pole]
    simp [mc]
  · have h0 := ne_neg_I hz
    have hpos : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne h0)
    rw [mz_pt h0, norm_sq_mc h0, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_sub_le_add hz]

/-- The points outside the disc. -/
def outer : Set ℂ := {v | 1 / 2 < ‖v - mc‖}

lemma outer_preconnected : IsPreconnected outer := by
  have e : outer = (fun q : ℝ × ℝ => mc + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) ''
      (Ioi (1 / 2) ×ˢ univ) := by
    ext v
    constructor
    · intro hv
      refine ⟨(‖v - mc‖, Complex.arg (v - mc)), ⟨hv, mem_univ _⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
      have hr' : (1 / 2 : ℝ) < r := hr
      show 1 / 2 < ‖mc + (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I) - mc‖
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hr'
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

lemma outer_unbounded : ¬ IsBounded outer := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have hC0 : 0 ≤ |C| := abs_nonneg _
  have hm : ((|C| + 2 : ℝ) : ℂ) ∈ outer := by
    show 1 / 2 < ‖((|C| + 2 : ℝ) : ℂ) - mc‖
    have h1 := Complex.abs_re_le_norm (((|C| + 2 : ℝ) : ℂ) - mc)
    have e : (((|C| + 2 : ℝ) : ℂ) - mc).re = |C| + 2 := by
      simp [mc, -Complex.ofReal_add]
    rw [e, abs_of_nonneg (by linarith)] at h1
    linarith
  have := hC _ hm
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
  linarith [le_abs_self C]

/-! ### Components of the complement of a Jordan curve in the disc -/

lemma eq_bounded_component {Γ W : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ)
    (hWo : IsOpen W) (hWc : IsPreconnected W) (hWne : W.Nonempty) (hWb : IsBounded W)
    (hWΓ : W ⊆ Γᶜ) (hcl : closure W ⊆ W ∪ Γ) {x : ℂ} (hx : x ∈ Γᶜ)
    (hxb : IsBounded (connectedComponentIn Γᶜ x))
    (huniq : ∀ y ∈ Γᶜ, IsBounded (connectedComponentIn Γᶜ y) →
      connectedComponentIn Γᶜ y = connectedComponentIn Γᶜ x) :
    W = connectedComponentIn Γᶜ x := by
  obtain ⟨w, hw⟩ := hWne
  have h1 : W ⊆ connectedComponentIn Γᶜ w := hWc.subset_connectedComponentIn hw hWΓ
  have h2 : connectedComponentIn Γᶜ w ⊆ W := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo
      ⟨w, mem_connectedComponentIn (hWΓ hw), hw⟩ ?_
    rintro z ⟨hz, hzc⟩
    rcases hcl hz with h | h
    · exact h
    · exact absurd h (connectedComponentIn_subset _ _ hzc)
  have e : connectedComponentIn Γᶜ w = W := Subset.antisymm h2 h1
  rw [← e]
  exact huniq w (hWΓ hw) (e ▸ hWb)

lemma bounded_unique {Γ : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ) :
    ∃ x ∈ Γᶜ, IsBounded (connectedComponentIn Γᶜ x) ∧
      ∀ y ∈ Γᶜ, IsBounded (connectedComponentIn Γᶜ y) →
        connectedComponentIn Γᶜ y = connectedComponentIn Γᶜ x := by
  obtain ⟨x₁, hx₁, x₀, -, hb, hu, -, hun, -, -⟩ := Jordan.jordan_curve_components_complex hΓ
  refine ⟨x₁, hx₁, hb, fun y hy hyb => ?_⟩
  have hy' := hy
  rw [hun] at hy'
  rcases hy' with h | h
  · exact (connectedComponentIn_eq h).symm
  · exact absurd (connectedComponentIn_eq h ▸ hyb) hu

/-! ### Strip charts from `pt 0` to `pole` -/

section Chart

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)

include hf

lemma strip_image : f '' half = U := hf.1.1.1.2.2.1.image_eq

lemma strip_closure : f '' closure half = closure U := by
  refine Subset.antisymm ?_ (closure_minimal ?_ ?_)
  · have := (hf.1.1.2.image_closure).trans (closure_mono (strip_image hf).subset)
    exact this
  · rw [← strip_image hf]
    exact image_mono subset_closure
  · exact (isClosed_closure.isCompact.image_of_continuousOn hf.1.1.2).isClosed

lemma strip_bdry_disj : Disjoint (f '' (closure half \ half)) U := by
  rw [← strip_image hf, disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h' := hf.2 (subset_closure hq) hp.1 h
  exact hp.2 (h' ▸ hq)

end Chart

lemma ray_in_bdry (s : Side) : s.physicalRay ⊆ closure half \ half := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨N7_3Fin.realPt_mem x, N7_3Fin.realPt_not_half x⟩

lemma ray_nonempty (s : Side) : s.physicalRay.Nonempty := by
  obtain ⟨x, hx⟩ : s.ray.Nonempty := by
    cases s
    · exact ⟨-1, show 0 < Side.left.sign * (-1) by norm_num [Side.sign]⟩
    · exact ⟨1, show 0 < Side.right.sign * 1 by norm_num [Side.sign]⟩
  exact ⟨_, x, hx, rfl⟩

lemma ray_preconnected (s : Side) : IsPreconnected s.ray := by
  cases s
  · have : Side.left.ray = Iio 0 := by
      ext x
      show 0 < Side.left.sign * x ↔ x < 0
      simp [Side.sign]
    rw [this]
    exact isPreconnected_Iio
  · have : Side.right.ray = Ioi 0 := by
      ext x
      show 0 < Side.right.sign * x ↔ 0 < x
      simp [Side.sign]
    rw [this]
    exact isPreconnected_Ioi

lemma bdry_eq : closure half \ half = {pole, pt 0} ∪ (Side.left.physicalRay ∪ Side.right.physicalRay) := by
  apply Subset.antisymm
  · intro p hp
    rcases N17_2Far.frontier_half_cases (N17_2Far.isOpen_half.frontier_eq.symm ▸ hp : p ∈ frontier half) with h | ⟨t, rfl⟩
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact Or.inr (Or.inl ⟨t, show 0 < Side.left.sign * t by simp [Side.sign, ht], rfl⟩)
      · subst ht
        exact Or.inl (Or.inr N7_3Fin.realPt_zero)
      · exact Or.inr (Or.inr ⟨t, show 0 < Side.right.sign * t by simp [Side.sign, ht], rfl⟩)
  · rintro p (h | h)
    · rcases h with rfl | rfl
      · exact ⟨N4_5.pole_mem_closure_half, N17_2Comp.pole_not_mem_half⟩
      · rw [← N7_3Fin.realPt_zero]
        exact ⟨N7_3Fin.realPt_mem 0, N7_3Fin.realPt_not_half 0⟩
    · rcases h with h | h
      · exact ray_in_bdry _ h
      · exact ray_in_bdry _ h

/-! ### Simple chords -/

structure Chd (c : Curve) : Prop where
  chord : halfChord c
  simple : c.Simple

lemma Chd.run0 {c : Curve} (h : Chd c) : c.run 0 = pt 0 := h.chord.1

lemma Chd.run1 {c : Curve} (h : Chd c) : c.run 1 = pole := h.chord.2.1

lemma Chd.open_eq {c : Curve} (h : Chd c) : c.openTrace = c.trace \ {pole, pt 0} := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
    rintro (e | e)
    · rw [← h.run1] at e
      exact hu.2.ne (h.simple (Ioo_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ e)
    · rw [mem_singleton_iff, ← h.run0] at e
      exact hu.1.ne' (h.simple (Ioo_subset_Icc_self hu) ⟨le_rfl, zero_le_one⟩ e)
  · rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun e => hne (Or.inr ?_),
      lt_of_le_of_ne hu.2 fun e => hne (Or.inl ?_)⟩, rfl⟩
    · rw [mem_singleton_iff, ← e, h.run0]
    · rw [e, h.run1]

lemma Chd.ends {c : Curve} (h : Chd c) : {pole, pt 0} ⊆ c.trace := by
  rintro p (rfl | rfl)
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.run1⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.run0⟩

lemma Chd.open_nonempty {c : Curve} (_h : Chd c) : c.openTrace.Nonempty :=
  ⟨c.run (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

lemma Chd.open_sub {c : Curve} (_h : Chd c) : c.openTrace ⊆ c.trace :=
  image_mono Ioo_subset_Icc_self

lemma Chd.cl {c : Curve} (h : Chd c) : c.trace ⊆ closure half := h.chord.2.2

lemma Chd.compact {c : Curve} (_h : Chd c) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

/-- The curve in the disc. -/
def disc (c : Curve) : ℝ → ℂ := fun u => mz (c.run u)

lemma Chd.disc_arc {c : Curve} (h : Chd c) : IsArcFrom (disc c) (mz (pt 0)) (mz pole) := by
  refine ⟨mz_cont.comp (N17_2Window.continuous_run c).continuousOn
      fun u hu => h.cl ⟨u, hu, rfl⟩, ?_, ?_, ?_⟩
  · intro u hu v hv e
    exact h.simple hu hv (mz_injOn (h.cl ⟨u, hu, rfl⟩) (h.cl ⟨v, hv, rfl⟩) e)
  · show mz (c.run 0) = mz (pt 0)
    rw [h.run0]
  · show mz (c.run 1) = mz pole
    rw [h.run1]

lemma arc_disc (c : Curve) : arc (disc c) = mz '' c.trace := by
  unfold arc disc Curve.trace
  rw [image_image]

lemma jordan_of {L R : Curve} (hL : Chd L) (hR : Chd R) (hd : Disjoint L.openTrace R.openTrace) :
    LQGMetric.JordanMap.IsJordanCurve (mz '' (L.trace ∪ R.trace)) := by
  rw [image_union, ← arc_disc, ← arc_disc]
  refine isJordanCurve_arc_union hL.disc_arc hR.disc_arc ?_
  rw [arc_disc, arc_disc]
  rintro v ⟨⟨p, hp, rfl⟩, ⟨q, hq, e⟩⟩
  have hpq : q = p := mz_injOn (hR.cl hq) (hL.cl hp) e
  subst hpq
  by_cases h : q ∈ ({pole, pt 0} : Set Sph)
  · rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have h1 : q ∈ L.openTrace := by rw [hL.open_eq]; exact ⟨hp, h⟩
    have h2 : q ∈ R.openTrace := by rw [hR.open_eq]; exact ⟨hq, h⟩
    exact absurd h2 (disjoint_left.1 hd h1)

/-! ### One of the two orders is usable -/

theorem usable_of_disjoint {L R : Curve} (hL : Chd L) (hR : Chd R)
    (hd : Disjoint L.openTrace R.openTrace) : usable (L, R) ∨ usable (R, L) := by
  set Γ : Set ℂ := mz '' (L.trace ∪ R.trace) with hΓdef
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ := jordan_of hL hR hd
  obtain ⟨z₀, hz₀, hb, -⟩ := bounded_unique hJ
  set W := connectedComponentIn Γᶜ z₀ with hW
  have hsub : L.trace ∪ R.trace ⊆ closure half := union_subset hL.cl hR.cl
  have hΓball : Γ ⊆ closedBall mc (1 / 2) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mz_mem_closedBall (hsub hp)
  have hΓc : IsCompact Γ := Schoenflies.isCompact_of_isJordanCurve hJ
  have hWo : IsOpen W := hΓc.isClosed.isOpen_compl.connectedComponentIn
  have hout : outer ⊆ Γᶜ := fun v hv h => by
    have := hΓball h
    rw [mem_closedBall, dist_eq_norm] at this
    exact absurd hv (not_lt.2 this)
  have hWball : W ⊆ ball mc (1 / 2) := by
    have h1 : W ⊆ closedBall mc (1 / 2) := by
      intro v hv
      by_contra hcon
      rw [mem_closedBall, dist_eq_norm, not_le] at hcon
      have h2 : outer ⊆ connectedComponentIn Γᶜ v :=
        outer_preconnected.subset_connectedComponentIn hcon hout
      rw [← connectedComponentIn_eq hv] at h2
      exact outer_unbounded (hb.subset h2)
    have := interior_maximal h1 hWo
    rwa [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at this
  have hx : mz (pt 0) ∈ Γ := ⟨pt 0, Or.inl (hL.ends (Or.inr rfl)), rfl⟩
  have hy : mz pole ∈ Γ := ⟨pole, Or.inl (hL.ends (Or.inl rfl)), rfl⟩
  have h0cl : pt 0 ∈ closure half := hL.cl (hL.ends (Or.inr rfl))
  have h1cl : pole ∈ closure half := N4_5.pole_mem_closure_half
  have hxy : mz (pt 0) ≠ mz pole := fun e =>
    OnePoint.coe_ne_infty (0 : ℂ) (mz_injOn h0cl h1cl e)
  obtain ⟨F, hF, -, hFb⟩ := N4_5.exists_stripChart hJ hz₀ hb hx hy hxy
  have hpole : pole ∉ pt '' W := by
    rintro ⟨v, -, h⟩
    exact OnePoint.coe_ne_infty v h
  have hG := N4_5E.stripChart_Θ hF hpole
  rw [Θ_mz h0cl, Θ_mz h1cl] at hG
  set G : SphereMap := N4_5E.Θ ∘ F with hGdef
  set V : Region := N4_5E.Θ '' (pt '' W) with hVdef
  have hVhalf : V ⊆ half := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' := hWball hv
    rw [mem_ball, dist_eq_norm] at hv'
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp [mc] at hv'
    refine ⟨v⁻¹ - Complex.I, ?_, (N4_5E.Θ_pt hv0).symm⟩
    set z := v⁻¹ - Complex.I with hz
    have hvz : v = (z + Complex.I)⁻¹ := by rw [hz, sub_add_cancel, inv_inv]
    have hz0 : z ≠ -Complex.I := by
      intro h
      rw [h, neg_add_cancel, inv_zero] at hvz
      exact hv0 hvz
    rw [hvz, norm_sq_mc hz0] at hv'
    have hpos : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz0)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hv'
    by_contra hcon
    have hle : z.im ≤ 0 := not_lt.1 hcon
    have : ‖z + Complex.I‖ ≤ ‖z - Complex.I‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im]
      nlinarith
    linarith
  have hGb : G '' (closure half \ half) = L.trace ∪ R.trace := by
    rw [hGdef, image_comp, hFb, hΓdef, image_image, image_image]
    conv_rhs => rw [← image_id (L.trace ∪ R.trace)]
    exact image_congr fun p hp => Θ_mz (hsub hp)
  have hG0 : G (pt 0) = pt 0 := hG.1.2.1
  have hG1 : G pole = pole := hG.1.2.2
  have hinj : InjOn G (closure half) := hG.2
  have h0b : pt 0 ∈ closure half \ half := by
    rw [bdry_eq]; exact Or.inl (Or.inr rfl)
  have h1b : pole ∈ closure half \ half := by
    rw [bdry_eq]; exact Or.inl (Or.inl rfl)
  -- the two banks together are the two open traces
  have hbanks : bank G .left ∪ bank G .right = L.openTrace ∪ R.openTrace := by
    have e1 : (bank G .left ∪ bank G .right) = G '' (closure half \ half) \ {pole, pt 0} := by
      apply Subset.antisymm
      · have key : ∀ s : Side, bank G s ⊆ G '' (closure half \ half) \ {pole, pt 0} := by
          rintro s _ ⟨p, hp, rfl⟩
          have hpb := ray_in_bdry s hp
          refine ⟨⟨p, hpb, rfl⟩, ?_⟩
          obtain ⟨t, ht, rfl⟩ := hp
          have ht0 : t ≠ 0 := by
            intro h
            subst h
            exact (lt_irrefl (0 : ℝ)) (by simpa [Side.ray] using ht)
          rintro (e | e)
          · rw [← hG1] at e
            exact OnePoint.coe_ne_infty _ (hinj hpb.1 h1b.1 e)
          · rw [mem_singleton_iff, ← hG0] at e
            have := hinj hpb.1 h0b.1 e
            rw [← N7_3Fin.realPt_zero] at this
            exact ht0 (N7_3Fin.realPt_inj this)
        exact union_subset (key .left) (key .right)
      · rintro _ ⟨⟨p, hp, rfl⟩, hne⟩
        rw [bdry_eq] at hp
        rcases hp with hp | hp
        · rcases hp with rfl | rfl
          · exact absurd (Or.inl hG1) hne
          · exact absurd (Or.inr hG0) hne
        · rcases hp with hp | hp
          · exact Or.inl ⟨p, hp, rfl⟩
          · exact Or.inr ⟨p, hp, rfl⟩
    rw [e1, hGb, hL.open_eq, hR.open_eq, union_diff_distrib]
  have hpre : ∀ s : Side, IsPreconnected (bank G s) := fun s => by
    have e : bank G s = (G ∘ realPt) '' s.ray := by
      rw [image_comp]; rfl
    rw [e]
    refine (ray_preconnected s).image _ (hG.1.1.2.comp ?_ fun x _ => N7_3Fin.realPt_mem x)
    exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have hne : ∀ s : Side, (bank G s).Nonempty := fun s => (ray_nonempty s).image _
  have hLR : ∀ s : Side, bank G s ⊆ L.openTrace ∨ bank G s ⊆ R.openTrace := by
    intro s
    have hsu : bank G s ⊆ L.openTrace ∪ R.openTrace := by
      rw [← hbanks]
      cases s
      · exact subset_union_left
      · exact subset_union_right
    have inR : ∀ p ∈ L.openTrace, p ∉ R.trace := fun p hp hr => by
      have hp' := hL.open_eq ▸ hp
      exact disjoint_left.1 hd hp (hR.open_eq ▸ ⟨hr, hp'.2⟩)
    have inL : ∀ p ∈ R.openTrace, p ∉ L.trace := fun p hp hl => by
      have hp' := hR.open_eq ▸ hp
      exact disjoint_left.1 hd (hL.open_eq ▸ ⟨hl, hp'.2⟩) hp
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, haL⟩, ⟨b, hb', hbR⟩⟩ := And.intro
      (not_subset.1 hcon.1) (not_subset.1 hcon.2)
    have haR : a ∈ R.openTrace := (hsu ha).resolve_left haL
    have hbL : b ∈ L.openTrace := (hsu hb').resolve_right hbR
    have := hpre s R.traceᶜ L.traceᶜ hR.compact.isClosed.isOpen_compl
      hL.compact.isClosed.isOpen_compl
      (fun p hp => (hsu hp).imp (inR p) (inL p)) ⟨b, hb', inR b hbL⟩ ⟨a, ha, inL a haR⟩
    obtain ⟨p, hp, hpR, hpL⟩ := this
    rcases hsu hp with h | h
    · exact hpL (hL.open_sub h)
    · exact hpR (hR.open_sub h)
  have split : ∀ {A B : Curve}, Chd A → Chd B → Disjoint A.openTrace B.openTrace →
      bank G .left ⊆ A.openTrace → bank G .right ⊆ B.openTrace →
      A.openTrace ∪ B.openTrace = L.openTrace ∪ R.openTrace → usable (A, B) := by
    intro A B hA hB hAB h1 h2 hu
    have e1 : bank G .left = A.openTrace := by
      refine Subset.antisymm h1 fun p hp => ?_
      have : p ∈ bank G .left ∪ bank G .right := by
        rw [hbanks, ← hu]; exact Or.inl hp
      exact this.resolve_right fun h => disjoint_left.1 hAB hp (h2 h)
    have e2 : bank G .right = B.openTrace := by
      refine Subset.antisymm h2 fun p hp => ?_
      have : p ∈ bank G .left ∪ bank G .right := by
        rw [hbanks, ← hu]; exact Or.inr hp
      exact this.resolve_left fun h => disjoint_left.1 hAB (h1 h) hp
    refine ⟨hA.chord, hB.chord, hA.simple, hB.simple, V, hVhalf, G, ?_⟩
    have s0 : A.start = pt 0 := hA.run0
    have s1 : A.finish = pole := hA.run1
    refine ⟨?_, hB.run0.trans s0.symm, hB.run1.trans s1.symm, e1, e2⟩
    rw [s0, s1]
    exact hG
  have nonboth : ∀ {A : Curve}, Chd A → bank G .left ⊆ A.openTrace →
      bank G .right ⊆ A.openTrace → ∀ {B : Curve}, Chd B → Disjoint A.openTrace B.openTrace →
      A.openTrace ∪ B.openTrace = L.openTrace ∪ R.openTrace → False := by
    intro A _ h1 h2 B hB hAB hu
    obtain ⟨p, hp⟩ := hB.open_nonempty
    have : p ∈ bank G .left ∪ bank G .right := by
      rw [hbanks, ← hu]; exact Or.inr hp
    exact disjoint_left.1 hAB (this.elim (h1 ·) (h2 ·)) hp
  rcases hLR .left with a | a <;> rcases hLR .right with b | b
  · exact (nonboth hL a b hR hd rfl).elim
  · exact Or.inl (split hL hR hd a b rfl)
  · exact Or.inr (split hR hL hd.symm a b (union_comm _ _))
  · exact (nonboth hR a b hL hd.symm (union_comm _ _)).elim

/-! ### Never both orders -/

lemma usable_data {L R : Curve} (h : usable (L, R)) : Chd L ∧ Chd R ∧ ∃ U ⊆ half, ∃ f,
    StripChart f U (pt 0) pole ∧ bank f .left = L.openTrace ∧ bank f .right = R.openTrace := by
  obtain ⟨h1, h2, h3, h4, U, hU, f, hf, -, -, hl, hr⟩ := h
  have s0 : L.start = pt 0 := h1.1
  have s1 : L.finish = pole := h1.2.1
  rw [s0, s1] at hf
  exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, U, hU, f, hf, hl, hr⟩

lemma banks_disj {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) :
    Disjoint (bank f .left) (bank f .right) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have := hf.2 (ray_in_bdry _ hq).1 (ray_in_bdry _ hp).1 e
  subst this
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, e'⟩ := hq
  have := N7_3Fin.realPt_inj e'
  subst this
  have a : 0 < Side.left.sign * y := hx
  have b : 0 < Side.right.sign * y := hy
  norm_num [Side.sign] at a b
  linarith

lemma strip_bdry_eq {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    {A B : Curve} (hA : Chd A) (hB : Chd B)
    (hbk : bank f .left ∪ bank f .right = A.openTrace ∪ B.openTrace) :
    f '' (closure half \ half) = A.trace ∪ B.trace := by
  have h0 : f (pt 0) = pt 0 := hf.1.2.1
  have h1 : f pole = pole := hf.1.2.2
  have e : A.trace ∪ B.trace = {pole, pt 0} ∪ (A.openTrace ∪ B.openTrace) := by
    rw [hA.open_eq, hB.open_eq, ← union_diff_distrib, union_diff_cancel]
    exact hA.ends.trans subset_union_left
  rw [bdry_eq, image_union, image_union, image_pair, h0, h1, e, ← hbk]
  rfl

theorem not_both {L R : Curve} (h : usable (L, R)) (h' : usable (R, L)) : False := by
  obtain ⟨hL, hR, U, hU, f, hf, hfl, hfr⟩ := usable_data h
  obtain ⟨-, -, V, hV, g, hg, hgl, hgr⟩ := usable_data h'
  have hd : Disjoint L.openTrace R.openTrace := hfl ▸ hfr ▸ banks_disj hf
  set Γ : Set ℂ := mz '' (L.trace ∪ R.trace) with hΓdef
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ := jordan_of hL hR hd
  have hsub : L.trace ∪ R.trace ⊆ closure half := union_subset hL.cl hR.cl
  obtain ⟨z₀, hz₀, hb, huniq⟩ := bounded_unique hJ
  have key : ∀ (f : SphereMap) (U : Region), U ⊆ half → StripChart f U (pt 0) pole →
      f '' (closure half \ half) = L.trace ∪ R.trace →
      mz '' U = connectedComponentIn Γᶜ z₀ := by
    intro f U hU hf hbd
    have hUcl : U ⊆ closure half := hU.trans subset_closure
    have hclU : closure U ⊆ closure half := closure_mono hU
    have hUo : IsOpen U := hf.1.1.1.2.1.1
    have hUc : IsPreconnected U := hf.1.1.1.2.1.2.isPreconnected
    have hclsub : closure U ⊆ U ∪ (L.trace ∪ R.trace) := by
      rw [← strip_closure hf, ← hbd]
      rintro _ ⟨p, hp, rfl⟩
      by_cases h : p ∈ half
      · exact Or.inl ((strip_image hf).subset ⟨p, h, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
    have hdisj : Disjoint (L.trace ∪ R.trace) U := hbd ▸ strip_bdry_disj hf
    have himg : mz '' U = pt ⁻¹' (MH '' U) := by
      ext v
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, (pt_mz (hUcl hp)).symm⟩
      · rintro ⟨p, hp, e⟩
        refine ⟨p, hp, ?_⟩
        rw [mz, e]
        rfl
    refine eq_bounded_component hJ ?_ ?_ ?_ ?_ ?_ ?_ hz₀ hb huniq
    · rw [himg]
      exact (MH.isOpenMap _ hUo).preimage OnePoint.continuous_coe
    · exact hUc.image _ (mz_cont.mono hUcl)
    · refine Set.Nonempty.image _ ?_
      rw [← strip_image hf]
      exact (show half.Nonempty from ⟨pt Complex.I, Complex.I,
        show (0 : ℝ) < Complex.I.im by simp, rfl⟩).image _
    · exact isBounded_closedBall.subset (image_subset_iff.2 fun p hp =>
        mz_mem_closedBall (hUcl hp))
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      have := mz_injOn (hsub hq) (hUcl hp) e
      subst this
      exact disjoint_left.1 hdisj hq hp
    · have hc : IsCompact (mz '' closure U) :=
        isClosed_closure.isCompact.image_of_continuousOn (mz_cont.mono hclU)
      refine (closure_minimal (image_mono subset_closure) hc.isClosed).trans ?_
      rw [hΓdef, ← image_union]
      exact image_mono hclsub
  have hbf := strip_bdry_eq hf hL hR (by rw [hfl, hfr])
  have hbg := strip_bdry_eq hg hL hR (by rw [hgl, hgr, union_comm])
  have eUV : U = V := by
    have e := (key f U hU hf hbf).trans (key g V hV hg hbg).symm
    refine (mz_injOn.image_eq_image_iff (hU.trans subset_closure)
      (hV.trans subset_closure)).1 e
  subst eUV
  have hpU : pole ∉ U := fun h => N17_2Comp.pole_not_mem_half (hU h)
  obtain ⟨a, ha, hfg⟩ := N17_2Chart.stripChart_unique hpU hf hg
  have hsub' : Side.right.physicalRay ⊆ closure half := fun p hp => (ray_in_bdry _ hp).1
  have hray : dilation a '' Side.right.physicalRay = Side.right.physicalRay := by
    have e : ∀ x : ℝ, dilation a (realPt x) = realPt (a * x) := fun x => by
      show pt ((a : ℂ) * (x : ℂ)) = pt ((a * x : ℝ) : ℂ)
      rw [Complex.ofReal_mul]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨a * x, ?_, (e x).symm⟩
      have : 0 < Side.right.sign * x := hx
      show 0 < Side.right.sign * (a * x)
      rw [mul_left_comm]
      exact mul_pos ha this
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨realPt (a⁻¹ * x), ⟨a⁻¹ * x, ?_, rfl⟩, ?_⟩
      · have : 0 < Side.right.sign * x := hx
        show 0 < Side.right.sign * (a⁻¹ * x)
        rw [mul_left_comm]
        exact mul_pos (inv_pos.2 ha) this
      · rw [e, mul_inv_cancel_left₀ ha.ne']
  have hbank : bank f .right = bank g .right := by
    unfold bank
    rw [(hfg.mono hsub').image_eq, image_comp, hray]
  rw [hfr, hgr] at hbank
  obtain ⟨p, hp⟩ := hR.open_nonempty
  exact disjoint_left.1 hd (hbank ▸ hp) hp

/-! ### Borelness -/

lemma measurableSet_halfChord' : MeasurableSet {c : Curve | halfChord c} := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have h2 : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have e : {c : Curve | c.trace ⊆ closure half} =
        ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ unitInterval, {c : Curve | c.run q ∈ closure half} := by
      ext c
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · exact fun h q hq => h ⟨q, hq, rfl⟩
      · rintro h _ ⟨u, hu, rfl⟩
        have hu' : u ∈ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
          have := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
          have h2 := closure_mono this
          rw [closure_closure, closure_Ioo zero_ne_one] at h2
          exact h2 hu
        refine isClosed_closure.closure_subset ((image_closure_subset_closure_image
          (N17_2Window.continuous_run c)).trans (closure_mono ?_) ⟨u, hu', rfl⟩)
        rintro _ ⟨_, ⟨ht, q, rfl⟩, rfl⟩
        exact h q (Ioo_subset_Icc_self ht)
    rw [e]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      N1_1.measurable_run q isClosed_closure.measurableSet
  exact h0.inter (h1.inter h2)

lemma analytic_usable : AnalyticSet {s : Shields | usable s} := by
  have e : {s : Shields | usable s} = Prod.snd '' N9_4Fin.GP := by
    ext s
    constructor
    · intro h
      obtain ⟨M, hM⟩ := N12_1Fin.usable_gp h
      exact ⟨(M, s), hM, rfl⟩
    · rintro ⟨⟨M, t⟩, hM, rfl⟩
      exact N13_3Fin.gp_usable hM
  rw [e]
  exact N9_4Fin.measurableSet_gp.analyticSet_image measurable_snd

lemma analytic_usable_swap : AnalyticSet {s : Shields | usable (s.2, s.1)} := by
  have e : {s : Shields | usable (s.2, s.1)} =
      (fun z : Curve × Shields => (z.2.2, z.2.1)) '' N9_4Fin.GP := by
    ext ⟨L, R⟩
    constructor
    · intro h
      obtain ⟨M, hM⟩ := N12_1Fin.usable_gp (S := (R, L)) h
      exact ⟨(M, (R, L)), hM, rfl⟩
    · rintro ⟨⟨M, ⟨a, b⟩⟩, hM, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact N13_3Fin.gp_usable hM
  rw [e]
  exact N9_4Fin.measurableSet_gp.analyticSet_image
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))

lemma measurableSet_pairs : MeasurableSet {s : Shields | halfChord s.1 ∧ halfChord s.2 ∧ s.1.Simple ∧ s.2.Simple ∧
    Disjoint s.1.openTrace s.2.openTrace} := by
  have h1 : MeasurableSet {s : Shields | Disjoint s.1.openTrace s.2.openTrace} := by
    have key : ∀ (L R : Curve), Disjoint L.openTrace R.openTrace ↔
        ∀ n : ℕ, Disjoint L.openTrace
          (R.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).trace := by
      intro L R
      have hb : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
        intro n
        have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by
          have := n.cast_nonneg (α := ℝ); linarith
        have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
        exact ⟨by positivity, by linarith⟩
      have tr : ∀ n : ℕ, (R.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).trace
          = R.run '' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := fun n =>
        N15_1.trace_part R (hb n).1.le (hb n).2 (by linarith [(hb n).1])
      simp only [tr]
      constructor
      · intro h n
        have sub : Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ⊆ Ioo (0 : ℝ) 1 :=
          fun u hu => ⟨lt_of_lt_of_le (hb n).1 hu.1,
            lt_of_le_of_lt hu.2 (by linarith [(hb n).1])⟩
        exact h.mono_right (image_mono sub)
      · intro h
        rw [disjoint_left]
        rintro _ hp ⟨u, hu, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hu.1 (sub_pos.2 hu.2))
        have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        refine disjoint_left.1 (h n) hp ⟨u, ⟨?_, ?_⟩, rfl⟩
        · linarith [min_le_left u (1 - u)]
        · linarith [min_le_right u (1 - u)]
    have e : {s : Shields | Disjoint s.1.openTrace s.2.openTrace} =
        ⋂ n : ℕ, (fun s : Shields => (s.1,
          s.2.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)))) ⁻¹'
          {p : Curve × Curve | Disjoint p.1.openTrace p.2.trace} := by
      ext s
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      exact key s.1 s.2
    rw [e]
    refine MeasurableSet.iInter fun n => ?_
    have m2 : ∀ a b : ℝ, Measurable fun s : Shields => s.2.part a b := fun a b => by
      have g : Measurable fun s : Shields => ((s.2, a, b) : Curve × ℝ × ℝ) :=
        measurable_snd.prodMk measurable_const
      exact CurveMeas.measurable_part.comp g
    have m : Measurable fun s : Shields => ((s.1,
        s.2.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))) : Curve × Curve) :=
      measurable_fst.prodMk (m2 _ _)
    exact m N14_1.measurableSet_disjoint_openTrace
  exact ((measurableSet_halfChord'.preimage measurable_fst).inter
    ((measurableSet_halfChord'.preimage measurable_snd).inter
    ((N4_5I.measurableSet_simple.preimage measurable_fst).inter
    ((N4_5I.measurableSet_simple.preimage measurable_snd).inter h1))))

theorem measurableSet_usable : MeasurableSet {s : Shields | usable s} := by
  have hCAB : {s : Shields | halfChord s.1 ∧ halfChord s.2 ∧ s.1.Simple ∧ s.2.Simple ∧
    Disjoint s.1.openTrace s.2.openTrace} =
      {s : Shields | usable s} ∪ {s : Shields | usable (s.2, s.1)} := by
    apply Subset.antisymm
    · rintro ⟨L, R⟩ ⟨h1, h2, h3, h4, h5⟩
      exact usable_of_disjoint ⟨h1, h3⟩ ⟨h2, h4⟩ h5
    · rintro ⟨L, R⟩ (h | h)
      · obtain ⟨hL, hR, U, -, f, hf, hl, hr⟩ := usable_data (L := L) (R := R) h
        exact ⟨hL.chord, hR.chord, hL.simple, hR.simple, hl ▸ hr ▸ banks_disj hf⟩
      · obtain ⟨hR, hL, U, -, f, hf, hl, hr⟩ := usable_data (L := R) (R := L) h
        exact ⟨hL.chord, hR.chord, hL.simple, hR.simple, (hl ▸ hr ▸ banks_disj hf).symm⟩
  obtain ⟨u, hAu, hBu, hum⟩ := analytic_usable.measurablySeparable analytic_usable_swap
    (disjoint_left.2 fun s hs ht => not_both (L := s.1) (R := s.2) hs ht)
  have e : {s : Shields | usable s} = {s : Shields | halfChord s.1 ∧ halfChord s.2 ∧ s.1.Simple ∧ s.2.Simple ∧
    Disjoint s.1.openTrace s.2.openTrace} ∩ u := by
    rw [hCAB]
    apply Subset.antisymm
    · exact fun s hs => ⟨Or.inl hs, hAu hs⟩
    · rintro s ⟨h | h, hu⟩
      · exact h
      · exact absurd hu (disjoint_left.1 hBu h)
  rw [e]
  exact measurableSet_pairs.inter hum

end IGBlueprint.Lib.N11_4
