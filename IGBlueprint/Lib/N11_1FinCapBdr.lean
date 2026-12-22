import IGBlueprint.Lib.N11_1FinCapRls
import IGBlueprint.Lib.N11_1FinCapPol
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N11_1FinOneLau

/-! # Node 11.1, `CapDensity`: the two means in the common coordinate

The difference `df` of the two means in the common coordinate vanishes at the genuine boundary points
(`df_real`) and at the pole when it is genuine (`df_pole`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinGeo (pt_inj)
open IGBlueprint.Lib.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj
  core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj half_iff wall_iff wall_same rect_sub
  real_mem real_not pole_mem pole_not closed_cases)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The mean of the field in the common coordinate. -/
def mc (s : Twin) (k : ℝ) (t : Bool) (ζ : ℂ) : ℝ := (s.w t).mean k (s.f t ζ) - chi k * s.a t ζ

/-- The difference of the two means. -/
def df (s : Twin) (k : ℝ) (ζ : ℂ) : ℝ := mc s k true ζ - mc s k false ζ

theorem mc_harm (h : s.Ok k) (t : Bool) : HarmonicOnNhd (mc s k t) IGBlueprint.H := fun z hz =>
  (N4_1.harmonicAt_comp ((N4_1.mean_spec' k (s.w t)).1 _ (h.maps t hz))
    ((h.diff t).analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))).sub
    ((N4_1.harmonicOnNhd_lift QuantumZipper.isOpen_H (h.diff t) (h.lift t) z hz).const_smul (c := chi k))

theorem df_harm (h : s.Ok k) : HarmonicOnNhd (df s k) IGBlueprint.H := fun z hz =>
  (mc_harm h true z hz).sub (mc_harm h false z hz)

/-- The boundary points where a word has a mark. -/
theorem marks_fin (h : s.Ok k) (t : Bool) : {x ∈ s.G | s.b t x ∈ (s.w t).marks}.Finite :=
  Set.Finite.of_finite_image ((N4_1.marks_finite (s.w t)).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
    ((h.mono t).injOn.mono fun x hx => hx.1)

theorem mc_lim (h : s.Ok k) (t : Bool) {x : ℝ} (hx : x ∈ s.G) (hm : s.b t x ∉ (s.w t).marks) :
    Tendsto (mc s k t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 ((s.w t).heights k (s.b t x))) := by
  have h1 : Tendsto (s.f t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[QuantumZipper.H] ((s.b t x : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h.ext t x hx, by filter_upwards [self_mem_nhdsWithin] with z hz using h.maps t hz⟩
  have h2 := ((N4_1.mean_spec' k (s.w t)).2.2 _ hm).comp h1
  have h3 := h2.sub ((h.arg t x hx).const_mul (chi k))
  rw [mul_zero, sub_zero] at h3
  exact h3

theorem df_lim (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) (hm : ∀ t, s.b t x ∉ (s.w t).marks) :
    Tendsto (df s k) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  have h1 := (mc_lim h true hx (hm true)).sub (mc_lim h false hx (hm false))
  rwa [N11_1FinOne.heights_at h hx, sub_self] at h1

/-- The means are bounded where the arguments are. -/
theorem df_bdd (s : Twin) (k : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : ℂ, (∀ t, s.f t ζ ∈ IGBlueprint.H) → ∀ A : ℝ,
    (∀ t, |s.a t ζ| ≤ A) → |df s k ζ| ≤ M + 2 * (|chi k| * A) := by
  obtain ⟨M1, h1⟩ := (N4_1.mean_spec' k (s.w true)).2.1
  obtain ⟨M0, h0⟩ := (N4_1.mean_spec' k (s.w false)).2.1
  refine ⟨|M1| + |M0|, by positivity, fun ζ hf A hA => ?_⟩
  have e1 := (h1 _ (hf true)).trans (le_abs_self M1)
  have e0 := (h0 _ (hf false)).trans (le_abs_self M0)
  have e2 : ∀ t, |chi k * s.a t ζ| ≤ |chi k| * A := fun t => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA t) (abs_nonneg _)
  have a1 := e2 true
  have a0 := e2 false
  rw [df, mc, mc]
  rw [abs_le] at *
  constructor <;> linarith [e1.1, e1.2, e0.1, e0.2, a1.1, a1.2, a0.1, a0.2]

/-- **The difference vanishes at the genuine boundary points.** -/
theorem df_real (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) : Tendsto (df s k) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  -- no marks near the point, except perhaps the point
  have h1 : ∀ t, ∀ᶠ y in 𝓝 x, y ≠ x → s.b t y ∈ (s.w t).marks → y ∉ s.G := fun t => by
    have h2 : ({y ∈ s.G | s.b t y ∈ (s.w t).marks} \ {x})ᶜ ∈ 𝓝 x :=
      ((marks_fin h t).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h2 => h2.2 rfl
    filter_upwards [h2] with y hy h3 h4 h5 using hy ⟨⟨h5, h4⟩, h3⟩
  have h2 : ∀ t, ∀ᶠ ζ in 𝓝[IGBlueprint.H] (x : ℂ), |s.a t ζ| ≤ 1 := fun t => by
    have h3 := (h.arg t x hx).abs
    rw [abs_zero] at h3
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨r1, hr1, h3⟩ := Metric.eventually_nhds_iff.1
    ((h1 true).and ((h1 false).and (h.op.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ s.G)))
  obtain ⟨r2, hr2, h4⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((h2 true).and (h2 false)))
  obtain ⟨M, hM, hb⟩ := df_bdd s k
  refine vanish (r := min r1 r2) (B := M + 2 * (|chi k| * 1)) (lt_min hr1 hr2)
    (fun z hz => df_harm h z hz.2) (fun z hz => ?_) fun t ht htr => ?_
  · have h5 := h4 (lt_of_lt_of_le hz.1 (min_le_right _ _)) hz.2
    exact hb z (fun t => h.maps t hz.2) 1 fun t => by cases t <;> [exact h5.2; exact h5.1]
  · have h5 := h3 (y := t) (by rw [Real.dist_eq]; exact lt_of_lt_of_le htr (min_le_left _ _))
    refine df_lim h h5.2.2 fun b => ?_
    cases b with
    | false => exact fun h6 => h5.2.1 ht h6 h5.2.2
    | true => exact fun h6 => h5.1 ht h6 h5.2.2

theorem pt_far {l : Filter ℂ} (hl : Tendsto (fun z : ℂ => ‖z‖) l atTop) : Tendsto pt l (𝓝 pole) :=
  OnePoint.tendsto_coe_infty.comp (by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hl)

/-- **The difference vanishes at a genuine pole.** -/
theorem df_pole (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m) (hp : ∀ t, (C.A t).core (m pole) = pole)
    {l : Filter ℂ} (hl : l ≤ 𝓟 IGBlueprint.H) (hinf : Tendsto (fun z : ℂ => ‖z‖) l atTop) :
    Tendsto (df s k) l (𝓝 0) := by
  have hv := hC.2.2.2.1
  have hq : ∀ t, ContinuousOn ((C.A t).core ∘ m) (closure half) := fun t =>
    (core_cont (hv t)).comp hS.cont hS.bij'.mapsTo
  have hqp : ∀ t, Tendsto ((C.A t).core ∘ m) (𝓝[closure half] pole) (𝓝 pole) := fun t => by
    have h1 := (hq t pole pole_mem).tendsto
    rwa [comp_apply, hp t] at h1
  -- the line near the pole is genuine
  have hG : ∀ᶠ t in comap (fun x : ℝ => |x|) atTop, t ∈ s.G := by
    have h1 : Tendsto realPt (comap (fun x : ℝ => |x|) atTop) (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨N13_2Fin.tendsto_realPt_pole tendsto_comap, Eventually.of_forall real_mem⟩
    have h2 : (C.A false).wallᶜ ∈ 𝓝 pole := (N11_1FinSta.wall_closed (hv false)).isOpen_compl.mem_nhds
      fun h3 => (wall_ne (hv false) h3).2.1 rfl
    filter_upwards [((hqp false).comp h1).eventually h2] with t ht
    rcases hS.gen false (realPt t) ⟨real_mem t, real_not t⟩ ht with ⟨x, hx, e⟩ | ⟨e, -⟩
    · rwa [Complex.ofReal_injective (pt_inj e)]
    · exact absurd e (OnePoint.coe_ne_infty _)
  have hmk : ∀ b, ∀ᶠ t in comap (fun x : ℝ => |x|) atTop, t ∈ s.G → s.b b t ∉ (s.w b).marks := fun b => by
    obtain ⟨R, hR⟩ := (marks_fin h b).isBounded.exists_norm_le
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop R)] with t ht h1 h2
    exact absurd (hR t ⟨h1, h2⟩) (not_le.2 ht)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ t : ℝ, R < |t| → t ∈ s.G ∧ (∀ b, s.b b t ∉ (s.w b).marks) ∧ t ≠ 0 := by
    have h1 := hG.and ((hmk true).and ((hmk false).and
      (tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ)))))
    rw [eventually_comap] at h1
    obtain ⟨R, h2⟩ := eventually_atTop.1 h1
    refine ⟨R, fun t ht => ?_⟩
    obtain ⟨h3, h4, h5, h6⟩ := h2 _ ht.le t rfl
    refine ⟨h3, fun b => ?_, abs_pos.1 h6⟩
    cases b <;> [exact h5 h3; exact h4 h3]
  -- the maps fix the pole
  have hfi : ∀ t, Tendsto (fun z => ‖s.f t z‖) (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 IGBlueprint.H) atTop :=
    fun t => by
      have h1 : Tendsto pt (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 IGBlueprint.H) (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨pt_far (tendsto_comap.mono_left inf_le_left), by
          filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using
            subset_closure (half_iff.2 hz)⟩
      have h2 : Tendsto (fun z => pt (s.f t z)) (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 IGBlueprint.H) (𝓝 pole) := by
        refine ((hqp t).comp h1).congr' ?_
        filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using (hS.map t z hz).symm
      rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact h2
  have hbd : ∀ t, ∃ R' A : ℝ, ∀ z ∈ IGBlueprint.H, R' < ‖z‖ → |s.a t z| ≤ A := fun t =>
    arg_pole (h.diff t) (h.inj t) (h.maps t) (h.lift t) (hfi t) (R := R) fun x hx => by
      obtain ⟨h1, -, h3⟩ := hR x hx
      refine ⟨s.b t x, fun h4 => h3 ((h.mono t).injOn h1 h.zero (h4.trans (h.base t).symm)), h.ext t x h1⟩
  obtain ⟨R1, A1, h1⟩ := hbd true
  obtain ⟨R0, A0, h0⟩ := hbd false
  obtain ⟨M, hM, hb⟩ := df_bdd s k
  refine vanish_pole (R := max R (max R1 R0)) (B := M + 2 * (|chi k| * max A1 A0)) (df_harm h)
    (fun z hz hzR => hb z (fun t => h.maps t hz) _ fun t => ?_) (fun t ht => ?_) hl hinf
  · cases t with
    | false => exact (h0 z hz (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hzR)).trans (le_max_right _ _)
    | true => exact (h1 z hz (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hzR)).trans (le_max_left _ _)
  · obtain ⟨h2, h3, -⟩ := hR t ((le_max_left _ _).trans_lt ht)
    exact df_lim h h2 h3

end IGBlueprint.Lib.N11_1FinCap
