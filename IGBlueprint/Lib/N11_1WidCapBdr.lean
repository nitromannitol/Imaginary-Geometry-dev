import IGBlueprint.Lib.N11_1FinCapBdr
import IGBlueprint.Lib.N11_1WidCapRls
import IGBlueprint.Lib.N11_1WidCapRim
import IGBlueprint.Lib.N11_1WidArg
import IGBlueprint.Lib.N11_1WidGDefs

/-! # Node 11.1 for wider gates, `CapDensity`: the two means in the common coordinate

The difference `df` of the two means in the common coordinate vanishes at the genuine boundary points
(`df_real`) and at the pole when it is genuine (`df_pole`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinGeo (pt_inj)
open IGBlueprint.Lib.N11_1FinSta (half_iff real_mem real_not pole_mem pole_not closed_cases)
open IGBlueprint.Lib.Wid.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj wall_iff wall_same rect_sub)

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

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

end IGBlueprint.Lib.Wid.N11_1FinCap
