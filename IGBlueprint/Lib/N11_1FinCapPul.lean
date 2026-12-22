import IGBlueprint.Lib.N11_1FinCapTwn
import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N11_1FinFinD

/-! # Node 11.1, `CapDensity`: the two lifts of the arguments

The difference of the arguments of the two launches is, in the gates, the difference of the arguments of the
two gates (`cons`). Hence the rails have the same order in both experiments (`rails`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj
  core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj half_iff wall_iff wall_same rect_sub
  real_mem real_not pole_mem pole_not closed_cases)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The point of the half-plane over a point of the common side. -/
def iz (C : Comparison n) (s : Twin) (z : ℂ) : ℂ := invFunOn (Ph C s) IGBlueprint.H z

theorem iz_mem {z : ℂ} (hz : z ∈ Us C s) : iz C s z ∈ IGBlueprint.H := invFunOn_mem hz

theorem ph_iz {z : ℂ} (hz : z ∈ Us C s) : Ph C s (iz C s z) = z := invFunOn_eq hz

section Side

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)
include hC h hS

theorem iz_ph {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : iz C s (Ph C s ζ) = ζ :=
  ph_inj hC h hS (iz_mem (mem_image_of_mem _ hζ)) hζ (ph_iz (mem_image_of_mem _ hζ))

theorem iz_diff : DifferentiableOn ℂ (iz C s) (Us C s) :=
  inv_diff QuantumZipper.isOpen_H (ph_diff hC h hS) (ph_inj hC h hS)

theorem f_iz (t : Bool) {z : ℂ} (hz : z ∈ Us C s) : s.f t (iz C s z) = nc (C.A t).d z := by
  rw [← nc_ph hC h hS t (iz_mem hz), ph_iz hz]

/-- The common coordinate of a point is found from its image. -/
theorem pull (t : Bool) {α : Type*} {l : Filter α} {ζ : α → ℂ} (hζ : ∀ᶠ a in l, ζ a ∈ IGBlueprint.H) {y : Sph}
    (hy : y ∈ closure half) (hl : Tendsto (fun a => pt (s.f t (ζ a))) l (𝓝 ((C.A t).core (m y)))) :
    Tendsto (fun a => pt (ζ a)) l (𝓝 y) := by
  have hv := hC.2.2.2.1 t
  have hq : ContinuousOn ((C.A t).core ∘ m) (closure half) := (core_cont hv).comp hS.cont hS.bij'.mapsTo
  have hqi : InjOn ((C.A t).core ∘ m) (closure half) := (core_inj hv).comp hS.bij'.injOn hS.bij'.mapsTo
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have h1 : closure half ∈ (u.map fun a => pt (ζ a)) :=
    mem_map.2 ((hζ.filter_mono hu).mono fun a ha => subset_closure (half_iff.2 ha))
  obtain ⟨y', hy', hle⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds _ (le_principal_iff.2 h1)
  have h2 : Tendsto (fun a => pt (ζ a)) u (𝓝[closure half] y') := tendsto_inf.2 ⟨hle, le_principal_iff.2 h1⟩
  have h3 := (hq y' hy').tendsto.comp h2
  have h4 : Tendsto (((C.A t).core ∘ m) ∘ fun a => pt (ζ a)) u (𝓝 ((C.A t).core (m y))) := by
    refine (hl.mono_left hu).congr' ?_
    filter_upwards [hζ.filter_mono hu] with a ha using hS.map t _ ha
  have h5 : y' = y := hqi hy' hy (tendsto_nhds_unique h3 h4)
  rw [← h5]
  exact hle

/-- Points of the left parts of the rails are genuine boundary points of the common side. -/
theorem left_rail (i : Fin n) {p : ℂ} (hp : p.re ∈ J) (h0 : p.re < 0) (hr : p.im = 0 ∨ p.im = 1) :
    ∃ x ∈ s.G, ∀ t, (C.A t).gate i p = realPt (s.b t x) ∧
      Tendsto (fun w => iz C s (gf (C.A false) i w)) (𝓝[box J 0 1] p) (𝓝[IGBlueprint.H] (x : ℂ)) := by
  have hv := hC.2.2.2.1
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have hpr : p ∈ withRails := withRails_eq ▸ hpt
  have hnw : ∀ t, (C.A t).gate i p ∉ (C.A t).wall := fun t h2 => by
    obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 h2
    by_cases hij : j = i
    · subst hij
      rw [gate_inj (hv t) j hw.1 hpr e] at hw
      exact h0.ne hw.2
    · exact disjoint_left.1 ((hv t).2.2.2.1 j i hij) (mem_image_of_mem _ hw.1) (e ▸ mem_image_of_mem _ hpr)
  have hnh : ∀ t, (C.A t).gate i p ∉ half := fun t h1 => by
    obtain ⟨sd, x, -, hx, -⟩ := gate_rail (hv t) i hp hr
    exact real_not x (hx ▸ h1)
  -- one point of the common coordinate for both
  have hsame : ∀ t, N11_1FinFin.Same (C.A false) (C.A t) := fun t => by
    cases t with
    | false => exact ⟨eqOn_refl _ _, fun _ => eqOn_refl _ _⟩
    | true => exact ⟨hC.2.2.1.1, hC.2.2.2.2.1⟩
  obtain ⟨q, hq, e⟩ := left_mem (hv false) i hpr h0.le
  obtain ⟨y, hy, rfl⟩ := hS.bij'.surjOn hq
  have he : ∀ t, (C.A t).core (m y) = (C.A t).gate i p := fun t =>
    N11_1FinFin.same_gate (hv false) (hv t) (hsame t) i hpr h0.le hq e
  have hyh : y ∉ half := fun h1 => hnh false (he false ▸ (core_half (hv false) (hS.bij.mapsTo h1)).1)
  rcases hS.gen false y ⟨hy, hyh⟩ (he false ▸ hnw false) with ⟨x, hx, rfl⟩ | ⟨rfl, h1⟩
  · refine ⟨x, hx, fun t => ⟨by rw [← he t, ← hS.wall t x hx], ?_⟩⟩
    have hl : box J 0 1 ∩ {w | w.re < 0} ∈ 𝓝[box J 0 1] p :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds h0))
    have h2 : ∀ᶠ w in 𝓝[box J 0 1] p, iz C s (gf (C.A false) i w) ∈ IGBlueprint.H := by
      filter_upwards [hl] with w hw using iz_mem ((gf_us hC h hS i hw.1).2 hw.2)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h2⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
    refine pull hC h hS false h2 hy ?_
    show Tendsto _ _ (𝓝 ((C.A false).core (m (realPt x))))
    rw [he false]
    have h3 : Tendsto ((C.A false).gate i) (𝓝[box J 0 1] p) (𝓝 ((C.A false).gate i p)) :=
      (gate_cont (hv false) i p hpr).mono_left (nhdsWithin_mono _ (withRails_eq ▸ box_tall))
    refine h3.congr' ?_
    filter_upwards [hl] with w hw
    rw [f_iz hC h hS false ((gf_us hC h hS i hw.1).2 hw.2), nc_gf (hv false) i hw.1,
      gate_pt (hv false) i (box_tall hw.1)]
  · exact absurd ((he false).symm.trans (h1 false)) (gate_ne (hv false) i hpr).2.1

/-- **The two differences of arguments agree.** -/
theorem cons (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 1) (h0 : w.re < 0) :
    s.a true (iz C s (gf (C.A false) i w)) - s.a false (iz C s (gf (C.A false) i w)) =
      lf (C.A true) i w - lf (C.A false) i w := by
  have hv := hC.2.2.2.1
  set Λ : Set ℂ := box (Ioo (-4) 0) 0 1 with hΛ
  have hΛJ : Λ ⊆ box J 0 1 := box_mono (Ioo_subset_Ioo le_rfl (by norm_num)) 0 1
  have hU : ∀ w ∈ Λ, gf (C.A false) i w ∈ Us C s := fun w hw => (gf_us hC h hS i (hΛJ hw)).2 hw.1.2
  have hgc : ContinuousOn (gf (C.A false) i) Λ := (gf_diff (hv false) i).continuousOn.mono hΛJ
  have hic : ContinuousOn (fun w => iz C s (gf (C.A false) i w)) Λ :=
    (iz_diff hC h hS).continuousOn.comp hgc hU
  have hac : ∀ t, ContinuousOn (fun w => s.a t (iz C s (gf (C.A false) i w))) Λ := fun t =>
    (h.lift t).1.comp hic fun w hw => iz_mem (hU w hw)
  have hlc : ∀ t, ContinuousOn (lf (C.A t) i) Λ := fun t => (lf_spec (hv t) i).cont.mono hΛJ
  set E : ℂ → ℝ := fun w => (s.a true (iz C s (gf (C.A false) i w)) - s.a false (iz C s (gf (C.A false) i w))) -
    (lf (C.A true) i w - lf (C.A false) i w) with hE
  have hint : ∀ w ∈ Λ, ∃ n : ℤ, E w = n * (2 * Real.pi) := fun w hw => by
    have hz := hU w hw
    have hζ := iz_mem hz
    have hO := (isOpen_box isOpen_J 0 1).mem_nhds (hΛJ hw)
    have key : ∀ t, IsArg (s.a t (iz C s (gf (C.A false) i w)) + -lf (C.A t) i w)
        (deriv (Ph C s) (iz C s (gf (C.A false) i w)) * (deriv (gf (C.A false) i) w)⁻¹) := fun t => by
      have hdm : gf (C.A false) i w ∈ dm (C.A t).d := gf_same hC t i (hΛJ hw) ▸ gf_mem (hv t) i (hΛJ hw)
      have hnd : DifferentiableAt ℂ (nc (C.A t).d) (gf (C.A false) i w) :=
        (nc_cht (hv t).1).diff.differentiableAt ((dm_open (hv t).1).mem_nhds hdm)
      have h1 : IsArg (s.a t (iz C s (gf (C.A false) i w))) (deriv (s.f t) (iz C s (gf (C.A false) i w))) :=
        (h.lift t).2 _ hζ
      have e1 : deriv (s.f t) (iz C s (gf (C.A false) i w)) = deriv (nc (C.A t).d) (gf (C.A false) i w) *
          deriv (Ph C s) (iz C s (gf (C.A false) i w)) := by
        have h2 : s.f t =ᶠ[𝓝 (iz C s (gf (C.A false) i w))] nc (C.A t).d ∘ Ph C s := by
          filter_upwards [QuantumZipper.isOpen_H.mem_nhds hζ] with v hv using (nc_ph hC h hS t hv).symm
        rw [h2.deriv_eq, deriv_comp _ (by rwa [ph_iz hz])
          ((ph_diff hC h hS).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζ)), ph_iz hz]
      have h3 : IsArg (lf (C.A t) i w) (deriv (gp (C.A t) i) w) := (lf_spec (hv t) i).arg w (hΛJ hw)
      have e2 : deriv (gp (C.A t) i) w = deriv (nc (C.A t).d) (gf (C.A false) i w) *
          deriv (gf (C.A false) i) w := by
        have h2 : gp (C.A t) i =ᶠ[𝓝 w] nc (C.A t).d ∘ gf (C.A false) i := by
          filter_upwards [hO] with v hv'
          rw [comp_apply, ← gf_same hC t i hv', nc_gf (hv t) i hv']
        rw [h2.deriv_eq, deriv_comp _ hnd ((gf_diff (hv false) i).differentiableAt hO)]
      have h4 := h1.mul h3.inv
      have hne : deriv (nc (C.A t).d) (gf (C.A false) i w) ≠ 0 := fun h5 => h1.1 (by rw [e1, h5, zero_mul])
      rw [e1, e2, mul_inv] at h4
      convert h4 using 1
      field_simp
    obtain ⟨j, hj⟩ := (key true).int (key false)
    exact ⟨j, by rw [← hj, hE]; ring⟩
  have hconst : ∀ x ∈ Λ, ∀ y ∈ Λ, E x = E y := fun x hx y hy =>
    int_const (convex_box (convex_Ioo _ _) 0 1).isPreconnected
      (((hac true).sub (hac false)).sub ((hlc true).sub (hlc false))) hint hx hy
  -- the limit at the lower rail
  have h2J : (-2 : ℝ) ∈ J := by rw [mem_J]; norm_num
  obtain ⟨x, hx, hl⟩ := left_rail hC h hS i (p := ((-2 : ℝ) : ℂ)) (by simpa using h2J) (by simp) (Or.inl (by simp))
  have hla : ∀ t, Tendsto (fun w => s.a t (iz C s (gf (C.A false) i w))) (𝓝[box J 0 1] ((-2 : ℝ) : ℂ)) (𝓝 0) :=
    fun t => (h.arg t x hx).comp (hl t).2
  have hll := fun t => (lf_spec (hv t) i).rail (-2) h2J
  have hlim : Tendsto E (𝓝[box J 0 1] ((-2 : ℝ) : ℂ)) (𝓝 0) := by
    simpa using ((hla true).sub (hla false)).sub ((hll true).sub (hll false))
  have hwΛ : w ∈ Λ := ⟨⟨hw.1.1, h0⟩, hw.2⟩
  have hc : E w = 0 := by
    have := rail_ne isOpen_J h2J
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    have h2 : {v : ℂ | v.re < 0} ∈ 𝓝 ((-2 : ℝ) : ℂ) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with v hv1 hv2
    exact hconst w hwΛ v ⟨⟨hv1.1.1, hv2⟩, hv1.2⟩
  exact sub_eq_zero.1 hc

end Side

end IGBlueprint.Lib.N11_1FinCap
