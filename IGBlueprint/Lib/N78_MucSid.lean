import IGBlueprint.Lib.N78_MucUnf
import IGBlueprint.Lib.N78_MhgCht
import IGBlueprint.Lib.N78_MhdDef

/-!
# Node 78.1: the side chart on codes

`onto_iff`: a univalent code maps `H` onto a component of `{g > 0}` when it is proper there. `Sc`: the clauses of `SideChart` on codes; `sc_iff`,
`sc_meas`. The last clause is taken in the uniform form, which follows from the boundary lemma.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (H)
open QuantumZipper.K3 (IsConformalOnto)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N78_Mhg (gp gp_pos gp_cont gp_meas tr_pos trd_meas)
open IGBlueprint.E3 (SideChart)
open Function (invFunOn invFunOn_mem invFunOn_eq)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Positive off a compact set of the half plane; these sets exhaust it. -/
def far (k : ℕ) (z : HO) : ℝ := max (‖z.1‖ - k) (1 / ((k : ℝ) + 1) - z.1.im)

theorem far_cont (k : ℕ) : Continuous (far k) := by unfold far; fun_prop

/-- The compact set. -/
def Kk (k : ℕ) : Set ℂ := closedBall 0 k ∩ {z | 1 / ((k : ℝ) + 1) ≤ z.im}

theorem kk_compact (k : ℕ) : IsCompact (Kk k) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem kk_sub (k : ℕ) : Kk k ⊆ H := fun z hz => (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity).trans_le hz.2

theorem far_iff {k : ℕ} {z : HO} : far k z ≤ 0 ↔ z.1 ∈ Kk k := by
  unfold far Kk
  rw [max_le_iff, sub_nonpos, sub_nonpos, mem_inter_iff, mem_closedBall, dist_zero_right]; rfl

theorem far_ex {C : Set ℂ} (hC : IsCompact C) (hs : C ⊆ H) : ∃ k, C ⊆ Kk k := by
  obtain ⟨k, hk⟩ := hC.elim_directed_cover (fun k : ℕ => {z : ℂ | ‖z‖ < k ∧ 1 / ((k : ℝ) + 1) < z.im})
    (fun k => (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im))
    (fun z hz => by
      obtain ⟨a, ha⟩ := exists_nat_gt ‖z‖
      obtain ⟨b, hb⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z.im from hs hz)
      refine mem_iUnion.2 ⟨max a b, ha.trans_le (by exact_mod_cast le_max_left a b), lt_of_le_of_lt ?_ hb⟩
      have : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    (directed_of_isDirected_le fun a b hab z hz => ⟨hz.1.trans_le (by exact_mod_cast hab), lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                                    linarith)) hz.2⟩)
  exact ⟨k, fun z hz => ⟨by rw [mem_closedBall, dist_zero_right]; exact (hk hz).1.le, (hk hz).2.le⟩⟩

/-- **A univalent code is onto a component when it is proper.** -/
theorem onto_iff {g : ℂ → ℝ} (hg : Continuous g) {Φ : Cf} (hd : DifferentiableOn ℂ (fx Φ) H) (hi : InjOn (fx Φ) H) (w₀ : ℂ) :
    fx Φ '' H = connectedComponentIn {z | 0 < g z} w₀ ↔ (∃ u, Φ u = w₀) ∧ (∀ z, 0 < g (Φ z)) ∧
      ∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < far k z → min (g (Φ z)) (1 / (1 + ‖Φ z‖)) - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have ho : IsOpen {z | 0 < g z} := isOpen_lt continuous_const hg
  have hc : IsConformalOnto (fx Φ) H (fx Φ '' H) :=
    ⟨H_isOpen, hd, hi, rfl, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn H_isOpen hd hi hz⟩
  have hVo : IsOpen (fx Φ '' H) := QuantumZipper.K3.IsConformalOnto.isOpen_target hc
  have hm : Continuous fun w : ℂ => min (g w) (1 / (1 + ‖w‖)) :=
    hg.min (continuous_const.div (by fun_prop) fun w => by positivity)
  have hmem : ∀ z : HO, Φ z ∈ fx Φ '' H := fun z => ⟨z.1, z.2, fx_eq Φ z⟩
  constructor
  · intro he
    have hsub : ∀ z, Φ z ∈ connectedComponentIn {z | 0 < g z} w₀ := fun z => he ▸ hmem z
    refine ⟨?_, fun z => (connectedComponentIn_subset {z | 0 < g z} w₀ (hsub z) : Φ z ∈ {z | 0 < g z}), fun n => ?_⟩
    · have h1 : w₀ ∈ {z | 0 < g z} := by
        by_contra hn
        have := hsub ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
        rw [connectedComponentIn_eq_empty hn] at this
        exact this
      have h2 := mem_connectedComponentIn h1
      rw [← he] at h2
      obtain ⟨u, hu, e⟩ := h2
      exact ⟨⟨u, hu⟩, by rw [← fx_eq]; exact e⟩
    · set U := connectedComponentIn {z | 0 < g z} w₀ with hU
      set K : Set ℂ := {w | 1 / ((n : ℝ) + 1) ≤ min (g w) (1 / (1 + ‖w‖))} with hK
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hKc : IsCompact K := by
        refine (isCompact_closedBall (0 : ℂ) n).of_isClosed_subset (isClosed_le continuous_const hm) fun w hw => ?_
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / (1 + ‖w‖) := (le_min_iff.1 hw).2
        rw [one_div_le_one_div (by positivity) (by positivity)] at h1
        rw [mem_closedBall, dist_zero_right]; linarith
      have hKo : K ⊆ {z | 0 < g z} := fun w hw => hn.trans_le (le_min_iff.1 hw).1
      have hcl : U ∩ K = closure U ∩ K := by
        refine subset_antisymm (inter_subset_inter_left _ subset_closure) fun x hx => ⟨?_, hx.2⟩
        obtain ⟨u, hu⟩ : U.Nonempty := ⟨_, hsub ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩⟩
        have h1 : IsPreconnected (insert x U) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hx.1 subset_closure)
        have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem x hu) (insert_subset (hKo hx.2) (connectedComponentIn_subset _ _))
        rw [hU, connectedComponentIn_eq hu]
        exact h2 (mem_insert _ _)
      have hUK : IsCompact (U ∩ K) := hcl ▸ hKc.inter_left isClosed_closure
      have hinv : ∀ w ∈ U, ∃ z ∈ H, fx Φ z = w := fun w hw => by rw [← he] at hw; exact hw
      have hΨ : ContinuousOn (invFunOn (fx Φ) H) U := he ▸ (QuantumZipper.K3.isConformalOnto_symm hc).diffOn.continuousOn
      obtain ⟨k, hk⟩ := far_ex (hUK.image_of_continuousOn (hΨ.mono inter_subset_left)) (by
        rintro _ ⟨w, hw, rfl⟩; exact invFunOn_mem (hinv w hw.1))
      refine ⟨k, fun z hz => ?_⟩
      by_contra hcon
      have h3 : Φ z ∈ U ∩ K := ⟨hsub z, by
        show 1 / ((n : ℝ) + 1) ≤ min (g (Φ z)) (1 / (1 + ‖Φ z‖))
        linarith⟩
      have h4 : invFunOn (fx Φ) H (Φ z) = z.1 := hi (invFunOn_mem (hinv _ h3.1)) z.2 ((invFunOn_eq (hinv _ h3.1)).trans (fx_eq Φ z).symm)
      have h5 := hk ⟨_, h3, h4⟩
      exact absurd (far_iff.2 h5) (not_le.2 hz)
  · rintro ⟨⟨u, hu⟩, hpos, hpr⟩
    have hin : fx Φ '' H ⊆ {z | 0 < g z} := by
      rintro _ ⟨z, hz, rfl⟩
      rw [fx_mem Φ hz]; exact hpos _
    have hcon : IsPreconnected (fx Φ '' H) := ((convex_halfSpace_im_gt 0).isPreconnected).image _ hd.continuousOn
    refine subset_antisymm (hcon.subset_connectedComponentIn (hu ▸ hmem u) hin) ?_
    have hw : w₀ ∈ {z | 0 < g z} := hin (hu ▸ hmem u)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo ⟨w₀, mem_connectedComponentIn hw, hu ▸ hmem u⟩ ?_
    rintro x ⟨hx, hx'⟩
    have hx0 : 0 < g x := (connectedComponentIn_subset {z | 0 < g z} w₀ hx' : x ∈ {z | 0 < g z})
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (g x) (1 / (1 + ‖x‖)) from lt_min hx0 (by positivity))
    obtain ⟨k, hk⟩ := hpr n
    have hC : IsClosed (fx Φ '' Kk k) := ((kk_compact k).image_of_continuousOn ((fx_cont Φ).mono (kk_sub k))).isClosed
    refine image_mono (kk_sub k) (hC.closure_subset ?_)
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    have h1 : t ∩ {w | 1 / ((n : ℝ) + 1) < min (g w) (1 / (1 + ‖w‖))} ∈ 𝓝 x :=
      inter_mem ht ((isOpen_lt continuous_const hm).mem_nhds hn)
    obtain ⟨_, ⟨h2, h3⟩, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hx _ h1
    refine ⟨_, h2, z, ?_, rfl⟩
    have h4 : 1 / ((n : ℝ) + 1) < min (g (fx Φ z)) (1 / (1 + ‖fx Φ z‖)) := h3
    rw [fx_mem Φ hz] at h4
    by_contra h5
    have := hk ⟨z, hz⟩ (not_le.1 fun h => h5 (far_iff.1 h))
    linarith

/-- Infinity goes to infinity. -/
theorem inf_iff {Φ : Cf} : Tendsto (fx Φ) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ) ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < ‖z.1‖ - k → (n : ℝ) - ‖Φ z‖ ≤ 0 := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  constructor
  · intro h n
    have h1 := eventually_inf_principal.1 (h.eventually_ge_atTop (n : ℝ))
    obtain ⟨r, hr⟩ := eventually_atTop.1 (eventually_comap.1 h1)
    obtain ⟨k, hk⟩ := exists_nat_gt r
    refine ⟨k, fun z hz => ?_⟩
    have := hr ‖z.1‖ (by linarith) z.1 rfl z.2
    change (n : ℝ) ≤ ‖fx Φ z.1‖ at this
    rw [fx_eq] at this; linarith
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨k, hk⟩ := h n
    refine eventually_inf_principal.2 (eventually_comap.2 (eventually_atTop.2 ⟨k + 1, fun r hr z hz hzH => ?_⟩))
    have := hk ⟨z, hzH⟩ (by show 0 < ‖z‖ - k; rw [hz]; linarith)
    show b ≤ ‖fx Φ z‖
    rw [fx_mem Φ hzH]; linarith

theorem lim_iff {Φ : Cf} {ξ : ℝ} {p : ℂ} : Tendsto (fx Φ) (𝓝[H] (ξ : ℂ)) (𝓝 p) ↔
    ∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < 1 / ((k : ℝ) + 1) - dist z.1 (ξ : ℂ) → dist (Φ z) p - 1 / ((n : ℝ) + 1) ≤ 0 := by
  constructor
  · intro h n
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 h) (1 / ((n : ℝ) + 1)) (by positivity))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun z hz => ?_⟩
    have := h1 ⟨mem_ball.2 (by linarith), z.2⟩
    simp only [mem_ofPred_eq, fx_eq] at this
    linarith
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (ξ : ℂ) (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)), self_mem_nhdsWithin] with z h1 h2
    have := hk ⟨z, h2⟩ (by have := mem_ball.1 h1; show 0 < _ - dist z _; linarith)
    rw [fx_mem Φ h2]; linarith

end IGBlueprint.Lib.N78_Muc
