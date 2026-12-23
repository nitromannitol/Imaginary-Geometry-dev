import IGBlueprint.Lib.N46_3FinGdXSee
import IGBlueprint.Lib.N46_3FinGdXCrx

/-!
# Node 46.3, `GoodStep`: one visit after a change of the field

`seen_ae`: 46.1 at all labels and all sheets. `same_ae`: the arms do not see a test function off the arms. `move_ae`: a visit to `z i` stays, with the
same domain and the same time, and its lift moves with the section, if the test function is in the domain of zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin
open IGBlueprint.Lib.N29_12Fin (flowing_of)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i : ℕ} {u : ℂ}

theorem arm0_ae (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ) : ∀ᵐ g ∂wpField p.r,
    Continuous (regularStart p g.rep u v).u ∧ ∀ t ≤ 0, (regularStart p g.rep u v).u t = u := by
  obtain ⟨F, hG, φ, -, h1⟩ := ae_graph p hp hq u v
  filter_upwards [h1] with g ⟨_, g2⟩
  have h2 := (g2 0).1
  have h0 : deck (0 : ℤ) u = u := by simp [deck]
  rw [h0] at h2
  rw [start_rep (N21_2.seed_r_pos hp)]
  exact ⟨h2.1.1, h2.1.2.1⟩

/-- The sheets of the labels. -/
def lab (z : ℕ → ℂ) (i : ℕ) (m : ℤ) : ℂ := deck m (Complex.log (z i))

theorem lab_exp (hz : z i ≠ 0) (m : ℤ) : Complex.exp (lab z i m) = z i := by unfold lab; rw [deck_exp, Complex.exp_log hz]

theorem act_trace {g : WPField p.r} (h : Geo K p z g) (ha : g ∈ act K p z i) : pt (z i) ∈ (highProjection K p g.rep).trace := by
  have e : (lin (highStrip K p g.rep)).X ((strp K p g).phys (tm K p z i g)) = z i := hit ha
  show pt (z i) ∈ (Curve.ofFun (fx (highStrip K p g.rep))).trace
  rw [N5_2.trace_ofFun (fx_cont h.ends), ← e, ← fx_kc h.ends]
  exact ⟨_, Ioo_subset_Icc_self (kc_mem _), rfl⟩

/-- **46.1 at the labels.** -/
theorem seen_ae (H : Open46_1) (hK : 8 ≤ K) (hp : p.sector K) (hz : Labels z) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) :
    ∀ᵐ g ∂wpField p.r, ∀ i, (g ∈ act K p z i → ∃ m, stripInside p (lab z i m) g.rep) ∧
      ∀ m, stripInside p (lab z i m) g.rep → Seen K p z i g (lab z i m) := by
  obtain ⟨-, -, h⟩ := H K p hK hp
  have hq := sector_q_lt hp
  have a1 := ae_all_iff.2 fun i => (h (z i) (hz.2 i)).2
  have a2 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => ((h (z i) (hz.2 i)).1 (lab z i m) (lab_exp (hz.2 i) m)).2.2
  have a3 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => arm0_ae hp.2.2.1 hq (lab z i m) (period p.q / 4)
  have a4 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => arm0_ae hp.2.2.1 hq (lab z i m) (3 * period p.q / 4)
  filter_upwards [hg, a1, a2, a3, a4] with g g0 g1 g2 g3 g4 i
  refine ⟨fun ha => ?_, fun m hm => seen_of g0 (lab_exp (hz.2 i) m) (g2 i m hm) (g3 i m).1 (g4 i m).1 (g3 i m).2 (g4 i m).2⟩
  obtain ⟨m, hm, -⟩ := g1 i (act_trace g0 ha)
  exact ⟨m, hm⟩

theorem rds_of (H : Open46_1) (hK : 8 ≤ K) (hp : p.sector K) : Rds p := fun u =>
  (((H K p hK hp).2.2 (Complex.exp u) (Complex.exp_ne_zero _)).1 u rfl).1

/-- **The arms do not see a test function off the arms.** -/
theorem same_ae (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ) (ψ : PlaneTest) : ∀ᵐ g ∂wpField p.r, ∀ k : ℤ,
    (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * p.r) → Disjoint (range (regularStart p g.rep u v).pos) (tsupport ψ) →
      (regularStart p g.rep u v).same (regularStart p (add ψ g).rep (deck k u) v) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨F, hG, φ, hv, h1⟩ := ae_graph p hp hq u v
  have hU : ∀ N : Window, N ≤ ⊤ := fun N => le_top
  filter_upwards [h1, ae_add hr ψ h1] with g ⟨g1, g2⟩ ⟨g3, g4⟩ k hk hd
  have h0 : deck (0 : ℤ) u = u := by simp [deck]
  have hac := (g2 0).1
  rw [h0] at hac
  rw [start_rep hr] at hd ⊢
  rw [start_rep hr]
  have hs : g.rep + regular ⊤ ψ = shift (add ψ g).rep ((-k : ℤ) * p.r) := by
    rw [hk, N25_2Pin.shift_shift]
    conv_lhs => rw [← N25_2Pin.shift_zero (g.rep + regular ⊤ ψ)]
    congr 1; push_cast; ring
  have hgh := gh_shift g3 (-k)
  rw [← hs] at hgh
  have hoff : Off (tsupport ψ) g.rep (g.rep + regular ⊤ ψ) := fun N hN hdN => by
    refine N25_2.fld_ext fun ξ => ?_
    rw [N25_2.restrictField_eq hN, N25_2.restrictField_eq hN, InteractingSLE.GFF.restrictDist_apply,
      InteractingSLE.GFF.restrictDist_apply]
    show g.rep _ + regular ⊤ ψ _ = g.rep _
    rw [add_eq_left, N25_2.regular_apply (ψ.continuous.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change ψ z * _ = 0
    by_cases hz : z ∈ tsupport ψ
    · have : z ∉ points N := fun h => Set.disjoint_left.1 hdN h hz
      rw [show _ = ξ z from congrFun (InteractingSLE.GFF.coe_testIncl hN ξ) z,
        image_eq_zero_of_notMem_tsupport fun h => this (ξ.tsupport_subset h), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hc1 := cont_move hv (isClosed_tsupport ψ) hoff g1 hgh rfl hac (beg_of_cont hv g1 rfl trivial hac) hd
  have hc2 := cont_deck (flowing_of hp hq) hc1 k
  rw [← hk] at hc2
  have h2 := (g4 k).2 _ hc2
  unfold OffRay.same at h2 ⊢
  rw [front_translated] at h2; exact h2.symm

theorem pas_off {g : WPField p.r} (h : Geo K p z g) (i : ℕ) : Disjoint (pas K p z i g) (points (dom K p z i g)) := by
  have e : points (dom K p z i g) = (strp K p g).regionAt (tm K p z i g) := N45_1Fin.points_region h.valid _
  rw [e]
  exact Set.disjoint_left.2 fun x hx hx' => connectedComponentIn_subset _ _ hx' hx

/-- The time of a visit is read from the domain. -/
theorem tm_dom {g g' : WPField p.r} (h : Geo K p z g) (h' : Geo K p z g') (e : dom K p z i g' = dom K p z i g) : tm K p z i g' = tm K p z i g := by
  have key : ∀ {g : WPField p.r}, Geo K p z g → tm K p z i g = Classical.epsilon fun s => ∃ F, normalizedDisk (dom K p z i g) s F := fun h =>
    (time_phys h.clk _).symm
  rw [key h, key h', e]

/-- **One visit after the change.** -/
theorem move_ae (H : Open46_1) (hK : 8 ≤ K) (hp : p.sector K) (hz : Labels z) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, ∀ k : ℤ, (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * p.r) → ∀ i, g ∈ act K p z i →
      tsupport ψ ⊆ points (dom K p z i g) → ∃ m, Seen K p z i g (lab z i m) ∧ Seen K p z i (add ψ g) (deck k (lab z i m)) ∧
        dom K p z i (add ψ g) = dom K p z i g ∧ tm K p z i (add ψ g) = tm K p z i g := by
  have hG := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hG
  have hS := seen_ae H hK hp hz hg
  have a1 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => same_ae hG hq (lab z i m) (period p.q / 4) ψ
  have a2 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => same_ae hG hq (lab z i m) (3 * period p.q / 4) ψ
  have a3 := ae_all_iff.2 fun i => ae_all_iff.2 fun m => inside_stay hG hq (rds_of H hK hp) (lab z i m) ψ
  filter_upwards [hS, ae_add hr ψ hS, hg, ae_add hr ψ hg, a1, a2, a3] with g s1 s2 g1 g2 b1 b2 b3 k hk i ha hψ
  obtain ⟨m, hm⟩ := (s1 i).1 ha
  have S := (s1 i).2 m hm
  have hd : Disjoint (closure (range (regularArms p g.rep (lab z i m)).1.pos ∪ range (regularArms p g.rep (lab z i m)).2.pos)) (tsupport ψ) :=
    ((((pas_off g1 i).mono_left (union_subset S.sub1 S.sub2)).closure_left (dom K p z i g).isOpen)).mono_right hψ
  have hd' := hd.mono_left subset_closure
  have hin := b3 i m k hk hm hd
  have e : deck k (lab z i m) = lab z i (k + m) := by unfold lab; rw [deck_add']
  rw [e] at hin
  have S' := (s2 i).2 _ hin
  rw [← e] at S'
  have p1 := phy_same S.one S'.one (b1 i m k hk (hd'.mono_left subset_union_left))
  have p2 := phy_same S.two S'.two (b2 i m k hk (hd'.mono_left subset_union_right))
  have hL := S'.loop
  rw [← p1, ← p2] at hL
  have hD : dom K p z i (add ψ g) = dom K p z i g :=
    TopologicalSpace.Opens.ext (OnePoint.coe_injective.image_injective (loop_inj hL S.loop))
  exact ⟨m, S, S', hD, tm_dom g1 g2 hD⟩

end IGBlueprint.Lib.N46_3Fin
