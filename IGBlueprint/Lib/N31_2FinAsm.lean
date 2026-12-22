import IGBlueprint.Lib.Stm30_5
import IGBlueprint.Lib.Stm31_2
import IGBlueprint.Lib.N31_2FinDefs
import IGBlueprint.Lib.N31_1FinN5Loc
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-!
# Node 31.2: the assembly from the steps

`n31_2_of_steps`: the frozen statement of 31.2 from the four steps of `N31_2FinDefs`, the first conclusion of 31.1 and the
frozen 30.5. The nodes 27.5 and 28.2 enter through the plane graph (28.3), 23.1 through `ae_ray`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (posAt Walks)

/-- The frozen statement of node 30.5. -/
def Frozen30_5 : Prop := IGBlueprint.Lib.Stm.n30_5

/-- An ordinary ray does not retrace its past. -/
theorem fwd_of_nice {e : PlaneRay} (h : Nice e) (z : ℂ) : Fwd (pos e z) := by
  intro a b hab hsub
  refine ((h.ord b).1 a b hab le_rfl).1 fun w hw => ?_
  obtain ⟨u, hu, huw⟩ := hw
  have hcont : ContinuousOn e.η (Icc a b) := h.cont.continuousOn
  have e1 : e.portion a b = Curve.ofRaw (N27_3Fin.arcRaw e.η a b hab.le hcont) :=
    N1_2.ofFun_eq_ofRaw fun _ => rfl
  have h5 : pt w ∈ (e.portion a b).trace := ⟨u, hu, huw⟩
  rw [e1, N15_3G1Cut.trace_ofRaw] at h5
  obtain ⟨x, hx⟩ := h5
  have h6 : e.η (a + (b - a) * x) = w := OnePoint.coe_injective hx
  have h7 := N27_3Fin.affine_mem' hab x
  obtain ⟨q, hq, hqe⟩ := hsub ⟨_, h7, rfl⟩
  refine mem_insert_of_mem _ ⟨q, hq, ?_⟩
  rw [← h6]
  exact add_right_cancel (show e.η q + z = _ + z from hqe)

theorem zero_mem_dy : (0 : ℂ) ∈ dy := ⟨trivial, 0, 0, 0, by simp⟩

theorem countable_dy : dy.Countable := by
  have : dy ⊆ range fun p : ℕ × ℤ × ℤ => ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1 := by
    rintro z ⟨-, j, a, b, h⟩; exact ⟨(j, a, b), h.symm⟩
  exact (countable_range _).mono this

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem ae_fit (h1 : NetStep) (h2 : RecruitStep) (h31 : PlaneNets31_1) (hk : flowing k) (hF : PlaneVersion (sd k) F) :
    ∀ᵐ g ∂plaw (sd k), Fit fun w => ln F 0 w g := by
  have h3 : ∀ᵐ g ∂plaw (sd k), ∀ w ∈ dy, Nice (ray F 0 w g) :=
    (ae_ball_iff countable_dy).2 fun w _ => ae_ray hk hF 0 w
  filter_upwards [h1 h31 hk hF, h2 hk hF, h3] with g a1 a2 a3
  exact ⟨fun w hw => (a3 w hw).ridge w, fwd_of_nice (a3 0 zero_mem_dy) 0, a1, a2⟩

/-- Every compact set is covered by finitely many discs of a countable family, far from the boundary. -/
theorem exists_disc {U : Window} {p : ℂ} (hp : p ∈ points U) :
    ∃ i : ℕ × ℕ, p ∈ ball (dcenter i) (drad i) ∧ insideCompactly (ballWin (dcenter i) (6 * drad i)) U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (show IsOpen (points U) from U.isOpen) p hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 7 by positivity)
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt p hr
  refine ⟨(m, n), hm, ?_⟩
  show IsCompact (closure (points (ballWin _ _))) ∧ closure (points (ballWin _ _)) ⊆ points U
  rw [N31_1Fin.points_ball]
  refine ⟨isBounded_ball.isCompact_closure, closure_ball_subset_closedBall.trans fun w hw => hεU ?_⟩
  have h1 : dist w (TopologicalSpace.denseSeq ℂ m) ≤ 6 * (1 / ((n : ℝ) + 1)) := hw
  have h2 : dist (TopologicalSpace.denseSeq ℂ m) p < 1 / ((n : ℝ) + 1) := by rw [dist_comm]; exact hm
  calc dist w p ≤ _ := dist_triangle w (TopologicalSpace.denseSeq ℂ m) p
    _ < ε := by linarith

/-- **Escape of the ray from `0`**, from the steps. -/
theorem centred_escape (h1 : NetStep) (h2 : RecruitStep) (h3 : CopyStep) (h4 : FinishStep) (h31 : PlaneNets31_1)
    (hk : flowing k) {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    ∀ᵐ x ∂maximal (sd k) U m, ∀ L ⊆ points U, IsCompact L → ∃ i, ∀ t, Ray.live U x.1 t →
      Ray.endTime U x.1 i < t → posAt U x.1 t ∉ L := by
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hQ : ∀ᵐ g ∂plaw (sd k), g ∈ {g | Fit fun w => ln F 0 w g} := ae_fit h1 h2 h31 hk hF
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  have h5 : ∀ᵐ x ∂maximal (sd k) U m, ∀ i : ℕ × ℕ, insideCompactly (ballWin (dcenter i) (6 * drad i)) U → _ :=
    ae_all_iff.2 fun i => by
      by_cases hi : insideCompactly (ballWin (dcenter i) (6 * drad i)) U
      · exact (h3 hk hG hF U m hU (dcenter i) (drad i) (one_div_pos.2 (Nat.cast_add_one_pos _)) hi _ hQ).mono
          fun _ hx _ => hx
      · exact ae_of_all _ fun _ h => absurd h hi
  have hW := N25_6Fin.ae_walks N22_1Fin.n22_1_of (good hk) hU
  filter_upwards [h5, hW] with x hx hw
  have hmono : Monotone (Ray.endTime U x.1) := fun i j hij => (hw.past hij).1
  -- one disc
  have key : ∀ i : ℕ × ℕ, insideCompactly (ballWin (dcenter i) (6 * drad i)) U →
      ∃ n, ∀ t, Ray.live U x.1 t → Ray.endTime U x.1 n < t → posAt U x.1 t ∉ ball (dcenter i) (drad i) := by
    intro i hi
    have hr : 0 < drad i := one_div_pos.2 (Nat.cast_add_one_pos _)
    obtain ⟨g₀, hg₀, hg⟩ := hx i hi
    refine h4 (posAt U x.1) (Ray.endTime U x.1) (dcenter i) (drad i) (fun w => ln F 0 w g₀) hr hmono hg₀
      (fun n => ?_) ?_
    · obtain ⟨g, hgQ, h6, h7⟩ := hg n
      exact ⟨fun w => ln F 0 w g, hgQ, h6, h7⟩
    · obtain ⟨n₀, hn₀⟩ := N25_1Fin.exists_level E.ex hi
      filter_upwards [eventually_ge_atTop n₀] with n hn hmem
      rw [(hw.read le_rfl).2] at hmem
      refine (hw.cons n).1.1 (N22_1Fin.exhausts_mono E.ex hn (hn₀ (subset_closure ?_)))
      rw [N31_1Fin.points_ball]
      exact ball_subset_ball (by linarith) hmem
  intro L hL hLc
  -- finitely many discs
  choose! D hD1 hD2 using fun p (hp : p ∈ points U) => exists_disc hp
  obtain ⟨S, hS, hcov⟩ := hLc.elim_nhds_subcover (fun p => ball (dcenter (D p)) (drad (D p)))
    fun p hp => isOpen_ball.mem_nhds (hD1 p (hL hp))
  have h8 : ∀ p ∈ S, ∃ n, ∀ t, Ray.live U x.1 t → Ray.endTime U x.1 n < t →
      posAt U x.1 t ∉ ball (dcenter (D p)) (drad (D p)) := fun p hp => key _ (hD2 p (hL (hS p hp)))
  choose! N hN using h8
  refine ⟨S.sup N, fun t ht hlt hmem => ?_⟩
  obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 (hcov hmem)
  exact hN p hp t ht ((hmono (Finset.le_sup hp)).trans_lt hlt) hpt

/-- **The first clause of 31.2.** -/
theorem clause_one (h1 : NetStep) (h2 : RecruitStep) (h3 : CopyStep) (h4 : FinishStep) (h31 : PlaneNets31_1)
    (U : Window) (m : ℂ → ℝ) (k : ℝ) (hU : properMean U m) (hk : flowing k) (z : ℂ) (hz : z ∈ points U) (θ : ℝ) :
    ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k), Ray.escapes U z x.1 := by
  have hV := N30_2Around.properData_around (θ * chi k) hU.1 hU.2.1 hU.2.2.1 hU.2.2.2 hz
  filter_upwards [centred_escape h1 h2 h3 h4 h31 hk hV] with x hx L hL hLc
  have hc : IsCompact ((fun w : ℂ => w + z) ⁻¹' L) :=
    (Homeomorph.addRight z).isCompact_preimage.2 hLc
  obtain ⟨i, hi⟩ := hx _ (fun w hw => N25_1Fin.mem_around.2 (hL hw)) hc
  exact ⟨i, fun t ht hlt hmem => hi t ht hlt hmem⟩

/-- **The second clause of 31.2.** -/
theorem clause_two (h30 : Frozen30_5)
    (h : ∀ (U : Window) m k, properMean U m → flowing k → ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k), Ray.escapes U z x.1)
    {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
    (r : SurveyRun d l Ω) (hU : d.b.U ≠ ⊤) (ho : d.ordinary) (hr : r.legal P) : r.terminal P := by
  refine h30 P r hr (Or.inr ?_)
  obtain ⟨hp, hq, -, hb, -, -, hs, -⟩ := hr.1
  have hk : flowing d.p.q := ⟨hp.1, hq⟩
  have h1 : ∀ᵐ x ∂P, ∀ i, Ray.escapes d.b.U (d.z i) (r.γ x i) := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hz, -, hs⟩ := hs i
    have hs' : HasLawOn P (fun x => (r.γ x i, moveField (around d.b.U (d.z i)) (d.z i) (d.θ i * d.p.σ) (r.h x)))
        (maximal d.p (around d.b.U (d.z i)) fun w => d.b.m (w + d.z i) + d.θ i * d.p.σ) :=
      Eq.mp (ite_eq_right (c := d.b.U = ⊤) hU) hs
    have hm : properMean d.b.U d.b.m := by
      rcases hb.1 with ⟨a1, a2, a3, -⟩ | ⟨a1, -⟩
      · exact ⟨a1, a2, hb.2.1, a3⟩
      · exact absurd a1 hU
    have h2 := h d.b.U d.b.m d.p.q hm hk (d.z i) hz (d.θ i)
    have ho' : Seed.flow d.p.q 0 0 = d.p := ho.symm
    rw [ho'] at h2
    change ∀ᵐ x ∂maximal d.p (around d.b.U (d.z i)) (fun w => d.b.m (w + d.z i) + d.θ i * d.p.σ), _ at h2
    rw [← hs'.2] at h2
    exact ae_of_ae_map hs'.1 h2
  filter_upwards [h1] with x hx j _
  exact hx _

/-- **The frozen statement of 31.2 from the steps.** -/
theorem n31_2_of_steps (h1 : NetStep) (h2 : RecruitStep) (h3 : CopyStep) (h4 : FinishStep) (h31 : PlaneNets31_1)
    (h30 : Frozen30_5) : IGBlueprint.Lib.Stm.n31_2 :=
  ⟨fun U m k hU hk z hz θ => clause_one h1 h2 h3 h4 h31 U m k hU hk z hz θ,
    fun P r hU ho hr => clause_two h30 (fun U m k hU hk z hz θ => clause_one h1 h2 h3 h4 h31 U m k hU hk z hz θ)
      P r hU ho hr⟩

end IGBlueprint.Lib.N31_2Fin
