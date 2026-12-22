import IGBlueprint.Lib.N31_7FinHeRay

/-!
# Node 31.7, step 4: the integers of two samples

`heightStep`: the rays from the seeds `w i` and `w j` are fixed functions of the field, so one function reads their relative
integer from the geometric record of the two rays at their exits from the disc (`wr_read`, from node 30.4). Two samples with the
same geometry have the same record. If the rays meet before the exits, then the shifts between the two samples are the same
for both rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (mem_ball_sub)
open IGBlueprint.Lib.N30_4FinJoi (Mr sc_of)

/-- The disc is a window about each seed inside it. -/
theorem exit_disc {U : Window} {o z : ℂ} {R : ℝ} (hz : z ∈ ball o R) (hU : closedBall o R ⊆ points U) :
    exitWindow (ballWin (o - z) R) (around U z) := by
  have h1 : (0 : ℂ) ∈ ball (o - z) R := mem_ball_sub.2 (by rwa [zero_add])
  unfold exitWindow insideCompactly
  rw [N31_1Fin.points_ball]
  refine ⟨h1, (convex_ball _ _).isConnected ⟨0, h1⟩, isBounded_ball.isCompact_closure, fun v hv => ?_⟩
  refine N25_1Fin.mem_around.2 (hU ?_)
  have h2 := closure_ball_subset_closedBall hv
  rw [mem_closedBall, dist_eq_norm] at h2 ⊢
  rwa [show v + z - o = v - (o - z) by ring]

/-- **Step 4 of node 31.7: the integers of two samples.** -/
theorem heightStep : HeightStep := by
  intro Ω _ U P m k θ z w a b ha hb hab o s hs ho
  have hk : flowing k := ha.2.2.2.1
  have hm := ha.1
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hi : w i ∈ ball o (8 / 5 * s)
  swap
  · exact ae_of_all _ fun _ h => absurd h hi
  by_cases hj : w j ∈ ball o (8 / 5 * s)
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hj
  let e : Fin 2 → ℕ := ![i, j]
  have he : ∀ q, w (e q) ∈ ball o (16 / 5 * s) := fun q => by
    refine ball_subset_ball (by linarith) (?_ : w (e q) ∈ ball o (8 / 5 * s))
    fin_cases q
    · exact hi
    · exact hj
  have hBU : closedBall o (16 / 5 * s) ⊆ points U := fun v hv => ho.2 (subset_closure (by
    rw [N31_1Fin.points_ball]; exact closedBall_subset_ball (by linarith) hv))
  have hUt : ¬ (Background.proper U m).U = ⊤ := hm.2.1
  -- the rays as functions of the field
  have hh : ∀ c : TreeSample U Ω, c.valid P m k θ z w → HasLawOn P c.field (gffLaw U m) := fun c hc => by
    have h1 := hc.2.2.2.2.2.2.1
    rwa [Background.law, ite_eq_right hUt] at h1
  have hP : IsProbabilityMeasure P := ha.2.2.2.2.2.1
  have hprob : IsProbabilityMeasure (gffLaw U m) := by
    rw [← (hh a ha).2]; exact (Measure.isProbabilityMeasure_map_iff (hh a ha).1).2 hP
  choose G hGm hGs using fun q : Fin 2 => N43_1Fin.ray_known IGBlueprint.n27_3 IGBlueprint.n28_3 hk hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    (hBU (ball_subset_closedBall (he q))) θ
  let d : Survey 2 := ⟨.proper U m, sd k, fun q => w (e q), fun _ => θ⟩
  let γ : Fld U → Fin 2 → Ray := fun f q => G q f
  let W : Fin 2 → Window := fun q => ballWin (o - w (e q)) (16 / 5 * s)
  have hW : ∀ q, exitWindow (W q) (around U (w (e q))) := fun q => exit_disc (he q) hBU
  have hlaw : (gffLaw U m).map (id : Fld U → Fld U) = (Background.proper U m).law := by
    rw [Measure.map_id, Background.law, ite_eq_right hUt]; rfl
  have hsam : d.samples (gffLaw U m) id γ :=
    ⟨good hk, hk.2, Or.inl rfl, ha.2.2.2.2.1, hprob, ⟨aemeasurable_id, hlaw⟩, hGs,
      indep_graph (h := (id : Fld U → Fld U)) measurable_id (measurable_pi_iff.2 hGm)⟩
  let r := wr d W id γ 2
  have hord : d.ordinary := show sd k = Seed.flow (sd k).q 0 0 from rfl
  obtain ⟨F, key⟩ := wr_read (W := W) hord hsam hW
  have pull : ∀ c : TreeSample U Ω, c.valid P m k θ z w → ∀ᵐ x ∂P, (∀ q, c.extra x (e q) = γ (c.field x) q) ∧
      (∀ q n, (c.extra x (e q) n).passiveTo ((c.extra x (e q) n).exitTime (exhauster (around U (w (e q))) n))) ∧
      F (r.Z (c.field x)) = Mr r (c.field x) ∧ N30_4Fin.Reg r (c.field x) := fun c hc => by
    have h1 := key
    rw [← (hh c hc).2] at h1
    filter_upwards [ae_all_iff.2 fun q => ray_eq hk hm (hGm q) (hGs q) (hh c hc) (hc.2.2.2.2.2.2.2 (e q)),
      ae_all_iff.2 fun q => ae_pas hk hm (hc.2.2.2.2.2.2.2 (e q)), ae_of_ae_map (hh c hc).1 h1] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  filter_upwards [pull a ha, pull b hb, hab] with x ⟨a1, ap, a2, a3⟩ ⟨b1, bp, b2, b3⟩ hgeom _ _ hne
  -- the rays of the two samples differ by shifts
  have hsh : ∀ q, ∃ t : ℤ, γ (b.field x) q = (γ (a.field x) q).addIndex t := fun q => by
    have ra := a3.rg q
    have rb := b3.rg q
    change N25_1Fin.Rg (sd k) (around U (w (e q))) (γ (a.field x) q) at ra
    change N25_1Fin.Rg (sd k) (around U (w (e q))) (γ (b.field x) q) at rb
    rw [← a1] at ra ⊢
    rw [← b1] at rb ⊢
    exact shift_of_code ra rb (ap q) (bp q) (N31_3Fin.code_of_geometry (congrFun hgeom (e q)))
  choose t ht using hsh
  have hZ : r.Z (b.field x) = r.Z (a.field x) := wr_Z ht
  have hM : Mr r (a.field x) = Mr r (b.field x) := a2.symm.trans ((congrArg F hZ.symm).trans b2)
  have hpc : ∀ q : Fin 2, r.pieces (a.field x) q = seen U o (16 / 5 * s) (w (e q)) (a.extra x (e q)) := fun q =>
    (wr_piece a3.rg q rfl (hW q)).trans (congrArg (seen U o (16 / 5 * s) (w (e q))) (a1 q).symm)
  obtain ⟨y, hy0, hy1⟩ := hne
  have hsc : r.sameComponent (a.field x) 0 1 := sc_of a3 (y := y) ((hpc 0).symm ▸ hy0) ((hpc 1).symm ▸ hy1)
  have h4 : t 0 = t 1 := wr_shift ht hM hsc
  have hbk : ∀ q, b.bankIndex w x (e q) = a.bankIndex w x (e q) + t q := fun q => by
    show (b.extra x (e q) 0).index (Ray.endTime _ (b.extra x (e q)) 0) =
      (a.extra x (e q) 0).index (Ray.endTime _ (a.extra x (e q)) 0) + _
    rw [b1, a1, ht]
    exact N26_1Fin.index_addIndex _ _ _
  have h5 : b.bankIndex w x i = a.bankIndex w x i + t 0 := hbk 0
  have h6 : b.bankIndex w x j = a.bankIndex w x j + t 1 := hbk 1
  rw [h5, h6, h4]
  ring

end IGBlueprint.Lib.N31_7Fin
