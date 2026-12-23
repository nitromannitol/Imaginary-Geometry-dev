import IGBlueprint.Lib.N72_8FinMirLaw
import IGBlueprint.Lib.N69_2FinResB

/-!
# Node 72.8, `MirStep`: the mirrored plan is a plan, and the mirrored tests are full

`mP_valid`, `mP_permits`: the mirrored plan is valid and permitted. `mS S k`: the tests on the fields whose mirror image passes `S`, and for which the walks of the
program and of all its beginnings are the mirrored walks. `full_mS`: they are full.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N63_6Fin (mst mst_valid)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem meas_mE : Measurable mE := by
  have h : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) := comap_measurable _
  refine measurable_comap_iff.2 ?_
  have hs : Measurable Side.opp := measurable_from_top
  exact (measurable_fst.comp h).neg.prodMk (((N69_2Fin.meas_optMap N1_1.measurable_reflStage).comp (measurable_fst.comp (measurable_snd.comp h))).prodMk
    (((N69_2Fin.meas_optMap hs).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h)))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h)))))

theorem meas_log : Measurable fun r : WordLog => r.map mE := by
  refine StageLaw.measurable_of_comap <| measurable_pi_iff.2 fun i => ?_
  simp only [Function.comp_def, List.getElem?_map]
  exact (N69_2Fin.meas_optMap meas_mE).comp ((measurable_pi_apply i).comp (comap_measurable _))

theorem read_refl {a b : Stage} {t : ℝ≥0} (h : Stage.readAt a t = b.readAt t) : (reflStage a).readAt t = (reflStage b).readAt t := by
  have h1 : a.W ∘ min t = b.W ∘ min t := congrArg (fun q => q.1) h
  have h2 : (fun s i => a.V s i ∘ min t) = fun s i => b.V s i ∘ min t := congrArg (fun q => q.2.1) h
  have h3 : a.η ∘ min t = b.η ∘ min t := congrArg (fun q => q.2.2.1) h
  have h4 : (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤ := congrArg (fun q => q.2.2.2) h
  refine Prod.ext (funext fun r => congrArg Neg.neg (congrFun h1 r)) (Prod.ext (funext fun s => funext fun i => funext fun r => ?_)
    (Prod.ext (funext fun r => congrArg InteractingSLE.LP.reflectC (congrFun h3 r)) h4))
  exact congrArg Neg.neg (congrFun (congrFun (congrFun h2 s.opp) i) r)

theorem mT_valid {i : BoundaryTurn} (hi : i.valid) : (mT i).valid := by
  refine ⟨?_, ?_, fun r a c t h => hi.2.2 (r.map mE) _ _ t (read_refl h)⟩
  · exact hi.1.comp ((meas_log.comp measurable_fst).prodMk (N1_1.measurable_reflStage.comp measurable_snd))
  · have hs : Measurable Side.opp := measurable_from_top
    exact hi.2.1.comp ((meas_log.comp measurable_fst).prodMk (hs.comp measurable_snd))

theorem mP_valid (hu : u.valid) : (mP u).valid := by
  refine ⟨fun h => hu.1 (List.map_eq_nil_iff.1 h), fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
    exact mT_valid (hu.2.1 m hm)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hj
    show |-m.θ - -n.θ| ≤ π
    rw [neg_sub_neg]
    exact hu.2.2 n hn m hm

theorem mP_permits (ha : b.permits k u) : (mst b).permits k (mP u) := by
  intro i hi s x hx hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  have h1 := ha m hm s.opp (-x) (N72_6Fin.Mir.ray_neg hx) fun h => hb (N63_6Fin.mem_mst.2 h)
  refine h1.trans_eq ?_
  show -1 + s.opp.sign * (b.value (-x) + m.θ * chi k) / lam k = -1 + s.sign * (-b.value (-x) + -m.θ * chi k) / lam k
  rw [N7_3Fin.sign_opp]
  ring

theorem take_valid (hu : u.valid) {n : ℕ} (hn : 0 < n) : BoundaryPlan.valid (u.take n) :=
  ⟨fun h => (List.take_eq_nil_iff.1 h).elim hn.ne' hu.1, fun i hi => hu.2.1 i (List.mem_of_mem_take hi),
    fun i hi j hj => hu.2.2 i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj)⟩

theorem mP_take (n : ℕ) : mP (u.take n) = (mP u).take n := List.map_take

theorem empty_result (g : HField) : (Outward.result k b [] g).state.past = .const (realPt 0) := by
  have h0 : Outward.count k b [] g = 0 := Nat.sInf_eq_zero.2 (Or.inl (Or.inr (Nat.zero_le _)))
  unfold Outward.result
  rw [h0]; rfl

/-- The mirrored tests. -/
def mS (S : WalkTests) (k : ℝ) : WalkTests := fun b u => {g | flip g ∈ S (mst b) (mP u) ∧ (Outward.result k b u g).state.past.trace ⊆ closure half ∧
  ∀ n, (Outward.result k (mst b) (mP (u.take n)) (flip g)).state.past = mir (Outward.result k b (u.take n) g).state.past}

/-- **The mirrored tests are full.** -/
theorem full_mS {S : WalkTests} (hk : flowing k) (hS : Full k S) : Full k (mS S k) := by
  intro b u hb hu ha
  have h1 := hS (mst b) (mP u) (mst_valid hb) (mP_valid hu) (mP_permits ha)
  rw [← N43_3Fin.law_flip hb (mst_valid hb) fun x _ => by show -b.value (- -x) = _; rw [neg_neg]] at h1
  have h2 : ∀ n, ∀ᵐ g ∂b.law, (Outward.result k (mst b) (mP (u.take n)) (flip g)).state.past = mir (Outward.result k b (u.take n) g).state.past := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ae_of_all _ fun g => ?_
      rw [List.take_zero, show mP [] = [] from rfl, empty_result, empty_result, N9_4Fin.mir_const, N8_4Fin.mirror_real, neg_zero]
    · have hv := take_valid hu hn
      have hp : b.permits k (u.take n) := N47_2Fin.permits_mono ha fun i hi => List.mem_of_mem_take hi
      filter_upwards [ae_twin hk hb hv hp (mP_valid hv) (mP_permits hp)] with g hg using hg.past
  filter_upwards [ae_of_ae_map N43_3Fin.meas_flip.aemeasurable h1, ae_all_iff.2 h2, N42_1Fin.ae_path hk hb hu ha] with g h3 h4 h5 using ⟨h3, (h5.st _).tame.sub, h4⟩

end IGBlueprint.Lib.N72_8Fin.Mi
