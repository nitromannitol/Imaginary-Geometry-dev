import IGBlueprint.Lib.N30_5FinMixNearRay
import IGBlueprint.Lib.N30_5FinMixOut

/-!
# Node 30.5, `NearRead`: the near stages of the rays are read from the near field and the integers

`stage_read`: a stage is read from a later stage without its lift and from the index at the first exit. `nearRead`: the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_5FinFam

/-- A stopped ray is the ray without its lift, turned by its index at the exit. -/
theorem bare_add {V : Window} {e : PlaneRay} (h : e.exitRay V = e) : (bare V e).addIndex (e.index (e.exitTime V)) = e := by
  have h1 := turn_spec (e.U (e.exitTime V))
  rw [← N22_1Fin.index_eq] at h1
  have hU : ∀ s, e.U (min (e.exitTime V) s) = e.U s := fun s => congrFun (congrArg PlaneRay.U h) s
  conv_rhs => rw [← h]
  unfold bare PlaneRay.noLift PlaneRay.addIndex PlaneRay.exitRay PlaneRay.absolute
  rw [PlaneRay.mk.injEq]
  refine ⟨funext fun s => ?_, rfl, rfl⟩
  show fracTurn (e.U (e.exitTime V)) + (e.U (min s (e.exitTime V)) - e.U (e.exitTime V)) +
    (e.index (e.exitTime V) : ℝ) * fullTurn = e.U (min (e.exitTime V) s)
  rw [min_comm s]
  linarith

/-- The stage in a window `W` of the ray with the code `v` which has the index `i` at the exit from `V₀`. -/
def rd (V₀ W : Window) (i : ℤ) (v : RayPath) : RayPath :=
  rayCode (onGood (fun e => e.exitRay W)
    ((rayDecode v).addIndex (i - onGood (fun e => e.index (e.exitTime V₀)) (rayDecode v))))

theorem measurable_rd (V₀ W : Window) (i : ℤ) : Measurable (rd V₀ W i) := by
  have h1 : Measurable (onGood fun e => e.index (e.exitTime V₀)) := measurable_onGood
    (measurable_turn.comp (measurable_at_time (u := fun e => e.U) (fun e => e.2.1) measurable_rayU (measurable_exitTime V₀)))
  have h2 : Measurable fun v : RayPath => i - onGood (fun e => e.index (e.exitTime V₀)) (rayDecode v) :=
    measurable_const.sub (h1.comp measurable_rayDecode)
  exact measurable_rayCode.comp ((measurable_onGood (measurable_exitRay W)).comp
    (measurable_addIndexP.comp (h2.prodMk measurable_rayDecode)))

/-- **A stage is read from a later stage without its lift** and from the index at the first exit. -/
theorem stage_read {p : Seed} {V : Window} {g : Ray} (hg : Rg p V g) {b k : ℕ} (hb : b ≤ k) :
    rd (exhauster V 0) (exhauster V b) ((g 0).index (Ray.endTime V g 0)) (rayCode (bare (exhauster V k) (g k))) =
      rayCode (g b) := by
  have hA := hg.adm k
  have hst : (g k).exitRay (exhauster V k) = g k := hA.1.2.2
  have hgood : bare (exhauster V k) (g k) ∈ Good := good_noLift hA.good _
  have hη : (bare (exhauster V k) (g k)).η = (g k).η := by
    have h1 := congrArg PlaneRay.η hst
    exact h1
  have hT : (bare (exhauster V k) (g k)).exitTime (exhauster V 0) = (g k).exitTime (exhauster V 0) := by
    unfold PlaneRay.exitTime; rw [hη]
  have h0 : (g k).exitRay (exhauster V 0) = g 0 := consistent_read hg.ex hg.cons hg.adm (Nat.zero_le k)
  have hT0 : Ray.endTime V g 0 = (g k).exitTime (exhauster V 0) := by
    show (g 0).exitTime (exhauster V 0) = _
    conv_lhs => rw [← h0]
    exact hA.exitTime_restrict (hg.ex.1 0).1.1 (exhausts_mono hg.ex (Nat.zero_le k))
  have h1 : (g 0).index (Ray.endTime V g 0) = (g k).index ((g k).exitTime (exhauster V 0)) := by
    rw [hT0]
    refine index_congr ?_
    conv_lhs => rw [← h0]
    show (g k).U (min _ _) = _
    rw [min_self]
  have h2 : (g k).index ((g k).exitTime (exhauster V 0)) =
      (bare (exhauster V k) (g k)).index ((g k).exitTime (exhauster V 0)) + (g k).index ((g k).exitTime (exhauster V k)) := by
    have h3 := index_addIndex (bare (exhauster V k) (g k)) ((g k).index ((g k).exitTime (exhauster V k)))
      ((g k).exitTime (exhauster V 0))
    rwa [bare_add hst] at h3
  unfold rd
  rw [rayDecode_rayCode hgood, onGood_eq (f := fun e : PlaneRay => e.index (e.exitTime (exhauster V 0))) hgood, hT, h1, h2,
    add_sub_cancel_left, bare_add hst, onGood_eq (f := fun e : PlaneRay => e.exitRay (exhauster V b)) hA.good]
  exact congrArg rayCode (consistent_read hg.ex hg.cons hg.adm hb)

variable {n : ℕ}

/-- **The near stages are read from the near field and the integers.** -/
theorem nearRead (d : Survey n) : NearRead d := by
  intro ho k Ω _ P h h' γ hs _ hsh
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hrg := (N30_2FinG.ae_rays hs).2
  obtain ⟨x₀, hx₀⟩ := hrg.exists
  obtain ⟨q, hq, hp⟩ : ∃ q, flowing q ∧ d.p = N28_4Fin.sd q := ⟨_, ⟨hs.1.1, hs.2.1⟩, ho⟩
  have key : ∀ l : Fin n, ∃ Ψ : Fld (nearW d (k + 1)) → RayPath, Measurable Ψ ∧
      ∀ᵐ x ∂P, Ψ (restrictField (nearW d (k + 1)) (h' x)) = rayCode (bare (exhauster (around d.b.U (d.z l)) k) (γ x l k)) := fun l => by
    have h1 := hs.2.2.2.1
    have h2 := hs.2.2.2.2.2.2.1 l
    simp only [hp] at h1 h2 hsh
    exact read_ray hq h1 hs.2.2.2.2.2.1 h2 hsh k (nearW_le hx₀ _) fun w hw => mem_nearW.2 ⟨l, by rwa [add_sub_cancel_right]⟩
  choose Ψ hΨ hΨe using key
  refine ⟨fun f i l a => rd (exhauster (around d.b.U (d.z l)) 0) (exhauster (around d.b.U (d.z l)) (min a k)) (i l) (Ψ l f),
    fun i => measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a => (measurable_rd _ _ _).comp (hΨ l), ?_⟩
  filter_upwards [hrg, ae_all_iff.2 hΨe] with x a1 a2
  funext l a
  rw [a2 l]
  exact stage_read (a1 l) (min_le_right a k)

end IGBlueprint.Lib.N30_5FinMix
