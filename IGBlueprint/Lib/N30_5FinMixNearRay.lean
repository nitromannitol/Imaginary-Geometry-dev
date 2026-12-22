import IGBlueprint.Lib.N30_4FinCod
import IGBlueprint.Lib.N31_2FinCopy
import IGBlueprint.Lib.N31_1FinN5
import IGBlueprint.Lib.N30_2FinB1

/-!
# Node 30.5, `NearRead`: one stage of a ray without its lift, read from the field in the next window

`exists_bare`: the path up to the exit determines the ray without its lift. `read_ray`: the stage `k` of an ordinary ray, without its
lift, is read from the field in a window which contains the next window of the exhaustion, up to multiples of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N28_4Fin

variable {V : Window}

/-- What determines the ray up to its lift from its path. -/
def Rec (V : Window) (e : PlaneRay) : Prop :=
  e ∈ Starts ∧ e.geometricTo (e.exitTime V) ∧ e.passiveTo (e.exitTime V)

theorem bare_congr {e e' : PlaneRay} {n : ℤ} (hT : e.exitTime V = e'.exitTime V)
    (h : SamePast (e.addIndex n) e' (e.exitTime V)) : bare V e = bare V e' := by
  unfold bare
  rw [← hT]
  set T := e.exitTime V with hTd
  have hU : ∀ u ≤ T, e'.U u = e.U u + n * fullTurn := fun u hu => (h.U (mem_Iic.2 hu)).symm
  have hf : fracTurn (e'.U T) = fracTurn (e.U T) := by rw [hU T le_rfl, fracTurn_add_turns]
  unfold PlaneRay.noLift
  rw [PlaneRay.mk.injEq]
  refine ⟨funext fun s => ?_, funext fun s => ?_, funext fun s => ?_⟩
  · rw [hf, hU T le_rfl, hU _ (min_le_right _ _)]; ring
  · exact h.X (mem_Iic.2 (min_le_left T s))
  · exact h.η (mem_Iic.2 (min_le_left T s))

/-- **The ray without its lift is read from its path up to the exit.** -/
theorem exists_bare {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsFiniteMeasure J] (hJ : StdAe J) {e : Ω → PlaneRay}
    (he : Measurable e) (hE : ∀ᵐ y ∂J, Rec V (e y)) :
    ∃ G : Curve → RayPath, Measurable G ∧ ∀ᵐ y ∂J, G ((e y).exitPath V) = rayCode (bare V (e y)) := by
  have hgood : ∀ᵐ a ∂J.map e, a ∈ Good := (ae_map_iff he.aemeasurable measurableSet_good).2 (hE.mono fun y hy => hy.1.1)
  have h1 : AEMeasurable (fun y => rayCode (bare V (e y))) J :=
    (measurable_rayCode.comp_aemeasurable (aemeasurable_noLift hgood (aemeasurable_exitTime hgood V))).comp_aemeasurable
      he.aemeasurable
  obtain ⟨G, hG, hGe⟩ := inj_factor hJ (F := fun y => exitCurve V (e y)) (G := fun y => rayCode (bare V (e y))) (c := id) (d := id)
    (E := {y | Rec V (e y)}) ((measurable_exitCurve V).comp he).aemeasurable h1 measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) hE (fun y hy y' hy' hh => by
      have h2 : exitCurve V (e y) = exitCurve V (e y') := hh
      rw [exitCurve_eq _ hy.1, exitCurve_eq _ hy'.1] at h2
      obtain ⟨hT, n, hs⟩ := past_unique hy.1.1 hy'.1.1 hy.2.1 hy'.2.1 hy.2.2 hy'.2.2 h2
      exact congrArg rayCode (bare_congr hT hs))
  refine ⟨G, hG, ?_⟩
  filter_upwards [hGe, hE] with y a1 a2
  rw [a1, exitCurve_eq _ a2.1]

/-- Stopping at the exit and turning do not change the ray without its lift. -/
theorem bare_stage {e : PlaneRay} (hl : Leaves V e) (j : ℤ) : bare V ((e.addIndex j).exitRay V) = bare V e := by
  have h1 : ((e.addIndex j).exitRay V).exitTime V = e.exitTime V :=
    N22_1Fin.exitTime_congr (a := e.addIndex j) (SamePast.absolute (e.addIndex j) (e.exitTime V)) hl le_rfl
  refine (bare_congr (n := j) h1.symm ?_).symm
  exact ⟨fun s hs => by
    show e.U s + j * fullTurn = e.U (min (e.exitTime V) s) + j * fullTurn
    rw [min_eq_right (mem_Iic.1 hs)], fun s hs => by
    show e.X s = e.X (min (e.exitTime V) s)
    rw [min_eq_right (mem_Iic.1 hs)], fun s hs => by
    show e.η s = e.η (min (e.exitTime V) s)
    rw [min_eq_right (mem_Iic.1 hs)]⟩

/-! ### From the field -/

/-- The local field modulo the period does not see multiples of the period. -/
theorem part_read {r : ℝ} (hr : 0 < r) {z : ℂ} {c : ℝ} {O B : Window} (hBz : ∀ w ∈ points O, w + z ∈ points B)
    {g g' : PlaneField} {N : ℤ} (h : g' = shift g (N * r)) :
    reduceField r (moveField O z c (restrictField B g')) = (nf r z c g).part O := by
  rw [part_nf hr, ← N31_1Fin.move_restrict (maps_top z) hBz le_top le_top, h, N30_4FinCod.moveField_shift,
    N25_2.restrictField_shift, reduce_shift_int]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ}

/-- **One stage without its lift is read from the near field.** -/
theorem read_ray (hq : flowing q) {b : Background} (hb : b.fits (sd q)) {z : ℂ} {θ : ℝ} {h h' : Ω → Fld b.U} {γ : Ω → Ray}
    (hh : HasLawOn P h b.law) (hs : RaySample b (sd q) P z θ h γ)
    (hsh : ∀ x, ∃ N : ℤ, h' x = shift (h x) (N * (sd q).r) ∧ (b.U ≠ ⊤ → N = 0)) (k : ℕ) {B : Window} (hB : B ≤ b.U)
    (hBz : ∀ w ∈ points (exhauster (around b.U z) (k + 1)), w + z ∈ points B) :
    ∃ Ψ : Fld B → RayPath, Measurable Ψ ∧
      ∀ᵐ x ∂P, Ψ (restrictField B (h' x)) = rayCode (bare (exhauster (around b.U z) k) (γ x k)) := by
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hq).1
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · obtain rfl : h' = h := funext fun x => by
      obtain ⟨N, a1, a2⟩ := hsh x
      rw [a1, a2 hU, Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
    obtain ⟨hzU, -, hs⟩ := hs
    have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd q).σ) (h' x)))
        (maximal (sd q) (around U z) fun w => m (w + z) + θ * (sd q).σ) :=
      Eq.mp (ite_eq_right (c := U = ⊤) hU) hs
    have hV := N30_2Around.properData_around (θ * (sd q).σ) h1 hU h3 h2 hzU
    have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hq) hV
    set V := exhauster (around U z) k with hVd
    set O := exhauster (around U z) (k + 1) with hOd
    have hPr : Pr V O := N31_2Fin.pr_level E.ex k
    have hOU : insideCompactly O (around U z) := (E.ex.1 (k + 1)).1.2.2
    have hadm := ae_adm (E.pres _ (E.ex.1 k).1)
    have hpas := N30_2FinB1.passive (good hq) hV (E.ex.1 k).1
    have hprob := (E.pres _ (E.ex.1 k).1).1.1
    obtain ⟨G, hG', hGe⟩ := exists_bare (V := V) (J := exitJoint (sd q) (fun w => m (w + z) + θ * (sd q).σ) V (around U z))
      (stdAe_pair (hadm.mono fun y hy => hy.good)) measurable_fst (by
        filter_upwards [hadm, hpas] with y a1 a2
        exact ⟨N26_3Fin.starts_of_adm a1, a1.2.1.1, a2⟩)
    refine ⟨fun f => G (lg hq hG V O (reduceField (sd q).r (moveField O z (θ * (sd q).σ) f))),
      hG'.comp ((measurable_lg hq hG V O).comp ((N22_1Fin.measurable_reduceField _).comp (N28_2Fin.measurable_moveField hBz))), ?_⟩
    have h7 := (ae_exit_local hq hG hV hPr hOU).and hGe
    have h8 := E.max.2.2 k
    rw [← h8.2] at h7
    have h9 := ae_of_ae_map h8.1 h7
    rw [← hs'.2] at h9
    filter_upwards [ae_of_ae_map hs'.1 h9] with x ⟨a1, a2⟩
    have a3 : lg hq hG V O (reduceField (sd q).r (restrictField O (moveField (around U z) z (θ * (sd q).σ) (h' x)))) =
      (γ x k).exitPath V := a1
    have a4 : restrictField O (moveField (around U z) z (θ * (sd q).σ) (h' x)) =
        moveField O z (θ * (sd q).σ) (restrictField B (h' x)) :=
      N31_1Fin.move_restrict N28_2Fin.around_maps hBz (subset_closure.trans hOU.2) hB (h' x)
    rw [a4] at a3
    exact (congrArg G a3).trans a2
  · obtain ⟨F, hF⟩ := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hq).2.1
    have hr := N21_2.seed_r_pos (good hq)
    have ht : around (Background.plane (sd q).r).U z = ⊤ := N25_1Fin.around_top rfl z
    rw [ht] at hBz ⊢
    set V := exhauster ⊤ k with hVd
    set O := exhauster ⊤ (k + 1) with hOd
    have hPr : Pr V O := N31_2Fin.pr_level N29_1.exhauster_top k
    have : Fact (sd q).good := ⟨good hq⟩
    have := N29_7Fin.isProb_ray (good hq)
    have hrec : ∀ᵐ e ∂(sd q).rayLaw, Rec V e := by
      filter_upwards [ae_rayLaw_starts (good hq), N21_2Fin.ae_canonical (p := sd q)] with e a1 a2
      exact ⟨a1.1, (a2.1.2 _).1, (a2.1.2 _).2⟩
    obtain ⟨G, hG', hGe⟩ := exists_bare (V := V) (J := (sd q).rayLaw) (stdAe_ray (hrec.mono fun e he => he.1.1)) measurable_id hrec
    refine ⟨fun f => G (lg hq hG V O (reduceField (sd q).r (moveField O z (θ * (sd q).σ) f))),
      hG'.comp ((measurable_lg hq hG V O).comp ((N22_1Fin.measurable_reduceField _).comp (N28_2Fin.measurable_moveField hBz))), ?_⟩
    have h1 := ae_read (good hq) hF z (θ * (sd q).σ)
      (Q := fun x => lg hq hG V O (x.2.part O) = x.1.exitPath V ∧ G (x.1.exitPath V) = rayCode (bare V x.1) ∧ Nice x.1)
      ((ae_lg hq hG hPr).and ((Rk.ae_entrance_fst (good hq) hGe).and (ae_nice (good hq) hq.2)))
    have hh' : P.map h = plaw (sd q) := hh.2
    rw [← hh'] at h1
    filter_upwards [ae_of_ae_map hh.1 h1, sample_ray hq hF hh hs] with x ⟨a1, a2, a3⟩ ⟨j, a4⟩
    obtain ⟨N, a5, -⟩ := hsh x
    have a6 := part_read (c := θ * (sd q).σ) hr hBz (g := h x) (g' := h' x) a5
    refine (congrArg (fun y => G (lg hq hG V O y)) a6).trans ((congrArg G a1).trans (a2.trans ?_))
    rw [a4]
    exact congrArg rayCode (bare_stage (e := ray F θ z (h x)) (a3.leaves k) j).symm

end IGBlueprint.Lib.N30_5FinMix
