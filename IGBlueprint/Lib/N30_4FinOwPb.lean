import IGBlueprint.Lib.N30_4FinOwPa
import IGBlueprint.Lib.N30_4FinOwMc

/-!
# Node 30.4, `OwnGraph`: the continuation in a proper window and in the plane

`exit_cont`: the exit law of a proper window is made from the plane law, turned by an integer and stopped at the exit
(`N22_1Fin.Setup`). A stop of the stopped ray gives record stops of the plane ray, one for each integer and each rational time at
which the integer is read; so the plane statement `PlaneCont` gives the continuation at the stop. `proper_cont`, `plane_cont`: the
continuation of the ray of one stage at an own stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinOwP
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4FinSMe IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N25_1Fin (Rg Full)
open IGBlueprint.Lib.N30_2FinB1 (laws stage_law)

variable {p : Seed}

theorem ae_full (hp : p.good) : ∀ᵐ x ∂entrance p, Full x.1 :=
  (N25_1Fin.entLaws_of N27_3K8.h21 hp).full

/-- **The continuation under the exit law.** -/
theorem exit_cont (hp : p.good) (hq : p.q < 4) (hC : CapVersion p.q (capGraph p.q)) (hG : PlaneCont p) {U V : Window}
    {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {f : PlaneRay → ℝ} (hf : exitStop V (exitJoint p m V U) f) :
    ∀ᵐ y ∂exitJoint p m V U, f y.1 < y.1.exitTime V → Cont p y.1 y.2 (f y.1) := by
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  have hJ : S.law = exitJoint p m V U := eq_exitJoint (uniqueExit p hp U m hU V hV) S.prescription
  rw [← hJ] at hf ⊢
  have := S.prob
  have := S.hJ.1
  have hr := N21_3Fin.r_pos hp
  have hfst := entrance_fst hp
  have hprob : IsProbabilityMeasure p.rayLaw := by
    rw [← hfst]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hfull := ae_full hp
  have hP : ∀ᵐ a ∂p.rayLaw, a ∈ Good ∧ Leaves V a := by
    filter_upwards [ae_rayLaw_starts hp] with a ha
    exact ⟨ha.1.1, leaves_of hV.1 (Starts.tendsto ha.1) ha.1.1.2.1 (ha.2.2.2 V O hVO)⟩
  have hstop : ∀ (j : ℤ) (s : ℝ), RecordStop p.rayLaw PlaneRay.past (pull V j s f) := fun j s => by
    refine stop_lift hP (fun R hR => ?_) hf.1 j s
    rw [← hfst]; exact S.transfer R hR
  have hall : ∀ᵐ x ∂entrance p, ∀ (j : ℤ) (s : ℚ) (k : PlaneField), reduceField p.r k = x.2 →
      Cont p x.1 k (pull V j s f x.1) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun s => hG hC hp hq _ (hstop j s)
  refine S.ae_law (R := fun y => f y.1 < y.1.exitTime V → Cont p y.1 y.2 (f y.1)) ?_
  filter_upwards [S.ae_of_plane hall, S.ae_of_plane hfull, S.ae_of_plane S.hleave,
    paste_read S.hp S.hJ S.hsnd S.hU S.hOU S.hO] with x h1 h2 h3 h4 hlt
  set a := x.1.1
  set n := lvl T M₀ x
  have hray : ray V T M₀ x = (a.addIndex n).exitRay V := rfl
  change f (ray V T M₀ x) < (ray V T M₀ x).exitTime V at hlt
  show Cont p (ray V T M₀ x) x.2 (f (ray V T M₀ x))
  rw [hray] at hlt ⊢
  set e := (a.addIndex n).exitRay V with he
  have hsp : SamePast (a.addIndex n) e (a.exitTime V) := SamePast.absolute (a.addIndex n) _
  have hTe : e.exitTime V = a.exitTime V := exitTime_congr (a := a.addIndex n) hsp h3.1 le_rfl
  rw [hTe] at hlt
  set s := f e with hs
  obtain ⟨t, ht⟩ := exists_rat_lt s
  have hlift : a.addIndex n = lift (turn ((a.addIndex n).U t)) t a := addIndex_eq_lift rfl
  have hpull : pull V (turn ((a.addIndex n).U t)) t f a = s := by
    unfold pull
    rw [← hlift, ← he, ← hs, max_eq_right ht.le, min_eq_right hlt.le]
  have h5 := h1 (turn ((a.addIndex n).U t)) t x.1.2.rep (N21_2Fin.reduce_rep hr _)
  rw [hpull] at h5
  -- from the plane ray to the turned ray stopped at the exit
  have hgeo : ∀ T, a.geometricTo T := fun T => (h2.can.2 T).1
  have hra : Rr a s := rr_full h2.st.1 hgeo s
  have hsV : a.η s ∈ points V := h3.1.2 s hlt
  have h6 := (cont_turn (W := ⊤) hp hra (by exact trivial) n x.1.2.rep).2 h5
  have hrn := rr_turn hra n
  have hgn : (a.addIndex n).geometricTo (a.exitTime V) := N26_1Fin.geometricTo_addIndex _ _ (hgeo _)
  have hre : Rr e s := rr_absolute (N26_1Fin.good_addIndex h2.st.1 n) hgn hlt.le
  have h7 := (cont_past hrn hre hgn hlt (SamePast.absolute _ _) x.1.2.rep).1 h6
  have hηe : e.η s = a.η s := (hsp.η (mem_Iic.2 hlt.le)).symm
  refine (cont_field (B := O) hre ?_ (subset_univ _) (subset_closure.trans hO.2.2.2) ?_).1 h7
  · rw [hηe]; exact hVO.2 (subset_closure hsV)
  · exact h4.symm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ} {T : Ω → ℝ} {γ : Ω → Ray}

/-- **The continuation at an own stop, in a proper window.** -/
theorem proper_cont {h : Ω → Fld U} (hp : p.good) (hq : p.q < 4) (hC : CapVersion p.q (capGraph p.q)) (hG : PlaneCont p)
    (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ) (hr : ∀ᵐ x ∂P, Rg p (around U z) (γ x))
    (hT : ∀ t, Known P (observed fun x => Ray.history (around U z) (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    ∀ᵐ x ∂P, T x < Ray.endTime (around U z) (γ x) k →
      Cont p (γ x k) (moveField (around U z) z (θ * p.σ) (h x)) (T x) := by
  obtain ⟨f, hf, hfe, hst⟩ := N30_4FinOwM.proper_stop hp hD hs hr hT k
  have hE := laws hp hD hs.1 (θ * p.σ)
  have h1 := stage_law hp hD hs k
  have h2 := exit_cont hp hq hC hG hE.data (hE.ex.1 k).1 hst
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2, hfe] with x h3 h4 hlt
  rw [min_eq_left hlt.le] at h4
  rw [← h4] at h3
  exact h3 hlt

/-- **The continuation at an own stop, in the plane.** -/
theorem plane_cont {h : Ω → PlaneField} {c : ℝ} {e : Ω → PlaneRay} {I : Ω → ℤ} (hq : p.q < 4)
    (hC : CapVersion p.q (capGraph p.q)) (hG : PlaneCont p) (S : N30_2FinB2.Smp P p z c h γ e I)
    (hT : ∀ t, Known P (observed fun x => Ray.history ⊤ (γ x) t) {x | T x ≤ t}) (k : ℕ) :
    ∀ᵐ x ∂P, T x < Ray.endTime ⊤ (γ x) k → Cont p (γ x k) (moveField ⊤ z c (h x)) (T x) := by
  obtain ⟨f, hf, hfe, -, hst⟩ := N30_4FinOwM.plane_stop S hT k
  have hp := S.good
  rw [entrance_fst hp] at hst
  filter_upwards [S.pull (hG hC hp hq f hst), hfe, N30_4FinOwM.end_eq S k, S.full, S.seq] with x h1 h2 h3 h4 h5 hlt
  rw [min_eq_left hlt.le] at h2
  rw [h3] at hlt
  have h6 := h1 _ rfl
  rw [← h2] at h6
  have hgeo : ∀ T, (e x).geometricTo T := fun T => (h4.can.2 T).1
  have hra : Rr (e x) (T x) := rr_full h4.st.1 hgeo _
  have h7 := (cont_turn (W := ⊤) hp hra (by exact trivial) (I x) _).2 h6
  have hgn : ((e x).addIndex (I x)).geometricTo (N30_2FinB2.lv k (e x)) := N26_1Fin.geometricTo_addIndex _ _ (hgeo _)
  have hgk : γ x k = ((e x).addIndex (I x)).absolute (N30_2FinB2.lv k (e x)) := by rw [h5]; rfl
  rw [hgk]
  exact (cont_past (rr_turn hra _) (rr_absolute (N26_1Fin.good_addIndex h4.st.1 _) hgn hlt.le) hgn hlt
    (SamePast.absolute _ _) _).1 h7

end IGBlueprint.Lib.N30_4FinOwP
