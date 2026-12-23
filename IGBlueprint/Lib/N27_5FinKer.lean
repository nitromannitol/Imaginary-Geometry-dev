import IGBlueprint.Lib.N27_3K8Same
import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N43_1FinCov
import IGBlueprint.Lib.N28_2FinOne

/-!
# Node 27.5: the conditional law of a stopped ray, read from the local field

For windows `V ⋐ O` around the origin one kernel `kc p V O` from the field on `O` to curves of rays stopped
at the exit from `V` serves for all proper domains, up to null sets (`IsKer`, `kc_spec`). `cl` is the same
for a ray from `z` with a rotation. `HitsK` replaces the relation `N43_1Fin.Hits`: a curve is represented
with positive conditional probability. No statement on determination by the field is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_3K8 (RefAe upper_Q lower_Q)
open IGBlueprint.Lib.N28_2Fin (around_maps maps_around measurable_moveField move_back_self)

variable {p : Seed}

/-- The field in `O` and the curve of the ray stopped at the exit from `V`. -/
def obs {U : Window} (V O : Window) (x : ExitPair U) : Fld O × Curve :=
  (restrictField O x.2, exitCurve V x.1)

theorem measurable_obs {U V O : Window} (hO : O ≤ U) : Measurable (obs (U := U) V O) :=
  ((N25_2.measurable_restrictField hO).comp measurable_snd).prodMk
    ((measurable_exitCurve V).comp measurable_fst)

theorem measurable_fldO {U O : Window} (hO : O ≤ U) :
    Measurable fun x : ExitPair U => restrictField O x.2 := (measurable_obs (V := O) hO).fst

theorem joint_pres (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ExitPrescription p m V (exitJoint p m V U) := (N24_3Fin.joint_spec (N43_1Fin.oneExit hp) hU hV).1

/-- **All proper domains have equivalent local laws.** -/
theorem exit_ac (hp : p.good) {U U' V O : Window} {m m' : ℂ → ℝ} (hU : properData U m)
    (hU' : properData U' m') (h0 : (0 : ℂ) ∈ points V) (hc : IsConnected (points V))
    (hVO : insideCompactly V O) (hO : insideCompactly O U) (hO' : insideCompactly O U') :
    (exitJoint p m V U).map (obs V O) ≪ (exitJoint p m' V U').map (obs V O) := by
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hOU' : O ≤ U' := subset_closure.trans hO'.2
  have hV : exitWindow V U := ⟨h0, hc, hVO.1, hVO.2.trans hOU⟩
  have hV' : exitWindow V U' := ⟨h0, hc, hVO.1, hVO.2.trans hOU'⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA hz => ?_
  rw [Measure.map_apply (measurable_obs hOU) hA]
  rw [Measure.map_apply (measurable_obs hOU') hA] at hz
  let R : Fld O → PlaneRay → Prop := fun g e => (g, exitCurve V e) ∉ A
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU h0 hO hVO
  obtain ⟨T', M₁', S'⟩ := exists_setup hp hU' h0 hO' hVO
  have h1 : RefAe p V O R := by
    refine lower_Q S' (S'.of_law (R := fun y => R (restrictField O y.2) y.1) ?_)
    rw [eq_exitJoint (uniqueExit p hp _ _ hU' V hV') S'.prescription]
    exact measure_eq_zero_iff_ae_notMem.1 hz
  have h2 : ∀ᵐ y ∂S.law, R (restrictField O y.2) y.1 := S.ae_law (upper_Q S h1)
  rw [eq_exitJoint (uniqueExit p hp _ _ hU V hV) S.prescription] at h2
  exact measure_eq_zero_iff_ae_notMem.2 h2

/-- `κ` is, up to null sets, the conditional law of the stopped ray given the field on `O`, in every
proper domain. -/
structure IsKer (p : Seed) (V O : Window) (κ : Kernel (Fld O) Curve) : Prop where
  markov : IsMarkovKernel κ
  law : ∀ (U : Window) (m : ℂ → ℝ), properData U m → insideCompactly O U →
    Equivalent ((exitJoint p m V U).map (obs V O))
      (((exitJoint p m V U).map fun x => restrictField O x.2) ⊗ₘ κ)

theorem exists_kc (hp : p.good) {V O : Window} (h0 : (0 : ℂ) ∈ points V) (hc : IsConnected (points V))
    (hVO : insideCompactly V O) (hO : IsCompact (closure (points O))) : ∃ κ, IsKer p V O κ := by
  obtain ⟨R, hR⟩ := hO.isBounded.subset_ball (0 : ℂ)
  have h0O : (0 : ℂ) ∈ closure (points O) := subset_closure (hVO.2 (subset_closure h0))
  have hR0 : 0 < R := by
    have := hR h0O; rw [Metric.mem_ball, dist_self] at this; exact this
  obtain ⟨d1, d2, d3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  have hO₀ : insideCompactly O (ballWin 0 R) := ⟨hO, by rw [N28_2Fin.points_ball]; exact hR⟩
  have hU₀ : properData (ballWin 0 R) 0 := ⟨d1, d3, by
    rw [N28_2Fin.points_ball]; exact Metric.mem_ball_self hR0, d2,
      fun _ _ => InnerProductSpace.harmonicAt_const 0⟩
  have hV₀ : exitWindow V (ballWin 0 R) := ⟨h0, hc, hVO.1, hVO.2.trans (subset_closure.trans hO₀.2)⟩
  set J := exitJoint p 0 V (ballWin 0 R) with hJ
  have hE : ExitPrescription p 0 V J := joint_pres hp hU₀ hV₀
  have := hE.1.1
  have hF := measurable_fldO (U := ballWin 0 R) (subset_closure.trans hO₀.2)
  have hC : Measurable fun x : ExitPair (ballWin 0 R) => exitCurve V x.1 :=
    (measurable_obs (U := ballWin 0 R) (subset_closure.trans hO₀.2)).snd
  refine ⟨condDistrib (fun x : ExitPair (ballWin 0 R) => exitCurve V x.1) (fun x => restrictField O x.2) J,
    inferInstance, fun U m hU hOU => ?_⟩
  set κ := condDistrib (fun x : ExitPair (ballWin 0 R) => exitCurve V x.1) (fun x => restrictField O x.2) J
  have hle : O ≤ U := subset_closure.trans hOU.2
  have hV : exitWindow V U := ⟨h0, hc, hVO.1, hVO.2.trans hle⟩
  have hE' := joint_pres hp hU hV
  have := hE'.1.1
  have e1 : (J.map fun x => restrictField O x.2) ⊗ₘ κ = J.map (obs V O) :=
    compProd_map_condDistrib hF.aemeasurable hC.aemeasurable
  have a1 := exit_ac hp hU hU₀ h0 hc hVO hOU hO₀
  have a2 := exit_ac hp hU₀ hU h0 hc hVO hO₀ hOU
  have b : ∀ {W : Window} (μ : Measure (ExitPair W)), O ≤ W →
      (μ.map (obs V O)).map Prod.fst = μ.map fun x => restrictField O x.2 := fun μ hW =>
    Measure.map_map measurable_fst (measurable_obs hW)
  have b1 := a1.map (f := Prod.fst) measurable_fst
  have b2 := a2.map (f := Prod.fst) measurable_fst
  rw [b _ hle, b _ (subset_closure.trans hO₀.2)] at b1 b2
  rw [← e1] at a1 a2
  have hf := measurable_fldO (U := U) hle
  have : IsProbabilityMeasure ((exitJoint p m V U).map fun x => restrictField O x.2) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (J.map fun x => restrictField O x.2) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact ⟨a1.trans (Measure.AbsolutelyContinuous.compProd_left b2 κ),
    (Measure.AbsolutelyContinuous.compProd_left b1 κ).trans a2⟩

/-- The chosen kernel. -/
def kc (p : Seed) (V O : Window) : Kernel (Fld O) Curve :=
  open Classical in if h : ∃ κ, IsKer p V O κ then h.choose else 0

theorem kc_spec (hp : p.good) {V O : Window} (h0 : (0 : ℂ) ∈ points V) (hc : IsConnected (points V))
    (hVO : insideCompactly V O) (hO : IsCompact (closure (points O))) : IsKer p V O (kc p V O) := by
  have h := exists_kc hp h0 hc hVO hO
  unfold kc
  rw [dite_eq_left h]
  exact h.choose_spec

/-! ### Rays from other seeds -/

theorem measurable_tr (z : ℂ) : Measurable fun c : Curve => c.map (translate z) :=
  N61_1.measurable_cmap (N5_2.continuous_translate z)

/-- The conditional law of the curve of a ray from `z`, stopped at the exit from `W`, given the field
on `O`; `c` is the rotation. -/
def cl (p : Seed) (z : ℂ) (c : ℝ) (W O : Window) : Kernel (Fld O) Curve :=
  ((kc p (around W z) (around O z)).comap (moveField (around O z) z c)
    (measurable_moveField around_maps)).map fun e => e.map (translate z)

/-- **A curve is represented by a ray of the list with positive conditional probability.** -/
def HitsK {ι : Type} (p : Seed) (c : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) {U : Window} (h : Fld U)
    (O D : Set ℂ) (A : Curve) : Prop :=
  ∃ j l, q j ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ D ∧
    ¬ ∀ᵐ e ∂cl p (q j) c (w l).1 (w l).2 (restrictField (w l).2 h), ¬ N43_1Fin.RepF (pt '' O) A e

/-- Change of the field coordinate and of the curve in a disintegration. -/
theorem compProd_move {X X' : Type} [MeasurableSpace X] [MeasurableSpace X'] {ν : Measure X}
    [SFinite ν] {κ : Kernel X' Curve} [IsMarkovKernel κ] {e : X → X'} {e' : X' → X} (he : Measurable e)
    (he' : Measurable e') (hi : ∀ x, e' (e x) = x) {f : Curve → Curve} (hf : Measurable f) :
    ((ν.map e) ⊗ₘ κ).map (fun y => (e' y.1, f y.2)) = ν ⊗ₘ ((κ.comap e he).map f) := by
  have hm : Measurable fun y : X' × Curve => (e' y.1, f y.2) :=
    (he'.comp measurable_fst).prodMk (hf.comp measurable_snd)
  have : IsMarkovKernel ((κ.comap e he).map f) := Kernel.IsMarkovKernel.map _ hf
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (hm hA)) he]
  refine lintegral_congr fun x => ?_
  rw [Kernel.map_apply' _ hf _ (measurable_prodMk_left hA), Kernel.comap_apply]
  congr 1
  ext c
  show (e' (e x), f c) ∈ A ↔ (x, f c) ∈ A
  rw [hi]

theorem cpt_around {O : Window} (hO : IsCompact (closure (points O))) (z : ℂ) :
    IsCompact (closure (points (around O z))) :=
  (N43_1Fin.inside_around (W := O) (O := ⊤) (z := z) ⟨hO, subset_univ _⟩).1

theorem cl_markov (hp : p.good) {N : Set ℂ} {z : ℂ} {w : Window × Window} (hw : N43_1Fin.Pair N w)
    (hz : z ∈ points w.1) (c : ℝ) : IsMarkovKernel (cl p z c w.1 w.2) := by
  have hi := N43_1Fin.inside_around (z := z) hw.ins
  have hK := kc_spec hp (N43_1Fin.zero_around hz) (N43_1Fin.conn_around (z := z) hw.c1) hi
    (cpt_around hw.cpt z)
  have := hK.markov
  have : IsMarkovKernel ((kc p (around w.1 z) (around w.2 z)).comap (moveField (around w.2 z) z c)
    (measurable_moveField around_maps)) := inferInstance
  exact Kernel.IsMarkovKernel.map _ (measurable_tr z)

/-- **The local law of one ray.** -/
theorem one_law (hp : p.good) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Window} {m : ℂ → ℝ} (hb : (Background.proper V m).fits p) (hVt : V ≠ ⊤) {z : ℂ} {θ : ℝ}
    {h : Ω → Fld V} (hh : Measurable h) (hl : P.map h = (Background.proper V m).law) {γ : Ω → Ray}
    (hγ : Measurable γ) (hs : RaySample (.proper V m) p P z θ h γ) {w : Window × Window}
    (hw : N43_1Fin.Pair (points V) w) (hz : z ∈ points w.1) :
    ∃ R : Ray → Curve, Measurable R ∧ (∀ᵐ x ∂P, N43_1Fin.Reads V z (γ x) w.1 (R (γ x))) ∧
      Equivalent (P.map fun x => (restrictField w.2 (h x), R (γ x)))
        ((P.map fun x => restrictField w.2 (h x)) ⊗ₘ cl p z (θ * p.σ) w.1 w.2) ∧
      ∀ D, MeasurableSet D → AEStronglyMeasurable[observed fun x => restrictField w.2 (h x)]
        (cp (observed h) P {x | R (γ x) ∈ D}) P := by
  have hOU : insideCompactly w.2 V := hw.inside subset_rfl
  have hO' : w.2 ≤ V := subset_closure.trans hOU.2
  have hWU : insideCompactly w.1 V := ⟨hw.ins.1, hw.ins.2.trans hO'⟩
  have hzV : z ∈ points V := hO' (hw.ins.2 (subset_closure hz))
  have hrg := N43_1Fin.ae_rg_one hp hb hs
  have hWe : exitWindow (around w.1 z) (around V z) := N43_1Fin.exit_around hz hw.c1 hWU
  have hi := N43_1Fin.inside_around (z := z) hw.ins
  have hOe := N43_1Fin.inside_around (z := z) hOU
  obtain ⟨F, hF, hFe⟩ := aemeasurable_stop hrg hWe.1 hWe.2.2
  have hR : Measurable fun g : Ray => (exitCurve (around w.1 z) (F g)).map (translate z) :=
    (measurable_tr z).comp ((measurable_exitCurve _).comp hF)
  refine ⟨_, hR, ?_, ?_, fun D hD => ?_⟩
  · filter_upwards [hrg, hFe] with x x1 x2
    have x3 : Ray.stop (around V z) (around w.1 z) (γ x) ∈ Starts :=
      starts_of (x1.adm_stop hWe.1 hWe.2.2).good (x1.adm_stop hWe.1 hWe.2.2).tendsto
    have x4 : exitCurve (around w.1 z) (F (γ x)) =
        (Ray.stop (around V z) (around w.1 z) (γ x)).exitPath (around w.1 z) := by
      rw [← exitCurve_eq _ x3]; exact congrArg _ x2.symm
    show N43_1Fin.Reads V z (γ x) w.1 ((exitCurve (around w.1 z) (F (γ x))).map (translate z))
    rw [x4]
    exact N43_1Fin.reads_stop x1 hz hWU
  · rcases bg_cases hb with ⟨hU, U, m', hUm, h1, h2, h3⟩ | ⟨hU, -⟩
    swap
    · exact absurd hU hVt
    cases hUm
    obtain ⟨-, -, hs⟩ := hs
    have hs' : HasLawOn P (fun x => (γ x, moveField (around V z) z (θ * p.σ) (h x)))
        (maximal p (around V z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hE := exitLaws_of N22_1Fin.n22_1_of hp
      (N30_2Around.properData_around (θ * p.σ) h1 hVt h3 h2 hzV)
    have hst := law_stop hE hs' hWe
    set c := θ * p.σ with hc
    set W := around w.1 z with hW
    set O := around w.2 z with hO
    set J := exitJoint p (fun w => m (w + z) + c) W (around V z) with hJ
    have hle : O ≤ around V z := subset_closure.trans hOe.2
    have m1 : Measurable fun x => restrictField w.2 (h x) := (N25_2.measurable_restrictField hO').comp hh
    have m2 : Measurable (moveField O z c : Fld w.2 → Fld O) := measurable_moveField around_maps
    have m3 : Measurable (moveField w.2 (-z) (-c) : Fld O → Fld w.2) := measurable_moveField maps_around
    have e1 : J.map (obs W O) = P.map fun x =>
        (moveField O z c (restrictField w.2 (h x)), exitCurve W (F (γ x))) := by
      rw [← hst.2, AEMeasurable.map_map_of_aemeasurable (measurable_obs hle).aemeasurable hst.1]
      refine Measure.map_congr ?_
      filter_upwards [hFe] with x hx
      show (restrictField O (moveField (around V z) z c (h x)), exitCurve W (Ray.stop _ W (γ x))) = _
      have hx' : Ray.stop (around V z) W (γ x) = F (γ x) := hx
      rw [N43_1Fin.restrict_move hO', hx']
    have e2 : J.map (fun x => restrictField O x.2) = (P.map fun x => restrictField w.2 (h x)).map
        (moveField O z c) := by
      rw [← hst.2, AEMeasurable.map_map_of_aemeasurable (measurable_fldO hle).aemeasurable hst.1,
        Measure.map_map m2 m1]
      refine Measure.map_congr (ae_of_all _ fun x => ?_)
      exact N43_1Fin.restrict_move hO' z c (h x)
    have hK := kc_spec hp hWe.1 hWe.2.1 hi (cpt_around hw.cpt z)
    have := hK.markov
    have hL := hK.law (around V z) (fun w => m (w + z) + c)
      (N30_2Around.properData_around (θ * p.σ) h1 hVt h3 h2 hzV) hOe
    rw [← hJ, e1, e2] at hL
    have m4 : Measurable fun x => (moveField O z c (restrictField w.2 (h x)), exitCurve W (F (γ x))) :=
      (m2.comp m1).prodMk ((measurable_exitCurve _).comp (hF.comp hγ))
    have m5 : Measurable fun y : Fld O × Curve => (moveField w.2 (-z) (-c) y.1, y.2.map (translate z)) :=
      (m3.comp measurable_fst).prodMk ((measurable_tr z).comp measurable_snd)
    have e3 := compProd_move (ν := P.map fun x => restrictField w.2 (h x)) (κ := kc p W O) m2 m3
      (fun x => move_back_self x) (measurable_tr z)
    have e4 : (P.map fun x => (moveField O z c (restrictField w.2 (h x)), exitCurve W (F (γ x)))).map
        (fun y : Fld O × Curve => (moveField w.2 (-z) (-c) y.1, y.2.map (translate z))) =
        P.map fun x => (restrictField w.2 (h x), (exitCurve W (F (γ x))).map (translate z)) := by
      rw [Measure.map_map m5 m4]
      refine Measure.map_congr (ae_of_all _ fun x => ?_)
      exact Prod.ext (move_back_self _) rfl
    have h5 : cl p z c w.1 w.2 = ((kc p W O).comap (moveField O z c) m2).map fun e => e.map (translate z) := rfl
    rw [h5, ← e3, ← e4]
    exact ⟨hL.1.map m5, hL.2.map m5⟩
  · have hC : Measurable fun x => rayCode (F (γ x)) := measurable_rayCode.comp (hF.comp hγ)
    have h4 := N27_3K8.ray_local (V := around w.1 z) (O := w.2) hp hb hh hl hs hrg
      ⟨hw.ins.2 (subset_closure hz), hWe.1, hWe.2.1, hi, hOU⟩ hC (by
        filter_upwards [hFe] with x hx; rw [hx])
      (D := {s | (exitCurve (around w.1 z) (rayDecode s)).map (translate z) ∈ D})
      (((measurable_tr z).comp ((measurable_exitCurve _).comp measurable_rayDecode)) hD)
    refine h4.congr (condExp_congr_ae ?_)
    filter_upwards [hrg, hFe] with x x1 x2
    have x3 : F (γ x) ∈ Good := by rw [← x2]; exact (x1.adm_stop hWe.1 hWe.2.2).good
    have x4 : x ∈ (fun x => rayCode (F (γ x))) ⁻¹'
        {s | (exitCurve (around w.1 z) (rayDecode s)).map (translate z) ∈ D} ↔
        x ∈ {x | (exitCurve (around w.1 z) (F (γ x))).map (translate z) ∈ D} := by
      show (exitCurve (around w.1 z) (rayDecode (rayCode (F (γ x))))).map (translate z) ∈ D ↔ _
      rw [rayDecode_rayCode x3]; rfl
    by_cases hx : x ∈ {x | (exitCurve (around w.1 z) (F (γ x))).map (translate z) ∈ D}
    · exact (indicator_of_mem (x4.2 hx) _).trans (indicator_of_mem hx fun _ => (1 : ℝ)).symm
    · exact (indicator_of_notMem (fun h5 => hx (x4.1 h5)) _).trans
        (indicator_of_notMem hx fun _ => (1 : ℝ)).symm

end IGBlueprint.Lib.N27_5Fin
