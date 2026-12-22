import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N30_3FinLapR
import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N30_2FinCode
import IGBlueprint.S28Graph

/-!
# Node 30.4, `CodeRead`: the stopped paths of a ray are read from the field

* `ProperRay_paths`: the stages of a ray, as continuous paths, are read from its geometry (proper windows).
* `recovers_paths`: they are read from the field up to integer multiples of the period (28.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCod
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The path of a ray, as a continuous function. -/
def cη (e : PlaneRay) : C(ℝ, ℂ) := (rayCode e).2.2

theorem measurable_cη : Measurable cη := (measurable_snd.comp measurable_snd).comp measurable_rayCode

theorem cη_apply {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : cη e t = e.η t :=
  congrFun (congrArg PlaneRay.η (rayDecode_rayCode h)) t

/-- The exit path determines the stopped path. -/
theorem cη_eq_of_exitPath {p : Seed} {V : Window} {e e' : PlaneRay} (h : Adm p V e) (h' : Adm p V e')
    (hp : e.exitPath V = e'.exitPath V) : cη e = cη e' := by
  have h1 := fun s => N26_1Fin.match_time (s := s) h.2.1.1 h'.2.1.1 hp
  have h2 := fun s => N26_1Fin.match_time (s := s) h'.2.1.1 h.2.1.1 hp.symm
  have hT : e.exitTime V = e'.exitTime V := le_antisymm (h1 _ le_rfl).1 (h2 _ le_rfl).1
  ext t
  rw [cη_apply h.good, cη_apply h'.good, (h.eq_min t).2.2, (h'.eq_min t).2.2, ← hT]
  exact (h1 _ (min_le_left _ _)).2

variable {k : ℝ}

/-- **The stages of a ray are read from its geometry**, in a proper window. -/
theorem ProperRay_paths {b : Background} {z : ℂ} {c : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {W : Window} {V : ℕ → Window}
    {m : ℂ → ℝ} {J : Measure (MaxPair W)} (H : N26_3Fin.ProperRay b k P z c h γ W V m J) :
    Recovers P (fun x => Ray.geometry b.U z (γ x)) (fun x n => cη (γ x n)) := by
  have key : ∀ j, ∃ g : Curve → C(ℝ, ℂ), Measurable g ∧
      ∀ᵐ x ∂P, cη (γ x j) = g ((γ x j).exitPath (V j)) := fun j => by
    have hadm := ae_adm (H.exit j)
    have := (H.exit j).1.1
    obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (P := exitJoint (Seed.flow k 0 0) m (V j) W)
      (F := fun y : ExitPair W => exitCurve (V j) y.1) (G := fun y => cη y.1) (c := id) (d := id)
      (E := {y | Adm (Seed.flow k 0 0) (V j) y.1}) (stdAe_pair (hadm.mono fun y hy => hy.good))
      ((measurable_exitCurve _).comp measurable_fst).aemeasurable (measurable_cη.comp measurable_fst).aemeasurable
      measurable_id measurable_id (ae_of_all _ fun _ => rfl) hadm (fun y hy y' hy' hh => by
        have h1 : exitCurve (V j) y.1 = exitCurve (V j) y'.1 := hh
        rw [exitCurve_eq _ (N26_3Fin.starts_of_adm hy), exitCurve_eq _ (N26_3Fin.starts_of_adm hy')] at h1
        exact cη_eq_of_exitPath hy hy' h1)
    refine ⟨g, hg, ?_⟩
    have h1 := hge.and hadm
    have hl := H.max.2.2 j
    rw [← hl.2] at h1
    have h2 := ae_of_ae_map hl.1 h1
    rw [← H.law.2] at h2
    filter_upwards [ae_of_ae_map H.law.1 h2] with x hx
    have h3 : cη (γ x j) = g (exitCurve (V j) (γ x j)) := hx.1
    rw [h3, exitCurve_eq _ (N26_3Fin.starts_of_adm hx.2)]
  choose g hg hge using key
  refine ⟨H.aem_geometry, fun Z j => g j ((Z j).map (translate (-z))), measurable_pi_iff.2 fun j =>
    (hg j).comp ((N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate (-z))).comp (measurable_pi_apply j)), ?_⟩
  filter_upwards [ae_all_iff.2 hge] with x hx
  funext j
  show g j ((Ray.geometry b.U z (γ x) j).map (translate (-z))) = _
  rw [H.geo x, N26_3Fin.translate_cancel, hx j]
  rfl

theorem moveField_shift (z : ℂ) (c a : ℝ) (h : PlaneField) :
    moveField ⊤ z c (shift h a) = shift (moveField ⊤ z c h) a := by
  refine N25_2.fld_ext fun φ => ?_
  have h1 : (moveField ⊤ z c h) φ = _ := N28_2Fin.moveField_apply (N28_4Fin.maps_top z) h φ
  have h2 : (shift (moveField ⊤ z c h) a) φ = (moveField ⊤ z c h) φ + a * mass φ := N25_2Pin.shift_apply _ _ _
  rw [N28_2Fin.moveField_apply (N28_4Fin.maps_top z), N25_2Pin.shift_apply, h2, h1, N28_2Fin.mass_bk]
  ring

/-- The stages of a ray in the plane are read from the field up to multiples of the period. -/
theorem recovers_paths_plane {p : Seed} (hgood : p.good) (hq : p.q < 4) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) {z : ℂ} {θ : ℝ} {h h' : Ω → PlaneField} {γ : Ω → Ray}
    (hs : RaySample (.plane p.r) p P z θ h γ) (hm : AEMeasurable h' P)
    (hsh : ∀ x, ∃ N : ℤ, h' x = shift (h x) (N * p.r)) : Recovers P h' (fun x n => cη (γ x n)) := by
  obtain ⟨-, -, hs⟩ := hs
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, he, hal⟩ := hs
  have h1 : ∀ᵐ x ∂P, F (N28_4Fin.nf p.r z (θ * p.σ) (h x)) = e x := by
    refine ae_of_ae_map (p := fun y : PlanePair p => F y.2 = y.1) he.1 ?_
    rw [he.2]; exact hF.2
  have h2 := N28_4Fin.Rk.ae_entrance_fst hgood (N29_7Fin.ae_ray_nice hgood hq)
  rw [← he.2] at h2
  refine ⟨hm, fun g n => cη (onGood (fun a => a.exitRay (exhauster ⊤ n)) (F (N28_4Fin.nf p.r z (θ * p.σ) g))),
    measurable_pi_iff.2 fun n => measurable_cη.comp ((measurable_onGood (measurable_exitRay _)).comp
      (hF.1.comp (N28_4Fin.measurable_nf _ _ _))), ?_⟩
  filter_upwards [h1, hal, ae_of_ae_map he.1 h2] with x h3 ⟨j, _, h4⟩ h5
  have hg : e x ∈ Good := h5.1.full.st.1
  obtain ⟨N, h6⟩ := hsh x
  have h7 : N28_4Fin.nf p.r z (θ * p.σ) (h' x) = N28_4Fin.nf p.r z (θ * p.σ) (h x) := by
    unfold N28_4Fin.nf
    rw [h6]
    exact (congrArg _ (moveField_shift z _ _ _)).trans (N30_4Fin.reduce_shift _ _ _)
  funext n
  rw [h7, h3, onGood_eq (f := fun a : PlaneRay => a.exitRay (exhauster ⊤ n)) hg, h4]
  have h8 : (e x).exitRay (exhauster ⊤ n) ∈ Good := good_absolute hg _
  ext t
  rw [cη_apply h8]
  have h9 : ((e x).addIndex j).sequence n ∈ Good := good_absolute (N30_2Fin.good_addIndex hg j) _
  rw [cη_apply h9]
  rfl

/-- **The stages of an ordinary ray are read from the field up to multiples of the period.** -/
theorem recovers_paths {b : Background} {z : ℂ} {θ : ℝ} {h h' : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k)
    (hb : b.fits (N28_4Fin.sd k)) (hP : IsProbabilityMeasure P) (hh : HasLawOn P h b.law)
    (hs : RaySample b (N28_4Fin.sd k) P z θ h γ) (hm : AEMeasurable h' P)
    (hsh : ∀ x, ∃ N : ℤ, h' x = shift (h x) (N * (N28_4Fin.sd k).r) ∧ (b.U ≠ ⊤ → N = 0)) :
    Recovers P h' (fun x n => cη (γ x n)) := by
  rcases bg_cases hb with ⟨hU, -⟩ | ⟨-, rfl⟩
  · obtain rfl : h' = h := funext fun x => by
      obtain ⟨N, h1, h2⟩ := hsh x
      rw [h1, h2 hU, Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
    have hS : SameField b k P (fun _ : ℕ => z) (fun _ => θ) h' (fun x _ => γ x) := ⟨hk, hb, hP, hh, fun _ => hs⟩
    obtain ⟨c, W, V, m, J, H⟩ := N26_3Fin.exists_properRay IGBlueprint.n22_1 hS hU 0
    exact N30_4Fin.Recovers.trans
      (N28_4Fin.recovers_geometry IGBlueprint.n27_5 IGBlueprint.n28_2 hk hb hh hs) (ProperRay_paths H)
  · exact recovers_paths_plane (N28_4Fin.good hk) hk.2
      (N28_4Fin.graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).2.1.choose_spec hs hm
      fun x => (hsh x).imp fun _ h => h.1

end IGBlueprint.Lib.N30_4FinCod
