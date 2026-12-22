import IGBlueprint.Lib.N29_11FinTrans
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N31_2FinCopy
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 39.2: the stopped trace determines the trace at a fixed earlier time

`kap V T` is a Borel map of curves. For almost every ray it reads from the trace up to the exit from `V` whether the exit is after
the time `T`, and then the trace up to `T`. `ae_kap_plane`, `ae_kap_proper`: the same for the plane rays and for the local readings
in a proper domain, for every ray stopped with this trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N29_11Fin (rd rd_pf ae_local uw maps_uw inside_uw)

/-- The trace up to `T` of a ray stopped at `S`, marked. -/
def cut (e : PlaneRay) (S T : ℝ) : Bool × Curve := if T < S then (true, e.prefixTo T) else (false, default)

theorem prefix_congr {e e' : PlaneRay} {T : ℝ} (h : ∀ s ≤ T, e.η s = e'.η s) : e.prefixTo T = e'.prefixTo T := by
  unfold PlaneRay.prefixTo
  refine N17_2Chart.ofFun_congr fun u => ?_
  by_cases hu : (u : ℝ) ≤ 0
  · rw [ite_eq_left hu, ite_eq_left hu]
  · rw [ite_eq_right hu, ite_eq_right hu, h _ (by linarith [Real.log_nonpos (not_le.1 hu).le u.2.2])]

theorem cut_congr {e e' : PlaneRay} {S S' T : ℝ} (hS : S = S') (h : ∀ s ≤ S, e.η s = e'.η s) : cut e S T = cut e' S' T := by
  subst hS
  unfold cut
  by_cases hT : T < S
  · rw [ite_eq_left hT, ite_eq_left hT, prefix_congr fun s hs => h s (hs.trans hT.le)]
  · rw [ite_eq_right hT, ite_eq_right hT]

theorem cut_eq {e e' : PlaneRay} {S S' : ℝ} (T : ℝ) (h : e.geometricTo S) (h' : e'.geometricTo S')
    (he : e.prefixTo S = e'.prefixTo S') : cut e S T = cut e' S' T :=
  cut_congr (le_antisymm (N26_1Fin.match_time h h' he le_rfl).1 (N26_1Fin.match_time h' h he.symm le_rfl).1)
    fun _ hs => (N26_1Fin.match_time h h' he hs).2

theorem exists_kap {k : ℝ} (hk : flowing k) (V : Window) (T : ℝ) : ∃ κ : Curve → Bool × Curve, Measurable κ ∧
    ∀ᵐ y ∂entrance (sd k), κ (y.1.exitPath V) = cut y.1 (y.1.exitTime V) T := by
  have hp := good hk
  have hent := N24_5.Closed.map_fst_entrance hp
  have hst := ae_entrance_starts hp hent
  have hgood : ∀ᵐ x ∂entrance (sd k), x.1 ∈ Good := hst.mono fun x hx => hx.1.1
  have hprob : IsProbabilityMeasure (entrance (sd k)) := N24_5.Closed.isProb_entrance hp
  have hF : AEMeasurable (fun x : PlanePair (sd k) => x.1.exitPath V) (entrance (sd k)) :=
    ⟨fun x => exitCurve V x.1, (measurable_exitCurve V).comp measurable_fst,
      hst.mono fun x hx => (exitCurve_eq V hx.1).symm⟩
  let τ : PlaneRay → ℝ := onGood fun e => e.exitTime V
  have hτ : Measurable τ := measurable_onGood (measurable_exitTime V)
  have hG : AEMeasurable (fun x : PlanePair (sd k) => cut x.1 (x.1.exitTime V) T) (entrance (sd k)) := by
    refine ⟨fun x => if T < τ x.1 then (true, N26_1Fin.prefCurve (fun _ => T) x.1) else (false, default), ?_, ?_⟩
    · refine Measurable.ite (measurableSet_lt measurable_const (hτ.comp measurable_fst)) ?_ measurable_const
      exact measurable_const.prodMk ((N26_1Fin.measurable_prefCurve measurable_const).comp measurable_fst)
    · filter_upwards [hst] with x hx
      show cut _ _ _ = _
      have e1 : τ x.1 = x.1.exitTime V := onGood_eq hx.1.1
      rw [e1, N26_1Fin.prefCurve_eq _ hx.1]
      rfl
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (stdAe_plane hp hgood) hF hG (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := {x | x.1.generated}) (hst.mono fun x hx => hx.2.1) fun x hx y hy h =>
      cut_eq T (hx _) (hy _) h
  exact ⟨g, hg, hge.mono fun x hx => hx.symm⟩

theorem fl2 : flowing 2 := ⟨by norm_num, by norm_num⟩

/-- The Borel map which reads the trace up to `T`. -/
def kap (V : Window) (T : ℝ) : Curve → Bool × Curve := (exists_kap fl2 V T).choose

theorem measurable_kap (V : Window) (T : ℝ) : Measurable (kap V T) := (exists_kap fl2 V T).choose_spec.1

/-- The reading is right for every ray stopped with the trace `c`. -/
def Kp (V : Window) (T : ℝ) (c : Curve) : Prop :=
  ∀ (e : PlaneRay) (S : ℝ), e.geometricTo S → e.prefixTo S = c → kap V T c = cut e S T

variable {F : WPField (sd 2).r → PlaneRay}

theorem ae_kap_plane (hF : PlaneVersion (sd 2) F) (θ : ℝ) (z : ℂ) (V : Window) (T : ℝ) :
    ∀ᵐ g ∂plaw (sd 2), Kp V T ((ray F θ z g).exitPath V) := by
  have h1 := ae_read (good fl2) hF z (θ * (sd 2).σ) (Q := fun x => kap V T (x.1.exitPath V) = cut x.1 (x.1.exitTime V) T)
    (exists_kap fl2 V T).choose_spec.2
  filter_upwards [h1, ae_ray fl2 hF θ z] with g h2 h3 e S he heS
  exact h2.trans (cut_eq T (h3.full.can.2 _).1 he heS.symm)

variable {U : Window} {m : ℂ → ℝ}

theorem ae_kap_one (hG : PlaneGraph (sd 2)) (z : ℂ) (θ : ℝ) (hU : Greenian U) (hm : Harmonic (points U) m)
    {a b : Finset (ℕ × ℕ)} (hP : Pr (cw a) (cw b)) (hI : insideCompactly (cw b) (around U z)) (T : ℝ) :
    ∀ᵐ h ∂gffLaw U m, Kp (cw a) T (lg fl2 hG (cw a) (cw b) (reduceField (sd 2).r
      (restrictField (cw b) (moveField (around U z) z (θ * (sd 2).σ) h)))) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 fl2
  have hr := N21_2.seed_r_pos (good fl2)
  let z' : Fin 2 → ℂ := fun _ => z
  let B : Fin 2 → Window := fun _ => cw b
  set O := uw z' B
  have hO : insideCompactly O U := inside_uw (z := z') (B := B) fun _ => hI
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hmap : ∀ w ∈ points (cw b), w + z ∈ points O := maps_uw z' B 0
  have hne : (points O).Nonempty := ⟨0 + z, hmap 0 (hP.2.2.2.1.2 (subset_closure hP.1))⟩
  have key : ∀ᵐ h ∂plaw (sd 2), Kp (cw a) T
      (lg fl2 hG (cw a) (cw b) (rd 2 (cw b) z (θ * (sd 2).σ) (N29_11Fin.pf 2 O h))) := by
    filter_upwards [ae_kap_plane hF θ z (cw a) T, ae_plane_local fl2 hG hF θ z] with h h1 h2
    have e : rd 2 (cw b) z (θ * (sd 2).σ) (N29_11Fin.pf 2 O h) =
        (nf (sd 2).r z (θ * (sd 2).σ) h).part (cw b) := by
      rw [part_nf hr]
      exact rd_pf fl2 hne le_top le_top (maps_top z) hmap h
    rw [e, h2 _ _ hP]; exact h1
  filter_upwards [ae_local fl2 hU hm hO hne (p := fun H => Kp (cw a) T
      (lg fl2 hG (cw a) (cw b) (rd 2 (cw b) z (θ * (sd 2).σ) H))) key] with h h1
  have e : rd 2 (cw b) z (θ * (sd 2).σ) (N29_11Fin.pf 2 O h) = reduceField (sd 2).r
      (restrictField (cw b) (moveField (around U z) z (θ * (sd 2).σ) h)) :=
    rd_pf fl2 hne hOU (subset_closure.trans hI.2) around_maps hmap h
  rwa [e] at h1

theorem ae_kap_proper (hG : PlaneGraph (sd 2)) (z : ℂ) (θ : ℝ) (hU : Greenian U) (hm : Harmonic (points U) m) (T : ℝ) :
    ∀ᵐ h ∂gffLaw U m, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around U z) →
      Kp (cw a) T (lg fl2 hG (cw a) (cw b) (reduceField (sd 2).r
        (restrictField (cw b) (moveField (around U z) z (θ * (sd 2).σ) h)))) := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases h : Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around U z)
  · exact (ae_kap_one hG z θ hU hm h.1 h.2 T).mono fun _ h1 _ _ => h1
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h

end IGBlueprint.Lib.N39_2Fin
