import IGBlueprint.Lib.N27_1Q4Loc

/-!
# Node 27.1, piece Q4: the exit ray in the plane

`plane_local`: given the plane field, the law of the stopped ray, turned back by the integer of the field on
`O`, is a function of the field on `O` modulo the period. `plane_given`: the exit ray in the plane has the
conditional law `rayKer`, the kernel of the proper windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q4

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_3K8
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N21_3Fin
open N21_2Fin (GivenL)

section Plane

variable {p : Seed} {V O : Window} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}

/-- The plane field on `O`, seen from `z`. -/
def fO (p : Seed) (z : ℂ) (θ : ℝ) (O : Window) (h : PlaneField) : Fld O :=
  restrictField O (moveField ⊤ z (θ * p.σ) h)

theorem measurable_fO : Measurable (fO p z θ O) :=
  (N25_2.measurable_restrictField le_top).comp (measurable_moveField fun _ _ => trivial)

theorem plane_local (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V))
    (hVO : insideCompactly V O) (hh : Measurable h) (hl : P.map h = (Background.plane p.r).law)
    (hs : RaySample (.plane p.r) p P z θ h γ) (hrg : ∀ᵐ x ∂P, Rg p ⊤ (γ x)) {C : Ω → RayPath}
    (hC : Measurable C)
    (hCe : ∀ᵐ x ∂P, C x = rayCode ((Ray.stop ⊤ V (γ x)).addIndex (-turnOf p.r O (fO p z θ O (h x)))))
    {D : Set RayPath} (hD : MeasurableSet D) :
    AEStronglyMeasurable[observed fun x => reduceField p.r (fO p z θ O (h x))]
      (cp (observed h) P (C ⁻¹' D)) P := by
  have hr : 0 < p.r := r_pos hp
  have h0O : (0 : ℂ) ∈ points O := hVO.2 (subset_closure h0)
  have hOn : (points O).Nonempty := ⟨0, h0O⟩
  set c := θ * p.σ with hc
  -- the window seen from the origin
  set O₀ : Window := around O (-z) with hO₀
  have m1 : ∀ w ∈ points O, w + z ∈ points O₀ := fun w hw => mem_around.2 (by rwa [add_neg_cancel_right])
  have m2 : ∀ w ∈ points O₀, w + -z ∈ points O := fun w hw => mem_around.1 hw
  have hz : z ∈ points O₀ := by have := m1 0 h0O; rwa [zero_add] at this
  have hne : (points O₀).Nonempty := ⟨z, hz⟩
  obtain ⟨W, hW⟩ := exists_wins hz
  obtain ⟨r, ⟨F⟩, hFr⟩ := exists_fd (b := .plane p.r) hp ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩ hh hl
  have hr' : r = p.r := hFr rfl
  subst hr'
  let q : Ω → Fld O₀ := fun x => (Background.plane p.r).gauge.localize O₀ (h x)
  let N : Ω → ℤ := fun x => -turnOf p.r O₀ (restrictField O₀ (h x))
  have hq : ∀ x, q x = shift (restrictField O₀ (h x)) (N x * p.r) := fun x => N25_2Pin.pin_turns hne hr _
  obtain ⟨hz', hγ, hs⟩ := hs
  obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hE := entLaws_of h21 hp
  obtain ⟨S, -, hS, -, hST⟩ := rayLoc_plane hp hE.pres hE.full hE.ray F hγ he hal hz hW (N := N) hq
  have le2 : sees (.plane p.r) h O₀ ≤ observed h := F.le O₀ le_top
  -- the class of the field on `O` gives the pinned field on the other window
  have le1 : sees (.plane p.r) h O₀ ≤ observed fun x => reduceField p.r (fO p z θ O (h x)) := by
    have e1 : q = fun x => (Gauge.turns p.r).pin (moveField O₀ (-z) (-c)
        (reduceField p.r (fO p z θ O (h x))).rep) := funext fun x => by
      have e2 : (reduceField p.r (fO p z θ O (h x))).rep = N25_2Pin.canon p.r (fO p z θ O (h x)) :=
        N25_2Pin.rep_reduce hOn hr _
      rw [e2]
      unfold N25_2Pin.canon
      rw [move_shift m2, N25_2Pin.pin_turns_shift hne hr]
      unfold fO
      rw [move_cut m1, move_inv m1 m2]; rfl
    have hm : Measurable fun u : ModField O p.r => (Gauge.turns p.r).pin (moveField O₀ (-z) (-c) u.rep) :=
      (N25_2Pin.measurable_pin_turns hne hr).comp ((measurable_moveField m2).comp
        (N29_1.measurable_rep_window hOn hr))
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨_, hm hB, ?_⟩
    show _ = q ⁻¹' B
    rw [e1]; rfl
  obtain ⟨k, hk⟩ := hW.cover (closure (points V)) hVO.1 hVc.closure (subset_closure h0)
    fun w hw => m1 w (hVO.2 hw)
  have hWk : insideCompactly (W k) ⊤ := ⟨hW.cpt k, subset_univ _⟩
  have hL := ((hS k).sup le2 hh.comap_le).cmp
  -- the difference of the two integers
  let l : Ω → ℤ := fun x => -turnOf p.r O (moveField O z c (q x))
  have hNl : ∀ x, N x + l x = -turnOf p.r O (fO p z θ O (h x)) := fun x => by
    show N x + -turnOf p.r O (moveField O z c (q x)) = _
    rw [hq x, move_shift m1, turnOf_shift hr hOn]
    unfold fO
    rw [move_cut m1]; ring
  have hCm : Measurable[Com (S k ⊔ sees (.plane p.r) h O₀) P] C := by
    refine measurable_com_congr (g := fun x => rayCode (cutRay V
      (((Ray.stop ⊤ (W k) (γ x)).addIndex (N x)).addIndex (l x)))) ?_ ?_
    · filter_upwards [hCe, hrg] with x x1 x2
      rw [x1, addIndex_addIndex, hNl x,
        cutRay_eq (N26_1Fin.good_addIndex (x2.adm_stop (hW.zero k) hWk).good _), N22_1Fin.exitRay_addIndex,
        x2.stop_stop h0 hWk (subset_closure.trans hk)]
    · have h1 : Measurable[Com (S k ⊔ sees (.plane p.r) h O₀) P] l := by
        refine Measurable.mono (?_ : Measurable[sees (.plane p.r) h O₀] _) (le_sup_right.trans le_com) le_rfl
        exact ((measurable_turnOf p.r O).comp ((measurable_moveField m1).comp (comap_measurable q))).neg
      exact measurable_rayCode.comp ((measurable_cutRay V).comp (measurable_addIndexP.comp (h1.prodMk (hST k))))
  exact (((locS_iff le2 hh.comap_le).1 hL).2 _ ⟨hC hD, hCm hD⟩).mono le1

omit [IsProbabilityMeasure P] in
/-- The stopped ray, turned back, is the base ray of the plane pair. -/
theorem base_read (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    (hs : RaySample (.plane p.r) p P z θ h γ) :
    GivenL P (fun x => reduceField p.r (fO p z θ O (h x)))
      (fun x => rayCode ((Ray.stop ⊤ V (γ x)).addIndex (-turnOf p.r O (fO p z θ O (h x))))) (baseKer hp V O) := by
  have := (pres hp).1
  have hr : 0 < p.r := r_pos hp
  have hOn : (points O).Nonempty := ⟨0, hVO.2 (subset_closure h0)⟩
  have hb := aemeasurable_base hp V O
  have h1 : GivenL (entrance p) (pr O) (base hp V O) (baseKer hp V O) :=
    N21_2Fin.givenL_of_map_eq (measurable_pr hp).aemeasurable hb
      (compProd_map_condDistrib (measurable_pr hp).aemeasurable hb).symm
  obtain ⟨-, hγ, hs⟩ := hs
  obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  have h2 := align_idx hp (pres hp) (ix_data hp)
  have h3 := (entLaws_of h21 hp).full
  rw [← he.2] at h1
  have h2' := ae_of_ae_map he.1 (by rw [he.2]; exact h2)
  have h3' := ae_of_ae_map he.1 (by rw [he.2]; exact h3)
  have key : ∀ (g : PlaneField), ∃ m : ℤ, g = shift (reduceField p.r g).rep (m * p.r) ∧
      restrictField O g = shift (restrictField O (reduceField p.r g).rep) (m * p.r) := fun g => by
    obtain ⟨m, hm⟩ := exists_turn_rep hr g
    refine ⟨m, hm, N25_2.fld_ext fun φ => ?_⟩
    have h7 := congrArg (fun g : PlaneField => g (asTest ⊤ φ)) hm
    simp only [N25_2Pin.shift_apply] at h7
    rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top, h7]
    congr 2
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply le_top φ w)
  refine (h1.of_map he.1).congr (ae_of_all _ fun x => ?_) ?_
  · obtain ⟨m, -, hm⟩ := key (moveField ⊤ z (θ * p.σ) (h x))
    show reduceField p.r (restrictField O (reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))).rep) = _
    unfold fO
    exact N25_2Pin.reduce_eq_iff.2 ⟨m, hm⟩
  · filter_upwards [h2', h3', hal] with x x1 x2 ⟨i, x3, x4⟩
    obtain ⟨m, hm, hm'⟩ := key (moveField ⊤ z (θ * p.σ) (h x))
    have h5 : i = ix hp (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))) + m :=
      x1 i m ((congrArg (fun g : PlaneField => ((e x).addIndex i).aligned p g) hm).mp x3)
    have h6 : turnOf p.r O (fO p z θ O (h x)) =
        turnOf p.r O (restrictField O (reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))).rep) + m := by
      unfold fO; rw [hm', turnOf_shift hr hOn]
    rw [x4, stop_plane x2 _ _ h0 hVO.1]
    show rayCode (cutRay V ((e x).addIndex _)) = _
    rw [cutRay_eq (N26_1Fin.good_addIndex x2.st.1 _)]
    have h7 : ib hp O (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))) =
        i + -turnOf p.r O (fO p z θ O (h x)) := by
      rw [h5, h6]
      show ix hp _ - turnOf p.r O _ = _
      ring
    exact congrArg (fun j => rayCode (((e x).addIndex j).exitRay V)) h7

/-- **The exit ray in the plane, given the field.** -/
theorem plane_given (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V))
    (hVO : insideCompactly V O) (hl : HasLawOn P h (Background.plane p.r).law)
    (hs : RaySample (.plane p.r) p P z θ h γ) :
    Given P h (fun x => rayCode (Ray.stop ⊤ V (γ x)))
      fun f => rayKer hp V O (restrictField O (moveField ⊤ z (θ * p.σ) f)) := by
  obtain ⟨h', hh, he⟩ := hl.1
  have hl' : P.map h' = (Background.plane p.r).law := (Measure.map_congr he.symm).trans hl.2
  have hs' := sample_congr hs he
  have hrg : ∀ᵐ x ∂P, Rg p ⊤ (γ x) := by
    obtain ⟨-, -, hs⟩ := hs
    obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
    have h3 := (entLaws_of h21 hp).full
    rw [← he.2] at h3
    filter_upwards [hal, ae_of_ae_map he.1 h3] with x ⟨i, _, hi⟩ hx
    rw [hi]; exact rg_plane hx i
  have h1 := base_read (V := V) (O := O) hp h0 hVO hs'
  have h2 := h1.congr Filter.EventuallyEq.rfl h1.mG.ae_eq_mk
  have hQ : Measurable fun f : PlaneField => reduceField p.r (fO p z θ O f) :=
    (measurable_reduceField p.r).comp measurable_fO
  have h3 := given_local hh hQ h1.mG.measurable_mk h2 fun D hD =>
    plane_local hp h0 hVc hVO hh hl' hs' hrg h1.mG.measurable_mk (h1.mG.ae_eq_mk.mono fun _ hx => hx.symm) hD
  have hT : Measurable fun q : PlaneField × RayPath => turnCode (turnOf p.r O (fO p z θ O q.1), q.2) :=
    measurable_turnCode.comp ((((measurable_turnOf p.r O).comp measurable_fO).comp
      measurable_fst).prodMk measurable_snd)
  have hK : ∀ f : PlaneField, ((baseKer hp V O).comap _ hQ f).map
      (fun c => turnCode (turnOf p.r O (fO p z θ O f), c)) =
        (rayKer hp V O).comap (fO p z θ O) measurable_fO f := fun f => by
    rw [Kernel.comap_apply, Kernel.comap_apply, rayKer_apply]
  have h4 := h3.output hT (ae_of_all _ fun x => hK (h' x))
  have h5 : GivenL P h (fun x => rayCode (Ray.stop ⊤ V (γ x)))
      ((rayKer hp V O).comap (fO p z θ O) measurable_fO) := by
    refine h4.congr he.symm ?_
    filter_upwards [h1.mG.ae_eq_mk, hrg] with x x1 x2
    have x3 : Ray.stop ⊤ V (γ x) ∈ Good := (x2.adm_stop h0 ⟨hVO.1, subset_univ _⟩).good
    show turnCode (turnOf p.r O (fO p z θ O (h' x)), h1.mG.mk _ x) = _
    rw [← x1, turnCode_eq (N26_1Fin.good_addIndex x3 _), addIndex_addIndex, neg_add_cancel, addIndex_zero']
  exact h5.given

end Plane

end IGBlueprint.Lib.N27_1Q4
