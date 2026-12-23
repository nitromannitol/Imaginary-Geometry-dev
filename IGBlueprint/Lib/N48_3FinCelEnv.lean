import IGBlueprint.Lib.N48_3FinCelPln
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N48_4FinOkk
import IGBlueprint.Lib.N48_2FinMsr
import IGBlueprint.Lib.N48_2FinBnt

/-!
# Node 48.3, the last clause: the plane scene at almost every field

`EQ`: the mark `q a` is in the disk of `q i`, off the piece up to `q m`, and in a detached component. `cel_ae`: there the chart `Tq`, the argument `Aq`
and the field `Fq` satisfy the last clause of 48.3, without the condition on the scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp Fit prj arl)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' bas fit_len)
open IGBlueprint.Lib.N48_1Fin (pairG Turn turn_ae ctr_two lensEq_of)
open IGBlueprint.Lib.N48_2Fin (Env Sc Dm lb lE gG cB EE AA Dw dw_points c₁ turn_sec)

local notation "I" => unitInterval

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The disk of the mark `m` which contains `q a`, for the exchanged colors. -/
abbrev lQ (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m a : ℕ) (h : PlaneField) : Lens := len (dual K) (q a) q L R m (swp (dual K) h)

/-- The label of the mark `m`. -/
abbrev lq (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℂ := lb (lE K b q L R i h) (q i) (q m)

/-- The chart. -/
def Tq (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) : SphereMap :=
  Swc.Tm (lE K b q L R i h) (lQ K q L R m a h) (q i) (q m)

/-- The difference of the sheets. -/
def nq (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℤ := (R m h).groundIndex - (L i h).groundIndex - 1

/-- The argument of the derivative of the chart. -/
def Aq (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) (w : ℂ) : ℝ :=
  if w ∈ H then Al (lE K b q L R i h) (lQ K q L R m a h) (localCoord (Tq K b q L R i m a h)) (nq L R i m h) w else 0

/-- The field in the chart. -/
def Fq (K : ℝ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (m a : ℕ) (h : PlaneField) : HField := -rw' (dual K) (q a) q L R m (swp (dual K) h)

/-- The mark `q a` is in a detached component. -/
def EQ (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) : Set PlaneField :=
  {h | h ∈ EE K b q L R i m ∧ h ∈ EE K b q L R i a ∧ swp (dual K) h ∈ act (dual K) (q a) q m ∧ q a ∉ points (Dw K G b q L R i m h)}

/-- The last clause at one field, without the condition on the scale. -/
structure Cel (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m a : ℕ) (h : PlaneField) : Prop where
  det : (AA K G b q L R i m h).detachedAt (lq K b q L R i a h)
  chart : ChordChart (Tq K b q L R i m a h) ((AA K G b q L R i m h).offCell (lq K b q L R i a h))
    ((cB K G b q L R i h).inBlock ((AA K G b q L R i m h).offCell (lq K b q L R i a h))).start
    ((cB K G b q L R i h).inBlock ((AA K G b q L R i m h).offCell (lq K b q L R i a h))).finish
  lift : Lift H (localCoord (Tq K b q L R i m a h)) (Aq K b q L R i m a h)
  field : coordField hWin (localCoord (Tq K b q L R i m a h)) (Aq K b q L R i m a h) (chi K) (gG K b q L R i h) = Fq K q L R m a h
  block : (cB K G b q L R i h).inBlock ((AA K G b q L R i m h).offCell (lq K b q L R i a h)) = (G (Fq K q L R m a h)).map (Tq K b q L R i m a h)
  sub : points ((lQ K q L R m a h).window (q m)) ⊆ points ((lE K b q L R i h).window (q i))
  mem : q a ∈ points ((lQ K q L R m a h).window (q m))
  fit : Fit (dual K) (L m (swp (dual K) h)) (R m (swp (dual K) h)) (lQ K q L R m a h)
  comp : IsComp (points ((ctr (dual K) h).openSide (q m) .left)) (points ((lQ K q L R m a h).window (q m)))
  iff : ∀ p ∈ half, value ((lE K b q L R i h).chartAt (q i) (exchange p)) ∈ points ((lQ K q L R m a h).window (q m)) ↔
    p ∈ (AA K G b q L R i m h).offCell (lq K b q L R i a h)
  rel : ∀ w ∈ H, localCoord (Tq K b q L R i m a h) w ∈ H ∧
    prj (lE K b q L R i h) (q i) (-(localCoord (Tq K b q L R i m a h) w)⁻¹) = prj (lQ K q L R m a h) (q m) w
  conf : SupercriticalConformalCovariance.IsConformalBijection (localCoord ((lE K b q L R i h).chartAt (q i))) H (points ((lE K b q L R i h).window (q i)))
  val : (lE K b q L R i h).valid
  val' : (lQ K q L R m a h).valid

variable (E : Env K G F q L R)
include E

/-- The scene at almost every field. -/
theorem swc_all (hP : Proj K G) (b i : ℕ) (hi : q i = 0) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m → ∃ Q,
    Swc (dual K) q (q b) (L · h) (R · h) (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) i m
      (lE K b q L R i h) (cB K G b q L R i h) (N48_4Fin.chr K (gG K b q L R i h)) Q (lq K b q L R i m h) := by
  have B := E.base b
  have hms := (measurable_swp E.flow).aemeasurable (μ := plaw (sd (dual K)))
  have o1 := B.geo
  rw [← law_swp E.flow] at o1
  have o2 := ae_of_ae_map hms o1
  have o3 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, Turn (dual K) (q m) (L m) (R m) h := ae_all_iff.2 fun m => turn_ae E.flow (B.left m).2 (B.right m).2
  have o4 := o3
  rw [← law_swp E.flow] at o4
  have o5 := ae_of_ae_map hms o4
  have p1 := lensEq_of E.nar.1 E.fill.cont (q i) (L i) (R i) ⟨(B.left i).2, (B.right i).2⟩
  have hOk : ∀ᵐ g ∂JJ K, N48_4Fin.Okk K G g := N48_4Fin.okk_ae E.nar (hP.and (endStep K G E.nar E.fill))
  filter_upwards [E.sc_all b i, o2, o3, o5, p1, B.geo, ae_imp_of_ae_restrict (E.ae_gG b i hOk)] with h S g2 t1 t2 e1 g1 ok m hm
  obtain ⟨⟨Q, hQ⟩, -⟩ := ok hm.1
  refine ⟨Q, S m hm, E.wide, hi, g2, fun a => congrArg points (t1 a).opn, ?_, ?_, (t1 i).right, ?_, hQ⟩
  · have := (t2 i).opn
    rw [ctr_two E.flow] at this
    exact congrArg points this.symm
  · obtain ⟨A, A', N, a1, a2, a3, a4, -⟩ := (t1 i).walls
    exact ⟨A, A', N, a1, a2, a3, a4⟩
  · have e2 : (lE K b q L R i h).traversalOf (q i) ((ctr (dual K) h).side (q i) .right) = G (-rw' (dual K) (q b) q L R i h) := e1 _ (S m hm).fit
    rw [e2]; exact N48_1Fin.pair_in K G _

omit E in
/-- The half-plane is visited densely by the filling of a disk. -/
theorem fill_dns {A : Curve} (hd : ∃ z, inHalf z ∧ A.denseVisits z) : ∀ s s' : I, s < s' → ∃ r, s < r ∧ r < s' ∧ A.run r ∈ half := by
  obtain ⟨z, hz, hdv⟩ := hd
  intro s s' hs
  obtain ⟨m, m1, m2⟩ := exists_between (show (s : ℝ) < s' from hs)
  obtain ⟨_, h3, ⟨i, rfl⟩⟩ := mem_closure_iff.1 (hdv.2 ⟨by linarith [s.2.1], by linarith [s'.2.2]⟩) (Ioo (s : ℝ) s') isOpen_Ioo ⟨m1, m2⟩
  have h4 := N36_2Fin.first_mem (hdv.1 i)
  refine ⟨⟨_, h4.1⟩, h3.1, h3.2, ?_⟩
  show A.run (A.firstTime {pt (z i)}) ∈ half
  rw [h4.2]
  exact ⟨_, hz.1.1 (mem_range_self i), rfl⟩

/-- **The last clause at almost every field, without the condition on the scale.** -/
theorem cel_ae (hP : Proj K G) (b i : ℕ) (hi : q i = 0) (m a : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EQ K G b q L R i m a → Cel K G b q L R i m a h := by
  have B := E.base b
  have hms := (measurable_swp E.flow).aemeasurable (μ := plaw (sd (dual K)))
  have p1 := lensEq_of E.nar.1 E.fill.cont (q m) (L m) (R m) ⟨(B.left m).2, (B.right m).2⟩
  obtain ⟨z, hz⟩ := N48_1Fin.exists_inHalf
  have p2 := ae_imp_of_ae_restrict (E.ae_gG a m (to_pair E.nar (E.fill.dense z hz)))
  have p3 := p1.and p2
  rw [← law_swp E.flow] at p3
  filter_upwards [swc_all E hP b i hi, ae_of_ae_map hms p3, E.good m, E.turn m] with h S0 ⟨e1, e2⟩ g t ⟨hm, ha, hs, hd⟩
  obtain ⟨Q, S⟩ := S0 m hm
  have hF := fit_len (N36_2Fin.site S.sites a) S.geo' hs
  have hmem := (N34_5Fin.mark_lens (N36_2Fin.site S.sites a) S.geo' hs).2
  have hd' : q a ∉ Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) := by rw [← dw_points S.toSc hm]; exact hd
  have hao : q a ∈ points ((ctr (dual K) h).openSide (q m) .left) := by
    rw [← S.opn]; exact (S.geo'.prj_act (N36_2Fin.site S.sites a) m).1 hs
  have e3 : (lQ K q L R m a h).traversalOf (q m) ((ctr (dual K) (swp (dual K) h)).side (q m) .right) = G (Fq K q L R m a h) := e1 _ hF
  have e4 := e2 hs
  rw [show reverseSigned K (gG K a q L R m (swp (dual K) h)) = Fq K q L R m a h from N48_1Fin.rev_in K _] at e4
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.block hF.1 hmem ⟨ha.2, hao⟩ hd' (by rw [e3]; exact fill_dns ⟨z, hz, e4⟩)
  have hv := S.walls.1.1
  have hv' := hF.1.1.1
  have heq : EqOn (Aq K b q L R i m a h) (Al (lE K b q L R i h) (lQ K q L R m a h) (localCoord (Tq K b q L R i m a h)) (nq L R i m h)) H :=
    fun w hw => ite_eq_left hw
  have hl := al_lift hv hv' c5 c7 c8 (nq L R i m h)
  have hin' := (N43_5Fin.conf_of_ext (N36_2Fin.disk_data S.geo' hF.1).1).2.injOn.congr fun w hw => N48_2Fin.prj_eq hv' hw
  have hcp : IsComp (points ((ctr (dual K) h).openSide (q m) .left)) (points ((lQ K q L R m a h).window (q m))) := by
    rw [← S.opn]; exact S.geo'.prj_comp m hF.1
  refine ⟨(S.det_dom ⟨ha.2, hao⟩).2 hd', c2, ⟨hl.1.congr heq, fun w hw => by rw [heq hw]; exact hl.2 w hw⟩, ?_, by rw [← e3]; exact c3, c1, hmem, hF, hcp, c4,
    fun w hw => ⟨c7 hw, c8 w hw⟩, S.conf, hv, hv'⟩
  have h1 := fld_eq E.pos hv hv' ((S.conf.2.injOn).congr fun w hw => N48_2Fin.prj_eq hv hw) hin' c5 c6 c7 c8 (nq L R i m h) (sec (dual K) L i h)
  have h2 : coordField hWin (localCoord (Tq K b q L R i m a h)) (Aq K b q L R i m a h) (chi K) (gG K b q L R i h) =
      coordField hWin (localCoord (Tq K b q L R i m a h)) (Al (lE K b q L R i h) (lQ K q L R m a h) (localCoord (Tq K b q L R i m a h)) (nq L R i m h)) (chi K) (gG K b q L R i h) := by
    unfold coordField
    exact N14_1.pullAdd_congrOn (V := hWin) (fun _ _ => rfl) (fun w hw => by show _ * _ = _ * _; rw [heq hw]) _
  rw [h2]
  refine h1.trans ?_
  show _ = -((lQ K q L R m a h).unsigned (dual K) (q m) (wallSection (dual K) (L m) id (swp (dual K) h)))
  rw [turn_sec g t]
  congr 2
  show shift (shift h (((L i h).groundIndex : ℝ) * (sd (dual K)).r)) _ = _
  rw [N25_2Pin.shift_shift, show period (dual K) = (sd (dual K)).r from (N29_11Fin.sd_r E.flow).symm]
  congr 1
  unfold nq; push_cast; ring

/-- **A detached mark is in the event.** -/
theorem eq_ae (hP : Proj K G) (b i : ℕ) (hi : q i = 0) (m : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EE K b q L R i m → ∀ a, h ∈ EE K b q L R i a →
    (AA K G b q L R i m h).detachedAt (lq K b q L R i a h) → h ∈ EQ K G b q L R i m a := by
  filter_upwards [swc_all E hP b i hi] with h S0 hm a ha hd
  obtain ⟨Q, S⟩ := S0 m hm
  obtain ⟨h1, h2⟩ := N48_2Fin.lb_spec S.ext ha.2
  have h3 := (S.off_iff h1).1 hd.1.2
  rw [N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H h1), S.at_pt (N48_2Fin.inv_H h1)] at h2
  rw [OnePoint.coe_injective h2] at h3
  refine ⟨hm, ha, S.later h3, ?_⟩
  rw [dw_points S.toSc hm]
  exact (S.det_dom ⟨ha.2, h3⟩).1 hd

end IGBlueprint.Lib.N48_3Fin
