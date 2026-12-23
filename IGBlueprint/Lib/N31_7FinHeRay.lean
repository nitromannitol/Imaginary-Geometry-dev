import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N31_3FinOSLaw
import IGBlueprint.Lib.N31_1FinN5Loc
import IGBlueprint.Lib.N31_3FinDet
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N30_5FinFamRun
import IGBlueprint.Lib.N30_4FinJoiClosed
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph

/-!
# Node 31.7, step 4: tools

* `ray_eq`: a sample of the ray in a proper domain is the fixed function of the field (from `ray_known`).
* `shift_of_code`: two regular rays with the same geometry differ by one shift of the index.
* `seen_eq_sn`: what is seen at the exit from a disc is the piece of the ray up to the exit time.
* `wr`: the run which stops every ray at the exit from its window; it is geometric (`wr_geo`), its record does not see shifts
  of the index (`wr_Z`), and rays in one component have equal shifts (`wr_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N28_2Fin (encR decR measurable_encR decR_encR move_back restrict_self maps_around
  measurable_moveField)
open IGBlueprint.Lib.N30_2Rec (rep1)
open IGBlueprint.Lib.N30_3Fin (snocRun)
open IGBlueprint.Lib.N30_3FinAdv (xt xt_eq lvl lvl_spec trace_stop)
open IGBlueprint.Lib.N30_4Fin (Geo)
open IGBlueprint.Lib.N30_4FinJoi (Sn sn_level Kn rd_exit idx Mr opt_eq J_sub rel_ord)
open IGBlueprint.Lib.N30_5FinFam (lb')

section Known

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k θ : ℝ} {z : ℂ}

/-- **Every sample of the ray is the same function of the field.** -/
theorem ray_eq (hk : flowing k) (hm : properMean U m) {G : Fld U → Ray} (hG : Measurable G)
    (hs0 : RaySample (.proper U m) (sd k) (gffLaw U m) z θ id G) {h : Ω → Fld U} {γ : Ω → Ray}
    (hh : HasLawOn P h (gffLaw U m)) (hs : RaySample (.proper U m) (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, γ x = G (h x) := by
  set c := θ * (sd k).σ with hc
  let N : Fld (around U z) → Fld U := moveField U (-z) (-c)
  have hN : Measurable N := measurable_moveField maps_around
  have hNM : ∀ f : Fld U, N (moveField (around U z) z c f) = f := fun f => by
    show moveField U (-z) (-c) _ = f
    rw [move_back le_rfl, restrict_self]
  have l0 := N31_3Fin.sample_law hm hs0
  have l1 := N31_3Fin.sample_law hm hs
  have hD : MeasurableSet {q : Ray × Fld (around U z) | encR q.1 = encR (G (N q.2))} :=
    measurableSet_eq_fun (measurable_encR.comp measurable_fst)
      (measurable_encR.comp (hG.comp (hN.comp measurable_snd)))
  have h0 : ∀ᵐ q ∂maximal (sd k) (around U z) (fun w => m (w + z) + θ * (sd k).σ),
      q ∈ {q : Ray × Fld (around U z) | encR q.1 = encR (G (N q.2))} := by
    rw [← l0.2]
    refine (ae_map_iff l0.1 hD).2 (ae_of_all _ fun f => ?_)
    show encR (G f) = encR (G (N (moveField (around U z) z c f)))
    rw [hNM]
  rw [← l1.2] at h0
  have r0 := N31_3Fin.sample_rg hk hm hs0
  rw [← hh.2] at r0
  filter_upwards [ae_of_ae_map l1.1 h0, N31_3Fin.sample_rg hk hm hs, ae_of_ae_map hh.1 r0] with x h1 h2 h3
  have h4 : encR (γ x) = encR (G (N (moveField (around U z) z c (h x)))) := h1
  rw [hNM] at h4
  rw [← decR_encR fun n => (h2.adm n).good, h4, decR_encR fun n => (h3.adm n).good]

/-- Almost surely all levels of the ray are passive. -/
theorem ae_pas (hk : flowing k) (hm : properMean U m) {h : Ω → Fld U} {γ : Ω → Ray}
    (hs : RaySample (.proper U m) (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, (γ x n).passiveTo ((γ x n).exitTime (exhauster (around U z) n)) := by
  have hD := N31_3Fin.sample_data hm hs
  have l1 := N31_3Fin.sample_law hm hs
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hD
  refine ae_all_iff.2 fun n => ?_
  have h1 := N31_3Fin.passive_exit hk hD (hE.ex.1 n).1
  rw [← (hE.max.2.2 n).2] at h1
  have h2 := ae_of_ae_map (hE.max.2.2 n).1 h1
  rw [← l1.2] at h2
  exact ae_of_ae_map l1.1 h2

end Known

section Path

variable {p : Seed} {U V W : Window} {g g' : Ray} {z o : ℂ} {R : ℝ}

/-- **Two rays with the same geometry differ by one shift of the index.** -/
theorem shift_of_code (h : Rg p V g) (h' : Rg p V g') (hp : ∀ n, (g n).passiveTo ((g n).exitTime (exhauster V n)))
    (hp' : ∀ n, (g' n).passiveTo ((g' n).exitTime (exhauster V n))) (hz : Ray.code V g = Ray.code V g') :
    ∃ j : ℤ, g' = g.addIndex j := by
  refine N43_1Fin.shift_of_bare h h' fun n => ?_
  have a := h.adm n
  have a' := h'.adm n
  obtain ⟨hT, i, hi⟩ := N26_1Fin.past_unique a.good a'.good (a.geometricTo_le le_rfl) (a'.geometricTo_le le_rfl)
    (hp n) (hp' n) (congrFun hz n)
  set T := (g n).exitTime (exhauster V n) with hTd
  have hU : ∀ s ≤ T, (g' n).U s = (g n).U s + i * fullTurn := fun s hs => (hi.U hs).symm
  have h1 : fracTurn ((g' n).U T) = fracTurn ((g n).U T) := by
    rw [hU T le_rfl]; exact N30_2Meas.fracTurn_add_int _ _
  have e1 : N26_1Fin.bare (exhauster V n) (g n) = ⟨fun s => fracTurn ((g n).U T) + ((g n).U (min s T) - (g n).U T),
    (g n).X ∘ min T, (g n).η ∘ min T⟩ := rfl
  have e2 : N26_1Fin.bare (exhauster V n) (g' n) = ⟨fun s => fracTurn ((g' n).U T) + ((g' n).U (min s T) - (g' n).U T),
    (g' n).X ∘ min T, (g' n).η ∘ min T⟩ := by
    unfold N26_1Fin.bare; rw [← hT]; rfl
  rw [e1, e2, h1]
  congr 1
  · funext s
    rw [hU _ (min_le_right s T), hU T le_rfl]; ring
  · funext s; exact hi.X (min_le_left T s)
  · funext s; exact hi.η (min_le_left T s)

/-- **What is seen at the exit from the disc.** -/
theorem seen_eq_sn (h : Rg p (around U z) g) (hW : exitWindow (ballWin (o - z) R) (around U z)) :
    seen U o R z g = Sn U z g (xt (around U z) (ballWin (o - z) R) g) := by
  set W := ballWin (o - z) R with hWd
  have ha := h.adm_stop hW.1 hW.2.2
  have hle : xt (around U z) W g ≤ Ray.endTime (around U z) g (lvl (around U z) W) :=
    (h.adm _).le_exit hW.1 (lvl_spec h hW)
  rw [sn_level h hle, trace_stop h hW hle le_rfl]
  unfold seen
  rw [show ((Ray.stop (around U z) W g).exitPath W).finiteTrace =
    (Ray.stop (around U z) W g).trace ((Ray.stop (around U z) W g).exitTime W) from
      N26_1Fin.finiteTrace_prefix (ha.geometricTo_le le_rfl), xt_eq h hW]

theorem xt_addIndex (j : ℤ) : xt V W (g.addIndex j) = xt V W g := rfl

end Path

section Run

variable {n : ℕ} [NeZero n] {Ω : Type} {d : Survey n}

/-- **The run which stops the rays at the exits from their windows.** The request `l` belongs to the ray `l % n`. -/
def wr (d : Survey n) (W : Fin n → Window) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (k : ℕ) : SurveyRun d k Ω :=
  ⟨h, γ, fun x l => ⟨lb' n l, .cut (xt (around d.b.U (d.z (lb' n l))) (W (lb' n l)) (γ x (lb' n l))), false⟩⟩

variable {W : Fin n → Window} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {x : Ω}

theorem wr_succ (k : ℕ) : wr d W h γ (k + 1) = snocRun (wr d W h γ k) (fun _ => lb' n k)
    fun x => .cut (xt (around d.b.U (d.z (lb' n k))) (W (lb' n k)) (γ x (lb' n k))) := by
  unfold snocRun
  refine congrArg (SurveyRun.mk h γ) (funext fun x => funext fun l => ?_)
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem wr_geo [MeasurableSpace Ω] {P : Measure Ω} (hs : d.samples P h γ)
    (hW : ∀ i, exitWindow (W i) (around d.b.U (d.z i))) : ∀ k, Geo P (wr d W h γ k)
  | 0 => ⟨hs, ⟨aemeasurable_pi_iff.2 fun j => j.elim0, fun j => j.elim0⟩, ae_of_all _ fun _ j => j.elim0⟩
  | k + 1 => by
    have ih := wr_geo hs hW k
    rw [wr_succ]
    have hrg := (N30_2FinG.ae_rays hs).2
    refine Kn.geo ih ⟨⟨ih.meas, fun _ => lb' n k, measurable_const, ae_of_all _ fun _ => rfl⟩,
      (N30_3FinTd.Rd.const False).congr (ae_of_all _ fun x => ?_), fun t => ?_, ae_of_all _ fun x => by simp, ?_⟩
    · show False ↔ RayCut.cut _ = .seed
      simp
    · refine (rd_exit (r := wr d W h γ k) (l := fun _ => lb' n k) (W := fun _ i => W i) hrg (fun _ i => hW i) 0 t).congr
        (ae_of_all _ fun x => ?_)
      show xt _ _ _ ≤ t ↔ N30_3FinAdv.Bef (.cut _) t
      simp [N30_3FinAdv.Bef, N30_2Meas.tcv]
      rfl
    · filter_upwards [hrg] with x hx
      exact ⟨_, ((hx (lb' n k)).adm _).le_exit (hW _).1 (lvl_spec (hx (lb' n k)) (hW _))⟩

/-- The index at the cut moves with the shift. -/
theorem wr_idx {k : ℕ} {x y : Ω} {j : Fin n → ℤ} (hj : ∀ i, γ y i = (γ x i).addIndex (j i)) (l : Fin k) :
    idx (wr d W h γ k) y l = idx (wr d W h γ k) x l + j (lb' n l) := by
  show Request.index ⟨lb' n l, .cut (xt _ _ (γ y (lb' n l))), false⟩ d.b.U d.z (γ y) =
    Request.index ⟨lb' n l, .cut (xt _ _ (γ x (lb' n l))), false⟩ d.b.U d.z (γ x) + _
  unfold Request.index RayCut.index
  simp only [hj]
  exact N26_1Fin.index_addIndex _ _ _

/-- **The record does not see shifts of the index.** -/
theorem wr_Z {k : ℕ} {x y : Ω} {j : Fin n → ℤ} (hj : ∀ i, γ y i = (γ x i).addIndex (j i)) :
    (wr d W h γ k).Z y = (wr d W h γ k).Z x := by
  rw [N30_3FinTd.Z_eq, N30_3FinTd.Z_eq]
  congr 1
  funext l
  have h1 : xt (around d.b.U (d.z (lb' n l))) (W (lb' n l)) (γ y (lb' n l)) =
      xt (around d.b.U (d.z (lb' n l))) (W (lb' n l)) (γ x (lb' n l)) := by rw [hj]; rfl
  have h2 := wr_idx (W := W) (h := h) (d := d) hj l
  refine Prod.ext rfl (Prod.ext (congrArg RayCut.cut h1) (Prod.ext rfl ?_))
  show Ray.addIndex (RayCut.sample (γ y (lb' n l)) (.cut (xt _ _ (γ y (lb' n l))))) (-idx (wr d W h γ k) y l) =
    Ray.addIndex (RayCut.sample (γ x (lb' n l)) (.cut (xt _ _ (γ x (lb' n l))))) (-idx (wr d W h γ k) x l)
  rw [h1, h2, hj]
  have h3 : ∀ (g : Ray) (t : ℝ) (i : ℤ), RayCut.sample (g.addIndex i) (.cut t) = (RayCut.sample g (.cut t)).addIndex i :=
    fun _ _ _ => rfl
  rw [h3, N30_2Rec.ray_addIndex_addIndex]
  congr 1
  ring

theorem wr_piece (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (l : Fin n) {o : ℂ} {R : ℝ}
    (hl : W l = ballWin (o - d.z l) R) (hW : exitWindow (W l) (around d.b.U (d.z l))) :
    (wr d W h γ n).pieces x l = seen d.b.U o R (d.z l) (γ x l) := by
  rw [hl] at hW
  rw [seen_eq_sn (hg l) hW, ← hl]
  have h1 : (wr d W h γ n).active x l := by show RayCut.cut _ ≠ .seed; simp
  have h2 : (wr d W h γ n).pieces x l = Sn d.b.U (d.z (lb' n l)) (γ x (lb' n l))
      (xt (around d.b.U (d.z (lb' n l))) (W (lb' n l)) (γ x (lb' n l))) := ite_eq_left h1
  rw [h2, N30_5FinFam.lb_lt]

/-- **Two rays in one component shift by the same integer**, if the relative integers agree. -/
theorem wr_shift {x y : Ω} {j : Fin n → ℤ} (hj : ∀ i, γ y i = (γ x i).addIndex (j i))
    (hM : Mr (wr d W h γ n) x = Mr (wr d W h γ n) y) {i i' : Fin n} (hs : (wr d W h γ n).sameComponent x i i') :
    j i = j i' := by
  obtain ⟨h1, h2⟩ := opt_eq (congrFun (congrFun hM i) i')
  have hs' := h1.1 hs
  have h3 := h2 hs
  rw [J_sub hs.1 hs.2.1, J_sub hs'.1 hs'.2.1, wr_idx hj i, wr_idx hj i', N30_5FinFam.lb_lt, N30_5FinFam.lb_lt] at h3
  linarith

/-- One function reads the relative integers of the run from its record. -/
theorem wr_read [MeasurableSpace Ω] {P : Measure Ω} (ho : d.ordinary) (hs : d.samples P h γ)
    (hW : ∀ i, exitWindow (W i) (around d.b.U (d.z i))) : ∃ F : Reports n → Fin n → Fin n → Option ℤ,
    ∀ᵐ x ∂P, F ((wr d W h γ n).Z x) = Mr (wr d W h γ n) x ∧ N30_4Fin.Reg (wr d W h γ n) x := by
  have hgeo := wr_geo hs hW n
  obtain ⟨-, F, -, hFe⟩ := rel_ord ho n _ hgeo
  refine ⟨F, ?_⟩
  filter_upwards [hFe, N30_4Fin.ae_reg hgeo.fit] with x h1 h2
  exact ⟨h1, h2⟩

end Run

end IGBlueprint.Lib.N31_7Fin
