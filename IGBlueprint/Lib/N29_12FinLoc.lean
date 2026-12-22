import IGBlueprint.Lib.N29_11FinTrans

/-!
# Node 29.12: the start of an ordinary ray only depends on the field near its past

`start_same`: two plane fields which agree up to the period in a window have the same ray from a
seed as long as this ray stays in the window. `start_proper`: the same for a ray of a proper field
and a ray of a plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

theorem fc_symm {U : Window} {r : ℝ} {h h' : Fld U} (H : fieldCongr r h h') : fieldCongr r h' h :=
  (N25_2Pin.fieldCongr_equivalence r).symm H

theorem fc_trans {U : Window} {r : ℝ} {h h' h'' : Fld U} (H : fieldCongr r h h')
    (H' : fieldCongr r h' h'') : fieldCongr r h h'' :=
  (N25_2Pin.fieldCongr_equivalence r).trans H H'

theorem fc_refl {U : Window} (r : ℝ) (h : Fld U) : fieldCongr r h h :=
  (N25_2Pin.fieldCongr_equivalence r).refl h

theorem restrict_shift {U V : Window} (hV : V ≤ U) (h : Fld U) (c : ℝ) :
    restrictField V (shift h c) = shift (restrictField V h) c := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.restrictField_eq hV, InteractingSLE.GFF.restrictDist_apply, N25_2Pin.shift_apply,
    N25_2Pin.shift_apply, N25_2.restrictField_eq hV, InteractingSLE.GFF.restrictDist_apply]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun v => congrFun (InteractingSLE.GFF.coe_testIncl hV φ) v)

theorem move_shift {U W : Window} {z : ℂ} {c : ℝ} (hW : ∀ w ∈ points W, w + z ∈ points U)
    (h : Fld U) (d : ℝ) : moveField W z c (shift h d) = shift (moveField W z c h) d := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hW, N25_2Pin.shift_apply, N25_2Pin.shift_apply, moveField_apply hW, mass_bk]
  ring

theorem fc_restrict {U V : Window} (hV : V ≤ U) {r : ℝ} {h h' : Fld U} (H : fieldCongr r h h') :
    fieldCongr r (restrictField V h) (restrictField V h') := by
  obtain ⟨j, rfl⟩ := H
  exact ⟨j, restrict_shift hV h _⟩

theorem fc_move {U W : Window} {z : ℂ} {c r : ℝ} (hW : ∀ w ∈ points W, w + z ∈ points U)
    {h h' : Fld U} (H : fieldCongr r h h') :
    reduceField r (moveField W z c h) = reduceField r (moveField W z c h') := by
  obtain ⟨j, rfl⟩ := H
  rw [move_shift hW, reduce_shift_int]

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ}

/-- The local field of a plane field, from its restriction to a window. -/
theorem part_eq (hk : flowing k) {N W : Window} (hW : ∀ w ∈ points W, w + z ∈ points N) (c : ℝ)
    (g : PlaneField) : (nf (sd k).r z c g).part W =
      reduceField (sd k).r (moveField W z c (restrictField N g)) := by
  rw [part_nf (N21_2.seed_r_pos (good hk)), ← move_restrict le_top le_top (maps_top z) hW]

theorem part_congr (hk : flowing k) {N W : Window} (hW : ∀ w ∈ points W, w + z ∈ points N) (c : ℝ)
    {g g' : PlaneField} (H : fieldCongr (sd k).r (restrictField N g) (restrictField N g')) :
    (nf (sd k).r z c g).part W = (nf (sd k).r z c g').part W := by
  rw [part_eq hk hW, part_eq hk hW, fc_move hW H]

/-- The ray from `z` is nice and is read by the local graph maps. -/
structure Rd (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (θ : ℝ)
    (z : ℂ) (g : PlaneField) : Prop where
  nice : Nice (ray F θ z g)
  read : ∀ a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((nf (sd k).r z (θ * (sd k).σ) g).part (cw b)) =
        (ray F θ z g).exitPath (cw a)

variable {hk : flowing k} {hG : PlaneGraph (sd k)}

theorem Rd.ridge {g : PlaneField} (h : Rd hk hG F θ z g) : Ridge (ln F θ z g) z := h.nice.ridge z

theorem ae_rd (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ)
    (z : ℂ) : ∀ᵐ g ∂plaw (sd k), Rd hk hG F θ z g := by
  filter_upwards [ae_ray hk hF θ z, ae_plane_local hk hG hF θ z] with g h1 h2 using ⟨h1, h2⟩

/-- Windows around the past of a plane ray. -/
theorem windows {e : PlaneRay} (h : Nice e) {N : Set ℂ} (hN : IsOpen N) (h0 : (0 : ℂ) ∈ N) {t : ℝ}
    (ht : ∀ q ≤ t, e.η q ∈ N) : ∃ a b, Pr (cw a) (cw b) ∧ closure (points (cw b)) ⊆ N ∧
      t < e.exitTime (cw a) := by
  have hK : e.trace t ⊆ N := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact h0
    · exact ht q hq
  have hcpt : IsCompact (e.trace t) := N26_3Fin.compact_trace h.full.st t
  have h1 : Tendsto e.η atBot (𝓝 0) := Starts.tendsto h.full.st
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw hcpt (connected_trace h1 h.cont t) hN hK
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure hN ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (mem_insert _ _)
  refine ⟨a, b, ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩, hb3, ?_⟩
  have h2 : Tendsto e.η atTop (Bornology.cobounded ℂ) := h.top
  obtain ⟨s, hs⟩ : ∃ s, e.η s ∉ points (cw a) := by
    have hb : Bornology.IsBounded (points (cw a)) := (compact_cw a).isBounded.subset subset_closure
    exact (h2.eventually (Bornology.isBounded_def.1 hb)).exists
  have hout : e.η (e.exitTime (cw a)) ∉ points (cw a) :=
    (leaves_of h0a h1 h.cont ⟨s, hs⟩).1
  by_contra hcon
  exact hout (ha1 (mem_insert_of_mem _ ⟨_, not_lt.1 hcon, rfl⟩))

/-- **The start of a ray is read from the field near its past.** -/
theorem start_same {g g' : PlaneField} (h : Rd hk hG F θ z g) (h' : Rd hk hG F θ z g') {N : Window}
    (hN : fieldCongr (sd k).r (restrictField N g) (restrictField N g')) (hz : z ∈ points N) {t : ℝ}
    (ht : ∀ q ≤ t, ln F θ z g q ∈ points N) :
    ∃ T T' : ℝ, t < T ∧ ∃ e : Iic T ≃o Iic T', ∀ r : Iic T, ln F θ z g' (e r : ℝ) = ln F θ z g (r : ℝ) := by
  obtain ⟨a, b, hP, hb, hT⟩ := windows h.nice (N := {w | w + z ∈ points N})
    (N.isOpen.preimage (continuous_id.add continuous_const)) (by simpa using hz) ht
  have h1 := h.read a b hP
  rw [part_congr hk (fun w hw => hb (subset_closure hw)) _ hN, h'.read a b hP] at h1
  obtain ⟨e, he⟩ := iso_of_prefix (stp_of_nice h.nice (cw a)).geo (stp_of_nice h'.nice (cw a)).geo
    (stp_of_nice h.nice (cw a)).arc (stp_of_nice h'.nice (cw a)).arc h1.symm
  exact ⟨_, _, hT, e, fun r => by
    show (ray F θ z g').η (e r) + z = (ray F θ z g).η r + z
    rw [he r]⟩

/-- A live time of a fine ray is seen by a stopped trace near its past. -/
theorem stop_in {p : Seed} {V : Window} {γ : Ray} (hrg : Rg p V γ) (hfi : Fine V γ) {v : ℝ}
    (hv : v ∈ N25_6Fin.Alive V γ) (hloc : ∀ s ∈ N25_6Fin.Alive V γ,
      LocArc (N25_6Fin.posAt V γ) s) {N : Set ℂ} (hNo : IsOpen N) (hNV : N ⊆ points V)
    (h0 : (0 : ℂ) ∈ N) (hpast : ∀ q ≤ v, N25_6Fin.posAt V γ q ∈ N) :
    ∃ a b, Pr (cw a) (cw b) ∧ closure (points (cw b)) ⊆ N ∧ ∃ T, v < T ∧
      T ∈ N25_6Fin.Alive V γ ∧
      Stp (Ray.stop V (cw a) γ) T ((Ray.stop V (cw a) γ).exitPath (cw a)) ∧
      ∀ q ≤ T, (Ray.stop V (cw a) γ).η q = N25_6Fin.posAt V γ q := by
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hv
  have hKO : (γ n).trace v ⊆ N := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact h0
    · rw [← hpos q hq]; exact hpast q hq
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw ((hrg.adm n).compact_trace v)
    (connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η v) hNo hKO
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure hNo ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (mem_insert _ _)
  have hPr : Pr (cw a) (cw b) := ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have haV : insideCompactly (cw a) V := ⟨compact_cw a, ha3.trans hNV⟩
  refine ⟨a, b, hPr, hb3, ?_⟩
  obtain ⟨N', hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop V (cw a) γ with he1
  have hstop : e1 = (γ N').exitRay (cw a) := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N').leaves
  have hNout : (γ N').η ((γ N').exitTime (exhauster V N')) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves (cw a) (γ N') :=
    leaves_of h0a (hrg.adm N').tendsto (hrg.adm N').continuous_η ⟨_, hNout⟩
  set T := (γ N').exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime V γ N' := exitTime_le h0a (hrg.adm N').tendsto hNout
  have hT1 : e1.exitTime (cw a) = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (γ N') _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt V γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N').η (min T q) = _
    rw [min_eq_right hq]
  have hvT : v < T := by
    by_contra hcon
    have h1 : N25_6Fin.posAt V γ T ∈ points (cw a) := by
      rw [hpos T (not_lt.1 hcon)]
      exact ha1 (mem_insert_of_mem _ ⟨T, not_lt.1 hcon, rfl⟩)
    rw [(hfi.walks.read hTe).2] at h1
    exact hNW.1 h1
  refine ⟨T, hvT, ⟨N', hTe⟩, ⟨?_, fun q hq => ?_, ?_⟩, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · refine LocArc.shiftBy (hloc q ⟨N', hq.le.trans hTe⟩) 0 ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), add_zero]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime (cw a))
    rw [hT1]

/-- The ray of a proper field is read by the local graph maps. -/
structure Pd (hk : flowing k) (hG : PlaneGraph (sd k)) (θ : ℝ) (z : ℂ) {V : Window} (f : Fld V)
    (γ : Ray) : Prop where
  rg : Rg (sd k) (around V z) γ
  fine : Fine (around V z) γ
  read : ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around V z) →
      lg hk hG (cw a) (cw b) (reduceField (sd k).r
        (restrictField (cw b) (moveField (around V z) z (θ * (sd k).σ) f))) =
        (Ray.stop (around V z) (cw a) γ).exitPath (cw a)

theorem Pd.arc {V : Window} {f : Fld V} {γ : Ray} (h : Pd hk hG θ z f γ) :
    ∀ s ∈ N25_6Fin.Alive (around V z) γ, LocArc (N25_6Fin.posAt (around V z) γ) s := fun s hs => by
  have h1 := locArc_of ((h.fine.isPath (p := sd k) (θ := θ) (j := 0)).arc s hs)
  refine LocArc.shiftBy h1 (-z) ?_
  filter_upwards [(isOpen_alive h.fine.walks).mem_nhds hs] with r hr
  rw [h.fine.pos_eq hr, add_neg_cancel_right]

/-- **The start of a ray of a proper field agrees with a plane ray.** -/
theorem start_proper {V : Window} {f : Fld V} {γ : Ray} {g : PlaneField} (h : Pd hk hG θ z f γ)
    (h' : Rd hk hG F θ z g) {N : Window} (hNV : N ≤ V)
    (hN : fieldCongr (sd k).r (restrictField N f) (restrictField N g)) (hz : z ∈ points N) {v : ℝ}
    (hv : v ∈ N25_6Fin.Alive (around V z) γ)
    (hpast : ∀ q ≤ v, N25_6Fin.posAt (around V z) γ q + z ∈ points N) :
    ∃ T T' : ℝ, v < T ∧ T ∈ N25_6Fin.Alive (around V z) γ ∧ ∃ e : Iic T ≃o Iic T',
      ∀ r : Iic T, ln F θ z g (e r : ℝ) = N25_6Fin.posAt (around V z) γ (r : ℝ) + z := by
  obtain ⟨a, b, hP, hb, T, hvT, hTa, hst, hη⟩ := stop_in h.rg h.fine hv h.arc
    (N := {w | w + z ∈ points N}) (N.isOpen.preimage (continuous_id.add continuous_const))
    (fun w hw => mem_around.2 (hNV hw)) (by simpa using hz) hpast
  have hbN : ∀ w ∈ points (cw b), w + z ∈ points N := fun w hw => hb (subset_closure hw)
  have hbV : insideCompactly (cw b) (around V z) := ⟨compact_cw b, fun w hw => mem_around.2 (hNV (hb hw))⟩
  have h1 := h.read a b hP hbV
  rw [← move_restrict hNV (subset_closure.trans hbV.2) around_maps hbN, fc_move hbN hN,
    ← part_eq hk hbN, h'.read a b hP] at h1
  have hs' := stp_of_nice h'.nice (cw a)
  obtain ⟨e, he⟩ := iso_of_prefix hst.geo hs'.geo hst.arc hs'.arc (hst.pre.trans h1.symm)
  refine ⟨T, _, hvT, hTa, e, fun r => ?_⟩
  rw [← hη r r.2, ← he r]; rfl

end IGBlueprint.Lib.N29_12Fin
