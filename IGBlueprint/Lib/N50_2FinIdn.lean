import IGBlueprint.Lib.N36_2FinSwl
import IGBlueprint.Lib.N48_4FinSrv
import IGBlueprint.Lib.N50_2FinHul
import IGBlueprint.Lib.N50_2FinSwt

/-!
# Node 50.2: the cut at a label and the stage at the swallowing time

`sv_hull`: a hull whose complement is one component is the set of the points which are not in the component of infinity. `stage_sv`: for a complete
stage. `ident`: the chord `b` is the projection of the filling `a`; the first visit of the label `ℓ` by `a` is projected to the time `T` at which the
stage of `b` swallows `ℓ`, and the cut of `a` at the label has the hull of the stage at `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj exists_cell isClosed_past half_mem mem_past)
open IGBlueprint.Lib.N36_2Fin (usr usr_mem usr_inv)
open IGBlueprint.Lib.N16_1Fin (Nice)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

/-- **The hull of a closed set** in terms of the component of infinity. -/
theorem sv_hull {C : Set Sph} (hC : IsClosed C) (hp : pole ∉ C) {A F : Set ℂ} (hA : ∀ w ∈ H, pt w ∈ C ↔ w ∈ A) (hF : Bornology.IsBounded F)
    {z : ℂ} (hz : connectedComponentIn (H \ A) z = H \ F) {y : ℂ} (hy : y ∈ H) : y ∈ F ↔ pt y ∉ Sv C pole := by
  have c := exists_cell hC N1_1.pole_mem_closure_half hp
  obtain ⟨N, n1, n2, n3⟩ := c.near
  obtain ⟨w, hw, hwN⟩ : ∃ w ∈ H \ F, pt w ∈ N := by
    have h1 := ((OnePoint.isOpen_iff_of_mem' n2).1 n1).1.isBounded
    obtain ⟨R, hR, h2⟩ := (h1.union hF).subset_ball_lt 0 0
    have h3 : ((R : ℂ) * Complex.I) ∉ (pt ⁻¹' N)ᶜ ∪ F := fun h => by
      have := mem_ball_zero_iff.1 (h2 h)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le] at this
      exact lt_irrefl _ this
    rw [mem_union, not_or, mem_compl_iff, not_not] at h3
    refine ⟨(R : ℂ) * Complex.I, ⟨?_, h3.2⟩, h3.1⟩
    show 0 < ((R : ℂ) * Complex.I).im
    simpa using hR
  have hwW : pt w ∈ Sv C pole := n3 ⟨hwN, w, hw.1, rfl⟩
  have h2 : IsPreconnected (pt ⁻¹' Sv C pole) := c.conn.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => by obtain ⟨w, -, e⟩ := (c.sub hx).1; exact ⟨w, e⟩
  have h3 : pt ⁻¹' Sv C pole ⊆ H \ A := fun x hx => by
    obtain ⟨h4, h5⟩ := c.sub hx
    exact ⟨half_mem.1 h4, fun h6 => h5 ((hA x (half_mem.1 h4)).2 h6)⟩
  have h5 : w ∈ connectedComponentIn (H \ A) z := by rw [hz]; exact hw
  constructor
  · intro hyF h
    have h4 : y ∈ connectedComponentIn (H \ A) w := h2.subset_connectedComponentIn hwW h3 h
    rw [← connectedComponentIn_eq h5, hz] at h4
    exact h4.2 hyF
  · intro h
    by_contra hyF
    refine h ?_
    have h6 : IsPreconnected (pt '' (H \ F)) := by
      rw [← hz]; exact isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    rw [c.comp_eq hwW]
    refine h6.subset_connectedComponentIn ⟨w, hw, rfl⟩ ?_ ⟨y, ⟨hy, hyF⟩, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, hv.1, rfl⟩, fun h7 => ?_⟩
    have h8 : v ∈ connectedComponentIn (H \ A) z := by rw [hz]; exact hv
    exact (connectedComponentIn_subset _ _ h8).2 ((hA v hv.1).1 h7)

/-- **The hull of a complete stage** and the component of infinity after the past of its path. -/
theorem stage_sv {β : Stage} (hβ : Nice β) {φ : ℝ → ℝ} (h : N17_3Fin.Clocked β.path β.fromTime φ) (T : ℝ≥0) {y : ℂ} (hy : y ∈ H) :
    y ∈ β.toDrive.hull T ↔ pt y ∉ Sv (Past β.path (φ (usr T))) pole := by
  obtain ⟨hu0, hu1⟩ : usr T ∈ I ∧ usr T < 1 := usr_mem T.coe_nonneg
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hP : Past β.path (φ (usr T)) = pt '' (β.η '' Icc 0 T) := by
    have h1 := h.image h0 hu0 hu0.1
    have h2 := h.image' h0 hu0
    rw [N33_1FinHo.clock_zero h] at h1 h2
    show β.path.run '' Icc 0 (φ (usr T)) = _
    rw [h1.antisymm h2, N33_1FinHo.from_image le_rfl hu0.1 hu1, zero_div, show usr T/(1-usr T) = T from usr_inv T.coe_nonneg]
    congr 1
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.toNNReal, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; exact ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2, by exact_mod_cast ht.2⟩, by show β.η (t:ℝ).toNNReal = _; rw [Real.toNNReal_coe]⟩
  obtain ⟨⟨z, hz, hz1⟩, hz2⟩ := hβ.trace.2.2 T ENNReal.coe_lt_top
  refine sv_hull (isClosed_past _ _) (A := β.η '' Icc 0 T) ?_ (fun w _ => ?_)
    (InteractingSLE.isHPHull_fwdHull (contRd hβ.2.2.1) T.coe_nonneg).2.1 (z := z) hz1 hy
  · rw [hP]; rintro ⟨w, -, h2⟩; exact OnePoint.coe_ne_infty _ h2
  · rw [hP]
    exact ⟨fun ⟨v, hv, e⟩ => OnePoint.coe_injective e ▸ hv, fun hw => ⟨w, hw, rfl⟩⟩

/-- **The hull of a cut.** -/
theorem cut_sv {A : Curve} (hA : Cut A) {y : ℂ} (hy : y ∈ H) : y ∈ Kf (vp A) 1 ↔ pt y ∉ Sv A.trace pole := by
  obtain ⟨z, hz⟩ := Ex_comp hA
  rw [hA.ex] at hz
  have ht : (vp A).track 1 = A.halfCut.track 1 := vp_track A
  refine sv_hull (A := (vp A).track 1) ((isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed)
    (fun h => (hA.sub h).2 rfl) (fun w _ => ?_) (N29_4Fin.hull hA.valid 1).2.1 hz.symm hy
  rw [ht]
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨⟨t, ht.1⟩, ⟨zero_le, by exact_mod_cast ht.2⟩, by show value (A.run t) = w; rw [e]; rfl⟩
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ⟨t.2, by exact_mod_cast ht.2⟩, ?_⟩
    have h1 : A.run t ≠ pole := fun h => (hA.sub ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht.2⟩, h⟩).2 rfl
    have h2 : value (A.run t) = w := e
    rw [← h2]
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h1
    rw [← hv]; rfl

/-- **The cut at a label and the swallowing time.** -/
theorem ident_clk {a b : Curve} {β : Stage} {Q : ℝ → ℝ} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (P : Prj a b pole 1 Q)
    (hp : a.times pole = {1}) (hf : a.fillsBefore half pole) {ℓ : ℂ} (hℓ : ℓ ∈ H) (hs : a.firstTime {pt ℓ} ∈ Ioo (0 : ℝ) 1)
    (hr : a.run (a.firstTime {pt ℓ}) = pt ℓ) (hA : Cut (a.byLabel ℓ)) :
    ∃ T, Fits (a.byLabel ℓ) β T ∧ swE ℓ β = T ∧ b.run (Q (a.firstTime {pt ℓ})) = pt (β.η T) ∧
      ∃ φ, N17_3Fin.Clocked b β.fromTime φ ∧ φ (usr T) = Q (a.firstTime {pt ℓ}) := by
  have hβ : Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  set s := a.firstTime {pt ℓ} with hsdef
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hbef : ∀ t, 0 ≤ t → t < s → a.run t ≠ pt ℓ := fun t ht hlt e =>
    absurd (N16_1Fin.firstTime_le ⟨ht, hlt.le.trans hsI.2⟩ e) (not_le.2 hlt)
  have htr : (a.byLabel ℓ).trace = Past a s := N15_1.trace_part a le_rfl hs.1.le hs.2.le
  have hpa : ∀ r < 1, pole ∉ Past a r := fun r hr1 => by
    rintro ⟨t, ht, e⟩
    have : t ∈ a.times pole := ⟨⟨ht.1, ht.2.trans hr1.le⟩, e⟩
    rw [hp] at this
    exact absurd ht.2 (not_le.2 (this ▸ hr1))
  have hQI : ∀ t ∈ I, Q t ∈ I := fun t ht => P.img ▸ mem_image_of_mem Q ht
  obtain ⟨u, hu, hφ⟩ := h.surj (hQI s hsI)
  have hsv := P.sv s hsI
  have c := exists_cell (isClosed_past a s) N1_1.pole_mem_closure_half (hpa s hs.2)
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne hu.2 fun e => ?_
    have h1 : pole ∈ Past β.path (Q s) := by
      rw [← hφ, e, N33_1FinHo.clock_one h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, P.fin⟩
    have h2 := c.nonempty
    rw [hsv, N36_2Fin.sv_empty h1] at h2
    exact not_nonempty_empty h2
  have hd0 : 0 ≤ u / (1 - u) := div_nonneg hu.1 (by linarith)
  set T : ℝ≥0 := (u / (1 - u)).toNNReal with hT
  have hTc : (T : ℝ) = u / (1 - u) := Real.coe_toNNReal _ hd0
  have huT : N36_2Fin.usr T = u := by
    rw [hTc]; unfold N36_2Fin.usr
    have : (1 - u) ≠ 0 := by linarith
    field_simp
    ring
  have hull : Kf (vp (a.byLabel ℓ)) 1 = fwdHull β.toDrive.realDriver T := by
    ext y
    by_cases hy : y ∈ H
    · rw [cut_sv hA hy, htr, hsv, ← hφ, ← huT]
      exact (stage_sv hβ h T hy).symm
    · refine iff_of_false (fun h1 => hy ?_) fun h1 => hy ?_
      · exact h1.1
      · exact (QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1
  have hmem : ℓ ∈ β.toDrive.hull T := by
    refine (stage_sv hβ h T hℓ).2 ?_
    rw [huT, hφ, ← hsv]
    exact fun h1 => (c.sub h1).2 ⟨s, ⟨hs.1.le, le_rfl⟩, hr⟩
  have hTpos : 0 < T := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hmem
    unfold Drive.hull at hmem
    rw [NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty (contRd hβ.2.2.1)] at hmem
    exact hmem
  refine ⟨T, ⟨hA, hg, hTpos, hull⟩, le_antisymm (sInf_le ⟨T, ⟨by rw [hβ.2.1]; exact ENNReal.coe_lt_top, hmem⟩, rfl⟩) ?_, ?_, φ, h, by rw [huT]; exact hφ⟩
  swap
  · rw [← hφ, h.run u hu]
    unfold Stage.fromTime
    exact ite_eq_left hu1
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  by_contra hlt
  have hlt' : t < T := by exact_mod_cast not_le.1 hlt
  have ht1 := (stage_sv hβ h t hℓ).1 ht.2
  obtain ⟨htI, ht2⟩ : N36_2Fin.usr t ∈ I ∧ N36_2Fin.usr t < 1 := N36_2Fin.usr_mem t.coe_nonneg
  have hle : φ (N36_2Fin.usr t) ≤ Q s := by
    rw [← hφ, ← huT]
    refine h.mono htI (huT.symm ▸ hu) ?_
    unfold N36_2Fin.usr
    have h1 : (t : ℝ) ≤ T := by exact_mod_cast hlt'.le
    have h2 := t.coe_nonneg
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rcases hle.eq_or_lt with heq | hlt2
  · have e : fwdHull β.toDrive.realDriver t = fwdHull β.toDrive.realDriver T := by
      ext y
      by_cases hy : y ∈ H
      · have h1 := stage_sv hβ h t hy
        have h2 := stage_sv hβ h T hy
        rw [heq] at h1
        rw [huT, hφ] at h2
        exact h1.trans h2.symm
      · exact iff_of_false (fun h1 => hy ((QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1))
          fun h1 => hy ((QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1)
    have h1 := InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull (contRd hβ.2.2.1) t.coe_nonneg
    have h2 := InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull (contRd hβ.2.2.1) T.coe_nonneg
    rw [e, h2] at h1
    have : (t : ℝ) < T := by exact_mod_cast hlt'
    linarith
  · obtain ⟨r, hrI, hQr⟩ : φ (N36_2Fin.usr t) ∈ Q '' Icc 0 1 := by rw [P.img]; exact h.maps htI
    have hrs : r < s := by
      by_contra hn
      have := P.mono hsI hrI (not_lt.1 hn)
      rw [hQr] at this
      exact absurd hlt2 (not_lt.2 this)
    have hr1 : r < 1 := hrs.trans hs.2
    have hsr := P.sv r hrI
    rw [← hQr, ← hsr] at ht1
    have hra : (a.part 0 r).trace = Past a r := N15_1.trace_part a le_rfl hrI.1 hrI.2
    have hℓr : pt ℓ ∈ half \ Past a r := ⟨⟨ℓ, hℓ, rfl⟩, fun ⟨v, hv, e⟩ => hbef v hv.1 (hv.2.trans_lt hrs) e⟩
    set V := connectedComponentIn (half \ Past a r) (pt ℓ) with hV
    have hℓV : pt ℓ ∈ V := mem_connectedComponentIn hℓr
    have hsurv : a.survivor half pole r = Sv (Past a r) pole := by unfold Curve.survivor; rw [hra]
    have h1 := hf r ⟨hrI.1, hr1⟩ V ⟨pt ℓ, by unfold Curve.remaining; rw [hra]; exact hℓr, by unfold Curve.remaining; rw [hra]⟩
      (by rw [hsurv]; intro e; exact ht1 (e ▸ hℓV))
    rw [hsurv] at h1
    have h2 : s ≤ a.lastIn V := le_csSup ⟨1, fun v hv => hv.1.2⟩ ⟨hsI, by rw [hr]; exact hℓV⟩
    have h3 : ∀ v ∈ Icc 0 s, a.run v ∉ Sv (Past a r) pole := fun v hv hm => by
      have h4 : a.firstIn (Sv (Past a r) pole) ≤ v := csInf_le ⟨0, fun w hw => hw.1.1⟩ ⟨⟨hv.1, hv.2.trans hsI.2⟩, hm⟩
      have h5 : v = s := le_antisymm hv.2 (h2.trans (h1.trans h4))
      rw [h5, hr] at hm
      exact ht1 hm
    have c' := exists_cell (isClosed_past a r) N1_1.pole_mem_closure_half (hpa r hr1)
    have h6 : Sv (Past a r) pole = Sv (Past a s) pole := by
      refine Subset.antisymm ?_ (N36_2Fin.sv_anti (isClosed_past _ _) (isClosed_past _ _) (N36_2Fin.past_mono a hrs.le) N1_1.pole_mem_closure_half)
      obtain ⟨N, n1, n2, n3⟩ := c.near
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 c'.mem_closure N n1 n2
      have hxs : x ∈ Sv (Past a s) pole := n3 ⟨hx, (c'.sub hx').1⟩
      rw [c.comp_eq hxs]
      refine c'.conn.subset_connectedComponentIn hx' fun y hy => ⟨(c'.sub hy).1, ?_⟩
      rintro ⟨v, hv, rfl⟩
      exact h3 v hv hy
    have h7 := (P.inj r hrI s hsI).2 h6
    rw [hQr] at h7
    exact hlt2.ne h7

/-- The same without the clock. -/
theorem ident {a b : Curve} {β : Stage} {Q : ℝ → ℝ} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (P : Prj a b pole 1 Q)
    (hp : a.times pole = {1}) (hf : a.fillsBefore half pole) {ℓ : ℂ} (hℓ : ℓ ∈ H) (hs : a.firstTime {pt ℓ} ∈ Ioo (0 : ℝ) 1)
    (hr : a.run (a.firstTime {pt ℓ}) = pt ℓ) (hA : Cut (a.byLabel ℓ)) :
    ∃ T, Fits (a.byLabel ℓ) β T ∧ swE ℓ β = T ∧ b.run (Q (a.firstTime {pt ℓ})) = pt (β.η T) := by
  obtain ⟨T, h1, h2, h3, -⟩ := ident_clk hg hb P hp hf hℓ hs hr hA
  exact ⟨T, h1, h2, h3⟩

end IGBlueprint.Lib.N50_2Fin
