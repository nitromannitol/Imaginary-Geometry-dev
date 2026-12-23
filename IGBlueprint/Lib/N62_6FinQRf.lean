import IGBlueprint.Lib.N62_6FinQRe
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N62_5FinAsm
import IGBlueprint.Lib.N62_5FinSea
import IGBlueprint.Lib.N43_3FinMeaA

/-!
# Node 62.6, the mirror: the record of the mirrored arrival

`seam_mir`: at a real landing the seam of the mirrored curve is the negative seam. `ae_mir`: almost surely the record of the mirrored arrival is the value of a
measurable function `recM d` at the record, also when the ray does not land regularly. `recM_mirrors`: so `Recovers` passes to the mirrored arrival.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_flip mirror_realPt sym_mirror sigma_H meas_flip law_flip)
open IGBlueprint.Lib.N63_6Fin (mst mem_mst mst_valid)
open IGBlueprint.Lib.N62_2Fin (Wlk Pl Hyd)

attribute [-instance] curveTopology

/-! ### The seam at a real landing -/

theorem line_map {F : SphereMap} (hF : ContinuousOn F (closure half)) (x y : ℝ) :
    (linePiece x y).map F = Curve.ofFun fun t => F (realPt (x + t * (y - x))) := by
  unfold linePiece
  refine N47_2Fin.map_ofFun (Continuous.continuousOn ?_) (hF.mono ?_)
  · exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  · rintro _ ⟨t, -, rfl⟩; exact real_closure _

theorem suffix_mir {A C : Curve} (h : A.suffixOf C) : (A.map mirror).suffixOf (C.map mirror) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [N60_4Fin.part_map hp.1 hp.2 le_rfl N3_2.continuous_mirror.continuousOn]
  unfold Curve.part
  congr 1; funext s
  exact sym_mirror.run C _

variable {a : Arrival}

theorem Both.bank (B : Both a) (p : ℝ) (s : Side) : (mirA a).bankArc (-p) s = (a.bankArc p s.opp).map mirror := by
  have c1 : ContinuousOn a.stem.hydroChart (closure half) := B.hp.hy.hydro.1.2
  have c2 : ContinuousOn (mirA a).stem.hydroChart (closure half) := by rw [B.stem]; exact (N62_3Fin.mir_hp B.hp).hy.hydro.1.2
  have hq : Continuous fun t : ℝ => realPt (p + t * (a.port s.opp - p)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  unfold Arrival.bankArc
  rw [line_map c1, line_map c2, N47_2Fin.map_ofFun (F := fun t : ℝ => a.stem.hydroChart (realPt (p + t * (a.port s.opp - p)))) (c1.comp_continuous hq fun t => real_closure _).continuousOn N3_2.continuous_mirror.continuousOn]
  congr 1; funext t
  show (mirA a).stem.hydroChart (realPt (-p + t * ((mirA a).port s - -p))) = mirror (a.stem.hydroChart (realPt (p + t * (a.port s.opp - p))))
  rw [B.stem, N62_3Fin.mir_real B.hp, B.port']
  congr 3; ring

theorem Both.seam_at (B : Both a) {p : ℝ} (h : a.atSeam p) : (mirA a).atSeam (-p) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun s => ⟨?_, ?_⟩⟩
  · rw [B.corners'.1, B.corners'.2]; exact ⟨neg_lt_neg h1.2, neg_lt_neg h1.1⟩
  · rw [B.bank, B.stem]; exact suffix_mir (h2 s.opp).1
  · rw [B.port', B.stem]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
    rw [N62_3Fin.mir_real B.hp, N62_3Fin.mir_real B.hp] at e
    have hn : ∀ {u : ℝ}, u ∈ uIoo (-p) (-a.port s.opp) → -u ∈ uIoo p (a.port s.opp) := fun {u} hu => by
      have hu : min (-p) (-a.port s.opp) < u ∧ u < max (-p) (-a.port s.opp) := hu
      rw [min_neg_neg, max_neg_neg] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h3 := (h2 s.opp).2 ⟨_, hn hu, rfl⟩ ⟨_, hn hv, rfl⟩ (N43_3Fin.sym_mirror.inj e)
    have h4 := Complex.ofReal_injective (OnePoint.coe_injective h3)
    rw [neg_injective h4]

/-- There is one seam. -/
theorem seam_unique {a : Arrival} (hz : a.z ∈ IGBlueprint.H) (hw : Wlk a.z a.ray a.stem (realPt a.x)) (hpl : Pl a.z a.ray) (hc : a.atCorners a.corners.1 a.corners.2) :
    a.atSeam a.seam ∧ ∀ p, a.atSeam p → p = a.seam := by
  obtain ⟨p, h1, -, h2⟩ := N62_5Fin.seamStep _ _ _ _ _ _ ⟨hz, hw, hc.2.1, hc.1, hc.2.2.1⟩ hpl
  have h3 : a.atSeam a.seam := Classical.epsilon_spec ⟨p, h1⟩
  exact ⟨h3, fun q hq => (h2 q hq).trans (h2 _ h3).symm⟩

/-- **The seam of the mirrored curve.** -/
theorem Both.seam_mir (B : Both a) (h : a.atSeam a.seam) (h' : ∀ p, (mirA a).atSeam p → p = (mirA a).seam) : (mirA a).seam = -a.seam :=
  (h' _ (B.seam_at h)).symm

/-! ### The record -/

/-- The record of the mirrored arrival, read from the record. -/
def recM (d : Steps) (ρ : Curve × ℤ × ℝ) : Curve × ℤ × ℝ :=
  (ρ.1.map mirror,
    if ρ.1.finish = pole ∨ (value ρ.1.finish).re ∈ d.changes then ρ.2.1 else 1 - ρ.2.1,
    if ρ.1.finish = pole then ρ.2.2 else -ρ.2.2)

theorem meas_recM (d : Steps) : Measurable (recM d) := by
  have m1 : Measurable fun c : Curve => c.map mirror := by
    rw [show (fun c : Curve => c.map mirror) = N1_1.cmap N1_1.iso_mirror from funext fun c => N1_1.map_eq_cmap N1_1.iso_mirror c]
    exact N1_1.measurable_cmap N1_1.iso_mirror
  have hf : Measurable fun ρ : Curve × ℤ × ℝ => ρ.1.finish := N43_3Fin.measurable_finish.comp measurable_fst
  have hB : BorelSpace Sph := ⟨rfl⟩
  have s1 : MeasurableSet {ρ : Curve × ℤ × ℝ | ρ.1.finish = pole} := hf (measurableSet_singleton pole)
  have s2 : MeasurableSet {ρ : Curve × ℤ × ℝ | (value ρ.1.finish).re ∈ d.changes} :=
    (N43_3Fin.measurable_re.comp hf) (Finset.measurableSet d.changes)
  have mn : Measurable fun ρ : Curve × ℤ × ℝ => ρ.2.1 := measurable_fst.comp measurable_snd
  have mp : Measurable fun ρ : Curve × ℤ × ℝ => ρ.2.2 := measurable_snd.comp measurable_snd
  exact (m1.comp measurable_fst).prodMk ((Measurable.ite (s1.union s2) mn (measurable_const.sub mn)).prodMk (Measurable.ite s1 mp mp.neg))

theorem front_pt {x : Sph} (hx : x ∈ frontier half) (h : x ≠ pole) : ∃ p : ℝ, x = realPt p := by
  have h1 := N47_2Fin.pt_value h
  have h2 : 0 ≤ (value x).im := N47_2Fin.mem_chalf.1 (h1.symm ▸ hx.1)
  have h3 : ¬ 0 < (value x).im := fun h3 => by
    have h4 := (N1_1.isOpen_half.frontier_eq ▸ hx).2
    rw [← h1] at h4; exact h4 (N59_2Fin.mem_half.2 h3)
  exact ⟨(value x).re, h1.symm.trans (congrArg pt (Complex.ext (by simp) (by rw [Complex.ofReal_im]; linarith)))⟩

theorem index_junk (h : ¬ a.regularHit) : a.index = Classical.epsilon fun _ : ℤ => False := by
  unfold Arrival.index
  congr 1; funext n
  exact propext ⟨fun h1 => h h1.1, False.elim⟩

/-- **The mirrored arrival, almost surely.** -/
theorem ae_mir {k θ : ℝ} {d : Steps} {z : ℂ} (hk : k ∈ Ioo (2:ℝ) 4) (hd : d.valid) (hz : z ∈ IGBlueprint.H) :
    ∀ᵐ h ∂d.law, let a : Arrival := ⟨k,θ,d,z,h⟩
      (mirA a).record = recM d a.record ∧ (a.regularHit → Both a ∧ (mirA a).jumpLaw) := by
  have hfl : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hd' := mst_valid hd
  have hz' : -star z ∈ IGBlueprint.H := sigma_H hz
  have hv : ∀ x ∉ d.changes, (mst d).value (-x) = -d.value x := fun x _ => by show -d.value (- -x) = _; rw [neg_neg]
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂(mst d).law, p g) → ∀ᵐ h ∂d.law, p (flip h) := fun hp => by
    rw [← law_flip hd hd' hv] at hp
    exact ae_of_ae_map meas_flip.aemeasurable hp
  have hjl : ∀ {θ : ℝ} {d : Steps} {z : ℂ}, d.valid → z ∈ IGBlueprint.H → ∀ᵐ h ∂d.law, (⟨k,θ,d,z,h⟩ : Arrival).regularHit → (⟨k,θ,d,z,h⟩ : Arrival).jumpLaw := by
    intro θ d z hd hz
    have h0 : 0 < k := hfl.1
    have hK : narrow (dual k) := by
      refine ⟨?_, ?_⟩ <;> unfold dual
      · rw [lt_div_iff₀ h0]; linarith [hk.2]
      · rw [div_lt_iff₀ h0]; linarith [hk.1]
    have := (N62_1Fin.statement (dual k) hK).2 d hd z hz θ
    rwa [show dual (dual k) = k by unfold dual; field_simp] at this
  have hst := N43_3Fin.mirrorStep k θ d (mst d) z hfl hd hd' hz (fun x => by rw [mem_mst, neg_neg]) hv
  filter_upwards [hst, N62_2Fin.ae_wlk (θ := θ) hfl hd hz, pull (N62_2Fin.ae_wlk (θ := -θ) hfl hd' hz'), N62_5Fin.ae_pl (θ := θ) hfl hd hz,
    pull (N62_5Fin.ae_pl (θ := -θ) hfl hd' hz'), hjl (θ := θ) hd hz, pull (hjl (θ := -θ) hd' hz'), ae_poleM (θ := θ) hfl hd hz,
    pull (ae_poleM (θ := -θ) hfl hd' hz')] with h hs ⟨q, W⟩ ⟨q', W'⟩ P P' J J' E E' a
  have hs : (mirA a).stem = a.stem.map mirror := hs
  have hq : a.stem.finish = q := W.finish
  have hq' : (mirA a).stem.finish = q' := W'.finish
  have hqq : q' = mirror q := by rw [← hq', hs, sym_mirror.finish, hq]
  by_cases hp : q = pole
  · -- the ray ends at the pole
    have hp' : q' = pole := by rw [hqq, hp]; rfl
    have hn : ¬ a.regularHit := fun h1 => by
      have h2 := h1.1.2.2
      rw [hq, hp] at h2; exact OnePoint.infty_ne_coe _ h2
    have hn' : ¬ (mirA a).regularHit := fun h1 => by
      have h2 := h1.1.2.2
      rw [hq', hp'] at h2; exact OnePoint.infty_ne_coe _ h2
    refine ⟨?_, fun h1 => (hn h1).elim⟩
    obtain ⟨e1, e2⟩ := E (hq.trans hp)
    obtain ⟨-, e2'⟩ := E' (hq'.trans hp')
    have e2 : a.seam = poleSeam a.stem := e2
    have e2' : (mirA a).seam = poleSeam (mirA a).stem := e2'
    have hfin : a.stem.finish = pole := hq.trans hp
    show ((mirA a).stem, (mirA a).index, (mirA a).seam) = (a.stem.map mirror, if a.stem.finish = pole ∨ (value a.stem.finish).re ∈ d.changes then a.index else 1 - a.index,
      if a.stem.finish = pole then a.seam else -a.seam)
    rw [ite_eq_left (Or.inl hfin), ite_eq_left hfin, index_junk hn, index_junk hn', e2, e2', hs]
    have e1 : Off a.stem := e1
    rw [e1.poleSeam_mir]
  · obtain ⟨y, rfl⟩ := front_pt W.front hp
    have hx : a.x = y := by show (value a.stem.finish).re = y; rw [hq]; rfl
    have hx' : (mirA a).x = -y := by rw [mirA_x hs, hx]
    have hW : Wlk a.z a.ray a.stem (realPt a.x) := by rw [hx]; exact W
    have hW' : Wlk (mirA a).z (mirA a).ray (mirA a).stem (realPt (mirA a).x) := by rw [hx', ← mirror_realPt, ← hqq]; exact W'
    have hl : a.landed := ⟨W.clo, W.open_sub, hW.finish⟩
    have hl' : (mirA a).landed := ⟨W'.clo, W'.open_sub, hW'.finish⟩
    have hc := N62_1Fin.atCorners_of (a := a) hz hW
    have B : Both a := ⟨hz, hs, hl, hl', hc⟩
    have hsm : (mirA a).seam = -a.seam := B.seam_mir (seam_unique (a := a) hz hW P hc).1
      (seam_unique (a := mirA a) hz' hW' P' (N62_1Fin.atCorners_of (a := mirA a) hz' hW')).2
    refine ⟨?_, fun h1 => ⟨B, J' (B.reg' h1)⟩⟩
    have hfin : a.stem.finish ≠ pole := by rw [hq]; exact OnePoint.coe_ne_infty _
    show ((mirA a).stem, (mirA a).index, (mirA a).seam) = (a.stem.map mirror, if a.stem.finish = pole ∨ (value a.stem.finish).re ∈ d.changes then a.index else 1 - a.index,
      if a.stem.finish = pole then a.seam else -a.seam)
    rw [ite_eq_right hfin, hsm, hs]
    by_cases hch : (value a.stem.finish).re ∈ d.changes
    · rw [ite_eq_left (Or.inr hch), index_junk (fun h1 => h1.2 hch), index_junk (fun h1 => h1.2 ((mirA_changes hs).2 hch))]
    · rw [ite_eq_right (not_or.2 ⟨hfin, hch⟩)]
      have hr : a.regularHit := ⟨hl, hch⟩
      rw [B.idx hr (J hr) (J' (B.reg' hr))]

/-- **The hypothesis on the probes passes to the mirrored arrival.** -/
theorem recovers_mir {k θ : ℝ} {d : Steps} {z : ℂ} (hk : k ∈ Ioo (2:ℝ) 4) (hd : d.valid) (hz : z ∈ IGBlueprint.H) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → HField} (hh : HasLawOn P h d.law) {Q : Ω → ℕ → ℝ} (hQ : Recovers P (Arrival.record ∘ fun x => (⟨k,θ,d,z,h x⟩ : Arrival)) Q) :
    ∃ Q' : Ω → ℕ → ℝ, Recovers P (Arrival.record ∘ fun x => (⟨k,-θ,mst d,-star z,flip (h x)⟩ : Arrival)) Q' ∧
      ∀ᵐ x ∂P, (⟨k,θ,d,z,h x⟩ : Arrival).regularHit → ∀ n, Q' x n = -Q x n := by
  obtain ⟨m1, f, hf, he⟩ := hQ
  have hae : ∀ᵐ x ∂P, _ := ae_of_ae_map hh.1 (hh.2 ▸ ae_mir (θ := θ) hk hd hz)
  -- the record from the mirrored record, at a regular landing
  let back : Curve × ℤ × ℝ → Curve × ℤ × ℝ := fun ρ => (ρ.1.map mirror, 1 - ρ.2.1, -ρ.2.2)
  have hback : Measurable back := by
    have mc : Measurable fun c : Curve => c.map mirror := by
      rw [show (fun c : Curve => c.map mirror) = N1_1.cmap N1_1.iso_mirror from funext fun c => N1_1.map_eq_cmap N1_1.iso_mirror c]
      exact N1_1.measurable_cmap N1_1.iso_mirror
    exact (mc.comp measurable_fst).prodMk ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd).neg)
  let g : Curve × ℤ × ℝ → ℕ → ℝ := fun ρ n => -f (back ρ) n
  have hg : Measurable g := measurable_pi_iff.2 fun n => ((measurable_pi_apply n).comp (hf.comp hback)).neg
  refine ⟨fun x => g (mirA ⟨k,θ,d,z,h x⟩).record, ⟨?_, g, hg, Eventually.of_forall fun x => rfl⟩, ?_⟩
  · refine ((meas_recM d).comp_aemeasurable m1).congr ?_
    filter_upwards [hae] with x hx using hx.1.symm
  · filter_upwards [hae, he] with x hx hq hr n
    have hfin := hr.1.2.2
    show -f (back (mirA ⟨k,θ,d,z,h x⟩).record) n = -Q x n
    have e : back (mirA ⟨k,θ,d,z,h x⟩).record = (⟨k,θ,d,z,h x⟩ : Arrival).record := by
      rw [hx.1]
      show (((⟨k,θ,d,z,h x⟩ : Arrival).stem.map mirror).map mirror, 1 - ite _ _ _, -ite _ _ _) = (_, _, _)
      have h1 : (⟨k,θ,d,z,h x⟩ : Arrival).record.1.finish ≠ pole := by
        show (⟨k,θ,d,z,h x⟩ : Arrival).stem.finish ≠ pole
        rw [hfin]; exact OnePoint.coe_ne_infty _
      have h2 : (value (⟨k,θ,d,z,h x⟩ : Arrival).record.1.finish).re ∉ d.changes := hr.2
      rw [ite_eq_right h1, ite_eq_right (not_or.2 ⟨h1, h2⟩), sym_mirror.map_map, sub_sub_cancel, neg_neg]
      rfl
    rw [e]
    exact congrArg Neg.neg (congrFun hq n)

/-- **Reflection.** The rule of 62.6 for the left side follows from the rule for the right side. -/
theorem mirrorStep : MirrorStep := by
  intro k hk hR Ω _ P d z θ b h A B Q s hs a hP hd hz hh hA hB hQ
  obtain rfl : s = .left := hs
  have hfl : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hv : ∀ x ∉ d.changes, (mst d).value (-x) = -d.value x := fun x _ => by show -d.value (- -x) = _; rw [neg_neg]
  have hh' : HasLawOn P (fun x => flip (h x)) (mst d).law := by
    refine ⟨meas_flip.comp_aemeasurable hh.1, ?_⟩
    rw [← law_flip hd (mst_valid hd) hv, ← hh.2, AEMeasurable.map_map_of_aemeasurable meas_flip.aemeasurable hh.1]; rfl
  obtain ⟨Q', hQ', hQQ⟩ := recovers_mir hk hd hz hh hQ
  have hrule := hR P (mst d) (-star z) (-θ) b (fun x => flip (h x)) A B Q' .right rfl hP (mst_valid hd) (sigma_H hz) hh' hA hB hQ'
  have hlines := ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun y : ℚ =>
    ae_of_ae_map hh.1 (hh.2 ▸ line_mir hfl hd (y:ℝ) (θ + (lam k - arriveHeight k n .left + b)/chi k))
  filter_upwards [hrule, hQQ, hlines, ae_of_ae_map hh.1 (hh.2 ▸ ae_mir (θ := θ) hk hd hz)] with x h1 h2 h3 h4 r F' G' hf
  obtain ⟨B1, J'⟩ := h4.2 hf.1
  exact B1.loc J' h3 hf (h1 r F' G' (B1.fits J' (h2 hf.1) hf))

end IGBlueprint.Lib.N62_6Fin
