import IGBlueprint.Lib.N62_5FinEnd
import IGBlueprint.Lib.N62_5FinTop
import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N62_2FinMea
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.SameRecord

/-!
# Node 62.5: the completed curve is read from the record and the field in the slit

`place_meas`: the place of a random slit is a random map of the closed half-plane, measurable at each point. **`recoverStep : RecoverStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit place_facts width_pos entry_real chord side trn HasSlit)
open IGBlueprint.Lib.N62_2Fin (Nice exists_hyd measurableSet_nice)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open InteractingSLE (fillH)
open InteractingSLE.ConformalImage (mapOut)
local notation "QH" => QuantumZipper.H

/-- The chart of a slit, from its inverse. -/
theorem psi_slit {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit A z x e p) {Ψ : ℂ → ℂ}
    (h1 : MapsTo Ψ QH (QH \ fillH A.finiteTrace)) (h2 : ∀ w ∈ QH, mapOut (fillH A.finiteTrace) (Ψ w) = w) : EqOn Ψ (hf A) QH := by
  intro w hw
  have h3 := N59_2Fin.Gf_f S.hy hw
  have h4 := N59_2Fin.mapOut_at S.hy
  have h5 : N29_4Fin.Kf A.halfCut 1 = fillH A.finiteTrace := N59_2Fin.Kf_eq S.trace_sub
  have h6 : N29_4Fin.Gf A.halfCut 1 = mapOut (fillH A.finiteTrace) := by
    show mapOut (N29_4Fin.Kf A.halfCut 1) = _
    rw [h5]
  rw [h5, h6] at h4
  rw [h6] at h3
  exact h4.1.2.injOn (h1 hw) (S.bij.mapsTo hw) ((h2 w hw).trans h3.symm)

theorem slit_nice {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} (S : Slit A z x e p) : A ∈ Nice :=
  ⟨S.trace_sub, by rw [S.finish]; show ((x : ℂ)).im = 0; simp⟩

/-- **The slit chart in the half-plane is jointly measurable** in the curve and the point. -/
theorem exists_phi : ∃ Φ : Curve × ℂ → ℂ, Measurable Φ ∧
    ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w ∈ H, Φ (A, w) = hf A w := by
  classical
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  let u : IGBlueprint.H → Curve → ℂ := fun y c => if c ∈ Nice then Ψ c y else y
  have hu : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable
    (fun c => by
      by_cases h1 : c ∈ Nice
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => Ψ c y := funext fun y => ite_eq_left h1
        rw [e]; exact (hΨ c h1).1.1.continuousOn.comp_continuous continuous_subtype_val fun y => y.2
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => (y : ℂ) := funext fun y => ite_eq_right h1
        rw [e]; exact continuous_subtype_val)
    fun y => Measurable.ite measurableSet_nice (hΨm y) measurable_const
  have hHm : MeasurableSet (IGBlueprint.H) := QuantumZipper.isOpen_H.measurableSet
  refine ⟨fun q => if h : q.2 ∈ IGBlueprint.H then u ⟨q.2, h⟩ q.1 else q.2, ?_, fun A z x p e S w hw => ?_⟩
  · refine Measurable.dite (s := {q : Curve × ℂ | q.2 ∈ IGBlueprint.H})
      (f := fun q => u ⟨q.1.2, q.2⟩ q.1.1) (g := fun q => q.1.2) ?_ (measurable_snd.comp measurable_subtype_coe) (measurable_snd hHm)
    exact hu.comp (((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_fst.comp measurable_subtype_coe))
  · have hn := slit_nice S
    have h1 := hΨ A hn
    show (if h : w ∈ IGBlueprint.H then u ⟨w, h⟩ A else w) = _
    rw [dite_eq_left hw]
    exact (ite_eq_left hn).trans (psi_slit S h1.1.2.mapsTo h1.2 hw)

section Fam

variable {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
/-- **The place of a random slit** is measurable at each point of the closed half-plane; so is its width. -/
theorem place_meas (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem z a.x a.port a.seam) :
    AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).width) P ∧
    ∀ s : Side, ∀ p ∈ closure half, AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).place s p) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := fun g => ⟨k,θ,b,z,h g⟩
  obtain ⟨G, hG, hGm, hGs⟩ := (hS.and hrec.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  let c : HField → Curve := fun g => (hrec.mk _ g).1
  have hc : Measurable c := measurable_fst.comp hrcm
  have hce : ∀ g ∈ G, (A g).stem = c g := fun g hg => congrArg Prod.fst (hGs g hg).2
  have hSl : ∀ g ∈ G, Slit (c g) z (A g).x (A g).port (A g).seam := fun g hg => by rw [← hce g hg]; exact (hGs g hg).1
  let x : HField → ℝ := fun ω => (value (c ω).finish).re
  have hx : Measurable x := N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  have hxe : ∀ ω ∈ G, (A ω).x = x ω := fun ω hω => by
    show (value (A ω).stem.finish).re = (value (c ω).finish).re
    rw [hce ω hω]
  obtain ⟨R, hR, hRe⟩ := N62_7Fin.exists_real hGm hc fun ω hω => ⟨_, _, _, _, hSl ω hω⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := N62_7Fin.exists_corners hGm hR hx (e := fun ω => (A ω).port)
    (fun ω hω => ⟨_, _, by have := hSl ω hω; rwa [hxe ω hω] at this⟩) hRe
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_phi
  have hu : ∀ s : Side, Measurable fun g => s.select (l g) (r g) := fun s => by cases s; exacts [hl, hr]
  have hue : ∀ g ∈ G, ∀ s : Side, (A g).port s = s.select (l g) (r g) := fun g hg s => by
    cases s
    · exact (hlr g hg).1.symm
    · exact (hlr g hg).2.symm
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  refine ⟨⟨fun g => r g - l g, hr.sub hl, ?_⟩, fun s p hp => ?_⟩
  · filter_upwards [hG] with g hg
    show (A g).port .right - (A g).port .left = _
    rw [hue g hg, hue g hg]; rfl
  have hreal : ∀ v : ℝ, AEMeasurable (fun g => (A g).place s (realPt v)) P := fun v => by
    refine ⟨fun g => pt (R (g, s.select (l g) (r g) + s.sign * v)), hpt.comp (hR.comp (measurable_id.prodMk ((hu s).add_const _))), ?_⟩
    filter_upwards [hG] with g hg
    show (A g).stem.hydroChart ((A g).entry s (realPt v)) = _
    rw [entry_real, hce g hg, (hSl g hg).f_real, hue g hg, hRe g hg]
  rcases N7_3Fin.closed_cases hp with ⟨v, hv, rfl⟩ | rfl | ⟨v, rfl⟩
  · -- a point of the half-plane
    let v' : ℂ := s.select (-(star v)) v
    have hv' : v' ∈ H := by
      cases s
      · show 0 < (-(star v)).im; simpa using (show 0 < v.im from hv)
      · exact hv
    have hm : ∀ u : ℝ, v' + (u : ℂ) ∈ H := fun u => by
      show 0 < (v' + (u : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv'
    refine ⟨fun g => pt (Φ (c g, v' + ((s.select (l g) (r g) : ℝ) : ℂ))), hpt.comp (hΦ.comp (hc.prodMk
      ((Complex.continuous_ofReal.measurable.comp (hu s)).const_add _))), ?_⟩
    filter_upwards [hG] with g hg
    show (A g).stem.hydroChart ((A g).entry s (pt v)) = _
    have e : (A g).entry s (pt v) = pt (v' + ((A g).port s : ℂ)) := by
      unfold Arrival.entry
      cases s <;> rfl
    rw [e, hce g hg, (hSl g hg).f_pt (le_of_lt (hm _)), hue g hg, hΦe _ _ _ _ _ (hSl g hg) _ (hm _)]
  · refine ⟨fun _ => pole, measurable_const, ?_⟩
    filter_upwards [hG] with g hg
    have h1 : (A g).entry s pole = pole := by unfold Arrival.entry; cases s <;> rfl
    show (A g).stem.hydroChart ((A g).entry s pole) = _
    rw [h1, hce g hg]; exact (hSl g hg).f_pole
  · exact hreal v

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
/-- The change of a random target, at one point. -/
theorem target_meas {w : HField → ℝ} (hw : AEMeasurable w P) (p : Sph) : AEMeasurable (fun g => targetMap (-w g) p) P := by
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  have hm : Measurable fun u : ℝ => targetMap (-u) p := by
    induction p using OnePoint.rec with
    | infty =>
      show Measurable fun u : ℝ => pt (((-u : ℝ) : ℂ))
      exact hpt.comp (Complex.continuous_ofReal.measurable.comp measurable_neg)
    | coe v =>
      have h1 : Measurable fun u : ℝ => ((-u : ℝ) : ℂ) := Complex.continuous_ofReal.measurable.comp measurable_neg
      show Measurable fun u : ℝ => if v = -((-u : ℝ) : ℂ) then pole else pt (((-u : ℝ) : ℂ) * v / (((-u : ℝ) : ℂ) + v))
      exact Measurable.ite (measurableSet_eq_fun measurable_const h1.neg) measurable_const
        (hpt.comp ((h1.mul_const _).div (h1.add_const _)))
  exact hm.comp_aemeasurable hw

/-- The side and the number of turns, for a fixed landing index. -/
theorem side_trn {a : Arrival} {m : ℤ} (hg : a.index = m) : a.chosen = side m ∧ a.turns = trn m := by
  constructor
  · unfold Arrival.chosen side; rw [hg]
  · unfold Arrival.turns trn; rw [hg]

theorem copy_lt {a : Arrival} {s : Side} {j : ℕ} (c : Curve) (h : a.chosen = s) (ht : j < a.turns) :
    copyOf a j c = (c.map (targetMap (-a.width))).map (a.place s) := by
  subst h; unfold copyOf; rw [ite_eq_left ht]

theorem copy_ge {a : Arrival} {s : Side} {j : ℕ} (c : Curve) (h : a.chosen = s) (ht : ¬ j < a.turns) :
    copyOf a j c = c.map (a.place s) := by
  subst h; unfold copyOf; rw [ite_eq_right ht]

/-- The copies are measurable, for a fixed landing index. -/
theorem copy_meas (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem z a.x a.port a.seam) {m : ℤ} (hm : ∀ᵐ g ∂P, (⟨k,θ,b,z,h g⟩ : Arrival).index = m) {j : ℕ} {C : HField → Curve}
    (hC : AEMeasurable C P) (hE : ∀ᵐ g ∂P, Ends (C g)) :
    AEMeasurable (fun g => copyOf ⟨k,θ,b,z,h g⟩ j (C g)) P := by
  obtain ⟨hw, hpl⟩ := place_meas hrec hS
  have hplc : ∀ᵐ g ∂P, ContinuousOn ((⟨k,θ,b,z,h g⟩ : Arrival).place (side m)) (closure half) :=
    hS.mono fun g h1 => (place_facts (a := ⟨k,θ,b,z,h g⟩) h1 (side m)).1
  by_cases ht : j < trn m
  · have hT : ∀ᵐ g ∂P, N47_2Fin.Turn (targetMap (-(⟨k,θ,b,z,h g⟩ : Arrival).width)) :=
      hS.mono fun g h1 => N47_2Fin.turn_target (neg_ne_zero.2 (width_pos (a := ⟨k,θ,b,z,h g⟩) h1).ne')
    have h1 : AEMeasurable (fun g => (C g).map (targetMap (-(⟨k,θ,b,z,h g⟩ : Arrival).width))) P :=
      N42_1Fin.aemeasurable_mapCurve (hT.mono fun g h => h.cont.continuousOn) (fun p _ => target_meas hw p) hC
        (hE.mono fun g h => h.2.2)
    have h2 : ∀ᵐ g ∂P, ((C g).map (targetMap (-(⟨k,θ,b,z,h g⟩ : Arrival).width))).trace ⊆ closure half := by
      filter_upwards [hE, hT] with g h3 h4
      rw [(N7_3Fin.map_facts h3.2.2 h4.cont.continuousOn).2.2]
      rintro _ ⟨q, hq, rfl⟩; exact h4.maps' (h3.2.2 hq)
    refine (N42_1Fin.aemeasurable_mapCurve hplc (hpl (side m)) h1 h2).congr (hm.mono fun g h3 => ?_)
    obtain ⟨h4, h5⟩ := side_trn h3
    exact (copy_lt (C g) h4 (by rw [h5]; exact ht)).symm
  · refine (N42_1Fin.aemeasurable_mapCurve hplc (hpl (side m)) hC (hE.mono fun g h => h.2.2)).congr (hm.mono fun g h3 => ?_)
    obtain ⟨h4, h5⟩ := side_trn h3
    exact (copy_ge (C g) h4 (by rw [h5]; exact ht)).symm

theorem join_meas {c d : HField → Curve} (hc : AEMeasurable c P) (hd : AEMeasurable d P) :
    AEMeasurable (fun ω => (c ω).join (d ω)) P := by
  refine ⟨fun ω => (hc.mk c ω).join (hd.mk d ω), CurveMeas.measurable_join.comp (hc.measurable_mk.prodMk hd.measurable_mk), ?_⟩
  filter_upwards [hc.ae_eq_mk, hd.ae_eq_mk] with ω h1 h2
  rw [h1, h2]

/-- The joins of measurable curves are measurable. -/
theorem fold_meas {S : HField → Curve} (hS : AEMeasurable S P) {D : HField → ℕ → Curve} :
    ∀ n : ℕ, (∀ j < n, AEMeasurable (fun g => D g j) P) → AEMeasurable (fun g => ((List.range n).map (D g)).foldl Curve.join (S g)) P := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    exact hS
  | succ n ih =>
    intro hD
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have h1 := ih fun j hj => hD j (by omega)
    have h2 := hD n (by omega)
    exact join_meas h1 h2

/-- **The completed curve is measurable**, for a fixed landing index. -/
theorem complete_meas (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem z a.x a.port a.seam) {m : ℤ} (hm : ∀ᵐ g ∂P, (⟨k,θ,b,z,h g⟩ : Arrival).index = m) {C : HField → ℕ → Curve}
    (hC : ∀ j, AEMeasurable (fun g => C g j) P) (hCe : ∀ᵐ g ∂P, ∀ j ≤ (⟨k,θ,b,z,h g⟩ : Arrival).turns, Ends (C g j)) :
    AEMeasurable (fun g => completeOf ⟨k,θ,b,z,h g⟩ (C g)) P := by
  have hstem : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).stem) P := measurable_fst.comp_aemeasurable hrec
  have h1 := fold_meas hstem (D := fun g j => copyOf ⟨k,θ,b,z,h g⟩ j (C g j)) (trn m + 1) fun j hj =>
    copy_meas hrec hS hm (hC j) (by
      filter_upwards [hCe, hm] with g h2 h3 using h2 j (by rw [(side_trn h3).2]; omega))
  refine h1.congr (hm.mono fun g h2 => ?_)
  show ((List.range (trn m + 1)).map _).foldl Curve.join _ = completeOf _ _
  unfold completeOf
  rw [(side_trn h2).2]

end Fam

/-- **The completed curve is a function of the record and the field.** -/
theorem recoverStep : RecoverStep := by
  intro k θ b z P h hP hk hb A hrec hunz hS
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hS1 : ∀ᵐ g ∂P, Slit (A g).stem z (A g).x (A g).port (A g).seam := hS.mono fun g h => h.1
  have hmea := N62_7Fin.meaStep k θ b z P h hP hk hb hrec hunz hS1
  have hidx : AEMeasurable (fun g => (A g).index) P := (measurable_fst.comp measurable_snd).comp_aemeasurable hrec
  have hG : AEMeasurable (fun g => N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph (A g)) P := by
    have h1 : (⋃ m : ℤ, (fun g => (A g).index) ⁻¹' {m}) = univ := by ext g; simp
    rw [← Measure.restrict_univ (μ := P), ← h1, aemeasurable_iUnion_iff]
    intro m
    have hn : NullMeasurableSet ((fun g => (A g).index) ⁻¹' {m}) P := hidx.nullMeasurableSet_preimage (measurableSet_singleton m)
    exact complete_meas (C := fun g j => chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j) hrec.restrict (ae_restrict_of_ae hS1)
      ((ae_restrict_iff'₀ hn).2 (ae_of_all _ fun g hg => hg)) (fun j => (hmea j).2.restrict)
      (ae_restrict_of_ae (hS.mono fun g h => h.2))
  refine N32_3Fin.recovers_std (N26_1Fin.stdAe_std P) (hrec.prodMk hunz) hG (D := univ) (ae_of_all _ fun _ => trivial) fun g _ g' _ he => ?_
  have e1 : (A g).record = (A g').record := congrArg Prod.fst he
  have e2 : (A g).unzipped = (A g').unzipped := congrArg Prod.snd he
  have hs : SameRecord.sameSetting (A g) (A g') := ⟨rfl, rfl, rfl, e1⟩
  rw [completed_eq, completed_eq, completeOf_same hs]
  congr 1
  funext j
  show N47_2Fin.jointGraph ((k, (A g).word j), N62_7Fin.layer N43_3Fin.flip (A g) j) =
    N47_2Fin.jointGraph ((k, (A g').word j), N62_7Fin.layer N43_3Fin.flip (A g') j)
  rw [SameRecord.word_eq hs j, layer_eq, layer_eq, layerOf_same hs, e2]

end IGBlueprint.Lib.N62_5Fin
