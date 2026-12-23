import IGBlueprint.Lib.N63_1FinLvt
import IGBlueprint.Lib.N48_1FinGiv
import IGBlueprint.Lib.N6_4FinFollow

/-!
# Node 63.1: the arcs in the disks at the walls of a point

`cel_cvd`: in the disk of the future of a point which contains a given label. `lens_cvd`: in each scaled disk of the future.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N36_2Fin (Fit Two dsa rwa' lawR Cel prj arl flw inR)
open IGBlueprint.Lib.N28_4Fin (plaw sd good isProb_plaw)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {y z w₀ : ℂ} {s : Side} {L R : PlaneField → Ray} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window}

theorem meas_two' (hK : narrow K) : Measurable fun G : HField => (criticalStage K (signedIn (dual K) G), signedIn (dual K) G) := by
  have h1 : Measurable (criticalStage K) := (Classical.epsilon_spec (N37_3Stage.exists_stageGraph (by linarith [hK.1]) (N42_4Fin.crit_legal hK.1).1)).1
  exact (h1.comp (N48_1Fin.meas_in _)).prodMk (N48_1Fin.meas_in _)

theorem aem_plain (hK : narrow K) {X : Type} [MeasurableSpace X] {f : Stage × HField → X}
    (h : ∀ Q : Measure (Stage × HField), (∀ᵐ p ∂Q, p.1 ∈ GoodSt) → AEMeasurable f Q) :
    AEMeasurable (fun G => f (criticalStage K (signedIn (dual K) G), signedIn (dual K) G)) (plainHeights K).law := by
  have hm := meas_two' hK
  have ha : (plainHeights K).law.map (fun G : HField => (criticalStage K (signedIn (dual K) G), signedIn (dual K) G)) ≪ coupled K (criticalPair K) := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply hm hN]
    exact measure_eq_zero_iff_ae_notMem.2 (plain_ae hK (measure_eq_zero_iff_ae_notMem.1 h0))
  exact (h _ (ha.ae_le (crit_good hK.1))).comp_measurable hm

/-- A function of the field of the half-plane, read from the field of the disk. -/
theorem cel_aem {k : ℝ} (hk : flowing k) (C : Cel k z w₀ L R) {X : Type} [MeasurableSpace X] {f : HField → X} (hf : AEMeasurable f (plainHeights (dual k)).law) :
    AEMeasurable (fun h => f (rwa' k z w₀ L R h)) (lawR k z w₀) :=
  (hf.measurable_mk.comp_aemeasurable C.given.2.1).congr ((C.ae hk hf.ae_eq_mk).mono fun _ h => h.symm)

/-- **In the disk of a label.** -/
theorem cel_cvd (h3 : Open34_3) (h4 : Open34_4) (hK : narrow K) (hy : y ∈ H) (s : Side) [Countable ι] (hq : denseList ⊤ q) (hw : Basis (univ : Set ℂ) w)
    {Q : ℕ → ℂ} {u₀ : ℂ} (hQ : Sites Q u₀) {L R : ℕ → PlaneField → Ray} (T : ∀ i, Two (dual K) (Q i) (L i) (R i)) (i : ℕ) (w₀ : ℂ) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) (Q i) w₀ →
      Cvd (Gf K y s (rwa' (dual K) (Q i) w₀ (L i) (R i) h)) ((dsa (dual K) (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp K y (rwa' (dual K) (Q i) w₀ (L i) (R i) h))
        (cds (dual K) s.θ q w (wallSection (dual K) (L i) id h)) := by
  have hk := dual_flow hK
  set k := dual K with hkd
  have hdd : dual k = K := N36_2Fin.dd hK.1
  have hP := isProb_plaw (good hk)
  have hE := N36_2Fin.inR_null hk (T i) w₀
  have C := N36_2Fin.cel_of h3 h4 hk (T i) w₀
  have hp := N34_5FinDsk.prob_plain k
  have : IsFiniteMeasure (lawR k (Q i) w₀) := by unfold lawR; infer_instance
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : Nonempty PlaneField := ⟨0⟩
  rw [← ae_restrict_iff'₀ hE]
  show ∀ᵐ h ∂lawR k (Q i) w₀, _
  have G : ∀ᵐ h ∂lawR k (Q i) w₀, Geo k Q (L · h) (R · h) (ctr k h) ∧ h ∈ inR k (Q i) w₀ :=
    (ae_restrict_of_ae (N36_2Fin.geo_ae h3 h4 hk hQ T)).and (ae_restrict_mem₀ hE)
  have F : ∀ᵐ h ∂lawR k (Q i) w₀, Fit k (L i h) (R i h) (dsa k (Q i) w₀ (L i h) (R i h)) ∧
      InjOn (dsa k (Q i) w₀ (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i)) (closure half) :=
    G.mono fun h hh => ⟨(N36_2Fin.disk_ex hh.1 hh.2).1, (N36_2Fin.prj_bij hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1).injOn,
      N36_2Fin.disk_cont hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1⟩
  have hgp : ∀ᵐ h ∂lawR k (Q i) w₀, criticalStage K (signedIn k (rwa' k (Q i) w₀ (L i) (R i) h)) ∈ GoodSt :=
    C.ae hk (Φ := fun G => criticalStage K (signedIn k G) ∈ GoodSt) (by rw [hdd]; exact Gp_good hK)
  -- the event is measurable
  have hN : NullMeasurableSet {h | Cvd (Gf K y s (rwa' k (Q i) w₀ (L i) (R i) h)) ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp K y (rwa' k (Q i) w₀ (L i) (R i) h))
        (cds k s.θ q w (wallSection k (L i) id h))} (lawR k (Q i) w₀) := by
    refine null_cvd ?_ (fun u v h1 h2 h3 => ?_) fun j => ?_
    · exact cel_aem hk C (by rw [hdd]; exact aem_plain hK (f := Xsw K y s) fun Q hQ => meas_Xsw hQ hK)
    · have h5 : AEMeasurable (fun G : HField => ((Gf K y s G).part u v).map (Gp K y G)) (plainHeights (dual k)).law := by
        rw [hdd]
        exact aem_plain hK (f := fun p => ((Xsw K y s p).part u v).map (Psw y p.1)) fun Q hQ => meas_str hQ hK h1.le h2.le h3.le
      have h6 := C.ae hk h5.ae_eq_mk
      have hcp : IsCompact (closure half) := isClosed_closure.isCompact
      have h7 : ∀ h, ((Gf K y s (rwa' k (Q i) w₀ (L i) (R i) h)).part u v).trace ⊆ closure half := fun h =>
        (N17_3Fin.part_sub _ ⟨h1.le, (h2.trans h3).le⟩ ⟨(h1.trans h2).le, h3.le⟩ h2.le).trans (Xsw_sub _)
      have h8 : ∀ᵐ h ∂lawR k (Q i) w₀, ((h5.mk _) (rwa' k (Q i) w₀ (L i) (R i) h)).trace ⊆ closure half := by
        filter_upwards [h6, hgp] with h a1 a2
        rw [← a1, N6_4Fin.trace_map_on hcp (h7 h) (show ContinuousOn (Gp K y (rwa' k (Q i) w₀ (L i) (R i) h)) (closure half) from Psw_cont a2)]
        rintro _ ⟨x, hx, rfl⟩
        exact Psw_maps a2 (h7 h hx)
      refine (C.curve (F.mono fun h hh => hh.2.2) h5.measurable_mk h8).congr ?_
      filter_upwards [h6, hgp, F] with h a1 a2 a3
      rw [← a1]
      exact N17_2Chart.map_map hcp hcp (h7 h) (Psw_cont a2) (Psw_maps a2) a3.2.2
    · have h5 := N47_2Fin.Pie.measurable_cds (θ := s.θ) hk (N47_2Fin.Pie.planeVersion hk) (U := ⊤) hw j
      refine h5.aemeasurable.congr (ae_of_all _ fun h => ?_)
      exact N36_2Fin.codeO_congr (N29_12Fin.fc_restrict le_top (N36_2Fin.field_congr k (L i) h))
  have key := N36_2Fin.hold C.given (fun Q => N26_1Fin.stdAe_std Q) (enc := N36_2Fin.enc)
        N36_2Fin.meas_enc (dec := N36_2Fin.dcd)
        (G.mono fun h hh => N36_2Fin.dcd_enc (N36_2Fin.walls_codd hh.1 i))
        (Good := fun h g => ∀ h' : PlaneField, g = (dsa k (Q i) w₀ (L i h) (R i h)).unsigned k (Q i) h' →
          Cvd (Gf K y s g) ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp K y g) (cds k s.θ q w h'))
        (C := fun h => Fit k (L i h) (R i h) (dsa k (Q i) w₀ (L i h) (R i h)) ∧
          InjOn (dsa k (Q i) w₀ (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i)) (closure half))
        (ae_of_all _ fun h hh => by rw [hdd]; exact len_fix hK hy s (N36_2Fin.fit_valid hh.1) hh.2.1 (Q i) hh.2.2 hq hw) hN
        (ae_of_all _ fun y' h' hZ hG => ?_)
  · filter_upwards [F, key] with h h1 h2 using h2 h1
  · have e : dsa k (Q i) w₀ (L i h') (R i h') = dsa k (Q i) w₀ (L i y') (R i y') := by unfold dsa; rw [hZ]
    rw [e] at hG
    exact hG _ rfl

/-- **In each scaled disk of the future.** -/
theorem lens_cvd (h3 : Open34_3) (h4 : Open34_4) (hK : narrow K) (hy : y ∈ H) (s : Side) [Countable ι] (hq : denseList ⊤ q) (hw : Basis (univ : Set ℂ) w)
    (T : Two (dual K) z L R) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l →
      Cvd (Gf K y s (l.unsigned (dual K) z (wallSection (dual K) L id h))) (l.chartAt z ∘ Gp K y (l.unsigned (dual K) z (wallSection (dual K) L id h)))
        (cds (dual K) s.θ q w (wallSection (dual K) L id h)) := by
  have hk := dual_flow hK
  obtain ⟨Q, L', R', i, S, T', rfl, rfl, rfl⟩ := N36_2Fin.exists_list hk T
  have hgp : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L' i h) (R' i h) l →
      criticalStage K (signedIn (dual K) (l.unsigned (dual K) (Q i) (wallSection (dual K) (L' i) id h))) ∈ GoodSt := by
    have h1 : ∀ᵐ g ∂Word.bare.field K, criticalStage K (signedIn (dual K) (-g)) ∈ GoodSt := by
      have h2 := N50_2Fin.crit_ae hK.1 (crit_good hK.1)
      rw [← N48_1Fin.law_rev (by linarith [hK.1])] at h2
      refine (ae_of_ae_map (N48_1Fin.meas_revSigned K).aemeasurable h2).mono fun g hg => ?_
      have e : reverseSigned K g = signedIn (dual K) (-g) := by rw [N48_1Fin.rev_exch, N48_1Fin.in_exch]
      rwa [e] at hg
    refine (N36_2Fin.ae_fit h3 h4 hK.1 (T' i) h1).mono fun h hh l hl => ?_
    have h3 := hh l hl
    unfold N36_2Fin.fld at h3
    rwa [neg_neg] at h3
  filter_upwards [ae_all_iff.2 fun n => cel_cvd h3 h4 hK hy s hq hw S T' i (TopologicalSpace.denseSeq ℂ n), N36_2Fin.geo_ae h3 h4 hk S T', hgp] with h g1 G g2 l hl
  obtain ⟨n, hn, hw'⟩ := N36_2Fin.exists_dsa (i := i) (L := (L' · h)) (R := (R' · h)) G hl
  have hd := (N36_2Fin.disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hn).1
  have e1 := N36_2Fin.uns_same (i := i) (L := (L' · h)) (R := (R' · h)) hk G hl hd hw' (wallSection (dual K) (L' i) id h)
  obtain ⟨-, e2, -⟩ := N36_2Fin.lens_same (i := i) (L := (L' · h)) (R := (R' · h)) G hl hd hw'
  have h5 := g1 n hn
  have e3 : rwa' (dual K) (Q i) (TopologicalSpace.denseSeq ℂ n) (L' i) (R' i) h = l.unsigned (dual K) (Q i) (wallSection (dual K) (L' i) id h) := e1.symm
  rw [e3] at h5
  exact h5.congr (Xsw_sub _) fun x hx => (e2 (Psw_maps (g2 l hl) hx)).symm

end IGBlueprint.Lib.N63_1Fin
