import IGBlueprint.Lib.N48_1FinDisk
import IGBlueprint.Lib.N36_2FinWidRgt

/-!
# Node 48.1: the conditional law of the block

`givenStep`: 34.4 at the field with the exchanged colors gives the law of the field of the disk of the future, given the walls, the past
and the field off the disk. The condition of 48.1 is a function of this condition, and the pair (field, block) is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp Codd codd_ray enc dcd meas_enc meas_dcd dcd_enc)

variable {k : ℝ} {z : ℂ} {K : ℝ} {G : HGraph} {L R : PlaneField → Ray}

/-! ### The kernel -/

theorem meas_in (k : ℝ) : Measurable (signedIn k) := by
  rw [funext (in_exch k)]
  exact N7_1F.measurable_neg_fld.comp (N43_3Fin.meas_exch _)

/-- The field and the block in the chord coordinates, from the unsigned field of the disk. -/
def outPair (K : ℝ) (G : HGraph) (H : HField) : HField × Curve := (signedIn (dual K) H, pairG K G (signedIn (dual K) H))

theorem meas_outPair (hG : Measurable G) : Measurable (outPair K G) :=
  (meas_in _).prodMk ((meas_pairG hG).comp (meas_in _))

theorem law_outPair (hK : 0 < K) (hG : Measurable G) : (plainHeights (dual (dual K))).law.map (outPair K G) =
    ((criticalPair K).field K).map fun g => (g, pairG K G g) := by
  have e1 : signedIn (dual K) = reverseSigned K ∘ fun T : HField => -T := by
    funext H
    show _ = reverseSigned K (-H)
    rw [rev_exch, neg_neg, in_exch]
  have e2 : (plainHeights (dual (dual K))).law.map (signedIn (dual K)) = (criticalPair K).field K := by
    rw [e1, ← Measure.map_map (meas_revSigned K) N34_5FinDsk.meas_neg, N36_2Fin.neg_plain hK]
    exact law_rev hK
  have e3 : Measurable fun g : HField => (g, pairG K G g) := measurable_id.prodMk (meas_pairG hG)
  rw [← e2, Measure.map_map e3 (meas_in _)]
  rfl

/-! ### The walls -/

/-- The walls of a field and of the field with the exchanged colors. -/
def Wp (k : ℝ) (L R : PlaneField → Ray) (h : PlaneField) : Prop :=
  Codd (wls (L h) (R h)) ∧ Codd (wls (L (swp k h)) (R (swp k h))) ∧
    wls (L (swp k h)) (R (swp k h)) = N36_2Fin.flp (wls (L h) (R h)) ∧ wls (L h) (R h) = N36_2Fin.flp (wls (L (swp k h)) (R (swp k h)))

theorem wp_old {x y : PlaneField} (hx : Wp k L R x) (hy : Wp k L R y)
    (he : enc (wls (L (swp k x)) (R (swp k x))) = enc (wls (L (swp k y)) (R (swp k y)))) : wls (L x) (R x) = wls (L y) (R y) := by
  rw [hx.2.2.2, hy.2.2.2, ← dcd_enc hx.2.1, ← dcd_enc hy.2.1, he]

theorem wp_new {x y : PlaneField} (hx : Wp k L R x) (hy : Wp k L R y) (he : enc (wls (L x) (R x)) = enc (wls (L y) (R y))) :
    wls (L (swp k x)) (R (swp k x)) = wls (L (swp k y)) (R (swp k y)) := by
  rw [hx.2.2.1, hy.2.2.1, ← dcd_enc hx.1, ← dcd_enc hy.1, he]

/-- The old walls and the sheet are functions of the new walls, and conversely. -/
theorem read_walls (hK : narrow K) (hZ : AEMeasurable (fun h => wls (L h) (R h)) (plaw (sd (dual K))))
    (hp : ∀ᵐ h ∂plaw (sd (dual K)), Past K G z L R h) :
    ∃ (ρ σ : Walls → Walls) (ν : Walls → ℤ), Measurable ρ ∧ Measurable σ ∧ Measurable ν ∧ ∀ᵐ h ∂plaw (sd (dual K)),
      wls (L h) (R h) = ρ (wls (L (swp (dual K) h)) (R (swp (dual K) h))) ∧
      wls (L (swp (dual K) h)) (R (swp (dual K) h)) = σ (wls (L h) (R h)) ∧
      -(wls (L h) (R h)).2.groundIndex = ν (wls (L (swp (dual K) h)) (R (swp (dual K) h))) := by
  have hk := N36_2Fin.flw hK.1
  have hP := isProb_plaw (good hk)
  have hstd := N32_3Fin.std_plaw (dual K)
  have hms := measurable_swp hk
  have hZ' : AEMeasurable (fun h => wls (L (swp (dual K) h)) (R (swp (dual K) h))) (plaw (sd (dual K))) :=
    AEMeasurable.comp_measurable (by rw [law_swp hk]; exact hZ) hms
  have hcd : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ {h | Wp (dual K) L R h} := hp.mono fun h p => by
    obtain ⟨A, B, N, nA, nB, w1, w2, -⟩ := p.turn.walls
    obtain ⟨-, -, -, e', e, -⟩ := p.lens hK
    exact ⟨w1 ▸ codd_ray nA nB, w2 ▸ codd_ray nB nA, e', e⟩
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hstd (meas_enc.comp_aemeasurable hZ') hZ meas_enc meas_dcd
    (hcd.mono fun _ h => dcd_enc h.1) hcd fun x hx y hy he => wp_old hx hy he
  obtain ⟨g', hg', hge'⟩ := N26_1Fin.inj_factor hstd (meas_enc.comp_aemeasurable hZ) hZ' meas_enc meas_dcd
    (hcd.mono fun _ h => dcd_enc h.2.1) hcd fun x hx y hy he => wp_new hx hy he
  have hR2 : AEMeasurable (fun h => (wls (L h) (R h)).2) (plaw (sd (dual K))) := measurable_snd.comp_aemeasurable hZ
  have hN : AEMeasurable (fun h => -(wls (L h) (R h)).2.groundIndex) (plaw (sd (dual K))) :=
    (measurable_of_countable (fun j : ℤ => -j)).comp_aemeasurable (ground_aem hR2 (hp.mono fun h p => by
      obtain ⟨A, B, N, -, nB, w1, -⟩ := p.turn.walls
      exact ⟨B, N, nB, by rw [w1]⟩))
  obtain ⟨n, hn, hne⟩ := N26_1Fin.inj_factor hstd (meas_enc.comp_aemeasurable hZ') hN measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) hcd fun x hx y hy he => by rw [wp_old hx hy he]
  exact ⟨g ∘ enc, g' ∘ enc, n ∘ enc, hg.comp meas_enc, hg'.comp meas_enc, hn.comp meas_enc, by
    filter_upwards [hge, hge', hne] with h a b c using ⟨a, b, c⟩⟩

/-- **The conditional law of the block.** -/
theorem givenStep : GivenStep := by
  intro h4 K G hK hG z L R hT w
  have hk := N36_2Fin.flw hK.1
  have hK0 : 0 < K := by linarith [hK.1]
  have hP := isProb_plaw (good hk)
  have hms := measurable_swp hk
  have hp := past_ae h4 hK hG.2.2 hT
  have h32 := (N32_3Fin.n32_3 (dual K) (plaw (sd (dual K))) z id L R hk hP hT.1 hT.2).2.2.2.2.1 .right
  have hZ : AEMeasurable (fun h => wls (L h) (R h)) (plaw (sd (dual K))) := h32.1
  -- the event for the new field
  set S : Set PlaneField := {g | w ∈ points ((ctr (dual K) g).openSide z .right)} with hS
  have hSm : NullMeasurableSet S (plaw (sd (dual K))) := by
    obtain ⟨-, ψ, hψ, hψe⟩ := h32
    have hm : MeasurableSet {V : Window | w ∈ points V} := by
      simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := w))
    refine (hZ.nullMeasurableSet_preimage (hψ hm)).congr ?_
    filter_upwards [hψe] with h hh
    refine propext ?_
    show w ∈ points (ψ (wls (L h) (R h))) ↔ w ∈ points ((ctr (dual K) h).openSide z .right)
    exact iff_of_eq (congrArg (fun V => w ∈ points V) hh)
  set Q := (plaw (sd (dual K))).restrict {h | w ∈ points ((ctr (dual K) h).openSide z .left)} with hQ
  have hQJ : Q.map (swp (dual K)) = (plaw (sd (dual K))).restrict S :=
    N30_2FinA2.restrict_pull hms.aemeasurable (law_swp hk) hSm (hp.mono fun h p => by
      show w ∈ points ((ctr (dual K) (swp (dual K) h)).openSide z .right) ↔ _
      rw [p.turn.opn]; rfl)
  have hac : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂plaw (sd (dual K)), p h) → ∀ᵐ h ∂Q, p h := fun h => ae_restrict_of_ae h
  have hmem : ∀ᵐ h ∂Q, w ∈ points ((ctr (dual K) h).openSide z .left) := by
    have hn : NullMeasurableSet {h | w ∈ points ((ctr (dual K) h).openSide z .left)} (plaw (sd (dual K))) := by
      have h1 : NullMeasurableSet (swp (dual K) ⁻¹' S) (plaw (sd (dual K))) :=
        hSm.preimage ⟨hms, by rw [law_swp hk]⟩
      refine h1.congr (hp.mono fun h p => propext ?_)
      show w ∈ points ((ctr (dual K) (swp (dual K) h)).openSide z .right) ↔ _
      rw [p.turn.opn]; rfl
    exact ae_restrict_mem₀ hn
  have hgeo : ∀ᵐ h ∂plaw (sd (dual K)), GeoAt (dual K) z (L (swp (dual K) h)) (R (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := by
    have h1 := geoAt_ae h4 hk (dual_wide hK) hT
    rw [← law_swp hk] at h1
    exact ae_of_ae_map hms.aemeasurable h1
  have hdisk := (hac hp).and ((hac hgeo).and hmem)
  obtain ⟨ρ, σ, ν, hρ, hσ, hν, hρν⟩ := read_walls hK hZ hp
  obtain ⟨⟨c1, φ, hφ, hφe⟩, -, hc⟩ := (h4 _ (plaw (sd (dual K))) z id L R (dual_wide hK) hk.2 hP hT.1 hT.2).2 w
  have e : (plaw (sd (dual K))).restrict {x | w ∈ points (((ordinaryContour (dual K) ∘ id) x).openSide z .right)} = Q.map (swp (dual K)) :=
    hQJ.symm
  rw [e] at c1 hφe hc
  have hφe' := ae_of_ae_map hms.aemeasurable.restrict hφe
  have hc' := N73_1Fin.given_pull hms.aemeasurable.restrict hc
  have hZQ : AEMeasurable (fun h => wls (L h) (R h)) Q := hZ.mono_measure Measure.restrict_le_self
  refine ⟨?_, ?_⟩
  · -- the code of the chart
    refine ⟨hZQ, fun Z => recode (ν (σ Z) + 1, φ (σ Z)), meas_recode.comp
      (((measurable_of_countable (fun n : ℤ => n + 1)).comp (hν.comp hσ)).prodMk (hφ.comp hσ)), ?_⟩
    filter_upwards [hdisk, hac hρν, hφe'] with h a b c
    obtain ⟨a1, -⟩ := a.1.disk hK a.2.1 a.2.2
    show recode (ν (σ (wls (L h) (R h))) + 1, φ (σ (wls (L h) (R h)))) = _
    rw [← b.2.1, ← b.2.2]
    refine Eq.trans ?_ a1.symm
    exact congrArg (fun y => recode (_, y)) c
  · have hμ := N34_5FinDsk.prob_plain (dual K)
    have h1 := N36_2Fin.given_less hc' (g := fun a : Walls × Curve × Patch => (ρ a.1, a.2.1.rev, patchUp (gapC (dual K)) (ν a.1, a.2.2)))
      ((hρ.comp measurable_fst).prodMk ((N15_8Fin.measurable_rev.comp (measurable_fst.comp measurable_snd)).prodMk
        ((meas_patchUp _).comp ((hν.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))))
    have h2 := N73_1Fin.given_map_right h1 (meas_outPair (K := K) hG.1)
    rw [law_outPair hK0 hG.1] at h2
    refine RMk.given_congr h2 ?_ ?_
    · filter_upwards [hdisk, hac hρν, hac hp] with h a b p
      obtain ⟨-, a2, -, -⟩ := a.1.disk hK a.2.1 a.2.2
      refine Prod.ext b.1.symm (Prod.ext p.turn.right.symm ?_)
      exact (congrArg (fun n => patchUp (gapC (dual K)) (n, _)) b.2.2).symm.trans a2.symm
    · filter_upwards [hdisk] with h a
      obtain ⟨-, -, a3, a4⟩ := a.1.disk hK a.2.1 a.2.2
      refine Prod.ext a3.symm ?_
      show pairG K G (signedIn (dual K) _) = Lens.lowerBlock _ _ _
      exact (a4.trans (congrArg _ a3)).symm

end IGBlueprint.Lib.N48_1Fin
