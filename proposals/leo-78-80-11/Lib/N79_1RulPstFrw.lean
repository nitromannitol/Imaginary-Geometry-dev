import IGBlueprint.Lib.N79_1RulPstFrwGeo
import IGBlueprint.Lib.N79_1RulPstVal
import IGBlueprint.Lib.N79_1RulLauEnd
import IGBlueprint.Lib.N79_1RulRaiLaw
import IGBlueprint.Lib.N79_1RulRaiRed

/-!
# `FreeWall`

At a wall point of a disk of the held line which is off the moving line, the mean off both lines has the values of the mean of the word. The mean off
the held line, read in the disk, is the mean of the word in the whole half-plane (`word_mean`). The two means have the same values at a common wall
(`Lau.carry_strip`), and the chart of the disk gives a half disk at each real point (`half_in`). So the finite set is empty.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstFrw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Rai (look)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- **The mean off the held line, read in a disk, is the mean of the word.** -/
theorem word_mean (hI : I.marked) (hD : D ∈ I.disks A second) (hN : Law.Neat I A second) {J : Measure (Fld I.window)} [IsProbabilityMeasure J]
    {g : ℂ → ℝ} (hg : Harmonic (points (off I A)) g) (hJ : HasLawOn J (restrictField (off I A)) (gffLaw (off I A) g)) {a : ℂ → ℝ} {w : Word}
    (ha : Lift H (localCoord D.chart) a) (hw : HasLawOn J (readDisk p I second D a) (w.field p.q)) :
    EqOn (w.mean p.q) (fun z => g (place I D z) + Rdg.add p I second D a z) H := by
  obtain ⟨hi, hc⟩ := hN.1 D hD
  obtain ⟨h1, h2⟩ := Rdg.way_conf hI hD hi hc
  exact Rai.mean_of_read (off_le I A) (admissible_off hI A) N6_4Fin.greenian_hWin.2 (Rdg.cont_of hg) (Rdg.cont_of (N7_1F.mean_spec p.q w).1) h1 h2.injOn
    (fun z hz => Rdg.seat_le (h := hc) (h2.mapsTo hz)) (Rdg.cont_of (Rdg.add_harm hI hD ha)) hJ hw

/-- **`FreeWall`.** -/
theorem freeWall : FreeWall := by
  intro p hp hL I hI hs hma second n i hn E M hE hM K hK
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hloc := N79_1.locStep p hp hL I hI hs hma second
  obtain ⟨m, hm⟩ := (N79_1.rail_and_sure N79_1Rul.Lau.launchStep).2 p hp hL I hI hs hma second
  obtain ⟨M₁, hM₁⟩ := hloc univ MeasurableSet.univ
  have c1 := Lau.carry_strip hI hP hM₁ (B := fun h => seenTwo I second E (line p I second h) (stopAt p I second n i h))
    (.of_forall fun h => seenTwo_le E _ _) ⟨_, N21_3.readSigma_le _ _, hM⟩
  have c2 := hm univ MeasurableSet.univ M₁ hM₁
  have hl : ∀ᵐ h ∂onHeld p I second, line p I second h ∈ Law.lands I second :=
    ae_restrict_mem₀ ((aemeasurable_line (hL I hI hs)).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second))))
  have h1 := push (T := fun A => ∀ᵐ h ∂K A, line p I second h = A ∧ line p I second h ∈ Law.lands I second ∧
      EqOn (hvalue (M₁ h)) (m (line p I second h)) (points (off I (line p I second h))) ∧
      ∀ (r : ℝ) (f : ℂ → ℂ), Lau.Neat r f → Lau.Wall I (off I (line p I second h)) r f →
        Lau.Wall I (seenTwo I second E (line p I second h) (stopAt p I second n i h)) r f →
          Tendsto (fun w => hvalue (M₁ h) (look I (f w)) - hvalue (M h) (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) hK.1
    (N8_1Fin.given_ae hK (p := fun z => line p I second z.2 = z.1 ∧ line p I second z.2 ∈ Law.lands I second ∧
      EqOn (hvalue (M₁ z.2)) (m (line p I second z.2)) (points (off I (line p I second z.2))) ∧
      ∀ (r : ℝ) (f : ℂ → ℂ), Lau.Neat r f → Lau.Wall I (off I (line p I second z.2)) r f →
        Lau.Wall I (seenTwo I second E (line p I second z.2) (stopAt p I second n i z.2)) r f →
          Tendsto (fun w => hvalue (M₁ z.2) (look I (f w)) - hvalue (M z.2) (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) (by
      filter_upwards [hl, ae_restrict_of_ae c1, ae_restrict_of_ae c2] with h a1 a2 a3
      exact ⟨rfl, a1, a3 (mem_univ _) a1, a2 (mem_univ _) a1⟩))
  have h2 := push (T := fun A => Law.Neat I A second) hK.1 (N79_1.neatStep p hp hL I hI hs hma second)
  filter_upwards [h1, h2, Rai.off_law hp hL hI hs hK hloc hm, heldTurn N79_1Rul.Lau.launchStep p hp hL I hI hs hma second K hK]
    with A a1 a2 ⟨a3, a4, a5⟩ a6 D hDA a w ha hrw hlw
  have hD : D ∈ I.disks A second := hDA.elim (fun h => h.1) fun h => h.1
  have hpol : pole ∉ closure D.U := (a6 D hDA a w ha hrw hlw).2.2.1
  have key := word_mean hI hD a2 a4 a5 ha hlw
  filter_upwards [a1] with h ⟨b1, b2, b3, b4⟩ hEh
  refine ⟨∅, fun x _ hev => ?_⟩
  rw [b1] at b2 b3 b4
  have e : seenTwo I second E A (stopAt p I second n i h) = offTwo I A (stopAt p I second n i h) := ite_eq_left ⟨hEh, b2⟩
  rw [e] at b4
  have hle : offTwo I A (stopAt p I second n i h) ≤ off I A := ((sub_offTwo (offTwo I A (stopAt p I second n i h)).isOpen A _).1 subset_rfl).1
  obtain ⟨r, c1, c2⟩ := half_in hD hpol hI a2 hle x hev
  have c3 : Lau.Wall I (off I A) r fun z => localCoord D.chart (x + z) :=
    ⟨fun z hz => ⟨(c2.1 hz).1, hle (c2.1 hz).2⟩, fun y hy hs' => ?_⟩
  · have hz := b4 r _ c1 c3 c2
    have h4 : Tendsto (fun y : ℂ => y - x) (𝓝[H] (x : ℂ)) (𝓝[H] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ => y - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) := (continuous_id.sub continuous_const).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        show 0 < (y - (x : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
    have h5 := (hz.comp h4).neg
    rw [neg_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev] with z z1 z2
    have k1 : w.mean p.q z = m A (place I D z) + Rdg.add p I second D a z := key z1
    have k2 : hvalue (M₁ h) (place I D z) = m A (place I D z) := b3 (hle z2)
    show -(hvalue (M₁ h) (look I (localCoord D.chart (x + (z - x)))) - hvalue (M h) (look I (localCoord D.chart (x + (z - x))))) = _
    rw [add_sub_cancel]
    show -(hvalue (M₁ h) (place I D z) - hvalue (M h) (place I D z)) = _
    rw [k1, k2]; ring
  · have e2 : (x : ℂ) + (y : ℝ) = ((x + y : ℝ) : ℂ) := by push_cast; ring
    simp only [e2] at hs' ⊢
    obtain ⟨n1, n2⟩ := real_out hD hpol (x + y)
    exact wall_off hI hD a2 hs' n2 n1

end IGBlueprint.Lib.N79_1RulPstFrw
