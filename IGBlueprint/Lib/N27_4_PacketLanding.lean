import IGBlueprint.Lib.N27_4_ReceiverExit
import IGBlueprint.Lib.N27_4_ReceiverTail
import IGBlueprint.Lib.N27_4_CoverPacket
import IGBlueprint.Lib.N27_4_ReadLanding

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem packet_landing {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {e : Side}
    {h : HeldCut e.opp.sign Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε)
    (hd : DifferentiableOn ℂ P H) (ha : a = fun u => value ((Ψ w).1.run u))
    (hb : b = fun u => value ((Ψ w).2.run u))
    (hs : localRec_sRec Ψ j w = s₀) (hu : localRec_tRec Ψ j w = t₁)
    {s t l : ℝ} (hss : s₀ ≤ s) (ht : t ∈ Ico t₁ 1) (he : a s = b t)
    (htR : (Q.η (φ t)).im = 0) (hq : (j.q_inc : ℝ) < t₁)
    (hw : ∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
      ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε)
    (hl : l ∈ Ioo s 1) (ha' : ContinuousOn a (Icc 0 1)) (hin : MapsTo a (Icc s₀ l) j.D.ball)
    (hnear : dist (b t₁) j.D.center < (j.D.rad : ℝ)*3/4)
    (hsmall : K' ⊆ ball j.D.center ((j.D.rad : ℝ)*7/8))
    (hsep : ∃ ρ > 0, K' ⊆ ball (a s) ρ ∧
      ∀ (i : LocalRecSpec p) (F : ℂ → ℂ), MapsTo F (halfDisk 4) (ball (a s) ρ) →
        l ≤ localRec_uEx Ψ i w → ∃ m : ℕ, ∀ n : ℕ, denseHPt n ∈ halfDisk 4 → ∀ r : ℚ,
          localRec_uEx Ψ i w ≤ (r : ℝ) → (r : ℝ) ≤ 1 →
          1 / ((m : ℝ) + 1) < dist (F (denseHPt n)) (a r))
    (hgap : ∀ v ∈ Icc (0 : ℝ) 1, (j.D.δ : ℝ) < dist (a v) (rotPole j.D (pythUnit j.u)) ∧
      (v ≤ t → (j.D.δ : ℝ) < dist (b v) (rotPole j.D (pythUnit j.u))))
    (hout : (j.D.rad : ℝ) < dist (a 1) j.D.center ∧ (j.D.rad : ℝ) < dist (b 1) j.D.center ∧
      (j.D.rad : ℝ) < dist (b 0) j.D.center) :
    ∃ i : LocalRecSpec p, CoverPacket e Ψ i w s t ∧
      MapsTo (fun z => f (localRec_F Ψ i w z)) (halfDisk 4) (P '' H) := by
  obtain ⟨q, hqq, hparam, hmaps, himg, hsec, htarget⟩ := read_landing d hd ha hb hs hu ht htR hw
  have es : localRec_sRec Ψ (scaleSpec j q hqq) w = s₀ :=
    (show localRec_sRec Ψ (scaleSpec j q hqq) w = localRec_sRec Ψ j w from rfl).trans hs
  have et : localRec_tRec Ψ (scaleSpec j q hqq) w = t₁ :=
    (show localRec_tRec Ψ (scaleSpec j q hqq) w = localRec_tRec Ψ j w from rfl).trans hu
  obtain ⟨hr1, -⟩ := receiver_exit (Ψ := Ψ) (w := w) (j := scaleSpec j q hqq) (s := s₀) (d := l) es
    (hss.trans_lt hl.1) hl.2 (by rw [ha] at ha'; exact ha')
    (fun v hv => by have := hin hv; rw [ha] at this; exact this) (by rw [ha] at hout; exact hout.1)
  obtain ⟨ρ, -, hK, htail⟩ := hsep
  have htl := htail (scaleSpec j q hqq) _ (fun z hz => hK (hmaps hz)) hr1
  refine ⟨scaleSpec j q hqq, ?_, himg⟩
  have hs0 : 0 < s₀ := h.s_mem.1
  have ht1 : (j.q_inc : ℝ) < t₁ := hq
  refine ⟨hparam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [es]; exact ⟨hs0, hss⟩
  · rw [et]; exact ⟨ht1, ht.1⟩
  · rw [es]
    refine ⟨l, hl, fun v hv => ?_⟩
    have := hin hv
    rw [ha] at this; exact this
  · rw [ha] at htl; exact htl
  · rw [et]
    obtain ⟨l', hl', hv⟩ := hsec
    refine ⟨l', hl', fun v hv' => ?_⟩
    have := hv v hv'
    rw [hb] at this; exact this
  · rw [et]; rw [hb] at hnear; exact hnear
  · intro v hv
    have := hgap v hv
    rw [ha, hb] at this; exact this
  · exact fun z hz => hsmall (hmaps hz)
  · rw [ha, hb] at hout; exact hout
  · have h1 : value ((Ψ w).1.run s) = value ((Ψ w).2.run t) := by
      rw [ha, hb] at he; exact he
    rw [hb] at htarget
    rw [h1]
    exact htarget

end IGBlueprint.Lib.N27_4
