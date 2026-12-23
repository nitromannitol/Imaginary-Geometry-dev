import IGBlueprint.Lib.N65_1FinArmCel
import IGBlueprint.Lib.N62_6FinQRd

/-!
# Node 65.1, `ArmStep`: the event of a window holds in the root half-plane

`const_ae`: the line of a constant height from a fixed point, in the field of the arrival of a bank. `cell_event`: for a fixed point `ξ` and a fixed window, the
event of the window holds almost surely for each chord of the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N64_4Fin (arr chd slit_ae)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nlyr nwrd Rdg nlyr_rdg)
open IGBlueprint.Lib.N63_6Fin (lyr flp)
open IGBlueprint.Lib.N65_3Fin (cond_pair flp_lyr arr_meas turns_null nrun_meas nrun_half piece_meas nmap_aem)

variable {K : ℝ} {s t : Side} {U : Set (Word × (Curve × HField))}

/-- The height which is added to the centered field of the bank. -/
def eo (K : ℝ) (s : Side) (h₀ : ℝ) : ℝ := h₀ - s.rootHeight K + π * chi (dual K)

theorem const_ae (hK : narrow K) (hU : MarkSet (dual K) U) {h₀ : ℝ} (hh : |h₀| < lam (dual K)) (s t : Side) (ξ : ℝ) :
    ∀ᵐ g ∂JR K s, ∃ β, (cw (dual K) h₀, (β, moveField hWin (ξ:ℂ) 0 (shift (arr K s t g).h (eo K s h₀)))) ∈ U := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hL : HasLawOn (s.rootLaw K) (rootSigned K 0) (JR K s) := N49_2Fin.law_root (by linarith [hK.1]) 0
  have m1 : Measurable fun g : HField => shift (centeredOut (dual K) g) (eo K s h₀) := (N14_1.measurable_shift_c _).comp (N56_9Fin.meas_out (dual K))
  have e : (JR K s).map (fun g => shift (centeredOut (dual K) g) (eo K s h₀)) = (StepConstant h₀).law := by
    rw [← hL.2, AEMeasurable.map_map_of_aemeasurable m1.aemeasurable hL.1]
    have h1 := N64_3Fin.root_law (K := K) hk.1 s (h₀ - s.rootHeight K)
    rw [add_sub_cancel] at h1
    rw [← h1]
    congr 1
    funext h
    show shift (centeredOut (dual K) (rootSigned K 0 h)) _ = _
    rw [N64_3Fin.centered_root, N63_1Fin.sh_sh]
    congr 1; unfold eo; ring
  have h2 := cw_law hk hU hh ξ
  rw [← e] at h2
  exact ae_of_ae_map m1.aemeasurable h2

theorem nmap_inc {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : N63_1Fin.Inc (nmap a j) where
  cont := N63_3Fin.nmap_cont S j
  up := by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, (N63_3Fin.nmap_pt S j hz).2, (N63_3Fin.nmap_pt S j hz).1.symm⟩
  inj := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [(N63_3Fin.nmap_pt S j hz).1, (N63_3Fin.nmap_pt S j hw).1] at e
    exact congrArg pt ((nlyr_rdg S j).inj hz hw (OnePoint.coe_injective e))
  diff := (nlyr_rdg S j).hol

theorem nwrd_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (j : ℕ) : nwrd a j = nwrd a' j := by
  unfold nwrd; rw [SameRecord.word_eq h, SameRecord.chosen_eq h]

/-- The word of a chord is measurable. -/
theorem nwrd_aem (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) : AEMeasurable (fun g => nwrd (arr K s t g) j) (JR K s) := by
  obtain ⟨hrm, hun, hidx⟩ := arr_meas h63 hK s t
  have h3 := (N63_6Fin.meas_mem (k := dual K) (θ := t.θ + π - π) (z := -Complex.I⁻¹) (h := centeredOut (dual K)) (N47_2Fin.outerSteps_valid K (s.rootWord K)) hrm hun
    (slit_ae h63 hK s t) j)
  have h4 : AEMeasurable (fun g => (arr K s t g).word j) (JR K s) := (measurable_fst.comp measurable_fst).comp_aemeasurable h3
  have h5 : ∀ σ : Side, AEMeasurable (fun g => σ.select ((arr K s t g).word j).swap ((arr K s t g).word j)) (JR K s) := fun σ => by
    cases σ with
    | right => exact h4
    | left => exact N63_3Fin.meas_swap.comp_aemeasurable h4
  have h6 : Measurable fun p : Side × (Side → Word) => p.2 p.1 := measurable_from_prod_countable_right fun t => measurable_pi_apply t
  have h7 : AEMeasurable (fun g => (arr K s t g).chosen) (JR K s) :=
    (measurable_from_top (f := fun m : ℤ => if m ≤ 0 then Side.right else Side.left)).comp_aemeasurable hidx
  exact h6.comp_aemeasurable (h7.prodMk (aemeasurable_pi_iff.2 h5))

/-- **The event of one window** of the chord `j`. -/
theorem cell_event (h63 : N63_7Fin.Goal) (hK : narrow K) (hU : MarkSet (dual K) U) {h₀ : ℝ} (hh : |h₀| < lam (dual K)) (s t : Side) (j : ℕ) (ξ x₁ q p₀ p p' : ℝ)
    (r : ℚ) (h0 : 0 ≤ p₀) (h01 : p₀ ≤ p) (hpp : p < p') (hp1 : p' < 1) : ∀ᵐ g ∂JR K s, let a := arr K s t g
      j ≤ a.turns → Win (dual K) (nwrd a j) (nmap a j) (nrun a j) ξ h₀ x₁ r q p₀ p p' →
        Hit (dual K) h₀ (eo K s h₀) q U (((nrun a j).part p p').map (nmap a j)) a.h ξ := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hT := turns_null h63 hK s t j
  have hsl := slit_ae h63 hK s t
  have hp1' : p ≤ 1 := (hpp.trans hp1).le
  have key := cond_pair h63 hK s t j (E := {g | Win (dual K) (nwrd (arr K s t g) j) (nmap (arr K s t g) j) (nrun (arr K s t g) j) ξ h₀ x₁ r q p₀ p p' →
        Hit (dual K) h₀ (eo K s h₀) q U (((nrun (arr K s t g) j).part p p').map (nmap (arr K s t g) j)) (arr K s t g).h ξ} ∩ {g | j ≤ (arr K s t g).turns})
    ((nullMeasurableSet_restrict hT).1 ?_)
    (R := fun a x => Rel (dual K) U (nwrd a j) (nmap a j) ξ (x.1.map a.chosen.toRight) (flp a.chosen x.2)) (fun a a' x h hh' => ?_) ?_ ?_
  · exact key.mono fun g hg hj => (hg hj).1
  · exact event_null hU.car.1 (nwrd_aem h63 hK s t j).restrict (fun z hz => (nmap_aem h63 hK s t j hz).restrict) (nrun_meas h63 hK s t j).restrict
      (piece_meas h63 hK s t j h0 h01 hp1') (piece_meas h63 hK s t j (h0.trans h01) hpp.le hp1.le) (N56_9Fin.meas_out (dual K)).aemeasurable aemeasurable_const
  · show Rel _ _ _ _ _ _ _
    rw [N63_3Fin.nmap_same h j, nwrd_same h j, SameRecord.chosen_eq h]; exact hh'
  · filter_upwards [hsl, const_ae hK hU hh s t ξ, (ae_restrict_iff'₀ hT).1 (nrun_half h63 hK s t j)] with g S h2 h3 hj hR
    refine ⟨fun W => ?_, hj⟩
    have hR' : Rel (dual K) U (nwrd (arr K s t g) j) (nmap (arr K s t g) j) ξ (nrun (arr K s t g) j) (nlyr (arr K s t g) j) := by
      rw [← flp_lyr]; exact hR
    exact W.hit hk hU (nmap_inc S j) (nlyr_rdg S j) hR' h2 hh h0 h01 hpp hp1 (h3 hj)
  · intro g a S hj hleg
    have h5 : (nwrd a j).legal := by
      unfold nwrd; cases a.chosen
      · exact N19_1Cor.legal_swap hleg
      · exact hleg
    have h6 := rel_ae hk hU (nmap_inc S j) h5 ξ
    revert h6
    unfold nwrd
    cases a.chosen with
    | right =>
      intro h6
      refine h6.mono fun x hx => ?_
      rw [show Side.right.toRight = id from rfl, N1_1.map_id]; exact hx
    | left =>
      intro h6
      rw [show Side.left.select (a.word j).swap (a.word j) = (a.word j).swap from rfl, ← N62_6Fin.paired_mir hk.1 hleg.1] at h6
      exact ae_of_ae_map N62_6Fin.meas_twin.aemeasurable h6

end IGBlueprint.Lib.N65_1Fin.ArmS
