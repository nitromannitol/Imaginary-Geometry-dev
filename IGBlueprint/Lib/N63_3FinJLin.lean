import IGBlueprint.Lib.N63_3FinRet
import IGBlueprint.Lib.N62_6FinFlw

/-!
# Node 63.3: the boundary lines of the outward field

`lnw`, `lnm`, `lnc`: the word, the field and the path of the line from the real point `y` with the angle `φ`, for the outward data of the bare word, seen from
its root. `lin_str`: a legal line is the path of a good stage. `lin_cvd`: it follows the curves of the plane field. `lin_fam`, **`lin_host`**: the same in a
clean host, for each rational `y` and each angle `s.θ + n * (2 * π)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N63_1Fin (Cvd Ji Rys)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)

/-- The word of the line. -/
def lnw (K y φ : ℝ) : Word := (Word.bare.outerSteps K).word (dual K) y φ
/-- The field of the line, seen from its root. -/
def lnm (K y φ : ℝ) (g : HField) : HField := N62_6Fin.mvf (dual K) y φ (centeredOut (dual K) g)
/-- The line, seen from its root. -/
def lnc (K y φ : ℝ) (g : HField) : Curve := N62_6Fin.chd (Word.bare.outerSteps K) (dual K) y φ (centeredOut (dual K) g)

/-- **The law of a line and its field.** -/
theorem lin_law {k : ℝ} {d : Steps} (hk : flowing k) (hd : d.valid) (x φ : ℝ) :
    AEMeasurable (fun h => (N62_6Fin.chd d k x φ h, N62_6Fin.mvf k x φ h)) d.law ∧
      d.law.map (fun h => (N62_6Fin.chd d k x φ h, N62_6Fin.mvf k x φ h)) = paired k (d.word k x φ) := by
  have hP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hd
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hd (x := x) (θ := φ) (N27_4Fin.gff_law hd)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered d k x φ) hA
  have h2 : (fun h => (N62_6Fin.chd d k x φ h, N62_6Fin.mvf k x φ h)) =ᵐ[d.law]
      fun h => ((completedTrace (Γ h) (ζ h)).map (translate (-(x : ℂ))), h' h) := by
    filter_upwards [h1] with h h1
    have h3 : N62_6Fin.mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
    unfold N62_6Fin.chd
    rw [h3, h1]
  exact ⟨hA.1.congr h2.symm, by rw [Measure.map_congr h2]; exact hA.2⟩

variable {K y φ : ℝ} {s : Side}

/-- What holds for almost every chord holds for the line. -/
theorem lin_ae (hK : narrow K) {P : Curve × HField → Prop} (h : ∀ᵐ z ∂paired (dual K) (lnw K y φ), P z) :
    ∀ᵐ g ∂Word.bare.field K, P (lnc K y φ g, lnm K y φ g) := by
  obtain ⟨h1, h2⟩ := lin_law (N56_9Fin.flowing_dual hK.1) (N47_2Fin.outerSteps_valid K .bare) y φ
  change ∀ᵐ z ∂paired (dual K) ((Word.bare.outerSteps K).word (dual K) y φ), P z at h
  rw [← h2] at h
  have h3 := ae_of_ae_map h1 h
  rw [← N56_9Fin.out_law K Word.bare] at h3
  exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h3

theorem lin_aem (hK : narrow K) : AEMeasurable (lnc K y φ) (Word.bare.field K) := by
  have h1 := measurable_fst.comp_aemeasurable (lin_law (N56_9Fin.flowing_dual hK.1) (N47_2Fin.outerSteps_valid K .bare) y φ).1
  rw [← N56_9Fin.out_law K Word.bare] at h1
  exact h1.comp_measurable (N56_9Fin.meas_out _)

/-- **A legal line is the path of a good stage.** -/
theorem lin_str (hK : narrow K) (hl : (lnw K y φ).legal) {S : Set Sample} (hS : Carrier (dual K) S) :
    ∀ᵐ g ∂Word.bare.field K, ∃ X, Str (dual K) S (lnw K y φ) (lnm K y φ g) (lnc K y φ g) X := by
  obtain ⟨U, -, h1, h2⟩ := exists_strands (N56_9Fin.flowing_dual hK.1) hS
  filter_upwards [lin_ae hK (h1 _ hl)] with g h3 using (h2 _ _ _ hl h3).1

/-- The chart of the line in the plane of the arrival. -/
theorem trn_loc (y : ℝ) (z : ℂ) : translate (y : ℂ) (pt z) = pt (localCoord (translate (y : ℂ)) z) := rfl

theorem trn_H (y : ℝ) {z : ℂ} (hz : z ∈ H) : localCoord (translate (y : ℂ)) z ∈ H := N63_1Fin.H_real hz y

/-- **The field of a line, read from the plane field.** -/
theorem lnm_rdg (K y : ℝ) (s : Side) (n : ℤ) (g : HField) :
    Rdg (chi (dual K)) s.opp.θ (Ji ∘ localCoord (translate (y : ℂ))) (lnm K y (s.θ + n * (2 * π)) g) (-g) := by
  set φ := s.θ + n * (2 * π) with hφ
  have hm : ∀ t : ℝ, MapsTo (fun z : ℂ => z + (t : ℂ)) (points hWin) (points hWin) := fun t z hz => N63_1Fin.H_real hz t
  have e1 : lnm K y φ g = shift (moveField hWin (y : ℂ) 0 (centeredOut (dual K) g)) (φ * chi (dual K)) := by
    have e := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z : ℂ => z + (y : ℂ)) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hm y)
      (g := fun _ => 0) (g' := fun _ => φ * chi (dual K)) continuousOn_const 0 (-(φ * chi (dual K))) (fun z _ => by simp) (centeredOut (dual K) g)
    rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at e
    show pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => φ * chi (dual K)) (centeredOut (dual K) g) = _
    rw [e]; rfl
  rw [e1]
  have r := (((shift_rdg (chi (dual K)) φ (moveField hWin (y : ℂ) 0 (centeredOut (dual K) g))).comp (move_rdg (chi (dual K)) y _)).comp
    (out_rdg (dual K) g)).turn (s.select 0 1 - n)
  have e2 : φ + 0 + -π + ((s.select 0 1 - n : ℤ) : ℝ) * (2 * π) = s.opp.θ := by
    rw [hφ]
    cases s <;> simp only [Side.select, Side.θ, Side.sign, Side.opp] <;> push_cast <;> ring
  rw [e2] at r
  exact r

theorem lin_cont (y : ℝ) : ContinuousOn (exchange ∘ translate (y : ℂ)) (closure half) :=
  (N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)).continuousOn

/-- **The line follows the curves of the plane field.** -/
theorem lin_cvd (hK : narrow K) (s : Side) (y : ℝ) (n : ℤ) (hl : (lnw K y (s.θ + n * (2 * π))).legal) {ι : Type} [Countable ι] {q : ℕ → ℂ}
    {ws : ι → Window × Window} (hq : denseList hWin q) (hws : Basis (points hWin) ws) :
    ∀ᵐ g ∂Word.bare.field K, Cvd (lnc K y (s.θ + n * (2 * π)) g) (exchange ∘ translate (y : ℂ)) (cds (dual K) s.opp.θ q ws (-g)) := by
  have hk := N56_9Fin.flowing_dual hK.1
  set φ := s.θ + n * (2 * π) with hφ
  have R := lnm_rdg K y s n 0
  obtain ⟨A₀, hA₀, -⟩ := R.ex
  have h1 := chord_fix hk hl .right R.hol R.inj R.maps hA₀ (lin_cont y) (fun z hz => exc_pt (trn_H y hz)) hq hws s.opp.θ
  rw [← N4_1.paired_snd' hk.1 hl.1] at h1
  have h2 := ae_of_ae_map measurable_snd.aemeasurable h1
  have h3 : ∀ᵐ z ∂paired (dual K) (lnw K y φ), ∀ h : Fld hWin, Rdg (chi (dual K)) s.opp.θ (Ji ∘ localCoord (translate (y : ℂ))) z.2 h →
      Cvd z.1 (exchange ∘ translate (y : ℂ)) (cds (dual K) s.opp.θ q ws h) := by
    filter_upwards [h2, (N47_2Fin.Wal.jointGraph_spec.2 (dual K) (lnw K y φ) hk.1 hl.1).2] with z a b h hR
    have c := a h hR
    have e : (jointGraph ((dual K, lnw K y φ), z.2)).map Side.right.toRight = z.1 := by
      rw [show (Side.right.toRight : SphereMap) = id from rfl, N1_1.map_id]; exact b
    rwa [e] at c
  filter_upwards [lin_ae hK h3] with g h4 using h4 _ (lnm_rdg K y s n g)

/-- **A legal line is a family of curves of the lens field.** -/
theorem lin_fam (hK : narrow K) (s : Side) (y : ℝ) (n : ℤ) (hl : (lnw K y (s.θ + n * (2 * π))).legal) :
    Fam K s.opp.θ (fun G => lnc K y (s.θ + n * (2 * π)) (-G)) (fun _ => exchange ∘ translate (y : ℂ)) := by
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep (N56_9Fin.flowing_dual hK.1)
  have hY := lin_aem (φ := s.θ + n * (2 * π)) (y := y) hK
  have hYt : ∀ᵐ g ∂Word.bare.field K, (lnc K y (s.θ + n * (2 * π)) g).trace ⊆ closure half := (lin_str hK hl hS).mono fun g ⟨X, H⟩ => by
    rw [← H.path]; exact H.good.upper
  refine ⟨neg_aem hY, fun p r h1 h2 h3 => ?_, ?_, fun {ι} _ {q} {w} hq hw => ?_⟩
  · have h4 : AEMeasurable (fun g => (lnc K y (s.θ + n * (2 * π)) g).part (p : ℝ) (r : ℝ)) (Word.bare.field K) := (meas_cut p r).comp_aemeasurable hY
    exact neg_aem (N42_1Fin.aemeasurable_mapCurve (ae_of_all _ fun _ => lin_cont y) (fun _ _ => aemeasurable_const) h4
      (hYt.mono fun g hg => (N30_1Subparts.trace_part_subset h1.le h2.le h3.le).trans hg))
  · refine neg_ae (P := fun g => Nic (lnc K y (s.θ + n * (2 * π)) g) (exchange ∘ translate (y : ℂ))) (hYt.mono fun g h1 => ⟨h1, lin_cont y, fun x hx => ?_⟩)
    exact N3_2.mapsTo_exchange (N43_3Fin.maps_translate y hx)
  · refine (neg_ae (lin_cvd hK s y n hl hq hw)).mono fun G hG => ?_
    rwa [neg_neg] at hG

/-- What is known about the lines of one host. -/
structure Lns (S : Set Sample) (d : Host) : Prop where
  str : ∀ (s : Side) (y : ℚ) (n : ℤ), (lnw d.K y (s.θ + n * (2 * π))).legal →
    ∃ X, Str (dual d.K) S (lnw d.K y (s.θ + n * (2 * π))) (lnm d.K y (s.θ + n * (2 * π)) d.g) (lnc d.K y (s.θ + n * (2 * π)) d.g) X
  cov : ∀ (s : Side) (y : ℚ) (n : ℤ), (lnw d.K y (s.θ + n * (2 * π))).legal →
    Cvd (lnc d.K y (s.θ + n * (2 * π)) d.g) (d.outC ∘ translate ((y : ℝ) : ℂ)) fun i => d.b.arm i s

/-- **The lines in a clean host.** -/
theorem lin_host (I : Inp) {S : ℝ → Set Sample} (hS : ∀ K, narrow K → Carrier (dual K) (S K)) : Every fun d => Lns (S d.K) d := by
  intro K z L R hK hR
  have h1 : ∀ᵐ g ∂Word.bare.field K, ∀ (s : Side) (y : ℚ) (n : ℤ), (lnw K y (s.θ + n * (2 * π))).legal →
      ∃ X, Str (dual K) (S K) (lnw K y (s.θ + n * (2 * π))) (lnm K y (s.θ + n * (2 * π)) g) (lnc K y (s.θ + n * (2 * π)) g) X :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun y => ae_all_iff.2 fun n => by
      by_cases hl : (lnw K y (s.θ + n * (2 * π))).legal
      · exact (lin_str hK hl (hS K hK)).mono fun g h _ => h
      · exact ae_of_all _ fun g h => absurd h hl
  have h2 := N63_1Fin.up_ae I.h343 I.h344 hK (Ψ := fun g => ∀ (s : Side) (y : ℚ) (n : ℤ), (lnw K y (s.θ + n * (2 * π))).legal →
      ∃ X, Str (dual K) (S K) (lnw K y (s.θ + n * (2 * π))) (lnm K y (s.θ + n * (2 * π)) g) (lnc K y (s.θ + n * (2 * π)) g) X) h1 hR
  have h3 : N50_2Fin.Cln K z L R fun d => ∀ (s : Side) (y : ℚ) (n : ℤ), (lnw K y (s.θ + n * (2 * π))).legal →
      Cvd (lnc K y (s.θ + n * (2 * π)) d.g) (d.outC ∘ translate ((y : ℝ) : ℂ)) fun i => d.b.arm i s := by
    have h4 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun y : ℚ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2
      fun hl : (lnw K y (s.θ + n * (2 * π))).legal => fam_host I hK (lin_fam hK s y n hl) hR
    filter_upwards [h4] with h H i j hc s y n hl
    have h5 := H s y n hl i j hc
    rw [neg_neg] at h5
    exact h5
  filter_upwards [h2, h3] with h a b i j hc
  exact ⟨a i j hc, b i j hc⟩

end IGBlueprint.Lib.N63_3Fin
