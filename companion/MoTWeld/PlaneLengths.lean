import MoTWeld.BeadPiece
import MoTWeld.PieceEnds
import MoTWeld.PieceGeometry
import MoTWeld.PlaneShores
import MoTWeld.StripMedian
import MoTWeld.StripTranslation
import MoTWeld.TranslatedArea
import MoT.S13C0

/-!
# The statement of 76.2 for the curve from `0` to `∞`

Existence: the beads of the components, centered at their medians. Uniqueness: a bead which pulls back the field has, up to a real translation of the
strip, the field and the banks of the component with the same domain, and the length read on the time line does not see the translation. So for every
resolving sequence the lengths on the time line are those of the shores of the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneLengths

open MoT.Anc

variable {γ : ℝ} {c : Curve} {h : PlaneField} {d : CutData}

/-- The strip form of the entry `m`. -/
def strp (γ : ℝ) (d : CutData) (m : ℕ) : Fld quantumStrip := chg γ quantumStrip Complex.exp (fieldAt d.out m)

/-- The readings of one entry: its area is in `(0,∞)`, and both shores have their length along all radii, equal to the bank length. -/
def Reads (γ : ℝ) (d : CutData) (m : ℕ) : Prop :=
  (AreaLimit γ (strp γ d m) (areaLimit γ (strp γ d m)) ∧ areaLimit γ (strp γ d m) univ ∈ Ioo 0 ⊤) ∧
    ∀ s, StripLengthLimit γ (stripShore (strp γ d m) s) (stripLengthLimit γ (stripShore (strp γ d m) s)) ∧
      (stripLengthLimit γ (stripShore (strp γ d m) s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ (fieldAt d.out m) s

theorem pole_plane : pole ∉ planeRegion := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

/-- The chart of an entry. -/
theorem conf_piece (hd : IsSlitCut γ (h, fun _ => c) d) {m : ℕ} (hm : (d.out m).isSome) : Conf (localCoord (d.piece m).F) hWin ⊤ := by
  have hp := SlitPieces.piece_of hd hm
  have hpU : pole ∉ (d.piece m).U := fun h' => by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e] at h'; exact pole_plane (connectedComponentIn_subset _ _ h').1
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin (hp.2 .left).1 hpU
  exact ⟨d1, b1.injOn, fun _ _ => trivial⟩

/-- A field which is pulled by a conformal chart is the change of chart. -/
theorem field_eq {f : ℂ → ℂ} (hf : Conf f quantumStrip ⊤) {k : Fld quantumStrip}
    (H : PullAdd f (fun z => quantumQ γ * Real.log ‖deriv f z‖) h k) : k = chg γ quantumStrip f h := by
  refine IGBlueprint.Lib.N4_1.pullAdd_unique (fun z hz => hf.deriv_ne hz) H fun φ => ?_
  obtain ⟨P, p1, p2, -, p4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps (hf.corr_cont γ)
  refine ⟨P φ, p1 φ, p4 φ, ?_⟩
  unfold chg
  rw [p2]
  simp only [corr, quantumQ_eq]

/-- **A resolving bead is a translate of the entry with the same domain.** -/
theorem bead_shift (hc : S13C0.OnceDense c) (h0 : c.start = pt 0) (hd : IsSlitCut γ (h, fun _ => c) d) {B : QuantumBead}
    (hB : B.pullsField γ c h) : ∃ m, (d.out m).isSome ∧ (d.piece m).U = B.openDisk ∧ ∃ a : ℝ,
      B.field = JumpLaw.tr a (strp γ d m) ∧ ∀ s y, B.bank s y = (d.piece m).u s (Real.exp (a + s.sign * y)) := by
  obtain ⟨p, hp, hU, hF, hu⟩ := BeadPiece.beadPiece B c h0 hB.1
  obtain ⟨m, hm, hmU⟩ := SlitPieces.entry_of hd hp
  obtain ⟨α, hα, hz, -, hb, -, -⟩ := S13C0.determined (S13C0.goodWalls_slit (c := fun _ => c) hc) hp (SlitPieces.piece_of hd hm) hmU.symm
    pole_plane
  refine ⟨m, hm, hmU.trans hU, Real.log α, ?_, fun s y => ?_⟩
  · have hf := conf_piece hd hm
    have ht := JumpLaw.conf_tr (Real.log α)
    have hc' := hf.comp (conf_exp.comp ht)
    have e : EqOn (localCoord B.strip) (localCoord (d.piece m).F ∘ (Complex.exp ∘ fun z => z + (Real.log α : ℂ))) (points quantumStrip) := by
      intro z hzs
      have h1 : z ∈ closure stripArea := subset_closure (by rwa [points_strip] at hzs)
      have h2 : Complex.exp z ∈ points hWin := conf_exp.maps hzs
      show value (B.strip (pt z)) = value ((d.piece m).F (pt (Complex.exp (z + (Real.log α : ℂ)))))
      rw [hF z h1, hz _ h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hα, mul_comm]
    have hB' : Conf (localCoord B.strip) quantumStrip ⊤ :=
      ⟨hc'.diff.congr e, hc'.inj.congr e.symm, fun _ _ => trivial⟩
    rw [field_eq hB' hB.2, JumpLaw.tr_chg γ]
    unfold strp
    rw [S16C3B.field_of hd hm, chg_comp γ conf_exp ht, chg_comp γ hf (conf_exp.comp ht)]
    refine Lib.N21_2Fin.pullAdd_congr_window h e fun z hz => ?_
    simp only [corr, e.deriv quantumStrip.isOpen hz]
  · rw [hu, hb s _ (Real.exp_pos _), Real.exp_add, Real.exp_log hα]

theorem u_meas (hd : IsSlitCut γ (h, fun _ => c) d) {m : ℕ} (hm : (d.out m).isSome) (s : Side) :
    AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) :=
  ((SlitPieces.piece_of hd hm).2 s).2.2.2.2.1.aemeasurable measurableSet_Ioi

/-- **The length on the time line does not see the translation.** -/
theorem length_shift (hd : IsSlitCut γ (h, fun _ => c) d) {m : ℕ} (hm : (d.out m).isSome) (hR : Reads γ d m) {B : QuantumBead} {a : ℝ}
    (hf : B.field = JumpLaw.tr a (strp γ d m)) (hb : ∀ s y, B.bank s y = (d.piece m).u s (Real.exp (a + s.sign * y))) (s : Side) :
    (B.length γ s).map (B.bank s) = (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) := by
  have hv : Measurable (JumpLaw.mv (s.sign * a)) := (JumpLaw.mv _).continuous.measurable
  have hw : Measurable fun y : ℝ => Real.exp (a + s.sign * y) := by fun_prop
  have e1 : (B.length γ s).map (fun y => Real.exp (a + s.sign * y)) = bankLen γ (fieldAt d.out m) s := by
    unfold QuantumBead.length QuantumBead.shoreField
    rw [hf, JumpLaw.tr_shore, JumpLaw.limit_tr, Measure.map_map hw hv, ← (hR.2 s).2]
    congr 1
    funext y
    show Real.exp (a + s.sign * (y + -(s.sign * a))) = _
    congr 1
    cases s <;> simp [Side.sign]
  have hu := u_meas (γ := γ) hd hm s
  rw [← e1] at hu ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hu hw.aemeasurable]
  congr 1
  funext y; exact hb s y

/-- **The clocks of 76.2 are the clocks of `MoT`**, for every resolving sequence. -/
theorem shore_eq (hc : S13C0.OnceDense c) (h0 : c.start = pt 0) (hd : IsSlitCut γ (h, fun _ => c) d) (hg : Sk16.SlitGeometry c d)
    (hR : ∀ m, (d.out m).isSome → Reads γ d m) {D : ℕ → QuantumBead} (hD : resolvesBeads γ c h D) (s : Side) :
    alongShore γ D s = shoreLen γ d s := by
  choose e he heU a hf hb using fun n => bead_shift hc h0 hd (hD.2.1 n).1
  have hinj : Function.Injective e := fun n k hnk => hD.1 (by show (D n).openDisk = (D k).openDisk; rw [← heU n, ← heU k, hnk])
  ext S hS
  unfold alongShore shoreLen
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  rw [← hinj.tsum_eq (f := fun m => (if (d.out m).isSome then (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) else 0) S)]
  · refine tsum_congr fun n => ?_
    rw [length_shift hd (he n) (hR _ (he n)) (hf n) (hb n) s]
    simp only [he n, ite_true]
  · intro m hm
    by_cases h1 : (d.out m).isSome
    · have hU : (d.piece m).U ∈ componentsOf c.traceᶜ := Sk16.piece_comp (q := (h, fun _ => c)) hd hg h1
      rw [← hD.2.2] at hU
      obtain ⟨n, hn⟩ := hU
      exact ⟨n, (hg.comps _ (Sk16.piece_comp (q := (h, fun _ => c)) hd hg h1)).unique ⟨he n, (heU n).trans hn⟩ ⟨h1, rfl⟩⟩
    · exact absurd (by simp [h1]) hm

/-- The two ends of the time line have no length. -/
theorem shore_ends (hd : IsSlitCut γ (h, fun _ => c) d) (hends : ∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1)
    (s : Side) : shoreLen γ d s {0, 1} = 0 := by
  have hS : MeasurableSet ({0, 1} : Set ℝ) := (Set.toFinite _).measurableSet
  unfold shoreLen
  rw [Measure.sum_apply _ hS, ENNReal.tsum_eq_zero]
  intro m
  split_ifs with hm
  · rw [Measure.map_apply_of_aemeasurable (u_meas hd hm s) hS]
    have h1 : (d.piece m).u s ⁻¹' {0, 1} ⊆ (Ioi 0)ᶜ := fun x hx hx0 => by
      have h2 : (d.piece m).u s x ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) :=
        ((SlitPieces.piece_of hd hm).2 s).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ hx0
      have h3 := hends m hm s
      rcases hx with h4 | h4
      · rw [h4] at h2; exact lt_asymm h2.1 h3.1
      · rw [mem_singleton_iff.1 h4] at h2; exact lt_asymm h2.2 h3.2
    refine measure_mono_null h1 ?_
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
  · simp

/-- **Existence**: the entries of the list, centered at their medians. -/
theorem exists_beads (h0 : c.start = pt 0) (h1 : c.finish = pole) (hd : IsSlitCut γ (h, fun _ => c) d) (hg : Sk16.SlitGeometry c d)
    (hends : ∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) (hinf : {m | (d.out m).isSome}.Infinite)
    (hR : ∀ m, (d.out m).isSome → Reads γ d m) : ∃ D, resolvesBeads γ c h D := by
  set e : ℕ → ℕ := Nat.nth fun m => (d.out m).isSome with he
  have hr : range e = {m | (d.out m).isSome} := Nat.range_nth_of_infinite hinf
  have hi : Function.Injective e := Nat.nth_injective hinf
  have hs : ∀ n, (d.out (e n)).isSome := fun n => (hr.subset (mem_range_self n) : _ ∈ {m | (d.out m).isSome})
  have hcomp : ∀ {m}, (d.out m).isSome → IsComp c.traceᶜ (d.piece m).U := fun hm => Sk16.piece_comp (q := (h, fun _ => c)) hd hg hm
  refine ⟨fun n => slitBead γ (d.piece (e n)) h (Disk.med (areaLimit γ (strp γ d (e n)))), fun n k hnk => ?_, fun n => ⟨?_, ?_⟩, ?_⟩
  · exact hi ((hg.comps _ (hcomp (hs k))).unique ⟨hs n, hnk⟩ ⟨hs k, rfl⟩)
  · exact PieceChart.pieceGeometry γ (h, fun _ => c) d _ hd hg h0 h1 (e n) (hs n) (hends _ (hs n))
  · have e1 : (slitBead γ (d.piece (e n)) h (Disk.med (areaLimit γ (strp γ d (e n))))).field = centerDiskAtMedian γ (strp γ d (e n)) := by
      rw [Disk.center_eq]
      unfold strp
      rw [S16C3B.field_of hd (hs n)]; rfl
    rw [e1]
    exact Labelled.centered_center (hR _ (hs n)).1.1 (hR _ (hs n)).1.2
  · ext U
    constructor
    · rintro ⟨n, rfl⟩; exact hcomp (hs n)
    · intro hU
      obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hg.comps U hU
      obtain ⟨n, rfl⟩ : m ∈ range e := hr ▸ hm
      exact ⟨n, rfl⟩

/-- **76.2 for the curve from `0` to `∞`.** -/
theorem forwardLengths :
    ∀ (γ W : ℝ), Rng γ W → ∀ P : Measure PlaneField, planeUnitPinned γ W P →
    ∀ᵐ x ∂(wpTrace (γ ^ 2) (W - 2) 0).prod P, S13C0.OnceDense x.1 ∧ x.1.start = pt 0 ∧ x.1.finish = pole ∧
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧ ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D → DiffuseLimits γ D →
        alongShore γ D .left = alongShore γ D .right ∧ ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  intro γ W hR P hP
  filter_upwards [PlaneShores.planeShores γ W hR P hP] with x ⟨hc, h0, h1, d, hd, hg, hends, hinf, heq, hnull, hread⟩
  refine ⟨hc, h0, h1, exists_beads h0 h1 hd hg hends hinf hread, fun D hD _ => ?_⟩
  have key := shore_eq hc h0 hd hg hread hD
  refine ⟨by rw [key, key, heq], fun s => ?_⟩
  rw [key]
  exact measure_mono_null (repeatedTimes_sub x.1) (measure_union_null (hnull s) (shore_ends hd hends s))

end MoT.Weld.PlaneLengths
