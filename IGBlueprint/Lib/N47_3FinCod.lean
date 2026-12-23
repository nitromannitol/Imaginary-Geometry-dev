import IGBlueprint.Lib.N47_3FinOff
import IGBlueprint.Lib.N47_2FinPieSlt
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 47.3: the strands of a program follow the rays of the field

`Act k v i T c`: the turn `i` is the current one of the state `c`, it is a flow line, and `T` is a time of this strand. `piece k i T c`: the strand up
to `T`, in the half-plane. `act_fol`: the interior stretches of these pieces are stretches of countably many curves which are read from the
field (`cds`, node 47.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N43_1Fin (Basis)

local notation "𝕀" => unitInterval

variable {ι : Type} {k : ℝ} {b : Steps} {v : BoundaryPlan} {i : BoundaryTurn} {T : ℝ≥0}

def Act (k : ℝ) (v : BoundaryPlan) (i : BoundaryTurn) (T : ℝ≥0) (c : Outward) : Prop :=
  c.state.done = false ∧ v[c.index]? = some i ∧ (c.state.turn k i.θ).ready ∧ (T : ℝ≥0∞) ≤ (c.state.strand k i.θ).life

def piece (k : ℝ) (i : BoundaryTurn) (T : ℝ≥0) (c : Outward) : Curve := ((c.state.strand k i.θ).segment T).map c.state.chart

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward}

/-- The event `Act` and the piece on it. -/
theorem act_meas (h : MO c Q) (hd : ∀ᵐ ω ∂Q, (c ω).state.done = false)
    (hs : ∀ᵐ ω ∂Q, Mild (c ω) ∧ N42_1Fin.Launch k v (c ω)) :
    NullMeasurableSet {ω | Act k v i T (c ω)} Q ∧
      AEMeasurable (fun ω => piece k i T (c ω)) (Q.restrict {ω | Act k v i T (c ω)}) := by
  have hE : NullMeasurableSet {ω | Act k v i T (c ω)} Q := by
    have h1 : AEMeasurable (fun ω => decide ((c ω).state.done = false)) Q := by
      have : Measurable fun b : Bool => decide (b = false) := fun _ _ => trivial
      exact this.comp_aemeasurable h.done
    have h2 : AEMeasurable (fun ω => decide (v[(c ω).index]? = some i)) Q := by
      have : Measurable fun m : ℕ => decide (v[m]? = some i) := fun _ _ => trivial
      exact this.comp_aemeasurable h.idx
    have h3 := aem_ready (k := k) h i
    have h4 : AEMeasurable (fun ω => ((c ω).state.strand k i.θ).life) Q := aem_life (aem_strand h hd i)
    have e : {ω | Act k v i T (c ω)} = (fun ω => decide ((c ω).state.done = false)) ⁻¹' {true} ∩
        ((fun ω => decide (v[(c ω).index]? = some i)) ⁻¹' {true} ∩ ((fun ω => decide ((c ω).state.turn k i.θ).ready) ⁻¹' {true} ∩
          (fun ω => ((c ω).state.strand k i.θ).life) ⁻¹' Ici (T : ℝ≥0∞))) := by
      ext ω
      simp [Act]
    rw [e]
    exact (h1.nullMeasurableSet_preimage (measurableSet_singleton _)).inter ((h2.nullMeasurableSet_preimage (measurableSet_singleton _)).inter
      ((h3.nullMeasurableSet_preimage (measurableSet_singleton _)).inter (h4.nullMeasurableSet_preimage measurableSet_Ici)))
  refine ⟨hE, ?_⟩
  set Q' := Q.restrict {ω | Act k v i T (c ω)}
  have hac : Q' ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hA : ∀ᵐ ω ∂Q', Act k v i T (c ω) := ae_restrict_mem₀ hE
  have h' := h.mono hac
  have hg : ∀ᵐ ω ∂Q', StrandOK k ((c ω).state.turn k i.θ) ((c ω).state.strand k i.θ) := by
    filter_upwards [hac.ae_le hs, hA] with ω e1 e2
    exact (e1.2 i e2.2.1 ⟨e2.1, e2.2.2.1⟩).ok
  refine aemeasurable_mapCurve ?_ h'.chart (meas_segment (aem_strand (k := k) h' (hac.ae_le hd) i) hg aemeasurable_const) ?_
  · filter_upwards [hac.ae_le hs, hA] with ω e1 e2 using (e1.1 e2.1).1
  · filter_upwards [hg, hA] with ω e1 e2
    rintro p hp
    obtain ⟨r, hr, rfl⟩ := segment_pt e1.reg T hp
    exact N40_1Fin.pt_half e1.reg ((ENNReal.coe_le_coe.2 hr).trans e2.2.2.2)

end Meas

/-- **A piece of a strand follows the curves.** -/
theorem piece_fol (hk : flowing k) {c : Outward} (h : St k b v c) (hg : N42_1Fin.Launch k v c) (hA : Act k v i T c) (hT : 0 < T) {R : ι → Curve}
    {codes : ℕ → OpenPath} (hpc : (c.state.strand k i.θ).interiorPieces c.state.chart codes) (hR : ∀ j n, ∃ p, codes j n = R p) :
    Fol half (piece k i T c).run R := by
  obtain ⟨hd, hidx, hr, hl⟩ := hA
  have hs := (hg i hidx ⟨hd, hr⟩).ok
  set a := c.state.strand k i.θ with ha
  have hη : Continuous a.η := hs.reg.cont
  have hseg : (a.segment T).trace ⊆ closure half := by
    rintro p hp
    obtain ⟨r, hr, rfl⟩ := segment_pt hs.reg T hp
    exact N40_1Fin.pt_half hs.reg ((ENNReal.coe_le_coe.2 hr).trans hl)
  have hFc : ContinuousOn (fun x : ℝ => pt (a.η ((T : ℝ) * x).toNNReal)) 𝕀 :=
    (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  refine fol_piece hk h hd (List.mem_of_getElem? hidx) hs hpc hR hFc ?_ (τ := fun x => ((T : ℝ) * x).toNNReal) ?_ ?_ ?_ fun _ _ => rfl
  · rw [← N5_2.trace_ofFun hFc]; exact hseg
  · intro x hx y hy hxy
    exact (Real.toNNReal_lt_toNNReal_iff (mul_pos hT hy.1)).2 (mul_lt_mul_of_pos_left hxy hT)
  · exact (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
  · intro x hx
    refine lt_of_lt_of_le ?_ hl
    rw [ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe (mul_pos (NNReal.coe_pos.2 hT) hx.1).le]
    exact mul_lt_of_lt_one_right hT hx.2

/-- **The strands of a program follow the curves of the field.** -/
theorem act_fol [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (hb : b.valid)
    (hu : v.valid) (ha : b.permits k v) {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w)
    (hT : 0 < T) (n : ℕ) (i : BoundaryTurn) :
    ∀ᵐ g ∂b.law, Act k v i T (Outward.atStage k b v g n) → Fol half (piece k i T (Outward.atStage k b v g n)).run (cds k i.θ q w g) := by
  have := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu ha n
  have hP := ae_path hk hb hu ha
  have hN : NullMeasurableSet {g | Act k v i T (Outward.atStage k b v g n) →
      Fol half (piece k i T (Outward.atStage k b v g n)).run (cds k i.θ q w g)} b.law := by
    have hE := inv_live hI
    set Q := b.law.restrict {ω | (Outward.atStage k b v ω n).state.done = false}
    have hac : Q ≪ b.law := Measure.restrict_le_self.absolutelyContinuous
    obtain ⟨a1, a2⟩ := act_meas (k := k) (v := v) (i := i) (T := T) (hI.mo.mono hac) (ae_restrict_mem₀ hE)
      (by filter_upwards [hac.ae_le hP] with g hg using ⟨mild_of (hg.st n), hg.launch n⟩)
    set A := {ω | Act k v i T (Outward.atStage k b v ω n)}
    have hA : NullMeasurableSet A b.law := by
      have h1 := (nullMeasurableSet_restrict hE).1 a1
      convert h1 using 1
      ext ω
      exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
    have h2 : b.law.restrict A = Q.restrict A := by
      rw [Measure.restrict_restrict₀ a1]
      congr 1; ext ω; exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
    have h3 := null_fol (R := fun g => cds k i.θ q w g) (q := fun _ : HField => Curve.const (realPt 0)) (h2 ▸ a2) aemeasurable_const
      fun p => (measurable_cds (θ := i.θ) hk hF hw p).aemeasurable (μ := b.law.restrict A)
    simp only [const_trace] at h3
    have h4 := (nullMeasurableSet_restrict hA).1 h3
    convert hA.compl.union h4 using 1
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, A]
    tauto
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [inv_fiber hk.1 hI, hI.fibers, hI.same, hP, CondKernelAe.ae_ae_condExpKernel (m := observed d) hP] with ω₀ a1 a2 a3 a4 a5
  have hO : FibOK (fib b.law d ω₀) k b v (Φ (d ω₀)) := a2.2.2
  set S := Φ (d ω₀) with hSd
  by_cases hd : S.done = false ∧ (S.turn k i).ready
  swap
  · filter_upwards [a2.2.1] with ω e1 e2
    refine absurd ⟨e1.done.symm.trans e2.1, ?_⟩ hd
    have ht : (Outward.atStage k b v ω n).state.turn k i.θ = S.turn k i := by
      show turnW k _ (i.θ - _) = turnW k _ (i.θ - _)
      rw [e1.w, e1.l]; rfl
    exact ht ▸ e2.2.2.1
  obtain ⟨hd, hr⟩ := hd
  have hd0 : (Outward.atStage k b v ω₀ n).state.done = false := a3.done.trans hd
  obtain ⟨-, -, -, b4⟩ := a1 hd0
  obtain ⟨-, -, hc⟩ := hO.sst.conf hd
  obtain ⟨a, l1, l2⟩ := lifted_skel hc hO.sst.cont a3 hd0 (lifted_path a4 n)
  have hT' : (fib b.law d ω₀).map S.fld = (tipSteps k S.w S.l).law := by
    rw [b4, stepMean_eq, a3.w, a3.l]; rfl
  filter_upwards [a2.2.1, a5, cell_cds hk hS hF hO hd hr hT' l1 l2 hq hw] with ω e1 e2 ⟨codes, g1, g2⟩ hA
  refine piece_fol hk (e2.st n) (e2.launch n) hA hT ?_ g2
  have ht : (Outward.atStage k b v ω n).state.turn k i.θ = S.turn k i := by
    show turnW k _ (i.θ - _) = turnW k _ (i.θ - _)
    rw [e1.w, e1.l]; rfl
  have h1 : (Outward.atStage k b v ω n).state.strand k i.θ = S.strand k i ω := by
    unfold SwitchState.strand Skel.strand
    rw [ht, e1.h hA.1]; rfl
  rw [h1, e1.f]
  exact g1

end IGBlueprint.Lib.N47_3Fin
