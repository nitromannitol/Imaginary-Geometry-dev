import IGBlueprint.Lib.N63_5FinOcr
import IGBlueprint.Lib.N27_1FinRdC

/-!
# Node 63.5: the set of the paths with banks

Each condition of `RelC` besides `RelB` is Borel (`meas_rest`), so the relation is analytic, and the set `Bkd` of the paths which have banks is
measurable for the completion of each finite law (`bkd_null`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Wrb Ot rgs mem_rgs RelB meas_not meas_co closed_ex open_ex open_O1 cont_x cont_P cPt repW meas_repW rel_analytic trace_rep finite_side)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-- The cover, off the target. -/
abbrev Fc : SphereMap := coverDisk Complex.I

theorem fc_zero {z : Sph} : Fc z = pt 0 ↔ z = pt 0 :=
  ⟨fun h => by by_contra hn; exact N57_2Fin.cov_ne _ hn h, fun h => by rw [h]; exact N57_2Fin.cov_zero _⟩

/-- Points with different images. -/
theorem open_K : IsOpen {p : Sph × Sph | p.1 ≠ pt 0 ∧ p.2 ≠ pt 0 ∧ Fc p.1 ≠ Fc p.2} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  have h1 : ContinuousAt (fun p : Sph × Sph => (Fc p.1, Fc p.2)) (a, b) :=
    ((N57_2Fin.cov_cont _ ha).comp (x := (a, b)) continuousAt_fst).prodMk ((N57_2Fin.cov_cont _ hb).comp (x := (a, b)) continuousAt_snd)
  have h2 : ∀ᶠ p : Sph × Sph in 𝓝 (a, b), Fc p.1 ≠ Fc p.2 := h1.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hab)
  have h3 : ∀ᶠ p : Sph × Sph in 𝓝 (a, b), p.1 ≠ pt 0 := continuousAt_fst.eventually (isOpen_ne.mem_nhds ha)
  have h4 : ∀ᶠ p : Sph × Sph in 𝓝 (a, b), p.2 ≠ pt 0 := continuousAt_snd.eventually (isOpen_ne.mem_nhds hb)
  filter_upwards [h2, h3, h4] with p a1 a2 a3
  exact ⟨a2, a3, a1⟩

/-- Two points with the same image, or one of them is the target. -/
theorem closed_K : IsClosed {p : Sph × Sph | p.1 = pt 0 ∨ p.2 = pt 0 ∨ Fc p.1 = Fc p.2} := by
  rw [← isOpen_compl_iff]
  convert open_K using 1
  ext p; simp only [mem_compl_iff, mem_ofPred_eq, not_or]

theorem open_off : IsOpen {p : Wrb × Sph | p.2 ∉ rgs p.1.2} := by
  have := finite_side
  have e : {p : Wrb × Sph | p.2 ∉ rgs p.1.2} = ⋂ s : Side, {p : Wrb × Sph | ∃ t, p.1.2 s t = p.2}ᶜ := by
    ext p; simp only [rgs, mem_iUnion, mem_iInter, mem_compl_iff, mem_ofPred_eq, not_exists, mem_range]
  rw [e]
  refine isOpen_iInter_of_finite fun s => (closed_ex (S := {q : (Wrb × Sph) × I | q.1.1.2 s q.2 = q.1.2}) ?_).isOpen_compl
  exact isClosed_eq ((cont_P s).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) (continuous_snd.comp continuous_fst)

theorem closed_in : IsClosed {p : Wrb × Sph | p.2 ∉ Ot (range p.1.1)} := open_O1.isClosed_compl

variable {Y : Type} [TopologicalSpace Y]

theorem cx {f : Wrb × Y → I} (hf : Continuous f) : Continuous fun p : Wrb × Y => p.1.1 (f p) := cont_x.comp (continuous_fst.prodMk hf)
theorem cp (s : Side) {f : Wrb × Y → I} (hf : Continuous f) : Continuous fun p : Wrb × Y => p.1.2 s (f p) := (cont_P s).comp (continuous_fst.prodMk hf)

theorem m_inj (s : Side) : MeasurableSet {w : Wrb | ∀ a b : I, a ≠ b → w.2 s a ≠ w.2 s b} :=
  meas_not (meas_co (C := {p : Wrb × (I × I) | p.1.2 s p.2.1 = p.1.2 s p.2.2}) (O := {p | p.2.1 ≠ p.2.2})
    (isClosed_eq (cp s (by fun_prop)) (cp s (by fun_prop))) (isOpen_ne_fun (by fun_prop) (by fun_prop))) fun w =>
      ⟨fun h ⟨q, h1, h2⟩ => h q.1 q.2 h2 h1, fun h a b h1 h2 => h ⟨(a, b), h2, h1⟩⟩

theorem m_free (s : Side) (d d' : I) : MeasurableSet {w : Wrb | ∃ t, (d < t ∧ t < d') ∧ ∀ t', w.2 s t ≠ w.2 s.opp t'} := by
  refine (open_ex (S := {p : Wrb × I | (d < p.2 ∧ p.2 < d') ∧ ∀ t', p.1.2 s p.2 ≠ p.1.2 s.opp t'}) ?_).measurableSet
  refine ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).inter ?_
  have h := (closed_ex (S := {q : (Wrb × I) × I | q.1.1.2 s q.1.2 = q.1.1.2 s.opp q.2}) (isClosed_eq
    ((cont_P s).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
    ((cont_P s.opp).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).isOpen_compl
  refine (congrArg IsOpen (Set.ext fun p => ?_)).mpr h
  exact ⟨fun h ⟨t, e⟩ => h t e, fun h t e => h ⟨t, e⟩⟩

theorem m_sub (s : Side) : MeasurableSet {w : Wrb | ∀ a : I, ∃ t, w.1 t = w.2 s a} := by
  have h := (closed_ex (S := {q : (Wrb × I) × I | q.1.1.1 q.2 = q.1.1.2 s q.1.2}) (isClosed_eq
    (cont_x.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    ((cont_P s).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))))).isOpen_compl
  exact meas_not (open_ex h).measurableSet fun w =>
    ⟨fun h ⟨a, h1⟩ => h1 (h a), fun h a => by by_contra h1; exact h ⟨a, h1⟩⟩

theorem m_bk (s : Side) : MeasurableSet {w : Wrb | ∀ a b t : I, a < b → w.1 t = w.2 s a → ∃ t' ≤ t, w.1 t' = w.2 s b} := by
  have h := (closed_ex (S := {q : (Wrb × (I × I × I)) × I | q.2 ≤ q.1.2.2.2 ∧ q.1.1.1 q.2 = q.1.1.2 s q.1.2.2.1}) ((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (cont_x.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      ((cont_P s).comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop)))))).isOpen_compl
  refine meas_not (meas_co (C := {p : Wrb × (I × I × I) | p.1.1 p.2.2.2 = p.1.2 s p.2.1})
    (isClosed_eq (cx (by fun_prop)) (cp s (by fun_prop))) ((isOpen_lt (f := fun p : Wrb × (I × I × I) => p.2.1) (g := fun p => p.2.2.1) (by fun_prop) (by fun_prop)).inter h)) fun w => ?_
  refine ⟨fun h ⟨p, h2, h1, h3⟩ => h3 ?_, fun h a b t h1 h2 => ?_⟩
  · obtain ⟨t', a, b⟩ := h _ _ _ h1 h2
    exact ⟨t', a, b⟩
  · by_contra h3
    exact h ⟨(a, b, t), h2, h1, fun ⟨t', a, b⟩ => h3 ⟨t', a, b⟩⟩

theorem m_once : MeasurableSet {w : Wrb | ∀ a b t t' : I, w.2 .left a = w.2 .right b → w.1 t = w.2 .left a → w.1 t' = w.2 .left a → t = t'} := by
  refine meas_not (meas_co (C := {p : Wrb × (I × I × I × I) | p.1.2 .left p.2.1 = p.1.2 .right p.2.2.1 ∧ p.1.1 p.2.2.2.1 = p.1.2 .left p.2.1 ∧
    p.1.1 p.2.2.2.2 = p.1.2 .left p.2.1}) (O := {p | p.2.2.2.1 ≠ p.2.2.2.2}) ?_ (isOpen_ne_fun (by fun_prop) (by fun_prop))) fun w => ?_
  · exact (isClosed_eq (cp _ (by fun_prop)) (cp _ (by fun_prop))).inter ((isClosed_eq (cx (by fun_prop)) (cp _ (by fun_prop))).inter
      (isClosed_eq (cx (by fun_prop)) (cp _ (by fun_prop))))
  · refine ⟨fun h ⟨p, ⟨h1, h2, h3⟩, h4⟩ => h4 (h _ _ _ _ h1 h2 h3), fun h a b t t' h1 h2 h3 => ?_⟩
    by_contra h4
    exact h ⟨(a, b, t, t'), ⟨h1, h2, h3⟩, h4⟩

theorem m_clo (s : Side) : MeasurableSet {w : Wrb | ∀ a : I, w.2 s a ∈ closure half} :=
  meas_not (open_ex (S := {p : Wrb × I | p.1.2 s p.2 ∈ (closure half)ᶜ}) (isClosed_closure.isOpen_compl.preimage (cont_P s))).measurableSet fun w =>
    ⟨fun h ⟨a, h1⟩ => h1 (h a), fun h a => by by_contra h1; exact h ⟨a, h1⟩⟩

theorem fc_pt {z : ℂ} (hz : z ≠ 0) : value (Fc (pt z)) = cis (2 * Complex.I.arg) * Complex.exp (coverTurn z) := by
  show value (coverDisk _ _) = _
  unfold coverDisk
  have h0 : pt z ≠ pt 0 := fun e => hz (OnePoint.coe_injective e)
  rw [show (if pt z = pt 0 then pt 0 else pt (cis (2 * Complex.I.arg) * Complex.exp (coverTurn (value (pt z))))) = _ from ite_eq_right h0]
  rfl

theorem open_far (c r : ℝ) : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < r ∧ c < ‖value (Fc (pt z))‖} := by
  have h1 : ContinuousOn (fun z : ℂ => ‖cis (2 * Complex.I.arg) * Complex.exp (coverTurn z)‖) {z | z ≠ 0} := by
    refine (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn ?_)).norm
    exact continuousOn_const.div continuousOn_id fun z hz => hz
  have h2 := h1.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := c))
  convert h2.inter (isOpen_lt continuous_norm (continuous_const (y := r))) using 1
  ext z
  constructor
  · rintro ⟨a, b, d⟩; exact ⟨⟨a, by show c < ‖_‖; rw [← fc_pt a]; exact d⟩, b⟩
  · rintro ⟨⟨a, d⟩, b⟩; exact ⟨a, b, by rw [fc_pt a]; exact d⟩

theorem m_con (c r : ℝ) : MeasurableSet {w : Wrb | ∀ z : ℂ, z ≠ 0 → pt z ∉ Ot (range w.1) → ‖z‖ < r → ‖value (Fc (pt z))‖ ≤ c} :=
  meas_not (meas_co (C := {p : Wrb × ℂ | pt p.2 ∉ Ot (range p.1.1)}) (O := {p | p.2 ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < r ∧ c < ‖value (Fc (pt z))‖}})
    (closed_in.preimage (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))) ((open_far c r).preimage continuous_snd)) fun _ =>
      ⟨fun h ⟨z, b, a, d, e⟩ => (h z a b d).not_gt e, fun h z a b d => not_lt.1 fun e => h ⟨z, b, a, d, e⟩⟩

end IGBlueprint.Lib.N63_5Fin
