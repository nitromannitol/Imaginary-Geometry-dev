import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.S53Dual
import MoT.S16C3AH
import MoT.S16C3B
import MoT.S16C3AA

/-!
# Piece 16.C3a, part I: times at multiply visited points; almost every sample

`null_multiple` (one sample): a time which lies in the open time interval of a bead on both shores is not in the closure of the pinch pairs, so by
`Sk16.fibres` its point is visited once; if the two shores have the same length, almost every time is of this kind.
`shores_ae`: the two cuts of the pair of rays (16.C2) at one sample, and `shores_eq`. The choice of the list does not matter: 16.C3c with `u = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped ENNReal Classical

namespace MoT.S16C3A

variable {γ : ℝ} {q : Dec ⊤ 1} {d : CutData}

/-- The coordinate of a pair (left, right) on one shore. -/
def onShore (s : Side) (x : ℝ × ℝ) : ℝ := s.select x.1 x.2

theorem continuous_onShore (s : Side) : Continuous (onShore s) := by
  cases s
  exacts [continuous_fst, continuous_snd]

/-- A time inside the interval of a bead is in no limit of pinch pairs. -/
theorem not_pinch (hd : IsSlitCut γ q d) (hg : SlitGeometry (q.2 0) d) (s : Side) {m : ℕ} (hm : (d.out m).isSome) {x : ℝ × ℝ}
    (hx : onShore s x ∈ Ioo ((d.piece m).a s) ((d.piece m).b s)) : x ∉ closure (pinchPairs d) := by
  intro hc
  obtain ⟨y, hy, m', hm', h1⟩ := mem_closure_iff.1 hc _ (isOpen_Ioo.preimage (continuous_onShore s)) hx
  have hy' : onShore s y ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) := hy
  have h2 : onShore s y = (d.piece m').a s ∨ onShore s y = (d.piece m').b s := by
    rcases h1 with rfl | rfl <;> cases s <;> simp [onShore, Side.select]
  have hlt : (d.piece m').a s < (d.piece m').b s := by
    have := (piece_run hd hm' s one_pos).2.1; exact this.1.trans this.2
  rcases lt_trichotomy (lab d.out m) (lab d.out m') with h | h | h
  · have h3 := hg.apart m m' hm hm' h s
    rcases h2 with h2 | h2 <;> rw [h2] at hy' <;> linarith [hy'.1, hy'.2]
  · obtain rfl := hg.labels m m' hm hm' h
    rcases h2 with h2 | h2 <;> rw [h2] at hy'
    exacts [lt_irrefl _ hy'.1, lt_irrefl _ hy'.2]
  · have h3 := hg.apart m' m hm' hm h s
    rcases h2 with h2 | h2 <;> rw [h2] at hy' <;> linarith [hy'.1, hy'.2]

/-- **Times at multiply visited points have no length**, if the two shores have the same length. -/
theorem null_multiple (hd : IsSlitCut γ q d) (hg : SlitGeometry (q.2 0) d) (hs : shoreLen γ d .left = shoreLen γ d .right) (s : Side) :
    shoreLen γ d s (multipleTimes (q.2 0)) = 0 := by
  let G : Side → Set ℝ := fun s => ⋃ m, ⋃ _ : (d.out m).isSome, Ioo ((d.piece m).a s) ((d.piece m).b s)
  have hGm : ∀ s, MeasurableSet (G s) := fun s => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hG : ∀ s, shoreLen γ d s (G s)ᶜ = 0 := fun s => by
    rw [shore_apply (fun m hm => ((piece_of hd hm).1.2 s).2.2.2.2.1) (hGm s).compl]
    refine ENNReal.tsum_eq_zero.2 fun m => ?_
    by_cases hm : (d.out m).isSome
    · rw [ite_eq_left hm]
      refine measure_mono_null (t := ∅) (fun r hr => ?_) measure_empty
      exact hr.1 (mem_iUnion₂.2 ⟨m, hm, (piece_run hd hm s hr.2).2.1⟩)
    · exact ite_eq_right hm
  have hs' : shoreLen γ d s = shoreLen γ d .left := by cases s; exacts [rfl, hs.symm]
  rw [hs']
  refine measure_mono_null (t := (G .left)ᶜ ∪ (G .right)ᶜ) (fun t ht => ?_) (measure_union_null (hG .left) (by rw [hs]; exact hG .right))
  by_contra hn
  have h1 : t ∈ G .left := by_contra fun h => hn (Or.inl h)
  have h2 : t ∈ G .right := by_contra fun h => hn (Or.inr h)
  obtain ⟨m, hm, h1⟩ := mem_iUnion₂.1 h1
  obtain ⟨n, hn', h2⟩ := mem_iUnion₂.1 h2
  obtain ⟨h0, t', ht', hne, he⟩ := ht
  have hu : t ∈ unitInterval := ⟨h0.1.le, h0.2.le⟩
  have i0 : t' ≠ 0 := fun h => h0.1.ne' (((hg.ends t hu).1).1 (by rw [← he]; exact ((hg.ends t' ht').1).2 h))
  have i1 : t' ≠ 1 := fun h => h0.2.ne (((hg.ends t hu).2).1 (by rw [← he]; exact ((hg.ends t' ht').2).2 h))
  have key : ∀ x y, Relation.EqvGen (fun x y => (x, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d)) x y → x = y ∨ (x ≠ t ∧ y ≠ t) := by
    have off : ∀ x y, (x, y) ∈ closure (pinchPairs d) → x ≠ t ∧ y ≠ t := fun x y h =>
      ⟨by rintro rfl; exact not_pinch hd hg .left hm (x := (x, y)) h1 h, by rintro rfl; exact not_pinch hd hg .right hn' (x := (x, y)) h2 h⟩
    intro x y h
    induction h with
    | rel x y h => exact Or.inr (off x y h.2)
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact ih.imp Eq.symm And.symm
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      · rcases ih' with rfl | ih'
        exacts [Or.inr ih, Or.inr ⟨ih.1, ih'.2⟩]
  rcases key t t' ((fibres hg h0 ⟨lt_of_le_of_ne ht'.1 (Ne.symm i0), lt_of_le_of_ne ht'.2 i1⟩).1 he.symm) with h | h
  exacts [hne h.symm, h.1 rfl]

/-- The slit cone from one curve of a pair. -/
theorem slit_map {W : ℝ} {M : Measure (Curve × Curve)} [IsProbabilityMeasure M] {g : Curve × Curve → Curve} (hg : Measurable g)
    (h : M.map g = outLaw γ W) :
    (Measurable fun y : PlaneField × (Curve × Curve) => ((y.1, fun _ => g y.2) : Dec ⊤ 1)) ∧
      ((coneField γ W).prod M).map (fun y => ((y.1, fun _ => g y.2) : Dec ⊤ 1)) = coneSlit γ W := by
  have m2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  refine ⟨measurable_fst.prodMk (m2.comp (hg.comp measurable_snd)), ?_⟩
  have e2 := Measure.map_prod_map (coneField γ W) M measurable_id (m2.comp hg)
  rw [Measure.map_id, ← Measure.map_map m2 hg, h] at e2
  exact e2.symm

/-- **16.C3a for the first ray of the pair**, at almost every sample. -/
theorem shores_ae {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {M : Measure (Curve × Curve)} [IsProbabilityMeasure M]
    (h1 : M.map Prod.fst = outLaw γ W) (h2 : M.map Prod.snd = outLaw γ W) (ho : ∀ᵐ x ∂M, ∃ a b : Passage, orderedLifts a b x)
    (c1 : Conditional M Prod.fst Prod.snd (fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν))
    (c2 : Conditional M Prod.snd Prod.fst (fun B ν => S28K1.ChordsIn (fun _ => B) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν)) :
    ∀ᵐ y ∂(coneField γ W).prod M, ∃ d, IsSlitCut γ (y.1, fun _ => y.2.1) d ∧ shoreLen γ d .left = shoreLen γ d .right := by
  have := outLaw_prob hγ hW
  -- the pair in the other order
  have hsw : Measurable (Prod.swap : Curve × Curve → Curve × Curve) := measurable_swap
  have pM' : IsProbabilityMeasure (M.map Prod.swap) := (Measure.isProbabilityMeasure_map_iff hsw.aemeasurable).2 inferInstance
  have hc' : Conditional (M.map Prod.swap) Prod.fst Prod.snd
      (fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) := by
    obtain ⟨K, ⟨a1, a2, a3, a4, a5⟩, hR⟩ := c2
    have e1 : (M.map Prod.swap).map Prod.fst = M.map Prod.snd := Measure.map_map measurable_fst hsw
    refine ⟨K, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rw [e1]; exact a3, by rw [e1]; exact a4, fun A B hA hB => ?_⟩,
      by rw [e1]; exact hR⟩
    have e2 := a5 A B hA hB
    have hS : MeasurableSet {ω : Curve × Curve | ω.1 ∈ A ∧ ω.2 ∈ B} := (measurable_fst hA).inter (measurable_snd hB)
    rw [Measure.map_apply hsw hS, Measure.restrict_map hsw (measurable_fst hA)]
    refine Eq.trans e2 (lintegral_map_equiv (fun ω : Curve × Curve => K ω.1 B) (MeasurableEquiv.prodComm (α := Curve) (β := Curve))).symm
  have h1' : (M.map Prod.swap).map Prod.fst = outLaw γ W := by rw [Measure.map_map measurable_fst hsw]; exact h2
  have k1 := cut_ae hγ hW h1 c1
  have k2 := cut_ae hγ hW h1' hc'
  have e3 : (coneField γ W).prod (M.map Prod.swap) = ((coneField γ W).prod M).map (Prod.map id Prod.swap) := by
    have e2 := Measure.map_prod_map (coneField γ W) M measurable_id hsw
    rwa [Measure.map_id] at e2
  rw [e3] at k2
  replace k2 := ae_of_ae_map (measurable_id.prodMap hsw).aemeasurable k2
  -- facts about one slit
  have s1 := slit_map (γ := γ) (W := W) measurable_fst h1
  have s2 := slit_map (γ := γ) (W := W) measurable_snd h2
  have f1 := (S16C4.incidences hγ hW).and ((ae_rd hγ hW).and (S16C3B.clock hγ hW))
  have f2 := S16C4.incidences hγ hW
  rw [← s1.2] at f1
  rw [← s2.2] at f2
  replace f1 := ae_of_ae_map s1.1.aemeasurable f1
  replace f2 := ae_of_ae_map s2.1.aemeasurable f2
  have ho' : ∀ᵐ y ∂(coneField γ W).prod M, ∃ a b : Passage, orderedLifts a b y.2 := by
    refine ae_of_ae_map (f := fun y : PlaneField × (Curve × Curve) => y.2) (p := fun x => ∃ a b : Passage, orderedLifts a b x) measurable_snd.aemeasurable ?_
    have e2 : ((coneField γ W).prod M).map (fun y => y.2) = M := by
      have := Measure.map_snd_prod (μ := coneField γ W) (ν := M)
      rwa [measure_univ, one_smul] at this
    rw [e2]; exact ho
  filter_upwards [k1, k2, f1, f2, ho'] with y hy1 hy2 hf1 hf2 hyo
  obtain ⟨d, c, e, D⟩ := hy1
  obtain ⟨d', C', e', D'⟩ := hy2
  obtain ⟨a, b, hyo⟩ := hyo
  have g1 := hf1.1 d D.slit
  have g2 := hf2 d' D'.slit
  have two : Two y.2.1 y.2.2 := ⟨g1.once, g2.once,
    fun u v hu huv hv => (Lib.N78_Bon.tail hyo hu huv hv).1.imp fun t h => ⟨h.1, h.2.2⟩,
    fun u v hu huv hv => (Lib.N78_Bon.tail hyo hu huv hv).2.imp fun t h => ⟨h.1, h.2.2⟩⟩
  have X : Cfg γ y.1 y.2.1 y.2.2 d fun m => c m 0 := ⟨two, D.slit, g1, D.cross, fun m _ => D.good m⟩
  have Y : Cfg γ y.1 y.2.2 y.2.1 d' fun m => C' m 0 := ⟨two.symm, D'.slit, g2, D'.cross, fun m _ => D'.good m⟩
  refine ⟨d, D.slit, shores_eq X Y (hf1.2.1 d D.slit) (fun m hm => ?_) (fun s => ?_) D'.cut D'.mat D'.comps⟩
  · obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
    rw [S16C3B.fieldAt_eq hl]
    exact (D.mat.contact m l g (c m) (by simp [attach, hl])).2
  · have hk := (hf1.2.2 d D.slit).clock s
    by_contra hne
    have h3 : shoreLen γ d s univ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hne, ENNReal.one_ne_top⟩
    obtain ⟨t, ht, e1⟩ := hk.onto.symm ▸ (show ((shoreLen γ d s univ).toReal + 1) ∈ Ioi (0 : ℝ) from by
      have := ENNReal.toReal_nonneg (a := shoreLen γ d s univ); exact mem_Ioi.2 (by linarith))
    have h4 : (shoreLen γ d s (Iic t)).toReal ≤ (shoreLen γ d s univ).toReal := ENNReal.toReal_mono hne (measure_mono (subset_univ _))
    have h5 : (shoreLen γ d s (Iic t)).toReal = (shoreLen γ d s univ).toReal + 1 := e1
    linarith

end MoT.S16C3A
