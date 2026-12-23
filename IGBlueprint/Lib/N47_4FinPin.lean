import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_2Fin

/-!
# Node 47.4: the lift of a cell does not depend on the pin

Two codes of one cell between the walks from a tip have the same lift of the derivative (`OneLift`), whatever sides their pins use. It is
almost surely true at a fixed tip (`one_fix`, from `Rel.same` of node 47.2), the condition is universally measurable (`one_um`), so it is
true for the walks of a candidate (`one_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)
open InteractingSLE (betweenComponents)
open InteractingSLE.Theorem14.WalkBdry (IsNormChart)
open InteractingSLE.Theorem14.WalkMean (walkRuns)

/-- Two codes of one cell with one map have one lift of the derivative. -/
def OneLift (K : ℝ) (p : Word × ℝ) (L R : Curve) : Prop :=
  ∀ n, Btw L R n → ∀ q : Cod × Cod, Rel K p L R n q.1 ∧ Rel K p L R n q.2 ∧ q.2.1 = q.1.1 → q.2.2.1.2 = q.1.2.1.2

variable {K : ℝ} {p : Word × ℝ}

/-- **One cell**: the relation `Follows` fixes the lift. -/
theorem one_of {L R c₀ : Curve} {n : ℕ} {c c' : Cod} {V : Set ℂ} {ch : InteractingSLE.Chart} {C : Chamber} {sp : SphereMap} {g : ℂ → ℂ}
    {a : ℂ → ℝ} {T : ℂ → ℂ → ℝ} (hf : frontierOrder L R c₀) (hc : Rel K p L R n c) (hc' : Rel K p L R n c') (he : c'.1 = c.1)
    (hCl : Cel L R V ch C) (hn : planeList n ∈ V) (hG : Geom L R sp g) (hg : ∀ z ∈ H, g z = ch.2.1 z) (hT' : Follows L R g a T) :
    c'.2.1.2 = c.2.1.2 := by
  obtain ⟨-, -, -, β, hβ, hgc, hac⟩ := hc.same hf hCl hn hG hg hT'
  obtain ⟨-, -, -, β', hβ', hgc', hac'⟩ := hc'.same hf hCl hn hG hg hT'
  have hff : c'.f = c.f := by unfold Cod.f; rw [he]
  have hbb : β = β' := by
    have hi : Complex.I ∈ closure H := subset_closure (by show (0 : ℝ) < Complex.I.im; simp)
    have h1 := (hgc _ hi).symm.trans (hgc' _ hi)
    rw [hff] at h1
    have h2 := hc.geom.ginj (dil_mem hβ hi) (dil_mem hβ' hi) h1
    have h3 := congrArg Complex.im h2
    simpa using h3
  subst hbb
  refine ContinuousMap.ext fun z => ?_
  have hz : ((β⁻¹ : ℝ) : ℂ) * (z : ℂ) ∈ H := dil_memH (inv_pos.2 hβ) z.2
  have h4 := (hac' _ hz).symm.trans (hac _ hz)
  have h5 : (β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * (z : ℂ)) = z := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hβ.ne', Complex.ofReal_one, one_mul]
  rw [h5] at h4
  have e : ∀ c : Cod, c.ar z = c.2.1.2 z := fun c => ext0_eq _ z.2
  rw [e, e] at h4
  exact h4

/-- The component data of two walks: every gap has a chart with a lift that follows both walks. -/
def Comp (L R : Curve) : Prop := ∃ c₀, frontierOrder L R c₀ ∧ ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, ∃ ch C sp g a T,
  Cel L R V ch C ∧ Geom L R sp g ∧ (∀ z ∈ H, g z = ch.2.1 z) ∧ Follows L R g a T

theorem nrm_ae {X : HField → Stage} {E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞} [IsProbabilityMeasure (tipB K p).law]
    (S : Setting (dual K) (tipB K p).value (tipB K p).changes (tipB K p).law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E) :
    ∀ᵐ ω ∂(tipB K p).law, ∀ V ∈ betweenComponents (rgt (dual K) (tipB K p).value (tipB K p).changes E ω)
      (lft (dual K) (tipB K p).value (tipB K p).changes E ω),
      ∃ t, IsNormChart (dual K) (tipB K p).value (tipB K p).changes (walkRuns (dual K) (tipB K p).value (tipB K p).changes E ω) V t := by
  filter_upwards [pinned S] with ω h V hV
  obtain ⟨T, _, _, _, h1, _⟩ := h
  exact ⟨T V, (h1 V hV).1⟩

/-- **The component data at a fixed tip.** -/
theorem comp_fix' (hK : 4 < K) (ha : (tipB K p).permits (dual K) tipPlan) [IsProbabilityMeasure (tipB K p).law]
    {X : HField → Stage} {E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (S : Setting (dual K) (tipB K p).value (tipB K p).changes (tipB K p).law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E)
    (hP : ∀ᵐ ω ∂(tipB K p).law, Pth K (tipB K p) X E ω)
    (hlaw : HasLawOn (tipB K p).law (fun ω => (X ω).path) (chordal K ((tipB K p).innerWord K))) :
    ∀ᵐ ω ∂(tipB K p).law, Comp (wks K (tipB K p) ω).1 (wks K (tipB K p) ω).2 := by
  have hb : (tipB K p).valid := N47_2Fin.tipSteps_valid _ _
  filter_upwards [hP, ae_cel hK hb S hP, ae_site hK hb ha S hP hlaw, pin_all S, nrm_ae S] with ω₀ h0 hcel ⟨A, hS⟩ hpin hnrm
  have hf := hS.front
  rw [rgt_eq, lft_eq, ← h0.lft, ← h0.rgt] at hnrm
  refine ⟨_, hf, fun V hV => ?_⟩
  obtain ⟨t, ht⟩ := hnrm V hV
  obtain ⟨C, hCl⟩ : ∃ C, Cel (wks K (tipB K p) ω₀).1 (wks K (tipB K p) ω₀).2 V t.1 C := by
    refine hcel V hV _ ?_
    have h1 := ht.1
    rw [show InteractingSLE.Theorem14.WalkMean.physOf (InteractingSLE.boundaryWalkSpec (tipB K p).value (tipB K p).changes (-(Real.pi / 2)) true)
        (walkRuns (dual K) (tipB K p).value (tipB K p).changes E ω₀).1 = (wks K (tipB K p) ω₀).2.finiteTrace from (rgt_eq ω₀).trans h0.rgt.symm,
      show InteractingSLE.Theorem14.WalkMean.physOf (InteractingSLE.boundaryWalkSpec (tipB K p).value (tipB K p).changes (Real.pi / 2) false)
        (walkRuns (dual K) (tipB K p).value (tipB K p).changes E ω₀).2 = (wks K (tipB K p) ω₀).1.finiteTrace from
          (lft_eq ω₀).trans h0.lft.symm] at h1
    exact h1
  obtain ⟨sp, g, hG, hg, -, -⟩ := hCl.geom hf
  obtain ⟨T', hT'⟩ := hpin _ _ _ hf h0.lft h0.rgt V _ C hCl _ ht sp g hG hg
  exact ⟨_, C, sp, g, _, T', hCl, hG, hg, hT'⟩

theorem comp_fix (hK : 4 < K) (ha : (tipB K p).permits (dual K) tipPlan) :
    ∀ᵐ ω ∂(tipB K p).law, Comp (wks K (tipB K p) ω).1 (wks K (tipB K p) ω).2 := by
  have hP1 : IsProbabilityMeasure (tipB K p).law := (N47_2Fin.gff_of_law (N47_2Fin.tipSteps_valid _ _)).1
  obtain ⟨X, E, S, hP, hlaw⟩ := exists_setting hK (N47_2Fin.tipSteps_valid _ _) ha
  exact comp_fix' hK ha S hP hlaw

theorem one_fix (hK : 4 < K) (ha : (tipB K p).permits (dual K) tipPlan) :
    ∀ᵐ ω ∂(tipB K p).law, OneLift K p (wks K (tipB K p) ω).1 (wks K (tipB K p) ω).2 := by
  filter_upwards [comp_fix hK ha] with ω ⟨c₀, hf, h⟩ n hn ⟨c, c'⟩ hq
  obtain ⟨V, hV, hnV⟩ := hn
  obtain ⟨ch, C, sp, g, a, T, h1, h2, h3, h4⟩ := h V hV
  exact one_of hf hq.1 hq.2.1 hq.2.2 h1 hnV h2 h3 h4

theorem rel_meas (hK : 4 < K) (n : ℕ) : MeasurableSet {q : ((Word × ℝ) × (Curve × Curve)) × Cod | Rel K q.1.1 q.1.2.1 q.1.2.2 n q.2} := by
  have e : {q : ((Word × ℝ) × (Curve × Curve)) × Cod | Rel K q.1.1 q.1.2.1 q.1.2.2 n q.2} =
      (fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => (q.1.2, q.2)) ⁻¹' {q : (Curve × Curve) × Cod | ChtRel q.1.1 q.1.2 n q.2} ∩
        {q : ((Word × ℝ) × (Curve × Curve)) × Cod | WrdRel K q.1.1 q.1.2.1 q.1.2.2 q.2} := by
    ext q; exact rel_iff
  rw [e]
  exact ((chtStep n).preimage (measurable_fst.snd.prodMk measurable_snd)).inter (wrdStep K hK)

theorem one_um (hK : 4 < K) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {p : X → Word × ℝ} {L R : X → Curve} (hp : Measurable p)
    (hL : Measurable L) (hR : Measurable R) : UM {x | OneLift K (p x) (L x) (R x)} := by
  have hE : ∀ n, MeasurableSet {q : X × Cod | Rel K (p q.1) (L q.1) (R q.1) n q.2} := fun n =>
    (rel_meas hK n).preimage (((hp.comp measurable_fst).prodMk ((hL.comp measurable_fst).prodMk (hR.comp measurable_fst))).prodMk measurable_snd)
  refine UM.forall fun n => UM.imp (um_btw hL hR n) (um_forall
    (E := {z : X × (Cod × Cod) | Rel K (p z.1) (L z.1) (R z.1) n z.2.1 ∧ Rel K (p z.1) (L z.1) (R z.1) n z.2.2 ∧ z.2.2.1 = z.2.1.1}) ?_
    (Q := fun z => z.2.2.2.1.2 = z.2.1.2.1.2) ?_)
  · refine ((hE n).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (((hE n).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter ?_)
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  · exact (measurableSet_eq_fun (f := fun z : X × (Cod × Cod) => z.2.2.2.1.2) (g := fun z => z.2.1.2.1.2) (by fun_prop) (by fun_prop)).preimage
      measurable_subtype_coe

/-- **The walks at the tip of an outward word have one lift in every cell.** -/
theorem one_tip {w : Word} {d : Candidate} [IsProbabilityMeasure (law0 d K w)] (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∀ᵐ h ∂law0 d K w, (run0 d K w h).state.done = false → OneLift K ((run0 d K w h).state.w, (run0 d K w h).state.last)
      (wks K ((run0 d K w h).stepMean (dual K)) (run0 d K w h).state.h).1 (wks K ((run0 d K w h).stepMean (dual K)) (run0 d K w h).state.h).2 ∧
      ∃ ν, GoodAt K ((run0 d K w h).state.w, (run0 d K w h).state.last)
        (wks K ((run0 d K w h).stepMean (dual K)) (run0 d K w h).state.h).1 (wks K ((run0 d K w h).stepMean (dual K)) (run0 d K w h).state.h).2 ν := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨C, m1, m2, m3, e, Φ, γ, y, W, p, hD⟩ := tip_data (w := w) hK hw hd
  have hV : Measurable fun h => (e h, W h) := hD.me.prodMk hD.mW
  have hlive : ∀ᵐ c ∂(law0 d K w).map e, (Φ c).done = false →
      condDistrib y e (law0 d K w) c = (tipB K (p c)).law ∧ (tipB K (p c)).permits (dual K) tipPlan := by
    refine AeFactor.ae_map_of_ae hD.me ?_
    filter_upwards [hD.law, hD.same] with h a1 a2 hl
    refine ⟨a1 hl, ?_⟩
    have a3 := (a2.2.2.2 (a2.1.done.trans hl)).2.2
    rw [show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by rw [a2.2.2.1]; rfl]
    exact a3
  have hpair := pair_fibre (P := law0 d K w) hD.me hD.mW hD.my (live := fun c => (Φ c).done = false) (f := fun c => wks K (tipB K (p c))) (by
    filter_upwards [hD.same] with h a2 hl
    obtain ⟨a3, a4, -⟩ := a2.2.2.2 (a2.1.done.trans hl)
    rw [a4, a3, show tipB K (p (e h)) = (run0 d K w h).stepMean (dual K) by rw [a2.2.2.1]; rfl])
  have key : ∀ᵐ h ∂law0 d K w, (Φ (e h)).done = false → OneLift K (p (e h)) (W h).1 (W h).2 := by
    refine tower (P := law0 d K w) (p := fun x : C × (Curve × Curve) => (Φ x.1).done = false → OneLift K (p x.1) x.2.1 x.2.2)
      hD.me hD.mW hD.my ?_ ?_
    · have h1 := one_um hK (X := C × (Curve × Curve)) (p := fun x => p x.1) (L := fun x => x.2.1) (R := fun x => x.2.2)
        (hD.mp.comp measurable_fst) (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
        ((law0 d K w).map fun h => (e h, W h)) inferInstance
      have h2 : NullMeasurableSet {x : C × (Curve × Curve) | (Φ x.1).done = false} ((law0 d K w).map fun h => (e h, W h)) := by
        refine hD.ml.preimage ⟨measurable_fst, ?_⟩
        rw [Measure.map_map measurable_fst hV]; exact Measure.AbsolutelyContinuous.rfl
      refine (h2.compl.union h1).congr (Eventually.of_forall fun x => propext ?_)
      exact ⟨fun h h3 => h.resolve_left fun h4 => h4 h3, fun h => (em _).elim (fun h3 => Or.inr (h h3)) Or.inl⟩
    · filter_upwards [hlive, hpair] with c a1 a2 θ hθ hθe hpr
      by_cases hl : (Φ c).done = false
      · obtain ⟨b1, b2⟩ := a1 hl
        have b3 := aem_wks hK (tipSteps_valid _ _) b2
        rw [← b1] at b3
        obtain ⟨b4, b5⟩ := a2 hl b3
        rw [b5, b1]
        rw [b1] at b3
        have hPb : IsProbabilityMeasure (tipB K (p c)).law := N42_1Fin.prob_law (dual_flowing hK) (tipSteps_valid _ _)
        exact (ae_map_of_ae' (p := fun g : Curve × Curve => OneLift K (p c) g.1 g.2) b3 (one_fix hK b2)).mono fun g h1 _ => h1
      · exact Eventually.of_forall fun g h => absurd h hl
  filter_upwards [key, hD.same, good_ae fixStep (meaStep_of chtStep wrdStep restStep) hK hD] with h a1 a2 a3 hl
  have h4 := a1 (a2.1.done.symm.trans hl)
  have h5 := a3 (a2.1.done.symm.trans hl)
  rw [a2.2.2.1, (a2.2.2.2 hl).2.1] at h4
  rw [a2.2.2.1, (a2.2.2.2 hl).2.1] at h5
  exact ⟨h4, _, h5⟩

/-- **The walks of a candidate have one lift in every cell.** -/
theorem one_ae {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) : ∀ᵐ g ∂w.field K, d.available K w g →
    OneLift K ((d.slit K w g).state.w, (d.slit K w g).state.last) (d.walks K w g .left) (d.walks K w g .right) ∧
      ∃ ν, GoodAt K ((d.slit K w g).state.w, (d.slit K w g).state.last) (d.walks K w g .left) (d.walks K w g .right) ν := by
  have hP0 : IsProbabilityMeasure (law0 d K w) := N42_1Fin.prob_law (dual_flowing hK) (moved_valid (profile_valid d K w) d.x)
  filter_upwards [slit_ae hK hw hd (one_tip hK hw hd), slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha
  exact a1 (live_of_available (K := K) (w := w) a2 ha)

end IGBlueprint.Lib.N47_4Fin
