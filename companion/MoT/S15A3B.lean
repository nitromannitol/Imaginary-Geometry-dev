import MoT.S15A3A
import MoT.Sk15Def

/-!
# 15.A3, clause 1: the law under the change of target

`law_image`: for every `x > 0` the image of `chordal k (pointWord w x)` under `z ↦ z/(x-z)` is `chordal k (armWord γ w)`, `k = γ²`,
`0 < w < k/2`. The driver is that of the library (`retargetEvolutionStatement`, continued by `exists_retarget_integrated`); the new horizon is
infinite because the force `k - w` at the old target is at least `k/2 - 2` (`ae_newHorizon_top_weak`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A3

open MoT.Anc MoT.Sk15 InteractingSLE.Zhan.Retarget
open InteractingSLE (LP.retargetXL LP.retargetXR LP.retargetρL LP.retargetρR)

/-! ### The two words -/

/-- The marks of the word `pointWord w x`, in the indexing of the library: position `0` and the target `x`. -/
abbrev posR (x : ℝ) : Fin (1 + 1 + 0) → ℝ := ![0, x]

/-- The weights of the word `pointWord w x`. -/
abbrev wtR (w : ℝ) : Fin (1 + 1 + 0) → ℝ := ![w - 2, -4]

theorem two_strict {a b : ℝ} (h : a < b) : StrictMono (![a, b] : Fin (1 + 1 + 0) → ℝ) := by
  intro i j hij
  have hi : i = (0 : Fin 2) := Fin.ext (show i.val = 0 by have := j.isLt; have h' : i.val < j.val := hij; omega)
  have hj : j = (1 : Fin 2) := Fin.ext (show j.val = 1 by have := j.isLt; have h' : i.val < j.val := hij; omega)
  subst hi hj
  exact h

theorem point_distinct {x : ℝ} (hx : 0 < x) :
    InteractingSLE.LP.IsDistinctForceWord (![] : Fin 0 → ℝ) (posR x) := by
  have h := two_strict hx
  exact ⟨⟨fun i => i.elim0, fun i => i.elim0, h.monotone, fun i => h.monotone (show (0 : Fin 2) ≤ i from Fin.zero_le _)⟩,
    fun i => i.elim0, h⟩

theorem point_xL (w x : ℝ) : (pointWord w x).xL = (![] : Fin 0 → ℝ) := funext fun i => i.elim0
theorem point_ρL (w x : ℝ) : (pointWord w x).ρL = (![] : Fin 0 → ℝ) := funext fun i => i.elim0
theorem point_xR (w x : ℝ) : (pointWord w x).xR = (![0, x] : Fin 2 → ℝ) := by
  funext i
  refine Fin.cases (motive := fun i : Fin 2 => (pointWord w x).xR i = (![0, x] : Fin 2 → ℝ) i) rfl (fun i => ?_) i
  rw [Subsingleton.elim i 0]; rfl
theorem point_ρR (w x : ℝ) : (pointWord w x).ρR = (![w - 2, -4] : Fin 2 → ℝ) := by
  funext i
  refine Fin.cases (motive := fun i : Fin 2 => (pointWord w x).ρR i = (![w - 2, -4] : Fin 2 → ℝ) i) rfl (fun i => ?_) i
  rw [Subsingleton.elim i 0]; rfl

theorem point_ordered (w : ℝ) {x : ℝ} (hx : 0 < x) : (pointWord w x).ordered := by
  unfold Word.ordered
  rw [point_xL, point_xR]
  exact (point_distinct hx).1

theorem arm_ordered (γ w : ℝ) : (armWord γ w).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    show (-1 : ℝ) ≤ 0; norm_num
  · rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    exact le_refl (0 : ℝ)

/-! The word seen from the target `x`: the old target `-1` has the weight `k - 6 - (w - 2 - 4) = k - w`. -/

theorem target_ρL (k w : ℝ) (i : Fin (0 + (0 + 1))) :
    LP.retargetρL (j := 1) (m := 0) k (![] : Fin 0 → ℝ) (wtR w) i = k - w := by
  have hi : i = Fin.natAdd 0 (0 : Fin (0 + 1)) := Subsingleton.elim (α := Fin 1) _ _
  have h : ∑ l : Fin (1 + 1 + 0), (wtR w) l = w - 2 + -4 := Fin.sum_univ_two _
  rw [hi]
  simp only [LP.retargetρL, Fin.append_right, Fin.cons_zero, h]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  ring

theorem target_xL (x : ℝ) (i : Fin (0 + (0 + 1))) :
    LP.retargetXL (j := 1) (m := 0) (![] : Fin 0 → ℝ) (posR x) i = -1 := by
  have hi : i = Fin.natAdd 0 (0 : Fin (0 + 1)) := Subsingleton.elim (α := Fin 1) _ _
  rw [hi, retargetXL_natAdd_zero]

theorem target_ρR (w : ℝ) (i : Fin 1) : LP.retargetρR (j := 1) (m := 0) (wtR w) i = w - 2 := by
  rw [Subsingleton.elim i 0]; rfl

theorem target_xR (x : ℝ) (i : Fin 1) : LP.retargetXR (j := 1) (m := 0) (posR x) i = 0 := by
  rw [Subsingleton.elim i 0]
  show (0 : ℝ) / (_ - 0) = 0
  rw [zero_div]

/-! ### The path of a driver with infinite lifetime -/

/-- The path of a continuous driver with a transient trace is the path of a generated stage. -/
theorem exists_stage {g : ℝ≥0 → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace g ⊤ η) (ht : Tendsto (fun t => ‖η t‖) atTop atTop) :
    ∃ b : Stage, b.generated ∧ b.life = ⊤ ∧ b.W = g ∧ FlowLineLaw.drvPath g ⊤ = b.path := by
  let D : Drive := ⟨g, fun _ _ _ => 0, ⊤⟩
  have h1 : Stage.generated { toDrive := D, η := StageLaw.ctrace D } := StageLaw.generated_ctrace (a := D) hη hg hg0 fun _ => ht
  refine ⟨_, h1, rfl, rfl, ?_⟩
  rw [← N61_1.pathOf_killed ⟨[], []⟩ h1 hg hg0]
  refine N19_4Add.pathOf_killed_congr _ _ ?_ rfl
  have hs := StageLaw.frzVal_spec (x₀ := 0) (T := ⊤) (f := g) hg.continuousOn (fun _ => hg0) fun x _ hx => absurd hx ENNReal.coe_ne_top
  show StageLaw.frzPath 0 ⊤ g = g
  rw [StageLaw.frzPath_eq hs.1]
  exact funext fun t => hs.2.2.1 t ENNReal.coe_lt_top

/-! ### The law -/

variable {γ w x : ℝ}

theorem law_image (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) :
    HasLawOn (chordal (γ ^ 2) (pointWord w x)) (fun c => c.map (toContact x)) (chordal (γ ^ 2) (armWord γ w)) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hD := point_distinct hx
  have ho := point_ordered w hx
  have hf := measurable_mapToContact hx
  refine ⟨hf.aemeasurable, ?_⟩
  -- one sample of the stage law
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, hXa, hlaw⟩ := N2_6.isStageLaw_stageLaw (w := pointWord w x) hk ho
  have := hP
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk ho
  have hfst : (e.law.prod e.law).map Prod.fst = e.law := Measure.fst_prod
  have e1 : (chordal (γ ^ 2) (pointWord w x)).map (fun c => c.map (toContact x)) =
      (e.law.prod e.law).map fun p => (X p.1).path.map (toContact x) := by
    have h1 : AEMeasurable (fun ω => (X ω).path.map (toContact x)) e.law := hf.comp_aemeasurable (hpath.comp_aemeasurable hXa)
    have h2 : (e.law.prod e.law).map (fun p => (X p.1).path.map (toContact x)) = e.law.map fun ω => (X ω).path.map (toContact x) := by
      conv_rhs => rw [← hfst]
      rw [AEMeasurable.map_map_of_aemeasurable (by rwa [hfst]) measurable_fst.aemeasurable]
      rfl
    rw [h2]
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpath hXa,
      AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hpath.comp_aemeasurable hXa)]
    rfl
  -- the evolution in plain data
  set VR : Fin (1 + 1 + 0) → ℝ≥0 → e.space → ℝ := fun i t ω => (X ω).V .right i.val t with hVR
  set VL : Fin 0 → ℝ≥0 → e.space → ℝ := fun i t ω => (X ω).V .left i.val t with hVL
  have hE' : InteractingSLE.IsIntegratedSLEEvolution (γ ^ 2) (![] : Fin 0 → ℝ) (posR x)
      (![] : Fin 0 → ℝ) (wtR w) e.law F (fun t ω => (X ω).W t) VL VR B (fun ω => (X ω).life) := by
    have h := hE
    rw [point_xL, point_xR, point_ρL, point_ρR] at h
    exact h
  have hsum : ∑ l : Fin (1 + 1 + 0), (wtR w) l = w - 2 + -4 := Fin.sum_univ_two _
  have hpre : ∀ i : Fin (1 + 1 + 0), (i : ℕ) < 1 →
      -2 < ∑ l ∈ Finset.univ.filter (· ≤ i), (wtR w) l := by
    intro i hi
    have hi0 : i = (0 : Fin 2) := Fin.ext (show i.val = 0 by omega)
    subst hi0
    have h : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
    show -2 < ∑ l ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), (![w - 2, -4] : Fin 2 → ℝ) l
    rw [show ∑ l ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), (![w - 2, -4] : Fin 2 → ℝ) l = w - 2 by rw [Finset.sum_filter]; simp]
    linarith
  have hone : ∀ (f : Fin 1 → ℝ) (j : Fin 1), ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), f i = f 0 := fun f j => by
    rw [Subsingleton.elim j 0, Finset.sum_filter]; simp
  have hnL : InteractingSLE.Sec4.HasGroupEndSums (γ ^ 2 / 2 - 2)
      (LP.retargetρL (j := 1) (m := 0) (γ ^ 2) (![] : Fin 0 → ℝ) (wtR w))
      (-LP.retargetXL (j := 1) (m := 0) (![] : Fin 0 → ℝ) (posR x)) := fun j _ => by
    refine le_of_le_of_eq ?_ (hone _ j).symm
    rw [target_ρL]
    linarith
  have hnR : InteractingSLE.Theorem14.GW0.RightGroupEndsAdmissible (LP.retargetXR (j := 1) (m := 0) (posR x))
      (LP.retargetρR (j := 1) (m := 0) (wtR w)) := fun j _ => by
    refine lt_of_lt_of_eq ?_ (hone _ j).symm
    rw [target_ρR]
    linarith
  have hseed : ¬ InteractingSLE.ForceWord.ThresholdCondition (![] : Fin 0 → ℝ) (wtR w) 0
      (![] : Fin 0 → ℝ) (posR x) := fun h =>
    (InteractingSLE.LP.retargetPos_pos hD.2.2 hD.1.2.2.2 le_rfl).ne'
      (InteractingSLE.ZhanGT4.A2P3ID.vR_eq_of_threshold hpre hD.2.2.monotone (fun i => hD.1.2.2.2 i) h)
  have htop := InteractingSLE.ZhanGT4.A2P3ID.ae_newHorizon_top_weak hk hD le_rfl hpre hnL hnR hE'
  obtain ⟨G, B', gW, gL, gR, ζG, hG, hag⟩ := InteractingSLE.Sec5.Aux22Strip.exists_retarget_integrated hk hD le_rfl hE' hseed
  -- the law of the transformed driver
  have hG' := FlowLineLaw.reindex (w := armWord γ w) rfl rfl
    (fun i => (show _ = (-1 : ℝ) by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl).trans (target_xL x _).symm)
    (fun i => (show _ = (0 : ℝ) by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl).trans (target_xR x _).symm)
    (fun i => (show _ = γ ^ 2 - w by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl).trans (target_ρL _ w _).symm)
    (fun i => (show _ = w - 2 by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl).trans (target_ρR w _).symm) hG
  rw [e1, FlowLineLaw.chordal_eq_map_drvPath hk (arm_ordered γ w) hG']
  refine Measure.map_congr ?_
  have hq := Measure.quasiMeasurePreserving_fst (μ := e.law) (ν := e.law)
  have htr := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk
    (InteractingSLE.LP.isDistinctForceWord_retarget hD le_rfl).1
  filter_upwards [hag, hq.ae htop, hq.ae hae, hq.ae hE'.ae_isIntegratedSLEPath, htr, hG.ae_isIntegratedSLEPath]
    with p hagp htp haep hpp htrp hGp
  obtain ⟨hle, hagp⟩ := hagp
  obtain ⟨-, η, hη, hηt⟩ := htrp
  have hζ : ζG p = ⊤ := top_le_iff.1 (htp ▸ hle)
  have hsep := InteractingSLE.Theorem14.BR3Ref.sepTime_eq_of_sum_le hpp (by rw [hsum]; linarith)
  have hrd := retargetData_of_isSLEPathUpTo (hpp.isSLEPathUpTo le_rfl) hD le_rfl fun t ht =>
    lt_of_lt_sepTime (by rw [hsep]; exact ht)
  have hd : PullData (X p.1).W (fun t => VR (InteractingSLE.LP.retargetIdx 1 0) t p.1) x (X p.1).life :=
    ⟨hx, hpp.1, hrd.sep, hrd.target⟩
  have hTn : newHorizon x (X p.1).W (fun t => VR (InteractingSLE.LP.retargetIdx 1 0) t p.1) (X p.1).life = ⊤ := by
    have h := htp
    unfold InteractingSLE.Sec5.Aux22Strip.retargetHorizon at h
    rw [hsep] at h
    exact h
  have hW : newDrv x (X p.1).W (fun t => VR (InteractingSLE.LP.retargetIdx 1 0) t p.1) = fun t => gW t p :=
    funext fun u => (hagp u (by rw [htp]; exact ENNReal.coe_lt_top)).1
  rw [hζ] at hη
  have hgc : Continuous fun t => gW t p := continuousOn_univ.1 (hGp.isForcePath.continuousOn_w.mono fun t _ => by
    show (t : ℝ≥0∞) < ζG p
    rw [hζ]; exact ENNReal.coe_lt_top)
  have hT : (X p.1).life ≠ ⊤ := fun h => by
    rw [h] at hd hTn
    exact InteractingSLE.Theorem14.BR3Ref.PullData.false_of_newHorizon_top hd (by rw [hTn, hW]; exact hη) (hηt hζ) hTn
  obtain ⟨b, hb, hbl, hbW, hbp⟩ := exists_stage hgc hGp.1 hη (hηt hζ)
  rw [hζ, hbp]
  have hT' : (X p.1).life = ((X p.1).life.toNNReal : ℝ≥0) := (ENNReal.coe_toNNReal hT).symm
  exact (path_image haep.2 haep.1.1 hT' (hT' ▸ hd) (hT' ▸ hTn) hb hbl (hbW.trans hW.symm)).symm

end MoT.S15A3
