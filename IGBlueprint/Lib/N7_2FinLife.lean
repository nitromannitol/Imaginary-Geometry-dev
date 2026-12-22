import IGBlueprint.Lib.N7_2FinStep
import IGBlueprint.Lib.N4_5StageFacts
import IGBlueprint.S02Field

/-!
# Node 7.2: facts on almost every stage

* `ae_facts`: the regularity of almost every stage of a ready word;
* `life_of_reg`: a path of the second word that never meets a changed mark has infinite lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.StageLaw
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

/-- **The regularity of almost every stage of a ready word.** -/
theorem ae_facts {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, a.toDrive.frozen w ∧ a.generated ∧ N2_8.SimpleStage a ∧ a.W 0 = 0 ∧
      a.toDrive.transports w ∧ (w.legal → a.life = ⊤) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  exact N4_5StageFacts.ae_stageFacts hk hw hSC hXm hfg

variable {k : ℝ} {u u' : Word}

theorem left_reg (hu : u.legal) (hs : Same u u') {W : ℝ} {v : Fin u'.left.length → ℝ}
    {v' : Fin u'.right.length → ℝ}
    (hr : (W, Sum.elim (fun i => v (Fin.cast hs.hL.symm i)) fun i => v' (Fin.cast hs.hR.symm i)) ∈
      Reg (wts u) hs.wts')
    (hle : ∀ i, v i ≤ W) (hanti : ∀ i j, i ≤ j → v j ≤ v i)
    (htie : ∀ i j, u'.xL i = u'.xL j → v i = v j) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v i = W), u'.ρL i := by
  have h := N6_3.left_sum_gt hu W (fun i => v (Fin.cast hs.hL.symm i)) (fun i => hle _)
    (fun i j hij => hanti _ _ hij) fun i j hij => htie _ _ (by rw [hs.xL, hs.xL]; exact hij)
  refine h.trans_eq ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr hs.hL.symm) _ _ fun i => ?_
  show (if v (Fin.cast hs.hL.symm i) = W then u.ρL i else 0) =
    if v (Fin.cast hs.hL.symm i) = W then u'.ρL (Fin.cast hs.hL.symm i) else 0
  by_cases hi : v (Fin.cast hs.hL.symm i) = W
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_contra hne
    exact (hr (.inl i) hne).1 hi.symm
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem right_reg (hu : u.legal) (hs : Same u u') {W : ℝ} {v : Fin u'.left.length → ℝ}
    {v' : Fin u'.right.length → ℝ}
    (hr : (W, Sum.elim (fun i => v (Fin.cast hs.hL.symm i)) fun i => v' (Fin.cast hs.hR.symm i)) ∈
      Reg (wts u) hs.wts')
    (hle : ∀ i, W ≤ v' i) (hmon : ∀ i j, i ≤ j → v' i ≤ v' j)
    (htie : ∀ i j, u'.xR i = u'.xR j → v' i = v' j) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v' i = W), u'.ρR i := by
  have h := N6_3.right_sum_gt hu W (fun i => v' (Fin.cast hs.hR.symm i)) (fun i => hle _)
    (fun i j hij => hmon _ _ hij) fun i j hij => htie _ _ (by rw [hs.xR, hs.xR]; exact hij)
  refine h.trans_eq ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr hs.hR.symm) _ _ fun i => ?_
  show (if v' (Fin.cast hs.hR.symm i) = W then u.ρR i else 0) =
    if v' (Fin.cast hs.hR.symm i) = W then u'.ρR (Fin.cast hs.hR.symm i) else 0
  by_cases hi : v' (Fin.cast hs.hR.symm i) = W
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_contra hne
    exact (hr (.inr i) hne).1 hi.symm
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- A regular run of the second word has infinite lifetime. -/
theorem life_run (hu : u.legal) (hu' : u'.ordered) (hs : Same u u')
    (h0 : (0, pos u) ∈ Reg (wts u) hs.wts') {a : Drive} {b : ℝ≥0 → ℝ}
    (hf : a.frozen u') (hp : InteractingSLE.IsIntegratedSLEPath k u'.xL u'.xR u'.ρL u'.ρR a.W
      (a.left u') (a.right u') b a.life)
    (hr : ∀ t, stm u.left.length u.right.length a t ∈ Reg (wts u) hs.wts') : a.life = ⊤ := by
  have hp' := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz0, hT⟩ := hp'
  obtain ⟨hW, hV, -⟩ := hf
  by_contra hne
  have hT' : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hne
  obtain ⟨hxa, hxl, hxm, hxr⟩ := hu'
  rcases (zero_le : (0 : ℝ≥0) ≤ a.life.toNNReal).eq_or_lt with h | h
  · have hz : a.life = 0 := by
      rw [← hT', ← h]
      rfl
    have h0' : ((0 : ℝ), Sum.elim (fun i => u'.xL (Fin.cast hs.hL.symm i))
        fun i => u'.xR (Fin.cast hs.hR.symm i)) ∈ Reg (wts u) hs.wts' := by
      convert h0 using 2
      funext i
      rcases i with i | i
      · exact hs.xL _
      · exact hs.xR _
    rcases hz0 hz with hs' | hs'
    · linarith [left_reg hu hs h0' hxl (fun i j hij => hxa hij) (fun i j h => h)]
    · linarith [right_reg hu hs h0' hxr (fun i j hij => hxm hij) (fun i j h => h)]
  · set T := a.life.toNNReal with hTdef
    have hlt : ∀ s, s < T → (s : ℝ≥0∞) < a.life := fun s hs => by
      rw [← hT']
      exact_mod_cast hs
    have hcL : ∀ i : Fin u'.left.length, Continuous fun s => a.left u' i s :=
      fun i => hV .left i.val
    have hcR : ∀ j : Fin u'.right.length, Continuous fun s => a.right u' j s :=
      fun j => hV .right j.val
    have htL : ∀ i j : Fin u'.left.length, u'.xL i = u'.xL j →
        a.left u' i T = a.left u' j T := by
      intro i j hx
      have hs : ∀ s, s < T → a.left u' i s = a.left u' j s := by
        intro s hs
        rcases le_total i j with hij | hij
        · exact N6_3.left_tie_at hp (hlt s hs) i j hij hx
        · exact (N6_3.left_tie_at hp (hlt s hs) j i hij hx.symm).symm
      exact le_antisymm (N6_3.le_at_of_lt h (hcL i) (hcL j) fun s hs' => (hs s hs').le)
        (N6_3.le_at_of_lt h (hcL j) (hcL i) fun s hs' => (hs s hs').ge)
    have htR : ∀ i j : Fin u'.right.length, u'.xR i = u'.xR j →
        a.right u' i T = a.right u' j T := by
      intro i j hx
      have hs : ∀ s, s < T → a.right u' i s = a.right u' j s := by
        intro s hs
        rcases le_total i j with hij | hij
        · exact N6_3.right_tie_at hp (hlt s hs) i j hij hx
        · exact (N6_3.right_tie_at hp (hlt s hs) j i hij hx.symm).symm
      exact le_antisymm (N6_3.le_at_of_lt h (hcR i) (hcR j) fun s hs' => (hs s hs').le)
        (N6_3.le_at_of_lt h (hcR j) (hcR i) fun s hs' => (hs s hs').ge)
    have hth := hT T h hT' (a.W T) (fun i => a.left u' i T) (fun i => a.right u' i T)
      ((Continuous.tendsto (hW.prodMk ((continuous_pi fun (i : Fin u'.left.length) =>
        hV .left i.val).prodMk (continuous_pi fun (i : Fin u'.right.length) =>
          hV .right i.val))) _).mono_left nhdsWithin_le_nhds)
    have hrT : (a.W T, Sum.elim (fun i => a.left u' (Fin.cast hs.hL.symm i) T)
        fun i => a.right u' (Fin.cast hs.hR.symm i) T) ∈ Reg (wts u) hs.wts' := hr T
    rcases hth with hs' | hs'
    · have := left_reg hu hs (v' := fun i => a.right u' i T) hrT
        (fun i => N6_3.le_at_of_lt h (hcL i) hW fun s hs =>
          hp.2.2.2.2.2.2.2.1 s (hlt s hs) i)
        (fun i j hij => N6_3.le_at_of_lt h (hcL j) (hcL i) fun s hs =>
          hp.2.2.2.2.2.2.1 s (hlt s hs) hij) htL
      linarith
    · have := right_reg hu hs (v := fun i => a.left u' i T) hrT
        (fun j => N6_3.le_at_of_lt h hW (hcR j) fun s hs =>
          hp.2.2.2.2.2.2.2.2.1 s (hlt s hs) j)
        (fun i j hij => N6_3.le_at_of_lt h (hcR i) (hcR j) fun s hs =>
          hp.2.2.2.2.2.2.2.2.2.1 s (hlt s hs) hij) htR
      linarith

/-- Regular paths are the paths in `⋂ n, inR n`. -/
theorem reg_iff {ρ ρ' : Fin u.left.length ⊕ Fin u.right.length → ℝ} {a : Drive}
    (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :
    (∀ t, stm u.left.length u.right.length a t ∈ Reg ρ ρ') ↔
      toPS u.left.length u.right.length a ∈ ⋂ n, PS.inR ρ ρ' n := by
  simp only [mem_iInter, PS.inR, mem_ofPred_eq, toPS_eq hc]
  refine ⟨fun h n t _ => h t, fun h t => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h n t (hn.trans le_self_add)

theorem life_of_reg (hk : 0 < k) (hu : u.legal) (hu' : u'.ordered) (hs : Same u u')
    (h0 : (0, pos u) ∈ Reg (wts u) hs.wts') :
    ∀ᵐ a ∂stageLaw k u', toPS u.left.length u.right.length a.toDrive ∈
      (⋂ n, PS.inR (wts u) hs.wts' n) → a.life = ⊤ := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hfg⟩, -, hl⟩ :=
    Classical.epsilon_spec (exists_isStageLaw hk hu')
  have hl' : e.law.map X = stageLaw k u' := hl
  rw [← hl']
  have hm : MeasurableSet {a : Stage | toPS u.left.length u.right.length a.toDrive ∈
      (⋂ n, PS.inR (wts u) hs.wts' n) → a.life = ⊤} := by
    have h1 : MeasurableSet {a : Stage | toPS u.left.length u.right.length a.toDrive ∈
        ⋂ n, PS.inR (wts u) hs.wts' n} := ((measurable_toPS _ _).comp measurable_toDrive)
      (MeasurableSet.iInter fun n => (PS.filt _).le n _ (PS.measurableSet_inR _ _ n))
    exact h1.imp (measurableSet_eq_fun PathMeasurable.measurable_life measurable_const)
  refine (ae_map_iff hXm.aemeasurable hm).2 ?_
  filter_upwards [hE.2.2.2.2.2, hfg] with ω hp hf hr
  exact life_run hu hu' hs h0 hf.1 hp ((reg_iff ⟨hf.1.1, hf.1.2.1⟩).2 hr)

end IGBlueprint.Lib.N7_2Fin
