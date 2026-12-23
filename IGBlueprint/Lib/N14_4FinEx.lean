import IGBlueprint.Lib.N14_4FinExStp

/-!
# Node 14.4, clause (i): the existence of the ordered law, from node 14.1

`exists_step`: from an ordered law for the word with right weight raised by two, an ordered law with one path more.
`exists_ordered`: for each `n` there is an ordered law of `n + 2` paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_4FinPr

variable {n : ℕ} {k : ℝ} {w : Word}

/-- A stack with one more path. -/
def add (p : (Fin (n+2) → Curve) × Curve) : Fin (n+3) → Curve := Fin.snoc (n := n+2) (α := fun _ => Curve) p.1 p.2

theorem add_init (p : (Fin (n+2) → Curve) × Curve) : Fin.init (add p) = p.1 := Fin.init_snoc _ _
theorem add_last (p : (Fin (n+2) → Curve) × Curve) : add p (Fin.last (n+2)) = p.2 := Fin.snoc_last _ _
theorem add_cast (p : (Fin (n+2) → Curve) × Curve) (j : Fin (n+2)) : add p j.castSucc = p.1 j := Fin.snoc_castSucc _ _ _

theorem add_erase (j : Fin (n+2)) (p : (Fin (n+2) → Curve) × Curve) :
    eraseAt j.castSucc (add p) = add (eraseAt j p.1, p.2) := (Fin.snoc_update _ _ _ _).symm

theorem measurable_add : Measurable (add (n := n)) := measurable_snoc (n+2)

/-- **One more path.** -/
theorem exists_step (H : H141 k) (hk : ordinary k) (hw : w.legal) {ν : Measure (Fin (n+2) → Curve)}
    (hν : OrderedLaw k (up w) ν) : ∃ μ : Measure (Fin (n+3) → Curve), OrderedLaw k w μ := by
  have := hν.1
  obtain ⟨κ, hκp, hκ⟩ := exists_right_kernel hk hw
  have hl := measurable_lst (n+1)
  set J := ν ⊗ₘ (κ.comap _ hl) with hJ
  have hR : Measurable fun p : (Fin (n+2) → Curve) × Curve => ((Fin.init p.1 : Fin (n+1) → Curve), (p.1 (Fin.last (n+1)), p.2)) :=
    ((measurable_init (n+1)).comp measurable_fst).prodMk ((hl.comp measurable_fst).prodMk measurable_snd)
  have T := two_of_law H hk hw hν κ hκ
  have hfst : J.map Prod.fst = ν := Measure.fst_compProd _ _
  have hA : ∀ᵐ p ∂J, ∀ i j, i < j → OrderedPair (p.1 i) (p.1 j) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact hν.2.1)
  have hB : ∀ᵐ p ∂J, OrderedPair (p.1 (Fin.last (n+1))) p.2 := (ae_of_ae_map hR.aemeasurable T.order).mono fun p hp => hp.2
  refine ⟨J.map add, (Measure.isProbabilityMeasure_map_iff measurable_add.aemeasurable).2 inferInstance, ?_, fun i => ?_⟩
  · refine AeFactor.ae_map_of_ae measurable_add ?_
    filter_upwards [hA, hB] with p h1 h2 i j hij
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        rw [add_last, add_cast]
        rcases (Fin.le_last i).eq_or_lt with e | e
        · rw [e]; exact h2
        · exact trans_pair (h1 _ _ e) h2
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact absurd (hij.trans (Fin.castSucc_lt_last j)) (lt_irrefl _)
      | cast i => rw [add_cast, add_cast]; exact h1 _ _ (Fin.castSucc_lt_castSucc_iff.1 hij)
  · cases i using Fin.lastCases with
    | last =>
      refine given_last_of_init (n := n+1) (N14_1.given_map measurable_add (measurable_init (n+2)) (measurable_pi_apply _) ?_)
      have h1 : (Fin.init ∘ add : (Fin (n+2) → Curve) × Curve → Fin (n+2) → Curve) = Prod.fst := funext add_init
      have h2 : ((fun a : Fin (n+3) → Curve => a (Fin.last (n+2))) ∘ add) = Prod.snd := funext add_last
      rw [h1, h2]
      refine N14_1.given_kernel_congr (given_compProd ν (κ.comap _ hl)) ?_
      exact ((ae_map_iff measurable_fst.aemeasurable (measurableSet_lft.preimage hl)).2 (hB.mono fun p hp => lft_of hp)).mono
        fun a ha => hκ _ ha
    | cast j =>
      refine N14_1.given_map measurable_add (measurable_eraseAt _) (measurable_pi_apply _) ?_
      have h2 : ((fun a : Fin (n+3) → Curve => a j.castSucc) ∘ add) = fun p => p.1 j := funext fun p => add_cast p j
      rw [h2]
      cases j using Fin.lastCases with
      | last =>
        have h := given_unmap hR (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (measurable_fst.comp measurable_snd) T.pen
        have hg : Measurable fun q : (Fin (n+1) → Curve) × Curve =>
            add ((Fin.snoc (n := n+1) (α := fun _ => Curve) q.1 (Curve.const (pt 0)) : Fin (n+2) → Curve), q.2) :=
          measurable_add.comp (((measurable_snoc (n+1)).comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
        have h3 := (given_comp_iff (h := fun a : Fin (n+3) → Curve =>
            ((Fin.init (Fin.init a : Fin (n+2) → Curve) : Fin (n+1) → Curve), a (Fin.last (n+2)))) hg
          (((measurable_init (n+1)).comp (measurable_init (n+2))).prodMk (measurable_pi_apply _))
          (fun q => Prod.ext ((congrArg Fin.init (add_init _)).trans (Fin.init_snoc _ _)) (add_last _))).2 h
        have h5 : eraseAt (Fin.last (n+1)).castSucc ∘ add = fun p : (Fin (n+2) → Curve) × Curve =>
            add ((Fin.snoc (n := n+1) (α := fun _ => Curve) (Fin.init p.1) (Curve.const (pt 0)) : Fin (n+2) → Curve), p.2) := by
          funext p
          refine (add_erase _ p).trans (congrArg (fun q => add (q, p.2)) ?_)
          unfold eraseAt
          conv_lhs => rw [← Fin.snoc_init_self p.1]
          exact Fin.update_snoc_last _ _ _
        have h6 : resample k w (Fin.last (n+1)).castSucc = fun a : Fin (n+3) → Curve =>
            shoreLaw k w (a (Fin.last n).castSucc.castSucc) (a (Fin.last (n+2))) false false := by
          funext a
          simp [resample]
          rfl
        rw [h5, h6]
        exact h3
      | cast l =>
        have hl' : l.castSucc.val + 1 < n + 2 := by rw [Fin.val_castSucc]; omega
        rw [resample_init k w _ hl']
        have hF := measurable_eraseAt (l.castSucc : Fin (n+2))
        have hc : κ.comap _ hl = (κ.comap _ hl).comap (eraseAt l.castSucc) hF := by
          ext1 a
          simp only [Kernel.comap_apply, eraseAt, Function.update_of_ne (Fin.castSucc_ne_last l).symm]
        have h := given_add hF (measurable_pi_apply _) (hν.2.2 l.castSucc) (κ.comap _ hl)
        rw [← hc] at h
        have h3 := (given_comp_iff (g := add) (h := fun a : Fin (n+3) → Curve => ((Fin.init a : Fin (n+2) → Curve), a (Fin.last (n+2))))
          measurable_add ((measurable_init (n+2)).prodMk (measurable_pi_apply _))
          (fun p => Prod.ext (add_init p) (add_last p))).2 h
        have h4 : eraseAt l.castSucc.castSucc ∘ add = add ∘ fun p : (Fin (n+2) → Curve) × Curve => (eraseAt l.castSucc p.1, p.2) :=
          funext fun p => add_erase _ p
        rw [h4]
        exact h3

/-- **Existence.** -/
theorem exists_ordered (H : H141 k) (hk : ordinary k) : ∀ (n : ℕ) {w : Word}, w.legal →
    ∃ μ : Measure (Fin (n+2) → Curve), OrderedLaw k w μ
  | 0, w, hw => by
    obtain ⟨⟨μ, hμ, -⟩, -⟩ := H w hw _ _ _ _ N17_2Close.stripChart_id
    obtain ⟨ν, hν, -⟩ := hμ
    refine ⟨ν.map e2.symm, (orderedLaw_two_iff k w _).2 ?_⟩
    rw [MeasurableEquiv.map_map_symm]; exact hν
  | n+1, w, hw => by
    obtain ⟨ν, hν⟩ := exists_ordered H hk n (legal_add_right_two hw)
    exact exists_step H hk hw hν

end IGBlueprint.Lib.N14_4FinEx
