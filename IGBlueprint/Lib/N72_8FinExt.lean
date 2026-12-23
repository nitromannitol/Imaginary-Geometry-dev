import IGBlueprint.Lib.N72_8FinDefs
import IGBlueprint.Lib.N72_8FinCod

/-!
# Node 72.8: the exit clauses from `GoStep`

`local_of`: the third clause, from the seen banks (`AllSeen`), their starts and `GoStep`. `exit_of`: the fourth clause from the third.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (Arm)
open IGBlueprint.Lib.N72_6Fin.Lcl (arm_of arm_on exists_pr)

variable {p : ConeProfile}

/-- **The exits at two samples** (not random): the banks have a common start and go on together as long as they are in the window. -/
theorem code_eq {X Y : Curve} (hX : Arm Complex.I X) (hY : Arm Complex.I Y) {U : Window}
    (h0 : (0 : ℂ) ∈ points U → ∃ v ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1, X.part 0 v = Y.part 0 w)
    (hgo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → coneProjection (X.run t) ∈ onSphere U → N59_1Fin.Ahead X Y t v) :
    (X.map coneProjection).through (onSphere U)ᶜ = (Y.map coneProjection).through (onSphere U)ᶜ := by
  have hcl : IsClosed (onSphere U)ᶜ := (N37_3.isOpen_onSphere U).isClosed_compl
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases h : (0 : ℂ) ∈ points U
  · obtain ⟨v, hv, w, hw, e⟩ := h0 h
    have hne : X.run v ≠ X.run 0 := fun h1 => hv.1.ne' (hX.simple (Ioo_subset_Icc_self hv) i0 h1)
    obtain ⟨t, ht, t', ht', -, e1, hend⟩ := N65_4Fin.go_far (P := fun t => coneProjection (X.run t) ∈ onSphere U) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hw) e hne
      fun t ht t' ht' _ e hP => hgo t ht t' ht' e hP
    have hrun : X.run t = Y.run t' := by
      have := congrArg Curve.finish e1
      rwa [N60_4Fin.part_finish, N60_4Fin.part_finish] at this
    have hall : t = 1 → t' = 1 → X = Y := fun h1 h2 => by rw [h1, h2, N60_4Fin.part_all, N60_4Fin.part_all] at e1; exact e1
    rcases hend with h1 | h1 | h1
    · rw [hall h1 (hY.simple (Ioc_subset_Icc_self ht') i1 (by rw [← hrun, h1, hX.fin, hY.fin]))]
    · rw [hall (hX.simple (Ioc_subset_Icc_self ht) i1 (by rw [hrun, h1, hX.fin, hY.fin])) h1]
    · exact code_same (arm_on hX) (arm_on hY) hcl ht ht' e1 h1
  · refine code_zero (arm_on hX) (arm_on hY) (hX.start.trans hY.start.symm) ?_
    rw [hX.start, N72_5Fin.cone_zero]
    rintro ⟨z, hz, e⟩
    exact h (OnePoint.coe_injective e ▸ hz)

/-- **The third clause of 72.8**: one almost sure set on which the exits are local. -/
theorem local_of (hg : GoStep) (hp : p.good) (hr : p.a₀ ≤ p.r) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (h1 : AllSeen p)
    (h2 : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)) : LocalClause p := by
  obtain ⟨S, hS, A, hA, hgo⟩ := hg p hp hr
  obtain ⟨c, -, hc⟩ := read_ae hp hr
  refine ⟨{x | x ∈ A ∧ shape p x (banks p x) ∧ (∀ s, Held p S x s (banks p x s)) ∧ Starts p x (banks p x) ∧ Read p c x}, ?_, ?_⟩
  · filter_upwards [hA, hs, h1 S hS, h2, hc] with x a b c d e using ⟨a, b, c, d, e⟩
  · rintro U s x ⟨a1, a2, a3, a4, a5⟩ y ⟨b1, b2, b3, b4, b5⟩ e
    exact code_eq (arm_of a2 s) (arm_of b2 s) (fun h => common a5 b5 a4 b4 h e s) fun t ht v hv e1 h => hgo x a1 y b1 s _ _ (a3 s) (b3 s) U e t ht v hv e1 h

/-- **The fourth clause of 72.8** from the third: the map is measurable. -/
theorem exit_of (hp : p.good) (hc : -2 < p.c) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (h : LocalClause p) : ExitClause p := by
  intro U s
  obtain ⟨G, hG, hloc⟩ := h
  obtain ⟨J, hJ, hJ'⟩ := path_ae hp hc
  obtain ⟨-, f, hf, hf'⟩ := known_of_shape hp hc hs
  obtain ⟨q, hq, hq'⟩ := exists_pr
  have hcl : IsClosed (onSphere U)ᶜ := (N37_3.isOpen_onSphere U).isClosed_compl
  have := prob hp hc
  set sg : DiskField → DiskField := fun g => p.signed (default, g) with hsg
  have hsgm : Measurable sg := N25_2.measurable_add_fld _
  set F : DiskField → Curve := fun g => (q (f (sg g) s)).through (onSphere U)ᶜ with hF
  have hFm : Measurable F := (N6_1C.measurable_through hcl).comp (hq.comp ((measurable_pi_apply s).comp (hf.comp hsgm)))
  set A : DiskField → Fld (U ⊓ dWin) := fun g => restrictField (U ⊓ dWin) (sg g) with hAd
  have hAm : Measurable A := (N25_2.measurable_restrictField inf_le_right).comp hsgm
  have hFx : ∀ᵐ x ∂markedLaw p, F x.2 = exitCode p U s x := by
    filter_upwards [hf', hs] with x h1 h2
    show (q (f (p.signed x) s)).through _ = _
    rw [h1, hq' _ (arm_of h2 s)]; rfl
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hG.and (hFx.and hJ')))
  have hin : ∀ x ∉ N, x ∈ G ∧ F x.2 = exitCode p U s x ∧ J x.2 = x.1 := fun x hx => by
    by_contra h'; exact hx (hN h')
  have hpm : Measurable fun g : DiskField => ((J g, g) : DiskPair) := hJ.prodMk measurable_id
  have hR : Recovers ((markedLaw p).map Prod.snd) A F := by
    refine N65_4Fin.recovers_of hAm hFm.aemeasurable (G := {g | (J g, g) ∉ N}) ?_ fun g hg g' hg' e => ?_
    · refine (ae_map_iff measurable_snd.aemeasurable (hpm hNm.compl)).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, hJ'] with x h1 h2
      show (J x.2, x.2) ∉ N
      rw [h2]; exact h1
    · obtain ⟨a1, a2, -⟩ := hin _ hg
      obtain ⟨b1, b2, -⟩ := hin _ hg'
      exact a2.trans ((hloc U s _ a1 _ b1 e).trans b2.symm)
  obtain ⟨-, k, hk, hk'⟩ := hR
  refine ⟨(hAm.comp measurable_snd).aemeasurable, k, hk, ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hk', hFx] with x h1 h2
  exact h1.trans h2

end IGBlueprint.Lib.N72_8Fin
