import IGBlueprint.Lib.N78_CcdFinOrd

/-!
# `CutCoding` of node 78.1: `Ord` is an event

`ord_meas`: the clauses of `ordered` on two coded paths form a measurable set, jointly in the cut and the paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_CcdFin

variable {Ω : Type*} [MeasurableSpace Ω]

open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)

theorem deck_cont (j : ℤ) : Continuous (deck j) := by unfold deck; fun_prop

theorem st_meas {I : Ω → AnnularCut} (hI : Measurable I) (s : Bool) : Measurable fun ω => value ((I ω).start s) := by
  cases s
  · exact (Complex.measurable_ofReal.comp (Piece.measurable_driver.comp hI)).mul_const _
  · exact (Complex.measurable_ofReal.comp (Piece.measurable_force.comp hI)).mul_const _

theorem sigma_open {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] {U : Set T} (hU : IsOpen U) : SigmaCompactSpace U := by
  have := hU.locallyCompactSpace
  infer_instance

theorem one_meas {β : Ω → Pth} (hβ : Measurable β) {m : Ω → ℝ} (hm : Measurable m) {c : Ω → ℂ} (hc : Measurable c) {p : Ω → Bool → ℂ}
    (hp : ∀ e, Measurable fun ω => p ω e) : MeasurableSet {ω | One (β ω) (m ω) (c ω) (p ω)} := by
  have he := ev_meas hβ
  have hre : ∀ t, Measurable fun ω => (β ω t).re := fun t => Complex.measurable_re.comp (he t)
  have s1 : SigmaCompactSpace {z : unitInterval × unitInterval // z.1 ≠ z.2} := sigma_open (isOpen_ne_fun continuous_fst continuous_snd)
  have s2 : SigmaCompactSpace {t : unitInterval // t ≠ 1} := sigma_open isOpen_ne
  have s3 : SigmaCompactSpace {t : unitInterval // t ≠ 0 ∧ t ≠ 1} := sigma_open (U := {t : unitInterval | t ≠ 0 ∧ t ≠ 1}) (isOpen_ne.inter isOpen_ne)
  have h1 : MeasurableSet {ω | ∀ z : {z : unitInterval × unitInterval // z.1 ≠ z.2}, 0 < dist (β ω z.1.1) (β ω z.1.2)} :=
    all_pos (fun ω => by fun_prop) fun z => (he _).dist (he _)
  have h2 : MeasurableSet {ω | β ω 0 = c ω} := measurableSet_eq_fun (he 0) hc
  have h3 : MeasurableSet {ω | (β ω 1).re = m ω} := measurableSet_eq_fun (hre 1) hm
  have h4 : MeasurableSet {ω | ∀ t, max (-(β ω t).re) ((β ω t).re - m ω) ≤ 0} :=
    all_le (fun ω => by fun_prop) fun t => (hre t).neg.max ((hre t).sub hm)
  have h5 : MeasurableSet {ω | ∀ t : {t : unitInterval // t ≠ 1}, 0 < |(β ω t.1).re - m ω|} :=
    all_pos (fun ω => by fun_prop) fun t => _root_.continuous_abs.measurable.comp ((hre t.1).sub hm)
  have h6 : MeasurableSet {ω | ∀ j : ℤ, ∀ e : Bool, ∀ t : {t : unitInterval // t ≠ 0 ∧ t ≠ 1}, 0 < dist (β ω t.1) (deck j (p ω e))} := by
    have e : {ω | ∀ j : ℤ, ∀ e : Bool, ∀ t : {t : unitInterval // t ≠ 0 ∧ t ≠ 1}, 0 < dist (β ω t.1) (deck j (p ω e))} =
        ⋂ j : ℤ, ⋂ e : Bool, {ω | ∀ t : {t : unitInterval // t ≠ 0 ∧ t ≠ 1}, 0 < dist (β ω t.1) (deck j (p ω e))} := by
      ext ω; simp only [mem_iInter]; exact Iff.rfl
    rw [e]
    exact .iInter fun j => .iInter fun e => all_pos (fun ω => by fun_prop) fun t => (he t.1).dist ((deck_cont j).measurable.comp (hp e))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem mis_meas {β : Ω → Pth} (hβ : Measurable β) {f : Ω → ℝ} (hf : Measurable f) : MeasurableSet {ω | Mis (β ω) (f ω)} := by
  have he := ev_meas hβ
  have s1 : SigmaCompactSpace {t : unitInterval // t ≠ 0} := sigma_open isOpen_ne
  have hre : ∀ t, Measurable fun ω => (β ω t).re := fun t => Complex.measurable_re.comp (he t)
  have him : ∀ t, Measurable fun ω => (β ω t).im := fun t => Complex.measurable_im.comp (he t)
  exact all_pos (fun ω => by fun_prop) fun t => ((_root_.continuous_abs.measurable.comp (hre t.1)).add
    ((((hf.sub_const _).sub (him t.1))).max measurable_const)).add (((him t.1).sub hf).max measurable_const)

theorem ord_meas {I : Ω → AnnularCut} (hI : Measurable I) {β β' : Ω → Pth} (h : Measurable β) (h' : Measurable β') :
    MeasurableSet {ω | Ord (I ω) (β ω) (β' ω)} := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have h1 := one_meas h hm (st_meas hI false) (p := fun ω e => value ((I ω).start e)) (st_meas hI)
  have h2 := one_meas h' hm (st_meas hI true) (p := fun ω e => value ((I ω).start e)) (st_meas hI)
  have h3 := mis_meas h (Piece.measurable_force.comp hI)
  have h4 : ∀ j : ℤ, MeasurableSet {ω | (Passage.mk univ (ln (β ω) j) 0 0).lower ⟨univ, ln (β' ω) j, 0, 0⟩ ∧
      (Passage.mk univ (ln (β' ω) j) 0 0).lower ⟨univ, ln (β ω) (j + 1), 0, 0⟩ ∧
      ¬ (∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, ln (β ω) j t ∈ range (ln (β' ω) j)) ∧
      ¬ ∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, ln (β' ω) j t ∈ range (ln (β ω) (j + 1))} := fun j =>
    (lower_meas (a := fun ω => ⟨univ, ln (β ω) j, 0, 0⟩) (b := fun ω => ⟨univ, ln (β' ω) j, 0, 0⟩) (ln_fam h j) (ln_fam h' j)).inter
      ((lower_meas (a := fun ω => ⟨univ, ln (β' ω) j, 0, 0⟩) (b := fun ω => ⟨univ, ln (β ω) (j + 1), 0, 0⟩) (ln_fam h' j) (ln_fam h (j + 1))).inter
        ((shared_meas (ln_fam h j) (ln_fam h' j)).compl.inter (shared_meas (ln_fam h' j) (ln_fam h (j + 1))).compl))
  have h5 := MeasurableSet.iInter h4
  refine (((h1.inter h2).inter (h3.inter h5))).congr ?_
  ext ω
  simp only [mem_inter_iff, mem_iInter]
  exact Iff.rfl

end IGBlueprint.Lib.N78_CcdFin
