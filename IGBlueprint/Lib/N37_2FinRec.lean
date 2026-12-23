import IGBlueprint.Lib.N37_2FinIdx
import IGBlueprint.Lib.N37_2FinDefs

/-!
# Node 37.2: the corrected data, and the integer of the second ray from it

`ZC` (`N37_2FinDefs.lean`): the data at a stop. `recovers_ray`: these data determine the second ray up to the stop with its integer. `recovers_all`, `recovers_back`: they
are equivalent to the record with integers of the run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

theorem ray_add (g : Ray) (i j : ℤ) : (g.addIndex i).addIndex j = g.addIndex (i + j) :=
  funext fun k => N25_1Fin.addIndex_addIndex (g k) i j

/-- An integer which is given by all early times. -/
theorem read_late {X : Type} [MeasurableSpace X] {F : Ω → X} {I : Ω → ℤ} {A : Set Ω} {G : ℕ → X → ℤ} (hG : ∀ k, Measurable (G k))
    (h : ∀ᵐ x ∂P, x ∈ A → ∀ᶠ k in atTop, G k (F x) = I x) : ∃ f : X → ℤ, Measurable f ∧ ∀ᵐ x ∂P, x ∈ A → f (F x) = I x := by
  refine ⟨fun y => liminf (fun k => G k y) atTop, Measurable.liminf hG, h.mono fun x hx hA => ?_⟩
  exact (Filter.liminf_congr (hx hA)).trans (Filter.liminf_const _)

omit [MeasurableSpace Ω] in
/-- The second component of the data off the seed. -/
theorem zc_cut {x : Ω} (h : S x ≠ .seed) :
    ZC d S x = (S x, d.first x, ((S x).sample (d.second x)).addIndex (-(S x).index U (d.second x))) := by
  unfold ZC pastC ConeSample.past; rw [ite_eq_right h]
  show (S x, d.first x, if S x = .seed then default else ((S x).sample (d.second x)).addIndex (-(S x).index U (d.second x))) = _
  rw [ite_eq_right h]

omit [MeasurableSpace Ω] in
theorem zc_seed {x : Ω} (h : S x = .seed) : ZC d S x = (S x, d.first x, default) := by
  unfold ZC pastC; rw [ite_eq_left h]

/-- The data are part of the record of the shapes and the first ray. -/
theorem zc_eq (_hd : d.valid P m) (x : Ω) :
    ZC d S x = (S x, d.first x, (entry ((rn d m S).Z x) 1).2.2.2) := by
  have h : (rn d m S).Z x = Request.report (sv d m).b.U (sv d m).z (d.γ x) (List.ofFn ((rn d m S).s x)) .geometric := rfl
  have h1 : (entry ((rn d m S).Z x) 1).2.2.2 = if S x = .seed then default else
      ((S x).sample (d.γ x 1)).addIndex (-(S x).index U (d.γ x 1)) := by
    rw [h, report_geo]
    show (if S x = .seed then default else
      ((S x).sample (d.γ x 1)).addIndex (-(S x).index (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1))) = _
    rw [around_z]
  rw [h1]
  by_cases hs : S x = .seed
  · rw [zc_seed hs, ite_eq_left hs]
  · rw [zc_cut hs, ite_eq_right hs]; rfl

theorem record_eq (hd : d.valid P m) (x : Ω) :
    (rn d m S).R x = [(0, .full, true, d.first x), (1, S x, true, shown (d.second x) (S x))] := by
  show Request.report (sv d m).b.U (sv d m).z (d.γ x) (List.ofFn ((rn d m S).s x)) .all = _
  refine (report_all (U := (sv d m).b.U) (ne_top hd) _ _ _).trans ?_
  show [(0, RayCut.full, true, shown (d.γ x 0) .full), (1, S x, true, shown (d.γ x 1) (S x))] = _
  unfold shown
  rw [ite_eq_right (by simp)]; rfl

theorem aem_zc (hd : d.valid P m) (hs : d.stop P S) : AEMeasurable (ZC d S) P := by
  obtain ⟨M, hM⟩ := kernel_rn hd hs
  have h2 : AEMeasurable d.first P := aem_shown (c := fun _ => .full) hd 0 aemeasurable_const
  have h3 : Measurable fun L : Reports 2 => (entry L 1).2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 1)))
  exact (hs.1.prodMk (h2.prodMk (h3.comp_aemeasurable hM.1))).congr (ae_of_all _ fun x => (zc_eq hd x).symm)

/-- **The integer of the second ray is a function of the corrected data.** -/
theorem read_index (hd : d.valid P m) (hs : d.stop P S) : ∃ f : RayCut × Ray × Ray → ℤ, Measurable f ∧
    ∀ᵐ x ∂P, S x ≠ .seed → f (ZC d S x) = (S x).index U (d.second x) := by
  choose g hg hge using fun q : ℝ => pair_read (m := m) hd q
  have hm : ∀ q : ℝ, Measurable fun y : RayCut × Ray × Ray =>
      g q [(1, .cut q, false, Nm q y.2.2), (0, .cut q, false, Nm q y.2.1)] + idxv (evalU (y.2.1 0, q)) - idxv (evalU (y.2.2 0, q)) := by
    intro q
    have a1 : Measurable fun y : RayCut × Ray × Ray => Nm q y.2.2 := (measurable_nm q).comp (measurable_snd.comp measurable_snd)
    have a2 : Measurable fun y : RayCut × Ray × Ray => Nm q y.2.1 := (measurable_nm q).comp (measurable_fst.comp measurable_snd)
    have b : ∀ {f : RayCut × Ray × Ray → Ray}, Measurable f → Measurable fun y => idxv (evalU (f y 0, q)) := fun hf =>
      measurable_idxv.comp (measurable_evalU.comp (((measurable_pi_apply 0).comp hf).prodMk measurable_const))
    refine Measurable.sub (Measurable.add ((hg q).comp ?_) (b (measurable_fst.comp measurable_snd)))
      (b (measurable_snd.comp measurable_snd))
    exact measurable_two (f := fun y : RayCut × Ray × Ray => ((1, .cut q, false, Nm q y.2.2) : Entry 2))
      (g := fun y => (0, .cut q, false, Nm q y.2.1))
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk a1)))
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk a2)))
  refine read_late (A := {x | S x ≠ .seed}) (F := ZC d S) (G := fun k : ℕ => _) (fun k => hm (-(k : ℝ))) ?_
  filter_upwards [ae_all_iff.2 fun k : ℕ => hge (-(k : ℝ)), (ae_rg hd).2] with x hx hR hc
  have hG : ∀ i k, d.γ x i k ∈ Good := fun i k => ((hR i).adm k).good
  -- a time before which everything is seen
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ q ≤ T, Nm q ((S x).sample (d.second x)) = Nm q (d.second x) ∧
      (∀ k, (S x).sample (d.second x) k ∈ Good) ∧ ((S x).sample (d.second x) 0).U q = (d.second x 0).U q := by
    rcases hS : S x with _ | s | _
    · exact absurd hS hc
    · exact ⟨s, fun q hq => ⟨nm_cut (hG 1) hq, fun k => good_absolute (hG 1 k) s, by
        show (d.second x 0).U (min s q) = _; rw [min_eq_right hq]⟩⟩
    · exact ⟨0, fun q _ => ⟨rfl, hG 1, rfl⟩⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (-(min T (min (Ray.endTime U (d.γ x 0) 0) (Ray.endTime U (d.γ x 1) 0))))
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk' : -(k : ℝ) ≤ min T (min (Ray.endTime U (d.γ x 0) 0) (Ray.endTime U (d.γ x 1) 0)) := by
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set q : ℝ := -(k : ℝ)
  obtain ⟨t1, t2, t3⟩ := hT q (hk'.trans (min_le_left _ _))
  have h5 := hx k (hk'.trans ((min_le_right _ _).trans (min_le_left _ _))) (hk'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [zc_cut hc]
  show g q [(1, .cut q, false, Nm q (((S x).sample (d.second x)).addIndex _)), (0, .cut q, false, Nm q (d.first x))]
    + idxv (evalU (d.first x 0, q)) - idxv (evalU (((S x).sample (d.second x)).addIndex _ 0, q)) = _
  have ef : evalU (d.first x 0, q) = (d.γ x 0 0).U q := evalU_good (hG 0 0) q
  rw [nm_turn t2, t1, h5, ef, evalU_good (e := Ray.addIndex _ _ 0)
    ⟨(t2 0).1.add continuous_const, (t2 0).2.1, (t2 0).2.2⟩]
  show _ - idxv (((S x).sample (d.second x) 0).U q + ((-(S x).index U (d.second x) : ℤ) : ℝ) * fullTurn) = _
  rw [idxv_add_int, t3]
  show idxv ((d.γ x 1 0).U q) - _ + _ - (idxv ((d.γ x 1 0).U q) + _) = _
  ring

/-- **The first clause, corrected.** -/
theorem recovers_ray (hd : d.valid P m) (hs : d.stop P S) : Recovers P (ZC d S) fun x => (S x).sample (d.second x) := by
  obtain ⟨f, hf, hfe⟩ := read_index hd hs
  have hE : MeasurableSet {y : RayCut × Ray × Ray | y.1 = .seed} := measurable_fst measurableSet_seed
  refine ⟨aem_zc hd hs, fun y => if y.1 = .seed then default else y.2.2.addIndex (f y), Measurable.ite hE measurable_const
    (Measurable.of_eval fun k => measurable_addIndexP.comp (hf.prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))), ?_⟩
  filter_upwards [hfe] with x hx
  by_cases h : S x = .seed
  · rw [ite_eq_left (show (ZC d S x).1 = .seed from h), h]; rfl
  · rw [ite_eq_right (show ¬ (ZC d S x).1 = .seed from h), hx h, zc_cut h]
    show (Ray.addIndex _ _).addIndex _ = _
    rw [ray_add, neg_add_cancel, ray_zero]

/-- The corrected data determine the record of the run. -/
theorem recovers_all (hd : d.valid P m) (hs : d.stop P S) : Recovers P (ZC d S) (rn d m S).R := by
  obtain ⟨h1, f, hf, hfe⟩ := recovers_ray hd hs
  have hE : MeasurableSet {y : RayCut × Ray × Ray | y.1 = .seed} := measurable_fst measurableSet_seed
  refine ⟨h1, fun y => [(0, .full, true, y.2.1), (1, y.1, true, if y.1 = .seed then default else f y)],
    measurable_two (f := fun y : RayCut × Ray × Ray => ((0, .full, true, y.2.1) : Entry 2))
      (g := fun y => (1, y.1, true, if y.1 = .seed then default else f y)) (by fun_prop)
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk (Measurable.ite hE measurable_const hf)))), ?_⟩
  filter_upwards [hfe] with x hx
  rw [record_eq hd, hx]
  rw [zc_eq (m := m) hd]; rfl

/-- The record of the run determines the corrected data. -/
theorem recovers_back (hd : d.valid P m) (hs : d.stop P S) : Recovers P (rn d m S).R (ZC d S) := by
  obtain ⟨M, hM⟩ := kernel_rn hd hs
  obtain ⟨h1, f, hf, hfe⟩ := hM.2.2.1
  have h0 : ∀ j, Measurable fun L : Reports 2 => (entry L j).2 := fun j => measurable_snd.comp (measurable_entry j)
  refine ⟨h1, fun L => ((entry L 1).2.1, (entry L 0).2.2.2, (entry (f L).1 1).2.2.2),
    (measurable_fst.comp (h0 1)).prodMk ((measurable_snd.comp (measurable_snd.comp (h0 0))).prodMk
      (measurable_snd.comp (measurable_snd.comp ((h0 1).comp (measurable_fst.comp hf))))), ?_⟩
  filter_upwards [hfe] with x hx
  rw [hx, zc_eq (m := m) hd, record_eq hd]; rfl

end IGBlueprint.Lib.N37_2Fin
