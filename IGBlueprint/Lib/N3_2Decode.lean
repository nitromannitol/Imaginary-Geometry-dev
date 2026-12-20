import IGBlueprint.Lib.N3_2Code

/-! Recover the curve from a countable family of coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint QuantumZipper.CA

theorem free_bank {c : Curve} (h : Free c) {p : Pocket} (hp : N9_8.ispec c 1 p) :
    bank p.chart Side.right.opp = c.openTrace := by
  obtain ⟨hf,hl⟩ := N14_1.first_last h.1 h.2.1.1 h.2.1.2.1 hp.1
    (by rw [positive_side hp];exact h.2.2)
  rw [← positive_side hp,hp.1.2.2.2.2.2.2.2.1,Pocket.arc,hf,hl,N1_1.part_zero_one]

theorem trace_free {c : Curve} (h : Free c) :
    c.trace = insert (pt 0) (insert pole c.openTrace) := by
  have h0 : c.run 0 = pt 0 := h.2.1.1
  have h1 : c.run 1 = pole := h.2.1.2.1
  rw [← h0,← h1]
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with e|ht₀
    · subst t; exact mem_insert _ _
    rcases ht.2.eq_or_lt with e|ht₁
    · subst t; exact mem_insert_of_mem _ (mem_insert _ _)
    exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨t,⟨ht₀,ht₁⟩,rfl⟩)
  · refine insert_subset (N9_8.run_mem_trace _ _) (insert_subset (N9_8.run_mem_trace _ _) ?_)
    exact image_mono Ioo_subset_Icc_self

theorem free_inj {c d : Curve} (hc : Free c) (hd : Free d)
    (h : EqOn (incident c 1).chart (incident d 1).chart half) : c = d := by
  have h' := h.of_subset_closure hc.spec.1.2.2.2.2.1.1.1.2 hd.spec.1.2.2.2.2.1.1.1.2
    subset_closure (Subset.refl _)
  have ht : c.trace = d.trace := by
    rw [trace_free hc,trace_free hd,← free_bank hc hc.spec,← free_bank hd hd.spec]
    have he : bank (incident c 1).chart Side.right.opp =
        bank (incident d 1).chart Side.right.opp := by
      apply Set.image_congr
      rintro _ ⟨x,_,rfl⟩
      exact h' (N9_8.realPt_mem_closure_half x)
    rw [he]
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hc.1) (N7_1C.injective_rep hd.1)
    (by rw [← N7_1C.trace_eq_range,← N7_1C.trace_eq_range,ht])
    (by rw [N7_1C.rep_zero,N7_1C.rep_zero];exact hc.2.1.1.trans hd.2.1.1.symm)
    (by rw [N7_1C.rep_one,N7_1C.rep_one];exact hc.2.1.2.1.trans hd.2.1.2.1.symm)
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at he

theorem slit_of_upper {w : ℂ} (hw : 0 < w.im) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (.inr hw.ne')

theorem code_upper {c : Curve} (hc : Free c) {p : Pocket}
    (hp : N9_8.ispec c 1 p) {w : ℂ} (hw : 0 < w.im) :
    (diskCode c).val (toDisk w) = toDisk (localCoord p.chart w) := by
  rw [diskCode_eq hc hp,padChart_at _ (toDisk_mem (slit_of_upper hw)),
    slit_disk (slit_of_upper hw),schwarzReflect,if_pos hw.le]

local instance : Nonempty H := ⟨⟨Complex.I,show (0:ℝ) < Complex.I.im by simp⟩⟩

def coords (F : N3_1.Self) (n : ℕ) := F.val (toDisk (TopologicalSpace.denseSeq H n))

theorem measurable_coords : Measurable coords :=
  Measurable.of_eval fun _ => N3_1.measurable_eval _

theorem code_inj {c d : Curve} (hc : Free c) (hd : Free d)
    (h : coords (diskCode c) = coords (diskCode d)) : c = d := by
  let g := fun c : Curve => fun w : H => (incident c 1).chart (pt w)
  have hcont {e : Curve} (he : Free e) : Continuous (g e) :=
    he.spec.1.2.2.2.2.1.1.1.2.comp_continuous
      (OnePoint.continuous_coe.comp continuous_subtype_val)
      (fun w => subset_closure (N6_6.pt_mem_half w.2))
  have he : g c = g d := by
    apply (TopologicalSpace.denseRange_denseSeq H).equalizer (hcont hc) (hcont hd)
    funext n
    have e := congrFun h n
    unfold coords at e
    let z := TopologicalSpace.denseSeq H n
    have hz : 0 < (z : ℂ).im := z.2
    rw [code_upper hc hc.spec hz,code_upper hd hd.spec hz] at e
    have a := congrArg toSlit e
    rw [slit_disk (slit_of_upper (upper_positive hc.spec hz).1),
      slit_disk (slit_of_upper (upper_positive hd.spec hz).1)] at a
    change (incident c 1).chart (pt z) = (incident d 1).chart (pt z)
    rw [(upper_positive hc.spec hz).2,(upper_positive hd.spec hz).2,a]
  apply free_inj hc hd
  rintro _ ⟨z,hz,rfl⟩
  exact congrFun he (⟨z,hz⟩ : H)

theorem exists_decode :
    ∃ D : N3_1.Self → Curve, Measurable D ∧ ∀ c, Free c → D (diskCode c) = c := by
  let ψ := fun y : ℕ → ℂ => Classical.epsilon (fun c => Free c ∧ coords (diskCode c) = y)
  have h (c : Curve) (hc : Free c) : id c = ψ ((coords ∘ diskCode) c) := by
    have hψ : Free (ψ (coords (diskCode c))) ∧
        coords (diskCode (ψ (coords (diskCode c)))) = coords (diskCode c) :=
      Classical.epsilon_spec (p := fun d : Curve => Free d ∧ coords (diskCode d) = coords (diskCode c)) ⟨c,hc,rfl⟩
    exact code_inj hc hψ.1 hψ.2.symm
  obtain ⟨g,hg,he⟩ := AeFactor.exists_factor (measurable_coords.comp measurable_diskCode)
    measurable_id measurable_free (ψ := ψ) h
  exact ⟨g ∘ coords,hg.comp measurable_coords,fun c hc => (he c hc).symm⟩

end IGBlueprint.Lib.N3_2
