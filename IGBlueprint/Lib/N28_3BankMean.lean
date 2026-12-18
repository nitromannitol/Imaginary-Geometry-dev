import IGBlueprint.Lib.N29_1BankBias

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The real force location belongs to the opening's mark set whenever
its circular force point is different from the pole. -/
theorem reciprocal_forceLocation_mem_marks {p : Seed} (U X : ℝ) (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    o.location (0 : Fin 1) ∈ o.word.marks := by
  intro o
  have hR := hv.2.1
  have hz : 0 < z.im := by linarith [hv.2.2.1]
  obtain ⟨-,hpiv⟩ := opening_pivot_spec (-U) (-(U+X)) p.ρ z R x hz
  have hcut : o.a.gap (0 : Fin 1) = fullTurn-X := by
    change -(U+X)+2*π*((1 : ℤ) : ℝ)-(-U) = _
    unfold fullTurn
    push_cast
    ring
  have hne : o.a.gap (0 : Fin 1) ≠ o.pivot := by
    intro he
    have hmark := hv.2.2.2.1 (0 : Fin 1)
    change cis (-(U+X)) ≠ o.poleImage at hmark
    apply hmark
    rw [← hpiv,← he,hcut,show -U+(fullTurn-X) = -(U+X)+fullTurn by ring]
    unfold fullTurn
    rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
  let i : o.a.Idx := (0 : Fin 1)
  have hlist : i ∈ List.ofFn (fun i : o.a.Idx => i) := by
    exact List.mem_ofFn.2 ⟨i,rfl⟩
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hm : (o.location i,o.a.ρ i) ∈ o.word.right := by
      change (o.location i,o.a.ρ i) ∈ ((List.ofFn (fun i : o.a.Idx => i)).filter
        (fun j => o.a.gap j < o.pivot)).map (fun j => (o.location j,o.a.ρ j))
      exact List.mem_map.2 ⟨i,List.mem_filter.2 ⟨hlist,decide_eq_true hl⟩,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm
    exact Or.inr (Or.inr ⟨j,congrArg Prod.fst hj⟩)
  · have hm : (o.location i,o.a.ρ i) ∈ o.word.left := by
      change (o.location i,o.a.ρ i) ∈ ((List.ofFn (fun i : o.a.Idx => i)).reverse.filter
        (fun j => o.pivot < o.a.gap j)).map (fun j => (o.location j,o.a.ρ j))
      exact List.mem_map.2 ⟨i,List.mem_filter.2 ⟨List.mem_reverse.2 hlist,decide_eq_true hr⟩,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm
    exact Or.inr (Or.inl ⟨j,congrArg Prod.fst hj⟩)

/-- The harmonic mean of an actual reciprocal disk, including its chart
correction, has the correct bank limit for every valid unforced opening.
No restriction to the finite chosen opening family is needed here. -/
theorem arbitrary_opening_bank_mean {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).unforced) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    Tendsto (fun n => ∫ w,
      (o.a.harmonic p.q p.C (o.f w)+o.correction p.q p.b w-o.word.heights p.q o.x) *
        bankTest (hCap (2*o.R)) (bumpIn o.interval) n w) atTop (𝓝 0) := by
  intro o
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  have hz' : 0 < z.im := by change 8*R < z.im at hz; linarith
  refine bank_integral_tendsto_zero hv ?_
  intro u hu'
  obtain ⟨hI,hδ,-,-,hψ,-,-⟩ := BankTest.bump_spec hv
  have hmem := hψ hu'
  have ha := (anchor_interval_sign hv hmem).1
  have hnot : u ∉ o.word.marks := by
    rw [hI] at hmem
    exact (hδ.2 u ⟨hmem.1.le,hmem.2.le⟩).2
  have hmark : o.location (0 : Fin 1) ∈ o.word.marks :=
    reciprocal_forceLocation_mem_marks U X z R x hv
  have hden : (u : ℂ)-star o.z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have hfc : ContinuousAt o.f (u : ℂ) :=
    (PlaneTurn.hasDerivAt_f (-U) (-(U+X)) p.ρ z R x hden).continuousAt
  have hu0 : u ≠ 0 := by intro h; rw [h,abs_zero] at ha; linarith [ha.1]
  have hdriver := opening_f_ne_driver (w := -U) (v := -(U+X)) (ρ := p.ρ) (z := z)
    (R := R) (x := x) hz' hu0
  have hforce : o.f (u : ℂ) ≠ cis (-(U+X)) := by
    intro he
    have h := (opening_inv_f_real o hz' u).2
    rw [he] at h
    have hloc : o.location (0 : Fin 1) = u := by
      change (o.inv (cis (-(U+X)))).re = u
      rw [h,Complex.ofReal_re]
    exact hnot (hloc ▸ hmark)
  have hI' : u ∈ Ioo (-(3*o.R)) (3*o.R) := abs_lt.1 (ha.2.trans (by linarith))
  have hf := (opening_real_arguments (-U) (-(U+X)) p.ρ z R x hR hz u hI').2.1
  change o.f (u : ℂ) = cis (o.lift (u : ℂ)).im at hf
  have hd : cis (o.lift (u : ℂ)).im ≠ cis o.a.w := by rw [← hf]; exact hdriver
  have hm (i : o.a.Idx) : cis (o.lift (u : ℂ)).im ≠ cis (o.a.v i) := by
    have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
    subst i
    rw [← hf]
    exact hforce
  have hh := harmonic_continuousAt_cis o.a p.q p.C (o.lift (u : ℂ)).im hd hm
  rw [← hf] at hh
  have huB : (u : ℂ) ∈ ball (0 : ℂ) (3*o.R) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hI'
  have hcc : ContinuousAt (o.correction p.q p.b) (u : ℂ) :=
    (PlaneTurn.continuousOn_correction (-U) (-(U+X)) p.ρ z R x hR hz p.q p.b).continuousAt
      (isOpen_ball.mem_nhds huB)
  have hcont := ((hh.comp hfc).add hcc).sub (continuousAt_const (y := o.word.heights p.q o.x))
  have h := hcont.tendsto.mono_left (show 𝓝[H] (u : ℂ) ≤ 𝓝 (u : ℂ) from nhdsWithin_le_nhds)
  have heq := opening_real_mean_eq hp U X hX z R x hv hu hmem
  change Tendsto _ _ (𝓝 (o.a.harmonic p.q p.C (o.f (u : ℂ))+o.correction p.q p.b (u : ℂ)-o.word.heights p.q o.x)) at h
  rw [heq,sub_self] at h
  exact h

end IGBlueprint.Lib.N28_3
