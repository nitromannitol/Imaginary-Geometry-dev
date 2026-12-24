import IGBlueprint.Lib.N11_4TgbOrd

/-! # Node 11.4, the banks of the alternative chord: the slit up to the wall

The completion of the crossing may leave the half plane.  `exists_slit`: the slit from the tip up to its first point off the half plane is connected,
lies in the closed half plane and holds the tip. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Tgb

theorem vSeg_sub (B : EndBox) (s t : ℝ) : vSeg B s t ⊆ B.area := by
  rintro _ ⟨u, -, rfl⟩
  refine mem_image_of_mem _ ⟨?_, ?_⟩
  · norm_num
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The end of a curve after its last point off the half plane. -/
theorem last_off {R : Curve} (h0 : R.start ∉ half) (h1 : R.finish ∈ half) : ∃ T ⊆ R.trace, IsPreconnected T ∧ T ⊆ closure half ∧ R.finish ∈ T ∧
    ∃ r ∈ T, r ∉ half := by
  have hc := N1_2.continuousOn_run R
  have hZ : IsCompact (Icc (0:ℝ) 1 ∩ R.run ⁻¹' halfᶜ) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc N17_2Far.isOpen_half.isClosed_compl) inter_subset_left
  obtain ⟨a, ⟨ha, ha'⟩, hm⟩ := hZ.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 (by rintro rfl; exact ha' h1)
  have hs : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ha.1
  have hin : R.run '' Ioc a 1 ⊆ half := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra k
    exact not_lt.2 (hm ⟨⟨ha.1.trans hu.1.le, hu.2⟩, k⟩) hu.1
  refine ⟨R.run '' Icc a 1, image_mono hs, isPreconnected_Icc.image _ (hc.mono hs), ?_, ⟨1, ⟨ha.2, le_rfl⟩, rfl⟩, _, ⟨a, ⟨le_rfl, ha.2⟩, rfl⟩, ha'⟩
  have h2 : Icc a 1 = closure (Ioc a 1) := (closure_Ioc ha1.ne).symm
  have h3 : ContinuousOn R.run (closure (Ioc a 1)) := h2 ▸ hc.mono hs
  rw [h2]
  exact h3.image_closure.trans (closure_mono hin)

variable {J₀ J₁ : Junction} {κ : Shape} {x₀ x : MidChord}

/-- **The slit up to the wall.** -/
theorem exists_slit (hB : (J₀.box κ).F.box.valid) {R : Curve} (h0 : R.start ∉ half) (h1 : R.finish ∈ (J₀.box κ).F.box.v)
    (h2 : (x.cross J₀ κ).start ∈ (J₀.box κ).F.box.v) (h3 : (x.cross J₀ κ).trace ⊆ (J₀.box κ).F.box.area) :
    ∃ S ⊆ slitSet J₀ κ R x, IsPreconnected S ∧ S ⊆ closure half ∧ (∃ r ∈ S, r ∉ half) ∧
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (x.cross J₀ κ).finish ∈ S := by
  set B := (J₀.box κ).F.box with hBd
  set a := J₀.e.sign * x.height₀ J₀ κ with had
  have hv : B.v ⊆ half := (image_mono fun z hz => hz.1).trans hB.2.2
  obtain ⟨T, hT, Tc, Tcl, Tf, r, hr, hr'⟩ := last_off h0 (hv h1)
  have hct : Continuous (dilation (Real.exp a)) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have sg : IsPreconnected (vSeg B (vHeight B R.finish) (vHeight B (x.cross J₀ κ).start)) :=
    isPreconnected_Icc.image _ (N11_4F.continuous_vPoint hB |>.comp (by fun_prop :
      Continuous fun u : ℝ => ((vHeight B R.finish, vHeight B (x.cross J₀ κ).start), u))).continuousOn
  have xc : IsPreconnected (x.cross J₀ κ).trace := isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
  have e1 : R.finish ∈ vSeg B (vHeight B R.finish) (vHeight B (x.cross J₀ κ).start) := ⟨0, ⟨le_rfl, zero_le_one⟩, (vPoint_vHeight hB h1).1 _⟩
  have e2 : (x.cross J₀ κ).start ∈ vSeg B (vHeight B R.finish) (vHeight B (x.cross J₀ κ).start) :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, (vPoint_vHeight hB h2).2 _⟩
  have e3 : (x.cross J₀ κ).start ∈ (x.cross J₀ κ).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have e4 : (x.cross J₀ κ).finish ∈ (x.cross J₀ κ).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨dilation (Real.exp a) '' (T ∪ vSeg B (vHeight B R.finish) (vHeight B (x.cross J₀ κ).start) ∪ (x.cross J₀ κ).trace),
    image_mono (union_subset_union_left _ (union_subset_union_left _ hT)), ?_, ?_, ⟨_, mem_image_of_mem _ (Or.inl (Or.inl hr)), fun h => hr' ((dilation_exp_mem_half _ _).1 h)⟩,
    mem_image_of_mem _ (Or.inr e4)⟩
  · exact ((Tc.union R.finish Tf e1 sg).union (x.cross J₀ κ).start (Or.inr e2) e3 xc).image _ hct.continuousOn
  · rintro _ ⟨p, hp, rfl⟩
    refine map_mem_closure hct (s := half) ?_ fun q hq => (dilation_exp_mem_half _ _).2 hq
    rcases hp with (hp | hp) | hp
    exacts [Tcl hp, subset_closure (hB.2.2 (vSeg_sub _ _ _ hp)), subset_closure (hB.2.2 (h3 hp))]

end IGBlueprint.Lib.N11_4Tgn
