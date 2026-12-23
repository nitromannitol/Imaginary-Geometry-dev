import IGBlueprint.Lib.N77_0Dil

/-! Node 77.0: the pair components and the winding rates of an ordered pair are preserved by a
dilation. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N77_0

open IGBlueprint IGBlueprint.Lib

/-! ### Transport of the lenses -/

theorem between_mv {q : Curve} (hq : q.Simple) (S : Sph ≃ₜ Sph) {x y : Sph} (h : q.precedes x y)
    (hne : x ≠ y) :
    (q.map S).precedes (S x) (S y) ∧ (q.map S).between (S x) (S y) = (q.between x y).map S ∧
      ((q.map S).between (S x) (S y)).openTrace = S '' (q.between x y).openTrace := by
  obtain ⟨hlt, hbs, -⟩ := between_simple hq h hne
  have eb : (q.map S).between (S x) (S y) = (q.between x y).map S :=
    between_mapH S.continuous S.injective h.1 h.2.1 hlt
  refine ⟨(map_simple hq S.continuous S.injective).2.2.2 _ _ h, eb, ?_⟩
  rw [eb]
  exact (map_simple hbs S.continuous S.injective).2.2.1

theorem entry_ne {l : Lens} (hv : l.valid) : l.entry ≠ l.exit := fun e =>
  OnePoint.coe_ne_infty _ (hv.2.2.2.1.injOn
    (N4_5.pt_mem_closure_half (by simp : (0 : ℝ) ≤ (0 : ℂ).im)) pole_cl e)

/-- The chart of an incident lens does not reach the two ends of the sphere. -/
theorem chart_fin {l : Lens} {a c : Passage} (h : l.incident a c) (ha : a.line) (hc : c.line) :
    ∀ z ∈ closure H \ {0}, ∃ w, l.chart (pt z) = packed w := by
  obtain ⟨hv, -, hw⟩ := h
  intro z hz
  have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hzim : 0 ≤ z.im := by
    have h1 : z ∈ {z : ℂ | 0 ≤ z.im} := e ▸ hz.1
    exact h1
  have hzc : (pt z : Sph) ∈ closure half := N4_5.pt_mem_closure_half hzim
  rcases eq_or_lt_of_le hzim with h0 | h0
  swap
  · obtain ⟨w, -, hw⟩ := hv.2.1 ⟨z, h0, rfl⟩
    exact ⟨w, hw.symm⟩
  have hre : z.re ≠ 0 := fun hr => hz.2 (Complex.ext hr h0.symm)
  have hreal : (pt z : Sph) = realPt z.re := by
    show pt z = pt (z.re : ℂ)
    exact congrArg pt (Complex.ext (by simp) (by simp [← h0]))
  have side : ∃ s : Side, (pt z : Sph) ∈ s.physicalRay := by
    rcases lt_or_gt_of_ne hre with hn | hp
    · refine ⟨.left, z.re, ?_, hreal.symm⟩
      show 0 < Side.left.sign * z.re
      simp [Side.sign]
      linarith
    · refine ⟨.right, z.re, ?_, hreal.symm⟩
      show 0 < Side.right.sign * z.re
      simpa [Side.sign] using hp
  obtain ⟨s, hs⟩ := side
  have key : ∀ q : Passage, q.line → q.packedLine.precedes l.entry l.exit →
      l.chart (pt z) ∈ (q.packedLine.between l.entry l.exit).openTrace →
      ∃ w, l.chart (pt z) = packed w := by
    intro q hq hp hm
    have hqs := simple_packedLine hq
    obtain ⟨-, -, htr⟩ := between_simple hqs hp (entry_ne hv)
    have hm' : l.chart (pt z) ∈ (q.packedLine.between l.entry l.exit).trace :=
      image_mono Ioo_subset_Icc_self hm
    rw [htr] at hm'
    obtain ⟨u, hu, hue⟩ := hm'
    obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hp.1
    obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec hp.2.1
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨a1.1.trans hu.1, hu.2.trans b1.2⟩
    have htrq : l.chart (pt z) ∈ q.packedLine.trace := ⟨u, huI, hue⟩
    rw [N29_5.packedLine_eq] at htrq
    obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (packed_run hq).1
    have hmem : l.chart (pt z) ∈ N29_5.packedPath q.pos '' Icc 0 1 := by
      obtain ⟨v, hv1, hv2⟩ := htrq
      obtain ⟨t, ht, rfl⟩ := hψ.surj hv1
      exact ⟨t, ht, (hψ.run t ht).symm.trans hv2⟩
    obtain ⟨t, ht, hte⟩ := hmem
    rcases icc_cases ht with rfl | rfl | htm
    rotate_left 2
    · exact ⟨_, hte.symm.trans (path_mem q.pos htm)⟩
    · rw [path_zero] at hte
      have h0e : q.packedLine.run 0 = pt (-1) := start_packed hq
      have hu0 : u = 0 :=
        hqs huI ⟨le_rfl, zero_le_one⟩ (hue.trans (hte.symm.trans h0e.symm))
      have ht1 : q.packedLine.firstTime {l.entry} = 0 := le_antisymm (hu0 ▸ hu.1) a1.1
      have hent : l.entry = l.chart (pt z) := by rw [← a2, ht1, h0e, hte]
      exact absurd (hv.2.2.2.1.injOn
        (N4_5.pt_mem_closure_half (by simp : (0 : ℝ) ≤ (0 : ℂ).im)) hzc hent)
        (fun h => hz.2 (OnePoint.coe_injective h).symm)
    · rw [path_one] at hte
      have h1e : q.packedLine.run 1 = pt 1 := finish_packed hq
      have hu1 : u = 1 :=
        hqs huI ⟨zero_le_one, le_rfl⟩ (hue.trans (hte.symm.trans h1e.symm))
      have ht2 : q.packedLine.firstTime {l.exit} = 1 := le_antisymm b1.2 (hu1 ▸ hu.2)
      have hex : l.exit = l.chart (pt z) := by rw [← b2, ht2, h1e, hte]
      exact absurd (hv.2.2.2.1.injOn pole_cl hzc hex).symm (OnePoint.coe_ne_infty _)
  have hbank : l.chart (pt z) ∈ IGBlueprint.bank l.chart s := ⟨_, hs, rfl⟩
  cases s
  · first
      | exact key a ha hw.1 (hw.2.2.1 ▸ hbank)
      | exact key c hc hw.2.1 (hw.2.2.2 ▸ hbank)
  · first
      | exact key a ha hw.1 (hw.2.2.1 ▸ hbank)
      | exact key c hc hw.2.1 (hw.2.2.2 ▸ hbank)

theorem incident_ml {κ : ℂ} {e β : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) (hβ : 0 < β) {l : Lens}
    {a a' c c' : Passage} (ha : Moved κ a a') (hc : Moved κ c c') (h : l.incident a c) :
    (ml κ S β hβ l).incident a' c' := by
  have hfin := chart_fin h ha.line hc.line
  obtain ⟨hv, ⟨z, hz, hU⟩, hw⟩ := h
  have L := lm_ml κ S β hβ l
  refine ⟨lm_valid L hS hv hfin, ⟨z + κ, ?_, ?_⟩, ?_⟩
  · rw [gap_mv ha hc]
    exact mem_image_of_mem _ hz
  · rw [L.dom, hU, gap_mv ha hc]
    exact (Homeomorph.addRight κ).image_connectedComponentIn hz
  · obtain ⟨w1, w2, w3, w4⟩ := hw
    have m1 := between_mv (simple_packedLine ha.line) S w1 (entry_ne hv)
    have m2 := between_mv (simple_packedLine hc.line) S w2 (entry_ne hv)
    unfold Lens.walls
    rw [L.entry, L.exit, packedLine_mv hS ha, packedLine_mv hS hc, L.bank, L.bank]
    exact ⟨m1.1, m2.1, by rw [m1.2.2, w3], by rw [m2.2.2, w4]⟩

theorem lm_back {κ : ℂ} {β : ℝ} {S : Sph ≃ₜ Sph} {hβ : 0 < β} {l l' : Lens}
    (h : Lm (-κ) S.symm β hβ l' l) : Lm κ S β⁻¹ (inv_pos.2 hβ) l l' := by
  constructor
  · rw [h.dom, image_image]
    simp only [neg_add_cancel_right, image_id']
  · funext x
    rw [h.chart]
    show l'.chart x = S (S.symm (l'.chart (dil3 β hβ (dil3 β⁻¹ (inv_pos.2 hβ) x))))
    rw [S.apply_symm_apply]
    refine congrArg l'.chart ?_
    rw [dil3_eq, dil3_eq]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt z = pt ((β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * z))
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hβ.ne')]

theorem exists_scaled {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {l : Lens}
    (hv : l.valid) (hne : (points l.dom).Nonempty)
    (hfin : ∀ z ∈ closure H \ {0}, ∃ w, l.chart (pt z) = packed w) :
    ∃ (β : ℝ) (hβ : 0 < β), (ml κ S β hβ l).scaled := by
  set P : Set ℂ := Complex.exp '' ((fun z => z + κ) '' points l.dom) with hP
  have hPo : IsOpen P :=
    Complex.isOpenMap_exp _ ((Homeomorph.addRight κ).isOpenMap _ l.dom.isOpen)
  have hdense : DenseRange planeList :=
    Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
      (TopologicalSpace.exists_dense_seq ℂ)
  have hex : {i | planeList i ∈ P}.Nonempty := by
    obtain ⟨i, hi⟩ := hdense.exists_mem_open hPo ((hne.image _).image _)
    exact ⟨i, hi⟩
  set j := sInf {i | planeList i ∈ P} with hj
  have hjP : planeList j ∈ P := Nat.sInf_mem hex
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hjP
  have hwV : (pt w : Sph) ∈ onSphere l.dom := ⟨w, hw, rfl⟩
  obtain ⟨x, ⟨z0, hz0, rfl⟩, hx⟩ := hv.1.2.2.1.surjOn hwV
  have hlm : unpack (l.chart (pt z0)) = w := OnePoint.coe_injective hx
  have hz0n : z0 ≠ 0 := fun h => by
    rw [h] at hz0
    exact lt_irrefl (0 : ℝ) (by simpa [mem_H] using hz0)
  have hβ : 0 < ‖z0‖ := norm_pos_iff.2 hz0n
  refine ⟨‖z0‖, hβ, ?_⟩
  have L := lm_ml κ S ‖z0‖ hβ l
  have hph : (ml κ S ‖z0‖ hβ l).physical = P := by
    show Complex.exp '' points (ml κ S ‖z0‖ hβ l).dom = P
    rw [L.dom]
  unfold Lens.scaled
  rw [hph, ← hj]
  have hbn : (‖z0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have ez : (‖z0‖ : ℂ) * (z0 / (‖z0‖ : ℂ)) = z0 := mul_div_cancel₀ _ hbn
  refine ⟨z0 / (‖z0‖ : ℂ), ?_, ?_, ?_⟩
  · rw [← mul_H hβ, ez]
    exact hz0
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ.le, div_self hβ.ne']
  · have hz0c : z0 ∈ closure H \ {0} := ⟨subset_closure hz0, hz0n⟩
    obtain ⟨w0, hw0⟩ := hfin z0 hz0c
    have hw0w : w0 = w := by rw [← hlm, hw0, N29_5.unpack_packed]
    show Complex.exp (unpack ((ml κ S ‖z0‖ hβ l).chart (pt (z0 / (‖z0‖ : ℂ))))) = planeList j
    have e1 : (ml κ S ‖z0‖ hβ l).chart (pt (z0 / (‖z0‖ : ℂ))) = S (l.chart (pt z0)) := by
      show S (l.chart (pt ((‖z0‖ : ℂ) * (z0 / (‖z0‖ : ℂ))))) = _
      rw [ez]
    rw [e1, hw0, hS.packed, N29_5.unpack_packed, hw0w]
    exact he

/-! ### The log partition -/

theorem comp_mv {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) {A U' : Set X}
    (hU : IsComp (h '' A) U') : ∃ U, IsComp A U ∧ U' = h '' U := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hU
  exact ⟨_, ⟨z, hz, rfl⟩, e.trans (h.image_connectedComponentIn hz).symm⟩

theorem comp_push {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) {A U : Set X} (hU : IsComp A U) :
    IsComp (h '' A) (h '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨h z, mem_image_of_mem _ hz, h.image_connectedComponentIn hz⟩

theorem prec_mv {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {a a' : Passage}
    (h : Moved κ a a') {x y : Sph} (hp : a.packedLine.precedes x y) :
    a'.packedLine.precedes (S x) (S y) := by
  rw [packedLine_mv hS h]
  exact (map_simple (simple_packedLine h.line) S.continuous S.injective).2.2.2 _ _ hp

theorem slit_mv {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {a a' : Passage}
    (h : Moved κ a a') : a'.slitRegion = (fun z => (e : ℂ) * z) '' a.slitRegion := by
  have he : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.e_pos.ne'
  have hb : Function.Bijective fun z : ℂ => (e : ℂ) * z := (Homeomorph.mulLeft₀ _ he).bijective
  unfold Passage.slitRegion
  rw [image_compl_eq hb, image_insert_eq, mul_zero, h.range_eq, image_image, image_image]
  refine congrArg _ (congrArg _ (image_congr fun z _ => ?_))
  rw [Complex.exp_add, hS.exp, mul_comm]

theorem logPartition_mv {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S)
    {a a' b b' c c' : Passage} (ha : Moved κ a a') (hb : Moved κ b b') (hc : Moved κ c c')
    (h : logPartition a b c) : logPartition a' b' c' := by
  obtain ⟨-, -, -, h4, h5, h6, h7⟩ := h
  have he : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.e_pos.ne'
  set τ := Homeomorph.addRight κ with hτ
  set μ := Homeomorph.mulLeft₀ (e : ℂ) he with hμ
  have hg : a'.gapRegion c' = τ '' a.gapRegion c := gap_mv ha hc
  have hsl : a'.slitRegion = μ '' a.slitRegion := slit_mv hS ha
  have hex : ∀ z, Complex.exp (τ z) = μ (Complex.exp z) := fun z => by
    show Complex.exp (z + κ) = (e : ℂ) * Complex.exp z
    rw [Complex.exp_add, hS.exp, mul_comm]
  have himg : ∀ U : Set ℂ, Complex.exp '' (τ '' U) = μ '' (Complex.exp '' U) := fun U => by
    rw [image_image, image_image]
    exact image_congr fun z _ => hex z
  have back : ∀ l' : Lens, l'.incident a' c' → ∃ l : Lens, l.incident a c ∧
      Lm κ S 1⁻¹ (inv_pos.2 one_pos) l l' := by
    intro l' hl'
    exact ⟨_, incident_ml hS.symm one_pos ha.symm hc.symm hl',
      lm_back (lm_ml (-κ) S.symm 1 one_pos l')⟩
  have pback : ∀ {q q' : Passage}, Moved κ q q' → ∀ x y : Sph,
      q'.packedLine.precedes (S x) (S y) → q.packedLine.precedes x y := by
    intro q q' hq x y hp
    have := prec_mv hS.symm hq.symm hp
    rwa [S.symm_apply_apply, S.symm_apply_apply] at this
  refine ⟨simple_packedLine ha.line', simple_packedLine hb.line', simple_packedLine hc.line',
    ?_, ?_, ?_, ?_⟩
  · rw [hg, hsl]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hex]
      exact mem_image_of_mem _ (h4.mapsTo hz)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
      rw [hex, hex] at hzw
      rw [h4.injOn hz hw (μ.injective hzw)]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h4.surjOn hy
      exact ⟨τ z, mem_image_of_mem _ hz, hex z⟩
  · intro U' hU'
    rw [hg] at hU'
    obtain ⟨U, hU, rfl⟩ := comp_mv τ hU'
    obtain ⟨h51, l, hl, hdom⟩ := h5 U hU
    refine ⟨?_, ml κ S 1 one_pos l, incident_ml hS one_pos ha hc hl, ?_⟩
    · rw [himg, hsl]
      exact comp_push μ h51
    · rw [(lm_ml κ S 1 one_pos l).dom, hdom]
      rfl
  · intro l' hl'
    obtain ⟨l, hl, L⟩ := back l' hl'
    rw [packedLine_mv hS hb]
    exact lm_crosses L hS hl.1 (simple_packedLine hb.line) (h6 l hl)
  · intro l' j' hl' hj' hp
    obtain ⟨l, hl, L⟩ := back l' hl'
    obtain ⟨j, hj, J⟩ := back j' hj'
    rw [L.exit, J.entry] at hp ⊢
    obtain ⟨p1, p2⟩ := h7 l j hl hj (pback ha _ _ hp)
    exact ⟨prec_mv hS hc p1, prec_mv hS hb p2⟩

/-! ### The relative lift -/

theorem on_line {a : Passage} (ha : a.line) {z : ℂ} (h1 : z ∈ closure a.above)
    (h2 : z ∈ closure a.below) : z ∈ range a.pos := by
  obtain ⟨hU, hD, hdisj, hcov, -⟩ := (proper_of_line ha).sides'
  by_contra hz
  have hm : z ∈ N29_1.upSet a.pos ∪ N29_1.downSet a.pos := by
    rw [hcov]; exact hz
  rcases hm with hm | hm
  · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h2 _ hU hm
    exact disjoint_left.1 hdisj w1 w2
  · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h1 _ hD hm
    exact disjoint_left.1 hdisj w2 w1

theorem rel_mv {κ : ℂ} {a0 : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ a0 S) {α α' b : Passage}
    (hm : Moved κ α α') {A B : Curve} (h : orderedLifts α b (A, B))
    (hA' : α'.lifts (dilC a0 A)) :
    orderedLifts α' (relativeLift α' (dilC a0 B)) (dilC a0 A, dilC a0 B) ∧
      Moved κ b (relativeLift α' (dilC a0 B)) := by
  have hb : b.line := h.2.1.1
  set b1 : Passage := {b with pos := fun t => b.pos t + κ} with hb1
  have hm1 : Moved κ b b1 := Moved.add hb κ
  have l1 : b1.lifts (dilC a0 B) := lifts_mv hS hm1 h.2.1
  have e' : α'.packedLine.map expPacked = dilC a0 A := hA'.2
  have o1 : orderedLifts α' b1 (α'.packedLine.map expPacked, dilC a0 B) := by
    refine ⟨⟨hm.line', rfl⟩, l1, fun i => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.2.2 i
    have ma := hm.translate i
    have mb := hm1.translate i
    have mc := hm.translate (i + 1)
    exact ⟨lower_mv ma mb h1, lower_mv mb mc h2,
      fun s => h3 (sharedAny_mv ma.symm mb.symm s),
      fun s => h4 (sharedAny_mv mb.symm mc.symm s), logPartition_mv hS ma mb mc h5⟩
  have sp : (relativeLift α' (dilC a0 B)).lifts (dilC a0 B) ∧
      orderedLifts α' (relativeLift α' (dilC a0 B))
        (α'.packedLine.map expPacked, dilC a0 B) :=
    Classical.epsilon_spec (p := fun b : Passage => b.lifts (dilC a0 B) ∧
      orderedLifts α' b (α'.packedLine.map expPacked, dilC a0 B)) ⟨b1, l1, o1⟩
  set b' := relativeLift α' (dilC a0 B) with hb'
  obtain ⟨i, φ, hφ⟩ := lifts_unique l1 sp.1
  have B' := betw_of_ordered sp.2
  have anti : Antitone fun i : ℤ => (α'.translate i).above :=
    antitone_int_of_succ_le fun i => ((o1.2.2 i).2.1.2.1).trans ((o1.2.2 i).1.2.1)
  have mono : Monotone fun i : ℤ => (α'.translate i).below :=
    monotone_int_of_le_succ fun i => ((o1.2.2 i).1.1).trans ((o1.2.2 i).2.1.1)
  have rb : range b'.pos = range (b1.translate i).pos := by
    have e : b'.pos = (b1.translate i).pos ∘ φ := funext hφ
    rw [e, φ.surjective.range_comp]
  have h0 : α'.translate 0 = α' := translate_zero_passage α'
  have hi : i = 0 := by
    by_contra hi
    rcases lt_or_gt_of_ne hi with hn | hp
    · have r1 : range b'.pos ⊆ closure α'.below := by
        rw [rb]
        refine ((o1.2.2 i).2.1.2.2.1).trans (closure_mono ?_)
        have := mono (show i + 1 ≤ 0 by omega)
        simpa only [h0] using this
      have r2 : range b'.pos ⊆ range α'.pos := fun z hz =>
        on_line hm.line' (B'.lo hz) (r1 hz)
      exact B'.na (shared_of_sub hm.line' B'.line zero_lt_one
        fun t _ => r2 (mem_range_self t)).1
    · have r1 : range b'.pos ⊆ closure (α'.translate 1).above := by
        rw [rb]
        exact ((o1.2.2 i).1.2.2.2).trans (closure_mono (anti (show 1 ≤ i by omega)))
      have hl1 : (α'.translate 1).line := line_translate hm.line' 1
      have r2 : range b'.pos ⊆ range (α'.translate 1).pos := fun z hz =>
        on_line hl1 (r1 hz) (B'.hi hz)
      exact B'.nc (shared_of_sub hl1 B'.line zero_lt_one
        fun t _ => r2 (mem_range_self t)).2
  have o2 : orderedLifts α' b' (dilC a0 A, dilC a0 B) := e' ▸ sp.2
  refine ⟨o2, hm1.line, B'.line, ?_⟩
  refine ⟨φ.trans (Classical.choose hm1.pos), fun t => ?_⟩
  have hz : ∀ w : ℂ, deck 0 w = w := fun w => by
    unfold deck
    simp
  rw [hφ, hi, hz]
  exact Classical.choose_spec hm1.pos (φ t)

/-! ### The pair components -/

def dilE (a : ℝ) (ha : 0 < a) : Curve ≃ᵐ Curve where
  toFun := dilC a
  invFun := dilC a⁻¹
  left_inv := N61_1.map_map_dil ha
  right_inv := fun A => by
    have := N61_1.map_map_dil (inv_pos.2 ha) A
    rwa [inv_inv] at this
  measurable_toFun := measurable_dilC ha
  measurable_invFun := measurable_dilC (inv_pos.2 ha)

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (i + j) w := by
  unfold deck
  push_cast
  ring

/-- A held lift of the dilated curve is a shift of the held lift. -/
theorem held_mv {a0 : ℝ} (ha : 0 < a0) {α : Passage} {A : Curve} (h : α.lifts A) :
    ∃ (κ : ℂ) (S : Sph ≃ₜ Sph), Shift κ a0 S ∧ Moved κ α (heldLift (dilC a0 A)) ∧
      (heldLift (dilC a0 A)).lifts (dilC a0 A) := by
  set s0 := sInf {s | 0 ≤ (α.pos s).re + Real.log a0} with hs0
  set j : ℤ := -⌊(α.pos s0).im / fullTurn⌋ with hj
  set κ0 : ℂ := deck j (Real.log a0 : ℂ) with hκ0
  obtain ⟨S0, hS0⟩ := exists_shift ha j
  set a1 : Passage := {α with pos := fun t => α.pos t + κ0} with ha1
  have m1 : Moved κ0 α a1 := Moved.add h.1 κ0
  have l1 : a1.lifts (dilC a0 A) := lifts_mv hS0 m1 h
  have hre : ∀ s, (a1.pos s).re = (α.pos s).re + Real.log a0 := fun s => by
    show (α.pos s + κ0).re = _
    simp [hκ0, deck]
  have him : (a1.pos s0).im = (α.pos s0).im + fullTurn * j := by
    show (α.pos s0 + κ0).im = _
    simp [hκ0, deck]
  have h2 : 0 < fullTurn := by
    unfold fullTurn
    positivity
  have hin : (a1.pos (sInf {s | 0 ≤ (a1.pos s).re})).im ∈ Ico 0 fullTurn := by
    have e : {s | 0 ≤ (a1.pos s).re} = {s | 0 ≤ (α.pos s).re + Real.log a0} := by
      ext s
      show 0 ≤ (a1.pos s).re ↔ _
      rw [hre]
      rfl
    rw [e, ← hs0, him]
    have e2 : (α.pos s0).im + fullTurn * j = fullTurn * Int.fract ((α.pos s0).im / fullTurn) := by
      rw [Int.fract, hj]
      push_cast
      field_simp
      ring
    rw [e2]
    refine ⟨mul_nonneg h2.le (Int.fract_nonneg _), ?_⟩
    have := mul_lt_mul_of_pos_left (Int.fract_lt_one ((α.pos s0).im / fullTurn)) h2
    rwa [mul_one] at this
  have sp : (heldLift (dilC a0 A)).lifts (dilC a0 A) ∧ _ :=
    Classical.epsilon_spec (p := fun a : Passage =>
      a.lifts (dilC a0 A) ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn)
      ⟨a1, l1, hin⟩
  obtain ⟨i, φ, hφ⟩ := lifts_unique l1 sp.1
  obtain ⟨S, hS⟩ := exists_shift ha (i + j)
  refine ⟨_, S, hS, ⟨h.1, sp.1.1, φ, fun t => ?_⟩, sp.1⟩
  rw [hφ]
  show deck i (α.pos (φ t) + κ0) = α.pos (φ t) + deck (i + j) (Real.log a0 : ℂ)
  rw [hκ0]
  unfold deck
  push_cast
  ring

theorem pair_dil (p : PairParameters) (hp : p.good) {a0 : ℝ} (ha : 0 < a0) (A : Curve)
    (M : Measure Curve) [IsProbabilityMeasure M] (h : pairComponents p A M) :
    pairComponents p (dilC a0 A) (M.map (dilC a0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set α := heldLift A with hα
  have hαA : α.lifts A := by
    obtain ⟨B, hB⟩ := h4.exists
    exact hB.1.1
  obtain ⟨κ, S, hS, hm, hA'⟩ := held_mv ha hαA
  set α' := heldLift (dilC a0 A) with hα'
  have hmc := hm.translate 1
  have hfin : ∀ l : Lens, l.incident α (α.translate 1) →
      ∀ z ∈ closure H \ {0}, ∃ w, l.chart (pt z) = packed w := fun l hl =>
    chart_fin hl hm.line hmc.line
  have hfin' : ∀ l : Lens, l.incident α' (α'.translate 1) →
      ∀ z ∈ closure H \ {0}, ∃ w, l.chart (pt z) = packed w := fun l hl =>
    chart_fin hl hm.line' hmc.line'
  have hne : ∀ (l : Lens) (a c : Passage), l.incident a c → (points l.dom).Nonempty := by
    intro l a c hl
    obtain ⟨z, hz, e⟩ := hl.2.1
    exact ⟨z, e ▸ mem_connectedComponentIn hz⟩
  have back : ∀ l' : Lens, l'.incident α' (α'.translate 1) ∧ l'.scaled →
      ∃ (l : Lens) (β : ℝ) (hβ : 0 < β), (l.incident α (α.translate 1) ∧ l.scaled) ∧
        Lm κ S β hβ l l' := by
    intro l' hl'
    obtain ⟨β, hβ, hsc⟩ := exists_scaled hS.symm hl'.1.1 (hne _ _ _ hl'.1) (hfin' l' hl'.1)
    exact ⟨_, β⁻¹, inv_pos.2 hβ,
      ⟨incident_ml hS.symm hβ hm.symm hmc.symm hl'.1, hsc⟩,
      lm_back (lm_ml (-κ) S.symm β hβ l')⟩
  have hbase : ∀ᵐ B ∂M, ∀ (l l' : Lens) (β : ℝ) (hβ : 0 < β),
      l.incident α (α.translate 1) ∧ l.scaled → l'.incident α' (α'.translate 1) →
      Lm κ S β hβ l l' →
      l'.traversal (relativeLift α' (dilC a0 B)).packedLine
        = dilC β⁻¹ (l.traversal (relativeLift α B).packedLine) := by
    filter_upwards [h4] with B hB
    intro l l' β hβ hl hl' L
    obtain ⟨-, mb⟩ := rel_mv hS hm hB.1 hA'
    rw [packedLine_mv hS mb,
      lm_traversal L hS hl.1.1 hl'.1 (simple_packedLine mb.line) (hB.2.1 l hl)]
    show _ = Curve.map _ (dilation β⁻¹)
    rw [dil3_symm]
  show (∀ U, IsComp (α'.gapRegion (α'.translate 1)) U → ∃ l ∈
      {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled}, points l.dom = U) ∧
    (∀ l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled},
      HasLawOn (M.map (dilC a0)) (fun B => l.traversal (relativeLift α' B).packedLine)
        (chordal p.q p.word)) ∧
    AcrossLenses (M.map (dilC a0))
      (fun l => l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled})
      (fun l B => l.traversal (relativeLift α' B).packedLine) ∧
    (∀ᵐ B ∂M.map (dilC a0), orderedLifts α' (relativeLift α' B) (dilC a0 A, B) ∧
      (∀ l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled},
        l.crosses (relativeLift α' B).packedLine) ∧
      ∀ l j, l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled} →
        j ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled} →
        α'.packedLine.precedes l.exit j.entry →
        (relativeLift α' B).packedLine.precedes l.exit j.entry)
  have eM : M.map (dilC a0) = M.map (dilE a0 ha) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U' hU'
    rw [gap_mv hm hmc] at hU'
    obtain ⟨U, hU, e⟩ := comp_mv (Homeomorph.addRight κ) hU'
    obtain ⟨l, hl, hdom⟩ := h1 U hU
    obtain ⟨β, hβ, hsc⟩ := exists_scaled hS hl.1.1 (hne _ _ _ hl.1) (hfin l hl.1)
    refine ⟨_, ⟨incident_ml hS hβ hm hmc hl.1, hsc⟩, ?_⟩
    rw [(lm_ml κ S β hβ l).dom, hdom, e]
    rfl
  · intro l' hl'
    obtain ⟨l, β, hβ, hl, L⟩ := back l' hl'
    have law := h2 l hl
    have hae : (fun B => l'.traversal (relativeLift α' (dilE a0 ha B)).packedLine)
        =ᵐ[M] fun B => dilC β⁻¹ (l.traversal (relativeLift α B).packedLine) := by
      filter_upwards [hbase] with B hB
      exact hB l l' β hβ hl hl'.1 L
    have hm2 : AEMeasurable
        (fun B => dilC β⁻¹ (l.traversal (relativeLift α B).packedLine)) M :=
      (measurable_dilC (inv_pos.2 hβ)).comp_aemeasurable law.1
    have hm3 : AEMeasurable (fun B => l'.traversal (relativeLift α' B).packedLine)
        (M.map (dilE a0 ha)) :=
      (dilE a0 ha).measurableEmbedding.aemeasurable_map_iff.2 (hm2.congr hae.symm)
    rw [eM]
    refine ⟨hm3, ?_⟩
    rw [hm3.map_map_of_aemeasurable (dilE a0 ha).measurable.aemeasurable]
    refine (Measure.map_congr hae).trans ?_
    have e1 := (measurable_dilC (inv_pos.2 hβ)).aemeasurable.map_map_of_aemeasurable law.1
    refine e1.symm.trans ?_
    rw [law.2]
    have hw : p.word.ordered := N19_4Add.ordered_adjacent_word _ _
    have hwd : N61_1.wdil β⁻¹ p.word = p.word := by
      simp [N61_1.wdil, PairParameters.word, Word.adjacent]
    have := N61_1.chordal_wdil' hp.1.1 hw (inv_pos.2 hβ)
    rw [hwd] at this
    exact this.symm
  · intro n l' hsel hinj
    choose l β hβ hl L using fun i => back (l' i) (hsel i)
    have hinj0 : Function.Injective (Lens.dom ∘ l) := by
      intro i k hik
      apply hinj
      have e1 := (L i).dom
      have e2 := (L k).dom
      have : points (l i).dom = points (l k).dom := by
        have h' : (l i).dom = (l k).dom := hik
        rw [h']
      rw [this, ← e2] at e1
      exact TopologicalSpace.Opens.ext e1
    have ind := (h3 n l hl hinj0).comp (fun i => dilC (β i)⁻¹)
      (fun i => measurable_dilC (inv_pos.2 (hβ i)))
    have ind2 : iIndepFun (fun (i : Fin n) B =>
        (l' i).traversal (relativeLift α' (dilE a0 ha B)).packedLine) M := by
      refine ind.congr fun i => ?_
      filter_upwards [hbase] with B hB
      exact (hB (l i) (l' i) (β i) (hβ i) (hl i) (hsel i).1 (L i)).symm
    rw [eM]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at ind2 ⊢
    intro T sets hsets
    have := ind2 T hsets
    rw [(dilE a0 ha).map_apply, preimage_iInter₂]
    simp_rw [(dilE a0 ha).map_apply]
    exact this
  · rw [eM, (dilE a0 ha).measurableEmbedding.ae_map_iff]
    filter_upwards [h4] with B hB
    show orderedLifts α' (relativeLift α' (dilC a0 B)) (dilC a0 A, dilC a0 B) ∧
      (∀ l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled},
        l.crosses (relativeLift α' (dilC a0 B)).packedLine) ∧
      ∀ l j, l ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled} →
        j ∈ {l : Lens | l.incident α' (α'.translate 1) ∧ l.scaled} →
        α'.packedLine.precedes l.exit j.entry →
        (relativeLift α' (dilC a0 B)).packedLine.precedes l.exit j.entry
    obtain ⟨o, mb⟩ := rel_mv hS hm hB.1 hA'
    refine ⟨o, fun l' hl' => ?_, fun l' j' hl' hj' hpr => ?_⟩
    · obtain ⟨l, β, hβ, hl, L⟩ := back l' hl'
      rw [packedLine_mv hS mb]
      exact lm_crosses L hS hl.1.1 (simple_packedLine mb.line) (hB.2.1 l hl)
    · obtain ⟨l, β, hβ, hl, L⟩ := back l' hl'
      obtain ⟨j, γ, hγ, hj, J⟩ := back j' hj'
      rw [L.exit, J.entry] at hpr ⊢
      have h0 : α.packedLine.precedes l.exit j.entry := by
        have := prec_mv hS.symm hm.symm hpr
        rwa [S.symm_apply_apply, S.symm_apply_apply] at this
      exact prec_mv hS mb (hB.2.2 l j hl hj h0)

/-! ### Winding rates -/

theorem proper_dil {a : ℝ} (ha : 0 < a) {A : Curve} (hA : A ∈ properCurves) :
    dilC a A ∈ properCurves := by
  obtain ⟨k⟩ := exists_clock ha.ne' A
  obtain ⟨h0, h1, h2⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · show (dilC a A).run ((0 : I) : ℝ) = pt 0
    rw [← k.zero, k.run]
    show dilation a A.start = pt 0
    rw [h0]
    show pt ((a : ℂ) * 0) = pt 0
    rw [mul_zero]
  · show (dilC a A).run ((1 : I) : ℝ) = pole
    rw [← k.one, k.run]
    show dilation a A.finish = pole
    rw [h1]
    rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hm
    obtain ⟨x, hx⟩ := k.surj ⟨t, Ioo_subset_Icc_self ht⟩
    have hx' : (k.φ x : ℝ) = t := congrArg Subtype.val hx
    have hi := k.interior_of (x := x) (by rw [hx']; exact ht)
    obtain ⟨g0, g1⟩ := proper_run ⟨h0, h1, h2⟩ hi
    rw [← hx', k.run] at hm
    rcases hm with hm | hm
    · exact g0 ((dil_eq_pt0 ha.ne' _).1 hm)
    · exact g1 ((dil_eq_pole a _).1 hm)

theorem rate_shift {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {l : Filter ℝ} {j : ℝ}
    (hf : Tendsto (fun r => f r / Real.log r) l (𝓝 j)) (hl : Tendsto (fun r => r / a) l l)
    (hlog : Tendsto (fun r => |Real.log r|) l atTop) :
    Tendsto (fun r => f (r / a) / Real.log r) l (𝓝 j) := by
  have h1 := hf.comp hl
  have hlog' : Tendsto (fun r => |Real.log (r / a)|) l atTop := hlog.comp hl
  have h2 : Tendsto (fun r => Real.log a / Real.log r) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (tendsto_inv_atTop_zero.comp hlog).const_mul |Real.log a|
    rw [mul_zero] at this
    exact this.congr fun r => by
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv]
      rfl
  have h3 : Tendsto (fun r => f (r / a) / Real.log (r / a) * (1 - Real.log a / Real.log r)) l
      (𝓝 (j * (1 - 0))) := h1.mul (tendsto_const_nhds.sub h2)
  rw [sub_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0, hlog'.eventually_gt_atTop 0,
    hl.eventually (hlog.eventually_gt_atTop 0)] with r r1 r2 _
  have l1 : Real.log r ≠ 0 := abs_pos.1 r1
  have l2 : Real.log (r / a) ≠ 0 := abs_pos.1 r2
  have hr : r ≠ 0 := fun h => l1 (by rw [h, Real.log_zero])
  have e : 1 - Real.log a / Real.log r = Real.log (r / a) / Real.log r := by
    rw [Real.log_div hr ha.ne', sub_div, div_self l1]
  rw [e, div_mul_div_cancel₀ l2]

theorem winding_dil (p : PairParameters) {a : ℝ} (ha : 0 < a) {A : Curve} (hA : A ∈ properCurves)
    {j0 j1 : ℝ} (h : A.windingEnds p j0 j1) : (dilC a A).windingEnds p j0 j1 := by
  obtain ⟨θ, hθ, t0, t1⟩ := h
  obtain ⟨k⟩ := exists_clock ha.ne' A
  obtain ⟨θ', hθ', e⟩ := k.lift ha hA hθ
  have d0 : Tendsto (fun r : ℝ => r / a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const a).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [id_eq, zero_div] using this
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr ha
  have d1 : Tendsto (fun r : ℝ => r / a) atTop atTop := tendsto_id.atTop_div_const ha
  have g0 : Tendsto (fun r => |Real.log r|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have g1 : Tendsto (fun r => |Real.log r|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp Real.tendsto_log_atTop
  refine ⟨θ', hθ', ?_, ?_⟩
  · refine (rate_shift ha t0 d0 g0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr' : 0 < r / a := div_pos hr ha
    obtain ⟨-, hm⟩ := first_mem hA hr'
    set x : I := ⟨_, Ioo_subset_Icc_self hm⟩ with hx
    have c := k.first ha hA hr' x rfl
    rw [mul_div_cancel₀ r ha.ne'] at c
    rw [c, e x hm]
  · refine (rate_shift ha t1 d1 g1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr' : 0 < r / a := div_pos hr ha
    obtain ⟨-, hm⟩ := last_mem hA hr'
    set x : I := ⟨_, Ioo_subset_Icc_self hm⟩ with hx
    have c := k.last ha hA hr' x rfl
    rw [mul_div_cancel₀ r ha.ne'] at c
    rw [c, e x hm]

/-! ### The conditional laws -/

theorem setLInt_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : β → ℝ≥0∞) (e : α ≃ᵐ β) (s : Set β) :
    ∫⁻ y in s, f y ∂(μ.map e) = ∫⁻ x in e ⁻¹' s, f (e x) ∂μ := by
  rw [e.restrict_map, lintegral_map_equiv]

theorem conditional_dil {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ X)
    (f : Y ≃ᵐ Y) (ed : (X × Y) ≃ᵐ (X × Y)) (hed : ∀ x, ed x = (e x.1, f x.2))
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {R : X → Measure Y → Prop}
    (hR : ∀ x (M : Measure Y), IsProbabilityMeasure M → R x M → R (e x) (M.map f))
    (h : Conditional P Prod.fst Prod.snd R) : Conditional (P.map ed) Prod.fst Prod.snd R := by
  obtain ⟨K, ⟨-, -, hK, hp, hj⟩, hr⟩ := h
  set K' : X → Measure Y := fun y => (K (e.symm y)).map f with hK'
  have hmap : (P.map ed).map Prod.fst = (P.map Prod.fst).map e := by
    rw [Measure.map_map measurable_fst ed.measurable, Measure.map_map e.measurable measurable_fst]
    exact congrArg (fun g => P.map g) (funext fun x => by
      show (ed x).1 = e x.1
      rw [hed])
  have hKe : ∀ x, K' (e x) = (K x).map f := fun x => by
    simp only [hK', e.symm_apply_apply]
  refine ⟨K', ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, ?_, ?_, ?_⟩, ?_⟩
  · rw [hmap]
    refine (Measure.measurable_map f f.measurable).comp_aemeasurable ?_
    refine e.measurableEmbedding.aemeasurable_map_iff.2 ?_
    exact hK.congr (ae_of_all _ fun x => by simp)
  · rw [hmap, e.measurableEmbedding.ae_map_iff]
    filter_upwards [hp] with x hx
    rw [hKe]
    exact (Measure.isProbabilityMeasure_map_iff f.measurable.aemeasurable).2 hx
  · intro A B hA hB
    have h1 := hj (e ⁻¹' A) (f ⁻¹' B) (e.measurable hA) (f.measurable hB)
    have s1 : ed ⁻¹' {ω : X × Y | ω.1 ∈ A ∧ ω.2 ∈ B}
        = {ω : X × Y | ω.1 ∈ e ⁻¹' A ∧ ω.2 ∈ f ⁻¹' B} := by
      ext ω
      show (ed ω).1 ∈ A ∧ (ed ω).2 ∈ B ↔ _
      rw [hed]
      rfl
    have s2 : ed ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' (e ⁻¹' A) := by
      ext ω
      show (ed ω).1 ∈ A ↔ _
      rw [hed]
      rfl
    rw [ed.map_apply, s1, h1, setLInt_equiv _ _ ed, s2]
    refine lintegral_congr fun ω => ?_
    rw [hed, hKe, f.map_apply]
  · rw [hmap, e.measurableEmbedding.ae_map_iff]
    filter_upwards [hr, hp] with x hx hx'
    rw [hKe]
    exact hR x _ hx' hx

theorem swap_good {p : PairParameters} (hp : p.good) : p.swap.good := by
  obtain ⟨hq, hd⟩ := hp
  refine ⟨hq, ?_, ?_⟩
  · show 0 < p.r - p.d
    linarith [hd.2]
  · show p.r - p.d < p.r
    linarith [hd.1]

theorem dil_holds : Dil := by
  intro p hp j P h a ha
  obtain ⟨⟨hP, hpr, hc1, hc2⟩, hw⟩ := h
  set e := dilE a ha with he
  set ed : DirectedPair ≃ᵐ DirectedPair := e.prodCongr e with hed
  have edx : ∀ x : DirectedPair, ed x = dil a x := fun x => rfl
  have em : P.map (dil a) = P.map ed := rfl
  rw [em]
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff ed.measurable.aemeasurable).2 hP, ?_, ?_, ?_⟩, ?_⟩
  · rw [ed.measurableEmbedding.ae_map_iff]
    filter_upwards [hpr] with x hx
    exact ⟨proper_dil ha hx.1, proper_dil ha hx.2⟩
  · exact conditional_dil e e ed (fun x => rfl) P
      (fun x M hM h => pair_dil p hp ha x M h) hc1
  · have := hP
    have es : (P.map ed).map Prod.swap = (P.map Prod.swap).map ed := by
      rw [Measure.map_map measurable_swap ed.measurable,
        Measure.map_map ed.measurable measurable_swap]
      rfl
    have sw : ∀ (Q : Measure DirectedPair) (R : Curve → Measure Curve → Prop),
        Conditional Q Prod.snd Prod.fst R ↔
          Conditional (Q.map Prod.swap) Prod.fst Prod.snd R := by
      intro Q R
      have m1 : (Q.map Prod.swap).map Prod.fst = Q.map Prod.snd := by
        rw [Measure.map_map measurable_fst measurable_swap]
        rfl
      have key : ∀ (K : Curve → Measure Curve),
          Given Q Prod.snd Prod.fst K ↔ Given (Q.map Prod.swap) Prod.fst Prod.snd K := by
        intro K
        have j1 : ∀ A B : Set Curve, MeasurableSet A → MeasurableSet B →
            (Q.map Prod.swap) {ω : DirectedPair | ω.1 ∈ A ∧ ω.2 ∈ B}
              = Q {ω : DirectedPair | ω.2 ∈ A ∧ ω.1 ∈ B} := by
          intro A B _ _
          exact (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).map_apply _
        have j2 : ∀ A B : Set Curve, ∫⁻ ω in Prod.fst ⁻¹' A, K ω.1 B ∂(Q.map Prod.swap)
              = ∫⁻ ω in Prod.snd ⁻¹' A, K ω.2 B ∂Q := by
          intro A B
          exact setLInt_equiv _ (fun ω : DirectedPair => K ω.1 B)
            (MeasurableEquiv.prodComm (α := Curve) (β := Curve)) _
        unfold Given
        rw [m1]
        refine ⟨fun h => ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, h.2.2.1,
          h.2.2.2.1, fun A B hA hB => ?_⟩, fun h => ⟨measurable_snd.aemeasurable,
          measurable_fst.aemeasurable, h.2.2.1, h.2.2.2.1, fun A B hA hB => ?_⟩⟩
        · rw [j1 A B hA hB, j2 A B]
          exact h.2.2.2.2 A B hA hB
        · rw [← j1 A B hA hB, ← j2 A B]
          exact h.2.2.2.2 A B hA hB
      unfold Conditional
      rw [m1]
      exact exists_congr fun K => and_congr_left' (key K)
    rw [sw, es]
    have : IsProbabilityMeasure (P.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hP
    exact conditional_dil e e ed (fun x => rfl) _
      (fun x M hM h => pair_dil p.swap (swap_good hp) ha x M h) ((sw P _).1 hc2)
  · rw [ed.measurableEmbedding.ae_map_iff]
    filter_upwards [hw, hpr] with x hx hx'
    exact ⟨winding_dil p ha hx'.1 hx.1, winding_dil p ha hx'.2 hx.2⟩

end IGBlueprint.Lib.N77_0
