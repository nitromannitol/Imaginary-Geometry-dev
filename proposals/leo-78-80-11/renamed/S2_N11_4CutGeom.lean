import IGBlueprint.Lib.S2_N11_4TwoGates
import IGBlueprint.Lib.N12_1FinJ
import IGBlueprint.Lib.N13_1FinEnds
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.N15_8FinGlue
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Lift

/-!
11.4, the cuts of a chord at the two gates of its labels.

A simple chord from `0` to `∞` which fits a label at both ends is cut into
three arcs: up to its last visit of the bottom gate, from there to its first
visit of the top gate, and the rest.  The first visit of the line `w` of the
bottom box falls strictly inside the middle arc.  Joining the three arcs
gives the chord back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4Cut

open IGBlueprint IGBlueprint.Lib.N11_4Gate

/-! ### Cuts of a simple curve at a closed set -/

theorem ft_spec {c : Curve} {Z : Set Sph} (hZ : IsClosed Z) (h : ∃ t ∈ I, c.run t ∈ Z) :
    c.firstTime Z ∈ I ∧ c.run (c.firstTime Z) ∈ Z ∧ ∀ t ∈ I, t < c.firstTime Z → c.run t ∉ Z := by
  set T : Set ℝ := {t ∈ I | c.run t ∈ Z} with hT
  have hTc : IsClosed T := by
    show IsClosed (I ∩ c.run ⁻¹' Z)
    exact isClosed_Icc.inter (hZ.preimage (N17_2Window.continuous_run c))
  have hne : T.Nonempty := by
    obtain ⟨t, ht, h⟩ := h
    exact ⟨t, ht, h⟩
  have hbd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hm : sInf T ∈ T := hTc.csInf_mem hne hbd
  have e : c.firstTime Z = sInf T := by
    show sInf (insert 1 T) = sInf T
    rw [csInf_insert hbd hne]
    exact min_eq_right hm.1.2
  rw [e]
  exact ⟨hm.1, hm.2, fun t ht htm htZ => not_le.2 htm (csInf_le hbd ⟨ht, htZ⟩)⟩

/-- The last visit of a closed set, read from the reversed curve. -/
theorem cut_last {y : Curve} (hy : y.Simple) {Z : Set Sph} (hZ : IsClosed Z)
    (hm : ∃ t ∈ I, y.run t ∈ Z) (h0 : y.run 0 ∉ Z) (h1 : y.run 1 ∉ Z) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ y.run a ∈ Z ∧ (∀ t ∈ I, a < t → y.run t ∉ Z) ∧
      (y.rev.after (y.rev.through Z)).rev = y.part 0 a ∧
      (y.rev.through Z).rev = y.part a 1 := by
  obtain ⟨e, he⟩ := N12_1Fin.rev_iso hy
  have hrun : ∀ t : I, y.rev.run (e t) = y.run (unitInterval.symm t) := fun t => by
    rw [N1_2.run_eq_rep, N1_2.run_eq_rep]; exact he t
  have hback : ∀ u : I, y.rev.run u = y.run (unitInterval.symm (e.symm u)) := fun u => by
    have := hrun (e.symm u)
    rwa [e.apply_symm_apply] at this
  have hr : y.rev.Simple := N14_1.simple_rev hy
  set u := y.rev.firstTime Z with hu
  have hmr : ∃ t ∈ I, y.rev.run t ∈ Z := by
    obtain ⟨t, ht, htZ⟩ := hm
    refine ⟨e (unitInterval.symm ⟨t, ht⟩), Subtype.coe_prop _, ?_⟩
    rw [hrun, unitInterval.symm_symm]
    exact htZ
  have hspec := ft_spec hZ hmr
  have huI : u ∈ I := hspec.1
  have huZ : y.rev.run u ∈ Z := hspec.2.1
  set a : I := unitInterval.symm (e.symm ⟨u, huI⟩) with ha
  have haZ : y.run a ∈ Z := by rw [ha, ← hback ⟨u, huI⟩]; exact huZ
  have ha0 : (0 : ℝ) < a := lt_of_le_of_ne a.2.1 fun h => h0 (by rw [h]; exact haZ)
  have ha1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 fun h => h1 (by rw [← h]; exact haZ)
  have hea : e (unitInterval.symm a) = ⟨u, huI⟩ := by
    rw [ha, unitInterval.symm_symm, e.apply_symm_apply]
  have hlast : ∀ t ∈ I, (a : ℝ) < t → y.run t ∉ Z := by
    intro t ht hat htZ
    have h2 : unitInterval.symm ⟨t, ht⟩ < unitInterval.symm a :=
      unitInterval.strictAnti_symm (show a < (⟨t, ht⟩ : I) from hat)
    have h3 := e.strictMono h2
    rw [hea] at h3
    exact hspec.2.2 _ (Subtype.coe_prop (e (unitInterval.symm ⟨t, ht⟩))) h3
      (by rw [hrun, unitInterval.symm_symm]; exact htZ)
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne huI.1 fun h => h1 ?_
    have : y.rev.run 0 = y.run 1 := by
      have := N1_1J.part_start y 1 0
      exact this
    rw [← this, h]; exact huZ
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne huI.2 fun h => h0 ?_
    have : y.rev.run 1 = y.run 0 := by
      have := N1_1J.part_finish y 1 0
      exact this
    rw [← this, ← h]; exact huZ
  have himg1 : y.rev.run '' Icc u 1 = y.run '' Icc 0 (a : ℝ) := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ I := ⟨huI.1.trans hs.1, hs.2⟩
      refine ⟨(unitInterval.symm (e.symm ⟨s, hsI⟩) : I), ⟨Subtype.coe_prop (unitInterval.symm _) |>.1, ?_⟩,
        (hback ⟨s, hsI⟩).symm⟩
      have h2 : e.symm ⟨u, huI⟩ ≤ e.symm ⟨s, hsI⟩ := e.symm.monotone (show (⟨u, huI⟩ : I) ≤ ⟨s, hsI⟩ from hs.1)
      exact_mod_cast (unitInterval.strictAnti_symm.antitone h2)
    · rintro ⟨t, ht, rfl⟩
      have htI : t ∈ I := ⟨ht.1, ht.2.trans a.2.2⟩
      refine ⟨(e (unitInterval.symm ⟨t, htI⟩) : I), ⟨?_, (Subtype.coe_prop (e _)).2⟩, ?_⟩
      · have h2 : unitInterval.symm a ≤ unitInterval.symm ⟨t, htI⟩ :=
          unitInterval.strictAnti_symm.antitone (show (⟨t, htI⟩ : I) ≤ a from ht.2)
        have h3 := e.monotone h2
        rw [hea] at h3
        exact h3
      · rw [hrun, unitInterval.symm_symm]
  have himg2 : y.rev.run '' Icc 0 u = y.run '' Icc (a : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans huI.2⟩
      refine ⟨(unitInterval.symm (e.symm ⟨s, hsI⟩) : I), ⟨?_, (Subtype.coe_prop (unitInterval.symm _)).2⟩,
        (hback ⟨s, hsI⟩).symm⟩
      have h2 : e.symm ⟨s, hsI⟩ ≤ e.symm ⟨u, huI⟩ := e.symm.monotone (show (⟨s, hsI⟩ : I) ≤ ⟨u, huI⟩ from hs.2)
      exact_mod_cast (unitInterval.strictAnti_symm.antitone h2)
    · rintro ⟨t, ht, rfl⟩
      have htI : t ∈ I := ⟨a.2.1.trans ht.1, ht.2⟩
      refine ⟨(e (unitInterval.symm ⟨t, htI⟩) : I), ⟨(Subtype.coe_prop (e _)).1, ?_⟩, ?_⟩
      · have h2 : unitInterval.symm ⟨t, htI⟩ ≤ unitInterval.symm a :=
          unitInterval.strictAnti_symm.antitone (show a ≤ (⟨t, htI⟩ : I) from ht.1)
        have h3 := e.monotone h2
        rw [hea] at h3
        exact h3
      · rw [hrun, unitInterval.symm_symm]
  have hafter : y.rev.after (y.rev.through Z) = y.rev.part u 1 := by
    rw [N14_1.after_through_simple hr]
  have hthr : y.rev.through Z = y.rev.part 0 u := rfl
  refine ⟨a, ha0, ha1, haZ, hlast, ?_, ?_⟩
  · rw [hafter, N13_1Fin.part_flip]
    refine eq_of_trace ?_ (N4_5B.simple_part hy le_rfl ha0 ha1.le) ?_ ?_
    · rw [← N13_1Fin.part_flip]
      exact N14_1.simple_rev (N4_5B.simple_part hr huI.1 hu1 le_rfl)
    · rw [N1_1J.part_start, N1_1J.part_start]
      exact (N1_1J.part_finish y 1 0 : y.rev.run 1 = y.run 0)
    · rw [← N13_1Fin.part_flip, N14_1.trace_rev_eq, N15_1.trace_part _ huI.1 huI.2 le_rfl,
        N15_1.trace_part _ le_rfl a.2.1 a.2.2, himg1]
  · rw [hthr, N13_1Fin.part_flip]
    refine eq_of_trace ?_ (N4_5B.simple_part hy a.2.1 ha1 le_rfl) ?_ ?_
    · rw [← N13_1Fin.part_flip]
      exact N14_1.simple_rev (N4_5B.simple_part hr le_rfl hu0 huI.2)
    · rw [N1_1J.part_start, N1_1J.part_start, hback ⟨u, huI⟩]
    · rw [← N13_1Fin.part_flip, N14_1.trace_rev_eq, N15_1.trace_part _ le_rfl huI.1 huI.2,
        N15_1.trace_part _ a.2.1 a.2.2 le_rfl, himg2]

/-! ### The three times of a passing curve -/

theorem isCompact_frame : IsCompact EndBox.frame := by
  have e : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
    ext z
    simp only [EndBox.frame, Complex.mem_reProdIm, mem_ofPred_eq, mem_Icc, abs_le]
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem isCompact_line {B : EndBox} (hB : B.valid) (x : ℝ) : IsCompact (B.line x) := by
  refine (isCompact_frame.inter_right (isClosed_eq Complex.continuous_re continuous_const)
    ).image_of_continuousOn (hB.1.mono inter_subset_left)

theorem line_subset_area (B : EndBox) (x : ℝ) : B.line x ⊆ B.area :=
  image_mono fun _ h => h.1

theorem v_disjoint_w {B : EndBox} (hB : B.valid) {p : Sph} (hv : p ∈ B.v) (hw : p ∈ B.w) : False := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, e⟩ := hw
  have h := hB.2.1 hy.1 hx.1 e
  have h1 := hy.2
  rw [h, hx.2] at h1
  norm_num at h1

/-- A simple curve which passes a box: the last visit `a` of `v` comes before
the first visit `τ` of `w`, and the arcs of the box are the cuts there. -/
theorem passes_times {B : EndBox} (hB : B.valid) {z : Curve} (hz : z.Simple) (hp : B.passes z)
    (h0 : z.run 0 ∉ B.v ∧ z.run 0 ∉ B.w) (h1 : z.run 1 ∉ B.v ∧ z.run 1 ∉ B.w) :
    ∃ a τ : ℝ, 0 < a ∧ a < τ ∧ τ < 1 ∧ z.run a ∈ B.v ∧ z.run τ ∈ B.w ∧
      (∀ t ∈ I, a < t → z.run t ∉ B.v) ∧ τ = z.firstTime B.w ∧
      (B.toV z).trace = z.run '' Icc 0 a ∧ (B.crossing z).trace = z.run '' Icc a τ := by
  obtain ⟨-, hac, -, hdis⟩ := hp
  set τ := z.firstTime B.w with hτ
  set W := B.toW z with hW
  have hWp : W = z.part 0 τ := rfl
  have hτI : τ ∈ I := ⟨N2_9.firstTime_nonneg z B.w, N2_9.firstTime_le_one z B.w⟩
  have hfin : (B.crossing z).finish = z.run τ := by
    show ((W.rev.through B.v).rev).finish = z.run τ
    have e1 : ((W.rev.through B.v).rev).finish = (W.rev.through B.v).start :=
      N1_1J.part_finish _ 1 0
    have e2 : (W.rev.through B.v).start = W.rev.run 0 := N1_1J.part_start _ 0 _
    have e3 : W.rev.run 0 = W.run 1 := N1_1J.part_start W 1 0
    have e4 : W.run 1 = z.run τ := N1_1J.part_finish z 0 τ
    rw [e1, e2, e3, e4]
  have hτw : z.run τ ∈ B.w := hfin ▸ hac.2.2.1
  have hτ0 : 0 < τ := lt_of_le_of_ne hτI.1 fun h => h0.2 (by rw [h]; exact hτw)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτI.2 fun h => h1.2 (by rw [← h]; exact hτw)
  have hWs : W.Simple := N4_5B.simple_part hz le_rfl hτ0 hτI.2
  have hWr : ∀ u ∈ I, W.run u = z.run (τ * u) := fun u hu => N17_1Fin.part_run z hτI hu
  have hstart : (B.crossing z).start ∈ B.v := hac.2.1
  have hmeet : ∃ t ∈ I, W.run t ∈ B.v := by
    have e1 : (B.crossing z).start = (W.rev.through B.v).finish := by
      show ((W.rev.through B.v).rev).start = (W.rev.through B.v).finish
      exact N1_1J.part_start _ 1 0
    have e2 : (W.rev.through B.v).finish = W.rev.run (W.rev.firstTime B.v) :=
      N1_1J.part_finish _ 0 _
    have hm : W.rev.run (W.rev.firstTime B.v) ∈ W.rev.trace :=
      ⟨_, ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩, rfl⟩
    rw [N14_1.trace_rev_eq] at hm
    obtain ⟨t, ht, e3⟩ := hm
    exact ⟨t, ht, by rw [e3, ← e2, ← e1]; exact hstart⟩
  have hW0 : W.run 0 ∉ B.v := by
    rw [hWr 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact h0.1
  have hW1 : W.run 1 ∉ B.v := by
    rw [hWr 1 ⟨zero_le_one, le_rfl⟩, mul_one]
    exact fun h => v_disjoint_w hB h hτw
  obtain ⟨u, hu0, hu1, huv, hlast, hin, hout⟩ :=
    cut_last hWs (isCompact_line hB 0).isClosed hmeet hW0 hW1
  have hcr : B.crossing z = W.part u 1 := hout
  have htoV : B.toV z = W.part 0 u := by
    show (W.rev.after ((W.rev.through B.v).rev).rev).rev = W.part 0 u
    rw [N14_1.rev_rev_curve]
    exact hin
  have himg : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → W.run '' Icc p q = z.run '' Icc (τ * p) (τ * q) := by
    intro p q hp0 hpq hq1
    rw [← image_mul_left_Icc hτ0.le hpq, image_image]
    exact image_congr fun x hx => hWr x ⟨hp0.trans hx.1, hx.2.trans hq1⟩
  have huI : u ∈ I := ⟨hu0.le, hu1.le⟩
  refine ⟨τ * u, τ, mul_pos hτ0 hu0, ?_, hτ1, ?_, hτw, ?_, hτ, ?_, ?_⟩
  · calc τ * u < τ * 1 := mul_lt_mul_of_pos_left hu1 hτ0
      _ = τ := mul_one τ
  · rw [← hWr u huI]; exact huv
  · intro t ht hat htv
    rcases le_or_gt t τ with htτ | htτ
    · have hsI : t / τ ∈ I := ⟨div_nonneg ht.1 hτ0.le, (div_le_one hτ0).2 htτ⟩
      have hus : u < t / τ := (lt_div_iff₀ hτ0).2 (by rwa [mul_comm])
      refine hlast _ hsI hus ?_
      rw [hWr _ hsI, mul_div_cancel₀ _ hτ0.ne']
      exact htv
    · have e1 : B.fromW z = z.part τ 1 := N14_1.after_through_simple hz B.w
      have hm : z.run t ∈ (B.fromW z).trace := by
        rw [e1, N15_1.trace_part z hτI.1 hτI.2 le_rfl]
        exact ⟨t, ⟨htτ.le, ht.2⟩, rfl⟩
      exact disjoint_left.1 hdis hm htv
  · rw [htoV, N15_1.trace_part W le_rfl hu0.le hu1.le, himg 0 u le_rfl hu0.le hu1.le, mul_zero]
  · rw [hcr, N15_1.trace_part W hu0.le hu1.le le_rfl, himg u 1 hu0.le hu1.le le_rfl, mul_one]

/-! ### Dilations, levels, and reparametrization -/

theorem dil_dil (a b : ℝ) (p : Sph) : dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show dilation a (dilation b (pt z)) = dilation (a * b) (pt z)
    rw [N6_5.dilation_pt, N6_5.dilation_pt, N6_5.dilation_pt]
    congr 1; push_cast; ring

theorem dil_one (p : Sph) : dilation 1 p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show dilation 1 (pt z) = pt z
    rw [N6_5.dilation_pt]; simp

theorem dil_exp (s : ℝ) (p : Sph) :
    dilation (Real.exp s) (dilation (Real.exp (-s)) p) = p := by
  rw [dil_dil, ← Real.exp_add, add_neg_cancel, Real.exp_zero, dil_one]

theorem dil_exp' (s : ℝ) (p : Sph) :
    dilation (Real.exp (-s)) (dilation (Real.exp s) p) = p := by
  rw [dil_dil, ← Real.exp_add, neg_add_cancel, Real.exp_zero, dil_one]

theorem mem_dil_image {s : ℝ} {S : Set Sph} {p : Sph} :
    p ∈ dilation (Real.exp (-s)) '' S ↔ dilation (Real.exp s) p ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [dil_exp]
  · intro h
    exact ⟨_, h, dil_exp' s p⟩

theorem level_dil {s ρ : ℝ} {p : Sph} (h : dilation (Real.exp s) p ∈ band 0 ρ) :
    p ≠ pole ∧ p ≠ pt 0 ∧ -ρ - s ≤ level p ∧ level p ≤ ρ - s := by
  have hpole : p ≠ pole := by
    rintro rfl
    exact h.1 (Or.inl rfl)
  have h00 : p ≠ pt 0 := by
    rintro rfl
    refine h.2 (Or.inl ?_)
    rw [N6_5.dilation_pt, mul_zero]
  have hv : value p ≠ 0 := by
    intro hv
    have := N11_1FinGeo.pt_value hpole
    rw [hv] at this
    exact h00 this.symm
  have hq1 : dilation (Real.exp s) p ≠ pole := by
    intro e
    refine hpole ?_
    have := dil_exp' s p
    rw [e] at this
    exact this.symm
  have hq0 : dilation (Real.exp s) p ≠ pt 0 := by
    intro e
    refine h00 ?_
    have := dil_exp' s p
    rw [e, N6_5.dilation_pt, mul_zero] at this
    exact this.symm
  have hl : level (dilation (Real.exp s) p) = s + level p := by
    unfold level
    rw [N24_5Scale.value_dilation, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
      Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 hv), Real.log_exp]
  have h1 := h.1
  have h2 := h.2
  unfold high at h1
  unfold low at h2
  push Not at h1 h2
  have h3 := h1.2 hq0
  have h4 := h2.2 hq1
  rw [hl] at h3 h4
  exact ⟨hpole, h00, by linarith, by linarith⟩

theorem low_dil {s h : ℝ} {p : Sph} (hl : low h (dilation (Real.exp s) p)) : low (h - s) p := by
  rcases hl with e | ⟨hne, hlt⟩
  · left
    have := dil_exp' s p
    rw [e, N6_5.dilation_pt, mul_zero] at this
    exact this.symm
  · by_cases h00 : p = pt 0
    · exact Or.inl h00
    have hpole : p ≠ pole := fun e => hne (by rw [e]; rfl)
    have hv : value p ≠ 0 := by
      intro hv
      have := N11_1FinGeo.pt_value hpole
      rw [hv] at this
      exact h00 this.symm
    have hl : level (dilation (Real.exp s) p) = s + level p := by
      unfold level
      rw [N24_5Scale.value_dilation, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
        Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 hv), Real.log_exp]
    rw [hl] at hlt
    exact Or.inr ⟨hpole, by linarith⟩

/-- The canonical parametrization of the image of a simple curve. -/
theorem map_iso {c : Curve} (hc : c.Simple) {r : ℝ} (hr : 0 < r) :
    ∃ G : I ≃o I, ∀ t : I, (c.map (dilation r)).run (G t) = dilation r (c.run t) := by
  have hcont := (N17_2Rev.continuous_dilation hr).continuousOn (s := univ)
  set p := N17_2Chart.comp (dilation r) c.rep hcont fun u => mem_univ _ with hp
  set q := (c.map (dilation r)).rep with hq
  have e : Curve.ofRaw p = Curve.ofRaw q := by
    rw [hq, N1_2.ofRaw_rep (N4_3Rep.hasRep _)]
    exact (N17_2Chart.map_eq isCompact_univ (subset_univ _) hcont).symm
  have inj : ∀ x : RawCurve, (Function.Injective x) → ∀ a b : I, a < b → ∃ u ∈ Icc a b, x u ≠ x a :=
    fun x hx a b hab => ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (hx h)⟩
  have hsimp : ∀ d : Curve, d.Simple → Function.Injective d.rep := by
    intro d hd u v h
    have := hd u.2 v.2 (by rw [N1_2.run_eq_rep, N1_2.run_eq_rep]; exact h)
    exact Subtype.ext this
  have hpi : Function.Injective p := fun u v h =>
    hsimp c hc (N6_5.dilation_inj hr.ne' h)
  have hqi : Function.Injective q := hsimp _ (N6_5.simple_map_dilation hc hr)
  obtain ⟨G, hG⟩ := N28_4Fin.iso_of_ofRaw (inj p hpi) (inj q hqi) e
  refine ⟨G, fun t => ?_⟩
  rw [N1_2.run_eq_rep, N1_2.run_eq_rep]
  exact hG t

/-! ### The cuts at the two gates -/

/-- The first visit of the line `w` of the box at end `e`, in the actual
coordinates. -/
def gateW (A : ArcLabel) (e : End) (d : ℝ) : Set Sph :=
  dilation (Real.exp (e.sign * d)) '' A.B.w

theorem isClosed_dil {S : Set Sph} (hS : IsCompact S) (s : ℝ) :
    IsClosed (dilation (Real.exp s) '' S) :=
  (hS.image (N17_2Rev.continuous_dilation (Real.exp_pos s))).isClosed

theorem cut_geom {A0 A1 : ArcLabel} {h0 h1 L n0 n1 : ℝ} {m0 m1 : Bool} (hL : 0 < L)
    (hh0 : 2 * L ≤ h0) (hh1 : 2 * L ≤ h1)
    (v0 : A0.valid .bottom L n0 m0) (v1 : A1.valid .top L n1 m1)
    {c : Curve} (hc : halfChord c) (hs : c.Simple)
    (u0 : A0.uses .bottom false (zoomEnd .bottom h0 c))
    (u1 : A1.uses .top false (zoomEnd .top h1 c))
    {g : PairOfCuts} (g0 : g .bottom = A0.gate .bottom h0) (g1 : g .top = A1.gate .top h1) :
    ∃ a τ b : ℝ, 0 < a ∧ a < τ ∧ τ < b ∧ b < 1 ∧
      τ = c.firstTime (gateW A0 .bottom h0) ∧ b = c.firstTime (A1.gate .top h1) ∧
      c.cutTo .bottom (g .bottom) = c.part 0 a ∧
      c.cutTo .top (g .top) = (c.part b 1).rev ∧
      c.betweenCuts g = c.part a b := by
  obtain ⟨hB0, harea0, -, -, -, hmar0, -⟩ := v0
  obtain ⟨hB1, harea1, -⟩ := v1
  have hsgn0 : End.sign .bottom * h0 = -h0 := by simp [End.sign]
  have hsgn1 : End.sign .top * h1 = h1 := by simp [End.sign]
  -- the zoomed curves
  set z := zoomEnd .bottom h0 c with hzdef
  have hz : z = c.map (dilation (Real.exp h0)) := by
    show c.map (dilation (Real.exp (-(End.sign .bottom * h0)))) = _
    rw [hsgn0, neg_neg]
  set z1 := zoomEnd .top h1 c with hz1def
  have hz1 : z1 = c.map (dilation (Real.exp (-h1))) := by
    show c.map (dilation (Real.exp (-(End.sign .top * h1)))) = _
    rw [hsgn1]
  have hzs : z.Simple := hz ▸ N6_5.simple_map_dilation hs (Real.exp_pos _)
  have hzh : halfChord z := hz ▸ N6_5.halfChord_map_dilation hc (Real.exp_pos _)
  have hz1s : z1.Simple := hz1 ▸ N6_5.simple_map_dilation hs (Real.exp_pos _)
  have hz1h : halfChord z1 := hz1 ▸ N6_5.halfChord_map_dilation hc (Real.exp_pos _)
  -- the ends of a chord miss the box
  have hend : ∀ (B : EndBox), B.area ⊆ band 0 (L / 2) → ∀ x : ℝ,
      pt 0 ∉ B.line x ∧ pole ∉ B.line x := by
    intro B hB x
    constructor
    · intro h
      have := hB (line_subset_area B x h)
      exact this.2 (Or.inl rfl)
    · intro h
      have := hB (line_subset_area B x h)
      exact this.1 (Or.inl rfl)
  have p0 : A0.B.passes z := u0.1
  have p1 : A1.B.passes z1.rev := u1.1
  have hz0 : z.run 0 = pt 0 := hzh.1
  have hz9 : z.run 1 = pole := hzh.2.1
  obtain ⟨az, τz, haz0, hazτ, hτz1, hazv, hτw, hlastz, hτfirst, htoV, hcross⟩ :=
    passes_times hB0 hzs p0
      (by rw [hz0]; exact ⟨(hend _ harea0 0).1, (hend _ harea0 2).1⟩)
      (by rw [hz9]; exact ⟨(hend _ harea0 0).2, (hend _ harea0 2).2⟩)
  have hr0 : z1.rev.run 0 = pole := by
    have e : z1.rev.run 0 = z1.run 1 := N1_1J.part_start z1 1 0
    rw [e]; exact hz1h.2.1
  have hr9 : z1.rev.run 1 = pt 0 := by
    have e : z1.rev.run 1 = z1.run 0 := N1_1J.part_finish z1 1 0
    rw [e]; exact hz1h.1
  obtain ⟨a1, τ1, h10, h1τ, h11, ha1v, -⟩ :=
    passes_times hB1 (N14_1.simple_rev hz1s) p1
      (by rw [hr0]; exact ⟨(hend _ harea1 0).2, (hend _ harea1 2).2⟩)
      (by rw [hr9]; exact ⟨(hend _ harea1 0).1, (hend _ harea1 2).1⟩)
  obtain ⟨G, hG⟩ := map_iso hs (Real.exp_pos h0)
  rw [← hz] at hG
  have haI : az ∈ I := ⟨haz0.le, (hazτ.trans hτz1).le⟩
  have hτI : τz ∈ I := ⟨(haz0.trans hazτ).le, hτz1.le⟩
  set a : I := G.symm ⟨az, haI⟩ with ha
  set τ : I := G.symm ⟨τz, hτI⟩ with hτ
  have hGa : G a = ⟨az, haI⟩ := G.apply_symm_apply _
  have hGτ : G τ = ⟨τz, hτI⟩ := G.apply_symm_apply _
  have haτ : (a : ℝ) < τ := by
    have : a < τ := G.symm.strictMono (show (⟨az, haI⟩ : I) < ⟨τz, hτI⟩ from hazτ)
    exact this
  -- everything up to the first visit of `w` is far below
  have htr := (hmar0 z hzh hzs u0).1
  have hac := p0.2.1
  have hlow : ∀ s : I, (s : ℝ) ≤ τ → low (L - h0) (c.run s) := by
    intro s hsτ
    apply low_dil
    rw [← hG s]
    rcases le_total (s : ℝ) a with h | h
    · have hGs : (G s : ℝ) ≤ az := by
        have := G.monotone (show s ≤ a from h)
        rw [hGa] at this
        exact this
      have hm : z.run (G s) ∈ (A0.B.toV (End.outward .bottom z)).trace := by
        show z.run (G s) ∈ (A0.B.toV z).trace
        rw [htoV]
        exact ⟨_, ⟨(G s).2.1, hGs⟩, rfl⟩
      have := htr hm
      change low (- -L) (z.run (G s)) at this
      rwa [neg_neg] at this
    · have h1' : az ≤ (G s : ℝ) := by
        have := G.monotone (show a ≤ s from h)
        rw [hGa] at this
        exact this
      have h2' : (G s : ℝ) ≤ τz := by
        have := G.monotone (show s ≤ τ from hsτ)
        rw [hGτ] at this
        exact this
      have hm : z.run (G s) ∈ (A0.B.crossing z).trace := by
        rw [hcross]
        exact ⟨_, ⟨h1', h2'⟩, rfl⟩
      have hb : z.run (G s) ∈ band 0 (L / 2) :=
        harea0 (image_mono (fun w hw => hw.1.1) (hac.2.2.2.1 hm))
      have h3 := hb.1
      have h4 := hb.2
      unfold high at h3
      unfold low at h4 ⊢
      push Not at h3 h4
      have h5 : level (z.run (G s)) ≤ 0 + L / 2 := by
        refine h3.2 fun e => ?_
        exact h4.1 e
      exact Or.inr ⟨h3.1, by linarith⟩
  -- the top gate
  set V1 := A1.gate .top h1 with hV1
  have hV1e : V1 = dilation (Real.exp (- -h1)) '' A1.B.v := by
    rw [neg_neg]; show dilation (Real.exp (End.sign .top * h1)) '' A1.B.v = _
    rw [hsgn1]
  have hV1c : IsClosed V1 := hV1e ▸ isClosed_dil (isCompact_line hB1 0) _
  have hm1 : ∃ t ∈ I, c.run t ∈ V1 := by
    obtain ⟨G1, hG1⟩ := map_iso hs (Real.exp_pos (-h1))
    rw [← hz1] at hG1
    have hm : z1.rev.run a1 ∈ z1.rev.trace := ⟨a1, ⟨h10.le, (h1τ.trans h11).le⟩, rfl⟩
    rw [N14_1.trace_rev_eq] at hm
    obtain ⟨t, ht, e⟩ := hm
    refine ⟨(G1.symm ⟨t, ht⟩ : I), Subtype.coe_prop _, ?_⟩
    rw [hV1e, mem_dil_image, ← hG1, G1.apply_symm_apply]
    show z1.run t ∈ A1.B.v
    rw [e]; exact ha1v
  have hspec := ft_spec hV1c hm1
  set b := c.firstTime V1 with hb
  have hbI : b ∈ I := hspec.1
  have hbV : c.run b ∈ V1 := hspec.2.1
  have hτb : (τ : ℝ) < b := by
    by_contra hcon
    have h1' := hlow ⟨b, hbI⟩ (not_lt.1 hcon)
    rw [hV1e, mem_dil_image] at hbV
    obtain ⟨-, h00, h2', -⟩ := level_dil (harea1 (line_subset_area _ 0 hbV))
    rcases h1' with h | ⟨-, h⟩
    · exact h00 h
    · change level (c.run b) < L - h0 at h
      linarith
  have hc0 : c.run 0 = pt 0 := hc.1
  have hc9 : c.run 1 = pole := hc.2.1
  have hb1 : b < 1 := by
    refine lt_of_le_of_ne hbI.2 fun h => ?_
    rw [hV1e, mem_dil_image] at hbV
    exact (level_dil (harea1 (line_subset_area _ 0 hbV))).1 (by rw [h]; exact hc9)
  -- the first visit of `w`
  have hsgnW : gateW A0 .bottom h0 = dilation (Real.exp (-h0)) '' A0.B.w := by
    show dilation (Real.exp (End.sign .bottom * h0)) '' A0.B.w = _
    rw [hsgn0]
  have hgV : A0.gate .bottom h0 = dilation (Real.exp (-h0)) '' A0.B.v := by
    show dilation (Real.exp (End.sign .bottom * h0)) '' A0.B.v = _
    rw [hsgn0]
  have hτfirst' : (τ : ℝ) = c.firstTime (gateW A0 .bottom h0) := by
    have hZ : IsClosed (gateW A0 .bottom h0) := hsgnW ▸ isClosed_dil (isCompact_line hB0 2) _
    have hτZ : c.run τ ∈ gateW A0 .bottom h0 := by
      rw [hsgnW, mem_dil_image, ← hG τ, hGτ]
      exact hτw
    have hsp := ft_spec hZ ⟨(τ : ℝ), τ.2, hτZ⟩
    set f := c.firstTime (gateW A0 .bottom h0) with hf
    have h1' : f ≤ τ := not_lt.1 fun h => hsp.2.2 _ τ.2 h hτZ
    refine le_antisymm (not_lt.1 fun h => ?_) h1'
    have h2' : G ⟨f, hsp.1⟩ < G τ := G.strictMono (show (⟨f, hsp.1⟩ : I) < τ from h)
    rw [hGτ] at h2'
    have hw : z.run (G ⟨f, hsp.1⟩) ∈ A0.B.w := by
      have := hsp.2.1
      rwa [hsgnW, mem_dil_image, ← hG ⟨f, hsp.1⟩] at this
    have hspz := ft_spec (isCompact_line hB0 2).isClosed ⟨τz, hτI, hτw⟩
    exact hspz.2.2 _ (G ⟨f, hsp.1⟩).2 (lt_of_lt_of_eq (show (G ⟨f, hsp.1⟩ : ℝ) < τz from h2') hτfirst) hw
  -- the last visit of the bottom gate
  have haV : c.run a ∈ A0.gate .bottom h0 := by
    rw [hgV, mem_dil_image, ← hG a, hGa]
    exact hazv
  have halast : ∀ t ∈ I, (a : ℝ) < t → c.run t ∉ A0.gate .bottom h0 := by
    intro t ht hat htV
    rw [hgV, mem_dil_image, ← hG ⟨t, ht⟩] at htV
    have h1' : G a < G ⟨t, ht⟩ := G.strictMono (show a < (⟨t, ht⟩ : I) from hat)
    rw [hGa] at h1'
    exact hlastz _ (G ⟨t, ht⟩).2 h1' htV
  have hbot : c.cutTo .bottom (A0.gate .bottom h0) = c.part 0 a := by
    have h00 : c.run 0 ∉ A0.gate .bottom h0 := by
      rw [hgV, mem_dil_image, hc0, N6_5.dilation_pt, mul_zero]
      exact (hend _ harea0 0).1
    have h11 : c.run 1 ∉ A0.gate .bottom h0 := by
      rw [hgV, mem_dil_image, hc9]
      exact (hend _ harea0 0).2
    have hZ : IsClosed (A0.gate .bottom h0) := hgV ▸ isClosed_dil (isCompact_line hB0 0) _
    obtain ⟨a', ha0', ha1', haV', hlast', hcut, -⟩ := cut_last hs hZ ⟨_, a.2, haV⟩ h00 h11
    have : a' = a := by
      rcases lt_trichotomy a' a with h | h | h
      · exact absurd haV (hlast' _ a.2 h)
      · exact h
      · exact absurd haV' (halast _ ⟨ha0'.le, ha1'.le⟩ h)
    rw [← this]
    exact hcut
  have htop : c.cutTo .top V1 = (c.part b 1).rev := by
    show (c.rev.rev.after (c.rev.rev.through V1)).rev = _
    rw [N14_1.rev_rev_curve, N14_1.after_through_simple hs]
  have ha0 : (0 : ℝ) < a := by
    refine lt_of_le_of_ne a.2.1 fun h => ?_
    rw [← h, hgV, mem_dil_image, hc0, N6_5.dilation_pt, mul_zero] at haV
    exact (hend _ harea0 0).1 haV
  refine ⟨a, τ, b, ha0, haτ, hτb, hb1, hτfirst', hb, by rw [g0]; exact hbot,
    by rw [g1]; exact htop, ?_⟩
  have e0 : c.ends g .bottom = c.part 0 a := by
    show c.cutTo .bottom (g .bottom) = _
    rw [g0]; exact hbot
  have e1 : c.ends g .top = (c.part b 1).rev := by
    show c.cutTo .top (g .top) = _
    rw [g1]; exact htop
  have f0 : (c.part 0 a).finish = c.run a := N1_1J.part_finish c 0 a
  have f1 : ((c.part b 1).rev).finish = c.run b := by
    have e : ((c.part b 1).rev).finish = (c.part b 1).start := N1_1J.part_finish _ 1 0
    rw [e]
    exact N1_1J.part_start c b 1
  show c.between (c.ends g .bottom).finish (c.ends g .top).finish = _
  rw [e0, e1, f0, f1]
  show c.part (c.firstTime {c.run a}) (c.firstTime {c.run b}) = c.part a b
  rw [N15_8Fin.firstTime_run hs a.2, N15_8Fin.firstTime_run hs hbI]

/-! ### Joining the three arcs -/

/-- A simple curve is the join of its pieces at two interior times. -/
theorem join_cuts {c : Curve} (hs : c.Simple) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ((c.part 0 a).join (c.part a b)).join (c.part b 1) = c := by
  have hb0 : 0 < b := ha.trans hab
  have haI : a ∈ I := ⟨ha.le, (hab.trans hb).le⟩
  have hbI : b ∈ I := ⟨hb0.le, hb.le⟩
  have hne : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → c.run s ≠ c.run t := fun s hs' t ht h e => h (hs hs' ht e)
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hLc : 0 < N1_1.Lc c := by
    refine N1_1.Lc_pos_of_ne ?_
    exact hne 0 h0I 1 h1I zero_ne_one
  set y := c.part 0 b with hy
  have hys : y.Simple := N4_5B.simple_part hs le_rfl hb0 hb.le
  have hyr : ∀ u ∈ I, y.run u = c.run (b * u) := fun u hu => N17_1Fin.part_run c hbI hu
  set θ := a / b with hθ
  have hθ0 : 0 < θ := div_pos ha hb0
  have hθ1 : θ < 1 := (div_lt_one hb0).2 hab
  have hθI : θ ∈ I := ⟨hθ0.le, hθ1.le⟩
  have hbθ : b * θ = a := mul_div_cancel₀ a hb0.ne'
  have hyLc : 0 < N1_1.Lc y := by
    refine N1_1.Lc_pos_of_ne ?_
    show y.run 0 ≠ y.run 1
    rw [hyr 0 h0I, hyr 1 h1I, mul_zero, mul_one]
    exact hne 0 h0I b hbI hb0.ne
  have hyne : y.run θ ≠ y.run 1 := by
    rw [hyr θ hθI, hyr 1 h1I, hbθ, mul_one]
    exact hne a haI b hbI hab.ne
  have himg : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → y.run '' Icc p q = c.run '' Icc (b * p) (b * q) := by
    intro p q hp0 hpq hq1
    rw [← image_mul_left_Icc hb0.le hpq, image_image]
    exact image_congr fun x hx => hyr x ⟨hp0.trans hx.1, hx.2.trans hq1⟩
  have e1 : y.part 0 θ = c.part 0 a := by
    refine eq_of_trace (N4_5B.simple_part hys le_rfl hθ0 hθ1.le)
      (N4_5B.simple_part hs le_rfl ha haI.2) ?_ ?_
    · rw [N1_1J.part_start, N1_1J.part_start, hyr 0 h0I, mul_zero]
    · rw [N15_1.trace_part y le_rfl hθ0.le hθ1.le, himg 0 θ le_rfl hθ0.le hθ1.le, mul_zero, hbθ,
        N15_1.trace_part c le_rfl ha.le haI.2]
  have e2 : y.part θ 1 = c.part a b := by
    refine eq_of_trace (N4_5B.simple_part hys hθ0.le hθ1 le_rfl)
      (N4_5B.simple_part hs ha.le hab hb.le) ?_ ?_
    · rw [N1_1J.part_start, N1_1J.part_start, hyr θ hθI, hbθ]
    · rw [N15_1.trace_part y hθ0.le hθ1.le le_rfl, himg θ 1 hθ0.le hθ1.le le_rfl, hbθ, mul_one,
        N15_1.trace_part c ha.le hab.le hb.le]
  have j1 : (c.part 0 a).join (c.part a b) = y := by
    rw [← e1, ← e2]
    exact N1_1J.join_part y ⟨hθ0, hθ1⟩ hyLc hyne
  rw [j1]
  exact N1_1J.join_part c ⟨hb0, hb⟩ hLc (hne b hbI 1 h1I hb.ne)

/-- Restoring the two observed ends to the middle gives the chord back. -/
theorem restore_cuts {c : Curve} (hs : c.Simple) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {g : PairOfCuts} (h0 : c.cutTo .bottom (g .bottom) = c.part 0 a)
    (h1 : c.cutTo .top (g .top) = (c.part b 1).rev) (hm : c.betweenCuts g = c.part a b) :
    restoreCurve (c.betweenCuts g) (c.ends g) = c := by
  show ((c.cutTo .bottom (g .bottom)).join (c.betweenCuts g)).join (c.cutTo .top (g .top)).rev = c
  rw [h0, h1, hm, N14_1.rev_rev_curve]
  exact join_cuts hs ha hab hb

end IGBlueprint.Lib.N11_4Cut
