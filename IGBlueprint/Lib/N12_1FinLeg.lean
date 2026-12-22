import IGBlueprint.Lib.N12_1FinPat

/-!
# Node 12.1: a chord that reaches the pole

`avoid_bad`: a chord that reaches the pole avoids the shore where the partial sums are at most `-2`.
`to_legal`: hence its law, on the event that it reaches the pole, has the null sets of the law of a word
with admissible partial sums, the same first sum and the same total.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

variable {k : ℝ} {s : Side} {l : Marks}

theorem top_list (u : Wall) : u.top = u.bottom + (u.steps.map fun m => m.2).sum := by
  show u.bottom + ∑ i, u.diff i = _
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [Wall.diff]

/-- The value far out. -/
theorem val_far (u : Wall) : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ x → u.val x = u.top := by
  have h : ∃ b : ℝ, 0 < b ∧ ∀ m ∈ u.steps, m.1 ≤ b := by
    induction u.steps with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨max b a.1, lt_max_of_lt_left hb, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact le_max_right _ _
      · exact (h m hm).trans (le_max_left _ _)
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, fun x hx => ?_⟩
  rw [val_eq, top_list]
  congr 2
  exact List.map_congr_left fun m hm => ite_eq_left ((h m hm).trans hx)

theorem top_eq_of_val {u u' : Wall} (h : ∀ x, 0 ≤ x → u.val x = u'.val x) : u.top = u'.top := by
  obtain ⟨b, hb, h1⟩ := val_far u
  obtain ⟨b', hb', h2⟩ := val_far u'
  rw [← h1 (max b b') (le_max_left _ _), ← h2 (max b b') (le_max_right _ _)]
  exact h _ (hb.le.trans (le_max_left _ _))

theorem bad_compact {v : Wall} (ht : 0 < v.top) : IsCompact (bad v) := by
  obtain ⟨b, hb, h⟩ := val_far v
  refine (isCompact_Icc (a := (0 : ℝ)) (b := b)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun x hx => ⟨hx.1, ?_⟩) isClosed_Icc
  by_contra h1
  have h2 := h x (not_le.1 h1).le
  have h3 : v.val x ≤ 0 := hx.2
  linarith

/-- A bad point has a bad value or is a mark. -/
theorem bad_cases {v : Wall} {x : ℝ} (hx : x ∈ bad v) : 0 ≤ x ∧ (v.val x ≤ 0 ∨ ∃ m ∈ v.steps, m.1 = x) := by
  have h0 : 0 ≤ x := by
    have h1 : bad v ⊆ Ici 0 := closure_minimal (fun y hy => hy.1) isClosed_Ici
    exact h1 hx
  refine ⟨h0, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ v.steps}, r < |m.1 - x| := by
    rw [(List.finite_toSet v.steps).eventually_all]
    intro m hm
    exact nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (h2 m hm))))
  obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  have h5 : 0 < r := h5
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx r h5
  rw [Real.dist_eq] at hd
  have h6 := abs_lt.1 hd
  have h7 : v.val x = v.val y := by
    rcases le_total x y with h | h
    · refine val_const h fun m hm h' => ?_
      have := h4 m hm
      rw [abs_of_pos (by linarith [h'.1])] at this
      linarith [h'.2]
    · refine (val_const h fun m hm h' => ?_).symm
      have := h4 m hm
      rw [abs_of_nonpos (by linarith [h'.2])] at this
      linarith [h'.1]
  have h8 : v.val y ≤ 0 := hy.2
  linarith

/-- The bad part of the shore. -/
def badS (s : Side) (v : Wall) : Set Sph := realPt '' ((fun x : ℝ => s.sign * x) '' bad v)

theorem badS_compact {v : Wall} (ht : 0 < v.top) : IsCompact (badS s v) :=
  ((bad_compact ht).image (continuous_const.mul continuous_id)).image
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem measurable_fin : MeasurableSet {c : Curve | c.finish = pole} :=
  N15_3.measurableSet_finish_pole

/-- **A chord that reaches the pole avoids the bad part of the shore.** -/
theorem avoid_bad (hk : ordinary k) (hl : Opp k s l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : 0 < v.top) :
    ∀ᵐ c ∂chordal k (gw s l v), c.finish = pole → Disjoint c.trace (badS s v) := by
  set w := gw s l v with hwd
  have hw : w.ready := (gw_ready hk hl hv).2 hb
  obtain ⟨p1, p2⟩ := gw_side s l v
  have hof := N8_1Fin.only_finish hk hw
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have hF := N4_5StageFacts.ae_stageFacts hk hw hSC hXm hfg
  rw [← hlaw] at hF
  have hp := N61_1.aemeasurable_path_of (N2_6.isStageLaw_stageLaw hk.1 hw.1)
  have hp' : AEMeasurable Stage.path (e.law.map X) := hlaw ▸ hp
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    rw [chordal, ← hlaw, AEMeasurable.map_map_of_aemeasurable hp' hXm.aemeasurable]
  rw [hch] at hof ⊢
  have hm : MeasurableSet {c : Curve | c.finish = pole → Disjoint c.trace (badS s v)} := by
    have e1 : {c : Curve | c.finish = pole → Disjoint c.trace (badS s v)} =
        {c : Curve | c.finish = pole}ᶜ ∪ {c | Disjoint c.trace (badS s v)} := by
      ext c; exact imp_iff_not_or
    rw [e1]
    exact measurable_fin.compl.union (N4_1.measurableSet_disjoint_trace (badS_compact ht))
  refine (ae_map_iff (hp'.comp_measurable hXm) hm).2 ?_
  filter_upwards [ae_of_ae_map hXm.aemeasurable hF, ae_of_ae_map (hp'.comp_measurable hXm) hof,
    hSC.2.1.1.2.2.2.2] with ω h1 h2 hp hfin
  have hfin : (X ω).path.finish = pole := hfin
  refine disjoint_left.2 fun p hpt hpb => ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hpb
  have hne : (X ω).path.finish ≠ realPt (s.sign * x) := by
    rw [hfin]; exact fun h => OnePoint.coe_ne_infty _ h.symm
  obtain ⟨hx0, hx1⟩ := bad_cases hx
  have hxpos : 0 < x := by
    rcases hx0.eq_or_lt with rfl | h
    · rcases hx1 with h | ⟨m, hm, h⟩
      · rw [N8_1Fin.val_zero hv] at h; linarith
      · have := ((valid_iff v).1 hv).2 m hm
        linarith
    · exact h
  have hray : s.sign * x ∈ s.ray := by
    show 0 < s.sign * (s.sign * x)
    rw [← mul_assoc]
    rcases sgn s with h | h <;> rw [h] <;> linarith
  rcases hx1 with hx1 | ⟨m, hm, rfl⟩
  · obtain ⟨t, htl, he⟩ := N8_1Fin.mem_trace_path h1.2.1 hpt hne
    have he' : (X ω).η t = ((s.sign * x : ℝ) : ℂ) := N9_2Path.pt_injective he
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h => ?_
      have h0 := h1.2.1.1.1
      rw [h] at he'
      have h3 : s.sign * x = 0 := by exact_mod_cast he'.symm.trans h0
      have h4 : 0 < s.sign * (s.sign * x) := hray
      rw [h3, mul_zero] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hr⟩ := h1.2.2.1.2.1 t ht0 htl (by rw [he']; exact Complex.ofReal_im _)
    have hσ : σ = s := N8_1Fin.mem_ray_unique (by simpa [he'] using hr.2.1) hray
    subst hσ
    have h5 := N5_2Fin.legal_record hw.1 h1.2.1 hp htl hr
    rw [he', Complex.ofReal_re, sgn_abs, abs_of_pos hxpos, (gw_cum σ l hv hxpos.le).1] at h5
    linarith
  · refine hne (h2 s _ ⟨m.2, ?_⟩ hray hpt)
    rw [hwd, p1]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hm, rfl⟩)

/-- A curve off the bad part of the shore stays at a distance from it. -/
theorem exists_off {v : Wall} (ht : 0 < v.top) {c : Curve} (h : Disjoint c.trace (badS s v)) :
    ∃ n : ℕ, Disjoint c.trace (Kb s v (1 / ((n : ℝ) + 1))) := by
  by_contra hn
  push Not at hn
  have hc : IsCompact c.trace := N4_1.isCompact_trace c
  have hD := bad_compact ht
  set D : Set ℂ := (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) '' bad v with hDd
  have hDc : IsCompact D := hD.image (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have h1 : (⋂ n : ℕ, c.trace ∩ Kb s v (1 / ((n : ℝ) + 1))).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ (fun n => ?_)
      (fun n => hc.inter (Kb_compact hD _)) fun n => (hc.inter (Kb_compact hD _)).isClosed
    · refine directed_of_isDirected_le fun a b hab => inter_subset_inter_right _ ?_
      refine image_mono (inter_subset_inter_right _ (cthickening_mono ?_ _))
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact not_disjoint_iff_nonempty_inter.1 (hn n)
  obtain ⟨p, hp⟩ := h1
  rw [mem_iInter] at hp
  obtain ⟨z, -, rfl⟩ := (hp 0).2
  have h2 : z ∈ closure D := by
    rw [closure_eq_iInter_cthickening, mem_iInter₂]
    intro δ hδ
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hδ
    obtain ⟨z', hz', he⟩ := (hp n).2
    have : z' = z := OnePoint.coe_injective he
    subst this
    exact cthickening_mono hn'.le _ hz'.2
  rw [hDc.isClosed.closure_eq] at h2
  obtain ⟨x, hx, rfl⟩ := h2
  exact disjoint_left.1 h (hp 0).1 ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- **The comparison with a word with admissible partial sums.** -/
theorem to_legal (hk : ordinary k) (hl : Opp k s l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : 0 < v.top) :
    ∃ v' : Wall, v'.valid ∧ (∀ x, 0 ≤ x → 0 < v'.val x) ∧ v'.bottom = v.bottom ∧ v'.top = v.top ∧
      ∀ G : Set Curve, MeasurableSet G → chordal k (gw s l v') G = 0 →
        chordal k (gw s l v) (G ∩ {c | c.finish = pole}) = 0 := by
  obtain ⟨b, hb0, hfar⟩ := val_far v
  obtain ⟨a, ha0, hnear⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → x < a → 0 < v.val x := by
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ v.steps}, r < m.1 := by
      rw [(List.finite_toSet v.steps).eventually_all]
      exact fun m hm => nhdsWithin_le_nhds (gt_mem_nhds (((valid_iff v).1 hv).2 m hm))
    obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    refine ⟨r, h5, fun x hx hxr => ?_⟩
    rw [← val_const hx fun m hm h' => by linarith [h4 m hm, h'.2], N8_1Fin.val_zero hv]
    exact hb
  obtain ⟨c1, -, c3⟩ := md_spec hv hb0
  obtain ⟨d1, -, d3⟩ := md_spec hv ha0
  have hvb : ∀ x, 0 ≤ x → (md v b).val x = lift2 (v.val x) := fun x hx => by
    rw [c3 x hx]
    unfold mdv
    split_ifs with h
    · rfl
    · rw [lift2_eq]; rw [hfar x (not_lt.1 h)]; exact ht
  refine ⟨md v b, c1, fun x hx => by rw [hvb x hx]; exact lift2_pos _, md_zero hv hb hb0, ?_, fun G hG h0 => ?_⟩
  · obtain ⟨b', hb', h1⟩ := val_far (md v b)
    rw [← h1 (max b b') (le_max_right _ _), hvb _ (hb0.le.trans (le_max_left _ _)),
      hfar _ (le_max_left _ _), lift2_eq ht]
  · have e1 : chordal k (gw s l (md v a)) = chordal k (gw s l v) := by
      refine chordal_val hk.1 hl d1 hv fun x hx => ?_
      rw [d3 x hx]
      unfold mdv
      split_ifs with h
      · exact lift2_eq (hnear x hx h)
      · rfl
    have h1 : ∀ n : ℕ, chordal k (gw s l v) (G ∩ {c | Disjoint c.trace (Kb s v (1 / ((n : ℝ) + 1)))}) = 0 :=
      fun n => by
        rw [← e1]
        exact (rel_all hk hl hv hb (bad_compact ht) (by positivity) ha0 hb0 G hG).2
          (measure_mono_null inter_subset_left h0)
    refine measure_mono_null (t := (⋃ n : ℕ, G ∩ {c | Disjoint c.trace (Kb s v (1 / ((n : ℝ) + 1)))}) ∪
      {c | ¬ (c.finish = pole → Disjoint c.trace (badS s v))}) (fun c hc => ?_) ?_
    · by_cases h2 : c.finish = pole → Disjoint c.trace (badS s v)
      · obtain ⟨n, hn⟩ := exists_off ht (h2 hc.2)
        exact Or.inl (mem_iUnion.2 ⟨n, hc.1, hn⟩)
      · exact Or.inr h2
    · exact measure_union_null (measure_iUnion_null h1) (ae_iff.1 (avoid_bad hk hl hv hb ht))

end IGBlueprint.Lib.N12_1Fin
