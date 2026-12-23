import IGBlueprint.Lib.N79_1RulWtrDet

/-!
# Step 1b of 79.1, `TrackStep`: the last disk

`track_last`: in the chart of the last disk the line is on a half path. The line is an initial piece of a line `M` which ends so near to the outer edge that
the end is in the chart in a neighbourhood of the outer edge which the line has not visited. From there a simple way goes on to infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulMov N79_1RulWll

variable {I : AnnularCut} {A L : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ} {D : Chamber}

/-- The line is an initial piece of lines which end as near to the outer edge as we want. -/
def High (I : AnnularCut) (A : Curve) (second : Bool) (L : Curve) : Prop :=
  ∀ l < I.modulus, ∃ M, ∃ r ∈ Ioc (0 : ℝ) 1, Walk I A second M ∧ Loose I A second M ∧ l < (value (M.run 1)).re ∧ L = M.part 0 r

/-- A compact set in the chart which avoids the outer edge stays away from it. -/
theorem chart_low (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hD : IsLast I A second D) (hm : D.marked) {Q : Set ℂ}
    (hQ : IsCompact Q) (hi : ∀ z ∈ Q, 0 ≤ z.im) (hn : ∀ x ∈ edgeSet I D, ((x : ℝ) : ℂ) ∉ Q) :
    ∃ l < I.modulus, ∀ z ∈ Q, (value (D.chart (pt z))).re ≤ l := by
  obtain ⟨-, hp, -⟩ := S.last_spec hD
  obtain ⟨V, -, -, -, hU, -⟩ := last_region S hD
  obtain ⟨-, -, -, -, hE⟩ := edge_set S hD hm
  have hcl : ∀ z ∈ Q, D.chart (pt z) ∈ closure D.U := fun z hz => chart_image hm ⟨_, N59_2Fin.pt_mem_closure (hi z hz), rfl⟩
  have hv : ∀ z ∈ Q, pt (value (D.chart (pt z))) = D.chart (pt z) := fun z hz => N17_2Chart.pt_value fun h => hp (h ▸ hcl z hz)
  have hlt : ∀ z ∈ Q, (value (D.chart (pt z))).re < I.modulus := fun z hz => by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · have h1 := hcl z hz
      rw [← hv z hz, hU] at h1
      exact closure_minimal (fun w hw => (le_of_lt hw.2 : w.re ≤ I.modulus)) (isClosed_le Complex.continuous_re continuous_const) (closure_pt.1 h1)
    · obtain ⟨h1, h2⟩ := hE z (hi z hz) (by rw [← hv z hz]; exact ⟨_, h, rfl⟩)
      refine hn _ h2 ?_
      rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [h1])]
  have hc : ContinuousOn (fun z => (value (D.chart (pt z))).re) Q := by
    refine Complex.continuous_re.comp_continuousOn ?_
    rw [pt_emb.isInducing.continuousOn_iff]
    exact ((chart_cont hm).comp OnePoint.continuous_coe.continuousOn fun z hz => N59_2Fin.pt_mem_closure (hi z hz)).congr hv
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨I.modulus - 1, by linarith, fun z hz => hz.elim⟩
  · obtain ⟨z, hz, hmax⟩ := hQ.exists_isMaxOn hne hc
    exact ⟨_, hlt z hz, fun w hw => hmax hw⟩

/-- **The last disk.** -/
theorem track_last (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hD : IsLast I A second D) (hm : D.marked) (hI : 0 < I.modulus)
    (hL : L.Simple) (hh : High I A second L) (he : D.enter ∈ L.trace) (hf : L.finish ≠ D.enter) : OnPath D L := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := edge_set S hD hm
  -- a walk in the chart from the entrance on
  have rd : ∀ M, Walk I A second M → Loose I A second M → ρ < (value (M.run 1)).re → D.first M ∈ Ico (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (D.first M) 1, back D M t ∈ closure half ∧ D.chart (back D M t) = M.run t) ∧
      (∀ t ∈ Icc (D.first M) 1, pt (value (back D M t)) = back D M t) ∧ Road (fun t => value (back D M t)) (Icc (D.first M) 1) (D.first M) := by
    intro M hM hT hfar
    obtain ⟨u0, hu, hin⟩ := walk_last S hM hfar hD hI
    obtain ⟨sp, -, -, hroad⟩ := read_chart hm hM.1 u0.1 le_rfl hu u0.2 fun x y hx hxy hy => by
      obtain ⟨t, ht, ht'⟩ := walk_loose S hM hfar hT (u0.1.trans hx) hxy hy
      exact ⟨t, ht, hin t ⟨hx.trans_lt ht.1, ht.2.le.trans hy⟩ ht'⟩
    obtain ⟨hv, Z⟩ := hroad (Icc (D.first M) 1) subset_rfl fun t ht h => by
      obtain ⟨w, hw, hw'⟩ := hD.2
      have h1 := walk_left hM ⟨u0.1.trans ht.1, ht.2⟩ hI
      have h2 : w.re = I.modulus := hw
      rw [h, ← hw'] at h1
      exact h1.ne h2
    exact ⟨u0, sp, hv, Z⟩
  -- the visited set
  obtain ⟨M₁, r₁, hr₁, b1, b2, b3, b4⟩ := hh ρ S.two.ρM
  obtain ⟨a0, -, a1, a2⟩ := piece_times b1.1 hr₁ b4 he hf
  obtain ⟨c0, c1, c2, c3⟩ := rd M₁ b1 b2 b3
  have hsub : Icc (D.first M₁) r₁ ⊆ Icc (D.first M₁) 1 := Icc_subset_Icc_right hr₁.2
  obtain ⟨ε, R, hε, hdis, Q, hQ, q1, q2, q3⟩ := choose_near (S := edgeSet I D) g1 (C := (fun t => value (back D M₁ t)) '' Icc (D.first M₁) r₁)
    (isCompact_Icc.image_of_continuousOn (c3.cont.mono hsub)) (by rintro _ ⟨t, ht, rfl⟩; exact c3.im t (hsub ht)) (by
      rintro x hx ⟨t, ht, ht'⟩
      have ht' : value (back D M₁ t) = (x : ℂ) := ht'
      have h1 := walk_left b1 ⟨c0.1.trans ht.1, ht.2.trans hr₁.2⟩ hI
      obtain ⟨w, hw, hw'⟩ : D.chart (pt (x : ℂ)) ∈ I.oneEdge := hx
      rw [← ht', c2 t (hsub ht), (c1 t (hsub ht)).2] at hw'
      rw [← hw'] at h1
      exact h1.ne hw)
  -- a walk which ends near the edge
  obtain ⟨l, hl, hlow⟩ := chart_low S hD hm hQ q1 q2
  obtain ⟨M, r, hr, d1, d2, d3, d4⟩ := hh (max l ρ) (max_lt hl S.two.ρM)
  obtain ⟨-, -, e1, e2⟩ := piece_times d1.1 hr d4 he hf
  obtain ⟨u0, sp, hv, Z⟩ := rd M d1 d2 ((le_max_right _ _).trans_lt d3)
  set u := D.first M
  have hur : u < r := by rw [e1]; nlinarith [hr.1, a0.2]
  have h1I : (1 : ℝ) ∈ Icc u 1 := ⟨u0.2.le, le_rfl⟩
  have hend : value (back D M 1) ∈ Near (edgeSet I D) ε R := by
    by_contra h
    have h1 := hlow _ (q3 _ (Z.im 1 h1I) h)
    rw [hv 1 h1I, (sp 1 h1I).2] at h1
    exact absurd ((le_max_left _ _).trans_lt d3) (not_lt.2 h1)
  have hoff : ∀ t ∈ Icc u r, value (back D M t) ∉ Near (edgeSet I D) ε R := fun t ht => by
    refine Set.disjoint_left.1 hdis ⟨r₁ * (t / r), ⟨?_, ?_⟩, ?_⟩
    · rw [a1]
      refine mul_le_mul_of_nonneg_left ?_ hr₁.1.le
      rw [le_div_iff₀ hr.1, mul_comm, ← e1]; exact ht.1
    · have h1 : t / r ≤ 1 := (div_le_one hr.1).2 ht.2
      nlinarith [hr₁.1]
    · have h1 : t / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (u0.1.trans ht.1) hr.1.le, (div_le_one hr.1).2 ht.2⟩
      show value (InverseOn D.chart (closure half) (M₁.run _)) = value (InverseOn D.chart (closure half) (M.run t))
      rw [← a2 _ h1, e2 _ h1, mul_div_cancel₀ _ hr.1.ne']
  obtain ⟨X, hX, hi, hXw⟩ := path_out hε g1 g2 g3 g4 hur hr.2 Z hend hoff
  have hd : 0 < 1 + (r - u) := by linarith
  have hv1 : (r - u) / (1 + (r - u)) < 1 := by rw [div_lt_one hd]; linarith
  have hve : (r - u) / (1 + (r - u)) / (1 - (r - u) / (1 + (r - u))) = r - u := by
    have : 1 - (r - u) / (1 + (r - u)) = 1 / (1 + (r - u)) := by field_simp; ring
    rw [this]; field_simp
  have mono : ∀ x y : ℝ, 0 ≤ x → x < y → y < 1 → x / (1 - x) < y / (1 - y) := fun x y _ hxy hy => by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  obtain ⟨c, hc, hc'⟩ := track_curve (D := D) (L := L) (v := (r - u) / (1 + (r - u))) (θ := fun w => (u + w / (1 - w)) / r) hL hX hi (chart_cont hm)
    ⟨div_pos (by linarith) hd, hv1.le⟩
    (by show (u + 0 / (1 - 0)) / r = _; rw [zero_div, add_zero, e1, mul_div_cancel_left₀ _ hr.1.ne'])
    ((continuousOn_const.add (continuousOn_id.div (by fun_prop) fun s hs => by
      have : s ≤ _ := hs.2
      show 1 - s ≠ 0; linarith)).div_const _)
    (fun x hx y hy hxy => div_lt_div_of_pos_right (by have := mono x y hx.1 hxy (hy.2.trans_lt hv1); show u + _ < u + _; linarith) hr.1) a0.1
    (by show (u + _) / r ≤ 1; rw [hve, add_sub_cancel, div_self hr.1.ne'])
    (Or.inr (by show (u + _) / r = 1; rw [hve, add_sub_cancel, div_self hr.1.ne']))
    fun w hw => by
      have hw1 : w < 1 := hw.2.trans_lt hv1
      have h0 : 0 ≤ w / (1 - w) := div_nonneg hw.1 (by linarith)
      have h1 : 0 ≤ u + w / (1 - w) := add_nonneg u0.1 h0
      have h2 : u + w / (1 - w) ≤ r := by
        rcases hw.2.eq_or_lt with h | h
        · rw [h, hve]; linarith
        · have := mono _ _ hw.1 h hv1; rw [hve] at this; linarith
      have h3 : u + w / (1 - w) ∈ Icc u 1 := ⟨by linarith, h2.trans hr.2⟩
      rw [e2 _ ⟨div_nonneg h1 hr.1.le, (div_le_one hr.1).2 h2⟩, mul_div_cancel₀ _ hr.1.ne', hXw w ⟨hw.1, hw1⟩ h2, hv _ h3]
      exact (sp _ h3).2.symm
  exact ⟨X, hX, hi, c, hc, hc'⟩

end IGBlueprint.Lib.N79_1RulWtr
