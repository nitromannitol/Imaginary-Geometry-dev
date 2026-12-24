import IGBlueprint.Lib.N11_4SqoLin
import IGBlueprint.Lib.N11_4ScwFrt
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N11_4SqbPln

/-! # Node 11.4, `FitStep`: what lies before the gate

`Lr`: a gate in the half plane with its rails on the line, the lower one to the right, the upper one to the left. `front_near`: if the lower rail lies left of the upper one
and `0` does not lie between them, then `0` and the pole lie before the gate. `front_far`: if `0` lies between them, the lower rail to its right, then `0` lies before the gate
and the pole behind it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Tfr

/-- A gate in the half plane over the gate `g`, with its rails on the line. -/
structure Lr (f : SphereMap) (R : Region) (g G : ℂ → Sph) (p q : ℝ → ℝ) : Prop where
  ext : Extended f half R
  sub : R ⊆ half
  cont : ContinuousOn G long
  inj : InjOn G long
  up : ∀ z ∈ N11_4Scw.inner, G z ∈ half
  pic : ∀ z ∈ long, f (G z) = g z
  lo : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 0⟩ = realPt (p t)
  hi : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 1⟩ = realPt (q t)
  pm : StrictMonoOn p (Icc (-4) 4)
  qm : StrictAntiOn q (Icc (-4) 4)
  pc : ContinuousOn p (Icc (-4) 4)

namespace Lr
variable {f : SphereMap} {R : Region} {g G : ℂ → Sph} {p q : ℝ → ℝ} (L : Lr f R g G p q)
include L

theorem Jcl : IsClosed (G '' transverse) := N11_4Sqb.closed_trans L.cont

theorem ln {z : ℂ} (hz : z ∈ long) (h : z.im = 0 ∨ z.im = 1) : ∃ y : ℝ, G z = realPt y := by
  rcases h with h | h
  · exact ⟨_, by rw [← L.lo _ (abs_le.1 hz.1), ← h]⟩
  · exact ⟨_, by rw [← L.hi _ (abs_le.1 hz.1), ← h]⟩

theorem fin {z : ℂ} (hz : z ∈ long) : G z ≠ pole := by
  rcases hz.2.1.eq_or_lt with h | h
  · obtain ⟨y, e⟩ := L.ln hz (Or.inl h.symm); rw [e]; exact real_fin _
  · rcases hz.2.2.eq_or_lt with h' | h'
    · obtain ⟨y, e⟩ := L.ln hz (Or.inr h'); rw [e]; exact real_fin _
    · exact half_fin (L.up z ⟨hz, h, h'⟩)

/-- The transverse meets the line in its two ends only. -/
theorem J_real {r : ℝ} (h : realPt r ∈ G '' transverse) : r = p 0 ∨ r = q 0 := by
  obtain ⟨z, hz, e⟩ := h
  have hl := trans_long hz
  have h0 : z.re = 0 := hz.2
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  rcases hl.2.1.eq_or_lt with h | h
  · refine Or.inl (real_inj ?_)
    rw [← L.lo 0 m0, ← e]; congr 1; exact Complex.ext h0 h.symm
  · rcases hl.2.2.eq_or_lt with h' | h'
    · refine Or.inr (real_inj ?_)
      rw [← L.hi 0 m0, ← e]; congr 1; exact Complex.ext h0 h'
    · have k := L.up z ⟨hl, h, h'⟩
      rw [e] at k
      exact absurd k (N15_1.pt_notMem_half (Complex.ofReal_im r))

theorem J_pole : pole ∉ G '' transverse := fun ⟨_, hz, e⟩ => L.fin (trans_long hz) e

/-- One half of the gate lies in one component off the transverse, and next to its rail. -/
theorem side {S : Set ℂ} (hS : S ⊆ rect) (hc : IsPreconnected S) (h0 : ∀ z ∈ S, z.re ≠ 0) {w : ℂ} (hw : w ∈ S) :
    G '' S ⊆ connectedComponentIn (half \ G '' transverse) (G w) :=
  (hc.image G (L.cont.mono (hS.trans rect_sub_long))).subset_connectedComponentIn ⟨w, hw, rfl⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨L.up z (rect_inner (hS hz)), ?_⟩
    rintro ⟨y, hy, e⟩
    have := L.inj (trans_long hy) (rect_sub_long (hS hz)) e
    exact h0 z hz (this ▸ hy.2))

theorem rail_cl {t : ℝ} (ht : t ∈ Ioo (-4 : ℝ) 4) {S : Set ℂ} (hS : S ⊆ rect) (h : ∀ y ∈ Ioo (0 : ℝ) 1, (⟨t, y⟩ : ℂ) ∈ S) : realPt (p t) ∈ closure (G '' S) := by
  have ht' := Ioo_subset_Icc_self ht
  rw [← L.lo t ht']
  have k : ContinuousWithinAt (fun y : ℝ => G ⟨t, y⟩) (Ioo 0 1) 0 := by
    have k1 : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
      have : (fun y : ℝ => (⟨t, y⟩ : ℂ)) = fun y : ℝ => (t : ℂ) + y * Complex.I := by funext y; apply Complex.ext <;> simp
      rw [this]; fun_prop
    exact (L.cont (⟨t, 0⟩ : ℂ) ⟨abs_le.2 ht', le_rfl, zero_le_one⟩).comp k1.continuousWithinAt fun y hy => rect_sub_long (hS (h y hy))
  exact k.mem_closure (by rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, zero_le_one⟩) fun y hy => ⟨_, h y hy, rfl⟩

/-- A connected part of the line off the transverse which holds a point of the lower rail lies next to the gate. -/
theorem next {E : Set Sph} (hE : IsPreconnected E) (hs : E ⊆ closure half) (hJ : Disjoint E (G '' transverse)) {S : Set ℂ} (hS : S ⊆ rect) (hc : IsPreconnected S)
    (h0 : ∀ z ∈ S, z.re ≠ 0) {w : ℂ} (hw : w ∈ S) {t : ℝ} (ht : t ∈ Ioo (-4 : ℝ) 4) (h : ∀ y ∈ Ioo (0 : ℝ) 1, (⟨t, y⟩ : ℂ) ∈ S) (he : realPt (p t) ∈ E) {e : Sph} (hee : e ∈ E) :
    connectedComponentIn (half \ G '' transverse) (G w) ∈ 𝓝[half] e :=
  adj L.Jcl hE hs hJ he (closure_mono (L.side hS hc h0 hw) (L.rail_cl ht hS h)) hee

omit L in
theorem lo_ne : ∀ z ∈ Lo, z.re ≠ 0 := fun _ h => h.2.ne
omit L in
theorem hi_ne : ∀ z ∈ Hi, z.re ≠ 0 := fun _ h => (show (0 : ℝ) < _ from h.2).ne'

theorem g_trans : g '' transverse = f '' (G '' transverse) := by
  rw [image_image]; exact image_congr fun z hz => (L.pic z (trans_long hz)).symm

/-- What is joined to the lower half off the transverse lies before the gate. -/
theorem comp_front : connectedComponentIn (half \ G '' transverse) (G ⟨-1, 1/2⟩) ⊆ half ∩ f ⁻¹' frontOf R g := by
  have hw : (⟨-1, 1/2⟩ : ℂ) ∈ Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hin : G ⟨-1, 1/2⟩ ∈ connectedComponentIn (half \ G '' transverse) (G ⟨-1, 1/2⟩) := L.side lo_sub lo_conn lo_ne hw ⟨_, hw, rfl⟩
  have hsub := connectedComponentIn_subset (half \ G '' transverse) (G ⟨-1, 1/2⟩)
  intro z hz
  refine ⟨(hsub hz).1, ?_⟩
  have h1 : IsPreconnected (f '' connectedComponentIn (half \ G '' transverse) (G ⟨-1, 1/2⟩)) :=
    isPreconnected_connectedComponentIn.image f (L.ext.2.mono fun z hz => subset_closure (hsub hz).1)
  refine h1.subset_connectedComponentIn ⟨_, hin, L.pic _ (rect_sub_long hw.1)⟩ ?_ ⟨z, hz, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨L.ext.1.2.2.1.mapsTo (hsub hu).1, ?_⟩
  rw [L.g_trans]
  rintro ⟨w, hw, e⟩
  by_cases k : w ∈ half
  · exact (hsub hu).2 (L.ext.1.2.2.1.injOn k (hsub hu).1 e ▸ hw)
  · have hc : w ∈ closure half := by
      obtain ⟨y, hy, rfl⟩ := hw
      have hl := trans_long hy
      by_cases k' : 0 < y.im ∧ y.im < 1
      · exact subset_closure (L.up y ⟨hl, k'⟩)
      · obtain ⟨r, e⟩ := L.ln hl (by
          rcases hl.2.1.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr (le_antisymm hl.2.2 (not_lt.1 fun k2 => k' ⟨h, k2⟩)))
        rw [e]; exact N7_3Fin.realPt_mem r
    exact N77_3Fin.Sup.ext_out L.ext hc k (e ▸ L.ext.1.2.2.1.mapsTo (hsub hu).1)

theorem before {e : Sph} (he : e ∈ closure half) (h : connectedComponentIn (half \ G '' transverse) (G ⟨-1, 1/2⟩) ∈ 𝓝[half] e) :
    e ∈ closure (half ∩ f ⁻¹' frontOf R g) := closure_mono L.comp_front (cl_of_nhds he h)

omit L in
theorem out_conn (a b : ℝ) : IsPreconnected (insert pole (realPt '' {r | r < a} ∪ realPt '' {r | b < r})) := by
  have T : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
    have := OnePoint.tendsto_coe_infty (X := ℂ)
    rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
  have T1 : Tendsto realPt atTop (𝓝 pole) := T.comp (tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop))
  have T2 : Tendsto realPt atBot (𝓝 pole) := T.comp (tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atBot_atTop))
  have h1 : IsPreconnected (insert pole (realPt '' {r | r < a})) :=
    (isPreconnected_Iio.image _ real_cont.continuousOn).subset_closure (subset_insert _ _) (insert_subset
      (mem_closure_of_tendsto T2 ((eventually_lt_atBot a).mono fun r hr => ⟨r, hr, rfl⟩)) subset_closure)
  have h2 : IsPreconnected (insert pole (realPt '' {r | b < r})) :=
    (isPreconnected_Ioi.image _ real_cont.continuousOn).subset_closure (subset_insert _ _) (insert_subset
      (mem_closure_of_tendsto T1 ((eventually_gt_atTop b).mono fun r hr => ⟨r, hr, rfl⟩)) subset_closure)
  have := h1.union pole (mem_insert _ _) (mem_insert _ _) h2
  rwa [← insert_union_distrib] at this

/-- **Both rails on one side of `0`.** -/
theorem front_near (h : p 0 < q 0) (h0 : 0 < p 0 ∨ q 0 < 0) : pt 0 ∈ closure (half ∩ f ⁻¹' frontOf R g) ∧ pole ∈ closure (half ∩ f ⁻¹' frontOf R g) := by
  set E : Set Sph := insert pole (realPt '' {r | r < p 0} ∪ realPt '' {r | q 0 < r}) with hE
  have Eh : E ⊆ closure half := by
    rintro _ (rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
    exacts [N17_2Chart.pole_mem, N7_3Fin.realPt_mem r, N7_3Fin.realPt_mem r]
  have EJ : Disjoint E (G '' transverse) := disjoint_left.2 (by
    rintro _ (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) k
    · exact L.J_pole k
    · rcases L.J_real k with e | e
      · exact absurd (show r < p 0 from hr) (by rw [e]; exact lt_irrefl _)
      · exact absurd (show r < p 0 from hr) (by rw [e]; exact not_lt.2 h.le)
    · rcases L.J_real k with e | e
      · exact absurd (show q 0 < r from hr) (by rw [e]; exact not_lt.2 h.le)
      · exact absurd (show q 0 < r from hr) (by rw [e]; exact lt_irrefl _))
  have key : ∀ e ∈ E, e ∈ closure (half ∩ f ⁻¹' frontOf R g) := fun e he => L.before (Eh he)
    (L.next (out_conn _ _) Eh EJ lo_sub lo_conn lo_ne ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (t := -1) (by norm_num)
      (fun y hy => ⟨⟨by norm_num, hy⟩, by norm_num⟩) (Or.inr (Or.inl ⟨_, L.pm (by norm_num) (by norm_num) (by norm_num), rfl⟩)) he)
  refine ⟨key _ (Or.inr ?_), key _ (Or.inl rfl)⟩
  rw [← N7_3Fin.realPt_zero]
  rcases h0 with h0 | h0
  · exact Or.inl ⟨0, h0, rfl⟩
  · exact Or.inr ⟨0, h0, rfl⟩

/-- **The rails on the two sides of `0`.** -/
theorem front_far (hq : q 0 < 0) (hp : 0 < p 0) : pt 0 ∈ closure (half ∩ f ⁻¹' frontOf R g) ∧ pole ∉ closure (half ∩ f ⁻¹' frontOf R g) := by
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  constructor
  · set E : Set Sph := realPt '' Ioo (q 0) (p 0) with hE
    have Eh : E ⊆ closure half := by rintro _ ⟨r, -, rfl⟩; exact N7_3Fin.realPt_mem r
    have EJ : Disjoint E (G '' transverse) := disjoint_left.2 (by
      rintro _ ⟨r, hr, rfl⟩ k
      rcases L.J_real k with e | e
      · exact absurd hr.2 (by rw [e]; exact lt_irrefl _)
      · exact absurd hr.1 (by rw [e]; exact lt_irrefl _))
    obtain ⟨t, ht, ht', hqt⟩ : ∃ t ∈ Ioo (-4 : ℝ) 4, t < 0 ∧ q 0 < p t := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), q 0 < p t := (L.pc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).eventually (lt_mem_nhds (hq.trans hp))
      obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨-min (e / 2) 1, ⟨by have := min_le_right (e / 2) 1; linarith, by have : 0 < min (e / 2) 1 := lt_min (by linarith) one_pos; linarith⟩,
        by have : 0 < min (e / 2) 1 := lt_min (by linarith) one_pos; linarith, h2 ?_⟩
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (by linarith) one_pos)]
      exact (min_le_left _ _).trans_lt (by linarith)
    refine L.before (N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_mem 0) ?_
    exact L.next (isPreconnected_Ioo.image _ real_cont.continuousOn) Eh EJ lo_sub lo_conn lo_ne ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ ht
      (fun y hy => ⟨⟨abs_lt.2 ht, hy⟩, ht'⟩) ⟨_, ⟨hqt, L.pm (Ioo_subset_Icc_self ht) m0 ht'⟩, rfl⟩ ⟨0, ⟨hq, hp⟩, N7_3Fin.realPt_zero⟩
  · intro hn
    set E : Set Sph := insert pole (realPt '' {r | r < q 0} ∪ realPt '' {r | p 0 < r}) with hE
    have Eh : E ⊆ closure half := by
      rintro _ (rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
      exacts [N17_2Chart.pole_mem, N7_3Fin.realPt_mem r, N7_3Fin.realPt_mem r]
    have h := hq.trans hp
    have EJ : Disjoint E (G '' transverse) := disjoint_left.2 (by
      rintro _ (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) k
      · exact L.J_pole k
      · rcases L.J_real k with e | e
        · exact absurd (show r < q 0 from hr) (by rw [e]; exact not_lt.2 h.le)
        · exact absurd (show r < q 0 from hr) (by rw [e]; exact lt_irrefl _)
      · rcases L.J_real k with e | e
        · exact absurd (show p 0 < r from hr) (by rw [e]; exact lt_irrefl _)
        · exact absurd (show p 0 < r from hr) (by rw [e]; exact not_lt.2 h.le))
    have hw : (⟨1, 1/2⟩ : ℂ) ∈ Hi := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hl : (⟨-1, 1/2⟩ : ℂ) ∈ Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have near := L.next (out_conn _ _) Eh EJ hi_sub hi_conn hi_ne hw (t := 1) (by norm_num) (fun y hy => ⟨⟨by norm_num, hy⟩, by norm_num⟩)
      (Or.inr (Or.inr ⟨_, L.pm (by norm_num) (by norm_num) (by norm_num), rfl⟩)) (e := pole) (Or.inl rfl)
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 near
    obtain ⟨y, hy, hy1, hy2⟩ := mem_closure_iff_nhds.1 hn O hO
    have hyC := hO' ⟨hy, hy1⟩
    have fr : frontOf R g ⊆ R := (front_sub _ _).trans sdiff_subset
    have cS := (ret_conn L.ext L.sub isPreconnected_connectedComponentIn fr).union y (show y ∈ half ∩ f ⁻¹' frontOf R g from ⟨hy1, hy2⟩) hyC isPreconnected_connectedComponentIn
    refine cross_sep (L.cont.mono withRails_sub_long) (L.inj.mono withRails_sub_long) (fun z hz => L.up z (rect_inner hz))
      (fun z hz => L.ln (withRails_sub_long hz.1) (not_rect hz)) cS ?_ hl hw
      (Or.inl (L.comp_front (L.side lo_sub lo_conn lo_ne hl ⟨_, hl, rfl⟩))) (Or.inr (L.side hi_sub hi_conn hi_ne hw ⟨_, hw, rfl⟩))
    rintro z (⟨h1, h2⟩ | h1)
    · refine ⟨h1, fun k => (front_sub _ _ h2).2 ?_⟩
      rw [L.g_trans]; exact ⟨z, k, rfl⟩
    · exact connectedComponentIn_subset _ _ h1

end Lr

end IGBlueprint.Lib.N11_4Sqo
