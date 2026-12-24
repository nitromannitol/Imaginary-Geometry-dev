import IGBlueprint.Lib.N11_4AwtSep
import IGBlueprint.Lib.N11_4AvtJoin

/-!
# Node 11.4, B4: the box before the tip lies in the region of the chord

`tip_local`: near its beginning a simple arc does not separate (Janiszewski's theorem). The chord starts at the tip, and near the tip the part of
the box before `v` is joined to it off the path and off the flanks (`inner_region`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf FlankFacts)
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {P Z V : Set Sph} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {k : Key}

/-- Near its beginning a simple arc does not separate. -/
theorem tip_local {c : ℝ → Sph} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) {z₀ : ℂ} (h0 : c 0 = pt z₀) {O : Set Sph}
    (hO : IsOpen O) (h0O : c 0 ∈ O) : ∃ O' ∈ 𝓝 (c 0), ∀ y ∈ O', ∀ y' ∈ O', y ∉ c '' Icc 0 1 → y' ∉ c '' Icc 0 1 →
      ∃ E : Set Sph, IsPreconnected E ∧ y ∈ E ∧ y' ∈ E ∧ E ⊆ O ∧ Disjoint E (c '' Icc 0 1) := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpc : Continuous pt := OnePoint.continuous_coe
  have hne : c 0 ≠ c 1 := fun h => zero_ne_one (hi I0 I1 h)
  have hO2 : IsOpen (pt ⁻¹' (O ∩ {c 1}ᶜ)) := (hO.inter isOpen_compl_singleton).preimage hpc
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO2 z₀ (show pt z₀ ∈ O ∩ {c 1}ᶜ from h0 ▸ ⟨h0O, hne⟩)
  set O₁ : Set Sph := pt '' ball z₀ (ρ / 2) with hO₁
  have oO₁ : IsOpen O₁ := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have sO₁ : O₁ ⊆ O ∩ {c 1}ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hball (ball_subset_ball (by linarith) hz)
  have m0 : c 0 ∈ O₁ := h0 ▸ mem_image_of_mem _ (mem_ball_self (half_pos hρ))
  obtain ⟨t, ht, h1, h2, h3⟩ := N11_4Avt.first_exit zero_le_one hc oO₁ m0 fun h => (sO₁ h).2 rfl
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have s1 : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  have s2 : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1.le
  have hct : c t ∈ pt '' closedBall z₀ (ρ / 2) := by
    refine closure_minimal ?_ ((isCompact_closedBall z₀ (ρ / 2)).image hpc).isClosed h3
    rintro _ ⟨u, hu, rfl⟩
    exact image_mono ball_subset_closedBall (h2 u hu)
  have hfin : ∀ u ∈ Icc 0 t, ∃ z : ℂ, pt z = c u := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · obtain ⟨z, -, e⟩ := h2 u ⟨hu.1, h⟩
      exact ⟨z, e⟩
    · obtain ⟨z, -, e⟩ := hct
      exact ⟨z, e⟩
  -- the first part of the arc does not separate the sphere
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc 0 t := fun s hs => ⟨mul_nonneg htI.1 hs.1, mul_le_of_le_one_right htI.1 hs.2⟩
  choose! w hw using hfin
  have w1 : ContinuousOn (fun s => w (t * s)) (Icc 0 1) :=
    OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2
      (ContinuousOn.congr (f := fun s => c (t * s)) (hc.comp (by fun_prop) fun s hs => s1 (hm s hs)) fun s hs => hw _ (hm s hs))
  have w2 : InjOn (fun s => w (t * s)) (Icc 0 1) := fun s hs u hu e =>
    mul_left_cancel₀ ht.1.ne' (hi (s1 (hm s hs)) (s1 (hm u hu)) (by
      rw [← hw _ (hm s hs), ← hw _ (hm u hu)]; exact congrArg pt e))
  have hsep : IsConnected (c '' Icc 0 t)ᶜ := by
    have h := N30_1ArcSphereChart.isConnected_sphere_compl_arc w1 w2
    have e : pt '' ((fun s => w (t * s)) '' Icc 0 1) = c '' Icc 0 t := by
      ext p
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨t * s, hm s hs, (hw _ (hm s hs)).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 htI.1, (div_le_one ht.1).2 hu.2⟩
        refine ⟨_, ⟨u / t, hu', rfl⟩, ?_⟩
        show pt (w (t * (u / t))) = c u
        rw [mul_div_cancel₀ _ ht.1.ne', hw u hu]
    exact e ▸ h
  have cA : IsClosed (c '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn (hc.mono s1)).isClosed
  have cT : IsClosed (c '' Icc t 1) := (isCompact_Icc.image_of_continuousOn (hc.mono s2)).isClosed
  have hAB : c '' Icc 0 t ∩ (O₁ᶜ ∪ c '' Icc t 1) = {c t} := by
    ext p
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      rcases hu.2.lt_or_eq with h4 | rfl
      · rcases h with h | ⟨v, hv, e⟩
        · exact absurd (h2 u ⟨hu.1, h4⟩) h
        · exact absurd (hi (s2 hv) (s1 hu) e) (h4.trans_le hv.1).ne'
      · rfl
    · rintro rfl
      exact ⟨mem_image_of_mem _ ⟨ht.1.le, le_rfl⟩, Or.inl h1⟩
  have hnT : c 0 ∉ c '' Icc t 1 := by
    rintro ⟨v, hv, e⟩
    exact (ht.1.trans_le hv.1).ne' (hi (s2 hv) I0 e)
  obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.1 ((oO₁.inter cT.isOpen_compl).preimage hpc) z₀
    (show pt z₀ ∈ O₁ ∩ (c '' Icc t 1)ᶜ from h0 ▸ ⟨m0, hnT⟩)
  refine ⟨pt '' ball z₀ ρ', h0 ▸ (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
    (mem_image_of_mem _ (mem_ball_self hρ')), fun y hy y' hy' hn hn' => ?_⟩
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join cA (oO₁.isClosed_compl.union cT) (by rw [hAB]; exact isPreconnected_singleton)
    hsep.isPreconnected ((convex_ball z₀ ρ').isPreconnected.image _ hpc.continuousOn) disjoint_compl_left (by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ (h | h)
      · exact h (hball' hz).1
      · exact (hball' hz).2 h) (fun h => hn (image_mono s1 h)) (fun h => hn' (image_mono s1 h)) hy hy'
  refine ⟨E, e1, e2, e3, fun q hq => (sO₁ (not_not.1 fun h => disjoint_left.1 e4 hq (Or.inr (Or.inl h)))).1, ?_⟩
  rw [disjoint_left]
  rintro _ hq ⟨u, hu, rfl⟩
  rcases le_total u t with h | h
  · exact disjoint_left.1 e4 hq (Or.inl (mem_image_of_mem _ ⟨hu.1, h⟩))
  · exact disjoint_left.1 e4 hq (Or.inr (Or.inr (mem_image_of_mem _ ⟨h, hu.2⟩)))

/-- Left of the end of the crossing the slit is seen in the box only right of `0`. -/
theorem slit_in_box (hJ : Fit J) (hk : SlitA J k) {w : ℂ} (hw : w ∈ EndBox.frame) (h1 : w.re ≤ 3 / 2) (h2 : |w.im| ≤ 2)
    (h : (J.box .free).F.box.F w ∈ k.2.trace) : 0 ≤ w.re ∧ |w.im| < 1 := by
  have hB : (J.box .free).F.box.valid := hJ.box.valid.1
  have hz := N11_3Fin.run_cont k.2
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hB k.2
  obtain ⟨t, ht, e⟩ := h
  have h3 : Crosses (J.box .free).F.box ((J.box .free).F.box.toW k.2) :=
    hJ.box.valid.2.2.2.2.2.2.2.1 _ hk.crossing
  have h4 : (J.box .free).F.box.F w ∈ ((J.box .free).F.box.toW k.2).trace := by
    rcases le_total t T with htT | htT
    · rw [c.toW, N11_3Fin.seg_trace hz N11_3Fin.I0 c.T_mem, uIcc_of_le c.T_mem.1, ← e]
      exact mem_image_of_mem _ ⟨ht.1, htT⟩
    · refine absurd ⟨w, ⟨hw, h1, h2⟩, rfl⟩ (disjoint_left.1 hk.center ?_)
      rw [c.fromW, N11_3Fin.seg_trace hz c.T_mem N11_3Fin.I1, uIcc_of_le c.T_mem.2, ← e]
      exact mem_image_of_mem _ ⟨htT, ht.2⟩
  obtain ⟨w', ⟨⟨h5, h6⟩, h7⟩, e'⟩ := h3.2.2.2 h4
  obtain rfl := hB.2.1 h5 hw e'
  exact ⟨h7.1, h6⟩

/-- The part of the box before `v`. -/
def fore : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) 0 ∧ |z.im| < 2}

theorem fore_frame : fore ⊆ EndBox.frame := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩

theorem fore_conn (hJ : Fit J) : IsPreconnected ((J.box .free).F.box.F '' fore) :=
  (N11_4FrD.convex_obox (-1) 0 2).isPreconnected.image _ (hJ.box.valid.1.1.mono fore_frame)

/-- It is off everything which the chord has to keep off. -/
theorem fore_off (hJ : Fit J) (hP : Disjoint P (J.box .free).F.box.area) (F : FlankFacts J P (dep x)) (hk : SlitA J (x.key J .redraw))
    (R : RestA J x) : Disjoint ((J.box .free).F.box.F '' fore) (arrCut J .redraw x) := by
  have hL := hJ.pos
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  have ha : (J.box .free).F.box.F z ∈ (J.box .free).F.box.area := ⟨z, fore_frame hz, rfl⟩
  have hn : (J.box .free).F.box.F z ∈ J.e.near (-(4 * J.L)) := N11_4Wlk.Rba.area_near hJ le_rfl ha
  obtain ⟨q, hq | hq | hq, e⟩ := h
  · exact (fun h => hq ((dilationHomeo_mem_half (Real.exp_pos _) q).1 (e.symm ▸ h))) (N11_4Wlk.Rba.area_half hJ ha)
  · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
    exact disjoint_left.1 hP (F.inP t ⟨⟨q, hq, e⟩, near_sub _ (by linarith) hn⟩) ha
  · have h1 : (J.box .free).F.box.F z ∈ arrPath J .redraw x := ⟨q, hq, e⟩
    obtain ⟨h, -, -, h3, h4, -⟩ := R.rest
    rw [← h3] at h1
    rcases h1 with h1 | ⟨u, hu, h1⟩
    · exact absurd (slit_in_box hJ hk (fore_frame hz) (by linarith [hz.1.2]) hz.2.le h1).1 (not_le.2 hz.1.2)
    · exact h4 u hu (h1 ▸ near_sub _ (by linarith) hn)

/-- The tip is a limit of the part before `v`. -/
theorem tip_fore (hJ : Fit J) (hk : SlitA J k) : k.2.start ∈ closure ((J.box .free).F.box.F '' fore) := by
  have hB : (J.box .free).F.box.valid := hJ.box.valid.1
  obtain ⟨a, ⟨ha, ha0⟩, e⟩ := hk.start
  have ha1 : |a.im| < 1 := by
    have h1 : (J.box .free).F.box.F a ∈ k.2.trace := e ▸ start_mem _
    have h3 : Crosses (J.box .free).F.box ((J.box .free).F.box.toW k.2) := hJ.box.valid.2.2.2.2.2.2.2.1 _ hk.crossing
    obtain ⟨T, σ, q, -, -⟩ := N11_3Fin.exists_cut hB k.2
    have h4 : k.2.start ∈ ((J.box .free).F.box.toW k.2).trace := by
      rw [q.toW, N11_3Fin.seg_trace (N11_3Fin.run_cont k.2) N11_3Fin.I0 q.T_mem, uIcc_of_le q.T_mem.1]
      exact mem_image_of_mem _ ⟨le_rfl, q.T_mem.1⟩
    obtain ⟨w', ⟨⟨h5, h6⟩, h7⟩, e'⟩ := h3.2.2.2 h4
    obtain rfl := hB.2.1 h5 ha (e'.trans e.symm)
    exact h6
  rw [← e]
  refine ((hB.1 a ha).mono fore_frame).mem_closure_image ?_
  have hc : Tendsto (fun s : ℝ => (⟨-s, a.im⟩ : ℂ)) (𝓝[>] 0) (𝓝 a) := by
    have h1 : Continuous fun s : ℝ => (⟨-s, a.im⟩ : ℂ) := by
      have : (fun s : ℝ => (⟨-s, a.im⟩ : ℂ)) = fun s : ℝ => ((-s : ℝ) : ℂ) + (a.im : ℂ) * I := by
        funext s
        apply Complex.ext <;> simp
      rw [this]; fun_prop
    exact (h1.tendsto' 0 a (Complex.ext (by simpa using ha0.symm) rfl)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact ⟨⟨by show -1 < -s; linarith [hs.2], by show -s < 0; linarith [hs.1]⟩, by show |a.im| < 2; linarith⟩

/-- **The part of the box before `v` lies in the region of the chord.** -/
theorem inner_region (hJ : Fit J) (hP : Disjoint P (J.box .free).F.box.area) (ok : ChdA J x r N₀ B₀) (F : FlankFacts J P (dep x))
    (hk : SlitA J (x.key J .redraw)) (R : RestA J x) : (J.box .free).F.box.F '' fore ⊆ (x.zoomed J .redraw).region := by
  have hL := hJ.pos
  set k := x.key J .redraw with hkd
  have hoff := fore_off hJ hP F hk R
  obtain ⟨h, hc, -, h3, h4, -⟩ := R.rest
  have hth := start_half hJ hk
  obtain ⟨z₀, -, hz₀⟩ := hth
  -- a neighbourhood of the tip in which the chord has to keep off the slit only
  set C : Set Sph := (halfᶜ ∪ ⋃ t, flk J (dep x) t) ∪ h '' Icc 0 1 with hC
  have := N11_4Wlk.Rba.finite_side
  have cC : IsClosed C := (N15_3Acc.isClosed_compl_half.union (isClosed_iUnion_of_finite fun t =>
    (arrShift J .redraw x).isClosedMap _ (isClosed_trace _))).union (isCompact_Icc.image_of_continuousOn hc).isClosed
  have htn : k.2.start ∈ J.e.near (-(4 * J.L)) := by
    obtain ⟨z, hz, e⟩ := hk.start
    exact N11_4Wlk.Rba.area_near hJ le_rfl ⟨z, hz.1, e⟩
  have htC : k.2.start ∉ C := by
    rintro ((h1 | h1) | ⟨u, hu, h1⟩)
    · exact h1 (start_half hJ hk)
    · obtain ⟨t, q, hq, e⟩ := mem_iUnion.1 h1
      have e1 : k.2.start = arrShift J .redraw x x.P.finish := by
        rw [R.tip, ← ok.tip]; rfl
      have e2 : q = x.P.finish := (arrShift J .redraw x).injective (Eq.trans e e1)
      exact ok.tip_off t (e2 ▸ hq)
    · exact h4 u hu (h1 ▸ near_sub _ (by linarith) htn)
  have hcut : arrCut J .redraw x ⊆ C ∪ k.2.trace := by
    rintro _ ⟨q, hq | hq | hq, rfl⟩
    · exact Or.inl (Or.inl (Or.inl fun h => hq ((dilationHomeo_mem_half (Real.exp_pos _) q).1 h)))
    · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, q, hq, rfl⟩)))
    · have h1 : arrShift J .redraw x q ∈ arrPath J .redraw x := mem_image_of_mem _ hq
      rw [← h3] at h1
      exact h1.elim Or.inr fun h => Or.inl (Or.inr h)
  obtain ⟨O', hO', hj⟩ := tip_local (N11_3Fin.run_cont k.2) hk.simple (z₀ := z₀) hz₀.symm cC.isOpen_compl htC
  -- a point of the region and a point of the box near the tip
  have hreg : k.2.start ∈ closure (x.zoomed J .redraw).region := by
    have h1 : (x.zoomed J .redraw).f (pt 0) = k.2.start := R.tip.symm
    rw [← h1]
    exact (ok.good.2.1.2 _ zero_mem_closure_half).mono subset_closure |>.mem_closure_image zero_mem_closure_half
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 hreg O' hO'
  obtain ⟨m, hm, hmM⟩ := mem_closure_iff_nhds.1 (tip_fore hJ hk) O' hO'
  obtain ⟨z, hz, e⟩ := chd_isComp ok
  have hsl : k.2.trace ⊆ arrCut J .redraw x := fun q hq => by
    have h1 : q ∈ arrPath J .redraw x := h3 ▸ Or.inl hq
    obtain ⟨q', hq', rfl⟩ := h1
    exact mem_image_of_mem _ (Or.inr (Or.inr hq'))
  have hyc : y ∉ arrCut J .redraw x := by
    rw [e] at hyD
    exact connectedComponentIn_subset _ _ hyD
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := hj y hy m hm (fun h => hyc (hsl h)) fun h => disjoint_left.1 hoff hmM (hsl h)
  have hEc : E ⊆ (arrCut J .redraw x)ᶜ := fun q hq h =>
    (hcut h).elim (fun h => e4 hq h) fun h => disjoint_left.1 e5 hq h
  rw [e] at hyD ⊢
  rw [connectedComponentIn_eq hyD]
  refine IsPreconnected.subset_connectedComponentIn (s := E ∪ (J.box .free).F.box.F '' fore) (IsPreconnected.union m e3 hmM e1 (fore_conn hJ))
    (Or.inl e2) (union_subset hEc fun q hq h => disjoint_left.1 hoff hq h) |>.trans' subset_union_right

end Lib.N11_4Awt
end IGBlueprint
