import IGBlueprint.Lib.N7_4FinAE
import IGBlueprint.Lib.N9_1FinWord
import IGBlueprint.Lib.N12_1FinRem

/-!
# Node 7.4: the profile seen beyond a line

`thr s q A`: the profile `q` seen in the region beyond the line `A` on the side `s`. `thr_facts`: at the
end of the exposure its walls are the remaining walls and its word is the word of the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk near seen realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N8_1Fin (ret bk)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {q : Profile}

/-- The profile beyond a line. -/
def thr (s : Side) (q : Profile) (A : Curve) : Profile :=
  ⟨fun d => if q.required d then N7_3Fin.rem d (q.wall d, bk (ret s A)) else Wall.constant 0, q.one, q.r⟩

theorem thr_req (A : Curve) (d : Side) : (thr s q A).required d ↔ q.required d := Iff.rfl

/-- The weight sum of a profile at distance `r` on the side `d`. -/
def lvl (k : ℝ) (q : Profile) (d : Side) (x : ℝ) : ℝ := if q.required d then avoid k + x else q.r

/-- **The heights of the word of a profile.** -/
theorem act_heights (hq : q.valid) (d : Side) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < d.sign * y →
    (q.actual k).heights k y = d.sign * lam k * (1 + lvl k q d ((q.wall d).val |y|)) := by
  have ho : (q.actual k).ordered := N9_1Fin.ordered_wordFor hq k id
  refine ⟨N7_3Fin.spots (q.actual k) d, Finset.finite_toSet _, fun y hy h => ?_⟩
  have h1 : d.sign * y = |y| := by
    cases d <;> simp only [Side.sign] at h ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [N7_3Fin.heights_cum ho d h (N7_3Fin.not_spot hy), h1]
  unfold lvl Profile.actual
  by_cases hr : q.required d
  · rw [ite_eq_left hr, N9_1Fin.cum_required hr (hq.1 d) k id (abs_nonneg _)]; rfl
  · rw [ite_eq_right hr, N9_1Fin.cum_free hr k id (abs_nonneg _)]

/-- **A remaining wall exists when the heights are a step function.** -/
theorem rem_spec (hk : 0 < k) {d : Side} {u : Wall} {G : SphereMap} (hG : Emb G) {b : ℝ → ℝ} (hb : Stp b)
    (h : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < d.sign * y →
      b y = d.sign * lam k * (1 + (avoid k + seen d u G y))) :
    (N7_3Fin.rem d (u, bk G)).valid ∧ (∀ i, (N7_3Fin.rem d (u, bk G)).diff i ≠ 0) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r →
        (N7_3Fin.rem d (u, bk G)).val r = seen d u G (d.sign * r) := by
  obtain ⟨J, hJ⟩ := hb
  obtain ⟨S, hS, h⟩ := h
  have hsq := N7_3Fin.sign_sq d
  have hinj : Function.Injective fun r : ℝ => d.sign * r := fun x y e => mul_left_cancel₀ (sign_ne d) e
  have hfin : ((fun r => d.sign * r) ⁻¹' (S ∪ J)).Finite := (hS.union J.finite_toSet).preimage hinj.injOn
  have hf : ∀ r ∉ hfin.toFinset, 0 < r →
      seen d u G (d.sign * r) = d.sign * b (d.sign * r) / lam k - 1 - avoid k := fun r hr h0 => by
    rw [Finite.mem_toFinset, mem_preimage, mem_union, not_or] at hr
    rw [h _ hr.1 (by rw [← mul_assoc, hsq, one_mul]; exact h0)]
    have := (lam_pos hk).ne'
    field_simp
    rw [show d.sign ^ 2 = 1 by rw [pow_two, hsq]]
    ring
  obtain ⟨v, v1, v2, -, v4⟩ := N7_3Fin.exists_wall hfin.toFinset (fun r => seen d u G (d.sign * r)) fun y hy hyJ => by
    have h1 : ∀ᶠ z in 𝓝 y, z ∉ hfin.toFinset :=
      hfin.toFinset.finite_toSet.isClosed.isOpen_compl.mem_nhds hyJ
    have h2 : ∀ᶠ z in 𝓝 y, b (d.sign * z) = b (d.sign * y) := by
      have h3 : d.sign * y ∉ J := fun hm => hyJ (by
        rw [Finite.mem_toFinset]; exact Or.inr hm)
      have h4 : Tendsto (fun z : ℝ => d.sign * z) (𝓝 y) (𝓝 (d.sign * y)) :=
        (continuous_const.mul continuous_id).continuousAt
      exact h4.eventually (hJ _ h3)
    filter_upwards [h1, h2, lt_mem_nhds hy] with z z1 z2 z3
    rw [hf z z1 z3, hf y hyJ hy, z2]
  have he : v = N7_3Fin.rem d (u, bk G) := by
    refine N7_3Fin.rem_of hG v1 v2 ?_
    have h1 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ hfin.toFinset :=
      ae_restrict_of_ae (hfin.toFinset.countable_toSet.ae_notMem volume)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with r r1 r2 using v4 r r2 r1
  rw [← he]
  exact ⟨v1, v2, _, hfin.toFinset.finite_toSet, fun r hr h0 => v4 r h0 hr⟩

theorem fin_pre {G : SphereMap} (hG : Emb G) {S : Set ℝ} (hS : S.Finite) :
    {y : ℝ | ∃ z ∈ S, G (realPt y) = realPt z}.Finite := by
  have h1 : (realPt '' S).Finite := hS.image _
  have h2 : ((fun y : ℝ => G (realPt y)) ⁻¹' (realPt '' S)).Finite :=
    h1.preimage fun x _ y _ e => realPt_inj (hG.inj (realPt_mem x) (realPt_mem y) e)
  exact h2.subset fun y ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩

/-- What holds for the values of a wall off a finite set holds for all values. -/
theorem val_all {v : Wall} {S : Set ℝ} (hS : S.Finite) {Q : ℝ → Prop} (h : ∀ r ∉ S, 0 < r → Q (v.val r))
    {r : ℝ} (hr : 0 ≤ r) : Q (v.val r) := by
  obtain ⟨z, h1, h2, h3⟩ := ((N7_3Fin.val_right v r).and ((N8_2Fin.ne_of_finite hS r).and self_mem_nhdsWithin)).exists
  rw [← h1]
  exact h z h2 (hr.trans_lt h3)

/-- The heights of the first line at the end, read in the chart of the region. -/
theorem fnl_heights (hk : ordinary k) (hq : q.valid) (hs : q.required s) {g : SphereMap} {A : Curve} {w : Word}
    (h : Fnl k s (N7_4Fin.can k (q.actual k)) g A w) {δ : ℝ} (hδ : 0 < δ)
    (hG : EqOn (ret s A) (g ∘ dilation δ) (closure half)) (hS : Side1 s A (incident A s.opp.sign)) (d : Side) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < d.sign * y →
      w.heights k (δ * y) = d.sign * lam k * (1 + lvl k q d (seen d (q.wall d) (ret s A) y)) := by
  have hE : Emb (ret s A) := hS.emb
  obtain ⟨S, hSf, hO⟩ := h.obs
  obtain ⟨T, hT, hA⟩ := act_heights (k := k) hq d
  have ho : (q.actual k).ordered := N9_1Fin.ordered_wordFor hq k id
  have hc := (can_facts hk.1 ho).2.2.1
  rw [hc] at hO
  have hv : ∀ y : ℝ, g (realPt (δ * y)) = ret s A (realPt y) := fun y => by
    rw [hG (realPt_mem y), Function.comp_apply, N17_2Chart.dilation_eq, N7_3Fin.aff_realPt, add_zero]
  have hn : ∀ y : ℝ, near s g (δ * y) ↔ near s (ret s A) y := fun y => by
    have h1 := N7_3Fin.near_aff (s := s) (f := g) (c := 0) hδ y
    rw [add_zero] at h1
    rw [← h1]
    unfold near
    refine eventually_congr (Eventually.of_forall fun x => ?_)
    rw [Function.comp_apply, N7_3Fin.aff_realPt, add_zero, hv]
  have key : ∀ y : ℝ, y ∉ {y : ℝ | ∃ z ∈ T, ret s A (realPt y) = realPt z} →
      ret s A (realPt y) ∈ d.physicalRay → near d (ret s A) y →
      (q.actual k).heights k (value (ret s A (realPt y))).re =
        d.sign * lam k * (1 + lvl k q d (seen d (q.wall d) (ret s A) y)) := fun y hy h1 h2 => by
    obtain ⟨z, hz, e⟩ := real_mem h1
    have e1 : (value (ret s A (realPt y))).re = z := by rw [e]; rfl
    unfold seen
    rw [ite_eq_left h2, e1]
    exact hA z (fun hz' => hy ⟨z, hz', e⟩) hz
  refine ⟨(fun y => δ * y) ⁻¹' S ∪ {y : ℝ | ∃ z ∈ T, ret s A (realPt y) = realPt z},
    (hSf.preimage (mul_right_injective₀ hδ.ne').injOn).union (fin_pre hE hT), fun y hy hd => ?_⟩
  rw [mem_union, not_or] at hy
  obtain ⟨o1, o2⟩ := hO _ hy.1
  rw [hv, hn] at o1 o2
  rcases (show d = s ∨ d = s.opp by cases d <;> cases s <;> simp [Side.opp]) with rfl | rfl
  · by_cases h1 : near d (ret d A) y
    · rw [o1 (Or.inr h1)]
      exact key y hy.2 h1.self_of_nhds h1
    · have h2 : ret d A (realPt y) ∉ d.opp.physicalRay := fun h3 => by
        have h4 : 0 < d.opp.sign * y := hS.of_opp h3
        rw [sign_opp] at h4
        linarith
      rw [o2 h2 h1]
      unfold seen lvl
      rw [ite_eq_right h1, ite_eq_left hs, add_zero, mul_assoc, ← bnk_eq hk.1, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  · have h1 : ret s A (realPt y) ∈ s.opp.physicalRay := hS.to_opp hd
    rw [o1 (Or.inl h1)]
    refine key y hy.2 h1 ?_
    have h2 : ∀ᶠ x in 𝓝 y, 0 < s.opp.sign * x :=
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hd)
    exact h2.mono fun x hx => hS.to_opp hx

/-- The facts on the profile beyond the whole line. -/
structure Thr (k : ℝ) (s : Side) (q : Profile) (A : Curve) : Prop where
  side : Side1 s A (incident A s.opp.sign)
  valid : (thr s q A).valid
  ends : (thr s q A).endsOK
  nz : ∀ d, q.required d → ∀ i, ((thr s q A).wall d).diff i ≠ 0
  np : ∀ r, 0 ≤ r → ((thr s q A).wall s).val r ≤ 0
  old : ∀ r, 0 ≤ r → ((thr s q A).wall s).val r = 0 ∨ ∃ r', 0 ≤ r' ∧ ((thr s q A).wall s).val r = (q.wall s).val r'
  opp : q.required s.opp → ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r →
    ((thr s q A).wall s.opp).val r = (q.wall s.opp).val |(value (ret s A (realPt (s.opp.sign * r)))).re|
  own : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r →
    ((thr s q A).wall s).val r = seen s (q.wall s) (ret s A) (s.sign * r)

theorem seen_or (d : Side) (u : Wall) (f : SphereMap) (y : ℝ) :
    seen d u f y = 0 ∨ seen d u f y = u.val |(value (f (realPt y))).re| := by
  unfold seen
  by_cases h : near d f y
  · exact Or.inr (ite_eq_left h)
  · exact Or.inl (ite_eq_right h)

/-- **The profile beyond the whole line.** -/
theorem thr_facts (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s) {g : SphereMap} {A : Curve}
    {w : Word} (h : Fnl k s (N7_4Fin.can k (q.actual k)) g A w) : Thr k s q A ∧
      ∃ δ : ℝ, 0 < δ ∧ EqOn (ret s A) (g ∘ dilation δ) (closure half) ∧
        chordal k w = (chordal k ((thr s q A).actual k)).map (fun c => c.map (dilation δ)) := by
  obtain ⟨-, hS⟩ := N7_3Fin.side1_incident h.wk h.sm h.fn
  have hE : Emb (ret s A) := hS.emb
  obtain ⟨δ, hδ, hG⟩ := h.cht
  have hH := fnl_heights hk hq hs h hδ hG hS
  have hB : Stp fun y => w.heights k (δ * y) := by
    simpa only [add_zero] using (stp_heights k w).comp hδ.ne' 0
  have hR : ∀ d, q.required d → (N7_3Fin.rem d (q.wall d, bk (ret s A))).valid ∧
      (∀ i, (N7_3Fin.rem d (q.wall d, bk (ret s A))).diff i ≠ 0) ∧ ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r →
        (N7_3Fin.rem d (q.wall d, bk (ret s A))).val r = seen d (q.wall d) (ret s A) (d.sign * r) := fun d hd => by
    refine rem_spec hk.1 hE hB ?_
    obtain ⟨S, hS, H⟩ := hH d
    refine ⟨S, hS, fun y hy h0 => (H y hy h0).trans ?_⟩
    unfold lvl
    rw [ite_eq_left hd]
  have hw : ∀ d, q.required d → (thr s q A).wall d = N7_3Fin.rem d (q.wall d, bk (ret s A)) := fun d hd =>
    ite_eq_left hd
  have hV : (thr s q A).valid := by
    refine ⟨fun d => ?_, hq.2⟩
    by_cases hd : q.required d
    · rw [hw d hd]; exact (hR d hd).1
    · rw [show (thr s q A).wall d = Wall.constant 0 from ite_eq_right hd]
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hsm : ∀ d : Side, ∀ x : ℝ, d.sign * (d.sign * x) = x := fun d x => by
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hO : ∀ d, q.required d → ∀ r, 0 ≤ r → ((thr s q A).wall d).val r = 0 ∨
      ∃ r', 0 ≤ r' ∧ ((thr s q A).wall d).val r = (q.wall d).val r' := fun d hd r hr => by
    obtain ⟨S, hS, H⟩ := (hR d hd).2.2
    rw [hw d hd]
    refine val_all hS (Q := fun x => x = 0 ∨ ∃ r', 0 ≤ r' ∧ x = (q.wall d).val r') (fun z hz h0 => ?_) hr
    rw [H z hz h0]
    exact (seen_or _ _ _ _).imp id fun h => ⟨_, abs_nonneg _, h⟩
  have hch : ∀ d : Side, Tendsto (fun r : ℝ => ret s A (realPt (d.sign * r))) (𝓝[>] 0) (𝓝 (pt 0)) := fun d => by
    have h1 : Tendsto (fun r : ℝ => realPt (d.sign * r)) (𝓝[>] 0) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => realPt_mem _⟩
      have h2 : Continuous fun r : ℝ => realPt (d.sign * r) :=
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [mul_zero, realPt_zero] at h3
    have h2 := (hE.cont (pt 0) (by rw [← realPt_zero]; exact realPt_mem 0)).tendsto.comp h1
    rwa [show ret s A (pt 0) = pt 0 from hS.ends.1] at h2
  have hct : ∀ d : Side, Tendsto (fun r : ℝ => ret s A (realPt (d.sign * r))) atTop (𝓝 pole) := fun d => by
    have h1 : Tendsto (fun r : ℝ => realPt (d.sign * r)) atTop (𝓝[closure half] pole) := by
      have h2 : (fun r : ℝ => |d.sign * r|) = fun r => |r| := by
        funext r; cases d <;> simp [Side.sign]
      have h3 : Tendsto (fun r : ℝ => |d.sign * r|) atTop atTop := by rw [h2]; exact tendsto_abs_atTop_atTop
      have h4 : Tendsto realPt (map (fun r : ℝ => d.sign * r) atTop) (𝓝 pole) :=
        N9_3Fin.tendsto_realPt (tendsto_map'_iff.2 h3)
      exact tendsto_nhdsWithin_iff.2 ⟨tendsto_map'_iff.1 h4, Eventually.of_forall fun x => realPt_mem _⟩
    have h2 := (hE.cont pole N17_2Chart.pole_mem).tendsto.comp h1
    rwa [show ret s A pole = pole from hS.ends.2] at h2
  have hEn : (thr s q A).endsOK := fun d hd => by
    have hd : q.required d := hd
    obtain ⟨S, hSf, H⟩ := (hR d hd).2.2
    obtain ⟨e1, e2⟩ := he d hd
    rw [hw d hd]
    constructor
    · have h1 := (hch d).eventually (N12_1Fin.val_small (q.wall d) (hq.1 d))
      obtain ⟨z, h2, h3, h4, h5⟩ := (h1.and ((N7_3Fin.val_right (N7_3Fin.rem d (q.wall d, bk (ret s A))) 0).and
        ((N8_2Fin.ne_of_finite hSf 0).and self_mem_nhdsWithin))).exists
      rw [← N8_1Fin.val_zero (hR d hd).1, ← h3, H z h4 h5]
      rcases seen_or d (q.wall d) (ret s A) (d.sign * z) with h | h
      · rw [h]
      · rw [h, h2]; exact e1
    · have h1 := (hct d).eventually (N12_1Fin.val_large (q.wall d))
      have h6 : ∀ᶠ r : ℝ in atTop, r ∉ S := by
        obtain ⟨b, hb⟩ := hSf.bddAbove
        filter_upwards [eventually_gt_atTop b] with r hr hrS using absurd (hb hrS) (not_le.2 hr)
      have h7 : ∀ᶠ r : ℝ in atTop, (N7_3Fin.rem d (q.wall d, bk (ret s A))).val r =
          (N7_3Fin.rem d (q.wall d, bk (ret s A))).top := by
        have h8 : Tendsto (fun r : ℝ => realPt r) atTop (𝓝 pole) :=
          N9_3Fin.tendsto_realPt tendsto_abs_atTop_atTop
        filter_upwards [h8.eventually (N12_1Fin.val_large _), eventually_ge_atTop 0] with r hr h0
        have := hr r rfl
        rwa [show |(value (realPt r)).re| = r from abs_of_nonneg h0] at this
      obtain ⟨z, h2, h3, h4, h5⟩ := (h1.and (h7.and (h6.and (eventually_gt_atTop 0)))).exists
      rw [← h3, H z h4 h5]
      rcases seen_or d (q.wall d) (ret s A) (d.sign * z) with h | h
      · rw [h]
      · by_cases hn : near d (ret s A) (d.sign * z)
        · obtain ⟨x, -, hx⟩ := real_mem hn.self_of_nhds
          rw [h, h2 x hx]; exact e2
        · unfold seen; rw [ite_eq_right hn]
  refine ⟨⟨hS, hV, hEn, fun d hd => by rw [hw d hd]; exact (hR d hd).2.1, fun r hr => ?_, hO s hs, fun hd => ?_,
    by rw [hw s hs]; exact (hR s hs).2.2⟩, δ, hδ, hG, ?_⟩
  · obtain ⟨S, hSf, H⟩ := (hR s hs).2.2
    obtain ⟨T, hT, H'⟩ := hH s
    obtain ⟨U, hU, H''⟩ := h.neg
    have hinj : ∀ c : ℝ, c ≠ 0 → Function.Injective fun r : ℝ => c * r := fun c hc => mul_right_injective₀ hc
    rw [hw s hs]
    refine val_all ((hSf.union (hT.preimage (hinj _ (sign_ne s)).injOn)).union
      ((hU.preimage (hinj _ hδ.ne').injOn).preimage (hinj _ (sign_ne s)).injOn)) (Q := fun x => x ≤ 0)
      (fun z hz h0 => ?_) hr
    simp only [mem_union, not_or, mem_preimage] at hz
    rw [H z hz.1.1 h0]
    have h1 := H' _ hz.1.2 (by rw [hsm]; exact h0)
    have h2 := H'' _ hz.2 (by rw [mul_left_comm, hsm]; exact mul_pos hδ h0)
    unfold lvl at h1
    rw [ite_eq_left hs] at h1
    rw [h1, mul_assoc, hsm] at h2
    have := le_of_mul_le_mul_left h2 (lam_pos hk.1)
    linarith
  · obtain ⟨S, hSf, H⟩ := (hR s.opp hd).2.2
    refine ⟨S, hSf, fun r hr h0 => ?_⟩
    rw [hw _ hd, H r hr h0]
    have h1 : near s.opp (ret s A) (s.opp.sign * r) := by
      have h2 : ∀ᶠ x in 𝓝 (s.opp.sign * r), 0 < s.opp.sign * x :=
        (continuous_const.mul continuous_id).continuousAt.eventually 
          (lt_mem_nhds (show 0 < s.opp.sign * (s.opp.sign * r) by rw [hsm]; exact h0))
      exact h2.mono fun x hx => hS.to_opp hx
    unfold seen
    rw [ite_eq_left h1]
  · have ho : ((thr s q A).actual k).ordered := N9_1Fin.ordered_wordFor hV k id
    have hA : Aeq (((thr s q A).actual k).heights k) fun y => w.heights k (δ * y + 0) := by
      obtain ⟨T₁, t1, a1⟩ := act_heights (k := k) hV .left
      obtain ⟨T₂, t2, a2⟩ := act_heights (k := k) hV .right
      obtain ⟨U₁, u1, b1⟩ := hH .left
      obtain ⟨U₂, u2, b2⟩ := hH .right
      have hx : ∀ d : Side, ∃ V : Set ℝ, V.Finite ∧ ∀ y ∉ V, 0 < d.sign * y →
          lvl k (thr s q A) d (((thr s q A).wall d).val |y|) = lvl k q d (seen d (q.wall d) (ret s A) y) := fun d => by
        by_cases hd : q.required d
        · obtain ⟨S, hSf, H⟩ := (hR d hd).2.2
          have hi : Function.Injective fun r : ℝ => d.sign * r := mul_right_injective₀ (sign_ne d)
          refine ⟨(fun r => d.sign * r) ⁻¹' S, hSf.preimage hi.injOn, fun y hy h0 => ?_⟩
          have h1 : |y| = d.sign * y := by
            cases d <;> simp only [Side.sign] at h0 ⊢
            · rw [abs_of_neg (by linarith)]; ring
            · rw [abs_of_pos (by linarith)]; ring
          rw [h1, hw d hd, H _ hy h0, hsm]
          unfold lvl
          rw [ite_eq_left hd, ite_eq_left ((thr_req A d).2 hd)]
        · refine ⟨∅, finite_empty, fun y _ _ => ?_⟩
          unfold lvl
          rw [ite_eq_right hd, ite_eq_right fun h => hd ((thr_req A d).1 h)]; rfl
      obtain ⟨V₁, v1, c1⟩ := hx .left
      obtain ⟨V₂, v2, c2⟩ := hx .right
      refine ⟨((T₁ ∪ T₂) ∪ (U₁ ∪ U₂)) ∪ ((V₁ ∪ V₂) ∪ {0}), ((t1.union t2).union (u1.union u2)).union
        ((v1.union v2).union (finite_singleton 0)), fun y hy => ?_⟩
      simp only [mem_union, mem_singleton_iff, not_or] at hy
      obtain ⟨⟨⟨y1, y2⟩, y3, y4⟩, ⟨y5, y6⟩, y0⟩ := hy
      show ((thr s q A).actual k).heights k y = w.heights k (δ * y + 0)
      rw [add_zero]
      rcases lt_or_gt_of_ne y0 with h0 | h0
      · have h1 : 0 < Side.left.sign * y := by simp only [Side.sign]; linarith
        rw [a1 y y1 h1, b1 y y3 h1, c1 y y5 h1]
      · have h1 : 0 < Side.right.sign * y := by simp only [Side.sign]; linarith
        rw [a2 y y2 h1, b2 y y4 h1, c2 y y6 h1]
    have h1 := (wdOf_dil hk.1 (stp_heights k w) (stp_heights k _) hδ hA (x := 0) (x' := 0) (by ring)).1
    rw [← can_eq, ← can_eq, (can_facts hk.1 h.rdy.1).1, (can_facts hk.1 ho).1] at h1
    exact h1

end IGBlueprint.Lib.N7_4Fin
