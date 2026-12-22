import IGBlueprint.Lib.N7_3FinWall

/-!
# Node 7.3: the end of a pass

`pass_end`: the arc, the retained pocket and the remaining wall of a pass whose arc ends with a
last piece, from the walk before that piece and the boundary values that are read in its chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

theorem map_sign_nhds (s : Side) (r : ℝ) : map (fun a => s.sign * a) (𝓝 r) = 𝓝 (s.sign * r) :=
  (Homeomorph.mulLeft₀ s.sign (sign_ne s)).map_nhds_eq r

theorem exposed_eq (p : Pass) (r : ℝ) :
    p.exposed r = seen p.side p.data p.retained.chart (p.side.sign * r) := by
  unfold Pass.exposed seen
  have h : p.original r ↔ near p.side p.retained.chart (p.side.sign * r) := by
    unfold Pass.original near
    rw [← map_sign_nhds, eventually_map]
  exact if_congr h rfl rfl

theorem seen_congr {s : Side} {u : Wall} {f g : SphereMap} (h : EqOn f g (closure half)) (y : ℝ) :
    seen s u f y = seen s u g y := by
  unfold seen near
  simp only [h (realPt_mem _)]

theorem val_right (u : Wall) (x : ℝ) : ∀ᶠ z in 𝓝[>] x, u.val z = u.val x := by
  have h : ∀ l : Marks, ∀ᶠ z in 𝓝[>] x, (l.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (l.map fun m => if m.1 ≤ x then m.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      have h1 : ∀ᶠ z in 𝓝[>] x, (m.1 ≤ z ↔ m.1 ≤ x) := by
        by_cases hm : m.1 ≤ x
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨fun _ => hm, fun _ => hm.trans (le_of_lt hz)⟩
        · have := nhdsWithin_le_nhds (s := Ioi x) (gt_mem_nhds (not_le.1 hm))
          filter_upwards [this] with z hz
          exact ⟨fun h => absurd h (not_le.2 hz), fun h => absurd h hm⟩
      filter_upwards [ih, h1] with z hz hz'
      simp only [List.map_cons, List.sum_cons, hz]
      rw [if_congr hz' rfl rfl]
  filter_upwards [h u.steps] with z hz
  rw [val_eq, val_eq, hz]

/-- An almost sure closed statement about a wall holds everywhere. -/
theorem val_of_ae {u : Wall} {p : ℝ → Prop}
    (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p (u.val r)) {x : ℝ} (hx : 0 ≤ x) : p (u.val x) := by
  obtain ⟨b, hb, hbv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (val_right u x)
  have h1 : (volume.restrict (Ioi (0 : ℝ))) (Ioo x b) ≠ 0 := by
    have h2 : Ioo x b ⊆ Ioi 0 := fun z hz => lt_of_le_of_lt hx hz.1
    rw [Measure.restrict_eq_self _ h2, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne'
  obtain ⟨z, hz, hz'⟩ := ((frequently_ae_mem_iff.2 h1).and_eventually h).exists
  rwa [hbv hz] at hz'

theorem finite_steps (u : Wall) : {y : ℝ | ∃ m ∈ u.steps, m.1 = |y|}.Finite := by
  have h : {y : ℝ | ∃ m ∈ u.steps, m.1 = |y|} ⊆
      ((u.steps.map Prod.fst).toFinset ∪ (u.steps.map fun m => -m.1).toFinset : Set ℝ) := by
    rintro y ⟨m, hm, e⟩
    rcases abs_choice y with h | h
    · exact Or.inl (by simpa using ⟨m.2, by rw [← h, ← e]; exact hm⟩)
    · exact Or.inr (by simpa using ⟨m.1, ⟨m.2, hm⟩, by rw [e, h, neg_neg]⟩)
  exact (Set.Finite.union (Finset.finite_toSet _) (Finset.finite_toSet _)).subset h

/-- Two walls whose values agree almost everywhere have the same values. -/
theorem val_eq_of_ae {u w : Wall} {g : ℝ → ℝ}
    (hu : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = g r)
    (hw : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = g r) {x : ℝ} (hx : 0 ≤ x) :
    u.val x = w.val x := by
  obtain ⟨b, hb, hbv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((val_right u x).and (val_right w x))
  have h1 : (volume.restrict (Ioi (0 : ℝ))) (Ioo x b) ≠ 0 := by
    have h2 : Ioo x b ⊆ Ioi 0 := fun z hz => lt_of_le_of_lt hx hz.1
    rw [Measure.restrict_eq_self _ h2, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne'
  obtain ⟨z, hz, hz1, hz2⟩ := ((frequently_ae_mem_iff.2 h1).and_eventually (hu.and hw)).exists
  rw [← (hbv hz).1, ← (hbv hz).2, hz1, hz2]

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := by
  rw [lam_eq]
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

theorem pass_end {p : Pass} (hk : 0 < p.k) {f θ : SphereMap} {P c : Curve}
    (h : Trav p.side f P) (hl : Last p.side θ c) (harc : p.arc = P.join (c.map f))
    {B : ℝ → ℝ} {J : Finset ℝ} (hJ : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, B z = B y)
    (hB : Hgt p.k p.side p.data (f ∘ θ) B)
    (hneg : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (f ∘ θ) (realPt y) ∉ p.side.opp.physicalRay →
      seen p.side p.data (f ∘ θ) y ≤ 0) :
    halfChord p.arc ∧ p.arc.Simple ∧ Disjoint p.arc.trace p.side.opp.physicalRay ∧
      p.retained.ofChord p.arc ∧ p.retained.base = p.side.opp.physicalRay ∧
      p.describes p.remaining ∧ (∀ x, 0 ≤ x → p.remaining.val x ≤ 0) ∧
      N9_8.ispec p.arc p.side.opp.sign p.retained ∧ Side1 p.side p.arc p.retained ∧
      ∃ a c : ℝ, 0 < a ∧ p.side.sign * c ≤ 0 ∧
        EqOn p.retained.chart (f ∘ θ ∘ aff a c) (closure half) ∧
        ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
          (passWord p.k p.side p.remaining).heights p.k y = B (a * y + c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.ext hl.walk hl.simple
  rw [hl.fin, h.emb.inf] at h3
  rw [← harc] at h1 h2 h3 h4
  obtain ⟨hsp, hr⟩ := side1_incident h2 h1 h3
  change N9_8.ispec p.arc p.side.opp.sign p.retained at hsp
  change Side1 p.side p.arc p.retained at hr
  have hr' : Side1 p.side (P.join (c.map f)) p.retained := harc ▸ hr
  obtain ⟨a, d, ha, hd, he⟩ := retained_chart h hl hr'
  have hF : Hgt p.k p.side p.data ((f ∘ θ) ∘ aff a d) fun y => B (a * y + d) := by
    obtain ⟨S, hS, hS'⟩ := hneg
    exact hB.aff ha ⟨S, hS, fun z hz _ _ hn => hS' z hz hn⟩
  obtain ⟨S, hS, hSB⟩ := hF
  obtain ⟨S', hS', hSn⟩ := hneg
  have hse : ∀ y, seen p.side p.data p.retained.chart y =
      seen p.side p.data ((f ∘ θ) ∘ aff a d) y := fun y => seen_congr he y
  have hla : p.side.sign * lam p.k ≠ 0 := mul_ne_zero (sign_ne _) (lam_pos hk).ne'
  -- the exposed values
  have hexp : ∀ r, 0 < r → p.side.sign * r ∉ S →
      B (a * (p.side.sign * r) + d) = p.side.sign * lam p.k * (p.exposed r - 1) := by
    intro r hr0 hrS
    have h5 : ((f ∘ θ) ∘ aff a d) (realPt (p.side.sign * r)) ∉ p.side.opp.physicalRay := by
      intro hm
      have h6 : 0 ≤ p.side.sign * (p.side.sign * r) := by
        rw [← mul_assoc, sign_sq, one_mul]
        exact hr0.le
      have h7 := hr.right h6
      rw [he (realPt_mem _)] at h7
      exact disjoint_left.1 hr.walk.off h7 hm
    rw [exposed_eq, hse]
    exact (hSB _ hrS).2.1 h5
  have hneg' : ∀ r, 0 < r → a * (p.side.sign * r) + d ∉ S' → p.exposed r ≤ 0 := by
    intro r hr0 hrS
    rw [exposed_eq, hse, seen_aff ha]
    refine hSn _ hrS fun hm => ?_
    have h6 : 0 ≤ p.side.sign * (p.side.sign * r) := by
      rw [← mul_assoc, sign_sq, one_mul]
      exact hr0.le
    have h7 := hr.right h6
    rw [he (realPt_mem _)] at h7
    refine disjoint_left.1 hr.walk.off h7 ?_
    show (f ∘ θ) (aff a d (realPt _)) ∈ _
    rwa [aff_realPt]
  -- the remaining wall
  set G : ℝ → ℝ := fun r => 1 + B (a * (p.side.sign * r) + d) / (p.side.sign * lam p.k) with hG
  set e : ℝ → ℝ := fun r => a * (p.side.sign * r) + d with hedef
  have hei : Function.Injective e := fun x y hxy => by
    simp only [hedef] at hxy
    exact mul_left_cancel₀ (sign_ne p.side) (mul_left_cancel₀ ha.ne' (add_right_cancel hxy))
  have hec : Continuous e := by fun_prop
  have hJf : (e ⁻¹' (J : Set ℝ)).Finite := J.finite_toSet.preimage hei.injOn
  have hGe : ∀ r, 0 < r → p.side.sign * r ∉ S → G r = p.exposed r := by
    intro r hr0 hrS
    simp only [hG]
    rw [hexp r hr0 hrS, mul_div_cancel_left₀ _ hla]
    ring
  obtain ⟨w, hw1, hw2, -, hw4⟩ := exists_wall hJf.toFinset G (by
    intro y _ hy
    have h5 : e y ∉ J := by simpa using hy
    have h6 := hec.continuousAt.eventually (hJ (e y) h5)
    filter_upwards [h6] with z hz
    simp only [hG]
    rw [show a * (p.side.sign * z) + d = e z from rfl, hz])
  have hSf : ((fun r : ℝ => p.side.sign * r) ⁻¹' S).Finite :=
    hS.preimage fun x _ y _ hxy => mul_left_cancel₀ (sign_ne p.side) hxy
  have hSf' : (e ⁻¹' S').Finite := hS'.preimage hei.injOn
  have hdes : p.describes w := by
    refine ⟨hw1, hw2, ?_⟩
    have h5 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ e ⁻¹' (J : Set ℝ) ∪
        (fun r : ℝ => p.side.sign * r) ⁻¹' S :=
      measure_eq_zero_iff_ae_notMem.1 ((hJf.union hSf).measure_zero _)
    filter_upwards [ae_restrict_of_ae h5, ae_restrict_mem measurableSet_Ioi] with r hr1 hr2
    rw [mem_union, not_or] at hr1
    rw [hw4 r hr2 (by simpa using hr1.1), hGe r hr2 hr1.2]
  have hrem : p.describes p.remaining := Classical.epsilon_spec ⟨w, hdes⟩
  have hle : ∀ x, 0 ≤ x → p.remaining.val x ≤ 0 := by
    intro x hx
    refine val_of_ae (p := fun v => v ≤ 0) ?_ hx
    have h5 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ e ⁻¹' S' :=
      measure_eq_zero_iff_ae_notMem.1 (hSf'.measure_zero _)
    filter_upwards [hrem.2.2, ae_restrict_of_ae h5, ae_restrict_mem measurableSet_Ioi]
      with r hr1 hr2 hr3
    rw [hr1]
    exact hneg' r hr3 hr2
  refine ⟨⟨h2.start, h3, h2.sub⟩, h1, h2.off, hr.chord, hr.base, hrem, hle, hsp, hr, a, d, ha, hd,
    he, ?_⟩
  -- the word of the remaining wall
  refine ⟨insert 0 ({y | ∃ m ∈ p.remaining.steps, m.1 = |y|} ∪ S ∪
    {y | ∃ m ∈ w.steps, m.1 = |y|} ∪ (fun y => a * y + d) ⁻¹' (J : Set ℝ)),
    ((((finite_steps _).union hS).union (finite_steps _)).union
      (finite_aff ha J.finite_toSet)).insert 0, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨hy0, ⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hy
  obtain ⟨h5, h6⟩ := passWord_heights (k := p.k) (s := p.side) hrem.1 hy0
    fun m hm e => hy1 ⟨m, hm, e⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne p.side) hy0) with hs | hs
  · rw [h6 hs]
    refine ((hSB y hy2).1 ?_).symm
    rw [show ((f ∘ θ) ∘ aff a d) (realPt y) = p.retained.chart (realPt y) from
      (he (realPt_mem y)).symm]
    have h7 : p.retained.chart (realPt y) ∈ p.retained.base :=
      ⟨_, ⟨y, by rw [hr.side]; show 0 < p.side.opp.sign * y; rw [sign_opp]; linarith, rfl⟩, rfl⟩
    rwa [hr.base] at h7
  · have h7 : p.side.sign * |y| = y := by
      cases hside : p.side
      · rw [hside] at hs
        simp only [Side.sign, neg_mul, one_mul] at hs ⊢
        rw [abs_of_neg (by linarith), neg_neg]
      · rw [hside] at hs
        simp only [Side.sign, one_mul] at hs ⊢
        exact abs_of_pos hs
    have h8 : 0 < |y| := abs_pos.2 hy0
    have h9 : p.remaining.val |y| = w.val |y| :=
      val_eq_of_ae hrem.2.2 hdes.2.2 h8.le
    have h10 : w.val |y| = G |y| := hw4 _ h8 (by simpa [hedef, h7] using hy4)
    rw [h5 hs, h9, h10, hGe _ h8 (by rwa [h7])]
    have h11 := hexp |y| h8 (by rwa [h7])
    rw [h7] at h11
    exact h11.symm

end IGBlueprint.Lib.N7_3Fin
