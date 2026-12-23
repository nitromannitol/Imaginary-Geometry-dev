import IGBlueprint.Lib.N79_1FogeoInn

/-!
# `GeoStep` of 79.1, part 9: before the last closing point the second line is not outside the stub

`trap`: a line between two lines which meet it at one point; a connected set which avoids both lines up to this point and contains a later point of the
middle line contains no earlier point of it. `late_out`: the case of the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N54_2Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {a b c f g : ℝ → ℂ}

/-- `f` up to the time `s`, then `g` from the time `r`. -/
def jn (f g : ℝ → ℂ) (s r t : ℝ) : ℂ := if t ≤ s then f t else g (t - s + r)

theorem jn_proper (hf : ProperLine f) (hg : ProperLine g) {s r : ℝ} (h : f s = g r) (hd : ∀ t < s, ∀ r' > r, f t ≠ g r') :
    ProperLine (jn f g s r) where
  cont := Continuous.if_le hf.cont (hg.cont.comp (by fun_prop)) continuous_id continuous_const fun x hx => by
    subst hx; simpa using h
  inj := by
    have key : ∀ x y, x ≤ s → s < y → f x ≠ g (y - s + r) := fun x y hx hy he => by
      rcases hx.lt_or_eq with h1 | h1
      · exact hd x h1 _ (by linarith) he
      · rw [h1, h] at he; have := hg.inj he; linarith
    intro x y hxy
    unfold jn at hxy
    by_cases hx : x ≤ s <;> by_cases hy : y ≤ s
    · rw [ite_eq_left hx, ite_eq_left hy] at hxy; exact hf.inj hxy
    · rw [ite_eq_left hx, ite_eq_right hy] at hxy; exact (key x y hx (not_le.1 hy) hxy).elim
    · rw [ite_eq_right hx, ite_eq_left hy] at hxy; exact (key y x hy (not_le.1 hx) hxy.symm).elim
    · rw [ite_eq_right hx, ite_eq_right hy] at hxy; have := hg.inj hxy; linarith
  lo := hf.lo.congr' (by filter_upwards [eventually_le_atBot s] with t ht; simp only [Function.comp, jn]; rw [ite_eq_left ht])
  hi := by
    have h1 : Tendsto (fun t : ℝ => t - s + r) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ (-s) tendsto_id)
    refine (hg.hi.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    simp only [Function.comp, jn]; rw [ite_eq_right (not_le.2 ht)]

theorem jn_range {s r t : ℝ} : (∃ x ≤ s, f x = jn f g s r t) ∨ ∃ x > r, g x = jn f g s r t := by
  by_cases h : t ≤ s
  · exact Or.inl ⟨t, h, by unfold jn; rw [ite_eq_left h]⟩
  · exact Or.inr ⟨t - s + r, by linarith [not_le.1 h], by unfold jn; rw [ite_eq_right h]⟩

theorem jn_tail {s r x : ℝ} (hx : r < x) : g x ∈ range (jn f g s r) :=
  ⟨x - r + s, by unfold jn; rw [ite_eq_right (by linarith)]; congr 1; ring⟩

theorem closed_past (hf : ProperLine f) (s : ℝ) : IsClosed (f '' Iic s) := by
  have h1 := sheets_closed hf {0} (isClosed_Iic (a := s))
  convert h1 using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨0, rfl, x, hx, deck0 _⟩
  · rintro ⟨j, hj, x, hx, rfl⟩
    have hj : j = 0 := hj
    exact ⟨x, hx, by rw [hj, deck0]⟩

/-- Near a later point of `g`, the points of one open side of `g` are on the same side of the joined line. -/
theorem jn_near {F : Flattening} (hF : Straight F g) (hf : ProperLine f) (hg : ProperLine g) {s r x : ℝ} (hj : ProperLine (jn f g s r)) (hx : r < x)
    (h0 : g x ∉ f '' Iic s) :
    ∃ U ∈ 𝓝 (g x), (∀ z ∈ U, (F.F z).im = 0 → z ∈ range (jn f g s r)) ∧
      (downSet (jn f g s r) ⊆ downSet g → ∀ z ∈ U, (F.F z).im < 0 → z ∈ downSet (jn f g s r)) ∧
      (upSet (jn f g s r) ⊆ upSet g → ∀ z ∈ U, 0 < (F.F z).im → z ∈ upSet (jn f g s r)) := by
  set J := jn f g s r with hJ
  have h1 : g x ∉ g '' Iic r := by rintro ⟨y, hy, he⟩; have := hg.inj he; have hy : y ≤ r := hy; linarith
  have hop : IsOpen ((f '' Iic s ∪ g '' Iic r)ᶜ) := ((closed_past hf s).union (closed_past hg r)).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (F.F.symm.continuous.isOpen_preimage _ hop) (F.F (g x)) (by
    show F.F.symm (F.F (g x)) ∈ (f '' Iic s ∪ g '' Iic r)ᶜ
    rw [F.F.symm_apply_apply]; exact fun h => h.elim h0 h1)
  have hin : ∀ z, F.F z ∈ ball (F.F (g x)) ε → z ∉ f '' Iic s ∧ z ∉ g '' Iic r := fun z hz => by
    have h2 := hball hz
    have h3 : F.F.symm (F.F z) ∈ (f '' Iic s ∪ g '' Iic r)ᶜ := h2
    rw [F.F.symm_apply_apply] at h3
    exact ⟨fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩
  have hU : F.F ⁻¹' ball (F.F (g x)) ε ∈ 𝓝 (g x) := F.F.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  have hreal : ∀ z ∈ range J, F.F z ∈ ball (F.F (g x)) ε → (F.F z).im = 0 := by
    rintro _ ⟨t, rfl⟩ hz
    rcases jn_range (f := f) (g := g) (s := s) (r := r) (t := t) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · exact ((hin _ hz).1 ⟨y, hy, he⟩).elim
    · rw [hJ, ← he]; exact hF.real y
  obtain ⟨hJU, hJD, hJd, hJc, -, -, -, -, hJr⟩ := hj.sides'
  have hxJ : g x ∈ range J := jn_tail hx
  have hconn : ∀ T : Set ℂ, Convex ℝ T → IsPreconnected (F.F ⁻¹' (ball (F.F (g x)) ε ∩ T)) := fun T hT => by
    rw [← F.F.image_symm]
    exact ((convex_ball _ _).inter hT).isPreconnected.image _ F.F.symm.continuous.continuousOn
  refine ⟨_, hU, fun z hz h2 => ?_, fun hs z hz h2 => ?_, fun hs z hz h2 => ?_⟩
  · obtain ⟨y, rfl⟩ := (hF.mem_range hg).1 h2
    exact jn_tail (not_le.1 fun hy => (hin _ hz).2 ⟨y, hy, rfl⟩)
  · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (hJr hxJ).2 _ hU
    suffices h3 : F.F ⁻¹' (ball (F.F (g x)) ε ∩ {w | w.im < 0}) ⊆ downSet J from h3 ⟨hz, h2⟩
    refine (hconn {w | w.im < 0} (convex_halfSpace_im_lt 0)).subset_right_of_subset_union hJU hJD hJd ?_ ⟨w, ⟨hw1, (hF.down w).2 (hs hw2)⟩, hw2⟩
    intro y hy
    rw [hJc]
    intro hr
    exact (show (F.F y).im < 0 from hy.2).ne (hreal y hr hy.1)
  · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (hJr hxJ).1 _ hU
    suffices h3 : F.F ⁻¹' (ball (F.F (g x)) ε ∩ {w | 0 < w.im}) ⊆ upSet J from h3 ⟨hz, h2⟩
    refine (hconn {w | 0 < w.im} (convex_halfSpace_im_gt 0)).subset_left_of_subset_union hJU hJD hJd ?_ ⟨w, ⟨hw1, (hF.up w).2 (hs hw2)⟩, hw2⟩
    intro y hy
    rw [hJc]
    intro hr
    exact (show 0 < (F.F y).im from hy.2).ne' (hreal y hr hy.1)

/-- **The trap.** -/
theorem trap (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c) (hab : Below a b) (hbc : Below b c) {s s' r₀ : ℝ}
    (hs : a s = b r₀) (hs' : c s' = b r₀) {P : Set ℂ} (hP : IsPreconnected P) (hPa : ∀ t ≤ s, a t ∉ P) (hPc : ∀ t ≤ s', c t ∉ P)
    {R u : ℝ} (hR : r₀ < R) (hRP : b R ∈ P) (hu : u < r₀) : b u ∉ P := by
  intro huP
  obtain ⟨F, hF⟩ := exists_global hb
  have hA : ProperLine (jn a b s r₀) := jn_proper ha hb hs fun t ht r' hr' he =>
    absurd ((contact_real ha hb hab he hs).1 ht) (by linarith)
  have hC : ProperLine (jn c b s' r₀) := jn_proper hc hb hs' fun t ht r' hr' he =>
    absurd ((contact_real hb hc hbc he.symm hs'.symm).2 ht) (by linarith)
  have hAb : Below (jn a b s r₀) b := below_of_down hA hb (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_downSet hb]
    rcases jn_range (f := a) (g := b) (s := s) (r := r₀) (t := t) with ⟨y, -, he⟩ | ⟨y, -, he⟩ <;> rw [← he]
    · exact hab.down ha y
    · exact (range_notMem_sides hb y).1)
  have hbC : Below b (jn c b s' r₀) := below_of_up hb hC (by
    rintro _ ⟨t, rfl⟩
    rw [mem_closure_upSet hb]
    rcases jn_range (f := c) (g := b) (s := s') (r := r₀) (t := t) with ⟨y, -, he⟩ | ⟨y, -, he⟩ <;> rw [← he]
    · exact hbc.up hc y
    · exact (range_notMem_sides hb y).2)
  set U₁ := upSet (jn a b s r₀) ∩ downSet (jn c b s' r₀) with hU₁
  have hop : IsOpen U₁ := hA.sides'.1.inter hC.sides'.2.1
  -- the closure of the pocket in `P`
  have hcl : ∀ z ∈ P, z ∈ closure U₁ → z ∈ U₁ := by
    intro z hz hzc
    have key : ∀ x > r₀, z ≠ b x := by
      rintro x hx rfl
      obtain ⟨V, hV, v0, v1, -⟩ := jn_near hF ha hb hA hx (by rintro ⟨t, ht, he⟩; exact hPa t ht (he ▸ hz))
      obtain ⟨V', hV', -, -, v2⟩ := jn_near hF hc hb hC hx (by rintro ⟨t, ht, he⟩; exact hPc t ht (he ▸ hz))
      obtain ⟨w, ⟨w1, w2⟩, w3, w4⟩ := mem_closure_iff_nhds.1 hzc _ (inter_mem hV hV')
      rcases lt_trichotomy (F.F w).im 0 with h1 | h1 | h1
      · exact Set.disjoint_left.1 hA.sides'.2.2.1 w3 (v1 hAb.1 w w1 h1)
      · obtain ⟨t, rfl⟩ := v0 w w1 h1
        exact (range_notMem_sides hA t).1 w3
      · exact Set.disjoint_left.1 hC.sides'.2.2.1 (v2 hbC.2 w w2 h1) w4
    have h1 : z ∉ downSet (jn a b s r₀) := (mem_closure_upSet hA).1 (closure_mono inter_subset_left hzc)
    have h2 : z ∉ upSet (jn c b s' r₀) := (mem_closure_downSet hC).1 (closure_mono inter_subset_right hzc)
    constructor
    · by_contra h3
      obtain ⟨t, rfl⟩ := mem_range_of_notMem hA h3 h1
      rcases jn_range (f := a) (g := b) (s := s) (r := r₀) (t := t) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · exact hPa y hy (he ▸ hz)
      · exact key y hy he.symm
    · by_contra h3
      obtain ⟨t, rfl⟩ := mem_range_of_notMem hC h2 h3
      rcases jn_range (f := c) (g := b) (s := s') (r := r₀) (t := t) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · exact hPc y hy (he ▸ hz)
      · exact key y hy he.symm
  have hnot : ∀ {x : ℝ}, r₀ < x → ∀ y ≤ r₀, b x ≠ b y := fun hx y hy he => by have := hb.inj he; linarith
  have huU : b u ∈ U₁ := by
    constructor
    · by_contra h3
      obtain ⟨t, ht⟩ := mem_range_of_notMem hA h3 (hAb.up hb u)
      rcases jn_range (f := a) (g := b) (s := s) (r := r₀) (t := t) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · exact hPa y hy (by rw [he, ht]; exact huP)
      · exact hnot hy u hu.le (he.trans ht)
    · by_contra h3
      obtain ⟨t, ht⟩ := mem_range_of_notMem hC (hbC.down hb u) h3
      rcases jn_range (f := c) (g := b) (s := s') (r := r₀) (t := t) with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · exact hPc y hy (by rw [he, ht]; exact huP)
      · exact hnot hy u hu.le (he.trans ht)
  have h5 : P ⊆ U₁ := hP.subset_left_of_subset_union hop isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => by
      by_cases h : z ∈ closure U₁
      · exact Or.inl (hcl z hz h)
      · exact Or.inr h) ⟨_, huP, huU⟩
  obtain ⟨t, ht⟩ := jn_tail (f := a) (g := b) (s := s) hR
  exact (range_notMem_sides hA t).1 (by rw [ht]; exact (h5 hRP).1)

variable {e : PlaneRay}

theorem Dm_conn (hg : e.generated) : IsPreconnected (Dm e) := by
  have h1 : Dm e = Psi e 1 '' H := by
    ext w; constructor
    · exact fun hw => ⟨_, (psi_mem hg hw).1, (psi_mem hg hw).2⟩
    · rintro ⟨y, hy, rfl⟩; exact mem_Dm hg hy
  rw [h1]
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ (Psi_diff hg 1).continuousOn

/-- **Before a closing point the second line is not outside the stub.** -/
theorem late_out (he : Fine e) (h : Mid e.tipLog b) {r₀ u : ℝ} (hc : Closing e.tipLog b r₀) (hu : u ≤ r₀) : b u ∉ Dm e := by
  obtain ⟨s, hs, s', hs', h1, h2⟩ := hc
  have hout : ∀ j : ℤ, ∀ t ≤ (1 : ℝ), deck j (e.tipLog t) ∉ Dm e := fun j t ht hD => not_trace hD (on_trace he ht rfl)
  rcases hu.lt_or_eq with h3 | h3
  · obtain ⟨R, hR, hR'⟩ : ∃ R > r₀, 3 < (b R).re := ((eventually_gt_atTop r₀).and (h.lb.hi.eventually (eventually_gt_atTop 3))).exists
    exact trap h.la h.lb (h.da 1) h.lo h.hi h1 h2 (Dm_conn he.gen) (fun t ht => by rw [← deck0 (e.tipLog t)]; exact hout 0 t (ht.trans hs))
      (fun t ht => hout 1 t (ht.trans hs')) hR (far_out he.gen hR') h3
  · rw [h3, ← h2]; exact hout 1 s' hs'

end IGBlueprint.Lib.N79_1Fogeo
