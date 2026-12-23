import IGBlueprint.Lib.N72_7FinFtuDefs
import IGBlueprint.Lib.N72_5FinRes

/-!
# Node 72.7, `TurnStep`, the deterministic parts: words seen from two targets

`Cl f p`: near `p`, off `p`, the function `f` is constant. The marks of the word of step data `b` are the points which are not clean for `b` (`site_iff`).
`words_link`: if the data `b'` are the data `b` seen through `mr e κ`, up to a constant beyond `-e/κ`, and `b` has no jump from `e` on, then the words of `b` and `b'`
have the properties `sites`, `none`, `none'`, `zero`, `word` of `Lnk`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_4Fin (Aeq sgn_fin)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR)

variable {k e κ : ℝ}

/-! ### Clean points -/

def Cl (f : ℝ → ℝ) (p : ℝ) : Prop := ∃ c, ∀ᶠ z in 𝓝[≠] p, f z = c

theorem Cl.congr {f g : ℝ → ℝ} (h : Aeq f g) {p : ℝ} (hf : Cl f p) : Cl g p := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨c, hc⟩ := hf
  have h1 : ∀ᶠ z in 𝓝[≠] p, z ∉ S := by
    have h2 : (S \ {p})ᶜ ∈ 𝓝 p := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz' hm
    exact hz ⟨hm, hz'⟩
  exact ⟨c, by filter_upwards [hc, h1] with z h2 h3; rw [← h z h3, h2]⟩

theorem cl_congr {f g : ℝ → ℝ} (h : Aeq f g) {p : ℝ} : Cl f p ↔ Cl g p := ⟨Cl.congr h, Cl.congr h.symm⟩

theorem cl_shift {f : ℝ → ℝ} (y x : ℝ) : Cl (fun z => f (z + y)) x ↔ Cl f (x + y) := by
  have h : map (fun z : ℝ => z + y) (𝓝[≠] x) = 𝓝[≠] (x + y) := by
    have := (Homeomorph.addRight y).isEmbedding.map_nhdsWithin_eq {x}ᶜ x
    have e : (Homeomorph.addRight y) '' {x}ᶜ = {x + y}ᶜ := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩ h; exact hw (add_right_cancel (show w + y = x + y from h))
      · intro hz; exact ⟨z - y, fun h => hz (show z = x + y by have : z - y = x := h; linarith), sub_add_cancel z y⟩
    rw [e] at this; exact this
  unfold Cl
  refine exists_congr fun c => ?_
  rw [← h, eventually_map]

theorem cl_iff {b : Steps} (hb : b.valid) (p : ℝ) : Cl b.value p ↔ limL b.value p = limR b.value p := by
  constructor
  · rintro ⟨c, hc⟩
    rw [limL_eq (hc.filter_mono (nhdsWithin_mono _ fun z (hz : z < p) => hz.ne)), limR_eq (hc.filter_mono (nhdsWithin_mono _ fun z (hz : p < z) => hz.ne'))]
  · intro h
    refine ⟨limL b.value p, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨(eventually_limL hb p).mono fun _ h => h.2, (eventually_limR hb p).mono fun _ h' => h ▸ h'.2⟩

/-- **The marks of a word on a ray** are the points of the data which are not clean. -/
theorem site_iff {b : Steps} (hb : b.valid) (k y : ℝ) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    x ∈ (b.word k y 0).sites s ↔ ¬ Cl b.value (x + y) := by
  have ho := N5_2.word_ordered b k y 0
  have hx0 : x ≠ 0 := N42_1Fin.ray_ne hx
  have h1 := N5_2Fin.word_marks hb k y 0 x
  rw [N7_1H.mem_marks] at h1
  rw [cl_iff hb, ← ne_eq, ← or_iff_right_of_imp (a := x = 0) (b := limL _ _ ≠ _) (fun h => absurd h hx0), ← h1]
  constructor
  · rintro ⟨r, hr⟩
    cases s
    · exact Or.inr (Or.inl ⟨_, hr, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, hr, rfl⟩)
  · rintro (h | ⟨⟨m, r⟩, hm, rfl⟩ | ⟨⟨m, r⟩, hm, rfl⟩)
    · exact absurd h hx0
    · have h2 : m ≤ 0 := N14_1.left_nonpos ho hm
      cases s
      · exact ⟨r, hm⟩
      · have h3 : 0 < (1 : ℝ) * m := hx; linarith
    · have h2 : 0 ≤ m := N14_1.right_nonneg ho hm
      cases s
      · have h3 : 0 < (-1 : ℝ) * m := hx; linarith
      · exact ⟨r, hm⟩

theorem cl_const (f : ℝ → ℝ) (P : ℝ) {p : ℝ} : Cl (fun z => f z + P) p ↔ Cl f p := by
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c - P, hc.mono fun z hz => by linarith⟩
  · rintro ⟨c, hc⟩; exact ⟨c + P, hc.mono fun z hz => congrArg (· + P) hz⟩

/-! ### The map `mr` -/

theorem mr_inv (he : 0 < e) (hκ : 0 < κ) {y : ℝ} (hy : y ≠ e) : e + κ * (e * y / (κ * (e - y))) ≠ 0 ∧ mr e κ (e * y / (κ * (e - y))) = y := by
  have h1 : e - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have h2 : e + κ * (e * y / (κ * (e - y))) = e ^ 2 / (e - y) := by field_simp; ring
  refine ⟨by rw [h2]; positivity, ?_⟩
  unfold mr
  rw [h2]; field_simp

theorem inv_mr (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : e + κ * x ≠ 0) : e - mr e κ x = e ^ 2 / (e + κ * x) ∧ e * mr e κ x / (κ * (e - mr e κ x)) = x := by
  have h2 : e - mr e κ x = e ^ 2 / (e + κ * x) := by unfold mr; field_simp; ring
  refine ⟨h2, ?_⟩
  rw [h2]; unfold mr; field_simp

theorem mr_ne (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : e + κ * x ≠ 0) : mr e κ x ≠ e := fun h => by
  have h1 := (inv_mr he hκ hx).1
  rw [h, sub_self] at h1
  exact absurd h1.symm (by positivity)

theorem mr_lt (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : 0 < e + κ * x) : mr e κ x < e := by
  have h1 := (inv_mr he hκ hx.ne').1
  have : 0 < e ^ 2 / (e + κ * x) := by positivity
  linarith

theorem mr_gt (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : e + κ * x < 0) : e < mr e κ x := by
  have h1 := (inv_mr he hκ hx.ne).1
  have : e ^ 2 / (e + κ * x) < 0 := div_neg_of_pos_of_neg (by positivity) hx
  linarith

theorem mr_ray (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : 0 < e + κ * x) {s : Side} : mr e κ x ∈ s.ray ↔ x ∈ s.ray := by
  have h : s.sign * mr e κ x = (s.sign * x) * (e * κ / (e + κ * x)) := by unfold mr; field_simp
  show 0 < s.sign * mr e κ x ↔ 0 < s.sign * x
  rw [h]; exact mul_pos_iff_of_pos_right (by positivity)

theorem mr_cont {x : ℝ} (hx : e + κ * x ≠ 0) : ContinuousAt (mr e κ) x := by
  unfold mr
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hx

theorem cl_mr (he : 0 < e) (hκ : 0 < κ) (f : ℝ → ℝ) (P : ℝ) {x : ℝ} (hx : e + κ * x ≠ 0) :
    Cl (fun z => f (mr e κ z) + if e + κ * z < 0 then P else 0) x ↔ Cl f (mr e κ x) := by
  have hc : ContinuousAt (fun z : ℝ => e + κ * z) x := by fun_prop
  have h0 : ∀ᶠ z in 𝓝 x, e + κ * z ≠ 0 := hc.eventually_ne hx
  have h1 : ∃ Q, ∀ᶠ z in 𝓝 x, (if e + κ * z < 0 then P else 0) = Q := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨P, (hc.eventually (gt_mem_nhds h)).mono fun z hz => ite_eq_left hz⟩
    · exact ⟨0, (hc.eventually (lt_mem_nhds h)).mono fun z hz => ite_eq_right (not_lt.2 hz.le)⟩
  obtain ⟨Q, hQ⟩ := h1
  have hy := mr_ne he hκ hx
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c - Q, ?_⟩
    have hg : ContinuousAt (fun y : ℝ => e * y / (κ * (e - y))) (mr e κ x) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hκ.ne' (sub_ne_zero.2 (Ne.symm hy)))
    have hg' : Tendsto (fun y : ℝ => e * y / (κ * (e - y))) (𝓝[≠] (mr e κ x)) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hg.tendsto; rw [(inv_mr he hκ hx).2] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)] with y h1 h2 h3
        exact h1 (by have h3' : e * y / (κ * (e - y)) = x := h3
                     rw [← h3', (mr_inv he hκ h2).2]; rfl)
    filter_upwards [hg'.eventually hc, hg'.eventually (hQ.filter_mono nhdsWithin_le_nhds), nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)] with y h1 h2 h3
    rw [h2, (mr_inv he hκ h3).2] at h1
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c + Q, ?_⟩
    have hg' : Tendsto (mr e κ) (𝓝[≠] x) (𝓝[≠] (mr e κ x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(mr_cont hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with z h1 h2 h3
      exact h1 (by have h3' : mr e κ z = mr e κ x := h3
                   rw [mem_singleton_iff, ← (inv_mr he hκ h2).2, h3', (inv_mr he hκ hx).2])
    filter_upwards [hg'.eventually hc, hQ.filter_mono nhdsWithin_le_nhds] with z h1 h2
    rw [h1, h2]

/-- Preimages of finite sets. -/
theorem fin_mr (he : 0 < e) (hκ : 0 < κ) {S : Set ℝ} (hS : S.Finite) : (insert (-e / κ) (mr e κ ⁻¹' S)).Finite := by
  have h1 : ((fun y : ℝ => e * y / (κ * (e - y))) '' S).Finite := hS.image _
  refine (h1.insert (-e / κ)).subset ?_
  rintro x (h | h)
  · exact Or.inl h
  · by_cases hx : e + κ * x = 0
    · left; field_simp; linarith
    · exact Or.inr ⟨_, h, (inv_mr he hκ hx).2⟩

theorem ne_pt (hκ : 0 < κ) {x : ℝ} (h : x ≠ -e / κ) : e + κ * x ≠ 0 := fun h' => h (by field_simp; linarith)

/-! ### Two words -/

variable {b b' : Steps} {y y' P : ℝ}

theorem word_aeq (hk : 0 < k) (hb : b.valid) (y : ℝ) : Aeq ((b.word k y 0).heights k) fun x => b.value (x + y) := by
  refine ⟨insert 0 ((fun x : ℝ => x + y) ⁻¹' (b.changes : Set ℝ)), ((Finset.finite_toSet _).preimage (add_left_injective y).injOn).insert 0, fun x hx => ?_⟩
  rw [mem_insert_iff, not_or] at hx
  have h := N5_2Fin.heights_value hk hb y 0 hx.1 hx.2
  rwa [zero_mul, add_zero] at h

theorem words_link (hk : 0 < k) (hb : b.valid) (hb' : b'.valid) (he : 0 < e) (hκ : 0 < κ)
    (hA : Aeq (fun x => b'.value (x + y')) fun x => b.value (mr e κ x + y) + if e + κ * x < 0 then P else 0) (hN : ∀ z, e ≤ z → Cl b.value (z + y)) :
    (∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ (b'.word k y' 0).sites s ↔ mr e κ x ∈ (b.word k y 0).sites s)) ∧
    (∀ z ∈ (b.word k y 0).sites .right, z < e) ∧ (∀ x ∈ (b'.word k y' 0).sites .left, 0 ≤ e + κ * x) ∧
    (∀ s, (b'.word k y' 0).cum s 0 = (b.word k y 0).cum s 0) ∧
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, (b'.word k y' 0).heights k x = (b.word k y 0).heights k (mr e κ x) + if e + κ * x < 0 then P else 0 := by
  have hcl : ∀ x, e + κ * x ≠ 0 → (Cl b'.value (x + y') ↔ Cl b.value (mr e κ x + y)) := fun x hx => by
    rw [← cl_shift y' x, cl_congr hA, cl_mr he hκ (fun z => b.value (z + y)) P hx, cl_shift]
  have hw : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, (b'.word k y' 0).heights k x = (b.word k y 0).heights k (mr e κ x) + if e + κ * x < 0 then P else 0 := by
    obtain ⟨S, hS, h⟩ := (word_aeq hk hb' y').trans hA
    obtain ⟨S', hS', h'⟩ := word_aeq hk hb y
    refine ⟨S ∪ insert (-e / κ) (mr e κ ⁻¹' S'), hS.union (fin_mr he hκ hS'), fun x hx => ?_⟩
    rw [h x fun h => hx (Or.inl h), h' (mr e κ x) fun h => hx (Or.inr (Or.inr h))]
  refine ⟨fun s x hx h => ?_, fun z hz => ?_, fun x hx => ?_, fun s => ?_, hw⟩
  · rw [site_iff hb' k y' hx, site_iff hb k y ((mr_ray he hκ h).2 hx), hcl x h.ne']
  · by_contra hn
    rw [not_lt] at hn
    exact (site_iff hb k y (s := .right) (show 0 < (1 : ℝ) * z by linarith)).1 hz (hN z hn)
  · by_contra hn
    rw [not_le] at hn
    have h0 : x < 0 := by nlinarith
    exact (site_iff hb' k y' (s := .left) (show 0 < (-1 : ℝ) * x by linarith)).1 hx ((hcl x hn.ne).2 (hN _ (mr_gt he hκ hn).le))
  · have ho := N5_2.word_ordered b k y 0
    have ho' := N5_2.word_ordered b' k y' 0
    have h1 := N72_5Fin.cum_near hk ho (Aeq.refl _) s le_rfl
    have h2 := N72_5Fin.cum_near hk ho' (word_aeq hk hb' y') s le_rfl
    -- the values near the root
    have hc : ContinuousAt (fun x : ℝ => e + κ * x) 0 := by fun_prop
    have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < e + κ * x := hc.eventually (lt_mem_nhds (by simpa using he))
    have hs : ContinuousAt (fun z : ℝ => s.sign * z) 0 := by fun_prop
    have hs0 : Tendsto (fun z : ℝ => s.sign * z) (𝓝[>] 0) (𝓝 0) := by
      have := hs.tendsto; rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨S, hS, hE⟩ := hw
    -- the point `mr (sign z)` as `sign z₁`
    have h4 : Tendsto (fun z : ℝ => s.sign * mr e κ (s.sign * z)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h5 : ContinuousAt (mr e κ) 0 := mr_cont (by simpa using he.ne')
        have h6 := h5.tendsto.comp hs0
        have h7 := h6.const_mul s.sign
        have h8 : mr e κ 0 = 0 := by unfold mr; simp
        rw [h8, mul_zero] at h7
        exact h7
      · filter_upwards [hs0.eventually h3, self_mem_nhdsWithin] with z h5 h6
        exact (mr_ray he hκ h5).2 (show 0 < s.sign * (s.sign * z) by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact h6)
    have h2' := N72_5Fin.cum_near hk ho' (Aeq.refl _) s le_rfl
    obtain ⟨z, h5, h6, h7, h8⟩ := (h2'.and ((h4.eventually h1).and ((hs0.eventually h3).and (sgn_fin s 0 0 hS)))).exists
    rw [add_zero] at h8
    rw [h5, h6, hE _ h8, ite_eq_right (not_lt.2 h7.le), add_zero, ← mul_assoc, N7_3Fin.sign_sq, one_mul]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
