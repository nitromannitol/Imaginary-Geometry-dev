import IGBlueprint.Lib.N62_6FinLin

/-!
# Node 62.6: the agreement goes on after a visit to the genuine side

`joined_left`: when the contacts of `c` with the real line accumulate at `s` from the left, lines from points before `c.run s` join `c` before `s`.
`genuine_step`: two lines `c` and `V` in two half-planes, compared by `ψ`, and a family of pairs of lines `X`, `L` from dense real points. When `c` and `V` agree
up to a visit `c.run s` of the genuine side, they agree a bit longer, provided the visits of `c` accumulate from the left or those of both curves from the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order small_disk)
open IGBlueprint.Lib.N3_2 (heightOf)

/-- Two curves which run together from a time before `s` run together right after `s`. -/
theorem Tails.catch {A B : Curve} {s s₁ r₁ ε : ℝ} {U : Set Sph} (h : Tails A B s₁ r₁) (hA : A.Simple) (hB : B.Simple) (hB1 : B.run 1 = pole)
    (hAp : ∀ r ∈ Ico (0:ℝ) 1, A.run r ≠ pole) (h0 : 0 ≤ s₁) (h1 : s₁ ≤ s) (hs : s < 1) (hr : r₁ ∈ Ico (0:ℝ) 1) (hU : IsOpen U)
    (hAU : A.run '' Icc s₁ s ⊆ U) (hBU : B.run '' Icc 0 r₁ ⊆ U) (hε : 0 < ε) : Caught A B s ε U := by
  have cA := run_c A
  have cB := run_c B
  have iA : InjOn A.run (Icc 0 1) := hA
  have iB : InjOn B.run (Icc 0 1) := hB
  -- a time right after `s`
  have h2 : ∀ᶠ x in 𝓝 s, A.run x ∈ U := cA.continuousAt.preimage_mem_nhds (hU.mem_nhds (hAU ⟨s, ⟨h1, le_rfl⟩, rfl⟩))
  obtain ⟨l, u, hlu, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h2
  obtain ⟨e, he⟩ := exists_between (lt_min (lt_min hlu.2 hs) (show s < s+ε by linarith))
  have b1 : e < u := he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : e < 1 := he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : e < s+ε := he.2.trans_le (min_le_right _ _)
  have hAe : A.run '' Icc s₁ e ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x s with h | h
    · exact hAU ⟨x, ⟨hx.1, h⟩, rfl⟩
    · exact h3 ⟨hlu.1.trans h, hx.2.trans_lt b1⟩
  have hse : s₁ < e := h1.trans_lt he.1
  obtain ⟨t', ht', k⟩ : ∃ t' ∈ Icc r₁ 1, Lk A.run B.run s₁ r₁ 1 t' := by
    rcases h with h | ⟨s', hs', k⟩
    · exact h
    · have h4 : s' = 1 := by
        by_contra h5
        exact hAp s' ⟨h0.trans hs'.1, lt_of_le_of_ne hs'.2 h5⟩ (k.top.trans hB1)
      exact ⟨1, ⟨hr.2.le, le_rfl⟩, h4 ▸ k⟩
  obtain ⟨q, hq, k1, k2⟩ := k.cut cA.continuousOn (iA.mono (Icc_subset_Icc h0 le_rfl)) cB.continuousOn (iB.mono (Icc_subset_Icc hr.1 ht'.2))
    (s := e) ⟨hse.le, b2.le⟩
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne (hq.2.trans ht'.2) fun h5 => hAp e ⟨h0.trans hse.le, b2⟩ ?_
    rw [k1.top, h5, hB1]
  refine ⟨e, ⟨he.1, b3⟩, b2, q, ⟨hr.1.trans hq.1, hq1⟩, ?_, Or.inl ⟨t', ⟨hq.2, ht'.2⟩, k2⟩⟩
  rw [← Icc_union_Icc_eq_Icc hr.1 hq.1, image_union, ← k1.image]
  exact union_subset hBU hAe

variable {σ : Side} {c : Curve} {s : ℝ}

/-- **The lines from the points right before a contact.** The contacts of `c` accumulate at `s` from the left. -/
theorem joined_left (hc : Good c) (hs1 : s < 1) (hs : s ∈ contacts σ c) (acc : ∀ ε > 0, ∃ r ∈ Ioo (s-ε) s, r ∈ contacts σ c) {U : Set Sph}
    (hU : U ∈ 𝓝 (c.run s)) :
    ∃ s₂ ∈ contacts σ c, s₂ < s ∧ ∀ (x : ℝ) (D : Curve), 0 < σ.sign * x → realPt x ∉ c.trace → heightOf (c.run s₂) < heightOf (realPt x) →
      heightOf (realPt x) < heightOf (c.run s) → D.run 0 = realPt x → D.trace ⊆ closure half → Meets c D x → Agrees c D →
        ∃ s₁ ∈ Icc s₂ s, ∃ r₁ ∈ Ico (0:ℝ) 1, D.run '' Icc 0 r₁ ⊆ U ∧ c.run '' Icc s₁ s ⊆ U ∧ Tails c D s₁ r₁ := by
  obtain ⟨δ, hδ, hsmall⟩ := small_disk hc hs hU
  obtain ⟨l, u, hlu, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((run_c c).continuousAt.preimage_mem_nhds hU)
  obtain ⟨s₂, hs₂, hs₂c⟩ := acc (min δ (s-l)) (lt_min hδ (by linarith [hlu.1]))
  have b1 : s - δ < s₂ := by linarith [hs₂.1, min_le_left δ (s-l)]
  have b2 : l < s₂ := by linarith [hs₂.1, min_le_right δ (s-l)]
  refine ⟨s₂, hs₂c, hs₂.2, fun x D hσ hx h1 h2 h0 hD hm ha => ?_⟩
  obtain ⟨p, hp, hps, h3', h4, h5⟩ := pocket_between hc hs₂c hs hσ hx h1 h2
  have hcl : closure (onSphere p.dom) ⊆ U := hsmall p hp hps (by linarith) (by linarith)
  obtain ⟨t, ht, h6, v, hv, h7⟩ := meets_in hp h0 hD h5 (hm p hp (h4.trans_lt hs1) h5)
  have hv1 : v ∈ Ico (0:ℝ) 1 := ⟨hs₂c.1.1.trans (h3'.trans hv.1), hv.2.trans_lt (h4.trans_lt hs1)⟩
  refine ⟨v, ⟨h3'.trans hv.1, hv.2.trans h4⟩, t, ht, h6.trans hcl, ?_, ha v hv1 t ht h7⟩
  rintro _ ⟨q, hq, rfl⟩
  exact h3 ⟨by linarith [hq.1, hv.1], hq.2.trans_lt hlu.2⟩

/-- A line `X` from the real point `x` for `c`, and its copy `L` from the point `y` for `V`. -/
structure Catcher (ψ : SphereMap) (Z : Set Sph) (c V : Curve) (x y : ℝ) (X L : Curve) : Prop where
  off : realPt x ∉ c.trace
  start : X.run 0 = realPt x
  upper : X.trace ⊆ closure half
  simple : X.Simple
  last : X.run 1 = pole
  meets : Meets c X x
  agrees : Agrees c X
  off' : realPt y ∉ V.trace
  start' : L.run 0 = realPt y
  upper' : L.trace ⊆ closure half
  simple' : L.Simple
  last' : L.run 1 = pole
  meets' : Meets V L y
  agrees' : Agrees V L
  keeps : Keeps ψ Z X L

/-- The contacts accumulate at `s` from the right. -/
def Right (σ : Side) (c : Curve) (s : ℝ) : Prop := ∀ ε > 0, ∃ r ∈ Ioo s (s+ε), r ∈ contacts σ c

/-- The contacts accumulate at `s` from the left. -/
def Left (σ : Side) (c : Curve) (s : ℝ) : Prop := ∀ ε > 0, ∃ r ∈ Ioo (s-ε) s, r ∈ contacts σ c

theorem Caught.within {A B : Curve} {s ε : ℝ} {U U' : Set Sph} (h : Caught A B s ε U) (hU : ∀ p ∈ U ∩ B.trace, p ∈ U') : Caught A B s ε U' := by
  obtain ⟨s₁, h1, h2, r₁, h3, h4, h5⟩ := h
  refine ⟨s₁, h1, h2, r₁, h3, ?_, h5⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hU _ ⟨h4 ⟨x, hx, rfl⟩, ⟨x, ⟨hx.1, hx.2.trans h3.2.le⟩, rfl⟩⟩

theorem run_ne_pole (hc : Good c) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) : c.run r ≠ pole := fun e => by
  have h1 : c.run 1 = pole := hc.2.2.1
  exact hr.2.ne (hc.1 ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))

theorem run_upper (hc : Good c) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : c.run r ∈ closure half := hc.2.2.2 ⟨r, hr, rfl⟩

/-- The real line near a point, on the side `σ` of it or on the other side: small intervals with an open condition. -/
theorem side_interval {σ : Side} {y : ℝ} (hy : 0 < σ.sign * y) (τ : Prop) [Decidable τ] {P : ℝ → Prop} (hP : ∀ᶠ x in 𝓝 y, P x) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Ioo a b, P x ∧ 0 < σ.sign * x ∧ if τ then |y| < |x| else |x| < |y| := by
  have h1 : ∀ᶠ x in 𝓝 y, 0 < σ.sign * x := (continuous_const.mul continuous_id).continuousAt.eventually (eventually_gt_nhds hy)
  obtain ⟨l, u, hlu, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hP.and h1)
  have abs' : ∀ {x : ℝ}, 0 < σ.sign * x → |x| = σ.sign * x := fun {x} hx => by
    cases σ <;> simp only [Side.sign] at hx ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hd : (∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo l u ∧ ∀ x ∈ Ioo a b, if τ then σ.sign * y < σ.sign * x else σ.sign * x < σ.sign * y) := by
    by_cases ht : τ <;> cases σ
    · exact ⟨l, y, hlu.1, Ioo_subset_Ioo_right hlu.2.le, fun x hx => by simp only [ht, ite_true, Side.sign]; linarith [hx.2]⟩
    · exact ⟨y, u, hlu.2, Ioo_subset_Ioo_left hlu.1.le, fun x hx => by simp only [ht, ite_true, Side.sign]; linarith [hx.1]⟩
    · exact ⟨y, u, hlu.2, Ioo_subset_Ioo_left hlu.1.le, fun x hx => by simp only [ht, ite_false, Side.sign]; linarith [hx.1]⟩
    · exact ⟨l, y, hlu.1, Ioo_subset_Ioo_right hlu.2.le, fun x hx => by simp only [ht, ite_false, Side.sign]; linarith [hx.2]⟩
  obtain ⟨a, b, hab, h3, h4⟩ := hd
  refine ⟨a, b, hab, fun x hx => ?_⟩
  obtain ⟨h5, h6⟩ := h2 (h3 hx)
  refine ⟨h5, h6, ?_⟩
  rw [abs' h6, abs' hy]; exact h4 x hx

open IGBlueprint.Lib.N5_3Fin (height_abs)
open IGBlueprint.Lib.N3_2 (height_cont)

theorem height_near {y : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f y) {a : ℝ} :
    (heightOf (realPt (f y)) < a → ∀ᶠ x in 𝓝 y, heightOf (realPt (f x)) < a) ∧ (a < heightOf (realPt (f y)) → ∀ᶠ x in 𝓝 y, a < heightOf (realPt (f x))) := by
  have h1 : ContinuousAt (fun x => heightOf (realPt (f x))) y := by
    have e : (fun x => heightOf (realPt (f x))) = fun x => 1 - 1/((f x)^2+1) := funext fun x => IGBlueprint.Lib.N3_2.height_real _
    rw [e]
    exact continuousAt_const.sub (continuousAt_const.div ((hf.pow 2).add continuousAt_const) (by positivity))
  exact ⟨fun h => h1.eventually (eventually_lt_nhds h), fun h => h1.eventually (eventually_gt_nhds h)⟩

/-- **The agreement goes on after a genuine visit.** -/
theorem genuine_step {ψ : SphereMap} {Z : Set Sph} {V : Curve} {t y : ℝ} {f : ℝ → ℝ} {J : Set ℝ} (hc : Good c) (hV : Good V) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hsy : c.run s = realPt y) (hy : 0 < σ.sign * y) (hfy : 0 < σ.sign * f y) (hJ : J ∈ 𝓝 y) (hf : ContinuousAt f y)
    (mf : StrictMonoOn f J) (hψf : ψ (realPt y) = realPt (f y)) (hZ : Z ∈ 𝓝[closure half] (realPt y)) (hψ : ContinuousOn ψ Z) (iψ : InjOn ψ Z)
    (hp : pole ∉ ψ '' Z) (cψ : ContinuousOn (ψ ∘ c.run) (Icc 0 s)) (iψc : InjOn (ψ ∘ c.run) (Icc 0 s)) (hL : Lk (ψ ∘ c.run) V.run 0 0 s t)
    (fam : ∀ a b : ℝ, a < b → Ioo a b ⊆ J → ∃ x ∈ Ioo a b, ∃ X L, Catcher ψ Z c V x (f x) X L)
    (h : Left σ c s ∨ (Right σ c s ∧ Right σ V t)) : ∃ e ∈ Ioo s 1, ∃ v < 1, Lk (ψ ∘ c.run) V.run s t e v := by
  have hVt : V.run t = realPt (f y) := by rw [← hL.top, Function.comp_apply, hsy, hψf]
  have hs' : s ∈ contacts σ c := ⟨⟨hs.1.le, hs.2.le⟩, by show c.run s ∈ N5_3Fin.shore σ; rw [hsy]; exact subset_closure ⟨y, hy, rfl⟩⟩
  have ht' : t ∈ contacts σ V := ⟨⟨ht.1.le, ht.2.le⟩, by show V.run t ∈ N5_3Fin.shore σ; rw [hVt]; exact subset_closure ⟨_, hfy, rfl⟩⟩
  have hZs : Z ∈ 𝓝[closure half] (c.run s) := hsy ▸ hZ
  have hJ' : ∀ᶠ x in 𝓝 y, x ∈ J := hJ
  -- `f` keeps the order of the distances to the origin
  have hfσ : ∀ᶠ x in 𝓝 y, 0 < σ.sign * f x := (continuousAt_const.mul hf).eventually (eventually_gt_nhds hfy)
  have habs : ∀ {x : ℝ}, 0 < σ.sign * x → |x| = σ.sign * x := fun {x} hx => by
    cases σ <;> simp only [Side.sign] at hx ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hord : ∀ {x x' : ℝ}, x ∈ J → x' ∈ J → 0 < σ.sign * x → 0 < σ.sign * x' → 0 < σ.sign * f x → 0 < σ.sign * f x' → |x| < |x'| → |f x| < |f x'| := by
    intro x x' h1 h2 h3 h4 h5 h6 h7
    rw [habs h3, habs h4] at h7
    rw [habs h5, habs h6]
    cases σ <;> simp only [Side.sign] at h7 ⊢
    · linarith [mf h2 h1 (by linarith)]
    · linarith [mf h1 h2 (by linarith)]
  have hyJ : y ∈ J := mem_of_mem_nhds hJ
  refine merge hc.1 hV.1 (fun r hr => run_ne_pole hc hr) ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ (fun r hr => run_upper hc hr) hL.top hZs hψ iψ
    (by rw [show V.run 1 = pole from hV.2.2.1]; exact hp) fun ε hε U hU U' hU' => ?_
  rcases h with h | ⟨h, h'⟩
  · -- the contacts accumulate from the left
    obtain ⟨O', hO's, hO'o, hO'm⟩ := mem_nhds_iff.1 hU'
    have h1 : ψ ⁻¹' O' ∈ 𝓝[Z] (c.run s) := hψ _ (hsy ▸ mem_of_mem_nhdsWithin (N9_8.realPt_mem_closure_half y) hZ)
      (hO'o.mem_nhds (by show ψ (c.run s) ∈ O'; rw [show ψ (c.run s) = V.run t from hL.top]; exact hO'm))
    have h2 : ψ ⁻¹' O' ∈ 𝓝[closure half] (c.run s) := (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hZs) : 𝓝[closure half] (c.run s) ≤ 𝓝[Z] (c.run s)) h1
    obtain ⟨O₁, hO₁, hO₁s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (inter_mem (inter_mem hU hZs) h2)
    obtain ⟨O, hOs, hOo, hOm⟩ := mem_nhds_iff.1 hO₁
    have hO : ∀ q ∈ O, q ∈ closure half → (q ∈ U ∧ q ∈ Z) ∧ ψ q ∈ O' := fun q h3 h4 => hO₁s ⟨hOs h3, h4⟩
    obtain ⟨s₂, hs₂, hs₂s, H⟩ := joined_left hc hs.2 hs' h (hOo.mem_nhds hOm)
    have h3 : heightOf (c.run s₂) < heightOf (realPt y) := hsy ▸ contact_order hc hs₂ hs' hs₂s
    obtain ⟨a, b, hab, h4⟩ := side_interval hy False (((height_near (f := id) continuousAt_id).2 h3).and hJ')
    obtain ⟨x, hx, X, L, C⟩ := fam a b hab fun x hx => (h4 x hx).1.2
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := h4 x hx
    rw [ite_eq_right not_false] at g4
    obtain ⟨s₁, hs₁, r₁, hr₁, k1, k2, k3⟩ := H x X g3 C.off g1 (hsy ▸ height_abs g4) C.start C.upper C.meets C.agrees
    have hs₁0 : 0 ≤ s₁ := hs₂.1.1.trans hs₁.1
    have c1 : Caught c X s ε U := (k3.catch hc.1 C.simple C.last (fun r hr => run_ne_pole hc hr) hs₁0 hs₁.2 hs.2 hr₁ hOo k2 k1 hε).within
      fun q hq => (hO q hq.1 (C.upper hq.2)).1.1
    have hXO : ∀ q ∈ X.run '' Icc 0 r₁, (q ∈ U ∧ q ∈ Z) ∧ ψ q ∈ O' := fun q hq => hO q (k1 hq) (by
      obtain ⟨z, hz, rfl⟩ := hq; exact C.upper ⟨z, ⟨hz.1, hz.2.trans hr₁.2.le⟩, rfl⟩)
    obtain ⟨q, hq, k4⟩ := C.keeps r₁ hr₁ fun q hq => (hXO q hq).1.2
    obtain ⟨t₁, ht₁, k5, k6⟩ := hL.cut cψ iψc (run_c V).continuousOn (hV.1.mono (Icc_subset_Icc le_rfl ht.2.le)) ⟨hs₁0, hs₁.2⟩
    have e1 : V.run t₁ = L.run q := by
      rw [← k5.top, ← k4.top, Function.comp_apply, Function.comp_apply, k3.bot]
    have k7 := C.agrees' t₁ ⟨ht₁.1, ht₁.2.trans_lt ht.2⟩ q ⟨k4.let_, hq⟩ e1
    refine ⟨X, L, C.simple, C.simple', C.last, c1, ?_, C.keeps⟩
    refine (k7.catch hV.1 C.simple' C.last' (fun r hr => run_ne_pole hV hr) ht₁.1 ht₁.2 ht.2 ⟨k4.let_, hq⟩ hO'o ?_ ?_ hε).within fun q hq => hO's hq.1
    · rw [← k6.image]
      rintro _ ⟨z, hz, rfl⟩
      exact (hO _ (k2 ⟨z, hz, rfl⟩) (run_upper hc ⟨hs₁0.trans hz.1, hz.2.trans hs.2.le⟩)).2
    · rw [← k4.image]
      rintro _ ⟨z, hz, rfl⟩
      exact (hXO _ ⟨z, hz, rfl⟩).2
  · -- the contacts accumulate from the right
    obtain ⟨s₂, hs₂, hs₂c, H⟩ := caught hc hs.2 hs' h hU hε
    obtain ⟨t₂, ht₂, ht₂c, H'⟩ := caught hV ht.2 ht' h' (mem_nhdsWithin_of_mem_nhds hU') hε
    have h3 : heightOf (realPt y) < heightOf (c.run s₂) := hsy ▸ contact_order hc hs' hs₂c hs₂.1
    have h3' : heightOf (realPt (f y)) < heightOf (V.run t₂) := hVt ▸ contact_order hV ht' ht₂c ht₂.1
    obtain ⟨a, b, hab, h4⟩ := side_interval hy True (((height_near (f := id) continuousAt_id).1 h3).and (((height_near hf).1 h3').and (hJ'.and hfσ)))
    obtain ⟨x, hx, X, L, C⟩ := fam a b hab fun x hx => (h4 x hx).1.2.2.1
    obtain ⟨⟨g1, g2, g5, g6⟩, g3, g4⟩ := h4 x hx
    rw [ite_eq_left trivial] at g4
    refine ⟨X, L, C.simple, C.simple', C.last, H x X g3 C.off (hsy ▸ height_abs g4) g1 C.start C.upper C.simple C.meets C.agrees,
      H' _ L g6 C.off' (hVt ▸ height_abs (hord hyJ g5 hy g3 hfy g6 g4)) g2 C.start' C.upper' C.simple' C.meets' C.agrees', C.keeps⟩

end IGBlueprint.Lib.N62_6Fin
