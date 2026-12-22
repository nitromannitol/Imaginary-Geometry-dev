import IGBlueprint.Lib.N28_2RideDefs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_5NearSelection

/-! Correspondences between passages and the rides they give. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N27_3 (Corr Good Arc Moving)

theorem fresh_inj {b : Passage} {m n : ℝ} (hm : b.fresh m) (hn : b.fresh n)
    (h : b.pos m = b.pos n) : m = n := by
  have key : ∀ m n : ℝ, b.fresh m → b.fresh n → b.pos m = b.pos n → ¬ m < n := by
    intro m n hm hn h hlt
    refine hn.2.2 (Ioi m) (Ioi_mem_nhds hlt) (subset_closure ⟨m, ⟨⟨hm.2.1.1, hlt.le⟩, ?_⟩, h⟩)
    simp
  exact le_antisymm (not_lt.1 (key n m hn hm h.symm)) (not_lt.1 (key m n hm hn h))

theorem fresh_late {U : Set ℂ} {b : Passage} (hb : Arc U b) {t y : ℝ} (hy : y ∈ b.I)
    (hty : t ≤ y) (hi : InjOn b.pos (Icc t y)) (hn : b.pos y ∉ b.earlier t) : b.fresh y := by
  refine ⟨hb.loc y hy, ⟨hy, le_refl y⟩, fun N hN hc => ?_⟩
  have hsub : (b.I ∩ Iic y) \ N ⊆ (b.I ∩ Iic t) ∪ (Icc t y \ interior N) := by
    rintro x ⟨⟨hxI, hxy⟩, hxN⟩
    rcases le_total x t with h1 | h1
    · exact Or.inl ⟨hxI, h1⟩
    · exact Or.inr ⟨⟨h1, hxy⟩, fun h2 => hxN (interior_subset h2)⟩
  have hc' := closure_mono (image_mono hsub) hc
  rw [image_union, closure_union] at hc'
  rcases hc' with h1 | h1
  · exact hn h1
  · have hK : IsCompact (Icc t y \ interior N) := isCompact_Icc.diff isOpen_interior
    have hcl : IsClosed (b.pos '' (Icc t y \ interior N)) :=
      (hK.image_of_continuousOn
        (hb.cont.mono (diff_subset.trans fun x hx => hb.down y hy hx.2))).isClosed
    rw [hcl.closure_eq] at h1
    obtain ⟨x, hx, hxy⟩ := h1
    have h2 : x = y := hi hx.1 ⟨hty, le_rfl⟩ hxy
    exact hx.2 (h2 ▸ mem_interior_iff_mem_nhds.2 hN)

/-! ### Correspondences -/

theorem corr_symm {a b : Passage} {s u t w : ℝ} {φ : ℝ → ℝ} (hsu : s ≤ u)
    (h : Corr a b s u t w φ) :
    ∃ χ, Corr b a t w s u χ ∧ (∀ y ∈ Icc t w, φ (χ y) = y) ∧ ∀ x ∈ Icc s u, χ (φ x) = x := by
  have hm := h.maps hsu
  obtain ⟨χ, hχc, -, hχm, hχ⟩ := lift_of_subset (a := fun y : ℝ => (y : ℂ))
    (b := fun x : ℝ => (φ x : ℂ)) (u := t) (s := w) (m := s) (t := u) hsu
    Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
    (Complex.continuous_ofReal.comp_continuousOn h.cont)
    (fun x hx y hy he => h.mono.injOn hx hy (Complex.ofReal_injective he))
    (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := h.onto hy
      exact ⟨x, hx, congrArg Complex.ofReal hxy⟩)
  have h1 : ∀ y ∈ Icc t w, φ (χ y) = y := fun y hy => Complex.ofReal_injective (hχ y hy)
  have h2 : ∀ x ∈ Icc s u, χ (φ x) = x := fun x hx =>
    h.mono.injOn (hχm (hm hx)) hx (h1 _ (hm hx))
  refine ⟨χ, ⟨?_, hχc, ?_, ?_, fun x hx => ⟨φ x, hm hx, h2 x hx⟩, ?_⟩, h1, h2⟩
  · intro x hx y hy hxy
    by_contra hc
    have h3 := h.mono.monotoneOn (hχm hy) (hχm hx) (not_lt.1 hc)
    rw [h1 x hx, h1 y hy] at h3
    exact absurd hxy (not_lt.2 h3)
  · have h3 := h2 s (left_mem_Icc.2 hsu)
    rwa [h.left] at h3
  · have h3 := h2 u (right_mem_Icc.2 hsu)
    rwa [h.right] at h3
  · intro y hy
    rw [h.pos _ (hχm hy), h1 y hy]

theorem corr_trans {a b c : Passage} {s u t w p q : ℝ} {φ ψ : ℝ → ℝ} (hsu : s ≤ u)
    (h1 : Corr a b s u t w φ) (h2 : Corr b c t w p q ψ) : Corr a c s u p q (ψ ∘ φ) :=
  ⟨h2.mono.comp h1.mono (h1.maps hsu), h2.cont.comp h1.cont (h1.maps hsu),
    (congrArg ψ h1.left).trans h2.left, (congrArg ψ h1.right).trans h2.right,
    h2.onto.comp h1.onto,
    fun x hx => (h1.pos x hx).trans (h2.pos _ (h1.maps hsu hx))⟩

theorem corr_sub {a b : Passage} {s u t w s' u' : ℝ} {φ : ℝ → ℝ} (h : Corr a b s u t w φ)
    (h1 : s ≤ s') (h2 : s' ≤ u') (h3 : u' ≤ u) : Corr a b s' u' (φ s') (φ u') φ := by
  have hsub : Icc s' u' ⊆ Icc s u := Icc_subset_Icc h1 h3
  exact ⟨h.mono.mono hsub, h.cont.mono hsub, rfl, rfl,
    intermediate_value_Icc h2 (h.cont.mono hsub), fun x hx => h.pos x (hsub hx)⟩

theorem good_sub {a b : Passage} {k s u s' u' x : ℝ} {φ : ℝ → ℝ} (h : Good a b k s u φ x)
    (hsub : Icc s' u' ⊆ Icc s u) : Good a b k s' u' φ x := by
  unfold N27_3.Good at h ⊢
  filter_upwards [h] with r hr h1 h2 h3
  exact hr (hsub h1) (hsub h2) h3

theorem near_pair {s u x : ℝ} {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc s u)) (hx : x ∈ Icc s u)
    {P : ℝ × ℝ → Prop} (h : ∀ᶠ r in 𝓝 (φ x, φ x), P r) :
    ∀ᶠ r in 𝓝 (x, x), r.1 ∈ Icc s u → r.2 ∈ Icc s u → P (φ r.1, φ r.2) := by
  have ht : Tendsto φ (𝓝[Icc s u] x) (𝓝 (φ x)) := hc x hx
  rw [nhds_prod_eq] at h
  have h1 := (ht.prodMap ht).eventually h
  rw [← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with r hr h2 h3
  exact hr ⟨h2, h3⟩

theorem good_trans {a b c : Passage} {k s u t w x : ℝ} {φ ψ : ℝ → ℝ} (hsu : s ≤ u)
    (h : Corr a b s u t w φ) (g1 : Good a b k s u φ x) (g2 : Good b c k t w ψ (φ x))
    (hx : x ∈ Icc s u) : Good a c k s u (ψ ∘ φ) x := by
  unfold N27_3.Good at g1 g2 ⊢
  filter_upwards [g1, near_pair h.cont hx g2] with r hr1 hr2 h3 h4 h5
  exact (hr1 h3 h4 h5).trans
    (hr2 h3 h4 (h.maps hsu h3) (h.maps hsu h4) (h.mono h3 h4 h5))

theorem good_symm {a b : Passage} {k s u t w y : ℝ} {φ χ : ℝ → ℝ} (htw : t ≤ w)
    (h : Corr b a t w s u χ) (h1 : ∀ y ∈ Icc t w, φ (χ y) = y) (hy : y ∈ Icc t w)
    (g : Good a b k s u φ (χ y)) : Good b a k t w χ y := by
  unfold N27_3.Good at g ⊢
  filter_upwards [near_pair h.cont hy g] with r hr h3 h4 h5
  have h6 := hr h3 h4 (h.maps htw h3) (h.maps htw h4) (h.mono h3 h4 h5)
  rw [h1 _ h3, h1 _ h4] at h6
  exact h6.symm

theorem near_right {g : ℝ → ℝ} {l u m : ℝ} (hlu : l < u) (hg : ContinuousOn g (Icc l u))
    (hm : g l < m) : ∃ x ∈ Ioc l u, g x < m := by
  have h1 : Tendsto g (𝓝[>] l) (𝓝 (g l)) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hlu]
    exact (hg l (left_mem_Icc.2 hlu.le)).mono Ioc_subset_Icc_self
  obtain ⟨x, hx1, hx2⟩ :=
    ((h1.eventually (Iio_mem_nhds hm)).and (Ioc_mem_nhdsGT hlu)).exists
  exact ⟨x, hx2, hx1⟩

/-- The correspondence contained in a common local reading. -/
theorem corr_of_read {a c : Passage} {k s w : ℝ} (h : SameRead k a c s w) :
    ∃ e : ℝ, 0 < e ∧ ∃ ψ : ℝ → ℝ, ψ s = w ∧ Icc (s - e) (s + e) ⊆ a.I ∧
      (∀ x ∈ Icc (s - e) (s + e), ψ x ∈ c.I) ∧
      ∀ l u, s - e ≤ l → l < u → u ≤ s + e →
        Corr a c l u (ψ l) (ψ u) ψ ∧ ∀ x ∈ Icc l u, Good a c k l u ψ x := by
  obtain ⟨-, -, -, -, J, hJ, hJa, ψ, hψ, hm, hmo, hco, hp, hr⟩ := h
  obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
  rw [Real.closedBall_eq_Icc] at hsub
  refine ⟨e, he, ψ, hψ, hsub.trans hJa, fun x hx => hm (hsub hx), fun l u hl hlu hu => ?_⟩
  have hs : Icc l u ⊆ J := (Icc_subset_Icc hl hu).trans hsub
  refine ⟨⟨hmo.mono hs, hco.mono hs, rfl, rfl,
    intermediate_value_Icc hlu.le (hco.mono hs), fun x hx => (hp x (hs hx)).symm⟩, fun x _ => ?_⟩
  unfold N27_3.Good
  exact Eventually.of_forall fun r h1 h2 h3 => hr r.1 (hs h1) r.2 (hs h2) h3

/-! ### Rides and correspondences -/

theorem Rides.corr {a b : Passage} {k r s : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f) :
    Corr a b r s (f r) (f s) f :=
  ⟨h.2.2.1, h.2.2.2.1, rfl, rfl, intermediate_value_Icc h.1.le h.2.2.2.1,
    fun x hx => (h.2.2.2.2.1 x hx).2.2.symm⟩

theorem Rides.good {a b : Passage} {k r s : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f)
    {x : ℝ} (hx : x ∈ Icc r s) : Good a b k r s f x := h.2.2.2.2.2 x hx

theorem Rides.injOn {a b : Passage} {k r s : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f) :
    InjOn a.pos (Icc r s) := by
  intro x hx y hy hxy
  have h1 := h.2.2.2.2.1 x hx
  have h2 := h.2.2.2.2.1 y hy
  exact h.2.2.1.injOn hx hy
    (fresh_inj h1.2.1 h2.2.1 (h1.2.2.trans (hxy.trans h2.2.2.symm)))

theorem rides_of_corr {a b : Passage} {k r s t w x₀ : ℝ} {f : ℝ → ℝ} (hrs : r < s)
    (hI : Icc r s ⊆ a.I) (hma : Moving a r s) (h : Corr a b r s t w f)
    (hfr : ∀ y ∈ Icc t w, b.fresh y) (hx : x₀ ∈ Icc r s) (hg : Good a b k r s f x₀) :
    Rides a b k r s f :=
  ⟨hrs, hI, h.mono, h.cont,
    fun x hx' => ⟨(hfr _ (h.maps hrs.le hx')).2.1.1, hfr _ (h.maps hrs.le hx'),
      (h.pos x hx').symm⟩,
    fun _ hx' => N27_3.good_const hrs h hma (fun y hy => (hfr y hy).1) hx hx' hg⟩

theorem Rides.mono {a b : Passage} {k r s s' : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f)
    (h1 : r < s') (h2 : s' ≤ s) : Rides a b k r s' f := by
  have hsub : Icc r s' ⊆ Icc r s := Icc_subset_Icc_right h2
  refine ⟨h1, hsub.trans h.2.1, h.2.2.1.mono hsub, h.2.2.2.1.mono hsub,
    fun x hx => h.2.2.2.2.1 x (hsub hx), fun x hx => ?_⟩
  filter_upwards [h.2.2.2.2.2 x (hsub hx)] with y hy h3 h4 h5
  exact hy (hsub h3) (hsub h4) h5

theorem Rides.start_eq {a b : Passage} {k r s s' : ℝ} {f f' : ℝ → ℝ} (h : Rides a b k r s f)
    (h' : Rides a b k r s' f') : f r = f' r := by
  have h1 := h.2.2.2.2.1 r (left_mem_Icc.2 h.1.le)
  have h2 := h'.2.2.2.2.1 r (left_mem_Icc.2 h'.1.le)
  exact fresh_inj h1.2.1 h2.2.1 (h1.2.2.trans h2.2.2.symm)

theorem below_pair {r s : ℝ} (h : r < s) : ∀ᶠ y in 𝓝 (r, r), y.1 < s ∧ y.2 < s :=
  ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨h, h⟩

end IGBlueprint.Lib.N28_2
