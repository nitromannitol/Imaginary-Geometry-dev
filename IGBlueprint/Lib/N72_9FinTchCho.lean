import IGBlueprint.Lib.N46_3FinCut
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 72.9, `TouchStep`: how a filling chord takes the real line

`Dent c`: every past of the curve `c` meets the real line in an interval (`conn`), and a past which contains a real interval contains a half ball
at each of its points (`fat`). `dent_of`: this holds if the pasts at a dense set of times are bounded by two arms which meet the line only at their
feet (`Feet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_9FinTch
open IGBlueprint IGBlueprint.Lib

/-- The past of a curve. -/
def past (c : Curve) (τ : ℝ) : Set Sph := c.run '' Icc 0 τ

structure Dent (c : Curve) : Prop where
  conn : ∀ τ ∈ Icc (0:ℝ) 1, OrdConnected {x : ℝ | realPt x ∈ past c τ}
  fat : ∀ τ ∈ Icc (0:ℝ) 1, ∀ a b x : ℝ, a < x → x < b → (∀ y ∈ Ioo a b, realPt y ∈ past c τ) →
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧ O ∩ half ⊆ past c τ

/-- The past at the visit of `y` lies between two arms. -/
def Feet (c : Curve) (y : ℂ) : Prop := ∃ (t l r : ℝ) (A S : Set Sph), c.times (pt y) = {t} ∧ l ≤ r ∧ IsOpen A ∧ A ⊆ half ∧ past c t = closure A ∧
  IsClosed S ∧ frontier A = realPt '' Icc l r ∪ S ∧ ∀ x, realPt x ∈ S → x = l ∨ x = r

theorem run_cont (c : Curve) : Continuous c.run := N59_2Fin.continuous_run c

theorem past_mono {c : Curve} {s t : ℝ} (h : s ≤ t) : past c s ⊆ past c t := image_mono (Icc_subset_Icc_right h)

theorem past_closed (c : Curve) (τ : ℝ) : IsClosed (past c τ) := (isCompact_Icc.image (run_cont c)).isClosed

theorem real_inj : Function.Injective realPt := fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)

theorem real_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = (x : ℂ) := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1] at h2; simp at h2

theorem pt_open {U : Set ℂ} (h : IsOpen U) : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U h

/-- The real points of the closure of such a set. -/
theorem real_in {A S : Set Sph} {l r : ℝ} (hh : A ⊆ half) (hf : frontier A = realPt '' Icc l r ∪ S)
    (hS : ∀ x, realPt x ∈ S → x = l ∨ x = r) (hlr : l ≤ r) {x : ℝ} : realPt x ∈ closure A ↔ x ∈ Icc l r := by
  constructor
  · intro h
    have h1 : realPt x ∈ frontier A := ⟨h, fun h2 => real_not_half x (hh (interior_subset h2))⟩
    rw [hf] at h1
    rcases h1 with ⟨y, hy, e⟩ | h1
    · rwa [← real_inj e]
    · rcases hS x h1 with rfl | rfl
      · exact ⟨le_rfl, hlr⟩
      · exact ⟨hlr, le_rfl⟩
  · intro h
    have : realPt x ∈ frontier A := by rw [hf]; exact Or.inl ⟨x, h, rfl⟩
    exact this.1

/-- **A half ball at an interior point of the base.** -/
theorem half_ball {A S : Set Sph} {l r : ℝ} (hA : IsOpen A) (hh : A ⊆ half) (hSc : IsClosed S) (hf : frontier A = realPt '' Icc l r ∪ S)
    (hS : ∀ x, realPt x ∈ S → x = l ∨ x = r) {x : ℝ} (hx : x ∈ Ioo l r) : ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧ O ∩ half ⊆ A := by
  have h1 : realPt x ∉ S := fun h => by
    rcases hS x h with e | e
    · exact hx.1.ne e.symm
    · exact hx.2.ne e
  have h2 : IsOpen (pt ⁻¹' Sᶜ) := hSc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h2 (x : ℂ) h1
  have hO : IsOpen (pt '' ball (x : ℂ) δ) := pt_open isOpen_ball
  have hxO : realPt x ∈ pt '' ball (x : ℂ) δ := ⟨_, mem_ball_self hδ, rfl⟩
  refine ⟨_, hO, hxO, ?_⟩
  have he : pt '' ball (x : ℂ) δ ∩ half = pt '' (ball (x : ℂ) δ ∩ H) := (image_inter OnePoint.coe_injective).symm
  have hc : IsPreconnected (pt '' ball (x : ℂ) δ ∩ half) := by
    rw [he]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hxc : realPt x ∈ closure A := by
    have : realPt x ∈ frontier A := by rw [hf]; exact Or.inl ⟨x, Ioo_subset_Icc_self hx, rfl⟩
    exact this.1
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hxc _ hO hxO
  refine hc.subset_left_of_subset_union hA isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) ⟨q, ⟨hq1, hh hq2⟩, hq2⟩
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  have h3 : p ∈ frontier A := ⟨hn.2, fun h => hn.1 (interior_subset h)⟩
  rw [hf] at h3
  rcases h3 with ⟨y, -, e⟩ | h3
  · exact real_not_half y (e ▸ hp.2)
  · obtain ⟨z, hz, rfl⟩ := hp.1
    exact hb hz h3

/-- **`Dent` from the arms at a dense set of visits.** -/
theorem dent_of {c : Curve} {z : ℕ → ℂ} (hfull : c.trace = closure half) (hd : c.denseVisits z) (hf : ∀ i, Feet c (z i)) : Dent c := by
  -- between two times there is a visit with arms
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∃ (l r : ℝ) (A S : Set Sph), l ≤ r ∧ IsOpen A ∧ A ⊆ half ∧ past c t = closure A ∧
      IsClosed S ∧ frontier A = realPt '' Icc l r ∪ S ∧ ∀ x, realPt x ∈ S → x = l ∨ x = r := fun a b ha hab hb => by
    have hm : (a + b) / 2 ∈ closure (range fun i => c.firstTime {pt (z i)}) := hd.2 ⟨by linarith, by linarith⟩
    obtain ⟨_, h1, i, rfl⟩ := mem_closure_iff.1 hm (Ioo a b) isOpen_Ioo ⟨by linarith, by linarith⟩
    obtain ⟨t, l, r, A, S, h2, h3⟩ := hf i
    have h4 : c.firstTime {pt (z i)} ∈ Ioo a b := h1
    rw [N46_3Fin.first_of_times h2] at h4
    exact ⟨t, h4, l, r, A, S, h3⟩
  have hreal : ∀ x : ℝ, realPt x ∈ c.trace := fun x => by rw [hfull]; exact N9_8.realPt_mem_closure_half x
  refine ⟨fun τ hτ => ⟨fun x hx y hy w hw => ?_⟩, fun τ hτ a b x hax hxb hab => ?_⟩
  · rcases eq_or_lt_of_le hτ.2 with rfl | h1
    · exact hreal w
    -- the point is visited before each later visit, so before `τ`
    have hlater : ∀ s, τ < s → s ≤ 1 → realPt w ∈ past c s := fun s hs hs1 => by
      obtain ⟨t, ht, l, r, A, S, hlr, hA, hh, hp, -, hfr, hS⟩ := key τ s hτ.1 hs hs1
      have hxA : realPt x ∈ closure A := hp ▸ past_mono ht.1.le hx
      have hyA : realPt y ∈ closure A := hp ▸ past_mono ht.1.le hy
      rw [real_in hh hfr hS hlr] at hxA hyA
      have : realPt w ∈ closure A := (real_in hh hfr hS hlr).2 ⟨hxA.1.trans hw.1, hw.2.trans hyA.2⟩
      exact past_mono ht.2.le (hp ▸ this)
    set T : Set ℝ := Icc 0 1 ∩ c.run ⁻¹' {realPt w} with hT
    have hTc : IsCompact T := isCompact_Icc.inter_right ((isClosed_singleton).preimage (run_cont c))
    obtain ⟨u, hu, hu'⟩ := hreal w
    obtain ⟨m, hm, hmin⟩ := hTc.exists_isMinOn ⟨u, hu, hu'⟩ continuousOn_id
    refine ⟨m, ⟨hm.1.1, le_of_forall_gt_imp_ge_of_dense fun s hs => ?_⟩, hm.2⟩
    rcases le_total s 1 with h2 | h2
    · obtain ⟨v, hv, e⟩ := hlater s hs h2
      exact (hmin ⟨⟨hv.1, hv.2.trans h2⟩, e⟩ : m ≤ v).trans hv.2
    · exact hm.1.2.trans h2
  · -- a point of an interval which is not the tip
    have pick : ∀ p q : ℝ, p < q → Ioo p q ⊆ Ioo a b → ∃ y ∈ Ioo p q, ∃ s ∈ Ico 0 τ, c.run s = realPt y := fun p q hpq hsub => by
      have h1 : ∃ y ∈ Ioo p q, realPt y ≠ c.run τ := by
        by_contra! h
        have e := (h ((2 * p + q) / 3) ⟨by linarith, by linarith⟩).trans (h ((p + 2 * q) / 3) ⟨by linarith, by linarith⟩).symm
        have := real_inj e
        linarith
      obtain ⟨y, hy, hne⟩ := h1
      obtain ⟨s, hs, e⟩ := hab y (hsub hy)
      exact ⟨y, hy, s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => hne (by rw [← e, h])⟩, e⟩
    obtain ⟨y₁, h1, s₁, h2, e1⟩ := pick a x hax (Ioo_subset_Ioo_right hxb.le)
    obtain ⟨y₂, h3, s₂, h4, e2⟩ := pick x b hxb (Ioo_subset_Ioo_left hax.le)
    obtain ⟨t, ht, l, r, A, S, hlr, hA, hh, hp, hSc, hfr, hS⟩ := key (max s₁ s₂) τ (h2.1.trans (le_max_left _ _)) (max_lt h2.2 h4.2) hτ.2
    have g1 : realPt y₁ ∈ closure A := hp ▸ ⟨s₁, ⟨h2.1, (le_max_left _ _).trans ht.1.le⟩, e1⟩
    have g2 : realPt y₂ ∈ closure A := hp ▸ ⟨s₂, ⟨h4.1, (le_max_right _ _).trans ht.1.le⟩, e2⟩
    rw [real_in hh hfr hS hlr] at g1 g2
    obtain ⟨O, o1, o2, o3⟩ := half_ball hA hh hSc hfr hS ⟨g1.1.trans_lt h1.2, h3.1.trans_le g2.2⟩
    exact ⟨O, o1, o2, fun p hp' => past_mono ht.2.le (hp ▸ subset_closure (o3 hp'))⟩

end IGBlueprint.Lib.N72_9FinTch
