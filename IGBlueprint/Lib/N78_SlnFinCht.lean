import IGBlueprint.Lib.N78_SlnFinCod
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N78_RingMap

/-!
# Node 78.1, `SecondFromStub`: the stub fixes the chart of a face

`chart_eq`: two charts with the conditions `ChartOK` for the same stub and the same marked point are equal, and so are the clocks of their
walls. They have the same image (`range_sub`), so they differ by a real Möbius map; the clock of the stub increases along the right wall
and decreases along the left one, so this map fixes `0` and `∞` (`N6_6.mobius_id`); the marked point fixes the scale.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq isOpen_Hp)
open IGBlueprint.Lib.N50_2Fin (Khf inK rlK rlK_cont ifK)
open QuantumZipper.CA (realMobius)

local notation "I" => unitInterval

/-- The map of the sphere of a chart. -/
def sm (f : C(Khf, Sph)) : SphereMap := fun y => open Classical in if h : y ∈ closure half then f ⟨y, h⟩ else pole

theorem sm_eq (f : C(Khf, Sph)) (y : Khf) : sm f y = f y := dite_eq_left y.2

theorem sm_cont (f : C(Khf, Sph)) : ContinuousOn (sm f) (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun y => (sm_eq f y).symm

theorem Khf_cases (y : Khf) : (∃ z : Hs, y = inK z) ∨ y = ifK ∨ ∃ x : ℝ, y = rlK x := by
  by_cases hn : y.1 ∈ half
  · obtain ⟨z, hz, e⟩ := hn
    exact Or.inl ⟨⟨z, hz⟩, Subtype.ext e.symm⟩
  · rcases N77_5Second.closure_half_sub y.2 hn with h | ⟨x, h⟩
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ⟨x, Subtype.ext h⟩)

theorem tendsto_ifK : Tendsto (fun x : ℝ => rlK x) atTop (𝓝 ifK) := by
  refine tendsto_subtype_rng.2 ?_
  have h1 : Tendsto (Complex.ofReal) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact]
    exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  exact OnePoint.tendsto_coe_infty.comp h1

theorem dense_inK : DenseRange inK := by
  intro y
  have h1 : y.1 ∈ closure (Subtype.val '' range inK) := by
    have : Subtype.val '' range inK = half := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z.1, z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    rw [this]; exact y.2
  exact closure_subtype.2 h1

variable {p : RawCurve} {w : ℂ} {k k' : Cht} {X : ℕ → ℕ → I}

namespace ChartOK

theorem bdry (h : ChartOK p w k) {x : ℝ} : k.1 (rlK x) ∈ range p := by
  have hT : IsClosed (range p) := (isCompact_range p.continuous).isClosed
  have ne : ∀ x : ℝ, x ≠ 0 → k.1 (rlK x) ∈ range p := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h1 | h1
    · have := h.wQ (Real.log (-x))
      rw [Real.exp_log (by linarith), neg_neg] at this
      exact ⟨_, this.symm⟩
    · have := h.wP (Real.log x)
      rw [Real.exp_log h1] at this
      exact ⟨_, this.symm⟩
  by_cases hx : x = 0
  · subst hx
    have hc : Continuous fun x : ℝ => k.1 (rlK x) := k.1.continuous.comp rlK_cont
    exact hT.mem_of_tendsto (hc.continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)) (eventually_mem_nhdsWithin.mono fun x hx => ne x hx)
  · exact ne x hx

theorem bdry' (h : ChartOK p w k) : k.1 ifK ∈ range p := by
  have hT : IsClosed (range p) := (isCompact_range p.continuous).isClosed
  exact hT.mem_of_tendsto ((k.1.continuous.tendsto _).comp tendsto_ifK) (Eventually.of_forall fun x => h.bdry)

theorem ext_eq (z : Hs) : ext0 k.2.1 z.1 = k.2.1 z := ext0_eq _ z.2

theorem injOn (h : ChartOK p w k) : InjOn (ext0 k.2.1) H := by
  intro z hz z' hz' e
  by_contra hn
  refine h.inj ⟨z, hz⟩ ⟨z', hz'⟩ (fun e' => hn (congrArg Subtype.val e')) ?_
  rwa [← ext_eq, ← ext_eq]

theorem image (h : ChartOK p w k) : IsOpen (ext0 k.2.1 '' H) :=
  N78_RingMap.isOpen_image isOpen_Hp h.hol h.injOn isOpen_Hp Subset.rfl

/-- Two charts at the same point have the same image. -/
theorem range_sub (h : ChartOK p w k) (h' : ChartOK p w k') : ext0 k'.2.1 '' H ⊆ ext0 k.2.1 '' H := by
  set D : Set Sph := pt '' (ext0 k.2.1 '' H) with hD
  have hDo : IsOpen D := OnePoint.isOpenEmbedding_coe.isOpenMap _ h.image
  have hcl : closure D ⊆ D ∪ range p := by
    have hK : IsClosed (range k.1) := (isCompact_range k.1.continuous).isClosed
    have h1 : D ⊆ range k.1 := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨inK ⟨z, hz⟩, by rw [h.val, ← ext_eq]⟩
    intro y hy
    obtain ⟨q, rfl⟩ := closure_minimal h1 hK hy
    rcases Khf_cases q with ⟨z, rfl⟩ | rfl | ⟨x, rfl⟩
    · exact Or.inl ⟨_, ⟨z.1, z.2, rfl⟩, by rw [h.val, ← ext_eq]⟩
    · exact Or.inr h.bdry'
    · exact Or.inr h.bdry
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hconn : IsPreconnected (pt '' (ext0 k'.2.1 '' H)) :=
    (hHc.image _ h'.hol.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨z₀, -, hz₀⟩ := h.mark
  obtain ⟨z₁, -, hz₁⟩ := h'.mark
  have hne : (pt '' (ext0 k'.2.1 '' H) ∩ D).Nonempty :=
    ⟨pt w, ⟨w, ⟨z₁.1, z₁.2, by rw [ext_eq, hz₁]⟩, rfl⟩, ⟨w, ⟨z₀.1, z₀.2, by rw [ext_eq, hz₀]⟩, rfl⟩⟩
  have hsub := hconn.subset_left_of_subset_union hDo (isClosed_closure (s := D)).isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hy : pt (ext0 k'.2.1 z) ∈ closure D
      · refine Or.inl ((hcl hy).resolve_right ?_)
        rintro ⟨t, ht⟩
        exact h'.off ⟨z, hz⟩ t (by rw [← ext_eq]; exact ht.symm)
      · exact Or.inr hy) hne
  intro y hy
  obtain ⟨y', hy', e⟩ := hsub ⟨y, hy, rfl⟩
  exact OnePoint.coe_injective e ▸ hy'

/-- The two charts differ by a real Möbius map. -/
theorem mobius (h : ChartOK p w k) (h' : ChartOK p w k') : ∃ a b c d : ℝ, 0 < a * d - b * c ∧
    ∀ z ∈ H, realMobius a b c d z ∈ H ∧ ext0 k'.2.1 z = ext0 k.2.1 (realMobius a b c d z) := by
  set F := ext0 k.2.1 with hF
  set F' := ext0 k'.2.1 with hF'
  have hV : F' '' H = F '' H := subset_antisymm (h.range_sub h') (h'.range_sub h)
  set g : ℂ → ℂ := fun z => Function.invFunOn F H (F' z) with hg
  have hmem : ∀ z ∈ H, F' z ∈ F '' H := fun z hz => hV ▸ mem_image_of_mem _ hz
  have hg1 : ∀ z ∈ H, g z ∈ H := fun z hz => Function.invFunOn_mem (hmem z hz)
  have hg2 : ∀ z ∈ H, F (g z) = F' z := fun z hz => Function.invFunOn_eq (hmem z hz)
  have hgd : DifferentiableOn ℂ g H :=
    (N78_RingMap.differentiableOn_invFunOn isOpen_Hp h.hol h.injOn).comp h'.hol fun z hz => hmem z hz
  have hgb : BijOn g H H := by
    refine ⟨hg1, fun z hz z' hz' e => h'.injOn hz hz' (by rw [← hF', ← hg2 z hz, ← hg2 z' hz', e]), fun v hv => ?_⟩
    obtain ⟨z, hz, e⟩ := (hV ▸ mem_image_of_mem F hv : F v ∈ F' '' H)
    exact ⟨z, hz, h.injOn (hg1 z hz) hv (by rw [← hF, hg2 z hz, e])⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := N17_1Fin.exists_mobius N17_2Close.stripChart_id hgd hgb
  refine ⟨a, b, c, d, hdet, fun z hz => ?_⟩
  have e : g z = realMobius a b c d z := OnePoint.coe_injective (hM z hz)
  rw [← e]
  exact ⟨hg1 z hz, (hg2 z hz).symm⟩

theorem sm_pt (h : ChartOK p w k) {z : ℂ} (hz : z ∈ H) : sm k.1 (pt z) = pt (ext0 k.2.1 z) := by
  have := h.val ⟨z, hz⟩
  rw [← ext_eq] at this
  rw [← this]
  exact sm_eq k.1 (inK ⟨z, hz⟩)

theorem rl_eq (h : ChartOK p w k) (h' : ChartOK p w k') {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (hM : ∀ z ∈ H, realMobius a b c d z ∈ H ∧ ext0 k'.2.1 z = ext0 k.2.1 (realMobius a b c d z)) {t : ℝ} (hd : c * t + d ≠ 0) :
    k'.1 (rlK t) = k.1 (rlK ((a * t + b) / (c * t + d))) := by
  have := N6_6.bdry_eq (sm_cont k'.1) (sm_cont k.1) hdet (fun z hz => by
    rw [h'.sm_pt hz, h.sm_pt (hM z hz).1, (hM z hz).2]) hd
  exact (sm_eq k'.1 (rlK t)).symm.trans (this.trans (sm_eq k.1 (rlK _)))

end ChartOK

/-- Between two times of a strictly increasing clock there is one with a value which is taken once. -/
theorem OnceOK.exists_between (hO : OnceOK p X) {P : C(ℝ, I)} (hP : StrictMono P) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, ∀ u : I, p u = p (P z) → u = P z := by
  have hd := denseRange_denseSeq I
  have h1 := hP hxy
  obtain ⟨m, h2, h3⟩ := _root_.exists_between h1
  obtain ⟨i, h4⟩ := hd.exists_mem_open isOpen_Ioo ⟨_, (_root_.exists_between h2).choose_spec⟩
  obtain ⟨j, h5⟩ := hd.exists_mem_open isOpen_Ioo ⟨_, (_root_.exists_between h3).choose_spec⟩
  obtain ⟨h6, h7⟩ := hO.mem i j (h4.2.trans h5.1)
  obtain ⟨z, hz, e⟩ := intermediate_value_Ioo hxy.le P.continuous.continuousOn (show X i j ∈ Ioo (P x) (P y) from ⟨h4.1.trans h6, h7.trans h5.2⟩)
  refine ⟨z, hz, fun u hu => ?_⟩
  rw [e] at hu ⊢
  by_contra hn
  exact hO.once i j u hn hu

/-- The clock of the stub cannot increase on one side and be read on the other wall through an increasing map. -/
theorem OnceOK.no_flip (hO : OnceOK p X) {P Q : C(ℝ, I)} (hP : StrictMono P) (hQ : StrictMono Q) {x₁ x₂ : ℝ} (h0 : 0 < x₁)
    (h12 : x₁ < x₂) {g : ℝ → ℝ} (hg : StrictMonoOn g (Icc x₁ x₂)) (hn : ∀ t ∈ Icc x₁ x₂, g t < 0)
    (e : ∀ t ∈ Icc x₁ x₂, p (P (Real.log t)) = p (Q (Real.log (-g t)))) : False := by
  obtain ⟨m, h1, h2⟩ := _root_.exists_between (Real.log_lt_log h0 h12)
  obtain ⟨z₁, hz₁, s₁⟩ := hO.exists_between hP h1
  obtain ⟨z₂, hz₂, s₂⟩ := hO.exists_between hP h2
  have hm : ∀ z ∈ Ioo (Real.log x₁) (Real.log x₂), Real.exp z ∈ Icc x₁ x₂ := fun z hz =>
    ⟨((Real.log_lt_iff_lt_exp h0).1 hz.1).le, ((Real.lt_log_iff_exp_lt (h0.trans h12)).1 hz.2).le⟩
  have m₁ := hm z₁ ⟨hz₁.1, hz₁.2.trans h2⟩
  have m₂ := hm z₂ ⟨h1.trans hz₂.1, hz₂.2⟩
  have e₁ := e _ m₁
  have e₂ := e _ m₂
  rw [Real.log_exp] at e₁ e₂
  have f₁ := s₁ _ e₁.symm
  have f₂ := s₂ _ e₂.symm
  have hzz : z₁ < z₂ := hz₁.2.trans hz₂.1
  have h3 := hg m₁ m₂ (Real.exp_lt_exp.2 hzz)
  have h4 := hQ (Real.log_lt_log (by linarith [hn _ m₂]) (neg_lt_neg h3))
  rw [f₁, f₂] at h4
  exact absurd (hP hzz) (not_lt.2 h4.le)

theorem mob_mono {a b c d x y : ℝ} (hdet : 0 < a * d - b * c) (h : ∀ t ∈ Icc x y, c * t + d ≠ 0) :
    StrictMonoOn (fun t => (a * t + b) / (c * t + d)) (Icc x y) := by
  intro s hs t ht hst
  have hpos : 0 < (c * s + d) * (c * t + d) := by
    by_contra hn
    have hz : (0 : ℝ) ∈ uIcc (c * s + d) (c * t + d) := by
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h1, h2⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (f := fun t => c * t + d) (by fun_prop) hz
    rw [uIcc_of_le hst.le] at hr
    exact h r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ e
  have h1 := h s hs
  have h2 := h t ht
  have e : (a * t + b) / (c * t + d) - (a * s + b) / (c * s + d) = (a * d - b * c) * (t - s) / ((c * s + d) * (c * t + d)) := by
    rw [div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero h1 h2)]; ring
  have : 0 < (a * t + b) / (c * t + d) - (a * s + b) / (c * s + d) := by
    rw [e]; exact div_pos (mul_pos hdet (by linarith)) hpos
  show (a * s + b) / (c * s + d) < (a * t + b) / (c * t + d)
  linarith

theorem pole_free {c d t : ℝ} (h : c * t + d ≠ 0) : ∃ ε > 0, ∀ s ∈ Icc (t - ε) (t + ε), c * s + d ≠ 0 := by
  have : ∀ᶠ s in 𝓝 t, c * s + d ≠ 0 := (by fun_prop : Continuous fun s : ℝ => c * s + d).continuousAt.eventually_ne h
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨ε / 2, half_pos hε, fun s hs => h1 ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- The Möbius map between two charts keeps the two walls. -/
theorem ChartOK.signs (hO : OnceOK p X) (h : ChartOK p w k) (h' : ChartOK p w k') {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (hM : ∀ z ∈ H, realMobius a b c d z ∈ H ∧ ext0 k'.2.1 z = ext0 k.2.1 (realMobius a b c d z)) :
    (∀ t : ℝ, 0 < t → c * t + d ≠ 0 → 0 < (a * t + b) * (c * t + d)) ∧ ∀ t : ℝ, t < 0 → (a * t + b) * (c * t + d) ≤ 0 := by
  have rl := fun {t : ℝ} (hd : c * t + d ≠ 0) => h.rl_eq h' hdet hM hd
  constructor
  · intro t ht hd
    by_contra hn
    have hg : (a * t + b) / (c * t + d) ≤ 0 := by
      have e : (a * t + b) / (c * t + d) = (a * t + b) * (c * t + d) / (c * t + d) ^ 2 := by field_simp
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (sq_nonneg _)
    obtain ⟨ε, hε, hf⟩ := pole_free hd
    set δ := min ε (t / 2) with hδ
    have hδ0 : 0 < δ := lt_min hε (by linarith)
    have hδ1 := min_le_left ε (t / 2)
    have hδ2 := min_le_right ε (t / 2)
    have hfree : ∀ s ∈ Icc (t - δ) t, c * s + d ≠ 0 := fun s hs => hf s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmono := mob_mono hdet hfree
    have hneg : ∀ s ∈ Icc (t - δ) (t - δ / 2), (a * s + b) / (c * s + d) < 0 := fun s hs =>
      (hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, le_rfl⟩ (by linarith [hs.2])).trans_le hg
    refine hO.no_flip h'.mP h.mQ (x₁ := t - δ) (x₂ := t - δ / 2) (by linarith) (by linarith)
      (hmono.mono (Icc_subset_Icc_right (by linarith))) hneg fun s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have e1 := h'.wP (Real.log s)
    have e2 := h.wQ (Real.log (-((a * s + b) / (c * s + d))))
    rw [Real.exp_log hs0] at e1
    rw [Real.exp_log (by linarith [hneg s hs]), neg_neg] at e2
    rw [← e1, ← e2]
    exact rl (hfree s ⟨hs.1, by linarith [hs.2]⟩)
  · intro t ht
    by_contra hn
    rw [not_le] at hn
    have hd : c * t + d ≠ 0 := by rintro e; rw [e, mul_zero] at hn; exact lt_irrefl _ hn
    have hg : 0 < (a * t + b) / (c * t + d) := by
      have e : (a * t + b) / (c * t + d) = (a * t + b) * (c * t + d) / (c * t + d) ^ 2 := by field_simp
      rw [e]; exact div_pos hn (by positivity)
    obtain ⟨ε, hε, hf⟩ := pole_free hd
    set δ := min ε (-t / 2) with hδ
    have hδ0 : 0 < δ := lt_min hε (by linarith)
    have hδ1 := min_le_left ε (-t / 2)
    have hδ2 := min_le_right ε (-t / 2)
    have hfree : ∀ s ∈ Icc t (t + δ), c * s + d ≠ 0 := fun s hs => hf s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmono := mob_mono hdet hfree
    have hpos : ∀ s ∈ Icc t (t + δ), 0 < (a * s + b) / (c * s + d) := fun s hs =>
      hg.trans_le (hmono.monotoneOn ⟨le_rfl, by linarith⟩ hs hs.1)
    have hm : ∀ s ∈ Icc (-(t + δ)) (-t), -s ∈ Icc t (t + δ) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine hO.no_flip h'.mQ h.mP (x₁ := -(t + δ)) (x₂ := -t) (by linarith) (by linarith)
      (g := fun s => -((a * -s + b) / (c * -s + d))) (fun s hs u hu hsu => neg_lt_neg (hmono (hm u hu) (hm s hs) (neg_lt_neg hsu)))
      (fun s hs => neg_lt_zero.2 (hpos _ (hm s hs))) fun s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have e1 := h'.wQ (Real.log s)
    have e2 := h.wP (Real.log ((a * -s + b) / (c * -s + d)))
    rw [Real.exp_log hs0] at e1
    rw [Real.exp_log (hpos _ (hm s hs))] at e2
    rw [neg_neg, ← e1, ← e2]
    exact rl (hfree _ (hm s hs))

/-- **The stub and the marked point fix the chart and the clock of the right wall.** -/
theorem chart_eq (hO : OnceOK p X) (h : ChartOK p w k) (h' : ChartOK p w k') : k.1 = k'.1 ∧ k.2.2.1 = k'.2.2.1 := by
  obtain ⟨a, b, c, d, hdet, hM⟩ := h.mobius h'
  obtain ⟨h1, h2⟩ := h.signs hO h' hdet hM
  obtain ⟨l, hl, hl3⟩ : ∃ l : ℝ, 0 < l ∧ (c + d ≠ 0 → a + b = l * (c + d)) := by
    by_cases hcd : c + d = 0
    · exact ⟨1, one_pos, fun h => absurd hcd h⟩
    · have h3 := h1 1 one_pos (by rwa [mul_one])
      rw [mul_one, mul_one] at h3
      refine ⟨(a + b) / (c + d), ?_, fun _ => by field_simp⟩
      have e : (a + b) / (c + d) = (a + b) * (c + d) / (c + d) ^ 2 := by field_simp
      rw [e]; exact div_pos h3 (by positivity)
  have hl0 := hl.ne'
  have sc : ∀ t : ℝ, (a / l * t + b / l) * (c * t + d) = (a * t + b) * (c * t + d) / l := fun t => by field_simp
  obtain ⟨b0, c0, ad⟩ := N6_6.mobius_id (σ := 1) (a := a / l) (b := b / l) (c := c) (d := d) (by norm_num)
    (by have : a / l * d - b / l * c = (a * d - b * c) / l := by field_simp
        rw [this]; exact div_pos hdet hl)
    (fun t ht hd => by rw [one_mul] at ht ⊢; rw [sc]; exact div_pos (h1 t ht hd) hl)
    (fun t ht => by rw [one_mul] at ht ⊢; rw [sc]; exact div_nonpos_of_nonpos_of_nonneg (h2 t ht) hl.le)
    (fun hd => by
      rw [mul_one] at hd
      rw [mul_one, one_mul, mul_one, ← add_div, hl3 hd]; field_simp)
  have hb : b = 0 := by rcases div_eq_zero_iff.1 b0 with h | h; exacts [h, absurd h hl0]
  have ha : a = l * d := by rw [← ad]; field_simp
  have hd0 : d ≠ 0 := by rintro rfl; rw [hb] at hdet; simp at hdet
  have hmob : ∀ z : ℂ, realMobius a b c d z = l * z := by
    intro z
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0
    show ((a : ℂ) * z + b) / ((c : ℂ) * z + d) = _
    rw [hb, c0, ha, Complex.ofReal_zero, Complex.ofReal_mul, zero_mul, zero_add, add_zero, mul_right_comm, mul_div_assoc, div_self hd', mul_one]
  obtain ⟨z₀, n₀, e₀⟩ := h.mark
  obtain ⟨z₁, n₁, e₁⟩ := h'.mark
  have hl1 : l = 1 := by
    obtain ⟨m1, m2⟩ := hM z₁ z₁.2
    rw [hmob] at m1 m2
    have h3 : (l : ℂ) * z₁ = z₀ := h.injOn m1 z₀.2 (by rw [← m2, ChartOK.ext_eq, ChartOK.ext_eq, e₀, e₁])
    have h4 := congrArg norm h3
    rwa [norm_mul, n₀, n₁, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at h4
  have hF : ∀ z : Hs, k.2.1 z = k'.2.1 z := fun z => by
    have := (hM z z.2).2
    rw [hmob, hl1, Complex.ofReal_one, one_mul, ChartOK.ext_eq, ChartOK.ext_eq] at this
    exact this.symm
  have hf : k.1 = k'.1 := by
    have := dense_inK.equalizer k.1.continuous k'.1.continuous (funext fun z => by
      show k.1 (inK z) = k'.1 (inK z)
      rw [h.val, h'.val, hF])
    exact ContinuousMap.ext (congrFun this)
  refine ⟨hf, ContinuousMap.ext fun x => ?_⟩
  by_contra hn
  have ho : ∀ᶠ y in 𝓝 x, k.2.2.1 y ≠ k'.2.2.1 y :=
    (isOpen_ne_fun k.2.2.1.continuous k'.2.2.1.continuous).mem_nhds hn
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 ho
  obtain ⟨z, hz, hs⟩ := hO.exists_between h.mP (show x < x + ε by linarith)
  refine h3 (y := z) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]) (hs _ ?_).symm
  rw [← h.wP, ← h'.wP, hf]

end IGBlueprint.Lib.N78_SlnFin
