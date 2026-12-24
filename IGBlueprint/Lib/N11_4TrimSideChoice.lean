import IGBlueprint.Lib.N11_4TrimSideStmt
import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimFarStmt
import IGBlueprint.Lib.N11_4StageChart

/-!
# Node 11.4: each side of the chart of the alternative chord has its gate

`exists_side_gate`: the two gates, pulled back to the half-plane, are two disjoint crosscuts.  Neither separates the tip from infinity, and neither
lies under the other on the same side, so there is one on each side of the line, with the first visit `rc` of the start of the crossing between
its ends.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### Arcs in the closed half-plane -/

/-- An arc of the closed half-plane with its ends, and only its ends, on the line. -/
structure CrossArc (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  up : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im
  end₀ : (γ 0).im = 0
  end₁ : (γ 1).im = 0

theorem CrossArc.rev {γ : ℝ → ℂ} (h : CrossArc γ) : CrossArc fun t => γ (1 - t) where
  cont := h.cont.comp (continuousOn_const.sub continuousOn_id) fun t ht => ⟨by simpa using ht.2, by simpa using ht.1⟩
  up t ht := h.up _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  inner t ht := h.inner _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  end₀ := by simpa using h.end₁
  end₁ := by simpa using h.end₀

theorem rev_image (γ : ℝ → ℂ) : (fun t => γ (1 - t)) '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

theorem ofReal_of_im {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h)

/-- A point of the line between the ends of an arc is not joined off the arc to a point high above it. -/
theorem not_joined_far {γ : ℝ → ℂ} (hγ : CrossArc γ) {z R : ℝ} (hz : z ∈ uIoo (γ 0).re (γ 1).re)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).im < R) : ¬ JoinedIn ({w | 0 ≤ w.im} \ γ '' Icc 0 1) (z : ℂ) (R * I) := by
  intro hj
  obtain ⟨p, hp⟩ := hj
  have hmem : ∀ t, p.extend t ∈ {w : ℂ | 0 ≤ w.im} \ γ '' Icc (0 : ℝ) 1 := fun t => hp _
  have key : ∀ δ : ℝ → ℂ, CrossArc δ → δ '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 → (δ 0).re < z → z < (δ 1).re → False := by
    intro δ hδ e h1 h2
    have hR' : ∀ t ∈ Icc (0 : ℝ) 1, (δ t).im < R := by
      intro t ht
      obtain ⟨u, hu, eu⟩ : δ t ∈ γ '' Icc (0 : ℝ) 1 := e ▸ mem_image_of_mem δ ht
      exact eu ▸ hR u hu
    obtain ⟨a, ha, b, -, hab⟩ := half_cross hδ.cont p.continuous_extend.continuousOn hδ.up (fun t _ => (hmem t).1)
      (ofReal_of_im hδ.end₀) (ofReal_of_im hδ.end₁) p.extend_zero p.extend_one hR' h1 h2
    exact (hmem b).2 (hab ▸ e ▸ mem_image_of_mem δ ha)
  rcases lt_trichotomy (γ 0).re (γ 1).re with h | h | h
  · rw [uIoo_of_le h.le] at hz
    exact key γ hγ rfl hz.1 hz.2
  · rw [h, uIoo_self] at hz
    exact hz
  · rw [uIoo_of_ge h.le] at hz
    exact key _ hγ.rev (rev_image γ) (by simpa using hz.1) (by simpa using hz.2)

/-- Two arcs with alternating ends meet. -/
theorem arcs_linked {γ δ : ℝ → ℂ} (hγ : CrossArc γ) (hδ : CrossArc δ) (h₀ : (δ 0).re ∈ uIoo (γ 0).re (γ 1).re)
    (h₁ : (δ 1).re ∉ uIcc (γ 0).re (γ 1).re) : ¬ Disjoint (γ '' Icc 0 1) (δ '' Icc 0 1) := by
  intro hd
  have key : ∀ g : ℝ → ℂ, CrossArc g → g '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 → (g 0).re < (δ 0).re → (δ 0).re < (g 1).re →
      (δ 1).re ∉ Icc (g 0).re (g 1).re → False := by
    intro g hg e h1 h2 h3
    have hlt := h1.trans h2
    rcases lt_or_ge (g 1).re (δ 1).re with h4 | h4
    · obtain ⟨a, ha, b, hb, hab⟩ := half_cross_four hg.cont hδ.cont hg.up hδ.inner (ofReal_of_im hg.end₀) (ofReal_of_im hg.end₁)
        (ofReal_of_im hδ.end₀) (ofReal_of_im hδ.end₁) h1 h2 h4
      exact disjoint_left.1 hd (e ▸ mem_image_of_mem g ha) (hab ▸ mem_image_of_mem δ hb)
    · have h5 : (δ 1).re < (g 0).re := by
        by_contra h
        exact h3 ⟨not_lt.1 h, h4⟩
      obtain ⟨a, ha, b, hb, hab⟩ := half_cross_four hδ.rev.cont hg.cont hδ.rev.up hg.inner
        (x := (δ 1).re) (y := (δ 0).re) (z := (g 0).re) (w := (g 1).re)
        (by simpa using ofReal_of_im hδ.end₁) (by simpa using ofReal_of_im hδ.end₀)
        (ofReal_of_im hg.end₀) (ofReal_of_im hg.end₁) h5 h1 h2
      refine disjoint_left.1 hd (e ▸ mem_image_of_mem g hb) ?_
      rw [← rev_image δ, ← hab]
      exact mem_image_of_mem (fun t => δ (1 - t)) ha
  rcases lt_trichotomy (γ 0).re (γ 1).re with h | h | h
  · rw [uIoo_of_le h.le] at h₀
    rw [uIcc_of_le h.le] at h₁
    exact key γ hγ rfl h₀.1 h₀.2 h₁
  · rw [h, uIoo_self] at h₀
    exact h₀
  · rw [uIoo_of_ge h.le] at h₀
    rw [uIcc_of_ge h.le] at h₁
    exact key _ hγ.rev (rev_image γ) (by simpa using h₀.1) (by simpa using h₀.2) (by simpa using h₁)

/-! ### The chart read backwards -/

theorem continuousOn_chart_inv {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half) :
    ContinuousOn (Function.invFunOn f half) V := by
  have hb : BijOn f half V := hf.1.2.2.1
  have hHo : IsOpen half := isOpen_half'
  rw [_root_.continuousOn_iff']
  intro t ht
  refine ⟨f '' (t ∩ half), isOpen_image_uniform hf hV inter_subset_right (ht.inter hHo), ?_⟩
  ext v
  constructor
  · rintro ⟨hv, hvV⟩
    obtain ⟨u, hu, rfl⟩ := hb.surjOn hvV
    rw [mem_preimage, hb.injOn.leftInvOn_invFunOn hu] at hv
    exact ⟨⟨u, ⟨hv, hu⟩, rfl⟩, hvV⟩
  · rintro ⟨⟨u, ⟨hut, huh⟩, rfl⟩, hvV⟩
    refine ⟨?_, hvV⟩
    rwa [mem_preimage, hb.injOn.leftInvOn_invFunOn huh]

theorem preconnected_chart_preimage {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half) {M : Set Sph}
    (hM : IsPreconnected M) (hMV : M ⊆ V) : IsPreconnected (half ∩ f ⁻¹' M) := by
  have hb : BijOn f half V := hf.1.2.2.1
  have e : half ∩ f ⁻¹' M = Function.invFunOn f half '' M := by
    apply Subset.antisymm
    · rintro u ⟨hu, hm⟩
      exact ⟨f u, hm, hb.injOn.leftInvOn_invFunOn hu⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hb.surjOn (hMV hv)
      rw [hb.injOn.leftInvOn_invFunOn hu]
      exact ⟨hu, hv⟩
  rw [e]
  exact hM.image _ ((continuousOn_chart_inv hf hV).mono hMV)

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id

/-! ### The gates -/

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap}

theorem exists_side_gate (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (foot : GateFoot J₀ J₁ κ phys x)
    (far : ∀ᶠ w in 𝓝[half] pole, (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).f w ∈
      connectedComponentIn ((farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region \
        ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x))
    (rc : Side → ℝ)
    (before : ∀ s : Side, ∀ r, 0 ≤ r → r < rc s →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace)
    (after : ∀ s : Side, ∀ r, rc s < r →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)) :
    ∀ s : Side, ∃ i g y e₁ e₂, SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂ ∧ e₁ ≤ rc s ∧ rc s ≤ e₂ := by
  set z := trim J₀ J₁ κ x with hz
  set d := farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z with hd
  set φ := phys (x.key J₀ J₁ κ) with hφ
  have G := h.gates x ok hs
  have hn := h.normal x ok hs
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hbare : d.w = Word.bare := rfl
  have hw : d.w.ready := by
    rw [hbare]
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    have nil : ∀ (p : Fin Word.bare.left.length → Prop) [DecidablePred p] (f : Fin Word.bare.left.length → ℝ),
        ∑ i ∈ Finset.univ.filter p, f i = 0 := fun p _ f => Finset.sum_eq_zero fun i _ => i.elim0
    have nil' : ∀ (p : Fin Word.bare.right.length → Prop) [DecidablePred p] (f : Fin Word.bare.right.length → ℝ),
        ∑ i ∈ Finset.univ.filter p, f i = 0 := fun p _ f => Finset.sum_eq_zero fun i _ => i.elim0
    rintro (h | h)
    · exact absurd ((nil _ _).symm.trans_le h) (by norm_num)
    · exact absurd ((nil' _ _).symm.trans_le h) (by norm_num)
  have hgood : d.good :=
    (farAlt_good (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (Φ := Φ) (x₀ := x₀) (R := R z)
      hn (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) hw).1
  have hext : Extended d.f half d.region := hgood.2.1
  have hsub : d.region ⊆ half := hgood.2.2
  have hdf : d.f = midF J₁ κ Φ z := rfl
  have hHo : IsOpen half := isOpen_half'
  -- the far component and its preimage
  obtain ⟨-, hbase, hfirst, hnear⟩ := trimRegion_base E hκ₀ hroom h ok hs 0
  set p₀ := basePt J₀ J₁ κ phys x with hp₀
  set Gt : Set Sph := ⋃ i, φ i '' transverse with hGt
  set M := connectedComponentIn (d.region \ Gt) p₀ with hM
  have hFM : firstPart J₀ J₁ κ phys x ⊆ M := by
    rw [← hfirst]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)
  have hclear := fun i => G.clear i
  have hGcl : IsClosed Gt := isClosed_iUnion_of_finite fun i =>
    (transverse_compact.image_of_continuousOn ((hclear i).cont.mono fun _ hz => hz.1)).isClosed
  have hreg : IsOpen d.region := by
    have := isOpen_image_uniform hext hsub Subset.rfl hHo
    rwa [hext.1.2.2.1.image_eq] at this
  have hMo : IsOpen M := (hreg.sdiff hGcl).connectedComponentIn
  have hMsub : M ⊆ d.region \ Gt := connectedComponentIn_subset _ _
  set C : Set Sph := half ∩ d.f ⁻¹' M with hC
  have hCpre : IsPreconnected C :=
    preconnected_chart_preimage hext hsub isPreconnected_connectedComponentIn (hMsub.trans sdiff_subset)
  set D : Set ℂ := {w | 0 < w.im ∧ d.f (pt w) ∈ M} with hD
  have memH : ∀ w : ℂ, 0 < w.im → pt w ∈ half := fun w hw => ⟨w, hw, rfl⟩
  have hDC : D = value '' C := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pt w, ⟨memH w h1, h2⟩, rfl⟩
    · rintro ⟨u, ⟨⟨v, hv, rfl⟩, h2⟩, rfl⟩
      exact ⟨hv, h2⟩
  have hDpre : IsPreconnected D := by
    rw [hDC]
    refine hCpre.image _ fun u hu => (continuousAt_value ?_).continuousWithinAt
    obtain ⟨v, -, rfl⟩ := hu.1
    exact OnePoint.coe_ne_infty v
  have hDo : IsOpen D := by
    have hc : ContinuousOn (fun w : ℂ => d.f (pt w)) {w : ℂ | 0 < w.im} :=
      hext.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun w hw => memH w hw
    exact hc.isOpen_inter_preimage (isOpen_lt continuous_const continuous_im) hMo
  -- near the tip and near infinity
  have near0 : ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, 0 < w.im → ‖w‖ < ε → w ∈ D := by
    have h1 : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.im}] (0 : ℂ), d.f (pt w) ∈ firstPart J₀ J₁ κ phys x := by
      have h2 : Tendsto pt (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝[half] (pt 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousWithinAt.tendsto,
          eventually_mem_nhdsWithin.mono fun w hw => memH w hw⟩
      exact h2.eventually hnear
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨ε, hε, fun w h1 h2 => ⟨h1, hFM (hb ⟨mem_ball_zero_iff.2 h2, h1⟩)⟩⟩
  have nearInf : ∀ᶠ T : ℝ in atTop, (T : ℂ) * I ∈ D := by
    have h1 : Tendsto (fun T : ℝ => pt ((T : ℂ) * I)) atTop (𝓝[half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun T => ?_
        simp [Real.norm_eq_abs]
      · exact (eventually_gt_atTop 0).mono fun T hT => memH _ (by simpa using hT)
    exact ((h1.eventually far).and (eventually_gt_atTop 0)).mono fun T hT => ⟨by simpa using hT.2, hT.1⟩
  -- the gates pulled back
  have rectsub : rect ⊆ withRails := fun w hw => ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
  have hgates := trimRegion_gates E hκ₀ hroom h ok hs 0
  have hmarks : ∀ m ∈ insert (0 : ℝ) d.w.marks, m = 0 := by
    intro m hm
    rcases hm with hm | hm
    · exact hm
    · rw [hbare] at hm
      rcases hm with h | ⟨i, _⟩ | ⟨i, _⟩
      · exact h
      · exact i.elim0
      · exact i.elim0
  have hg : ∀ i, ∃ g : Gate, Rails g d ∧ EqOn (d.f ∘ g) (φ i) withRails := fun i => by
    obtain ⟨c1, c2, c3, c4, -⟩ := hgates i
    refine exists_rails hgood c1 c2 c3 fun w hw => ⟨(c4 w hw).1, (c4 w hw).2.1, fun m hm => ?_⟩
    rw [hmarks m hm]
    exact (c4 w hw).2.2
  choose g hrails hpic using hg
  have hfin : ∀ i, ∀ w ∈ withRails, g i w = pt (value (g i w)) ∧ 0 ≤ (value (g i w)).im := by
    intro i w hw
    by_cases hr : w ∈ rect
    · obtain ⟨v, hv, e⟩ := (hrails i).maps hr
      rw [← e]
      exact ⟨rfl, le_of_lt hv⟩
    · obtain ⟨s, u, -, e, -⟩ := (hrails i).rails w ⟨hw, hr⟩
      rw [e]
      exact ⟨rfl, le_of_eq (show (0 : ℝ) = (u : ℂ).im by simp)⟩
  set γ : Fin 2 → ℂ → ℂ := fun i w => value (g i w) with hγ
  have hγc : ∀ i, ContinuousOn (γ i) withRails := fun i w hw => by
    refine (continuousAt_value ?_).comp_continuousWithinAt ((hrails i).cont w hw)
    rw [(hfin i w hw).1]
    exact OnePoint.coe_ne_infty _
  have tmem : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ withRails := fun t ht => by
    refine ⟨?_, ht⟩
    show |(0 : ℝ)| < 4
    norm_num
  set σ : Fin 2 → ℝ → ℂ := fun i t => γ i ⟨0, t⟩ with hσ
  have railim : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (0 : ℝ) 1 → ∃ u : ℝ, u ≠ 0 ∧ g i ⟨0, t⟩ = realPt u ∧ σ i t = u := by
    intro i t ht ht'
    obtain ⟨s, u, hu, e, -⟩ := (hrails i).rails ⟨0, t⟩ ⟨tmem t ht, fun k => ht' k.2⟩
    refine ⟨u, fun k => ?_, e, ?_⟩
    · rw [k] at hu
      simp [Side.ray] at hu
    · show value (g i ⟨0, t⟩) = u
      rw [e]
      rfl
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := ⟨left_mem_Icc.2 zero_le_one, fun k => lt_irrefl _ k.1⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := ⟨right_mem_Icc.2 zero_le_one, fun k => lt_irrefl _ k.2⟩
  have arc : ∀ i, CrossArc (σ i) := fun i =>
    { cont := (hγc i).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn tmem
      up := fun t ht => (hfin i _ (tmem t ht)).2
      inner := fun t ht => by
        have hr : (⟨0, t⟩ : ℂ) ∈ rect := ⟨(tmem t (Ioo_subset_Icc_self ht)).1, ht⟩
        obtain ⟨v, hv, e⟩ := (hrails i).maps hr
        show 0 < (value (g i ⟨0, t⟩)).im
        rw [← e]
        exact hv
      end₀ := by
        obtain ⟨u, -, -, e⟩ := railim i 0 z01.1 z01.2
        rw [e]; simp
      end₁ := by
        obtain ⟨u, -, -, e⟩ := railim i 1 o01.1 o01.2
        rw [e]; simp }
  have tr : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ transverse := fun t ht => ⟨tmem t ht, rfl⟩
  have Doff : ∀ i, ∀ w ∈ D, w ∉ σ i '' Icc (0 : ℝ) 1 := by
    rintro i w hw ⟨t, ht, rfl⟩
    have e1 : pt (σ i t) = g i ⟨0, t⟩ := ((hfin i _ (tmem t ht)).1).symm
    have e2 : d.f (pt (σ i t)) = φ i ⟨0, t⟩ := by rw [e1]; exact hpic i (tmem t ht)
    exact (hMsub hw.2).2 (mem_iUnion.2 ⟨i, ⟨0, t⟩, tr t ht, e2.symm⟩)
  have DK : D ⊆ {w : ℂ | 0 ≤ w.im} := fun w hw => le_of_lt hw.1
  have high : ∀ i, ∀ w ∈ D, ∃ T : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, (σ i t).im < T) ∧
      JoinedIn ({w | 0 ≤ w.im} \ σ i '' Icc 0 1) w (T * I) := by
    intro i w hw
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_im.comp_continuousOn (arc i).cont)).bddAbove
    obtain ⟨T, hT, hTB⟩ := (nearInf.and (eventually_gt_atTop B)).exists
    refine ⟨T, fun t ht => lt_of_le_of_lt (hB ⟨t, ht, rfl⟩) hTB, ?_⟩
    have hp : IsPathConnected D := hDo.isConnected_iff_isPathConnected.1 ⟨⟨w, hw⟩, hDpre⟩
    exact (hp.joinedIn w hw _ hT).mono fun v hv => ⟨DK hv, Doff i v hv⟩
  -- the two feet of a gate are on one side of the tip
  have zero_off : ∀ i, (0 : ℂ) ∉ σ i '' Icc (0 : ℝ) 1 := by
    rintro i ⟨t, ht, e⟩
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · have := (arc i).inner t ht'
      rw [e] at this
      simp at this
    · obtain ⟨u, hu, -, e'⟩ := railim i t ht ht'
      rw [e] at e'
      exact hu (by exact_mod_cast e'.symm)
  have sameSide : ∀ i, (0 : ℝ) ∉ uIoo (σ i 0).re (σ i 1).re := by
    intro i hi
    obtain ⟨ε, hε, hb⟩ := near0
    have hv : ((ε / 2 : ℝ) : ℂ) * I ∈ D := by
      refine hb _ (by simpa using half_pos hε) ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    obtain ⟨T, hT, hj⟩ := high i _ hv
    refine not_joined_far (arc i) hi hT (JoinedIn.trans ?_ hj)
    have hc : Convex ℝ (segment ℝ (0 : ℂ) (((ε / 2 : ℝ) : ℂ) * I)) := convex_segment _ _
    have hp : IsPathConnected (segment ℝ (0 : ℂ) (((ε / 2 : ℝ) : ℂ) * I)) :=
      hc.isPathConnected ⟨0, left_mem_segment _ _ _⟩
    have := hp.joinedIn 0 (left_mem_segment _ _ _) _ (right_mem_segment _ _ _)
    rw [ofReal_zero]
    refine this.mono ?_
    rintro v hv'
    rw [segment_eq_image] at hv'
    obtain ⟨a, ha, rfl⟩ := hv'
    have e : (1 - a) • (0 : ℂ) + a • (((ε / 2 : ℝ) : ℂ) * I) = ((a * (ε / 2) : ℝ) : ℂ) * I := by
      rw [smul_zero, zero_add, real_smul]; push_cast; ring
    show (1 - a) • (0 : ℂ) + a • (((ε / 2 : ℝ) : ℂ) * I) ∈ _
    rw [e]
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [zero_mul, ofReal_zero]
      exact ⟨le_refl (0 : ℝ), zero_off i⟩
    · have hm : ((a * (ε / 2) : ℝ) : ℂ) * I ∈ D := by
        refine hb _ (by simpa using mul_pos h0 (half_pos hε)) ?_
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (mul_nonneg h0.le (half_pos hε).le)]
        nlinarith [ha.2]
      exact ⟨DK hm, Doff i _ hm⟩
  -- which foot is which
  obtain ⟨fs, -, hfoot⟩ := foot
  have data : ∀ i, ∃ s : Side, ∃ y e₁ e₂ : ℝ, (y = 0 ∨ y = 1) ∧ 0 < e₁ ∧ e₁ < e₂ ∧ g i ⟨0, y⟩ = realPt (s.sign * e₁) ∧
      g i ⟨0, 1 - y⟩ = realPt (s.sign * e₂) ∧ φ i ⟨0, y⟩ ∈ movedCross J₀ κ z ∧ (∃ t, φ i ⟨0, 1 - y⟩ ∈ (z.2.1 t).trace) ∧
      e₁ ≤ rc s ∧ rc s ≤ e₂ := by
    intro i
    obtain ⟨y, hy, hm, hf⟩ := hfoot i
    have hy' : y = 0 ∨ y = 1 := by simpa using hy
    have ends : (y ∈ Icc (0 : ℝ) 1 ∧ y ∉ Ioo (0 : ℝ) 1) ∧ (1 - y ∈ Icc (0 : ℝ) 1 ∧ 1 - y ∉ Ioo (0 : ℝ) 1) := by
      rcases hy' with rfl | rfl
      · rw [sub_zero]; exact ⟨z01, o01⟩
      · rw [sub_self]; exact ⟨o01, z01⟩
    obtain ⟨u, hu, hgu, hsu⟩ := railim i y ends.1.1 ends.1.2
    obtain ⟨v, hv, hgv, hsv⟩ := railim i (1 - y) ends.2.1 ends.2.2
    have huv : 0 < u * v := by
      have h0 := sameSide i
      have h1 : (0 : ℝ) ∉ uIoo u v := by
        rcases hy' with rfl | rfl
        · rw [sub_zero] at hsv
          rw [hsu, hsv] at h0
          simpa using h0
        · rw [sub_self] at hsv
          rw [hsu, hsv, uIoo_comm] at h0
          simpa using h0
      rcases lt_or_gt_of_ne hu with a | a <;> rcases lt_or_gt_of_ne hv with b | b
      · exact mul_pos_of_neg_of_neg a b
      · exact absurd ⟨lt_of_le_of_lt (min_le_left _ _) a, lt_of_lt_of_le b (le_max_right _ _)⟩ h1
      · exact absurd ⟨lt_of_le_of_lt (min_le_right _ _) b, lt_of_lt_of_le a (le_max_left _ _)⟩ h1
      · exact mul_pos a b
    obtain ⟨s, hsu', hsv'⟩ : ∃ s : Side, s.sign * |u| = u ∧ s.sign * |v| = v := by
      rcases lt_or_gt_of_ne hu with a | a
      · have b : v < 0 := by
          by_contra k
          exact absurd huv (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg a.le (not_lt.1 k)))
        exact ⟨.left, by rw [abs_of_neg a]; simp [Side.sign], by rw [abs_of_neg b]; simp [Side.sign]⟩
      · have b : 0 < v := pos_of_mul_pos_right huv a.le
        exact ⟨.right, by rw [abs_of_pos a]; simp [Side.sign], by rw [abs_of_pos b]; simp [Side.sign]⟩
    have pu : midF J₁ κ Φ z (realPt (s.sign * |u|)) = φ i ⟨0, y⟩ := by
      rw [hsu', ← hdf, ← hgu]
      exact hpic i (tmem y ends.1.1)
    have pv : midF J₁ κ Φ z (realPt (s.sign * |v|)) = φ i ⟨0, 1 - y⟩ := by
      rw [hsv', ← hdf, ← hgv]
      exact hpic i (tmem _ ends.2.1)
    have h1 : |u| ≤ rc s := by
      by_contra k
      exact after s _ (not_le.1 k) (pu ▸ hm)
    have h2 : rc s ≤ |v| := by
      by_contra k
      exact before s _ (abs_nonneg v) (not_le.1 k) (pv ▸ mem_iUnion.2 ⟨fs i, hf⟩)
    have hne : |u| ≠ |v| := by
      intro k
      have e : g i ⟨0, y⟩ = g i ⟨0, 1 - y⟩ := by
        rw [hgu, hgv, ← hsu', ← hsv', k]
      have := (hrails i).inj (tmem y ends.1.1) (tmem _ ends.2.1) e
      have := congrArg Complex.im this
      change y = 1 - y at this
      rcases hy' with rfl | rfl <;> norm_num at this
    exact ⟨s, y, |u|, |v|, hy', abs_pos.2 hu, lt_of_le_of_ne (h1.trans h2) hne, by rw [hsu']; exact hgu,
      by rw [hsv']; exact hgv, hm, ⟨fs i, hf⟩, h1, h2⟩
  choose S Y e₁ e₂ hY he₁ he hg₁ hg₂ hmov hfl hle hge using data
  -- the two gates are on different sides
  have disj : ∀ i j : Fin 2, i ≠ j → Disjoint (φ i '' withRails) (φ j '' withRails) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact G.disj
    · exact G.disj.symm
    · exact absurd rfl hij
  have apart : ∀ i j : Fin 2, i ≠ j → ∀ w ∈ withRails, ∀ w' ∈ withRails, γ i w ≠ γ j w' := by
    intro i j hij w hw w' hw' e
    have e' : g i w = g j w' := by
      rw [(hfin i w hw).1, (hfin j w' hw').1]
      exact congrArg pt e
    have e'' : φ i w = φ j w' := by
      rw [← hpic i hw, ← hpic j hw']
      exact congrArg d.f e'
    exact disjoint_left.1 (disj i j hij) (mem_image_of_mem _ hw) (e'' ▸ mem_image_of_mem _ hw')
  have Yends : ∀ i, (Y i ∈ Icc (0 : ℝ) 1) ∧ (1 - Y i ∈ Icc (0 : ℝ) 1) := fun i => by
    rcases hY i with k | k <;> rw [k] <;> norm_num
  have val₁ : ∀ i, σ i (Y i) = (((S i).sign * e₁ i : ℝ) : ℂ) := fun i => by
    show value (g i ⟨0, Y i⟩) = _
    rw [hg₁ i]; rfl
  have val₂ : ∀ i, σ i (1 - Y i) = (((S i).sign * e₂ i : ℝ) : ℂ) := fun i => by
    show value (g i ⟨0, 1 - Y i⟩) = _
    rw [hg₂ i]; rfl
  have ends : ∀ i (P : ℝ → ℝ → Prop), (∀ a b, P a b → P b a) → P ((S i).sign * e₁ i) ((S i).sign * e₂ i) →
      P (σ i 0).re (σ i 1).re := by
    intro i P hP h0
    have a := val₁ i
    have b := val₂ i
    rcases hY i with k | k
    · rw [k] at a b
      rw [sub_zero] at b
      rw [a, b]; simpa using h0
    · rw [k] at a b
      rw [sub_self] at b
      rw [a, b]; simpa using hP _ _ h0
  have noTwo : ∀ i j : Fin 2, i ≠ j → S i = S j → e₁ i < e₁ j → False := by
    intro i j hij hS hlt
    have inside : (S i).sign * e₁ j ∈ uIoo (σ i 0).re (σ i 1).re := by
      have h1 : e₁ j < e₂ i := by
        refine lt_of_le_of_ne ((hle j).trans (hS ▸ hge i)) fun k => ?_
        refine apart j i hij.symm _ (tmem _ (Yends j).1) _ (tmem _ (Yends i).2) ?_
        show σ j (Y j) = σ i (1 - Y i)
        rw [val₁, val₂, ← hS, k]
      refine ends i (fun a b => (S i).sign * e₁ j ∈ uIoo a b) (fun a b k => by rwa [uIoo_comm]) ?_
      cases hc : S i
      · rw [uIoo_of_ge (by simp [Side.sign]; linarith [he i])]
        constructor <;> simp [Side.sign] <;> linarith
      · rw [uIoo_of_le (by simp [Side.sign]; linarith [he i])]
        constructor <;> simp [Side.sign] <;> linarith
    have hne : e₂ i ≠ e₂ j := by
      intro k
      refine apart i j hij _ (tmem _ (Yends i).2) _ (tmem _ (Yends j).2) ?_
      show σ i (1 - Y i) = σ j (1 - Y j)
      rw [val₂, val₂, hS, k]
    rcases lt_or_gt_of_ne hne with hlink | hnest
    · have outside : (S i).sign * e₂ j ∉ uIcc (σ i 0).re (σ i 1).re := by
        refine ends i (fun a b => (S i).sign * e₂ j ∉ uIcc a b) (fun a b k => by rwa [uIcc_comm]) ?_
        have := he i
        cases hc : S i
        · rw [uIcc_of_ge (by simp [Side.sign]; linarith)]
          intro k
          have := k.1
          simp [Side.sign] at this
          linarith
        · rw [uIcc_of_le (by simp [Side.sign]; linarith)]
          intro k
          have := k.2
          simp [Side.sign] at this
          linarith
      have hd2 : Disjoint (σ i '' Icc (0 : ℝ) 1) (σ j '' Icc (0 : ℝ) 1) := by
        rw [disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
        exact apart j i hij.symm _ (tmem b hb) _ (tmem a ha) e
      have e1 := val₁ j
      have e2 := val₂ j
      rw [← hS] at e1 e2
      rcases hY j with k | k
      · rw [k] at e1 e2
        rw [sub_zero] at e2
        exact arcs_linked (arc i) (arc j) (by rw [e1]; simpa using inside) (by rw [e2]; simpa using outside) hd2
      · rw [k] at e1 e2
        rw [sub_self] at e2
        refine arcs_linked (arc i) (arc j).rev ?_ ?_ (by rwa [rev_image])
        · show (σ j (1 - 0)).re ∈ _
          rw [sub_zero, e1]; simpa using inside
        · show (σ j (1 - 1)).re ∉ _
          rw [sub_self, e2]; simpa using outside
    · have hb : (⟨-2, 1 / 2⟩ : ℂ) ∈ rect := by
        refine ⟨?_, ?_, ?_⟩
        · show |(-2 : ℝ)| < 4
          norm_num
        · show (0 : ℝ) < 1 / 2
          norm_num
        · show (1 / 2 : ℝ) < 1
          norm_num
      have hD0 : γ j ⟨-2, 1 / 2⟩ ∈ D := by
        have e1 : pt (γ j ⟨-2, 1 / 2⟩) = g j ⟨-2, 1 / 2⟩ := ((hfin j _ (rectsub hb)).1).symm
        obtain ⟨v, hv, ev⟩ := (hrails j).maps hb
        refine ⟨?_, ?_⟩
        · show 0 < (value (g j ⟨-2, 1 / 2⟩)).im
          rw [← ev]; exact hv
        · rw [e1]
          show (d.f ∘ g j) ⟨-2, 1 / 2⟩ ∈ M
          rw [hpic j (rectsub hb)]
          exact hFM (G.first j)
      obtain ⟨T, hT, hj⟩ := high i _ hD0
      refine not_joined_far (arc i) inside hT (JoinedIn.trans ?_ hj)
      have hconv : Convex ℝ withRails := by
        have e : withRails = {w : ℂ | -4 < w.re} ∩ {w | w.re < 4} ∩ ({w | 0 ≤ w.im} ∩ {w | w.im ≤ 1}) := by
          ext w
          simp only [withRails, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Icc]
        rw [e]
        exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
          ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
      have hpc : IsPathConnected (γ j '' withRails) :=
        (hconv.isPathConnected ⟨_, rectsub hb⟩).image' (hγc j)
      have e0 : (((S i).sign * e₁ j : ℝ) : ℂ) = γ j ⟨0, Y j⟩ := by
        show _ = σ j (Y j)
        rw [val₁, hS]
      rw [e0]
      refine (hpc.joinedIn _ (mem_image_of_mem _ (tmem _ (Yends j).1)) _ (mem_image_of_mem _ (rectsub hb))).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(hfin j w hw).2, ?_⟩
      rintro ⟨t, ht, e⟩
      exact apart i j hij _ (tmem t ht) _ hw e
  have Sinj : Function.Injective S := by
    intro i j hS
    by_contra hij
    rcases lt_trichotomy (e₁ i) (e₁ j) with k | k | k
    · exact noTwo i j hij hS k
    · refine apart i j hij _ (tmem _ (Yends i).1) _ (tmem _ (Yends j).1) ?_
      show σ i (Y i) = σ j (Y j)
      rw [val₁, val₁, hS, k]
    · exact noTwo j i (Ne.symm hij) hS.symm k
  intro s
  obtain ⟨i, rfl⟩ : ∃ i, S i = s := by
    have h01 : S 0 ≠ S 1 := fun e => absurd (Sinj e) (by decide)
    have : ∀ a b c : Side, a ≠ b → c = a ∨ c = b := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp
    rcases this _ _ s h01 with k | k
    · exact ⟨0, k.symm⟩
    · exact ⟨1, k.symm⟩
  refine ⟨i, g i, Y i, e₁ i, e₂ i, ?_, hle i, hge i⟩
  -- the capped part on the far side of the gate
  have hL := E.ok₁.pos
  have hfront : ∀ w ∈ rect, w.re < 0 → φ i w ∈ capPart J₀ J₁ κ phys x := by
    intro w hw hre
    set K := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hK
    have hKw : K ⊆ window J₁ x.D₁ := closure_near_sub _ (by linarith)
    have h8 : closure (J₁.e.near (x.D₁ - 8 * J₁.L)) ⊆ window J₁ x.D₁ := closure_near_sub _ (by linarith)
    have hb : (⟨-2, 1 / 2⟩ : ℂ) ∈ rect ∩ {w | w.re < 0} := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show |(-2 : ℝ)| < 4
        norm_num
      · show (0 : ℝ) < 1 / 2
        norm_num
      · show (1 / 2 : ℝ) < 1
        norm_num
      · show (-2 : ℝ) < 0
        norm_num
    have hconv : Convex ℝ (rect ∩ {w : ℂ | w.re < 0}) := by
      have e : rect = {w : ℂ | -4 < w.re} ∩ {w | w.re < 4} ∩ ({w | 0 < w.im} ∩ {w | w.im < 1}) := by
        ext w
        simp only [rect, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Ioo]
      rw [e]
      exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
        ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).inter (convex_halfSpace_re_lt _)
    have hM' : IsPreconnected (φ i '' (rect ∩ {w | w.re < 0})) :=
      hconv.isPreconnected.image _ ((hclear i).cont.mono (inter_subset_left.trans rectsub))
    have hsubM : φ i '' (rect ∩ {w | w.re < 0}) ⊆ x.d.region \ (Gt ∪ K) := by
      rintro _ ⟨v, hv, rfl⟩
      have h1 := connectedComponentIn_subset _ _ ((G.sides i v hv.1).2 hv.2)
      exact ⟨h1.1, fun k => k.elim h1.2 fun k => disjoint_left.1 (G.away i)
        (mem_image_of_mem _ (rectsub hv.1)) (hKw k)⟩
    have hv0 : φ i ⟨-2, 1 / 2⟩ ∈ capPart J₀ J₁ κ phys x :=
      firstPart_far E hκ₀ ok hs G (G.first i) fun k =>
        disjoint_left.1 (G.away i) (mem_image_of_mem _ (rectsub hb.1)) (h8 k)
    have e : capPart J₀ J₁ κ phys x = connectedComponentIn (x.d.region \ (Gt ∪ K)) (φ i ⟨-2, 1 / 2⟩) :=
      connectedComponentIn_eq hv0
    rw [e]
    exact hM'.subset_connectedComponentIn (mem_image_of_mem _ hb) hsubM (mem_image_of_mem _ ⟨hw, hre⟩)
  refine
    { end01 := hY i, pos := he₁ i, lt := he i, cont := (hrails i).cont, inj := (hrails i).inj, maps := (hrails i).maps,
      rails := fun w hw => ?_, pic := fun w hw => hpic i hw, first := hg₁ i, last := hg₂ i, moved := hmov i, flank := hfl i,
      front := hfront, base := ?_ }
  · obtain ⟨s, u, -, e, -⟩ := (hrails i).rails w hw
    exact ⟨u, e⟩
  · have hb : (⟨-2, 1 / 2⟩ : ℂ) ∈ rect := by
      refine ⟨?_, ?_, ?_⟩
      · show |(-2 : ℝ)| < 4
        norm_num
      · show (0 : ℝ) < 1 / 2
        norm_num
      · show (1 / 2 : ℝ) < 1
        norm_num
    refine ⟨C, hCpre, inter_subset_left, ?_, ⟨(hrails i).maps hb, ?_⟩, ?_⟩
    · rw [disjoint_left]
      rintro u hu ⟨w, hw, rfl⟩
      have h1 : (d.f ∘ g i) w ∈ M := hu.2
      rw [hpic i hw.1] at h1
      exact (hMsub h1).2 (mem_iUnion.2 ⟨i, w, hw, rfl⟩)
    · show (d.f ∘ g i) ⟨-2, 1 / 2⟩ ∈ M
      rw [hpic i (rectsub hb)]
      exact hFM (G.first i)
    · exact (hnear.and eventually_mem_nhdsWithin).mono fun w hw => ⟨hw.2, hFM hw.1⟩

end IGBlueprint.Lib.N11_4
