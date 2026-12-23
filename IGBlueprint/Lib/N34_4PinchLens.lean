import IGBlueprint.Lib.N34_4DisjointLens

/-!
# 34.4: the boundary of a lens at its exit

`pinch_lens`: the lifted chart of a lens whose two walls are whole lines through the point `q`, with
`q` the exit: it is continuous and injective on the closed half plane minus `0`, tends to `q` at
infinity, and its far positive (negative) reals run along the tail of the right (left) wall.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- The open trace of a wall is its stretch from the entry to the exit point. -/
lemma wall_tail (l : Lens) (hv : l.valid) (p : Passage) (hp : ProperLine p.pos) (s : Side) (w : ℝ)
    (hex : l.exit = packed (p.pos w)) (hpre : p.packedLine.precedes l.entry l.exit)
    (hbet : (p.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    (∀ x ∈ s.ray, ∃ t < w, l.chart (pt (x : ℂ)) = pt (dia (p.pos t))) ∧
      ∀ᶠ t in 𝓝[<] w, ∃ x ∈ s.ray, l.chart (pt (x : ℂ)) = pt (dia (p.pos t)) := by
  obtain ⟨-, -, -, hbij, -⟩ := hv
  have hne : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty 0
    (hbij.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h)
  have hx : l.exit = pt (phi p.pos (logistic w)) := by rw [hex, packed_eq, phi_logistic]
  obtain ⟨u₁, hu₁, he⟩ : ∃ u ∈ Icc (0 : ℝ) 1, pt (phi p.pos u) = l.entry := by
    have h := hpre.1
    rw [trace_line p hp] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h
    exact ⟨u, hu, e⟩
  have h2 : logistic w ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (logistic_mem w)
  have hle : u₁ ≤ logistic w := (precedes_line p hp hu₁ h2).1 (by rw [he, ← hx]; exact hpre)
  have hlt : u₁ < logistic w := hle.lt_of_ne fun h => hne (by rw [← he, hx, h])
  have hb : pt '' (phi p.pos '' Ioo u₁ (logistic w)) = bank l.chart s := by
    rw [← (between_line p hp hu₁ h2 hlt).2, he, ← hx]
    exact hbet
  have hbank : bank l.chart s = (fun x : ℝ => l.chart (pt (x : ℂ))) '' s.ray := by
    show l.chart '' (realPt '' s.ray) = _
    rw [image_image]
    rfl
  rw [hbank] at hb
  constructor
  · intro x hxs
    have : l.chart (pt (x : ℂ)) ∈ (fun x : ℝ => l.chart (pt (x : ℂ))) '' s.ray :=
      mem_image_of_mem _ hxs
    rw [← hb] at this
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := this
    have hr1 : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu₁.1.trans_lt hr.1, hr.2.trans (logistic_mem w).2⟩
    refine ⟨logit r, ?_, e.symm.trans (by rw [phi_of_mem _ hr1])⟩
    exact strictMono_logistic.lt_iff_lt.1 (by rw [logistic_logit hr1]; exact hr.2)
  · have h1 : ∀ᶠ t in 𝓝[<] w, u₁ < logistic t :=
      nhdsWithin_le_nhds ((continuous_logistic.tendsto w).eventually (lt_mem_nhds hlt))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htw
    have : pt (phi p.pos (logistic t)) ∈ pt '' (phi p.pos '' Ioo u₁ (logistic w)) :=
      mem_image_of_mem _ (mem_image_of_mem _ ⟨ht, strictMono_logistic htw⟩)
    rw [hb] at this
    obtain ⟨x, hxs, e⟩ := this
    exact ⟨x, hxs, e.trans (by rw [phi_logistic])⟩

/-- Times near `w` for the points of a proper line near `p w`. -/
lemma line_near {p : ℝ → ℂ} (hp : ProperLine p) (w : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (p w), ∀ t, p t = z → t ∈ Ioo (w - η) (w + η) := by
  obtain ⟨T1, h1⟩ := eventually_atTop.1 (hp.hi.eventually (eventually_gt_atTop ((p w).re + 1)))
  obtain ⟨T2, h2⟩ := eventually_atBot.1 (hp.lo.eventually (eventually_lt_atBot ((p w).re - 1)))
  set K : Set ℝ := Icc (min T2 (-T1)) (max T1 (-T2)) \ Ioo (w - η) (w + η) with hK
  have hKc : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have hclosed : IsClosed (p '' K) := (hKc.image hp.cont).isClosed
  have hnot : p w ∉ p '' K := by
    rintro ⟨t, ht, e⟩
    exact ht.2 (by rw [hp.inj e]; exact ⟨by linarith, by linarith⟩)
  have hre : ∀ᶠ z in 𝓝 (p w), z.re ∈ Ioo ((p w).re - 1) ((p w).re + 1) :=
    (Complex.continuous_re.tendsto _).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot, hre] with z hz hzr t ht
  by_contra hout
  refine hz ⟨t, ⟨⟨?_, ?_⟩, hout⟩, ht⟩
  · by_contra h
    have : t ≤ T2 := (not_le.1 h).le.trans (min_le_left _ _)
    have h3 := h2 t this
    simp only [Function.comp_apply, ht] at h3
    exact absurd h3 (not_lt.2 hzr.1.le)
  · by_contra h
    have : T1 ≤ t := (le_max_left _ _).trans (not_le.1 h).le
    have h3 := h1 t this
    simp only [Function.comp_apply, ht] at h3
    exact absurd h3 (not_lt.2 hzr.2.le)

/-- The boundary of a lens at its exit. -/
theorem pinch_lens (l : Lens) (hv : l.valid) (b c : Passage) (hb : ProperLine b.pos)
    (hc : ProperLine c.pos) (v r : ℝ) (q : ℂ) (hbq : b.pos v = q) (hcq : c.pos r = q)
    (hex : l.exit = packed q) (hwalls : l.walls b.packedLine c.packedLine) :
    let T : Set ℂ := {x | 0 ≤ x.im ∧ x ≠ 0}
    ContinuousOn l.liftMap T ∧ InjOn l.liftMap T ∧ (∀ x ∈ T, l.liftMap x ≠ q) ∧
      Tendsto l.liftMap (cocompact ℂ ⊓ 𝓟 T) (𝓝 q) ∧
      (∀ x : ℂ, 0 < x.im → l.liftMap x ∈ points l.dom) ∧ IsOpen (points l.dom) ∧
      (∀ᶠ z in 𝓝 q, z ∈ closure (points l.dom) → z ≠ q →
        z ∈ points l.dom ∨ ∃ x : ℝ, x ≠ 0 ∧ l.liftMap x = z) ∧
      (∀ R : ℝ, ∀ᶠ z in 𝓝 q, ∀ x ∈ T, l.liftMap x = z → R < ‖x‖) ∧
      (∃ σ : ℝ → ℝ, (∀ x : ℝ, 0 < x → l.liftMap x = b.pos (σ x)) ∧ Tendsto σ atTop (𝓝[<] v)) ∧
      (∀ᶠ t in 𝓝[<] v, ∃ x : ℝ, 0 < x ∧ l.liftMap x = b.pos t) ∧
      (∃ τ : ℝ → ℝ, (∀ x : ℝ, x < 0 → l.liftMap x = c.pos (τ x)) ∧ Tendsto τ atBot (𝓝[<] r)) ∧
      (∀ᶠ t in 𝓝[<] r, ∃ x : ℝ, x < 0 ∧ l.liftMap x = c.pos t) := by
  intro T
  have hRr : ∀ x : ℝ, x ∈ Side.right.ray ↔ 0 < x := fun x => by
    show 0 < Side.right.sign * x ↔ 0 < x
    rw [show Side.right.sign = 1 from rfl, one_mul]
  have hRl : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    show 0 < Side.left.sign * x ↔ x < 0
    rw [show Side.left.sign = -1 from rfl, neg_one_mul, neg_pos]
  obtain ⟨hpb, hpc, hwb, hwc⟩ := hwalls
  have tb := wall_tail l hv b hb .right v (by rw [hbq, hex]) hpb hwb
  have tc := wall_tail l hv c hc .left r (by rw [hcq, hex]) hpc hwc
  obtain ⟨huni, hmaps, hcont, hbij, -⟩ := hv
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := by
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
  have hH : ∀ y : ℂ, 0 ≤ y.im → pt y ∈ closure half := fun y hy =>
    image_closure_subset_closure_image hpt (mem_image_of_mem pt (by rw [hclH]; exact hy))
  have hexit : l.chart pole = pt (dia q) := by
    rw [← packed_eq, ← hex]
    rfl
  have hreal : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ T := fun x hx => ⟨by simp, by exact_mod_cast hx⟩
  have hval : ∀ y ∈ T, ∃ w : ℂ, l.chart (pt y) = pt (dia w) := by
    intro y hy
    rcases hy.1.lt_or_eq with h | h
    · obtain ⟨w, -, e⟩ := hmaps (mem_image_of_mem pt (show y ∈ H from h))
      exact ⟨w, by rw [← e, packed_eq]⟩
    · have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [← h])
      have hy0 : y.re ≠ 0 := fun h0 => hy.2 (by rw [ey, h0, Complex.ofReal_zero])
      rw [ey]
      rcases lt_or_gt_of_ne hy0 with h' | h'
      · obtain ⟨t, -, e⟩ := tc.1 _ ((hRl _).2 h')
        exact ⟨_, e⟩
      · obtain ⟨t, -, e⟩ := tb.1 _ ((hRr _).2 h')
        exact ⟨_, e⟩
  have hunp : ∀ (y w : ℂ), l.chart (pt y) = pt (dia w) → l.liftMap y = w := fun y w h => by
    show unpack (l.chart (pt y)) = w
    rw [h, ← packed_eq, unpack_packed]
  have hform : ∀ y ∈ T, l.chart (pt y) = pt (dia (l.liftMap y)) := by
    intro y hy
    obtain ⟨w, h⟩ := hval y hy
    rw [h, hunp y w h]
  have hdia : ContinuousOn (fun y => dia (l.liftMap y)) T := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hcont.comp hpt.continuousOn fun y hy => hH y hy.1).congr fun y hy => (hform y hy).symm
  have hf : ContinuousOn l.liftMap T :=
    (continuousOn_diaInv.comp hdia fun y _ => dia_mem _).congr fun y _ => (diaInv_dia _).symm
  have hinj : InjOn l.liftMap T := by
    intro x hx y hy h
    refine OnePoint.coe_injective (hbij.injOn (hH x hx.1) (hH y hy.1) ?_)
    change l.chart (pt x) = l.chart (pt y)
    rw [hform x hx, hform y hy, h]
  have hneq : ∀ x ∈ T, l.liftMap x ≠ q := by
    intro x hx h
    have e : l.chart (pt x) = l.chart pole := by rw [hform x hx, h, hexit]
    exact OnePoint.coe_ne_infty x (hbij.injOn (hH x hx.1) N34_3.pole_mem_closure_half e)
  have hlim : Tendsto l.liftMap (cocompact ℂ ⊓ 𝓟 T) (𝓝 q) := by
    have hFT : ∀ᶠ y in cocompact ℂ ⊓ 𝓟 T, y ∈ T :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have h1 : Tendsto pt (cocompact ℂ ⊓ 𝓟 T) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hFT.mono fun y hy => hH y hy.1⟩
      refine Tendsto.mono_left ?_ inf_le_left
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    have h2 : Tendsto (fun y => l.chart (pt y)) (cocompact ℂ ⊓ 𝓟 T) (𝓝 (pt (dia q))) := by
      rw [← hexit]
      exact (hcont pole N34_3.pole_mem_closure_half).tendsto.comp h1
    have h3 : Tendsto (fun y => dia (l.liftMap y)) (cocompact ℂ ⊓ 𝓟 T) (𝓝 (dia q)) :=
      OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2
        (h2.congr' (hFT.mono fun y hy => hform y hy))
    have h4 : Tendsto (fun y => dia (l.liftMap y)) (cocompact ℂ ⊓ 𝓟 T) (𝓝[diamond] (dia q)) :=
      tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun _ => dia_mem _⟩
    have h5 := (continuousOn_diaInv (dia q) (dia_mem q)).tendsto.comp h4
    rw [diaInv_dia] at h5
    exact h5.congr fun y => diaInv_dia _
  have hHV : ∀ x : ℂ, 0 < x.im → l.liftMap x ∈ points l.dom := by
    intro x hx
    obtain ⟨w, hw, e⟩ := hmaps (mem_image_of_mem pt (show x ∈ H from hx))
    rw [hunp x w (by rw [← e, packed_eq])]
    exact hw
  have hopen : IsOpen (points l.dom) := by
    have h : IsOpen (pt ⁻¹' (pt '' points l.dom)) := huni.2.1.1.preimage hpt
    have e : pt ⁻¹' (pt '' points l.dom) = points l.dom :=
      preimage_image_eq _ OnePoint.coe_injective
    rwa [e] at h
  have hpk : Continuous packed := by
    have e : packed = fun z => pt (dia z) := funext packed_eq
    rw [e]
    have : Continuous dia := by
      have := continuous_dia
      exact this
    exact hpt.comp this
  have hentry : ∀ᶠ z in 𝓝 q, packed z ≠ l.entry := by
    refine (hpk.tendsto q).eventually (isOpen_compl_singleton.mem_nhds ?_)
    change packed q ≠ l.entry
    rw [← hex]
    exact fun h => OnePoint.coe_ne_infty 0
      (hbij.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h.symm)
  have hbdry : ∀ᶠ z in 𝓝 q, z ∈ closure (points l.dom) → z ≠ q →
      z ∈ points l.dom ∨ ∃ x : ℝ, x ≠ 0 ∧ l.liftMap x = z := by
    filter_upwards [hentry] with z hz hcl hzq
    have h1 : packed z ∈ closure l.room :=
      image_closure_subset_closure_image hpk (mem_image_of_mem packed hcl)
    obtain ⟨p, hp, e⟩ := hbij.surjOn h1
    induction p using OnePoint.rec with
    | infty =>
      have e' : packed z = packed q := by
        rw [← e, ← hex]
        rfl
      rw [packed_eq, packed_eq] at e'
      exact absurd (dia_injective (OnePoint.coe_injective e')) hzq
    | coe x =>
      have hx : 0 ≤ x.im := by
        have h2 : x ∈ closure H := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
          exact hp
        rwa [hclH] at h2
      have hx0 : x ≠ 0 := fun h => hz (by
        rw [← e, h]
        rfl)
      have hfx : l.liftMap x = z := hunp x z (by rw [← packed_eq]; exact e)
      rcases hx.lt_or_eq with h | h
      · exact Or.inl (hfx ▸ hHV x h)
      · have ex : x = (x.re : ℂ) := Complex.ext rfl (by simp [← h])
        exact Or.inr ⟨x.re, fun h0 => hx0 (by rw [ex, h0, Complex.ofReal_zero]),
          by rw [← ex]; exact hfx⟩
  have hfar : ∀ R : ℝ, ∀ᶠ z in 𝓝 q, ∀ x ∈ T, l.liftMap x = z → R < ‖x‖ := by
    intro R
    set K : Set ℂ := {x | 0 ≤ x.im} ∩ closedBall 0 R with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R).inter_left (isClosed_le continuous_const Complex.continuous_im)
    have himg : IsCompact ((fun x => l.chart (pt x)) '' K) :=
      hKc.image_of_continuousOn (hcont.comp hpt.continuousOn fun x hx => hH x hx.1)
    have hnot : packed q ∉ (fun x => l.chart (pt x)) '' K := by
      rintro ⟨x, hx, e⟩
      rw [← hex] at e
      exact OnePoint.coe_ne_infty x
        (hbij.injOn (hH x hx.1) N34_3.pole_mem_closure_half e)
    filter_upwards [(hpk.tendsto q).eventually (himg.isClosed.isOpen_compl.mem_nhds hnot)]
      with z hz x hx e
    by_contra h
    exact hz ⟨x, ⟨hx.1, by simpa using not_lt.1 h⟩, by
      change l.chart (pt x) = packed z
      rw [hform x hx, e, packed_eq]⟩
  -- the tails
  have side : ∀ (p : Passage), ProperLine p.pos → ∀ (w : ℝ), p.pos w = q →
      ∀ (S : Set ℝ) (F : Filter ℝ), (∀ᶠ x in F, x ∈ S) → Tendsto (fun x : ℝ => (x : ℂ)) F
        (cocompact ℂ ⊓ 𝓟 T) →
      (∀ x ∈ S, ∃ t < w, l.chart (pt (x : ℂ)) = pt (dia (p.pos t))) →
      ∃ σ : ℝ → ℝ, (∀ x ∈ S, l.liftMap x = p.pos (σ x)) ∧ Tendsto σ F (𝓝[<] w) := by
    intro p hp w hpw S F hFS hF htail
    have : ∀ x : ℝ, ∃ t : ℝ, x ∈ S → t < w ∧ l.liftMap x = p.pos t := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨t, ht, e⟩ := htail x hx
        exact ⟨t, fun _ => ⟨ht, hunp _ _ e⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose σ hσ using this
    refine ⟨σ, fun x hx => (hσ x hx).2, tendsto_nhdsWithin_iff.2 ⟨?_, hFS.mono fun x hx => (hσ x hx).1⟩⟩
    have h1 : Tendsto (fun x => p.pos (σ x)) F (𝓝 (p.pos w)) := by
      rw [hpw]
      exact (hlim.comp hF).congr' (hFS.mono fun x hx => (hσ x hx).2)
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h1.eventually (line_near hp w hη)] with x hx
    have := hx (σ x) rfl
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have htop : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 T) :=
    tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left
      atTop_le_cocompact, tendsto_principal.2 ((eventually_gt_atTop 0).mono fun x hx =>
        hreal x hx.ne')⟩
  have hbot : Tendsto (fun x : ℝ => (x : ℂ)) atBot (cocompact ℂ ⊓ 𝓟 T) :=
    tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left
      atBot_le_cocompact, tendsto_principal.2 ((eventually_lt_atBot 0).mono fun x hx =>
        hreal x hx.ne)⟩
  obtain ⟨σ, hσ, hσl⟩ := side b hb v hbq (Ioi 0) atTop (eventually_gt_atTop 0) htop
    (fun x hx => tb.1 x ((hRr x).2 hx))
  obtain ⟨τ, hτ, hτl⟩ := side c hc r hcq (Iio 0) atBot (eventually_lt_atBot 0) hbot
    (fun x hx => tc.1 x ((hRl x).2 hx))
  refine ⟨hf, hinj, hneq, hlim, hHV, hopen, hbdry, hfar, ⟨σ, fun x hx => hσ x hx, hσl⟩, ?_,
    ⟨τ, fun x hx => hτ x hx, hτl⟩, ?_⟩
  · filter_upwards [tb.2] with t ht
    obtain ⟨x, hx, e⟩ := ht
    exact ⟨x, (hRr x).1 hx, hunp _ _ e⟩
  · filter_upwards [tc.2] with t ht
    obtain ⟨x, hx, e⟩ := ht
    exact ⟨x, (hRl x).1 hx, hunp _ _ e⟩

end IGBlueprint.Lib.N34_4
