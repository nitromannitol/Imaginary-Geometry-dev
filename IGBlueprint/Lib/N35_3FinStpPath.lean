import IGBlueprint.Lib.N35_3FinStpLaw
import IGBlueprint.Lib.N35_3FinZer
import IGBlueprint.Lib.N35_3FinDetOrd
import IGBlueprint.Lib.N40_2CorNice

/-!
# Node 35.3: one radial path, restarted at a time and stopped at the exit from a cap

Deterministic lemmas about one radial path; no second target occurs.

* `Good35`, `ae_good35`: the paths used, almost every branch of a legal word.
* `fine_rest35`, `tip_add35`: the restart of a good path.
* `cap_rest35`: what the hypothesis of `Step35` says of the restarted path.
* `capdom35`: a path which stays in a cap removes only points of the cap.
* `hit35`: the exit time from a cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The radial paths used in this file. -/
structure Good35 (r : Radial) : Prop where
  fine : Fine35 r
  gen : AllGen r.W

theorem ae_good35 {K : ℝ} (hK : 0 < K) {a : CircleWord} (ha : a.legal) (ht : -2 < a.total) (C : ℝ) :
    ∀ᵐ x ∂diskK K 0 C a, Good35 x.1 := by
  have h1 : (diskK K 0 C a).map Prod.fst = radial K (0/Real.sqrt K) a := diskK_fst K hK a ha C
  have h : ∀ᵐ r ∂radial K (0/Real.sqrt K) a, AllGen r.W := by
    filter_upwards [N24_2.ae_clean (μ := 0/Real.sqrt K) hK ha,
      N21_1Pair.ae_radialValidityEvent (μ := 0/Real.sqrt K) hK ha.1] with r h2 h3
    obtain ⟨-, h5, -, B, h7⟩ := h2
    exact N40_2Cor.allGen_of_event h5 ⟨h7.1.1, h7.1.2.1⟩ h3
  rw [← h1] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h, ae_fine35 hK ha ht C] with x h2 h3
  exact ⟨h3.1, h2⟩

variable {r : Radial}

theorem Fine35.basic (h : Fine35 r) : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) := h.2

theorem Fine35.diskGen (h : Fine35 r) (t : ℝ≥0) : diskGenerated r.W t :=
  h.2.2.1.2 t (by rw [h.2.1]; exact ENNReal.coe_lt_top)

theorem Fine35.tip0 (h : Fine35 r) : r.tip 0 = cis (r.W 0) := N23_1.radialTip_at_zero (h.diskGen 0)

theorem Good35.rest_gen (h : Good35 r) (p t : ℝ≥0) : diskGenerated (r.rest p).W t := h.gen.gen p t

theorem tip_add35 (h : Good35 r) (p t : ℝ≥0) : r.tip (p+t) = r.inv p ((r.rest p).tip t) :=
  RadSew.radialTip_add h.fine.1 (h.fine.diskGen p).1 (h.rest_gen p t).1

theorem contW35 (hW : Continuous r.W) (p : ℝ≥0) :
    ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (p : ℝ)) :=
  (hW.comp continuous_real_toNNReal).continuousOn

theorem tip_closed35 {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) : radialTip W t ∈ closure D := by
  rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact N35_3Zer.norm_tip_le h

/-- A point of the closed disk with image in the domain is the image of that point. -/
theorem eq_map_of_inv35 {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D)
    (hd : radialInv W t z ∈ radialDomain W t) : z = radialMap W t (radialInv W t z) := by
  obtain ⟨hc, hdiff, hbij, hinv, -, -⟩ := h
  by_cases hzD : z ∈ D
  · exact (hinv.1 hzD).symm
  · exfalso
    have ho (s : Set ℂ) (hs : s ⊆ D) (h1 : IsOpen s) : IsOpen (radialInv W t '' s) :=
      QuantumZipper.CA.isOpen_image_of_injOn' h1 (hdiff.mono hs) (hbij.injOn.mono hs)
    refine RadSew.not_mem_image_of_frontier hc hbij.injOn ho hz hzD ?_
    rw [hbij.image_eq]; exact hd

/-- The restart of a good path is fine. -/
theorem fine_rest35 (h : Good35 r) (p : ℝ≥0) : Fine35 (r.rest p) := by
  refine ⟨h.gen.cont.comp (continuous_const.add continuous_id), ?_, ⟨(h.gen.tip p).continuousOn, fun t _ =>
    h.rest_gen p t⟩, ?_⟩
  · show r.life - p = ⊤
    rw [h.fine.2.1]; simp
  · have hd := h.fine.diskGen p
    have ho : IsOpen (radialDomain r.W p) := RadGen.isOpen_radialDomain (contW35 h.fine.1 p)
    have h0 : (0:ℂ) ∈ radialDomain r.W p := by
      have h1 : radialInv r.W p 0 ∈ radialDomain r.W p := hd.2.2.1.mapsTo (mem_ball_self one_pos)
      have h2 : (0:ℂ) ∈ connectedComponentIn (D \ radialTip r.W '' Icc 0 p) 0 := by
        rw [hd.2.2.2.2.2] at h1
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩)
      rw [hd.2.2.2.2.2]; exact h2
    have hg : ContinuousAt (radialMap r.W p) 0 :=
      ((N21_1Pair.radialMap_conformal (contW35 h.fine.1 p)).1.differentiableAt (ho.mem_nhds h0)).continuousAt
    have hg0 : radialMap r.W p 0 = 0 := RadGen.radialMap_zero (contW35 h.fine.1 p)
    have hsh : Tendsto (fun t : ℝ≥0 => p+t) atTop atTop :=
      tendsto_atTop_mono (fun t => le_add_self) tendsto_id
    have hlim : Tendsto r.tip atTop (𝓝 (0:ℂ)) := h.fine.2.2.2
    have ht : Tendsto (fun t : ℝ≥0 => r.tip (p+t)) atTop (𝓝 (0:ℂ)) := hlim.comp hsh
    have hg1 : Tendsto (radialMap r.W p) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
      have h3 := hg.tendsto
      rwa [hg0] at h3
    have h3 : Tendsto (fun t : ℝ≥0 => radialMap r.W p (r.tip (p+t))) atTop (𝓝 (0:ℂ)) := hg1.comp ht
    refine h3.congr' ?_
    filter_upwards [ht (ho.mem_nhds h0)] with t ht'
    have h4 : r.tip (p+t) = radialInv r.W p ((r.rest p).tip t) := tip_add35 h p t
    have h5 : radialInv r.W p ((r.rest p).tip t) ∈ radialDomain r.W p := h4 ▸ ht'
    exact (congrArg (radialMap r.W p) h4).trans
      (eq_map_of_inv35 hd (tip_closed35 (h.rest_gen p t)) h5).symm

/-! ### Caps -/

/-- The tip of the restarted path stays in the closed cap which contains the removed set. -/
theorem cap_rest35 (h : Good35 r) {p q : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ y ∈ r.dom p, y ∉ r.dom (p+q) → ‖r.g p y - cis (r.W p)‖ < δ) :
    ∀ s ≤ q, ‖(r.rest p).tip s - cis (r.W p)‖ ≤ δ := by
  have hf := fine_rest35 h p
  have hW0 : (r.rest p).W 0 = r.W p := by show r.W (p+0) = _; rw [add_zero]
  have hcl : IsClosed {s : ℝ≥0 | ‖(r.rest p).tip s - cis (r.W p)‖ ≤ δ} :=
    isClosed_le ((h.gen.tip p).sub continuous_const).norm continuous_const
  have hlt : ∀ s < q, ‖(r.rest p).tip s - cis (r.W p)‖ ≤ δ := fun s hs => by
    have h1 := N35_3Zer.tip_removed hf.1 hf.diskGen hs
    have h2 : closure {y : ℂ | y ∈ D ∧ y ∉ radialDomain (r.rest p).W q} ⊆ closedBall (cis (r.W p)) δ := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      have hd := h.fine.diskGen p
      have h3 : radialInv r.W p y ∈ radialDomain r.W p := hd.2.2.1.mapsTo hy.1
      have h4 : radialMap r.W p (radialInv r.W p y) = y := hd.2.2.2.1.1 hy.1
      have h5 := hcap _ h3 (fun h6 => hy.2 (h4 ▸ (RadSew.mem_radialDomain_add_iff.1 h6).2))
      rw [mem_closedBall, dist_eq_norm]
      have h7 : r.g p (radialInv r.W p y) = y := h4
      rw [h7] at h5; exact h5.le
    have h3 := h2 h1
    rwa [mem_closedBall, dist_eq_norm] at h3
  intro s hs
  rcases hs.lt_or_eq with hs | rfl
  · exact hlt s hs
  · rcases eq_or_ne s 0 with rfl | h0
    · show ‖(r.rest p).tip 0 - _‖ ≤ δ
      rw [hf.tip0, hW0, sub_self, norm_zero]; exact hδ
    · have h1 : s ∈ closure (Iio s) := by
        rw [closure_Iio' ⟨(0:ℝ≥0), pos_iff_ne_zero.2 h0⟩]; exact (le_rfl : s ≤ s)
      exact closure_minimal hlt hcl h1

/-- A path which stays in a cap removes only points of the cap. -/
theorem capdom35 {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) {e : ℂ} {ρ : ℝ} (he : ‖e‖ = 1) (hρ : ρ < 1)
    (htr : ∀ s ≤ t, ‖radialTip W s - e‖ ≤ ρ) {y : ℂ} (hy : y ∈ D) (hyt : y ∉ radialDomain W t) : ‖y-e‖ ≤ ρ := by
  by_contra hc
  rw [not_le] at hc
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  set σ : ℝ := (1+‖y‖^2)/2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by nlinarith [norm_nonneg y]
  set b : ℂ := -(σ:ℂ)*e with hb
  have hsq : ∀ z : ℂ, ‖z‖^2 = z.re^2+z.im^2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have he2 : e.re^2+e.im^2 = 1 := by rw [← hsq, he]; norm_num
  have hy2 : y.re^2+y.im^2 < 1 := by rw [← hsq]; nlinarith [norm_nonneg y]
  have hbre : b.re = -σ*e.re := by simp [hb]
  have hbim : b.im = -σ*e.im := by simp [hb]
  have hbD : b ∈ D := by
    rw [D, mem_ball_zero_iff, hb, norm_mul, he, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hσ0.le]
    exact hσ1
  have hs1 : segment ℝ y b ⊆ D \ closedBall e ρ := by
    intro z hz
    refine ⟨(convex_ball (0:ℂ) 1).segment_subset hy hbD hz, fun hz' => ?_⟩
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
    rw [mem_closedBall, dist_eq_norm] at hz'
    have h1 : ‖α • y + β • b - e‖^2 < ‖y-e‖^2 :=
      pow_lt_pow_left₀ (hz'.trans_lt hc) (norm_nonneg _) two_ne_zero
    rw [hsq, hsq] at h1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      hbre, hbim] at h1
    obtain rfl : α = 1-β := by linarith
    have hyy : y.re^2+y.im^2 = 2*σ-1 := by rw [← hsq, hσ]; ring
    have h2 : (y.re*e.re+y.im*e.im)^2 ≤ 1 := by
      nlinarith [sq_nonneg (y.re*e.im-y.im*e.re)]
    have h3 : y.re*e.re+y.im*e.im ≥ -1 := by nlinarith
    have h4 : 0 ≤ β * ((y.re-e.re)*(-σ*e.re-y.re)+(y.im-e.im)*(-σ*e.im-y.im)) := by
      refine mul_nonneg hβ ?_
      have : (y.re-e.re)*(-σ*e.re-y.re)+(y.im-e.im)*(-σ*e.im-y.im) =
          σ*(e.re^2+e.im^2) - (y.re^2+y.im^2) + (1-σ)*(y.re*e.re+y.im*e.im) := by ring
      rw [this, he2, hyy]
      nlinarith
    nlinarith [sq_nonneg (β*(-σ*e.re-y.re)), sq_nonneg (β*(-σ*e.im-y.im))]
  have hs2 : segment ℝ b 0 ⊆ D \ closedBall e ρ := by
    intro z hz
    refine ⟨(convex_ball (0:ℂ) 1).segment_subset hbD (mem_ball_self one_pos) hz, fun hz' => ?_⟩
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
    rw [mem_closedBall, dist_eq_norm] at hz'
    have h1 : α • b + β • (0:ℂ) - e = ((-(α*σ+1) : ℝ) : ℂ) * e := by
      rw [hb, Complex.real_smul, smul_zero, add_zero]; push_cast; ring
    rw [h1, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)] at hz'
    nlinarith
  have hU : D \ closedBall e ρ ⊆ D \ radialTip W '' Icc 0 t := by
    rintro z ⟨hz, hz'⟩
    refine ⟨hz, ?_⟩
    rintro ⟨s, hs, rfl⟩
    exact hz' (by rw [mem_closedBall, dist_eq_norm]; exact htr s hs.2)
  have hcon : IsPreconnected (segment ℝ y b ∪ segment ℝ b 0) :=
    (convex_segment y b).isPreconnected.union b (right_mem_segment ℝ y b) (left_mem_segment ℝ b 0)
      (convex_segment b 0).isPreconnected
  have hin := hcon.subset_connectedComponentIn (F := D \ radialTip W '' Icc 0 t) (x := 0)
    (Or.inr (right_mem_segment ℝ b 0)) ((union_subset hs1 hs2).trans hU)
  exact hyt (by rw [h.2.2.2.2.2]; exact hin (Or.inl (left_mem_segment ℝ y b)))

/-- The exit time from a cap at the tip. -/
theorem hit35 (hr : Fine35 r) {e : ℂ} {ρ : ℝ} (he : ‖e‖ = 1) (hρ : ρ < 1)
    (h0 : ‖cis (r.W 0) - e‖ < ρ) :
    ∃ t : ℝ≥0, (∀ s < t, ‖r.tip s - e‖ < ρ) ∧ ρ ≤ ‖r.tip t - e‖ ∧ ∀ s ≤ t, ‖r.tip s - e‖ ≤ ρ := by
  have hc : Continuous r.tip := continuous_tip35 hr.2
  have hcn : Continuous fun s => ‖r.tip s - e‖ := (hc.sub continuous_const).norm
  set E : Set ℝ≥0 := {t | ρ ≤ ‖r.tip t - e‖} with hE
  have hEc : IsClosed E := isClosed_le continuous_const hcn
  have hne : E.Nonempty := by
    have h1 : Tendsto (fun s => ‖r.tip s - e‖) atTop (𝓝 ‖0 - e‖) := (hr.2.2.2.sub_const e).norm
    rw [zero_sub, norm_neg, he] at h1
    obtain ⟨t, ht⟩ := (h1.eventually (lt_mem_nhds hρ)).exists
    exact ⟨t, le_of_lt ht⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, τ = sInf E := ⟨_, rfl⟩
  have hmem : ρ ≤ ‖r.tip τ - e‖ := by rw [hτ]; exact hEc.csInf_mem hne (OrderBot.bddBelow E)
  have hbef : ∀ s < τ, ‖r.tip s - e‖ < ρ := fun s hs =>
    not_le.1 fun h => not_le.2 hs (by rw [hτ]; exact csInf_le (OrderBot.bddBelow E) h)
  refine ⟨τ, hbef, hmem, fun s hs => ?_⟩
  rcases hs.lt_or_eq with hs | rfl
  · exact (hbef s hs).le
  · have hpos : 0 < s := by
      refine pos_iff_ne_zero.2 fun h1 => ?_
      rw [h1, hr.tip0] at hmem
      exact absurd h0 (not_lt.2 hmem)
    have h1 : s ∈ closure (Iio s) := by
      rw [closure_Iio' ⟨(0:ℝ≥0), hpos⟩]; exact (le_rfl : s ≤ s)
    exact closure_minimal (fun y hy => (hbef y hy).le) (isClosed_le hcn continuous_const) h1

end IGBlueprint.Lib.N35_3
