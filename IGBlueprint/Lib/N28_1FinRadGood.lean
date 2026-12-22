import IGBlueprint.Lib.N28_1FinColPos
import IGBlueprint.Lib.N28_1FinRetain
import IGBlueprint.Lib.N28_1FinSide

/-! If the domain at the first collision has no circle point on its boundary,
then the radial strand has closed a loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1

structure RadGood (r : Radial) : Prop where
  all : AllGen r.W
  force : ForceEq r.W r.oneGap
  side : SideRule r.W r.oneGap
  inj : Function.Injective (radialCoverTip r.W)

theorem ae_radGood {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, RadGood r := by
  filter_upwards [ae_allGen (μ := μ) (w := w) hq.1 hρ hx,ae_forceEq (μ := μ) (w := w) hq.1 hρ hx,
    ae_radial_window_geometry (μ := μ) (w := w) hq hρ hx] with r hA hF hgeo
  have hC := contactRule_of_geometry hA hF.mem hgeo
  refine ⟨hA,hF,fun v hv ε hε => ?_,coverTip_injective hA hF hC⟩
  obtain ⟨u,δ,hu,h1,h2,h3⟩ := hC v ε hε
  have huv : u < v := by
    rcases hu with h | h
    · exact absurd h.2 hv.ne'
    · exact h
  exact ⟨u,huv,h1,h3.2 (v-u) (tsub_pos_of_lt huv) (tsub_le_iff_left.2 h2.le)⟩

theorem Suc.mono {γ : ℝ → ℂ} {g : ℝ → ℝ} {q t t' : ℝ} (h : Suc γ g q t) (ht : t ≤ t') : Suc γ g q t' := by
  obtain ⟨T,hT,h1⟩ := h
  exact ⟨T,⟨hT.1,hT.2.trans ht⟩,h1⟩

/-- The strand and the gap on real times. -/
def Rsuc (r : Radial) (q t : ℝ) : Prop :=
  Suc (fun s : ℝ => radialTip r.W s.toNNReal) (fun s : ℝ => r.oneGap s.toNNReal) q t

theorem rtrj_mem_sucTest' {r : Radial} (hA : AllGen r.W) (hG : Continuous r.oneGap)
    (hinj : Function.Injective (radialCoverTip r.W)) {q t : ℝ} (hq : 0 ≤ q) (hqt : q ≤ t) :
    rtrj r ∈ sucTest q t ↔ Rsuc r q t := by
  have he : (fun s => (rtrj r s).1) = fun s : ℝ => radialTip r.W s.toNNReal := by
    funext s
    exact N20_1T.tipM_eq hA.cont (hA.gen0 _)
  have hl : Continuous fun s : ℝ => Complex.I*radialCoverTip r.W s.toNNReal :=
    continuous_const.mul ((continuous_coverTip hA).comp continuous_real_toNNReal)
  rw [mem_sucTest hqt (by rw [he]; exact (hA.tip0.comp continuous_real_toNNReal).continuousOn)
    (hG.comp continuous_real_toNNReal).continuousOn hl.continuousOn (fun a ha b hb hab => ?_) fun s hs => ?_,he]
  · rfl
  · have h1 := hinj (mul_left_cancel₀ Complex.I_ne_zero hab)
    exact (Real.toNNReal_eq_toNNReal_iff (hq.trans ha.1) (hq.trans hb.1)).1 h1
  · rw [congrFun he s]
    exact radialCoverTip_exp hA.cont (hA.gen0 _)

theorem rtrj_mem_sucTest {r : Radial} (h : RadGood r) {q t : ℝ} (hq : 0 ≤ q) (hqt : q ≤ t) :
    rtrj r ∈ sucTest q t ↔ Rsuc r q t := rtrj_mem_sucTest' h.all h.force.cont h.inj hq hqt

theorem allGen_shift {W : Angle} (hA : AllGen W) (s : ℝ≥0) : AllGen (shiftW W s) := by
  refine ⟨continuous_shiftW hA.cont s,fun u t => ?_,fun u => ?_⟩
  · have h1 := hA.gen (s+u) t
    rwa [←N23_1Fin.shiftW_shiftW] at h1
  · have h1 := hA.tip (s+u)
    rwa [←N23_1Fin.shiftW_shiftW] at h1

theorem injective_shift {W : Angle} (hA : AllGen W) (hi : Function.Injective (radialCoverTip W)) (s : ℝ≥0) :
    Function.Injective (radialCoverTip (shiftW W s)) := by
  intro a b hab
  have h1 (a : ℝ≥0) := coverTip_step hA (le_self_add : s ≤ s+a)
  simp only [add_tsub_cancel_left] at h1
  have h2 : radialCoverTip W (s+a) = radialCoverTip W (s+b) := by rw [h1 a,h1 b,hab]
  exact add_left_cancel (hi h2)

theorem suc_of_compact {r : Radial} (hr : RadGood r) {h : ℝ≥0} (hh : 0 < h) (hno : ∀ t < h, ¬ Hit r t)
    (hc : closure (radialDomain r.W h) ⊆ D) : Rsuc r 0 h := by
  have hA := hr.all
  let W := r.W
  have hpi := Real.pi_pos
  have hh' : (0 : ℝ) < h := NNReal.coe_pos.2 hh
  by_cases hi : InjOn (radialTip W) (Icc 0 h)
  · exfalso
    have hcirc : ∀ t ≤ h, radialTip W t ∈ circle → t = 0 ∨ t = h := by
      intro t ht htc
      rcases eq_or_ne t 0 with h0 | h0
      · exact Or.inl h0
      · refine Or.inr (le_antisymm ht (not_lt.1 fun hlt => hno t hlt ?_))
        exact contact_collision hA hr.force hr.side (pos_iff_ne_zero.2 h0) htc
    obtain ⟨b,hb,hbh⟩ : ∃ b : ℝ, |b| < 2*π ∧ (radialTip W h ∈ circle → radialCoverTip W h = ((W 0+b : ℝ) : ℂ)) := by
      by_cases hhc : radialTip W h ∈ circle
      · have hne : ∀ u < h, radialTip W u ≠ radialTip W h := fun u hu he =>
          hu.ne (hi ⟨bot_le,hu.le⟩ ⟨bot_le,le_rfl⟩ he)
        have hbn {u : ℝ} (hu : u ∈ Ico (0 : ℝ) h) (k : ℤ) : backGap W h u ≠ 2*π*k := backGap_ne hA hhc hne hu k
        have hcont : ContinuousOn (backGap W h) (Icc 0 (h : ℝ)) := backGap_continuousOn hA
        have hend : backGap W h h = 0 := backGap_end hA
        have h1 := (hcont h ⟨hh'.le,le_rfl⟩).tendsto
        rw [hend] at h1
        have h2 : ∀ᶠ u in 𝓝[Icc 0 (h : ℝ)] (h : ℝ), backGap W h u ∈ Ioo (-(2*π)) (2*π) :=
          h1.eventually (Ioo_mem_nhds (by linarith) (by linarith))
        have h3 : ∀ᶠ u in 𝓝[<] (h : ℝ), u ∈ Ico (0 : ℝ) h ∧ backGap W h u ∈ Ioo (-(2*π)) (2*π) := by
          have h4 : Ico (0 : ℝ) h ∈ 𝓝[<] (h : ℝ) := Ico_mem_nhdsLT hh'
          refine Filter.inter_mem h4 ?_
          have h5 : 𝓝[<] (h : ℝ) ≤ 𝓝[Icc 0 (h : ℝ)] (h : ℝ) :=
            nhdsWithin_le_iff.2 (Filter.mem_of_superset h4 Ico_subset_Icc_self)
          exact h5 h2
        obtain ⟨u,hu,hub⟩ := h3.exists
        have h6 := stay_between hcont hu hub (fun v hv => by simpa using hbn hv (-1)) (fun v hv => by simpa using hbn hv 1)
          0 ⟨le_rfl,hh'⟩
        exact ⟨backGap W h 0,abs_lt.2 h6,fun _ => coverTip_eq_backGap hA hhc⟩
      · exact ⟨0,by rw [abs_zero]; positivity,fun h1 => absurd h1 hhc⟩
    obtain ⟨hb1,hb2⟩ := abs_lt.1 hb
    have hmm : max 0 b-min 0 b < 2*π := by
      rcases le_total 0 b with h1 | h1
      · rw [max_eq_right h1,min_eq_left h1]; linarith
      · rw [max_eq_left h1,min_eq_right h1]; linarith
    have hfree := radial_free_arc hA hh hi (α := W 0+min 0 b) (β := W 0+max 0 b)
      (θ₀ := (W 0+max 0 b+(W 0+min 0 b+2*π))/2) (by linarith [min_le_max (a := (0 : ℝ)) (b := b)])
      (fun t ht htc => by
        rcases hcirc t ht htc with rfl | rfl
        · exact ⟨W 0,⟨by linarith [min_le_left 0 b],by linarith [le_max_left 0 b]⟩,radialCoverTip_zero hA.cont (hA.gen0 0)⟩
        · exact ⟨W 0+b,⟨by linarith [min_le_right 0 b],by linarith [le_max_right 0 b]⟩,hbh htc⟩)
      ⟨by linarith,by linarith⟩
    have h1 := mem_ball_zero_iff.1 (hc hfree)
    rw [mem_sphere_zero_iff_norm.1 (cis_mem_circle _)] at h1
    exact lt_irrefl _ h1
  · have hR : Rpt (fun s : ℝ => radialTip W s.toNNReal) 0 h := by
      unfold InjOn at hi
      push Not at hi
      obtain ⟨u,hu,v,hv,he,hne⟩ := hi
      have key {u v : ℝ≥0} (huv : u < v) (hv : v ≤ h) (he : radialTip W u = radialTip W v) :
          Rpt (fun s : ℝ => radialTip W s.toNNReal) 0 h :=
        ⟨u,v,u.coe_nonneg,NNReal.coe_lt_coe.2 huv,NNReal.coe_le_coe.2 hv,by simpa only [Real.toNNReal_coe] using he⟩
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact key h1 hv.2 he
      · exact key h1 hu.2 he.symm
    obtain ⟨T,hT,hu,-⟩ := exists_first (l := fun s : ℝ => Complex.I*radialCoverTip W s.toNNReal)
      (continuous_const.mul ((continuous_coverTip hA).comp continuous_real_toNNReal)).continuousOn
      (fun a ha b hb hab => (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 (hr.inj (mul_left_cancel₀ Complex.I_ne_zero hab)))
      (fun s _ => radialCoverTip_exp hA.cont (hA.gen0 _)) hR
    refine ⟨T,hT,hu,fun v hv => hno v.toNNReal ?_⟩
    rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ hv.1]
    exact hv.2.trans_le hT.2

theorem Rsuc.rotate {r s : Radial} {w : ℝ} (hr : AllGen r.W) (hs : AllGen s.W) (hW : s.W = fun t => w+r.W t)
    (hG : s.oneGap = r.oneGap) {q t : ℝ} (h : Rsuc r q t) : Rsuc s q t := by
  have ht (u : ℝ≥0) : radialTip s.W u = cis w*radialTip r.W u := by
    have h1 := hs.gen0 u
    rw [hW] at h1 ⊢
    exact radialTip_rotate hr.cont (hr.gen0 u) w h1
  obtain ⟨T,hT,⟨u,hu,he⟩,h2⟩ := h
  refine ⟨T,hT,⟨u,hu,?_⟩,fun v hv => by simpa only [hG] using h2 v hv⟩
  have he' : radialTip r.W u.toNNReal = radialTip r.W T.toNNReal := he
  simp only [ht]
  rw [he']

end IGBlueprint.Lib.N28_1Fin
