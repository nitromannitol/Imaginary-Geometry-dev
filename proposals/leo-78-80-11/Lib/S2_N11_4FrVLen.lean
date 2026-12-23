import IGBlueprint.Lib.S2_N11_4FrVMid
import IGBlueprint.Lib.N9_4CutLocal

/-!
# Node 11.4, the comparison of the reversed chord: the part of the line over the right side of the rectangle
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4Fre

variable {E : EndBox} {l r h : ℝ}

/-- The right side of the rectangle, without its ends. -/
def wl (r h : ℝ) : Set ℂ := {z : ℂ | z.re = r ∧ |z.im| < h}

theorem wl_sub (R : Rc l r h) : wl r h ⊆ cb l r h := fun _ hz => ⟨⟨hz.1 ▸ R.lr.le, hz.1.le⟩, hz.2.le⟩

theorem continuous_realPt : Continuous (realPt : ℝ → Sph) := OnePoint.continuous_coe.comp continuous_ofReal

theorem realPt_inj {x y : ℝ} (e : realPt x = realPt y) : x = y := by
  exact_mod_cast OnePoint.coe_injective e

theorem realPt_notMem (x : ℝ) : realPt x ∉ half := by
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)

/-- The real points of a closed set which does not contain infinity are bounded. -/
theorem real_bounded {K : Set Sph} (hK : IsClosed K) (hp : pole ∉ K) : Bornology.IsBounded {x : ℝ | realPt x ∈ K} := by
  have e : K = ((↑) : ℂ → Sph) '' (((↑) : ℂ → Sph) ⁻¹' K) := by
    refine Subset.antisymm (fun p hp' => ?_) (image_preimage_subset _ _)
    induction p using OnePoint.rec with
    | infty => exact absurd hp' hp
    | coe z => exact ⟨z, hp', rfl⟩
  have h1 : IsCompact (((↑) : ℂ → Sph) ⁻¹' K) := (OnePoint.isClosed_image_coe.1 (e ▸ hK)).2
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨M, fun x hx => ?_⟩
  have := hM (x : ℂ) hx
  rwa [norm_real] at this

/-- The inverse of an injective chart is continuous. -/
theorem inv_cont {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    ContinuousOn (Function.invFunOn f (closure half)) (f '' closure half) :=
  N9_4.continuousOn_invFunOn_image isClosed_closure hf hi

/-- **The part of the line over the right side** is an open interval about `0`, and a corner is over its right end. -/
theorem exists_len (hE : E.valid) (R : Rc l r h) {d : ChordData} (hg : d.good) (hreg : d.region = E.F '' bx l r h)
    (hla : d.launch = E.F ⟨r, 0⟩) (hgo : d.goal = E.F ⟨l, 0⟩) : ∃ ℓ : Side → ℝ, (∀ s, 0 < ℓ s) ∧
      (∀ u ∈ closure half, (d.f u ∈ E.F '' wl r h ↔ u ∈ seg ℓ)) ∧
      ∃ z : ℂ, z.re = r ∧ |z.im| = h ∧ d.f (realPt (ℓ .right)) = E.F z := by
  have hf : Extended d.f half (E.F '' bx l r h) := hreg ▸ hg.2.1
  obtain ⟨hinj, him, hbd⟩ := rect_chart hE R hf
  have hcl : ∀ x : ℝ, realPt x ∈ closure half := fun x => N2_9.realPt_mem_closure_half x
  have hfr : Continuous fun x : ℝ => d.f (realPt x) := hf.2.comp_continuous continuous_realPt hcl
  have wf : wl r h ⊆ EndBox.frame := (wl_sub R).trans (cb_frame R)
  set J : Set ℝ := {x | d.f (realPt x) ∈ E.F '' wl r h} with hJ
  -- the rest of the rim
  set M : Set ℂ := cb l r h ∩ ({z : ℂ | z.re = l} ∪ {z : ℂ | |z.im| = h}) with hM
  have hMc : IsClosed (E.F '' M) := by
    refine (((cb_compact l r h).inter_right ?_).image_of_continuousOn
      (hE.1.mono (inter_subset_left.trans (cb_frame R)))).isClosed
    exact (isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_im.abs continuous_const)
  have hJM : J = (fun x : ℝ => d.f (realPt x)) ⁻¹' (E.F '' M)ᶜ := by
    ext x
    obtain ⟨z, hz, hz', e⟩ := hbd (realPt x) (hcl x) (realPt_notMem x)
    show d.f (realPt x) ∈ E.F '' wl r h ↔ d.f (realPt x) ∉ E.F '' M
    rw [e]
    constructor
    · rintro ⟨w, hw, e1⟩ ⟨w', hw', e2⟩
      obtain rfl := hE.2.1 (wf hw) (cb_frame R hz) e1
      obtain rfl := hE.2.1 (cb_frame R hw'.1) (cb_frame R hz) e2
      rcases hw'.2 with k | k
      · exact R.lr.ne (k.symm.trans hw.1)
      · exact hw.2.ne k
    · intro k
      have k1 : z.re ≠ l := fun k' => k ⟨z, ⟨hz, Or.inl k'⟩, rfl⟩
      have k2 : |z.im| ≠ h := fun k' => k ⟨z, ⟨hz, Or.inr k'⟩, rfl⟩
      have k3 : |z.im| < h := lt_of_le_of_ne hz.2 k2
      refine ⟨z, ⟨?_, k3⟩, rfl⟩
      by_contra k4
      exact hz' ⟨⟨lt_of_le_of_ne hz.1.1 k1.symm, lt_of_le_of_ne hz.1.2 k4⟩, k3⟩
  have hJo : IsOpen J := hJM ▸ hMc.isOpen_compl.preimage hfr
  -- the inverse chart
  set g : Sph → Sph := Function.invFunOn d.f (closure half) with hgd
  have gm : ∀ p ∈ E.F '' cb l r h, g p ∈ closure half ∧ d.f (g p) = p := fun p hp => by
    have : p ∈ d.f '' closure half := him.symm ▸ hp
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have gc : ContinuousOn g (E.F '' cb l r h) := by
    rw [← him]
    exact inv_cont hf.2 hinj
  have hpole : d.f pole ∉ E.F '' {z : ℂ | z.re = r ∧ |z.im| ≤ h} := by
    rintro ⟨w, hw, e⟩
    have e1 : E.F w = E.F ⟨l, 0⟩ := e.trans hgo
    have e2 := hE.2.1 (cb_frame R ⟨⟨hw.1 ▸ R.lr.le, hw.1.le⟩, hw.2⟩) (cb_frame R (left_mem R (z0 R))) e1
    exact R.lr.ne' (hw.1.symm.trans (congrArg Complex.re e2))
  have hwS : wl r h ⊆ {z : ℂ | z.re = r ∧ |z.im| ≤ h} := fun z hz => ⟨hz.1, hz.2.le⟩
  have hreal : ∀ u ∈ closure half, d.f u ∈ E.F '' wl r h → ∃ x : ℝ, u = realPt x := by
    intro u hu hu'
    have huh : u ∉ half := fun k => by
      obtain ⟨w, hw, e⟩ := hu'
      have : d.f u ∈ E.F '' bx l r h := hreg ▸ mem_image_of_mem _ k
      rw [← e] at this
      exact im_notMem hE R (bx_frame R) (wl_sub R hw) (fun k => k.1.2.ne hw.1) this
    rcases N11_4F.boundary_cases hu huh with k | k | ⟨s, y, -, k⟩
    · exact ⟨0, k.trans (by simp [realPt])⟩
    · exact absurd (image_mono hwS (k ▸ hu')) hpole
    · exact ⟨y, k⟩
  have hJc : IsPreconnected J := by
    have h1 : IsPreconnected (g '' (E.F '' wl r h)) := by
      have hw : IsPreconnected (wl r h) := by
        have e : wl r h = {z : ℂ | z.re ∈ ({r} : Set ℝ) ∧ z.im ∈ Ioo (-h) h} := by
          ext z
          simp only [wl, mem_ofPred_eq, mem_singleton_iff, abs_lt, mem_Ioo]
        rw [e]
        exact prod_conn (convex_singleton r) (convex_Ioo _ _)
      exact (hw.image _ (hE.1.mono wf)).image _ (gc.mono (image_mono (wl_sub R)))
    have h2 : J = (fun p : Sph => (value p).re) '' (g '' (E.F '' wl r h)) := by
      ext x
      constructor
      · intro hx
        refine ⟨realPt x, ⟨_, hx, hinj (gm _ (image_mono (wl_sub R) hx)).1 (hcl x)
          (gm _ (image_mono (wl_sub R) hx)).2⟩, ?_⟩
        show ((x : ℂ)).re = x
        exact ofReal_re x
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨m1, m2⟩ := gm p (image_mono (wl_sub R) hp)
        obtain ⟨x, hx⟩ := hreal (g p) m1 (m2.symm ▸ hp)
        have e : (value (g p)).re = x := by rw [hx]; exact ofReal_re x
        show d.f (realPt (value (g p)).re) ∈ E.F '' wl r h
        rw [e, ← hx, m2]
        exact hp
    rw [h2]
    refine h1.image _ fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨m1, m2⟩ := gm q (image_mono (wl_sub R) hq)
    obtain ⟨x, hx⟩ := hreal (g q) m1 (m2.symm ▸ hq)
    rw [hx]
    have h3 : ContinuousAt value (realPt x) := (OnePoint.continuousAt_coe).2 (by
      show ContinuousAt (fun w : ℂ => value (pt w)) _
      exact continuousAt_id)
    exact (continuous_re.continuousAt.comp h3).continuousWithinAt
  have e0 : realPt 0 = pt 0 := by simp [realPt]
  have hJ0 : (0 : ℝ) ∈ J := by
    show d.f (realPt 0) ∈ E.F '' wl r h
    rw [e0]
    exact ⟨⟨r, 0⟩, ⟨rfl, by show |(0 : ℝ)| < h; rw [abs_zero]; exact R.h0⟩, hla.symm⟩
  -- the closed side
  have hSc : IsClosed (closure half ∩ d.f ⁻¹' (E.F '' {z : ℂ | z.re = r ∧ |z.im| ≤ h})) := by
    refine hf.2.preimage_isClosed_of_isClosed isClosed_closure ?_
    have : IsCompact (cb l r h ∩ {z : ℂ | z.re = r}) :=
      (cb_compact l r h).inter_right (isClosed_eq continuous_re continuous_const)
    have e : {z : ℂ | z.re = r ∧ |z.im| ≤ h} = cb l r h ∩ {z : ℂ | z.re = r} := by
      ext z
      exact ⟨fun k => ⟨⟨⟨k.1 ▸ R.lr.le, k.1.le⟩, k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
    rw [e]
    exact (this.image_of_continuousOn (hE.1.mono (inter_subset_left.trans (cb_frame R)))).isClosed
  have hJS : ∀ x ∈ J, realPt x ∈ closure half ∩ d.f ⁻¹' (E.F '' {z : ℂ | z.re = r ∧ |z.im| ≤ h}) := fun x hx =>
    ⟨hcl x, image_mono hwS hx⟩
  obtain ⟨α, β, hα, hβ, hαβ⟩ := open_interval hJo hJc hJ0 ((real_bounded hSc fun k => hpole k.2).subset hJS)
  refine ⟨fun s => s.select (-α) β, fun s => ?_, fun u hu => ⟨fun hu' => ?_, ?_⟩, ?_⟩
  · cases s
    · show 0 < -α
      linarith
    · exact hβ
  · obtain ⟨x, rfl⟩ := hreal u hu hu'
    have hx : x ∈ Ioo α β := hαβ ▸ (show x ∈ J from hu')
    exact ⟨x, by show x ∈ Ioo (-(-α)) β; rwa [neg_neg], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Ioo (-(-α)) β := hx
    rw [neg_neg, ← hαβ] at hx'
    exact hx'
  · have hβc : β ∈ closure J := by
      rw [hαβ, closure_Ioo (by linarith)]
      exact ⟨by linarith, le_rfl⟩
    have hβn : β ∉ J := fun k => by
      rw [hαβ] at k
      exact lt_irrefl _ k.2
    obtain ⟨-, z, hz, e⟩ : realPt β ∈ closure half ∩ d.f ⁻¹' (E.F '' {z : ℂ | z.re = r ∧ |z.im| ≤ h}) :=
      closure_minimal (t := realPt ⁻¹' _) hJS (hSc.preimage continuous_realPt) hβc
    refine ⟨z, hz.1, ?_, e.symm⟩
    by_contra k
    exact hβn ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2 k⟩, e⟩

end Lib.N11_4FrV
end IGBlueprint
