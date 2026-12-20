import IGBlueprint.Lib.N6_4IntAccess
import IGBlueprint.Lib.N15_4TargetStop
import InteractingSLE.WangWu.Prop420Ext

/-! Node 6.4, interior tips. A fresh closed-disk cut at an interior tip. If a
simple stage meets a bank view at an interior physical point at time `t`, then
inside any open physical neighbourhood of that point there is a closed
rational disk whose image the stage first hits at a positive time no later
than `t`. The stage segment at that time is the first-visit cut of the image,
the tip lies on the image, and between the cut and `t` the stage stays in the
image of the neighbourhood. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6ClosedHit IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N2_8

/-- **Fresh closed-disk cut.** -/
theorem exists_int_fresh_cut {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hs : SimpleStage a) {t : ℝ≥0} (ht0 : 0 < t) (htL : (t : ℝ≥0∞) < a.life)
    {p : ℂ} (hp : p ∈ points C.inside) (htip : pt (a.η t) = A.f (pt p))
    {O : Set ℂ} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ c : ℚ × ℚ, ∃ r : ℚ, 0 < r ∧ p ∈ closedBall (WangWu.ratPt c.1 c.2) (r : ℝ) ∧
      closedBall (WangWu.ratPt c.1 c.2) (r : ℝ) ⊆ O ∩ points C.inside ∧
      ∃ T ≤ t, 0 < T ∧ (T : ℝ≥0∞) < a.life ∧
        a.segment T = a.path.through (A.f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))) ∧
        (∃ p₀ ∈ closedBall (WangWu.ratPt c.1 c.2) (r : ℝ), pt (a.η T) = A.f (pt p₀)) ∧
        ∀ u ∈ Icc T t, ∃ p' ∈ O ∩ points C.inside, pt (a.η u) = A.f (pt p') := by
  have hηc := N2_5.continuous_eta_of_generated hg
  have hK (w : ℂ) (hw : w ∈ points C.inside) : pt w ∈ closure (onSphere C.inside) :=
    subset_closure ⟨w,hw,rfl⟩
  have hne (w : ℂ) (hw : w ∈ points C.inside) : A.f (pt w) ≠ pole :=
    fun he => hA.2.2.2.2.1 ⟨pt w,hK w hw,he⟩
  have hgpt (w : ℂ) (hw : w ∈ points C.inside) : pt (localCoord A.f w) = A.f (pt w) :=
    N4_5.pt_value' (hne w hw)
  have hgc : ContinuousOn (fun w : ℂ => A.f (pt w)) (points C.inside) :=
    hA.2.1.comp OnePoint.continuous_coe.continuousOn fun w hw => hK w hw
  obtain ⟨ρ₁,hρ₁,hρ₁O⟩ := Metric.isOpen_iff.1 (hO.inter C.inside.isOpen) p ⟨hpO,hp⟩
  have hball : ball p ρ₁ ⊆ points C.inside := fun w hw => (hρ₁O hw).2
  have hgd : DifferentiableOn ℂ (localCoord A.f) (ball p ρ₁) := hA.2.2.2.2.2.1.mono hball
  have hp₁ : p + ((ρ₁/2 : ℝ) : ℂ) ∈ ball p ρ₁ := by
    rw [Metric.mem_ball,Complex.dist_eq,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ρ₁/2)]
    linarith
  have hnc : ∃ x ∈ ball p ρ₁, ∃ y ∈ ball p ρ₁, localCoord A.f x ≠ localCoord A.f y := by
    refine ⟨p,mem_ball_self hρ₁,p + ((ρ₁/2 : ℝ) : ℂ),hp₁,fun he => ?_⟩
    have h1 : A.f (pt p) = A.f (pt (p + ((ρ₁/2 : ℝ) : ℂ))) := by
      rw [← hgpt _ (hball (mem_ball_self hρ₁)),← hgpt _ (hball hp₁),he]
    have h2 := OnePoint.coe_injective (hA.2.2.1 (hK _ (hball (mem_ball_self hρ₁))) (hK _ (hball hp₁)) h1)
    have h3 := congrArg Complex.re h2
    simp only [Complex.add_re,Complex.ofReal_re] at h3
    linarith
  have hWo : IsOpen (localCoord A.f '' ball p ρ₁) :=
    IGBlueprint.Lib.N29_3L.isOpen_image_ball hgd hnc le_rfl
  have hU : IsOpen ((fun w : ℂ => pt w) '' (localCoord A.f '' ball p ρ₁)) :=
    OnePoint.isOpenMap_coe _ hWo
  have htU : pt (a.η t) ∈ (fun w : ℂ => pt w) '' (localCoord A.f '' ball p ρ₁) := by
    rw [htip,← hgpt p hp]
    exact ⟨_,⟨p,mem_ball_self hρ₁,rfl⟩,rfl⟩
  have hct : ContinuousAt (fun u : ℝ≥0 => pt (a.η u)) t :=
    (OnePoint.continuous_coe.comp hηc).continuousAt
  obtain ⟨l,l',⟨hlt,htl'⟩,hsubU⟩ := mem_nhds_iff_exists_Ioo_subset' ⟨0,ht0⟩ ⟨t+1,lt_add_one t⟩
    |>.1 (hct.preimage_mem_nhds (hU.mem_nhds htU))
  obtain ⟨t₁,hlt₁,ht₁t⟩ := exists_between hlt
  have hobs (u : ℝ≥0) (hu : u ∈ Icc t₁ t) : ∃ p' ∈ O ∩ points C.inside, pt (a.η u) = A.f (pt p') := by
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hsubU ⟨hlt₁.trans_le hu.1,hu.2.trans_lt htl'⟩
    exact ⟨w,hρ₁O hw,by rw [← hgpt w (hball hw)]; exact he.symm⟩
  let Kt := (fun u : ℝ≥0 => pt (a.η u)) '' Icc 0 t₁
  have hKt : IsCompact Kt := isCompact_Icc.image (OnePoint.continuous_coe.comp hηc)
  have hpKt : A.f (pt p) ∉ Kt := by
    rintro ⟨u,hu,he⟩
    rw [← htip] at he
    have hul : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hu.2.trans ht₁t.le) htL
    have := hs.1 hul htL (OnePoint.coe_injective he)
    rw [this] at hu
    exact absurd hu.2 (not_le.2 ht₁t)
  have hgp : ContinuousAt (fun w : ℂ => A.f (pt w)) p := hgc.continuousAt (C.inside.isOpen.mem_nhds hp)
  obtain ⟨ρ₂,hρ₂,hρ₂K⟩ := Metric.mem_nhds_iff.1 (hgp.preimage_mem_nhds (hKt.isClosed.isOpen_compl.mem_nhds hpKt))
  set m := min ρ₁ ρ₂ with hm
  have hm0 : 0 < m := lt_min hρ₁ hρ₂
  obtain ⟨r,hr0,hrm⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < m/3)
  obtain ⟨c₁,c₂,hc⟩ := WangWu.exists_ratPt_dist_lt p (by exact_mod_cast hr0 : (0 : ℝ) < (r : ℝ))
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hcb : closedBall (WangWu.ratPt c₁ c₂) (r : ℝ) ⊆ ball p m := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    have := dist_triangle w (WangWu.ratPt c₁ c₂) p
    linarith
  have hcb1 : closedBall (WangWu.ratPt c₁ c₂) (r : ℝ) ⊆ ball p ρ₁ :=
    hcb.trans (ball_subset_ball (min_le_left _ _))
  have hcb2 : closedBall (WangWu.ratPt c₁ c₂) (r : ℝ) ⊆ ball p ρ₂ :=
    hcb.trans (ball_subset_ball (min_le_right _ _))
  have hpb : p ∈ closedBall (WangWu.ratPt c₁ c₂) (r : ℝ) := by
    rw [Metric.mem_closedBall,dist_comm]
    exact hc.le
  let K := A.f '' (pt '' closedBall (WangWu.ratPt c₁ c₂) (r : ℝ))
  have hKe : K = (fun w : ℂ => A.f (pt w)) '' closedBall (WangWu.ratPt c₁ c₂) (r : ℝ) := image_image _ _ _
  have hKc : IsClosed K := by
    rw [hKe]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (hgc.mono (hcb1.trans hball))).isClosed
  have hmem : pt (a.η t) ∈ K := ⟨pt p,⟨p,hpb,rfl⟩,htip.symm⟩
  obtain ⟨hTt,hTL,hTK,hTseg⟩ := N15_4.target_stop_of_live_hit hg hW h0 hs hKc htL le_rfl hmem
  obtain ⟨_,⟨p₀,hp₀,rfl⟩,he₀⟩ := hTK
  set T := aliveHitN (closedHit K) t a with hTdef
  have hT1 : t₁ < T := by
    by_contra hn
    push_neg at hn
    have hin : pt (a.η T) ∈ Kt := ⟨T,⟨bot_le,hn⟩,rfl⟩
    rw [← he₀] at hin
    exact hρ₂K (hcb2 hp₀) hin
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := lt_of_le_of_lt t₁.coe_nonneg (NNReal.coe_lt_coe.2 hT1)
    exact_mod_cast this
  refine ⟨(c₁,c₂),r,by exact_mod_cast hr0,hpb,fun w hw => hρ₁O (hcb1 hw),T,hTt,hT0,hTL,hTseg,⟨p₀,hp₀,he₀.symm⟩,?_⟩
  intro u hu
  exact hobs u ⟨hT1.le.trans hu.1,hu.2⟩

end IGBlueprint.Lib.N6_4
