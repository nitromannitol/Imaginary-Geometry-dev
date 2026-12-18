import IGBlueprint.Lib.N4_6Flare
import IGBlueprint.Lib.N4_5B

/-! Smooth flared caps are homeomorphic images of semicircular receiving
caps. Their base intervals are genuine flat intervals, with an independently
adjustable height and horizontal width above the bank. -/

set_option autoImplicit false
noncomputable section

open Set Topology Complex Metric

namespace IGBlueprint.Lib.N4_6FlaredCap

open IGBlueprint IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N6_3Nest

/-- The smooth upper edge of the flared cap. -/
def flaredArcF (c m h ρ : ℝ) : ℝ → ℂ := flare c m h ∘ arcF ρ

theorem contDiff_flaredArcF (c m h ρ : ℝ) : ContDiff ℝ ⊤ (flaredArcF c m h ρ) :=
  (contDiff_flare c m h).comp (contDiff_arcF ρ)

def flaredRaw (c m h ρ : ℝ) : RawCurve :=
  ⟨fun u => pt (flaredArcF c m h ρ u),OnePoint.continuous_coe.comp
    ((contDiff_flaredArcF c m h ρ).continuous.comp continuous_subtype_val)⟩

def flaredArc (c m h ρ : ℝ) : Curve := Curve.ofFun (pt ∘ flaredArcF c m h ρ)

theorem flaredArc_eq (c m h ρ : ℝ) : flaredArc c m h ρ = Curve.ofRaw (flaredRaw c m h ρ) :=
  N17_2Chart.ofFun_eq fun _ => rfl

theorem flaredRaw_inj {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hρ : 0 < ρ) :
    Function.Injective (flaredRaw c m h ρ) := by
  intro a b he
  apply Subtype.ext
  apply injOn_arcF hρ a.2 b.2
  apply (flareHomeo c m h hm hh).injective
  rw [flareHomeo_eq (arcF_im_nonneg hρ.le a.2),flareHomeo_eq (arcF_im_nonneg hρ.le b.2)]
  exact OnePoint.coe_injective he

theorem flaredArc_start (c m h ρ : ℝ) : (flaredArc c m h ρ).start = realPt (c-ρ) := by
  rw [flaredArc_eq,N4_3Rep.start_ofRaw]
  change pt (flare c m h (arcF ρ 0)) = realPt (c-ρ)
  rw [arcF_zero,← ofReal_neg,flare_real,sub_eq_add_neg]
  rfl

theorem flaredArc_finish (c m h ρ : ℝ) : (flaredArc c m h ρ).finish = realPt (c+ρ) := by
  rw [flaredArc_eq,N4_3Rep.finish_ofRaw]
  change pt (flare c m h (arcF ρ 1)) = realPt (c+ρ)
  rw [arcF_one,flare_real]
  rfl

theorem flaredArc_deriv_im (c m h ρ s : ℝ) (hs : s ∈ unitInterval) :
    (derivWithin (flaredArcF c m h ρ) unitInterval s).im = h*(derivWithin (arcF ρ) unitInterval s).im := by
  have h1 := ((contDiff_flaredArcF c m h ρ).differentiable (by simp) s).hasDerivAt
  have h2 := hasDerivAt_arcF ρ s
  have h1' : HasDerivAt (fun s => (flaredArcF c m h ρ s).im) (deriv (flaredArcF c m h ρ) s).im s :=
    by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one,imCLM_apply,Function.comp_def] using (imCLM.hasFDerivAt.comp s h1.hasFDerivAt).hasDerivAt
  have h2' : HasDerivAt (fun s => (arcF ρ s).im) (arcF ρ s * (-(Real.pi : ℂ) * I)).im s :=
    by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one,imCLM_apply,Function.comp_def] using (imCLM.hasFDerivAt.comp s h2.hasFDerivAt).hasDerivAt
  have he : (fun s => (flaredArcF c m h ρ s).im) = fun s => h*(arcF ρ s).im := funext fun s => flare_im c m h _
  rw [he] at h1'
  have he' := h1'.unique (h2'.const_mul h)
  rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),derivWithin_arcF ρ hs]
  exact he'

theorem flaredArc_psc {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hρ : 0 < ρ) :
    PieceSmoothCrosscut (flaredArc c m h ρ) := by
  have hi := flaredRaw_inj (c := c) hm hh hρ
  refine ⟨⟨?_,?_,?_,?_⟩,flaredArcF c m h ρ,(contDiff_flaredArcF c m h ρ).continuous.continuousOn,
    ?_,rfl,⟨1,fun i => (i : ℝ),Nat.strictMono_cast,Nat.cast_zero,Nat.cast_one,
      fun _ _ => ((contDiff_flaredArcF c m h ρ).of_le le_top).contDiffOn⟩,?_,?_⟩
  · rw [flaredArc_eq]; exact N4_5B.simple_ofRaw hi
  · rw [flaredArc_eq,N4_5B.openTrace_ofRaw hi]
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨flaredArcF c m h ρ u,?_,rfl⟩
    change 0 < (flare c m h (arcF ρ u)).im
    rw [flare_im]
    exact mul_pos hh (arcF_im_pos hρ hu)
  · rw [flaredArc_start]; exact N17_2Far.pt_real_mem _
  · rw [flaredArc_finish]; exact N17_2Far.pt_real_mem _
  · intro z hz w hw he
    exact congrArg Subtype.val (hi (show flaredRaw c m h ρ ⟨z,hz⟩ = flaredRaw c m h ρ ⟨w,hw⟩ from congrArg pt he))
  · rw [flaredArc_deriv_im c m h ρ 0 ⟨le_rfl,zero_le_one⟩,derivWithin_arcF ρ ⟨le_rfl,zero_le_one⟩,arcF_zero]
    simp [hh.ne',hρ.ne',Real.pi_ne_zero]
  · rw [flaredArc_deriv_im c m h ρ 1 ⟨zero_le_one,le_rfl⟩,derivWithin_arcF ρ ⟨zero_le_one,le_rfl⟩,arcF_one]
    simp [hh.ne',hρ.ne',Real.pi_ne_zero]

/-- The flared cap interior is a genuine open set, the image of the ordinary
half-disk by the plane homeomorphism. -/
def flaredWindow (c m h ρ : ℝ) (hm : 0 ≤ m) (hh : 0 < h) : Window :=
  ⟨flareHomeo c m h hm hh '' halfDisk ρ,(flareHomeo c m h hm hh).isOpenMap _ (N26_2.isOpen_halfDisk ρ)⟩

def flaredCap (c m h ρ : ℝ) (hm : 0 ≤ m) (hh : 0 < h) : Cap :=
  ⟨c-ρ,c+ρ,flaredArc c m h ρ,flaredWindow c m h ρ hm hh⟩

theorem flaredWindow_sphere (c m h ρ : ℝ) (hm : 0 ≤ m) (hh : 0 < h) :
    onSphere (flaredWindow c m h ρ hm hh) = (flareHomeo c m h hm hh).onePointCongr '' onSphere (hCap ρ) := by
  rw [onSphere_hCap]
  change pt '' (flareHomeo c m h hm hh '' halfDisk ρ) = _
  rw [image_image,image_image]
  rfl

theorem flaredArc_trace {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hρ : 0 < ρ) :
    (flaredArc c m h ρ).trace = (flareHomeo c m h hm hh).onePointCongr '' (arc ρ).trace := by
  rw [flaredArc_eq,N15_3G1Cut.trace_ofRaw,arc_trace]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨arcRaw ρ u,⟨u,rfl⟩,?_⟩
    change pt (flareHomeo c m h hm hh (arcF ρ u)) = pt (flare c m h (arcF ρ u))
    rw [flareHomeo_eq (arcF_im_nonneg hρ.le u.2)]
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    refine ⟨u,?_⟩
    change pt (flare c m h (arcF ρ u)) = pt (flareHomeo c m h hm hh (arcF ρ u))
    rw [flareHomeo_eq (arcF_im_nonneg hρ.le u.2)]

theorem flaredBase_image {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0 < h) :
    (flareHomeo c m h hm hh).onePointCongr '' (realPt '' Icc (-ρ) ρ) = realPt '' Icc (c-ρ) (c+ρ) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨c+x,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    change pt ((c+x : ℝ) : ℂ) = pt (flareHomeo c m h hm hh (x : ℂ))
    rw [flareHomeo_eq (by simp),flare_real]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨realPt (x-c),⟨x-c,⟨by linarith [hx.1],by linarith [hx.2]⟩,rfl⟩,?_⟩
    change pt (flareHomeo c m h hm hh (x-c : ℝ)) = realPt x
    rw [flareHomeo_eq (by simp),flare_real,show c+(x-c) = x by ring]
    rfl

theorem flaredCap_valid {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0 < h) (hleft : c-ρ < 0) (hright : 0 < c+ρ) :
    (flaredCap c m h ρ hm hh).valid := by
  have hρ : 0 < ρ := by linarith
  let F := (flareHomeo c m h hm hh).onePointCongr
  have hH : F '' half = half := by
    change F '' (pt '' H) = pt '' H
    calc
      F '' (pt '' H) = pt '' (flareHomeo c m h hm hh '' H) := by
        rw [image_image,image_image]
        rfl
      _ = pt '' H := by rw [flareHomeo_H]
  have hI := flaredWindow_sphere c m h ρ hm hh
  have hE := flaredArc_trace hm hh hρ (c := c)
  refine ⟨hleft,hright,flaredArc_psc hm hh hρ,flaredArc_start c m h ρ,flaredArc_finish c m h ρ,?_,?_,?_⟩
  · change IsComp (half \ (flaredArc c m h ρ).trace) (onSphere (flaredWindow c m h ρ hm hh))
    rw [hI,hE,← hH,← Set.image_sdiff F.injective]
    obtain ⟨z,hz,he⟩ := isComp_semi (ρ := ρ) hρ
    exact ⟨F z,⟨z,hz,rfl⟩,by rw [he,F.image_connectedComponentIn hz]⟩
  · change frontier (onSphere (flaredWindow c m h ρ hm hh)) = (flaredArc c m h ρ).trace ∪ realPt '' Icc (c-ρ) (c+ρ)
    rw [hI,← F.image_frontier,onSphere_hCap,frontier_semi hρ,image_union,← hE]
    rw [flaredBase_image hm hh]
  · change pole ∉ closure (onSphere (flaredWindow c m h ρ hm hh))
    rw [hI,← F.image_closure]
    rintro ⟨z,hz,he⟩
    have he' : z = pole := F.injective (he.trans (show F pole = pole from rfl).symm)
    exact pole_not_mem_closure hρ (he' ▸ hz)

end IGBlueprint.Lib.N4_6FlaredCap
