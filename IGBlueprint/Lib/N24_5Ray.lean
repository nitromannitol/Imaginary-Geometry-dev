import IGBlueprint.S23
import IGBlueprint.LogDriving
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Rev
import QuantumZipper.Proofs.Complex.TopoEilenberg
import QuantumZipper.Proofs.Complex.TopoDegree
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
Copy of `Lib/N74_1Ray` (node 74.1) with an import closure that avoids `S73Changes`
(and so its global `curveTopology`), for the files of node 24.5.


# Node 74.1: the ray behind `e.path`

For a generated ray `e` with `η → ∞` and `e.path` simple:

* `path_eq_ofRaw`: `e.path` is the class of the raw curve `u ↦ pathFun e u`;
* `eq_on_of_eq`: a raw representative of a simple curve is constant between two equal values;
* `eta_ne_zero`, `injective_eta`: `η` never returns to `0` and is injective;
* `zero_mem_closure_domain`: `pt 0` is on the boundary of `e.domain u`, so the seed access exists.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N24_5Ray

open IGBlueprint

/-! ### Simple curves -/

theorem injective_rep {c : Curve} (hc : c.Simple) : Function.Injective c.rep := by
  intro a b h
  refine Subtype.ext (hc a.2 b.2 ?_)
  rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
  exact h

/-- A raw representative of a simple curve is constant between two times with the same value. -/
theorem eq_on_of_eq {c : Curve} (hc : c.Simple) {p : RawCurve} (hp : Curve.ofRaw p = c)
    {a b : unitInterval} (h : p a = p b) {x : unitInterval} (hax : a ≤ x) (hxb : x ≤ b) :
    p x = p a := by
  have hm : matchCost p c.rep = 0 := by
    rw [IGBlueprint.Lib.matchCost_comm, ← hp]
    exact N17_2Rev.matchCost_rep_ofRaw p
  obtain ⟨sa, hpa, hta, -⟩ := CurveRepMeasurable.exists_match_point hm a
  obtain ⟨sb, hpb, htb, -⟩ := CurveRepMeasurable.exists_match_point hm b
  have hs : sa = sb := injective_rep hc (by rw [← hpa, ← hpb, h])
  have hcab : Curve.clock p a = Curve.clock p b := by
    rw [CurveRepMeasurable.clock_eq_of_tv hta, CurveRepMeasurable.clock_eq_of_tv htb, hs]
  have h1 := N4_3Rep.clock_mono p hax
  have h2 := N4_3Rep.clock_mono p hxb
  exact (N4_3Rep.eq_of_clock_eq p hax (le_antisymm h1 (hcab ▸ h2))).symm

/-! ### The logistic clock -/

/-- The time of `[0,1]` at which `e.path` passes `η u`. -/
def sig (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

theorem sig_pos (u : ℝ) : 0 < sig u := by unfold sig; positivity

theorem one_sub_sig (u : ℝ) : 1 - sig u = 1 / (1 + Real.exp u) := by
  unfold sig
  field_simp
  ring

theorem sig_lt_one (u : ℝ) : sig u < 1 := by
  have h := one_sub_sig u
  have : 0 < 1 / (1 + Real.exp u) := by positivity
  linarith

theorem log_sig (u : ℝ) : Real.log (sig u / (1 - sig u)) = u := by
  rw [one_sub_sig]
  unfold sig
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity), div_one, Real.log_exp]

theorem sig_strictMono : StrictMono sig := by
  intro u v huv
  unfold sig
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_lt_exp.2 huv
  nlinarith

theorem sig_mem (u : ℝ) : sig u ∈ unitInterval := ⟨(sig_pos u).le, (sig_lt_one u).le⟩

/-! ### The path function -/

/-- The function whose class is `e.path`. -/
def pathFun (e : PlaneRay) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else if t < 1 then pt (e.η (Real.log (t/(1-t)))) else pole

theorem path_eq (e : PlaneRay) : e.path = Curve.ofFun (pathFun e) := rfl

theorem pathFun_sig (e : PlaneRay) (u : ℝ) : pathFun e (sig u) = pt (e.η u) := by
  unfold pathFun
  simp only [not_le.2 (sig_pos u), sig_lt_one u, ↓reduceIte, log_sig]

theorem pathFun_zero (e : PlaneRay) : pathFun e 0 = pt 0 := by
  unfold pathFun
  simp only [le_refl, ↓reduceIte]

theorem continuous_eta {e : PlaneRay} (hg : e.generated) : Continuous e.η := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((hg (x+1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem tendsto_pt_cobounded : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  exact h

theorem continuousAt_pathFun_of_mem {e : PlaneRay} (hg : e.generated) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : ContinuousAt (pathFun e) t := by
  have heq : (fun s => pt (e.η (Real.log (s/(1-s))))) =ᶠ[𝓝 t] pathFun e := by
    filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1] with s hs0 hs1
    unfold pathFun
    simp only [not_le.2 hs0, hs1, ↓reduceIte]
  refine ContinuousAt.congr ?_ heq
  have hq : ContinuousAt (fun s : ℝ => s/(1-s)) t :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
  have hl : ContinuousAt (fun s : ℝ => Real.log (s/(1-s))) t :=
    hq.log (div_pos h0 (by linarith)).ne'
  exact OnePoint.continuous_coe.continuousAt.comp ((continuous_eta hg).continuousAt.comp hl)

theorem log_div_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.log (s/(1-s)) = Real.log s + -Real.log (1-s) := by
  rw [Real.log_div h0.ne' (by linarith)]
  ring

theorem continuousAt_pathFun_zero {e : PlaneRay} (hg : e.generated) :
    ContinuousAt (pathFun e) 0 := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · refine (continuousWithinAt_const (b := pt 0)).congr (fun s hs => ?_) (pathFun_zero e)
    unfold pathFun
    simp only [show s ≤ 0 from hs, ↓reduceIte]
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    show Tendsto (pathFun e) (𝓝[>] 0) (𝓝 (pathFun e 0))
    rw [pathFun_zero]
    have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[>] 0) atBot := by
      have h2 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[>] 0) (𝓝 (-Real.log (1-0))) :=
        ((((continuous_const.sub continuous_id).continuousAt (x := (0 : ℝ))).tendsto).log
          (by norm_num)).neg.mono_left nhdsWithin_le_nhds
      have h3 := Real.tendsto_log_nhdsGT_zero.atBot_add h2
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        with s hs hs1
      exact (log_div_eq hs hs1.2).symm
    have hη := (hg 0).1
    have h4 : Tendsto (fun s : ℝ => pt (e.η (Real.log (s/(1-s))))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto 0).comp (hη.comp hlog)
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with s hs hs1
    unfold pathFun
    simp only [not_le.2 (show (0 : ℝ) < s from hs), hs1.2, ↓reduceIte]

theorem continuousAt_pathFun_one {e : PlaneRay}
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : ContinuousAt (pathFun e) 1 := by
  have hone : pathFun e 1 = pole := by
    unfold pathFun
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · rw [← continuousWithinAt_Iio_iff_Iic]
    show Tendsto (pathFun e) (𝓝[<] 1) (𝓝 (pathFun e 1))
    rw [hone]
    have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun s : ℝ => Real.log s) (𝓝[<] 1) (𝓝 (Real.log 1)) :=
        ((Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
            (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_pos.2 (show s < 1 from hs)
      have h3 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[<] 1) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
      refine (h1.add_atTop h3).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact (log_div_eq hs.1 hs.2).symm
    have h4 : Tendsto (fun s : ℝ => pt (e.η (Real.log (s/(1-s))))) (𝓝[<] 1) (𝓝 pole) :=
      tendsto_pt_cobounded.comp (ht.comp hlog)
    refine h4.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    unfold pathFun
    simp only [not_le.2 hs.1, hs.2, ↓reduceIte]
  · refine (continuousWithinAt_const (b := pole)).congr (fun s hs => ?_) hone
    unfold pathFun
    simp only [show ¬ (s ≤ 0) by linarith [show (1 : ℝ) ≤ s from hs], not_lt.2 (show (1 : ℝ) ≤ s from hs), ↓reduceIte]

theorem continuous_pathFun {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : Continuous (pathFun e) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h | rfl | h
  · have heq : (fun _ => pt 0) =ᶠ[𝓝 t] pathFun e := by
      filter_upwards [gt_mem_nhds h] with s hs
      unfold pathFun
      simp only [hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq
  · exact continuousAt_pathFun_zero hg
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · exact continuousAt_pathFun_of_mem hg h h1
  · exact continuousAt_pathFun_one ht
  · have heq : (fun _ => pole) =ᶠ[𝓝 t] pathFun e := by
      filter_upwards [lt_mem_nhds h1] with s hs
      unfold pathFun
      simp only [show ¬ (s ≤ 0) by linarith, not_lt.2 hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq

/-- The raw curve of a transient generated ray. -/
def rawPath {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    RawCurve :=
  ⟨fun u => pathFun e u, (continuous_pathFun hg ht).comp continuous_subtype_val⟩

theorem path_eq_ofRaw {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : e.path = Curve.ofRaw (rawPath hg ht) :=
  N17_2Chart.ofFun_eq fun _ => rfl

/-! ### Equal values of `η` -/

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
include hg ht

/-- Between two equal values of `η`, a simple transient ray is constant. -/
theorem eta_eq_of_eq (hs : e.path.Simple) {a b x : ℝ} (hab : e.η a = e.η b) (hax : a ≤ x)
    (hxb : x ≤ b) : e.η x = e.η a := by
  have hp : Curve.ofRaw (rawPath hg ht) = e.path := (path_eq_ofRaw hg ht).symm
  have h := eq_on_of_eq hs hp (a := ⟨sig a, sig_mem a⟩) (b := ⟨sig b, sig_mem b⟩)
    (x := ⟨sig x, sig_mem x⟩)
    (by show pathFun e (sig a) = pathFun e (sig b); rw [pathFun_sig, pathFun_sig, hab])
    (show sig a ≤ sig x from sig_strictMono.monotone hax)
    (show sig x ≤ sig b from sig_strictMono.monotone hxb)
  have h' : pathFun e (sig x) = pathFun e (sig a) := h
  rw [pathFun_sig, pathFun_sig] at h'
  exact OnePoint.coe_injective h'

/-- A simple transient ray that returns to `0` was at `0` all along. -/
theorem eta_eq_zero_of (hs : e.path.Simple) {u x : ℝ} (hu : e.η u = 0) (hxu : x ≤ u) :
    e.η x = 0 := by
  have hp : Curve.ofRaw (rawPath hg ht) = e.path := (path_eq_ofRaw hg ht).symm
  have h := eq_on_of_eq hs hp (a := 0) (b := ⟨sig u, sig_mem u⟩) (x := ⟨sig x, sig_mem x⟩)
    (by
      show pathFun e 0 = pathFun e (sig u)
      rw [pathFun_zero, pathFun_sig, hu])
    (show (0 : ℝ) ≤ sig x from (sig_pos x).le)
    (show sig x ≤ sig u from sig_strictMono.monotone hxu)
  have h' : pathFun e (sig x) = pathFun e 0 := h
  rw [pathFun_zero, pathFun_sig] at h'
  exact OnePoint.coe_injective h'

end Ray

/-! ### Uniformizations of the trace complement -/

theorem atTip_of_generated {e : PlaneRay} (hg : e.generated) (u : ℝ) : e.atTip u :=
  ((hg u).2.2.2 u le_rfl).2.1

theorem zero_mem_trace (e : PlaneRay) (u : ℝ) : (0 : ℂ) ∈ e.trace u := mem_insert 0 _

theorem pt_zero_notMem_unboundedComp {K : Set ℂ} (hK : (0 : ℂ) ∈ K) :
    pt 0 ∉ unboundedComp K := fun h =>
  (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt hK)

/-- A generated ray is not at `0` for all times up to `u`. -/
theorem not_forall_eta_eq_zero {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    ¬ ∀ s ≤ u, e.η s = 0 := by
  intro h
  have htr : e.trace u = {0} := by
    ext z
    simp only [PlaneRay.trace, mem_insert_iff, mem_image, mem_Iic, mem_singleton_iff]
    constructor
    · rintro (hz | ⟨s, hs, rfl⟩)
      · exact hz
      · exact h s hs
    · exact Or.inl
  have hf : Extended (e.inv u) disc (e.domain u) := (atTip_of_generated hg u).1.1
  have hU : IsComp (pt '' {0})ᶜ (e.domain u) :=
    ⟨pole, fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0, by
      rw [PlaneRay.domain, unboundedComp, htr]⟩
  have hcl : IsClosed (pt '' ({0} : Set ℂ)) := by
    rw [image_singleton]
    exact isClosed_singleton
  have hm := ArcNonconstancy.mapsTo_of_isComp hcl hU hf
  refine ArcNonconstancy.not_const_on_arc hf zero_lt_one (pt 0) fun t _ => ?_
  obtain ⟨z, hz, hzt⟩ := hm (SectorSeparation.cpt_mem_unitCircle t)
  rw [← hzt, mem_singleton_iff.1 hz]

/-- `value ∘ invert` is the reciprocal of `value`. -/
theorem value_invert (y : Sph) : value (invert y) = (value y)⁻¹ := by
  induction y using OnePoint.rec with
  | infty => show value (pt 0) = (0 : ℂ)⁻¹; rw [inv_zero]; rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      show value (if (0 : ℂ) = 0 then pole else pt 0⁻¹) = (0 : ℂ)⁻¹
      simp only [↓reduceIte, inv_zero]
      rfl
    · show value (if z = 0 then pole else pt z⁻¹) = z⁻¹
      simp only [hz, ↓reduceIte]
      rfl

theorem value_injOn : InjOn value {pt 0}ᶜ := by
  intro x hx y hy hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have : (0 : ℂ) = w := hxy
      subst this
      exact absurd rfl hy
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      have : z = (0 : ℂ) := hxy
      subst this
      exact absurd rfl hx
    | coe w =>
      have : z = w := hxy
      rw [this]

/-- The reciprocal chart of a uniformization `f` of `U ∌ pt 0` with `f (pt 0) = pole`. -/
def recip (f : SphereMap) : ℂ → ℂ := localCoord (invert ∘ f)

theorem recip_apply (f : SphereMap) (z : ℂ) : recip f z = (value (f (pt z)))⁻¹ :=
  value_invert _

section Recip

variable {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K)
include hf hK

omit hK in
theorem mem_of_mem_D {z : ℂ} (hz : z ∈ D) : f (pt z) ∈ unboundedComp K :=
  hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)

omit hK in
theorem recip_zero : recip f 0 = 0 := by
  rw [recip_apply, hf.2.1]
  show (0 : ℂ)⁻¹ = 0
  exact inv_zero

theorem differentiableOn_recip : DifferentiableOn ℂ (recip f) D := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hp : f (pt z) = pole
  · have hz0 : z = 0 := by
      have := hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz)
        (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans hf.2.1.symm)
      exact OnePoint.coe_injective this
    subst hz0
    refine differentiableAt_of_deriv_ne_zero ?_
    have h := hf.2.2
    rw [show localCoord (invert ∘ f) = recip f from rfl] at h
    rw [h]
    exact_mod_cast (Real.exp_pos _).ne'
  · have hd : DifferentiableAt ℂ (localCoord f) z := hf.1.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
    have hne : localCoord f z ≠ 0 := by
      intro h0
      apply pt_zero_notMem_unboundedComp hK
      have hmem := mem_of_mem_D hf hz
      induction hy : f (pt z) using OnePoint.rec with
      | infty => exact absurd hy hp
      | coe w =>
        have : w = 0 := by
          have : localCoord f z = w := by
            show value (f (pt z)) = w
            rw [hy]
            rfl
          rw [← this, h0]
        rw [hy, this] at hmem
        exact hmem
    have heq : recip f = fun w => (localCoord f w)⁻¹ := funext fun w => recip_apply f w
    rw [heq]
    exact hd.inv hne

theorem injOn_recip : InjOn (recip f) D := by
  intro z hz w hw h
  rw [recip_apply, recip_apply, inv_inj] at h
  have hmz := mem_of_mem_D hf hz
  have hmw := mem_of_mem_D hf hw
  have h0 : ∀ {y}, y ∈ unboundedComp K → y ∈ ({pt 0}ᶜ : Set Sph) := fun hy hy0 =>
    pt_zero_notMem_unboundedComp hK (mem_singleton_iff.1 hy0 ▸ hy)
  have := value_injOn (h0 hmz) (h0 hmw) h
  exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz)
    (mem_image_of_mem pt hw) this)

end Recip

/-- Two uniformizations of the same trace complement: the capacity of the first is at most the
capacity of the second (Schwarz's lemma for the transition map). -/
theorem exp_le_of_reciprocalDisk {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {s t : ℝ} {f₁ f₂ : SphereMap}
    (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K t f₂) : Real.exp (-s) ≤ Real.exp (-t) := by
  have hD : IsOpen D := isOpen_ball
  have hd₂ := differentiableOn_recip h₂ hK
  have hi₂ := injOn_recip h₂ hK
  set E := QuantumZipper.CA.univalentOPH hD hd₂ hi₂ with hE
  have himg : ∀ z ∈ D, recip f₁ z ∈ recip f₂ '' D := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := h₂.1.1.2.2.1.surjOn (mem_of_mem_D h₁ hz)
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, by rw [recip_apply, recip_apply, hyz]⟩
  set φ : ℂ → ℂ := fun z => E.symm (recip f₁ z) with hφ
  have hφD : MapsTo φ D D := fun z hz => by
    have : recip f₁ z ∈ E.target := himg z hz
    exact E.map_target this
  have hφd : DifferentiableOn ℂ φ D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hd₂ hi₂).comp
      (differentiableOn_recip h₁ hK) himg
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hφ0 : φ 0 = 0 := by
    show E.symm (recip f₁ 0) = 0
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hD hd₂ hi₂ h0D
    rw [recip_zero h₂] at h
    rw [recip_zero h₁]
    exact h
  have hcomp : ∀ z ∈ D, recip f₂ (φ z) = recip f₁ z := fun z hz =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hD hd₂ hi₂ (himg z hz)
  have hsch : ‖deriv φ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hφd (fun z hz => ?_) one_pos
    rw [hφ0]
    exact ball_subset_closedBall (hφD hz)
  have hev : recip f₁ =ᶠ[𝓝 0] recip f₂ ∘ φ := by
    filter_upwards [hD.mem_nhds h0D] with z hz
    exact (hcomp z hz).symm
  have hdφ : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hD.mem_nhds h0D)
  have hd2 : DifferentiableAt ℂ (recip f₂) (φ 0) := by
    rw [hφ0]
    exact hd₂.differentiableAt (hD.mem_nhds h0D)
  have hchain : deriv (recip f₁) 0 = deriv (recip f₂) 0 * deriv φ 0 := by
    rw [hev.deriv_eq, deriv_comp 0 hd2 hdφ, hφ0]
  have e₁ : deriv (recip f₁) 0 = (Real.exp (-s) : ℂ) := h₁.2.2
  have e₂ : deriv (recip f₂) 0 = (Real.exp (-t) : ℂ) := h₂.2.2
  rw [e₁, e₂] at hchain
  have hn := congrArg norm hchain
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hn
  rw [hn]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsch

/-- A generated ray is not constant on a nondegenerate interval. -/
theorem not_const_eta {e : PlaneRay} (hg : e.generated) {a b : ℝ} (hab : a < b) :
    ¬ ∀ x ∈ Icc a b, e.η x = e.η a := by
  intro hc
  have htr : e.trace b = e.trace a := by
    simp only [PlaneRay.trace]
    congr 1
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt x a with hxa | hxa
      · exact ⟨x, hxa, rfl⟩
      · exact ⟨a, mem_Iic.2 le_rfl, (hc x ⟨hxa.le, hx⟩).symm⟩
    · exact image_mono (Iic_subset_Iic.2 hab.le)
  have h₁ : reciprocalDisk (e.trace a) a (e.inv a) := (atTip_of_generated hg a).1
  have h₂ : reciprocalDisk (e.trace a) b (e.inv b) := htr ▸ (atTip_of_generated hg b).1
  have := exp_le_of_reciprocalDisk (zero_mem_trace e a) h₁ h₂
  rw [Real.exp_le_exp] at this
  linarith

section Ray2

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- **`η` never returns to `0`.** -/
theorem eta_ne_zero (u : ℝ) : e.η u ≠ 0 := fun hu =>
  not_forall_eta_eq_zero hg u fun _ hxu => eta_eq_zero_of hg ht hs hu hxu

/-- **`η` is injective.** -/
theorem injective_eta : Function.Injective e.η := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_const_eta hg h fun x hx => eta_eq_of_eq hg ht hs hab hx.1 hx.2
  · exact not_const_eta hg h fun x hx => eta_eq_of_eq hg ht hs hab.symm hx.1 hx.2

end Ray2

/-! ### Arcs in the plane -/

/-- **An arc does not separate the plane** (QuantumZipper's Eilenberg criterion). -/
theorem mem_cc_of_arc {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (hinj : InjOn g (Icc 0 1))
    {a b : ℂ} (ha : a ∉ g '' Icc 0 1) (hb : b ∉ g '' Icc 0 1) :
    b ∈ connectedComponentIn (g '' Icc 0 1)ᶜ a := by
  refine QuantumZipper.CA.Topo.not_separates_of_hasLogOn (isCompact_Icc.image_of_continuousOn hg)
    ha hb (QuantumZipper.CA.Topo.hasLogOn_of_arc hg hinj ?_ ?_)
  · refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
    intro z hz h
    exact hb (sub_eq_zero.1 h ▸ hz)
  · intro z hz
    exact div_ne_zero (fun h => ha (sub_eq_zero.1 h ▸ hz)) (fun h => hb (sub_eq_zero.1 h ▸ hz))

/-- An arc contains no disc around one of its interior points. -/
theorem not_ball_subset_arc {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hinj : InjOn g (Icc 0 1)) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {r : ℝ} (hr : 0 < r) :
    ¬ ball (g τ) r ⊆ g '' Icc 0 1 := by
  intro hB
  set q := g τ with hq
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  obtain ⟨δ', hδ', hδ'g⟩ := Metric.continuousWithinAt_iff.1 (hg τ hτ) r hr
  set δ := min (δ'/2) (min (τ/2) ((1-τ)/2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ δ'/2 := min_le_left _ _
  have hδ2 : δ ≤ τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (1-τ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ t ∈ Icc (τ - δ) (τ + δ), t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnear : ∀ t ∈ Icc (τ - δ) (τ + δ), ‖g t - q‖ < r := by
    intro t ht
    have := hδ'g (hmem t ht) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    rwa [dist_eq_norm] at this
  have ha : τ - δ ∈ Icc (τ - δ) (τ + δ) := ⟨le_rfl, by linarith⟩
  have hb : τ + δ ∈ Icc (τ - δ) (τ + δ) := ⟨by linarith, le_rfl⟩
  have hga : g (τ - δ) ≠ q := fun h =>
    absurd (hinj (hmem _ ha) hτ h) (by linarith)
  have hgb : g (τ + δ) ≠ q := fun h =>
    absurd (hinj (hmem _ hb) hτ h) (by linarith)
  set ρ := min ‖g (τ - δ) - q‖ ‖g (τ + δ) - q‖ with hρ
  have hρ0 : 0 < ρ := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hga)) (norm_pos_iff.2 (sub_ne_zero.2 hgb))
  have hρr : ρ < r := (min_le_left _ _).trans_lt (hnear _ ha)
  set F : ℝ → ℝ := fun t => ‖g t - q‖ with hF
  have hFc : ContinuousOn F (Icc (τ - δ) (τ + δ)) :=
    ((hg.mono fun t ht => hmem t ht).sub continuousOn_const).norm
  have hFτ : F τ = 0 := by simp [hF, hq]
  -- a time after `τ` and a time before `τ` on the circle of radius `ρ`
  obtain ⟨t₁, ht₁, hFt₁⟩ : ∃ t₁ ∈ Icc τ (τ + δ), F t₁ = ρ := by
    have := intermediate_value_Icc (show τ ≤ τ + δ by linarith)
      (hFc.mono (Icc_subset_Icc (by linarith) le_rfl))
    exact this ⟨hFτ ▸ hρ0.le, min_le_right _ _⟩
  obtain ⟨t₂, ht₂, hFt₂⟩ : ∃ t₂ ∈ Icc (τ - δ) τ, F t₂ = ρ := by
    have := intermediate_value_Icc' (show τ - δ ≤ τ by linarith)
      (hFc.mono (Icc_subset_Icc le_rfl (by linarith)))
    exact this ⟨hFτ ▸ hρ0.le, min_le_left _ _⟩
  have ht₁τ : t₁ ≠ τ := fun h => by rw [h, hFτ] at hFt₁; linarith
  have ht₂τ : t₂ ≠ τ := fun h => by rw [h, hFτ] at hFt₂; linarith
  set C₁ := g '' Icc 0 τ
  set C₂ := g '' Icc τ 1
  have hC₁ : IsClosed C₁ :=
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc le_rfl h1.le))).isClosed
  have hC₂ : IsClosed C₂ :=
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc h0.le le_rfl))).isClosed
  have hS : IsPreconnected (sphere q ρ) :=
    isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) q ρ
  have hSA : sphere q ρ ⊆ C₁ ∪ C₂ := by
    intro y hy
    have hyB : y ∈ ball q r := by
      rw [mem_sphere] at hy
      rw [mem_ball, hy]
      exact hρr
    obtain ⟨t, ht, rfl⟩ := hB hyB
    rcases le_total t τ with h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hS12 : sphere q ρ ∩ (C₁ ∩ C₂) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hy ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs₂e⟩
    have hs : s₂ = s₁ := hinj ⟨hs₂.1.trans' h0.le, hs₂.2⟩ ⟨hs₁.1, hs₁.2.trans h1.le⟩ hs₂e
    have : s₁ = τ := le_antisymm hs₁.2 (hs ▸ hs₂.1)
    rw [this, mem_sphere, dist_self] at hy
    linarith
  have hg₁ : g t₁ ∈ sphere q ρ := by rw [mem_sphere, dist_eq_norm]; exact hFt₁
  have hg₂ : g t₂ ∈ sphere q ρ := by rw [mem_sphere, dist_eq_norm]; exact hFt₂
  have ht₁m : t₁ ∈ Icc (0 : ℝ) 1 := hmem t₁ ⟨by linarith [ht₁.1], ht₁.2⟩
  have ht₂m : t₂ ∈ Icc (0 : ℝ) 1 := hmem t₂ ⟨ht₂.1, by linarith [ht₂.2]⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hS) C₁ C₂ hC₁ hC₂ hSA hS12 with h | h
  · obtain ⟨s, hs, hse⟩ := h hg₁
    have := hinj ⟨hs.1, hs.2.trans h1.le⟩ ht₁m hse
    have : t₁ ≤ τ := this ▸ hs.2
    exact ht₁τ (le_antisymm this ht₁.1)
  · obtain ⟨s, hs, hse⟩ := h hg₂
    have := hinj ⟨hs.1.trans' h0.le, hs.2⟩ ht₂m hse
    have : τ ≤ t₂ := this ▸ hs.1
    exact ht₂τ (le_antisymm ht₂.2 this)

/-! ### The trace is an arc -/

/-- The trace up to time `u`, parametrized by `[0,1]`. -/
def arcFun (e : PlaneRay) (u : ℝ) (τ : ℝ) : ℂ := if τ ≤ 0 then 0 else e.η (u + Real.log τ)

theorem image_arcFun (e : PlaneRay) (u : ℝ) : arcFun e u '' Icc 0 1 = e.trace u := by
  ext z
  simp only [mem_image, PlaneRay.trace, mem_insert_iff, mem_Iic]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    unfold arcFun
    by_cases h : τ ≤ 0
    · simp only [h, ↓reduceIte, true_or]
    · simp only [h, ↓reduceIte]
      refine Or.inr ⟨u + Real.log τ, ?_, rfl⟩
      have : Real.log τ ≤ 0 := Real.log_nonpos (by linarith [hτ.1]) hτ.2
      linarith
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [arcFun]⟩
    · refine ⟨Real.exp (s - u), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
      · rw [Real.exp_le_one_iff]; linarith
      · unfold arcFun
        simp only [not_le.2 (Real.exp_pos (s - u)), ↓reduceIte, Real.log_exp]
        ring_nf

theorem continuousOn_arcFun {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    ContinuousOn (arcFun e u) (Icc 0 1) := by
  intro τ hτ
  rcases hτ.1.lt_or_eq with h | h
  · refine ContinuousAt.continuousWithinAt ?_
    have heq : (fun σ => e.η (u + Real.log σ)) =ᶠ[𝓝 τ] arcFun e u := by
      filter_upwards [lt_mem_nhds h] with σ hσ
      unfold arcFun
      simp only [not_le.2 hσ, ↓reduceIte]
    refine ContinuousAt.congr ?_ heq
    exact (continuous_eta hg).continuousAt.comp
      (continuousAt_const.add (Real.continuousAt_log h.ne'))
  · subst h
    refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    show Tendsto (arcFun e u) (𝓝[>] 0) (𝓝 (arcFun e u 0))
    have h0 : arcFun e u 0 = 0 := by simp [arcFun]
    rw [h0]
    have hlog : Tendsto (fun σ : ℝ => u + Real.log σ) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ u Real.tendsto_log_nhdsGT_zero
    refine ((hg 0).1.comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    unfold arcFun
    simp only [not_le.2 (show (0 : ℝ) < σ from hσ), ↓reduceIte, Function.comp_apply]

theorem injOn_arcFun {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple) (u : ℝ) :
    InjOn (arcFun e u) (Icc 0 1) := by
  intro a ha b hb hab
  unfold arcFun at hab
  by_cases h₁ : a ≤ 0 <;> by_cases h₂ : b ≤ 0
  · linarith [ha.1, hb.1]
  · simp only [h₁, h₂, ↓reduceIte] at hab
    exact absurd hab.symm (eta_ne_zero hg ht hs _)
  · simp only [h₁, h₂, ↓reduceIte] at hab
    exact absurd hab (eta_ne_zero hg ht hs _)
  · simp only [h₁, h₂, ↓reduceIte] at hab
    have := injective_eta hg ht hs hab
    exact Real.log_injOn_pos (not_le.1 h₁) (not_le.1 h₂) (by linarith)

/-! ### The domain and the seed -/

section Seed

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- The domain at time `u` is the whole complement of the trace. -/
theorem domain_eq (u : ℝ) : e.domain u = (pt '' e.trace u)ᶜ := by
  rw [PlaneRay.domain, unboundedComp, ← image_arcFun e u]
  have hc := continuousOn_arcFun hg u
  have hi := injOn_arcFun hg ht hs u
  set A := arcFun e u '' Icc 0 1 with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨b, hb⟩ : (Aᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hAc.isBounded)
  have hpre : IsPreconnected Aᶜ := by
    have : Aᶜ = connectedComponentIn Aᶜ b := by
      refine Subset.antisymm (fun z hz => mem_cc_of_arc hc hi hb hz) (connectedComponentIn_subset _ _)
    rw [this]
    exact isPreconnected_connectedComponentIn
  have hcompl : (pt '' A)ᶜ = insert pole (pt '' Aᶜ) := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      simp only [mem_compl_iff, mem_insert_iff, mem_image]
      constructor
      · intro h
        exact Or.inr ⟨z, fun hz => h ⟨z, hz, rfl⟩, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩) ⟨v, hv, hvz⟩
        · exact OnePoint.coe_ne_infty z h
        · have : w = v := OnePoint.coe_injective (hwz.trans hvz.symm)
          exact hw (this ▸ hv)
  have hpole : pole ∈ closure (pt '' Aᶜ) := by
    refine mem_closure_of_tendsto tendsto_pt_cobounded ?_
    filter_upwards [show Aᶜ ∈ Bornology.cobounded ℂ from hAc.isBounded] with z hz
    exact mem_image_of_mem pt hz
  have hP : IsPreconnected (pt '' A)ᶜ := by
    rw [hcompl]
    refine (hpre.image pt OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hpole subset_closure)
  exact hP.connectedComponentIn (by rw [hcompl]; exact mem_insert _ _)

/-- **The seed is on the boundary of the domain.** -/
theorem zero_mem_closure_domain (u : ℝ) : pt 0 ∈ closure (e.domain u) := by
  rw [domain_eq hg ht hs u]
  have hc := continuousOn_arcFun hg u
  have hi := injOn_arcFun hg ht hs u
  have h0 : (0 : ℂ) ∈ closure (e.trace u)ᶜ := by
    rw [closure_compl, mem_compl_iff, mem_interior]
    rintro ⟨N, hN, hNo, h0N⟩
    obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hNo 0 h0N
    have hcont := hc 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 hcont (r/2) (by linarith)
    set τ := min (δ/2) (1/2) with hτ
    have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
    have hτ1 : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hgτ : dist (arcFun e u τ) (arcFun e u 0) < r/2 := hδg ⟨hτ0.le, hτ1.le⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
      exact (min_le_left _ _).trans_lt (by linarith))
    have h00 : arcFun e u 0 = 0 := by simp [arcFun]
    rw [h00] at hgτ
    refine not_ball_subset_arc hc hi hτ0 hτ1 (half_pos hr) fun z hz => ?_
    rw [image_arcFun]
    refine hN (hrN ?_)
    rw [mem_ball] at hz ⊢
    calc dist z 0 ≤ dist z (arcFun e u τ) + dist (arcFun e u τ) 0 := dist_triangle _ _ _
      _ < r/2 + r/2 := add_lt_add hz hgτ
      _ = r := by ring
  have := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt h0)
  refine closure_mono ?_ this
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact hz (OnePoint.coe_injective hwz ▸ hw)

end Seed

/-! ### The seed and tip accesses -/

theorem mem_frontier_D {z : ℂ} (hz : ‖z‖ = 1) : z ∈ frontier D := by
  show z ∈ frontier (ball (0 : ℂ) 1)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
  exact hz

/-- A point of `closure U \ U` is the value of an access on the circle. -/
theorem exists_access {f : SphereMap} {U : Region} (hf : Extended f disc U) {p : Sph}
    (hp : p ∈ closure U) (hpU : p ∉ U) : ∃ z : ℂ, z ∈ frontier D ∧ f (pt z) = p := by
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : IsClosed (f '' closure disc) := (hK.image_of_continuousOn hf.2).isClosed
  have hsub : U ⊆ f '' closure disc := by
    rw [← hf.1.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨x, hx, hfx⟩ := closure_minimal hsub hcl hp
  obtain ⟨z, hz, rfl⟩ := IGBlueprint.Lib.SphereRiemann.closure_disc_subset hx
  refine ⟨z, mem_frontier_D ?_, hfx⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · have hin : pt z ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 h)
    have := hf.1.2.2.1.mapsTo hin
    rw [hfx] at this
    exact absurd this hpU
  · exact h

/-- The body of `PlaneRay.seedAccess` (`S74Reversal.lean`). -/
def seed (e : PlaneRay) (u : ℝ) : ℂ :=
  Classical.epsilon fun z : ℂ => z ∈ frontier D ∧ e.inv u (pt z) = pt 0

section Access

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- **The seed access exists**: it is on the circle and sent to `0`. -/
theorem seed_spec (u : ℝ) : seed e u ∈ frontier D ∧ e.inv u (pt (seed e u)) = pt 0 :=
  Classical.epsilon_spec (exists_access (atTip_of_generated hg u).1.1
    (zero_mem_closure_domain hg ht hs u)
    (pt_zero_notMem_unboundedComp (zero_mem_trace e u)))

/-- **Tip and seed are distinct accesses**, for every cut of a simple transient ray. -/
theorem gap_pos (u : ℝ) : 0 < ‖cis (e.w u) - seed e u‖ := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h => eta_ne_zero hg ht hs u ?_)
  have h1 := (atTip_of_generated hg u).2
  rw [show cpt (e.w u) = pt (cis (e.w u)) from rfl, h, (seed_spec hg ht hs u).2] at h1
  exact (OnePoint.coe_injective h1).symm

end Access

end IGBlueprint.Lib.N24_5Ray
