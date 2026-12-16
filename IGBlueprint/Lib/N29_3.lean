import IGBlueprint.Lib.HydroTrack
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Spec.Sec6.DrivingCriterion
import QuantumZipper.Proofs.Thm14.FromThm13

/-!
# Node 29.3: the capacity clock of a half-plane path

(IG.tex, Lemma "Real marks on a growing hull".) For a continuous path `η` in `ℍ̄` with `η 0 = 0`
and a clock `κ` with `2 κ t = hcap(fill η[0, t])`:

* `kappa_zero`, `continuous_kappa`, `monotone_kappa`: `κ 0 = 0`, and `κ` is continuous (kernel
  continuity of the fillings along reparametrized prefixes) and monotone;
* `fillH_eq_of_kappa_eq`: on a flat of `κ` the filling is constant;
* `fillH_ssubset`, `strictMono_kappa`: for an injective path tending to `∞` with dense interior
  visits, the fillings, hence `κ`, increase strictly;
* `exists_driver`: in that case there is a continuous driver in the capacity clock (Yuan's
  characterization through simple interior approximations, glued over compact time intervals).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_3

open IGBlueprint InteractingSLE

local notation "QH" => QuantumZipper.H

variable {η : ℝ≥0 → ℂ}

/-! ### The path on the real line -/

/-- The path as a function on `ℝ`, constant on `(-∞, 0]`. -/
def ext (η : ℝ≥0 → ℂ) : ℝ → ℂ := fun u => η u.toNNReal

theorem continuous_ext (hc : Continuous η) : Continuous (ext η) :=
  hc.comp continuous_real_toNNReal

theorem ext_coe (s : ℝ≥0) : ext η s = η s := by
  simp only [ext, Real.toNNReal_coe]

theorem image_ext (s : ℝ≥0) : ext η '' Icc 0 (s : ℝ) = η '' Icc 0 s := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hu.2⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, ⟨v.coe_nonneg, hv.2⟩, ext_coe v⟩

theorem image_ext' {t : ℝ} (ht : 0 ≤ t) : ext η '' Icc 0 t = η '' Icc 0 t.toNNReal := by
  rw [← image_ext, Real.coe_toNNReal _ ht]

theorem image_scale (s : ℝ≥0) :
    (fun u : ℝ => ext η (u * s)) '' Icc 0 1 = η '' Icc 0 s := by
  rw [← image_ext]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u * s, ⟨mul_nonneg hu.1 s.coe_nonneg, mul_le_of_le_one_left s.coe_nonneg hu.2⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases eq_or_lt_of_le s.coe_nonneg with hs | hs
    · have : v = 0 := le_antisymm (by linarith [hv.2]) hv.1
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by show ext η (0 * (s : ℝ)) = ext η v; rw [this, zero_mul]⟩
    · refine ⟨v / s, ⟨div_nonneg hv.1 hs.le, (div_le_one hs).2 hv.2⟩, ?_⟩
      show ext η (v / s * s) = ext η v
      rw [div_mul_cancel₀ _ hs.ne']

/-! ### Fillings and their capacity -/

theorem isHPHull (hc : Continuous η) (h0 : η 0 = 0) (t : ℝ≥0) :
    IsHPHull (fillH (η '' Icc 0 t)) :=
  Hydro.isHPHull_fillH_track hc.continuousOn (by rw [h0]; simp)

theorem isCompact_image (hc : Continuous η) (t : ℝ≥0) : IsCompact (η '' Icc 0 t) :=
  isCompact_Icc.image hc

/-- The clock of a hydrodynamic map of the exterior of a prefix is half the capacity. -/
theorem two_mul_eq_hcap (hc : Continuous η) {t c : ℝ≥0} {f : SphereMap}
    (h : Hydro.IsHydro (QH \ Classical.epsilon (fun K => InteractingSLE.IsFilling K (η '' Icc 0 t)))
      c f) (hK : IsHPHull (fillH (η '' Icc 0 t))) : 2 * (c : ℝ) = Hydro.hcapOf _ hK :=
  (Hydro.isHydro_unique hK (Hydro.diff_epsilon_isFilling (isCompact_image hc t)) h).1

theorem fillH_zero (h0 : η 0 = 0) : fillH (η '' Icc 0 0) = ∅ := by
  refine YuanCharacterisation.fillH_eq_empty_of_subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have : u = 0 := le_antisymm hu.2 hu.1
  subst this
  show (η 0).im ≤ 0
  rw [h0]
  simp

section Clock

variable (hc : Continuous η) (h0 : η 0 = 0) {κ : ℝ≥0 → ℝ≥0}
  (hκ : ∀ t (hK : IsHPHull (fillH (η '' Icc 0 t))), 2 * (κ t : ℝ) = Hydro.hcapOf _ hK)
include hc h0 hκ

theorem kappa_eq (t : ℝ≥0) : (κ t : ℝ) = Hydro.hcapOf _ (isHPHull hc h0 t) / 2 := by
  have := hκ t (isHPHull hc h0 t)
  linarith

theorem kappa_zero : κ 0 = 0 := by
  have h := kappa_eq hc h0 hκ 0
  rw [(Hydro.hcapOf_eq_zero_iff _ _).2 (fillH_zero h0), zero_div] at h
  exact_mod_cast h

theorem monotone_kappa : Monotone κ := by
  intro t u htu
  have h := Hydro.hcapOf_fillH_mono htu (isHPHull hc h0 t) (isHPHull hc h0 u)
  have h1 := kappa_eq hc h0 hκ t
  have h2 := kappa_eq hc h0 hκ u
  have : (κ t : ℝ) ≤ κ u := by rw [h1, h2]; linarith
  exact_mod_cast this

/-- **Continuity of the capacity clock**, by kernel convergence of the fillings of the
reparametrized prefixes `u ↦ η(u s_n)`, `u ∈ [0, 1]`. -/
theorem continuous_kappa : Continuous κ := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro x hx
  set s : ℕ → ℝ≥0 := fun n => min (x n) (t + 1) with hs
  have hev : ∀ᶠ n in atTop, s n = x n := by
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one t))] with n hn
    exact min_eq_left hn.le
  have hst : Tendsto s atTop (𝓝 t) := by
    have := hx.min (tendsto_const_nhds (x := t + 1))
    rwa [min_eq_left (le_add_of_nonneg_right zero_le_one)] at this
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t + 1)).exists_bound_of_continuousOn
    (continuous_ext hc).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)
  set R := M + 1 with hR
  have hRpos : 0 < R := by linarith
  have hsle : ∀ n, ((s n : ℝ≥0) : ℝ) ≤ t + 1 := fun n => by
    have := min_le_right (x n) (t + 1)
    exact_mod_cast this
  have hbd : ∀ c : ℝ≥0, (c : ℝ) ≤ t + 1 → ∀ u ∈ Icc (0 : ℝ) 1, ‖ext η (u * c)‖ < R := by
    intro c hc' u hu
    have := hM (u * c) ⟨mul_nonneg hu.1 c.coe_nonneg,
      (mul_le_of_le_one_left c.coe_nonneg hu.2).trans hc'⟩
    linarith
  have hcont : ∀ c : ℝ≥0, ContinuousOn (fun u : ℝ => ext η (u * c)) (Icc 0 1) := fun c =>
    ((continuous_ext hc).comp (continuous_id.mul continuous_const)).continuousOn
  have hconv : TendstoUniformlyOn (fun n (u : ℝ) => ext η (u * s n)) (fun u => ext η (u * t))
      atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := t + 1)).uniformContinuousOn_of_continuous
        (continuous_ext hc).continuousOn) ε hε
    have hst' : Tendsto (fun n => ((s n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp hst
    filter_upwards [hst'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn u hu
    refine hU _ ⟨mul_nonneg hu.1 t.coe_nonneg, (mul_le_of_le_one_left t.coe_nonneg hu.2).trans
      (by linarith)⟩ _ ⟨mul_nonneg hu.1 (s n).coe_nonneg,
        (mul_le_of_le_one_left (s n).coe_nonneg hu.2).trans (hsle n)⟩ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hu.1]
    rw [Real.dist_eq, abs_sub_comm] at hn
    calc u * |(t : ℝ) - (s n : ℝ)| ≤ 1 * |(t : ℝ) - (s n : ℝ)| :=
          mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ < δ := by rw [one_mul]; exact hn
  have hker := YuanCharacterisation.kernelConvergesTo_fillH hRpos (hcont t)
    (fun u hu => hbd t (by linarith) u hu) (fun n => hcont (s n))
    (fun n u hu => hbd (s n) (hsle n) u hu) hconv
  have himg : ∀ c : ℝ≥0, (fun u : ℝ => ext η (u * c)) '' Icc 0 1 = η '' Icc 0 c := image_scale
  simp only [himg] at hker
  have hsub : ∀ c : ℝ≥0, (c : ℝ) ≤ t + 1 → fillH (η '' Icc 0 c) ⊆ ball 0 R := by
    intro c hc'
    refine fillH_subset_ball hRpos ?_
    rw [(isCompact_image hc c).isClosed.closure_eq]
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff, ← ext_coe (η := η) v]
    have := hM v ⟨v.coe_nonneg, (show (v : ℝ) ≤ c from hv.2).trans hc'⟩
    linarith
  have hlim := tendsto_hcap_of_kernelConvergesTo_H
    (A := fun n => ⟨fillH (η '' Icc 0 (s n)), isHPHull hc h0 (s n)⟩)
    (B := ⟨fillH (η '' Icc 0 t), isHPHull hc h0 t⟩) (fun n => hsub (s n) (hsle n)) hker
  have hlim' : Tendsto (fun n => (κ (s n) : ℝ)) atTop (𝓝 (κ t : ℝ)) := by
    have := hlim.div_const 2
    simp only [kappa_eq hc h0 hκ]
    exact this
  have hlim'' : Tendsto (fun n => κ (s n)) atTop (𝓝 (κ t)) := by
    rw [← NNReal.tendsto_coe]
    exact hlim'
  refine hlim''.congr' ?_
  filter_upwards [hev] with n hn
  simp only [Function.comp, hn]

/-- **Flats leave the filling fixed.** -/
theorem fillH_eq_of_kappa_eq {t u : ℝ≥0} (h : κ t = κ u) :
    fillH (η '' Icc 0 t) = fillH (η '' Icc 0 u) := by
  have key : ∀ {t u : ℝ≥0}, t ≤ u → κ t = κ u → fillH (η '' Icc 0 t) = fillH (η '' Icc 0 u) := by
    intro t u htu h
    have h1 := kappa_eq hc h0 hκ t
    have h2 := kappa_eq hc h0 hκ u
    have hle : Hydro.hcapOf _ (isHPHull hc h0 u) ≤ Hydro.hcapOf _ (isHPHull hc h0 t) := by
      have : (κ t : ℝ) = κ u := by rw [h]
      linarith
    exact TraceClose.eq_of_subset_of_hcap_le (A := ⟨_, isHPHull hc h0 t⟩)
      (B := ⟨_, isHPHull hc h0 u⟩) (fillH_mono (image_mono (Icc_subset_Icc le_rfl htu))) hle
  rcases le_total t u with htu | hut
  · exact key htu h
  · exact (key hut h.symm).symm

end Clock

/-! ### Strict growth for an injective path -/

theorem tendsto_norm_of_pole (h : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖η t‖) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 M) :=
    OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 M⟩
  have hmem : (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 M)ᶜ ∈ 𝓝 pole :=
    hcl.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  filter_upwards [h hmem] with t ht
  by_contra hlt
  push Not at hlt
  exact ht ⟨η t, mem_closedBall_zero_iff.2 hlt.le, rfl⟩

/-- A later interior visit of an injective path tending to `∞` lies outside the earlier filling:
its tail, pushed up a little, joins it to `∞` off the earlier prefix. -/
theorem notMem_fillH (hc : Continuous η) (hinj : Function.Injective η)
    (him : ∀ t, 0 ≤ (η t).im) (hinf : Tendsto (fun t => ‖η t‖) atTop atTop) {t s : ℝ≥0}
    (hts : t < s) (hs : η s ∈ QH) : η s ∉ fillH (η '' Icc 0 t) := by
  set A := η '' Icc 0 t with hA
  have hAc : IsCompact A := isCompact_image hc t
  have hAcl : closure A = A := hAc.isClosed.closure_eq
  obtain ⟨M, hM⟩ := hAc.isBounded.subset_closedBall 0
  set R := max M 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hAR : closure A ⊆ ball 0 R := by
    rw [hAcl]
    intro z hz
    have := mem_closedBall_zero_iff.1 (hM hz)
    exact mem_ball_zero_iff.2 (by linarith [le_max_left M 0])
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hinf.eventually (eventually_ge_atTop (R + 1)))
  set T := max s T₀
  have hT : R + 1 ≤ ‖η T‖ := hT₀ T (le_max_right _ _)
  have hsT : s ≤ T := le_max_left _ _
  set P := η '' Icc s T with hP
  have hPc : IsCompact P := isCompact_Icc.image hc
  have hdisj : Disjoint P A := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have h1 : w = v := hinj hvw
    rw [h1] at hw
    exact absurd (lt_of_lt_of_le hts hv.1) (not_lt.2 hw.2)
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings hPc hAc.isClosed
  have hfar : ∀ p ∈ P, ∀ z, dist z p < δ → z ∉ A := by
    intro p hp z hz hzA
    exact Set.disjoint_left.1 hδd (Metric.mem_thickening_iff.2 ⟨p, hp, hz⟩)
      (Metric.self_subset_thickening hδ A hzA)
  set ε := min (δ / 2) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  set F := QH \ closure A with hF
  set seg := segment ℝ (η s) (η s + (ε : ℂ) * Complex.I) with hseg
  set arc := (fun v : ℝ≥0 => η v + (ε : ℂ) * Complex.I) '' Icc s T with harc
  have hsP : η s ∈ P := ⟨s, ⟨le_rfl, hsT⟩, rfl⟩
  have hsegF : seg ⊆ F := by
    rw [hseg, segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 < (η s + θ • (η s + (ε : ℂ) * Complex.I - η s)).im
      have : (0 : ℝ) < (η s).im := hs
      simp only [add_sub_cancel_left, Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [hθ.1]
    · rw [hAcl]
      refine hfar _ hsP _ ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, add_sub_cancel_left, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le,
        Real.norm_of_nonneg hθ.1]
      calc θ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hθ.2 hε.le
        _ < δ := by rw [one_mul]; exact hεδ
  have harcF : arc ⊆ F := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 < (η v + (ε : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [him v]
    · rw [hAcl]
      refine hfar _ ⟨v, hv, rfl⟩ _ ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact hεδ
  have hjoin : η s + (ε : ℂ) * Complex.I ∈ seg ∩ arc :=
    ⟨right_mem_segment _ _ _, s, ⟨le_rfl, hsT⟩, rfl⟩
  have hpre : IsPreconnected (seg ∪ arc) :=
    IsPreconnected.union _ hjoin.1 hjoin.2 (convex_segment _ _).isPreconnected
      (isPreconnected_Icc.image _ (by fun_prop))
  have hTmem : η T + (ε : ℂ) * Complex.I ∈ seg ∪ arc := Or.inr ⟨T, ⟨hsT, le_rfl⟩, rfl⟩
  have hTnorm : R ≤ ‖η T + (ε : ℂ) * Complex.I‖ := by
    have h1 := norm_sub_norm_le (η T) (-((ε : ℂ) * Complex.I))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hε.le] at h1
    linarith
  have hTcc := mem_connectedComponentIn_of_le_norm hR hAR (harcF (show _ ∈ arc from
    ⟨T, ⟨hsT, le_rfl⟩, rfl⟩)).1 hTnorm
  have hsub := hpre.subset_connectedComponentIn hTmem (union_subset hsegF harcF)
  have hscc : η s ∈ connectedComponentIn F (η T + (ε : ℂ) * Complex.I) :=
    hsub (Or.inl (left_mem_segment _ _ _))
  have hcc : connectedComponentIn F (η s) =
      connectedComponentIn F ((((R + 1 : ℝ)) : ℂ) * Complex.I) := by
    rw [connectedComponentIn_eq hTcc, ← connectedComponentIn_eq hscc]
  rintro ⟨-, hmem | hbdd⟩
  · rw [hAcl] at hmem
    exact Set.disjoint_left.1 hdisj hsP hmem
  · rw [hcc] at hbdd
    obtain ⟨r, hr⟩ := (hbdd.subset (setOf_lt_im_subset_connectedComponentIn hR hAR)).subset_closedBall 0
    have hw : ((max r R + 1 : ℝ) : ℂ) * Complex.I ∈ {w : ℂ | R < w.im} := by
      show R < (((max r R + 1 : ℝ)) * Complex.I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      linarith [le_max_right r R]
    have := mem_closedBall_zero_iff.1 (hr hw)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at this
    linarith [le_max_left r R]

theorem fillH_ssubset (hc : Continuous η) (hinj : Function.Injective η)
    (him : ∀ t, 0 ≤ (η t).im) (hinf : Tendsto (fun t => ‖η t‖) atTop atTop)
    (hd : Dense (η ⁻¹' QH)) {t u : ℝ≥0} (htu : t < u) :
    fillH (η '' Icc 0 t) ⊂ fillH (η '' Icc 0 u) := by
  refine ssubset_iff_subset_ne.2 ⟨fillH_mono (image_mono (Icc_subset_Icc le_rfl htu.le)),
    fun h => ?_⟩
  obtain ⟨s, hsH, hs⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 htu)
  have hmem : η s ∈ fillH (η '' Icc 0 u) :=
    ⟨hsH, Or.inl (subset_closure ⟨s, ⟨zero_le, hs.2.le⟩, rfl⟩)⟩
  rw [← h] at hmem
  exact notMem_fillH hc hinj him hinf hs.1 hsH hmem

section Simple

variable (hc : Continuous η) (h0 : η 0 = 0) (hinj : Function.Injective η)
  (him : ∀ t, 0 ≤ (η t).im) (hinf : Tendsto (fun t => ‖η t‖) atTop atTop)
  (hd : Dense (η ⁻¹' QH)) {κ : ℝ≥0 → ℝ≥0}
  (hκ : ∀ t (hK : IsHPHull (fillH (η '' Icc 0 t))), 2 * (κ t : ℝ) = Hydro.hcapOf _ hK)
include hc h0 hinj him hinf hd hκ

theorem strictMono_kappa : StrictMono κ := by
  intro t u htu
  refine lt_of_le_of_ne (monotone_kappa hc h0 hκ htu.le) fun h => ?_
  exact (fillH_ssubset hc hinj him hinf hd htu).ne (fillH_eq_of_kappa_eq hc h0 hκ h)

end Simple

/-! ### Simple interior approximations -/

theorem ext_inj (hinj : Function.Injective η) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ext η a = ext η b) : a = b := by
  have := hinj h
  rwa [Real.toNNReal_eq_toNNReal_iff ha hb] at this

/-- The path pushed up by `e` after a vertical start: simple, in `ℍ` after time `0`. -/
def approx (η : ℝ≥0 → ℂ) (e : ℝ) (u : ℝ) : ℂ :=
  ext η (max (u - e) 0) + ((min u e : ℝ) : ℂ) * Complex.I

theorem approx_props (hc : Continuous η) (h0 : η 0 = 0) (hinj : Function.Injective η)
    (him : ∀ t, 0 ≤ (η t).im) {e : ℝ} (he : 0 < e) (S : ℝ) :
    ContinuousOn (approx η e) (Icc 0 S) ∧ InjOn (approx η e) (Icc 0 S) ∧ approx η e 0 = 0 ∧
      MapsTo (approx η e) (Ioc 0 S) QH := by
  have hext0 : ext η 0 = 0 := by simp only [ext, Real.toNNReal_zero, h0]
  have himext : ∀ x, 0 ≤ (ext η x).im := fun x => him _
  have hre : ∀ u, (approx η e u).im = (ext η (max (u - e) 0)).im + min u e := by
    intro u
    simp only [approx, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((continuous_ext hc).comp ((continuous_id.sub continuous_const).max
      continuous_const)).add ((Complex.continuous_ofReal.comp
        (continuous_id.min continuous_const)).mul continuous_const)).continuousOn
  · intro u hu v hv h
    have hlow : ∀ {x : ℝ}, x ≤ e → approx η e x = ((x : ℝ) : ℂ) * Complex.I := fun {x} hx => by
      simp only [approx, max_eq_right (by linarith : x - e ≤ 0), hext0, zero_add,
        min_eq_left hx]
    have hhigh : ∀ {x : ℝ}, e < x → approx η e x = ext η (x - e) + (e : ℂ) * Complex.I :=
      fun {x} hx => by
        simp only [approx, max_eq_left (by linarith : (0 : ℝ) ≤ x - e), min_eq_right hx.le]
    have himI : ∀ x : ℝ, (((x : ℝ) : ℂ) * Complex.I).im = x := fun x => by simp
    -- the mixed case
    have mixed : ∀ {x y : ℝ}, 0 ≤ x → x ≤ e → e < y →
        approx η e x ≠ approx η e y := by
      intro x y hx0 hx hy hxy
      rw [hlow hx, hhigh hy] at hxy
      have him1 := congrArg Complex.im hxy
      simp only [Complex.add_im, himI] at him1
      have hxe : x = e := le_antisymm hx (by linarith [himext (y - e)])
      subst hxe
      have h1 : ext η (y - x) = ext η 0 := by
        rw [hext0]
        linear_combination -hxy
      have := ext_inj hinj (by linarith) le_rfl h1
      linarith
    rcases le_or_gt u e with hue | hue <;> rcases le_or_gt v e with hve | hve
    · rw [hlow hue, hlow hve] at h
      have := congrArg Complex.im h
      simpa using this
    · exact absurd h (mixed hu.1 hue hve)
    · exact absurd h.symm (mixed hv.1 hve hue)
    · rw [hhigh hue, hhigh hve, add_left_inj] at h
      have := ext_inj hinj (by linarith) (by linarith) h
      linarith
  · simp only [approx, zero_sub, max_eq_right (by linarith : -e ≤ 0), hext0, zero_add,
      min_eq_left he.le, Complex.ofReal_zero, zero_mul]
  · intro u hu
    show 0 < (approx η e u).im
    rw [hre]
    have := himext (max (u - e) 0)
    have : 0 < min u e := lt_min hu.1 he
    linarith

theorem tendstoUniformlyOn_approx (hc : Continuous η) {S : ℝ} (hS : 0 ≤ S) :
    TendstoUniformlyOn (fun n : ℕ => approx η (1 / ((n : ℝ) + 1))) (ext η) atTop (Icc 0 S) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := S)).uniformContinuousOn_of_continuous
      (continuous_ext hc).continuousOn) (ε / 2) (half_pos hε)
  have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [he.eventually (gt_mem_nhds (lt_min hδ (half_pos hε)))] with n hn u hu
  set e := 1 / ((n : ℝ) + 1) with hedef
  have he0 : 0 < e := by positivity
  have hm : max (u - e) 0 ∈ Icc 0 S :=
    ⟨le_max_right _ _, max_le (by linarith [hu.2]) hS⟩
  have hd : dist u (max (u - e) 0) < δ := by
    rw [Real.dist_eq]
    have h1 : |u - max (u - e) 0| ≤ e := by
      rw [abs_le]
      constructor
      · have := max_le (show u - e ≤ u + e by linarith) (show (0 : ℝ) ≤ u + e by linarith [hu.1])
        linarith
      · linarith [le_max_left (u - e) 0]
    linarith [min_le_left δ (ε / 2)]
  have h1 := hU u hu _ hm hd
  have h2 : ‖((min u e : ℝ) : ℂ) * Complex.I‖ ≤ e := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min hu.1 he0.le)]
    exact min_le_right _ _
  calc dist (ext η u) (approx η e u)
      ≤ dist (ext η u) (ext η (max (u - e) 0)) +
        dist (ext η (max (u - e) 0)) (approx η e u) := dist_triangle _ _ _
    _ = dist (ext η u) (ext η (max (u - e) 0)) + ‖((min u e : ℝ) : ℂ) * Complex.I‖ := by
        rw [dist_eq_norm (ext η (max (u - e) 0)), approx, sub_add_cancel_left, norm_neg]
    _ < ε / 2 + ε / 2 := by linarith [min_le_right δ (ε / 2)]
    _ = ε := add_halves ε

/-! ### Locality of the hull -/

/-- The hull at time `T` depends only on the driver on `[0, T']` for any `T' > T`, without
continuity of the second driver. -/
theorem fwdHull_eq_of_eqOn_margin {W W' : ℝ → ℝ} (hW : Continuous W) {T T' : ℝ} (hT : 0 ≤ T)
    (hTT : T < T') (heq : EqOn W W' (Icc 0 T')) :
    QuantumZipper.fwdHull W T = QuantumZipper.fwdHull W' T := by
  refine (QuantumZipper.Thm14FromThm13.fwdHull_subset_of_eqOn hW hT
    (heq.mono (Icc_subset_Icc_right hTT.le))).antisymm ?_
  rintro z ⟨hz, hzT⟩
  refine ⟨hz, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨_, ⟨S, ⟨hS0, u, hu⟩, rfl⟩, hTS⟩ := lt_sSup_iff.1 hlt
  have hTS' : T < S := (ENNReal.ofReal_lt_ofReal_iff'.1 hTS).1
  set S' := min S T' with hS'
  have hsol : QuantumZipper.IsForwardSol W' z S' u := by
    refine ⟨hu.1.mono (Icc_subset_Icc_right (min_le_left _ _)), fun r hr => ?_⟩
    have := hu.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    rwa [heq ⟨hr.1, hr.2.trans (min_le_right _ _)⟩] at this
  have hle : ENNReal.ofReal S' ≤ QuantumZipper.swallowTime W' z :=
    le_sSup ⟨S', ⟨le_min hS0 (hT.trans hTT.le), u, hsol⟩, rfl⟩
  have hlt' : ENNReal.ofReal T < ENNReal.ofReal S' :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hT (lt_min hTS' hTT))).2 (lt_min hTS' hTT)
  exact absurd (hle.trans hzT) (not_le.2 hlt')

/-! ### The driver -/

section Driver

variable (hc : Continuous η) (h0 : η 0 = 0) (hinj : Function.Injective η)
  (him : ∀ t, 0 ≤ (η t).im) (hinf : Tendsto (fun t => ‖η t‖) atTop atTop)
  (hd : Dense (η ⁻¹' QH)) {κ : ℝ≥0 → ℝ≥0}
  (hκ : ∀ t (hK : IsHPHull (fillH (η '' Icc 0 t))), 2 * (κ t : ℝ) = Hydro.hcapOf _ hK)
include hc h0 hinj him hinf hd hκ

omit hκ in
/-- Yuan's characterization on `[0, S]`. -/
theorem exists_loewner {S : ℝ} (hS : 0 < S) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 0 ∧ ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Icc 0 S) ∧
      ContinuousOn σ (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, QuantumZipper.fwdHull W (σ t) = fillH (ext η '' Icc 0 t) := by
  have hext0 : ext η 0 = 0 := by simp only [ext, Real.toNNReal_zero, h0]
  have hmono : StrictMonoOn (fun t => fillH (ext η '' Icc 0 t)) (Icc 0 S) := by
    intro t ht u hu htu
    show fillH (ext η '' Icc 0 t) ⊂ fillH (ext η '' Icc 0 u)
    rw [image_ext' ht.1, image_ext' hu.1]
    exact fillH_ssubset hc hinj him hinf hd ((Real.toNNReal_lt_toNNReal_iff_of_nonneg ht.1).2 htu)
  exact YuanCharacterisation.exists_loewner_of_simpleApprox hS (continuous_ext hc).continuousOn
    hext0 hmono (fun n => approx_props hc h0 hinj him (by positivity) S)
    (tendstoUniformlyOn_approx hc hS.le)

/-- **A continuous driver in the capacity clock** for an injective path. -/
theorem exists_driver :
    ∃ w : ℝ≥0 → ℝ, w 0 = 0 ∧ ContinuousOn w (range κ) ∧
      ∀ t, fillH (η '' Icc 0 t) = QuantumZipper.fwdHull (fun r : ℝ => w r.toNNReal) (κ t) := by
  have hκm : StrictMono κ := strictMono_kappa hc h0 hinj him hinf hd hκ
  have hY : ∀ n : ℕ, ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 0 ∧ ∃ σ : ℝ → ℝ, σ 0 = 0 ∧
      StrictMonoOn σ (Icc 0 ((n : ℝ) + 1)) ∧ ContinuousOn σ (Icc 0 ((n : ℝ) + 1)) ∧
      ∀ t ∈ Icc 0 ((n : ℝ) + 1), QuantumZipper.fwdHull W (σ t) = fillH (ext η '' Icc 0 t) :=
    fun n => exists_loewner hc h0 hinj him hinf hd (by positivity)
  choose W hWc hW0 σ hσ0 hσm hσc hσh using hY
  set S : ℕ → ℝ := fun n => (n : ℝ) + 1 with hSdef
  have hS0 : ∀ n, 0 ≤ S n := fun n => by positivity
  -- the time change is the clock
  have hσκ : ∀ n, ∀ t ∈ Icc 0 (S n), σ n t = κ t.toNNReal := by
    intro n t ht
    have hσ0' : 0 ≤ σ n t := by
      have := (hσm n).monotoneOn ⟨le_rfl, hS0 n⟩ ht ht.1
      rwa [hσ0] at this
    have h1 := hcap_fwdHull (hWc n) (hW0 n) hσ0'
    have h2 : HPHull.hcap ⟨QuantumZipper.fwdHull (W n) (σ n t), isHPHull_fwdHull (hWc n) hσ0'⟩ =
        Hydro.hcapOf _ (isHPHull hc h0 t.toNNReal) :=
      HPHull.hcap_congr (A := ⟨_, isHPHull_fwdHull (hWc n) hσ0'⟩)
        (B := ⟨_, isHPHull hc h0 t.toNNReal⟩)
        (show QuantumZipper.fwdHull (W n) (σ n t) = fillH (η '' Icc 0 t.toNNReal) by
          rw [hσh n t ht, image_ext' ht.1])
    have h3 := hκ t.toNNReal (isHPHull hc h0 t.toNNReal)
    linarith
  have hhull : ∀ n, ∀ t ∈ Icc 0 (S n),
      QuantumZipper.fwdHull (W n) (κ t.toNNReal) = fillH (η '' Icc 0 t.toNNReal) := by
    intro n t ht
    rw [← hσκ n t ht, hσh n t ht, image_ext' ht.1]
  -- the drivers agree
  have hagree : ∀ n m, n ≤ m → EqOn (W n) (W m) (Icc 0 (κ (S n).toNNReal)) := by
    intro n m hnm
    refine Sec6.eqOn_of_fwdHull_eq (hWc n) (hWc m) (hW0 n) (hW0 m) (κ _).2 fun c hc' => ?_
    have hIVT := intermediate_value_Icc (hS0 n) (hσc n)
    rw [hσ0, hσκ n (S n) ⟨hS0 n, le_rfl⟩] at hIVT
    obtain ⟨t, ht, rfl⟩ := hIVT hc'
    have htm : t ∈ Icc 0 (S m) :=
      ⟨ht.1, ht.2.trans (by simp only [hSdef]; exact_mod_cast Nat.add_le_add_right hnm 1)⟩
    rw [hσh n t ht, ← hσh m t htm, hσκ n t ht, hσκ m t htm]
  -- the glued driver
  classical
  let w : ℝ≥0 → ℝ := fun c =>
    if h : ∃ n : ℕ, (c : ℝ) ≤ κ (S n).toNNReal then W (Nat.find h) c else 0
  have hw : ∀ n (c : ℝ≥0), (c : ℝ) ≤ κ (S n).toNNReal → w c = W n c := by
    intro n c hcn
    have h : ∃ n : ℕ, (c : ℝ) ≤ κ (S n).toNNReal := ⟨n, hcn⟩
    simp only [w, dif_pos h]
    exact hagree _ _ (Nat.find_min' h hcn) ⟨c.2, Nat.find_spec h⟩
  -- a time beyond `t`
  have hbeyond : ∀ t : ℝ≥0, ∃ n, (t : ℝ) ∈ Icc 0 (S n) ∧ (κ t : ℝ) < κ (S n).toNNReal := by
    intro t
    refine ⟨⌈(t : ℝ)⌉₊, ⟨t.2, ?_⟩, ?_⟩
    · have := Nat.le_ceil (t : ℝ)
      simp only [hSdef]
      linarith
    · have hlt : t < (S ⌈(t : ℝ)⌉₊).toNNReal := by
        rw [Real.lt_toNNReal_iff_coe_lt]
        have := Nat.le_ceil (t : ℝ)
        simp only [hSdef]
        linarith
      exact_mod_cast hκm hlt
  refine ⟨w, ?_, ?_, fun t => ?_⟩
  · rw [hw 0 0 (by exact_mod_cast (κ _).2)]
    exact hW0 0
  · rintro _ ⟨t, rfl⟩
    obtain ⟨n, -, hn⟩ := hbeyond t
    have hev : (fun c : ℝ≥0 => W n c) =ᶠ[𝓝 (κ t)] w := by
      have : {c : ℝ≥0 | (c : ℝ) < κ (S n).toNNReal} ∈ 𝓝 (κ t) :=
        (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hn
      filter_upwards [this] with c hc'
      exact (hw n c hc'.le).symm
    exact (((hWc n).comp NNReal.continuous_coe).continuousAt.congr hev).continuousWithinAt
  · obtain ⟨n, ht, hn⟩ := hbeyond t
    have h1 := hhull n t ht
    rw [Real.toNNReal_coe] at h1
    rw [← h1]
    refine fwdHull_eq_of_eqOn_margin (hWc n) (κ t).2 hn fun r hr => ?_
    show W n r = w r.toNNReal
    rw [hw n r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2), Real.coe_toNNReal _ hr.1]

end Driver

end IGBlueprint.Lib.N29_3
