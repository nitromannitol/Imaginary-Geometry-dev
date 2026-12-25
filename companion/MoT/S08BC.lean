import MoT.S08EC
import MoT.S08AB

/-!
# Piece 8b, part C: the component of an excursion has a strip chart

`exists_arcChart`: from the strip chart of the library (`N4_5.exists_stripChart`) in the coordinate `z ↦ -exp(-z)`, with the orientation
`N4_5B.right_to_gap`, `left_to_arc`: the side `y = 0` is the arc, the side `y = π` is the real interval.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B
open InteractingSLE.Foundations.ThetaCurve (arc arcInt)
open InteractingSLE.WangWu (jordanIn)
open scoped NNReal Real

namespace MoT.S08B
open Anc8 S08A S08E

variable {a : Stage} {T : ℝ≥0}

theorem image_aff_Ioo {E : Type*} (f : ℝ → E) {u v : ℝ} (huv : u < v) :
    (fun s => f (u + (v - u) * s)) '' Ioo 0 1 = f '' Ioo u v := by
  have h0 : 0 < v - u := sub_pos.2 huv
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r - u) / (v - u), ⟨div_pos (by linarith [hr.1]) h0, (div_lt_one h0).2 (by linarith [hr.2])⟩, ?_⟩
    show f (u + (v - u) * ((r - u) / (v - u))) = f r
    rw [mul_div_cancel₀ _ h0.ne']; congr 1; ring

section Gap
variable (h : Chord a) (g : ArcGap a T)
include h

/-- The open arc of an excursion, in the clock of the curve and in the time of the chord. -/
theorem arc_eq {τ : ℝ≥0 → ℝ} (hτ : Clock a τ) :
    arcInt (N4_5B.γ a.path (τ g.1.1) (τ g.1.2)) = (fun s : ℝ => a.η s.toNNReal) '' Ioo (g.1.1 : ℝ) g.1.2 := by
  refine (image_aff_Ioo (N4_5B.g a.path) (hτ.mono g.2.1.lt)).trans ?_
  have hg : ∀ t, N4_5B.g a.path (τ t) = a.η t := fun t => by unfold N4_5B.g; rw [hτ.run]; rfl
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := hτ.onto s ⟨(hτ.mem _).1.trans hs.1.le, hs.2.trans (hτ.mem _).2⟩
    exact ⟨t, ⟨hτ.mono.lt_iff_lt.1 hs.1, hτ.mono.lt_iff_lt.1 hs.2⟩, by simp [hg]⟩
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans ht.1.le
    exact ⟨τ t.toNNReal, ⟨hτ.mono (Real.lt_toNNReal_iff_coe_lt.2 ht.1), hτ.mono ((Real.toNNReal_lt_iff_lt_coe ht0).2 ht.2)⟩, hg _⟩

theorem seg_eq : arcInt (N4_5B.σ g.p g.q) = (fun x : ℝ => (x : ℂ)) '' Ioo g.p g.q :=
  image_aff_Ioo (fun x : ℝ => (x : ℂ)) (gap_lt g h)

/-- **The component of an excursion has a strip chart.** -/
theorem exists_arcChart : ∃ F x y, ArcChart g F x y := by
  obtain ⟨τ, hτ⟩ := h.exists_clock
  have e := exc_of_gap g hτ h
  have hpq := gap_lt g h
  have hJ := isJordan e
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc := InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJ hz₀.1 hz₀.2
  have hpJ : (g.p : ℂ) ∈ J a.path (τ g.1.1) (τ g.1.2) g.p g.q := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [N4_5B.σ]⟩
  have hqJ : (g.q : ℂ) ∈ J a.path (τ g.1.1) (τ g.1.2) g.p g.q := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [N4_5B.σ]⟩
  obtain ⟨f, hf, himg, hfr⟩ := exists_stripChart hJ hz₀.1 (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) hpJ hqJ
    fun he => hpq.ne (Complex.ofReal_injective he)
  rw [hcc] at hf himg
  have hR := right_to_gap e hf himg hfr hpq
  have hL := left_to_arc e hf himg hfr hpq
  rw [seg_eq h g] at hR
  rw [arc_eq h g hτ] at hL
  have hFc := continuous_Fv e hf himg hfr
  have hFi : Function.Injective (Fv f) := fun x y hxy => by
    have h1 : f (realPt x) = f (realPt y) := by rw [← pt_Fv e hf himg hfr, hxy, pt_Fv e hf himg hfr]
    exact_mod_cast OnePoint.coe_injective (hf.2 (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) h1)
  have hF0 : Fv f 0 = g.p := by
    unfold Fv; rw [show realPt 0 = pt 0 by simp [realPt], hf.1.2.1]; rfl
  obtain ⟨⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, -, hpole⟩, -⟩ := id hf
  have hne : ∀ p ∈ closure half, f p ≠ pole := fun p hp => f_ne_pole e hf himg hfr hp
  set ψ : ℂ → ℂ := fun z => value (f (pt (toH z))) with hψ
  have hhalf : ∀ z ∈ S, pt (toH z) ∈ half := fun z hz => pt_mem_half (toH_mem hz)
  have hlim : ∀ {l : Filter ℂ} {P : Sph}, S ∈ l → P ∈ closure half → Tendsto (fun z => pt (toH z)) l (𝓝 P) →
      Tendsto ψ l (𝓝 (value (f P))) := fun {l P} hS hP h1 => by
    have h2 : Tendsto (fun z => pt (toH z)) l (𝓝[closure half] P) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, mem_of_superset hS fun z hz => subset_closure (hhalf z hz)⟩
    exact (continuousAt_value (hne P hP)).tendsto.comp ((hcont P hP).tendsto.comp h2)
  have hside : ∀ x' y' r : ℝ, toH ((x' : ℂ) + y' * Complex.I) = (r : ℂ) → Tendsto ψ (edge x' y') (𝓝 (Fv f r)) := by
    intro x' y' r h0
    refine hlim (P := realPt r) (S_mem_edge _ _) (N9_8.realPt_mem_closure_half r) ?_
    have h1 : Tendsto toH (edge x' y') (𝓝 (r : ℂ)) := by
      rw [← h0]; exact continuous_toH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (OnePoint.continuous_coe.tendsto _).comp h1
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  -- the lower side
  have hinv : ∀ r : ℝ, 0 < r → Real.exp (- -Real.log r) = r := fun r hr => by rw [neg_neg, Real.exp_log hr]
  have hlowr : range (fun x : ℝ => Fv f (-Real.exp (-x))) = (fun s : ℝ => a.η s.toNNReal) '' Ioo (g.1.1 : ℝ) g.1.2 := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩
      exact hL ⟨_, mem_left_ray.2 (neg_neg_of_pos (Real.exp_pos _)), rfl⟩
    · have hw' : w ∈ arcInt (N4_5B.γ a.path (τ g.1.1) (τ g.1.2)) := by rw [arc_eq h g hτ]; exact hw
      obtain ⟨r, hr, rfl⟩ := cover e hf hfr (Or.inl hw')
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact ⟨-Real.log (-r), by show Fv f (-Real.exp (- -Real.log (-r))) = _; rw [hinv _ (by linarith), neg_neg]⟩
      · refine (disj_arcInt e hw' ?_).elim
        rw [seg_eq h g]; exact hR ⟨r, mem_right_ray.2 hr, rfl⟩
  obtain ⟨x, hx, hxe⟩ := exists_runs (c := fun x : ℝ => Fv f (-Real.exp (-x))) (u := fun s : ℝ => a.η s.toNNReal)
    (NNReal.coe_lt_coe.2 g.2.1.lt) (hFc.comp (by fun_prop)) (fun r s hrs => by
      have h1 := hFi hrs
      have h2 := Real.exp_injective (neg_injective h1); linarith)
    (h.cont.comp continuous_real_toNNReal).continuousOn (fun r hr s hs hrs => by
      have h1 := h.inj hrs
      exact (Real.toNNReal_eq_toNNReal_iff ((NNReal.coe_nonneg _).trans hr.1) ((NNReal.coe_nonneg _).trans hs.1)).1 h1) hlowr (by
      have h1 : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by simpa using hexp0.neg
      have h2 := (hFc.tendsto 0).comp h1
      rw [hF0] at h2
      simp only [Real.toNNReal_coe]
      rw [real_eq (gap_im₀ g h)]; exact h2)
  -- the upper side
  have hupm : ∀ r : ℝ, ∃ s ∈ Ioo g.p g.q, (s : ℂ) = Fv f (Real.exp (-r)) := fun r => hR ⟨_, mem_right_ray.2 (Real.exp_pos _), rfl⟩
  set y : ℝ → ℝ := fun r => (Fv f (Real.exp (-r))).re with hy
  have hye : ∀ r, Fv f (Real.exp (-r)) = (y r : ℂ) := fun r => by
    obtain ⟨s, -, hs⟩ := hupm r; rw [hy]; simp only [← hs, Complex.ofReal_re]
  have hym : ∀ r, y r ∈ Ioo g.p g.q := fun r => by
    obtain ⟨s, hs, hs'⟩ := hupm r; rw [hy]; simp only [← hs', Complex.ofReal_re]; exact hs
  have hyc : Continuous y := Complex.continuous_re.comp (hFc.comp (by fun_prop))
  have hyi : Function.Injective y := fun r s hrs => by
    have h1 := hFi ((hye r).trans ((congrArg _ hrs).trans (hye s).symm))
    have h2 := Real.exp_injective h1; linarith
  have hylim : Tendsto y atTop (𝓝 g.p) := by
    have h2 := (Complex.continuous_re.tendsto _).comp ((hFc.tendsto 0).comp hexp0)
    rwa [hF0] at h2
  have hyanti : StrictAnti y := by
    rcases hyc.strictMono_of_inj hyi with h1 | h1
    · exfalso
      have h2 : y 0 ≤ g.p := ge_of_tendsto hylim ((eventually_ge_atTop 0).mono fun r hr => h1.monotone hr)
      exact absurd (hym 0).1 (not_lt.2 h2)
    · exact h1
  have hzero : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  refine ⟨ψ, x, y, ⟨⟨?_, ?_, ?_⟩, hx, ?_, hyanti, hyc, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h1 := hdiff (toH z) (hhalf z hz) (hne _ (subset_closure (hhalf z hz)))
    have h2 : DifferentiableAt ℂ toH z := by unfold toH; fun_prop
    exact (DifferentiableAt.comp z (g := localCoord f) h1 h2).differentiableWithinAt
  · intro z hz w hw hzw
    have h1 : f (pt (toH z)) = f (pt (toH w)) := by
      rw [← pt_value' (hne _ (subset_closure (hhalf z hz))), ← pt_value' (hne _ (subset_closure (hhalf w hw)))]
      exact congrArg pt hzw
    exact toH_injOn hz hw (OnePoint.coe_injective (hbij.injOn (hhalf z hz) (hhalf w hw) h1))
  · intro z hz
    obtain ⟨w, hw, he⟩ := hbij.mapsTo (hhalf z hz)
    have h1 : ψ z = w := by rw [hψ]; simp only [← he]; rfl
    rw [h1]
    exact jordanIn_sub e hw
  · intro v hv
    have h1 := hside (x v) 0 _ (toH_low _)
    have h2 := hxe v ⟨NNReal.coe_lt_coe.2 hv.1, NNReal.coe_lt_coe.2 hv.2⟩
    simp only [Real.toNNReal_coe] at h2
    rwa [h2] at h1
  · refine Subset.antisymm (range_subset_iff.2 hym) fun s hs => ?_
    have hw' : (s : ℂ) ∈ arcInt (N4_5B.σ g.p g.q) := by rw [seg_eq h g]; exact ⟨s, hs, rfl⟩
    obtain ⟨r, hr, hrs⟩ := cover e hf hfr (Or.inr hw')
    rcases lt_or_gt_of_ne hr with hr | hr
    · refine (disj_arcInt e (w := (s : ℂ)) ?_ hw').elim
      rw [arc_eq h g hτ, ← hrs]; exact hL ⟨r, mem_left_ray.2 hr, rfl⟩
    · exact ⟨-Real.log r, by rw [hy]; simp only [hinv r hr, hrs, Complex.ofReal_re]⟩
  · intro r
    have h1 := hside r π _ (toH_up _)
    rwa [hye] at h1
  · have h1 : Tendsto (fun z => pt (toH z)) endNeg (𝓝 pole) := by
      have h2 : Tendsto (fun z : ℂ => pt z) (cobounded ℂ) (𝓝 pole) := by
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      exact h2.comp tendsto_toH_neg
    have h3 := hlim S_mem_endNeg N17_2Chart.pole_mem h1
    rwa [hpole] at h3
  · have h1 : Tendsto (fun z => pt (toH z)) endPos (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto _).comp tendsto_toH_pos
    have h3 := hlim S_mem_endPos hzero h1
    rwa [show value (f (pt 0)) = (g.p : ℂ) by rw [hf.1.2.1]; rfl] at h3

end Gap
end MoT.S08B
