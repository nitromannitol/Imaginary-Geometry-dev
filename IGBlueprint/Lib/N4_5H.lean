import IGBlueprint.Lib.N4_5G

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

/-! # The pocket of a terminal excursion

* `ray_sign`: for a calibrated strip chart from `realPt a` that sends a ray to real points, those
  points lie on the same side of `a` as the ray (the real part is monotone along the ray).
* `exists_term_pocket`: a component of `ℍ` minus the trace reaching the unbounded gap of a terminal
  excursion is the domain of a pocket (`Pocket.ofChord`), with chart `Θ ∘ f'` for a strip chart
  `f'` of the Jordan curve `JT` from `T a` to `0`.
-/

namespace IGBlueprint.Lib.N4_5H

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B IGBlueprint.Lib.N4_5F
open IGBlueprint.Lib.N4_5G IGBlueprint.Lib.N4_5E
open IGBlueprint.Lib.N4_5D (Tsph Tsph_pt Tsph_pole add_I_ne continuousAt_Tsph Tsph_inj)
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "QH" => QuantumZipper.H

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem ray_cases (s : Side) {t : ℝ} (ht : t ≠ 0) : t ∈ s.ray ∨ t ∈ s.opp.ray := by
  cases s <;> simp only [Side.ray, Side.opp, Side.sign, mem_setOf_eq] <;>
    rcases lt_or_gt_of_ne ht with h | h
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

/-- **Monotonicity along a ray** for a calibrated strip chart that is real on the ray. -/
theorem ray_sign {f : SphereMap} {U : Region} {y : Sph} {a : ℝ}
    (hf : StripChart f U (realPt a) y) (hU : U ⊆ half)
    (hfin : ∀ z : ℂ, pt z ∈ closure half → f (pt z) ≠ pole) (s : Side)
    (hreal : ∀ t ∈ s.ray, ∃ r : ℝ, f (realPt t) = realPt r) :
    ∀ t ∈ s.ray, 0 ≤ s.sign * ((Fv f t).re - a) := by
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  obtain ⟨⟨⟨⟨-, -, -, -, hdiff⟩, hcont⟩, h0, -⟩, -⟩ := id hf
  have hd : DifferentiableOn ℂ (localCoord f) QH := fun z hz =>
    (hdiff z (pt_mem_half hz) (hfin z (subset_closure (pt_mem_half hz)))).differentiableWithinAt
  have hc : ∀ I : Set ℝ, ContinuousOn (localCoord f) (QH ∪ (fun r : ℝ => (r : ℂ)) '' I) := by
    intro I z hz
    have hcl : ∀ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' I, pt z ∈ closure half := by
      rintro z (hz | ⟨t, -, rfl⟩)
      · exact subset_closure (pt_mem_half hz)
      · exact N9_8.realPt_mem_closure_half t
    have h1 : ContinuousWithinAt (f ∘ pt) (QH ∪ (fun r : ℝ => (r : ℂ)) '' I) z :=
      (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt)
      (continuousAt_value (hfin z (hcl z hz))) h1
  have hcF : Continuous (Fv f) := by
    have := (hc univ).comp (s := univ) Complex.continuous_ofReal.continuousOn
      (fun t _ => Or.inr ⟨t, mem_univ t, rfl⟩)
    exact continuousOn_univ.1 this
  have hF0 : Fv f 0 = a := by
    unfold Fv
    have : realPt 0 = pt 0 := by simp [realPt]
    rw [this, h0]; rfl
  have hpos : ∀ t ∈ s.ray, ∀ᶠ z in 𝓝[QH] (t : ℂ), 0 ≤ (deriv (localCoord f) z).re :=
    fun t ht => eventually_re_nonneg hα (hlim t ht)
  intro t ht
  cases s with
  | left =>
    have ht' : t < 0 := mem_left_ray.1 ht
    have hmono : ∀ y ∈ Ioo t 0, (Fv f t).re ≤ (Fv f y).re := fun y hy =>
      re_le_of_deriv hd (hc Side.left.ray) hy.1.le
        (fun r hr => mem_left_ray.2 (lt_of_le_of_lt hr.2 hy.2)) hpos
    have hlim0 : Tendsto (fun y => (Fv f y).re) (𝓝[<] 0) (𝓝 a) := by
      have := ((Complex.continuous_re.comp hcF).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))
      simpa [Function.comp_def, hF0] using this
    have hle : (Fv f t).re ≤ a :=
      ge_of_tendsto hlim0 (by filter_upwards [Ioo_mem_nhdsLT ht'] with y hy using hmono y hy)
    simp only [Side.sign]; linarith
  | right =>
    have ht' : 0 < t := mem_right_ray.1 ht
    have hmono : ∀ y ∈ Ioo 0 t, (Fv f y).re ≤ (Fv f t).re := fun y hy =>
      re_le_of_deriv hd (hc Side.right.ray) hy.2.le
        (fun r hr => mem_right_ray.2 (lt_of_lt_of_le hy.1 hr.1)) hpos
    have hlim0 : Tendsto (fun y => (Fv f y).re) (𝓝[>] 0) (𝓝 a) := by
      have := ((Complex.continuous_re.comp hcF).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Function.comp_def, hF0] using this
    have hle : a ≤ (Fv f t).re :=
      le_of_tendsto hlim0 (by filter_upwards [Ioo_mem_nhdsGT ht'] with y hy using hmono y hy)
    simp only [Side.sign]; linarith

/-- `Θ` undoes `T` on the closed half-plane. -/
theorem ΘT {p : Sph} (hp : p ∈ closure half) : Θ (pt (Tsph p)) = p := by
  induction p using OnePoint.rec with
  | infty =>
    change Θ (pt (Tsph pole)) = pole
    rw [Tsph_pole]; exact Θ_zero
  | coe z =>
    have hz := add_I_ne (N1_1.mem_closure_half hp)
    change Θ (pt (Tsph (pt z))) = pt z
    rw [Tsph_pt, Θ_pt (inv_ne_zero hz), inv_inv, add_sub_cancel_right]

variable {c : Curve} {u a : ℝ} {s : Side}

theorem isOpen_S (h : Term c u a s) : IsOpen (S c u a s.sign) := by
  have he : S c u a s.sign = QH ∩ (fun z : ℂ => (z + Complex.I)⁻¹) ⁻¹' jordanIn (JT c u a s.sign) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨him, hw0, -⟩ := of_Dk (inside_disk (isJordanT h) (JT_le h) hw)
      refine ⟨him, ?_⟩
      show ((w⁻¹ - Complex.I) + Complex.I)⁻¹ ∈ jordanIn (JT c u a s.sign)
      rw [sub_add_cancel, inv_inv]; exact hw
    · rintro ⟨hz, hzi⟩
      exact ⟨_, hzi, by simp⟩
  rw [he]
  refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) isOpen_QH
    (InteractingSLE.WangWu.isOpen_jordanIn (isJordanT h))
  exact ((continuous_id.add continuous_const).continuousAt.inv₀
    (add_I_ne (le_of_lt hz))).continuousWithinAt

/-- **The pocket of a terminal excursion.** -/
theorem exists_term_pocket (h : Term c u a s) {x : ℝ} (hx : 0 < s.sign * (x - a)) {A : Set ℂ}
    (hA : IsComp (H \ c.finiteTrace) A)
    (hw : ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧ w ∈ A) :
    ∃ p : Pocket, p.ofChord c ∧ A = points p.dom := by
  have hAS := comp_eq h hx hA hw
  have hJ := isJordanT h
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc := connectedComponentIn_eq_jordanIn hJ hz₀
  have hγ := isArc_γT h
  have hσ := isArc_σT (a := a) (sign_ne s)
  have hαβ := inter_subT h
  obtain ⟨f', hf', himg, hfr⟩ := exists_stripChart hJ hz₀.1
    (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) (Or.inl hγ.left_mem) (Or.inl hγ.right_mem)
    hγ.ne
  rw [hcc] at hf' himg
  have hD : jordanIn (JT c u a s.sign) ⊆ Dk := inside_disk hJ (JT_le h)
  have hpole : pole ∉ pt '' jordanIn (JT c u a s.sign) := by
    rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  have himS : Θ '' (pt '' jordanIn (JT c u a s.sign)) = pt '' S c u a s.sign := by
    rw [image_image]; unfold S; rw [image_image]
    exact image_congr fun w hw => Θ_pt (of_Dk (hD hw)).2.1
  have hf := stripChart_Θ hf' hpole
  rw [himS, ΘT (N9_8.realPt_mem_closure_half a), Θ_zero] at hf
  set f : SphereMap := Θ ∘ f' with hfdef
  have hfin : ∀ z : ℂ, pt z ∈ closure half → f (pt z) ≠ pole := by
    intro z hz he
    obtain ⟨w, -, hwe⟩ : f' (pt z) ∈ pt '' (jordanIn (JT c u a s.sign) ∪ JT c u a s.sign) :=
      himg ▸ mem_image_of_mem f' hz
    have hw0 : w = 0 := by
      by_contra hw0
      have : Θ (f' (pt z)) = pole := he
      rw [← hwe, Θ_pt hw0] at this
      exact OnePoint.coe_ne_infty _ this
    subst hw0
    have : f' (pt z) = f' pole := by rw [← hwe, hf'.1.2.2]
    exact OnePoint.coe_ne_infty z (hf'.2 hz N17_2Chart.pole_mem this)
  have hval : ∀ t : ℝ, f (realPt t) = Θ (pt (Fv f' t)) := by
    intro t
    show Θ (f' (realPt t)) = _
    rw [gpt_Fv himg]
  have hgapval : ∀ t, Fv f' t ∈ arcInt (σT a s.sign) →
      ∃ τ > 0, f (realPt t) = realPt (a + s.sign * τ) := by
    rintro t ⟨r, hr, he⟩
    rw [hval, ← he, σT_gap (sign_ne s) hr.2.le, ΘT gapPt_mem.1]
    unfold gapPt
    rw [if_pos hr.2]
    exact ⟨r / (1 - r), div_pos hr.1 (by linarith [hr.2]), rfl⟩
  have hU : pt '' S c u a s.sign ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact pt_mem_half (S_sub h hz).1
  have hR : Fv f' '' s.ray ⊆ arcInt (σT a s.sign) := by
    rcases gdich hγ hσ hαβ hf' himg hfr s with hγs | hσs
    swap
    · exact hσs
    exfalso
    have hw' : σT a s.sign (1 / 2) ∈ arcInt (σT a s.sign) := ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨y, hy0, hyw⟩ := gcover hγ hσ hf' hfr (Or.inr hw')
    have hyo : y ∈ s.opp.ray := by
      rcases ray_cases s hy0 with hy | hy
      · exact (gdisj hγ hαβ (hγs ⟨y, hy, rfl⟩) (hyw ▸ hw')).elim
      · exact hy
    have hopp : Fv f' '' s.opp.ray ⊆ arcInt (σT a s.sign) := by
      rcases gdich hγ hσ hαβ hf' himg hfr s.opp with hγo | hσo
      · exact (gdisj hγ hαβ (hγo ⟨y, hyo, rfl⟩) (hyw ▸ hw')).elim
      · exact hσo
    have hreal : ∀ t ∈ s.opp.ray, ∃ r : ℝ, f (realPt t) = realPt r := fun t ht => by
      obtain ⟨τ, -, he⟩ := hgapval t (hopp ⟨t, ht, rfl⟩)
      exact ⟨_, he⟩
    have hsg := ray_sign hf hU hfin s.opp hreal y hyo
    obtain ⟨τ, hτ, he⟩ := hgapval y (hopp ⟨y, hyo, rfl⟩)
    have hFv : Fv f y = ((a + s.sign * τ : ℝ) : ℂ) := by unfold Fv; rw [he]; rfl
    rw [hFv, Complex.ofReal_re, opp_sign] at hsg
    have := sign_sq s
    nlinarith
  have hL : Fv f' '' s.opp.ray ⊆ arcInt (γT c u) := by
    rcases gdich hγ hσ hαβ hf' himg hfr s.opp with hγo | hσo
    · exact hγo
    exfalso
    have hw' : γT c u (1 / 2) ∈ arcInt (γT c u) := ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨y, hy0, hyw⟩ := gcover hγ hσ hf' hfr (Or.inl hw')
    rcases ray_cases s hy0 with hy | hy
    · exact gdisj hγ hαβ (hyw ▸ hw') (hR ⟨y, hy, rfl⟩)
    · exact gdisj hγ hαβ (hyw ▸ hw') (hσo ⟨y, hy, rfl⟩)
  have hreal : ∀ t ∈ s.ray, ∃ r : ℝ, f (realPt t) = realPt r := fun t ht => by
    obtain ⟨τ, -, he⟩ := hgapval t (hR ⟨t, ht, rfl⟩)
    exact ⟨_, he⟩
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  let D : Window := ⟨S c u a s.sign, isOpen_S h⟩
  refine ⟨⟨s, u, 1, D, f, α⟩, ⟨h.u0, h.u1, le_rfl, ?_, ?_, ?_, ?_, ?_,
    simple_part h.simple h.u0 h.u1 le_rfl, hα, hlim⟩, hAS⟩
  · show IsComp (H \ c.finiteTrace) (S c u a s.sign)
    rw [← hAS]; exact hA
  · show StripChart f (pt '' S c u a s.sign) (c.run u) (c.run 1)
    rw [h.ru, h.one]; exact hf
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨τ, hτ, he⟩ := hgapval t (hR ⟨t, ht, rfl⟩)
    refine ⟨a + s.sign * τ, ?_, he.symm⟩
    show 0 < s.sign * (a + s.sign * τ)
    have := sign_sq s
    have := h.sa
    nlinarith
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ htr
    obtain ⟨τ, hτ, he⟩ := hgapval t (hR ⟨t, ht, rfl⟩)
    change f (realPt t) ∈ c.trace at htr
    rw [he] at htr
    exact h.gap τ hτ htr
  · show f '' s.opp.physicalRay = (c.part u 1).openTrace
    rw [openTrace_part h.simple h.u0 h.u1 le_rfl]
    ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨r, hr, he⟩ := hL ⟨t, ht, rfl⟩
      refine ⟨r, hr, ?_⟩
      rw [hval, ← he]
      unfold γT
      rw [ΘT (run_mem h _)]
    · rintro ⟨r, hr, rfl⟩
      have hw' : γT c u r ∈ arcInt (γT c u) := ⟨r, hr, rfl⟩
      obtain ⟨t, ht0, hte⟩ := gcover hγ hσ hf' hfr (Or.inl hw')
      rcases ray_cases s ht0 with ht | ht
      · exact (gdisj hγ hαβ (hte ▸ hw') (hR ⟨t, ht, rfl⟩)).elim
      · refine ⟨realPt t, ⟨t, ht, rfl⟩, ?_⟩
        rw [hval, hte]
        unfold γT
        rw [ΘT (run_mem h _)]

/-- **Terminal components are pockets.** -/
theorem term_pocket (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) {A : Set ℂ} (hA : IsComp (H \ c.finiteTrace) A) {x : ℝ}
    (hxK : realPt x ∉ c.trace)
    (hside : (0 < x ∧ ∀ y, x ≤ y → realPt y ∉ c.trace) ∨ (x < 0 ∧ ∀ y, y ≤ x → realPt y ∉ c.trace))
    (hw : ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧ w ∈ A) :
    ∃ p : Pocket, p.ofChord c ∧ A = points p.dom := by
  set R := {y : ℝ | realPt y ∈ c.trace}
  have hR := N4_5D.isClosed_realTrace (c := c)
  have h0R : (0 : ℝ) ∈ R := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h0]; simp [realPt]⟩
  rcases hside with ⟨hx0, hfar⟩ | ⟨hx0, hfar⟩
  · have hK : IsCompact (R ∩ Icc 0 x) := isCompact_Icc.inter_left hR
    set a := sSup (R ∩ Icc 0 x)
    have haA : a ∈ R ∩ Icc 0 x := hK.sSup_mem ⟨0, h0R, le_rfl, hx0.le⟩
    have hax : a < x := lt_of_le_of_ne haA.2.2 fun he => hxK (he ▸ haA.1)
    obtain ⟨u, hu, hru⟩ := haA.1
    have hT : Term c u a Side.right := by
      refine ⟨hs, h1, h0, hin, hu.1, N4_5D.lt_one_of h1 hu hru, hru,
        by simp [Side.sign, haA.2.1], fun t ht htr => ?_⟩
      simp only [Side.sign, one_mul] at htr
      rcases le_or_gt (a + t) x with hle | hgt
      · have : a + t ≤ a := le_csSup hK.bddAbove ⟨htr, by linarith [haA.2.1], hle⟩
        linarith
      · exact hfar _ hgt.le htr
    exact exists_term_pocket hT (by simp [Side.sign]; linarith) hA hw
  · have hK : IsCompact (R ∩ Icc x 0) := isCompact_Icc.inter_left hR
    set a := sInf (R ∩ Icc x 0)
    have haA : a ∈ R ∩ Icc x 0 := hK.sInf_mem ⟨0, h0R, hx0.le, le_rfl⟩
    have hax : x < a := lt_of_le_of_ne haA.2.1 fun he => hxK (he ▸ haA.1)
    obtain ⟨u, hu, hru⟩ := haA.1
    have hT : Term c u a Side.left := by
      refine ⟨hs, h1, h0, hin, hu.1, N4_5D.lt_one_of h1 hu hru, hru,
        by simp [Side.sign, haA.2.2], fun t ht htr => ?_⟩
      simp only [Side.sign, neg_mul, one_mul, ← sub_eq_add_neg] at htr
      rcases le_or_gt x (a - t) with hle | hgt
      · have : a ≤ a - t := csInf_le hK.bddBelow ⟨htr, hle, by linarith [haA.2.2]⟩
        linarith
      · exact hfar _ hgt.le htr
    exact exists_term_pocket hT (by simp [Side.sign]; linarith) hA hw

/-- **Every component of `ℍ` minus a simple chord with record order is a pocket.** -/
theorem all_pocket (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) (hrec : N4_5D.Rec c) {A : Set ℂ}
    (hA : IsComp (H \ c.finiteTrace) A) :
    ∃ p : Pocket, p.ofChord c ∧ A = points p.dom := by
  rcases N4_5D.comp_pocket hs h0 h1 hin hrec hA with hp | ⟨x, hxK, hside, hw⟩
  · exact hp
  · exact term_pocket hs h0 h1 hin hA hxK hside hw

end IGBlueprint.Lib.N4_5H
