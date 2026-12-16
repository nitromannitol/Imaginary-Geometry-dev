import IGBlueprint.Lib.N4_5C
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

/-! # Every component off a simple chord in `ℍ` is a pocket

* `first_contact`: from a point of `ℍ` off the trace, a path off the trace reaches the real line
  at a point off the trace (an arc does not separate the sphere, through `z ↦ 1/(z + i)`).
* `right_gap`, `left_gap`: with record order, that real point lies in the gap of an excursion.
* `comp_pocket`: every component of `ℍ` minus the trace is the domain of a pocket, or lies over an
  unbounded real gap (the terminal case).
-/

namespace IGBlueprint.Lib.N4_5D

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B IGBlueprint.Lib.N4_5C
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {c : Curve}

/-! ### The map `z ↦ 1/(z + i)` on the sphere -/

/-- `z ↦ 1/(z + i)`, `∞ ↦ 0`. -/
def Tsph (p : Sph) : ℂ := p.elim 0 fun z => (z + Complex.I)⁻¹

theorem Tsph_pt (z : ℂ) : Tsph (pt z) = (z + Complex.I)⁻¹ := rfl

theorem Tsph_pole : Tsph pole = 0 := rfl

theorem add_I_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := fun he => by
  have := congrArg Complex.im he
  simp at this; linarith

theorem continuousAt_Tsph {p : Sph} (hp : p ∈ closure half) : ContinuousAt Tsph p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded Complex.I)
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hp
    exact OnePoint.continuousAt_coe.2
      ((continuous_id.add continuous_const).continuousAt.inv₀ (add_I_ne hz))

theorem Tsph_inj : InjOn Tsph (closure half) := by
  intro p hp q hq he
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hw : 0 ≤ w.im := N1_1.mem_closure_half hq
      exact absurd (inv_eq_zero.1 (he.symm.trans Tsph_pole)) (add_I_ne hw)
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hp
    induction q using OnePoint.rec with
    | infty => exact absurd (inv_eq_zero.1 he) (add_I_ne hz)
    | coe w =>
      have := inv_inj.1 he
      exact congrArg _ (add_right_cancel this)

/-! ### The first real contact -/

/-- A path off the trace from a point of `ℍ` reaches the real line at a point off the trace. -/
theorem first_contact (hs : c.Simple) (h1 : c.run 1 = pole) (hin : c.trace ⊆ closure half)
    {z : ℂ} (hz : z ∈ H \ c.finiteTrace) :
    ∃ x : ℝ, realPt x ∉ c.trace ∧ ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧
      w ∈ connectedComponentIn (H \ c.finiteTrace) z := by
  set Q : ℝ → ℂ := fun t => Tsph (c.run t) with hQ
  have hmem : ∀ t, c.run t ∈ closure half := fun t => hin (N9_8.run_mem_trace c t)
  have hQc : ContinuousOn Q (Icc 0 1) := fun t _ =>
    ((continuousAt_Tsph (hmem t)).comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
  have hQi : InjOn Q (Icc 0 1) := fun t ht t' ht' he => hs ht ht' (Tsph_inj (hmem t) (hmem t') he)
  set Γ := Q '' Icc 0 1 with hΓ
  have hconn : IsConnected Γᶜ :=
    InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hQc hQi
  have hopen : IsOpen Γᶜ := (isCompact_Icc.image_of_continuousOn hQc).isClosed.isOpen_compl
  have hpc := hopen.isConnected_iff_isPathConnected.1 hconn
  have hzH : 0 < z.im := hz.1
  have hTz : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ Tsph (pt z) := fun t ht he => by
    have := Tsph_inj (hmem t) (subset_closure (pt_mem_half hzH)) he
    exact hz.2 (show pt z ∈ c.trace from this ▸ N9_8.run_mem_trace c t)
  have hw₀ : (z + Complex.I)⁻¹ ∈ Γᶜ := by
    rintro ⟨t, ht, he⟩; exact hTz t ht he
  have hw₁ : Complex.I ∈ Γᶜ := by
    rintro ⟨t, ht, he⟩
    by_cases hpole : c.run t = pole
    · simp only [hQ, hpole] at he
      exact Complex.I_ne_zero (he.symm.trans Tsph_pole)
    · have hpw := pt_value' hpole
      set w := value (c.run t)
      have hw : 0 ≤ w.im := N1_1.mem_closure_half (by rw [hpw]; exact hmem t)
      have he2 : (w + Complex.I)⁻¹ = Complex.I := by
        rw [← Tsph_pt, hpw]; exact he
      have he' : w + Complex.I = Complex.I⁻¹ := by rw [← inv_inv (w + Complex.I), he2]
      rw [Complex.inv_I] at he'
      have := congrArg Complex.im he'
      simp at this; linarith
  obtain ⟨γp, hγp⟩ := hpc.joinedIn _ hw₀ _ hw₁
  have h0Γ : (0 : ℂ) ∈ Γ := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [hQ, h1]; rfl⟩
  have hne : ∀ s, γp.extend s ≠ 0 := fun s he => hγp (projIcc 0 1 zero_le_one s) (by
    show γp.extend s ∈ Γ; rw [he]; exact h0Γ)
  set ρ : ℝ → ℂ := fun s => (γp.extend s)⁻¹ - Complex.I with hρ
  have hρc : Continuous ρ := (γp.continuous_extend.inv₀ hne).sub continuous_const
  have hρ0 : ρ 0 = z := by simp [hρ]
  have hρ1 : (ρ 1).im = -2 := by
    simp only [hρ, Path.extend_one, Complex.inv_I, Complex.sub_im, Complex.neg_im, Complex.I_im]
    norm_num
  have hρK : ∀ s, ρ s ∉ c.finiteTrace := by
    intro s hsK
    obtain ⟨t, ht, he⟩ := hsK
    have h2 : Q t = γp.extend s := by
      simp only [hQ, he, Tsph_pt, hρ, sub_add_cancel, inv_inv]
    exact hγp (projIcc 0 1 zero_le_one s) (show γp.extend s ∈ Γ from h2 ▸ ⟨t, ht, rfl⟩)
  have himc : Continuous fun s => (ρ s).im := Complex.continuous_im.comp hρc
  set S : Set ℝ := Icc 0 1 ∩ {s | (ρ s).im ≤ 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le himc continuous_const)
  have hSne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by show (ρ 1).im ≤ 0; rw [hρ1]; norm_num⟩
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSb
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, s < τ → 0 < (ρ s).im := fun s hs hsτ => by
    by_contra hn
    exact absurd (csInf_le hSb ⟨hs, not_lt.1 hn⟩) (not_le.2 hsτ)
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun h0 => ?_
    have : (ρ τ).im ≤ 0 := hτS.2
    rw [← h0, hρ0] at this
    linarith
  have him : (ρ τ).im = 0 := by
    refine le_antisymm hτS.2 (ge_of_tendsto ((himc.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ))) ?_)
    filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
    exact (hlt s ⟨hs.1.le, hs.2.le.trans hτS.1.2⟩ hs.2).le
  have hx : ρ τ = ((ρ τ).re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨(ρ τ).re, fun hK => hρK τ (show pt (ρ τ) ∈ c.trace by rw [hx]; exact hK), ?_⟩
  intro r hr
  have hev : ∀ᶠ s in 𝓝[<] τ, ρ s ∈ ball (ρ τ) r ∧ s ∈ Ioo 0 τ :=
    (((hρc.tendsto τ).mono_left nhdsWithin_le_nhds).eventually_mem (ball_mem_nhds _ hr)).and
      (Ioo_mem_nhdsLT hτ0)
  obtain ⟨s, hsb, hsI⟩ := hev.exists
  have hτ1 := hτS.1.2
  refine ⟨ρ s, hx ▸ hsb, hlt s ⟨hsI.1.le, hsI.2.le.trans hτ1⟩ hsI.2, ?_⟩
  have hP : IsPreconnected (ρ '' Icc 0 s) := isPreconnected_Icc.image _ hρc.continuousOn
  have hPsub : ρ '' Icc 0 s ⊆ H \ c.finiteTrace := by
    rintro _ ⟨s', hs', rfl⟩
    exact ⟨hlt s' ⟨hs'.1, hs'.2.trans (hsI.2.le.trans hτ1)⟩ (lt_of_le_of_lt hs'.2 hsI.2), hρK s'⟩
  have hzP : z ∈ ρ '' Icc 0 s := ⟨0, ⟨le_rfl, hsI.1.le⟩, hρ0⟩
  exact hP.subset_connectedComponentIn hzP hPsub ⟨s, ⟨hsI.1.le, le_rfl⟩, rfl⟩

/-! ### The gap of the first contact -/

/-- Record order of real visits: later visits on the same side are farther out. -/
def Rec (c : Curve) : Prop :=
  ∀ u v a b : ℝ, 0 < u → u < v → v < 1 → c.run u = realPt a → c.run v = realPt b →
    0 < a * b → |a| < |b|

section Gap

variable (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
  (hin : c.trace ⊆ closure half) (hrec : Rec c)

include h1 in
theorem lt_one_of {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : c.run t = realPt y) : t < 1 :=
  lt_of_le_of_ne ht.2 fun he => by
    rw [he, h1] at hy; exact OnePoint.coe_ne_infty _ hy.symm

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

include hs h0 h1 hrec in
theorem times_lt {u v a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hru : c.run u = realPt a) (hrv : c.run v = realPt b) (hab : |a| < |b|) (hsame : 0 ≤ a * b) :
    u < v := by
  rcases lt_trichotomy u v with h | h | h
  · exact h
  · subst h; rw [hru] at hrv; rw [realPt_inj hrv] at hab; exact absurd hab (lt_irrefl _)
  exfalso
  have hb0 : b ≠ 0 := fun hb => by
    subst hb
    have hv0 : v = 0 := hs hv ⟨le_rfl, zero_le_one⟩ (by rw [hrv, h0]; simp [realPt])
    have := abs_nonneg a
    rw [abs_zero] at hab; linarith
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun he => hb0 (by
    rw [← he, h0] at hrv; exact (realPt_inj (by simpa [realPt] using hrv)).symm)
  have ha0 : a ≠ 0 := fun ha => by
    subst ha
    have hu0 : u = 0 := hs hu ⟨le_rfl, zero_le_one⟩ (by rw [hru, h0]; simp [realPt])
    linarith
  have hpos : 0 < b * a := by
    rw [mul_comm]; exact lt_of_le_of_ne hsame (mul_ne_zero ha0 hb0).symm
  have := hrec v u b a hv0 h (lt_one_of h1 hu hru) hrv hru hpos
  linarith

theorem mem_trace_iff {y : ℝ} : realPt y ∈ c.trace ↔ ∃ t ∈ Icc (0 : ℝ) 1, c.run t = realPt y :=
  Iff.rfl

theorem isClosed_realTrace : IsClosed {y : ℝ | realPt y ∈ c.trace} :=
  (N9_8.isClosed_trace c).preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

include hs h0 h1 hin hrec in
/-- **The gap of a positive first contact.** -/
theorem right_gap {x : ℝ} (hx0 : 0 < x) (hxK : realPt x ∉ c.trace)
    (hfar : ∃ y, x ≤ y ∧ realPt y ∈ c.trace) :
    ∃ u v a b, Exc c u v a b ∧ 0 ≤ a ∧ a < b ∧ (x : ℂ) ∈ arcInt (σ a b) := by
  set R := {y : ℝ | realPt y ∈ c.trace}
  have hR := isClosed_realTrace (c := c)
  have h0R : (0 : ℝ) ∈ R := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h0]; simp [realPt]⟩
  have hA : IsCompact (R ∩ Icc 0 x) := isCompact_Icc.inter_left hR
  have hAne : (R ∩ Icc 0 x).Nonempty := ⟨0, h0R, le_rfl, hx0.le⟩
  set a := sSup (R ∩ Icc 0 x)
  have haA : a ∈ R ∩ Icc 0 x := hA.sSup_mem hAne
  have hax : a < x := lt_of_le_of_ne haA.2.2 fun he => hxK (he ▸ haA.1)
  obtain ⟨y₀, hy₀x, hy₀⟩ := hfar
  have hBc : IsClosed (R ∩ Ici x) := hR.inter isClosed_Ici
  have hBb : BddBelow (R ∩ Ici x) := ⟨x, fun y hy => hy.2⟩
  set b := sInf (R ∩ Ici x)
  have hbB : b ∈ R ∩ Ici x := hBc.csInf_mem ⟨y₀, hy₀, hy₀x⟩ hBb
  have hxb : x < b := lt_of_le_of_ne hbB.2 fun he => hxK (he ▸ hbB.1)
  have hgap : ∀ y ∈ Ioo a b, y ∉ R := by
    intro y hy hyR
    rcases le_or_gt y x with hyx | hyx
    · have : y ≤ a := le_csSup hA.bddAbove ⟨hyR, haA.2.1.trans hy.1.le, hyx⟩
      linarith [hy.1]
    · have : b ≤ y := csInf_le hBb ⟨hyR, hyx.le⟩
      linarith [hy.2]
  obtain ⟨u, hu, hru⟩ := haA.1
  obtain ⟨v, hv, hrv⟩ := hbB.1
  have hab : a < b := hax.trans hxb
  have huv : u < v := times_lt hs h0 h1 hrec hu hv hru hrv
    (by rw [abs_of_nonneg haA.2.1, abs_of_nonneg (by linarith)]; exact hab)
    (mul_nonneg haA.2.1 (by linarith))
  refine ⟨u, v, a, b, ⟨hs, h1, h0, hin, hu.1, huv, lt_one_of h1 hv hrv, hru, hrv, hab.ne,
    fun s hs' => hgap _ ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩⟩, haA.2.1, hab, ?_⟩
  refine ⟨(x - a) / (b - a), ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
  show (((a + (b - a) * ((x - a) / (b - a)) : ℝ)) : ℂ) = x
  have : b - a ≠ 0 := by linarith
  congr 1; field_simp; ring

include hs h0 h1 hin hrec in
/-- **The gap of a negative first contact.** -/
theorem left_gap {x : ℝ} (hx0 : x < 0) (hxK : realPt x ∉ c.trace)
    (hfar : ∃ y, y ≤ x ∧ realPt y ∈ c.trace) :
    ∃ u v a b, Exc c u v a b ∧ a ≤ 0 ∧ b < a ∧ (x : ℂ) ∈ arcInt (σ a b) := by
  set R := {y : ℝ | realPt y ∈ c.trace}
  have hR := isClosed_realTrace (c := c)
  have h0R : (0 : ℝ) ∈ R := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h0]; simp [realPt]⟩
  have hA : IsCompact (R ∩ Icc x 0) := isCompact_Icc.inter_left hR
  have hAne : (R ∩ Icc x 0).Nonempty := ⟨0, h0R, hx0.le, le_rfl⟩
  set a := sInf (R ∩ Icc x 0)
  have haA : a ∈ R ∩ Icc x 0 := hA.sInf_mem hAne
  have hax : x < a := lt_of_le_of_ne haA.2.1 fun he => hxK (he ▸ haA.1)
  obtain ⟨y₀, hy₀x, hy₀⟩ := hfar
  have hBc : IsClosed (R ∩ Iic x) := hR.inter isClosed_Iic
  have hBb : BddAbove (R ∩ Iic x) := ⟨x, fun y hy => hy.2⟩
  set b := sSup (R ∩ Iic x)
  have hbB : b ∈ R ∩ Iic x := hBc.csSup_mem ⟨y₀, hy₀, hy₀x⟩ hBb
  have hxb : b < x := lt_of_le_of_ne hbB.2 fun he => hxK (he ▸ hbB.1)
  have hgap : ∀ y ∈ Ioo b a, y ∉ R := by
    intro y hy hyR
    rcases le_or_gt x y with hyx | hyx
    · have : a ≤ y := csInf_le hA.bddBelow ⟨hyR, hyx, hy.2.le.trans haA.2.2⟩
      linarith [hy.2]
    · have : y ≤ b := le_csSup hBb ⟨hyR, hyx.le⟩
      linarith [hy.1]
  obtain ⟨u, hu, hru⟩ := haA.1
  obtain ⟨v, hv, hrv⟩ := hbB.1
  have hba : b < a := hxb.trans hax
  have huv : u < v := times_lt hs h0 h1 hrec hu hv hru hrv
    (by rw [abs_of_nonpos haA.2.2, abs_of_nonpos (by linarith)]; linarith)
    (mul_nonneg_of_nonpos_of_nonpos haA.2.2 (by linarith))
  refine ⟨u, v, a, b, ⟨hs, h1, h0, hin, hu.1, huv, lt_one_of h1 hv hrv, hru, hrv, hba.ne',
    fun s hs' => hgap _ ⟨by nlinarith [hs'.2], by nlinarith [hs'.1]⟩⟩, haA.2.2, hba, ?_⟩
  refine ⟨(x - a) / (b - a), ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
    (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩, ?_⟩
  show (((a + (b - a) * ((x - a) / (b - a)) : ℝ)) : ℂ) = x
  have : b - a ≠ 0 := by linarith
  congr 1; field_simp; ring

end Gap

/-! ### Every component is a pocket, or terminal -/

/-- The component of `z` is the inside of the excursion whose open gap contains a first contact
of `z`. -/
theorem cc_eq {u v a b : ℝ} (h : Exc c u v a b) {z : ℂ} {x : ℝ} (hx : (x : ℂ) ∈ arcInt (σ a b))
    (hw : ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧
      w ∈ connectedComponentIn (H \ c.finiteTrace) z) :
    connectedComponentIn (H \ c.finiteTrace) z = jordanIn (J c u v a b) := by
  obtain ⟨r, hr, hin⟩ := near_gap h hx
  obtain ⟨w, hwb, hwi, hwc⟩ := hw r hr
  obtain ⟨z₀, -, hz₀⟩ := isComp h
  have hwJ := hin w hwb hwi
  rw [hz₀] at hwJ ⊢
  rw [connectedComponentIn_eq hwc, connectedComponentIn_eq hwJ]

/-- **Every component of `ℍ` minus a simple chord with record order is the domain of a pocket,
or lies over an unbounded real gap.** -/
theorem comp_pocket (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) (hrec : Rec c) {A : Set ℂ}
    (hA : IsComp (H \ c.finiteTrace) A) :
    (∃ p : Pocket, p.ofChord c ∧ A = points p.dom) ∨
      ∃ x : ℝ, realPt x ∉ c.trace ∧
        ((0 < x ∧ ∀ y, x ≤ y → realPt y ∉ c.trace) ∨ (x < 0 ∧ ∀ y, y ≤ x → realPt y ∉ c.trace)) ∧
        ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧ w ∈ A := by
  obtain ⟨z, hz, rfl⟩ := hA
  obtain ⟨x, hxK, hw⟩ := first_contact hs h1 hin hz
  have hx0 : x ≠ 0 := fun he => hxK (by
    rw [he]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h0]; simp [realPt]⟩)
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · by_cases hfar : ∃ y, y ≤ x ∧ realPt y ∈ c.trace
    · obtain ⟨u, v, a, b, h, ha, hba, hxσ⟩ := left_gap hs h0 h1 hin hrec hn hxK hfar
      obtain ⟨p, -, -, -, hdom, hp⟩ := exists_pocket_left h ha hba
      exact Or.inl ⟨p, hp, by rw [hdom]; exact cc_eq h hxσ hw⟩
    · push_neg at hfar
      exact Or.inr ⟨x, hxK, Or.inr ⟨hn, fun y hy => hfar y hy⟩, hw⟩
  · by_cases hfar : ∃ y, x ≤ y ∧ realPt y ∈ c.trace
    · obtain ⟨u, v, a, b, h, ha, hab, hxσ⟩ := right_gap hs h0 h1 hin hrec hp hxK hfar
      obtain ⟨p, -, -, -, hdom, hp⟩ := exists_pocket h ha hab
      exact Or.inl ⟨p, hp, by rw [hdom]; exact cc_eq h hxσ hw⟩
    · push_neg at hfar
      exact Or.inr ⟨x, hxK, Or.inl ⟨hp, fun y hy => hfar y hy⟩, hw⟩

end IGBlueprint.Lib.N4_5D
