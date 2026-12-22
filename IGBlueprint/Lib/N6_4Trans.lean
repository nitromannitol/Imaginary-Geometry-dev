import IGBlueprint.Lib.N6_4TransRaw
import IGBlueprint.Lib.N6_4LensAvoid
import IGBlueprint.Lib.N6_4FarTurn
import IGBlueprint.Lib.N6_4LensChart
import IGBlueprint.Lib.N15_1Gaps

/-! Node 6.4, the auxiliary chart read in the second changed pocket. The lens
of the auxiliary chart, carried by the first pocket's normalized chart, lies in
the closure of the second pocket's window. Reading it back through the second
pocket's normalized chart gives a matching chart from the auxiliary word to the
second pocket's normalized word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real MeasureTheory

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

theorem closure_half_cases {Y : Sph} (hY : Y ∈ closure half) :
    Y = pole ∨ ∃ y : ℂ, 0 ≤ y.im ∧ Y = pt y := by
  induction Y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe y => exact Or.inr ⟨y, N1_1.mem_closure_half hY, rfl⟩

theorem pt_value_of_ne {Y : Sph} (h : Y ≠ pole) : pt (value Y) = Y := by
  induction Y using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe y => rfl

theorem realPt_zero' : realPt 0 = pt 0 := by
  simp [realPt]

theorem im_nonneg_of_mem {ρ γ : ℝ} {z : ℂ} (hz : z ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :
    0 ≤ z.im := by
  rcases hz with hz | ⟨x, -, rfl⟩
  · exact le_of_lt (show (0 : ℝ) < z.im from hz)
  · simp

/-! ### Boundary points of one pocket -/

section OnePocket
variable {c : Curve} {p : Pocket}

theorem arc_eq (hcs : c.Simple) (hp : p.ofChord c) :
    (p.arc c).openTrace = c.run '' Ioo p.first p.last :=
  N15_1.openTrace_part' hcs hp.1 hp.2.1 hp.2.2.1

theorem arc_sub_trace (hcs : c.Simple) (hp : p.ofChord c) : (p.arc c).openTrace ⊆ c.trace := by
  rw [arc_eq hcs hp]
  exact image_mono fun t ht => ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩

theorem first_mem (hp : p.ofChord c) : p.first ∈ unitInterval := ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩

theorem last_mem (hp : p.ofChord c) : p.last ∈ unitInterval := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩

theorem entry_trace (hp : p.ofChord c) : c.run p.first ∈ c.trace := ⟨p.first, first_mem hp, rfl⟩

theorem exit_trace (hp : p.ofChord c) : c.run p.last ∈ c.trace := ⟨p.last, last_mem hp, rfl⟩

theorem entry_not_arc (hcs : c.Simple) (hp : p.ofChord c) : c.run p.first ∉ (p.arc c).openTrace := by
  rw [arc_eq hcs hp]
  rintro ⟨t, ht, he⟩
  have := hcs ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩ (first_mem hp) he
  linarith [ht.1]

theorem exit_not_arc (hcs : c.Simple) (hp : p.ofChord c) : c.run p.last ∉ (p.arc c).openTrace := by
  rw [arc_eq hcs hp]
  rintro ⟨t, ht, he⟩
  have := hcs ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩ (last_mem hp) he
  linarith [ht.2]

theorem dom_not_trace (hp : p.ofChord c) {Y : Sph} (hY : Y ∈ onSphere p.dom) : Y ∉ c.trace := by
  obtain ⟨w, hw, rfl⟩ := hY
  exact (N9_8.dom_subset hp hw).2

theorem half_not_base (hp : p.ofChord c) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    nchart p (pt w) ∉ p.base := by
  intro hb
  obtain ⟨x, -, hx⟩ := hp.2.2.2.2.2.1 hb
  obtain ⟨w', hw', he⟩ := nchart_mem_dom hp (N17_2Chart.mem_half.2 hw)
  rw [← hx] at he
  have he' : pt w' = pt (x : ℂ) := he
  have h1 : w' = (x : ℂ) := OnePoint.coe_injective he'
  have h2 := (N9_8.dom_subset hp hw').1
  rw [h1] at h2
  have h3 : (0 : ℝ) < ((x : ℝ) : ℂ).im := h2
  simp at h3

theorem nchart_realPt_zero (hp : p.ofChord c) : nchart p (realPt 0) = c.run p.first := by
  rw [realPt_zero']
  exact nchart_zero hp

/-- A point of the closed half-plane sent to the open arc is a negative real point. -/
theorem real_of_arc (hcs : c.Simple) (hp : p.ofChord c) {Y : Sph} (hY : Y ∈ closure half)
    (ha : nchart p Y ∈ (p.arc c).openTrace) : ∃ r : ℝ, r < 0 ∧ Y = realPt r := by
  rcases closure_half_cases hY with rfl | ⟨y, hy, rfl⟩
  · rw [nchart_pole hp] at ha
    exact absurd ha (exit_not_arc hcs hp)
  rcases hy.lt_or_eq with hy | hy
  · exact absurd (arc_sub_trace hcs hp ha)
      (dom_not_trace hp (nchart_mem_dom hp (N17_2Chart.mem_half.2 hy)))
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, y = r := ⟨y.re, Complex.ext (by simp) (by simp [hy.symm])⟩
  refine ⟨r, ?_, rfl⟩
  rcases lt_trichotomy r 0 with h | h | h
  · exact h
  · exfalso
    subst h
    have e : nchart p (pt ((0 : ℝ) : ℂ)) = c.run p.first := nchart_realPt_zero hp
    rw [e] at ha
    exact entry_not_arc hcs hp ha
  · exact absurd (arc_sub_trace hcs hp ha) (disjoint_left.1 hp.2.2.2.2.2.2.1 (nchart_base h))

/-- A point of the closed half-plane sent to the base is a positive real point. -/
theorem real_of_base (hcs : c.Simple) (hp : p.ofChord c) {Y : Sph} (hY : Y ∈ closure half)
    (hb : nchart p Y ∈ p.base) : ∃ r : ℝ, 0 < r ∧ Y = realPt r := by
  rcases closure_half_cases hY with rfl | ⟨y, hy, rfl⟩
  · rw [nchart_pole hp] at hb
    exact absurd (exit_trace hp) (disjoint_left.1 hp.2.2.2.2.2.2.1 hb)
  rcases hy.lt_or_eq with hy | hy
  · exact absurd hb (half_not_base hp hy)
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, y = r := ⟨y.re, Complex.ext (by simp) (by simp [hy.symm])⟩
  refine ⟨r, ?_, rfl⟩
  rcases lt_trichotomy r 0 with h | h | h
  · exact absurd (arc_sub_trace hcs hp (nchart_arc hp h)) (disjoint_left.1 hp.2.2.2.2.2.2.1 hb)
  · exfalso
    subst h
    have e : nchart p (pt ((0 : ℝ) : ℂ)) = c.run p.first := nchart_realPt_zero hp
    rw [e] at hb
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 hb (entry_trace hp)
  · exact h

end OnePocket

/-! ### The data of the two changed pockets and the lens -/

/-- The standing hypotheses: two changed pockets around the middle portions and a
lens avoiding the middle portions in the first pocket's coordinates. -/
structure LensSetup {s : Side} {c d : Curve} (E : EndsData s c d) (p q : Pocket) (ρ γ : ℝ) :
    Prop where
  hc : c.Simple ∧ halfChord c
  hd : d.Simple ∧ halfChord d
  hp : p.ofChord c
  hps : p.side = s
  hpa : p.first < E.a
  hpb : E.b < p.last
  hq : q.ofChord d
  hqs : q.side = s
  hqu : q.first < E.u
  hqv : E.v < q.last
  hL : LensOK ρ γ
  hav : ∀ t ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ, lensF ρ γ t ∉ badSet (nchart p) (midSet E)

/-- The auxiliary chart read in the second pocket. -/
def ΦD (p q : Pocket) (ρ γ : ℝ) : SphereMap :=
  fun Y => InverseOn (nchart q) (closure half) (nchart p (lensSph ρ γ Y))

/-- Its complex form. -/
def fD (p q : Pocket) (ρ γ : ℝ) : ℂ → ℂ := localCoord (ΦD p q ρ γ)

/-- Its lift. -/
def aD (p q : Pocket) (ρ γ : ℝ) (t : ℂ) : ℝ :=
  lensA ρ γ t + (narg p (lensF ρ γ t) - narg q (fD p q ρ γ t))

section Setup
variable {s : Side} {c d : Curve} {E : EndsData s c d} {p q : Pocket} {ρ γ : ℝ}
  (S : LensSetup E p q ρ γ)
include S

theorem LensSetup.sides : p.side = q.side := S.hps.trans S.hqs.symm

/-- Open arc points off the middle portion of the first chord are open arc points of
the second pocket. -/
theorem arc_shared {x : Sph} (hx : x ∈ (p.arc c).openTrace) (hm : x ∉ c.run '' Icc E.a E.b) :
    x ∈ (q.arc d).openTrace := by
  rw [arc_eq S.hc.1 S.hp] at hx
  rw [arc_eq S.hd.1 S.hq]
  obtain ⟨t, ht, rfl⟩ := hx
  have hf := first_eq E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv
  have hl := last_eq E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv
  have hp0 := S.hp.1
  have hp1 := S.hp.2.2.1
  have huv := E.huv
  have hqu := S.hqu
  have hqv := S.hqv
  rcases lt_or_ge t E.a with h | h
  · have ht0 : t ∈ Icc 0 E.a := ⟨hp0.trans ht.1.le, h.le⟩
    have hf0 : p.first ∈ Icc 0 E.a := ⟨hp0, S.hpa.le⟩
    have ha0 : E.a ∈ Icc 0 E.a := ⟨E.ha.le, le_rfl⟩
    have h1 := E.φmono hf0 ht0 ht.1
    have h2 := E.φmono ht0 ha0 h
    rw [E.φa] at h2
    refine ⟨E.φ t, ⟨by rw [hf]; exact h1, by linarith⟩, E.φrun t ht0⟩
  · have hb : E.b < t := by
      by_contra hn
      exact hm ⟨t, ⟨h, not_lt.1 hn⟩, rfl⟩
    have ht1 : t ∈ Icc E.b 1 := ⟨hb.le, ht.2.le.trans hp1⟩
    have hl1 : p.last ∈ Icc E.b 1 := ⟨S.hpb.le, hp1⟩
    have hb1 : E.b ∈ Icc E.b 1 := ⟨le_rfl, E.hb.le⟩
    have h1 := E.ψmono ht1 hl1 ht.2
    have h2 := E.ψmono hb1 ht1 hb
    rw [E.ψb] at h2
    refine ⟨E.ψ t, ⟨by linarith, by rw [hl]; exact h1⟩, E.ψrun t ht1⟩

/-- The lens interior is read in the second pocket's window. -/
theorem lens_shared : ∀ t ∈ QuantumZipper.H, nchart p (pt (lensF ρ γ t)) ∈ onSphere q.dom := by
  have hL := S.hL
  have hH1 : (((1 : ℝ)) : ℂ) ∈ closure QuantumZipper.H :=
    mem_closure_iff_nhdsWithin_neBot.2 (N4_5X.nhdsWithin_QH_neBot 1)
  have h1I : (1 : ℝ) ∈ lensI ρ γ := nonneg_mem_lensI hL zero_le_one
  have hcl : ((lensR ρ γ 1 : ℝ) : ℂ) ∈ closure (lensF ρ γ '' QuantumZipper.H) := by
    have h := (continuousAt_lensF_real hL h1I).continuousWithinAt.mem_closure_image hH1
    rwa [lensF_ofReal hL h1I] at h
  have hHc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have hsub := shared_dom E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv
    (L := lensF ρ γ '' QuantumZipper.H) (by rintro _ ⟨t, ht, rfl⟩; exact lensF_mem_H hL ht)
    (hHc.image _ ((continuousOn_lensF hL).mono subset_union_left))
    (by
      rintro _ ⟨t, ht, rfl⟩ hm
      exact S.hav t (Or.inl ht)
        (show 0 ≤ (lensF ρ γ t).im ∧ nchart p (pt (lensF ρ γ t)) ∈ midSet E from
          ⟨le_of_lt (lensF_mem_H hL ht), Or.inr hm⟩))
    (lensR_pos hL one_pos) hcl
  exact fun t ht => hsub _ ⟨t, ht, rfl⟩

/-- The whole closed lens is read in the closure of the second pocket's window. -/
theorem lens_image_sub {Y : Sph} (hY : Y ∈ closure half) :
    nchart p (lensSph ρ γ Y) ∈ nchart q '' closure half := by
  have hL := S.hL
  have hg : ContinuousOn (nchart p ∘ lensSph ρ γ) (closure half) :=
    (nchart_cont S.hp).comp (continuousOn_lensSph hL) (mapsTo_lensSph hL)
  have hcl : IsClosed (nchart q '' closure half) :=
    (isCompact_closure_half.image_of_continuousOn (nchart_cont S.hq)).isClosed
  have hsub : (nchart p ∘ lensSph ρ γ) '' half ⊆ nchart q '' closure half := by
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨t, ht0, rfl⟩ := hZ
    have ht : t ∈ QuantumZipper.H := N17_2Chart.mem_half.1 ⟨t, ht0, rfl⟩
    have h := lens_shared S t ht
    rw [← nchart_half S.hq] at h
    obtain ⟨X, hX, hXe⟩ := h
    refine ⟨X, subset_closure hX, ?_⟩
    rw [hXe]
    show nchart p (pt (lensF ρ γ t)) = nchart p (lensSph ρ γ (pt t))
    rw [lensSph_pt_H hL ht]
  exact closure_minimal hsub hcl (hg.image_closure ⟨Y, hY, rfl⟩)

theorem ΦD_spec {Y : Sph} (hY : Y ∈ closure half) :
    ΦD p q ρ γ Y ∈ closure half ∧ nchart q (ΦD p q ρ γ Y) = nchart p (lensSph ρ γ Y) :=
  N14_1.inverseOn_spec (lens_image_sub S hY)

theorem ΦD_cont : ContinuousOn (ΦD p q ρ γ) (closure half) :=
  (N14_1.continuousOn_inverseOn isCompact_closure_half (nchart_cont S.hq) (nchart_inj S.hq)).comp
    ((nchart_cont S.hp).comp (continuousOn_lensSph S.hL) (mapsTo_lensSph S.hL))
    fun _ hY => lens_image_sub S hY

theorem ΦD_inj : InjOn (ΦD p q ρ γ) (closure half) := fun Y hY Y' hY' he => by
  have h1 := (ΦD_spec S hY).2
  have h2 := (ΦD_spec S hY').2
  rw [he] at h1
  exact injOn_lensSph S.hL hY hY'
    (nchart_inj S.hp (mapsTo_lensSph S.hL hY) (mapsTo_lensSph S.hL hY') (h1.symm.trans h2))

theorem nchart_last : nchart p pole = nchart q pole := by
  rw [nchart_pole S.hp, nchart_pole S.hq,
    run_last_eq E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv]

theorem nchart_first : nchart p (pt 0) = nchart q (pt 0) := by
  rw [nchart_zero S.hp, nchart_zero S.hq,
    run_first_eq E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv]

theorem ΦD_pole : ΦD p q ρ γ pole = pole := by
  show InverseOn (nchart q) (closure half) (nchart p (lensSph ρ γ pole)) = pole
  rw [lensSph_pole S.hL, nchart_last S]
  exact inverseOn_self N17_2Chart.pole_mem (nchart_inj S.hq)

theorem ΦD_zero : ΦD p q ρ γ (pt 0) = pt 0 := by
  show InverseOn (nchart q) (closure half) (nchart p (lensSph ρ γ (pt 0))) = pt 0
  rw [lensSph_zero S.hL, nchart_first S]
  exact inverseOn_self (N14_1.mem_closure_half_of_im (by simp)) (nchart_inj S.hq)

theorem ΦD_ne_pole {Y : Sph} (hY : Y ∈ closure half) (hne : Y ≠ pole) : ΦD p q ρ γ Y ≠ pole := by
  intro h
  have h1 := (ΦD_spec S hY).2
  rw [h, ← nchart_last S] at h1
  have h2 : nchart p (lensSph ρ γ pole) = nchart p pole := by rw [lensSph_pole S.hL]
  have h3 := h2.trans h1
  exact hne (injOn_lensSph S.hL hY N17_2Chart.pole_mem (nchart_inj S.hp (mapsTo_lensSph S.hL hY)
    (mapsTo_lensSph S.hL N17_2Chart.pole_mem) h3.symm))

theorem ΦD_pt {z : ℂ} (hz : 0 ≤ z.im) : ΦD p q ρ γ (pt z) = pt (fD p q ρ γ z) :=
  (pt_value_of_ne (ΦD_ne_pole S (N14_1.mem_closure_half_of_im hz) (OnePoint.coe_ne_infty z))).symm

theorem fD_eq {t : ℂ} (ht : t ∈ QuantumZipper.H) : fD p q ρ γ t = ntrans p q (lensF ρ γ t) := by
  show value (InverseOn (nchart q) (closure half) (nchart p (lensSph ρ γ (pt t)))) = _
  rw [lensSph_pt_H S.hL ht]
  rfl

theorem lensF_shared {t : ℂ} (ht : t ∈ QuantumZipper.H) : lensF ρ γ t ∈ sharedSet p q :=
  ⟨lensF_mem_H S.hL ht, lens_shared S t ht⟩

theorem fD_maps : MapsTo (fD p q ρ γ) QuantumZipper.H QuantumZipper.H := fun t ht => by
  rw [fD_eq S ht]
  exact ntrans_mem_H S.hp S.hq S.sides (lensF_shared S ht)

theorem fD_hasDerivAt {t : ℂ} (ht : t ∈ QuantumZipper.H) :
    ∃ D : ℂ, HasDerivAt (fD p q ρ γ) D t ∧ ArgOf (aD p q ρ γ t) D := by
  obtain ⟨D1, hD1, hA1⟩ := ntrans_hasDerivAt S.hp S.hq S.sides (lensF_shared S ht)
  have hF : HasDerivAt (lensF ρ γ) (deriv (lensF ρ γ) t) t :=
    ((differentiableOn_lensF S.hL).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds ht)).hasDerivAt
  have hA2 := (lift_lensF S.hL).2 t ht
  have hev : fD p q ρ γ =ᶠ[𝓝 t] fun t => ntrans p q (lensF ρ γ t) :=
    Filter.eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds ht) fun _ h => fD_eq S h
  refine ⟨D1 * deriv (lensF ρ γ) t, (hD1.comp t hF).congr_of_eventuallyEq hev, ?_⟩
  have h := N4_5X.argOf_mul hA1 hA2
  unfold aD
  rw [fD_eq S ht]
  convert h using 1
  ring

theorem fD_diff : DifferentiableOn ℂ (fD p q ρ γ) QuantumZipper.H := fun t ht => by
  obtain ⟨D, hD, -⟩ := fD_hasDerivAt S ht
  exact hD.differentiableAt.differentiableWithinAt

theorem fD_lift : Lift QuantumZipper.H (fD p q ρ γ) (aD p q ρ γ) := by
  refine ⟨?_, fun t ht => ?_⟩
  · have h1 : ContinuousOn (lensA ρ γ) QuantumZipper.H := (lift_lensF S.hL).1
    have h2 : ContinuousOn (fun t => narg p (lensF ρ γ t)) QuantumZipper.H :=
      (narg_cont S.hp).comp (differentiableOn_lensF S.hL).continuousOn
        fun _ ht => lensF_mem_H S.hL ht
    have h3 : ContinuousOn (fun t => narg q (fD p q ρ γ t)) QuantumZipper.H :=
      (narg_cont S.hq).comp (fD_diff S).continuousOn fun _ ht => fD_maps S ht
    exact h1.add (h2.sub h3)
  · obtain ⟨D, hD, hA⟩ := fD_hasDerivAt S ht
    rw [hD.deriv]
    exact hA

theorem fD_cont : ContinuousOn (fD p q ρ γ) (QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) := by
  intro z hz
  have him := im_nonneg_of_mem hz
  have h1 : ContinuousWithinAt (ΦD p q ρ γ ∘ pt) {y : ℂ | 0 ≤ y.im} z :=
    continuousOn_comp_pt (ΦD_cont S) z him
  have h2 : ContinuousAt value (ΦD p q ρ γ (pt z)) := by
    rw [ΦD_pt S him]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact (ContinuousAt.comp_continuousWithinAt (x := z) h2 h1).mono fun y hy => im_nonneg_of_mem hy

theorem fD_inj : InjOn (fD p q ρ γ) (QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :=
  fun z hz w hw he => by
    have hz' := im_nonneg_of_mem hz
    have hw' := im_nonneg_of_mem hw
    have h := (ΦD_pt S hz').trans ((congrArg pt he).trans (ΦD_pt S hw').symm)
    exact OnePoint.coe_injective (ΦD_inj S (N14_1.mem_closure_half_of_im hz')
      (N14_1.mem_closure_half_of_im hw') h)

/-- The real points of the lens go to real points with matching signs. -/
theorem ΦD_real {x : ℝ} (hx : x ∈ lensI ρ γ) :
    ∃ r : ℝ, ΦD p q ρ γ (realPt x) = realPt r ∧ (0 < x → 0 < r) ∧ (x < 0 → r < 0) ∧
      (x = 0 → r = 0) ∧ nchart q (realPt r) = nchart p (realPt (lensR ρ γ x)) := by
  have hL := S.hL
  have hY := N2_9.realPt_mem_closure_half x
  obtain ⟨hmem, he⟩ := ΦD_spec S hY
  have hl : lensSph ρ γ (realPt x) = realPt (lensR ρ γ x) := by
    show lensSph ρ γ (pt (x : ℂ)) = pt ((lensR ρ γ x : ℝ) : ℂ)
    rw [lensSph_pt_real hL hx, lensF_ofReal hL hx]
  rw [hl] at he
  rcases lt_trichotomy x 0 with h | h | h
  · have hn := lensR_neg hL hx h
    have ha := nchart_arc S.hp hn
    have hnm : nchart p (realPt (lensR ρ γ x)) ∉ c.run '' Icc E.a E.b := fun hm =>
      S.hav x (Or.inr ⟨x, hx, rfl⟩) (by
        rw [lensF_ofReal hL hx]
        exact (show (0 : ℝ) ≤ ((lensR ρ γ x : ℝ) : ℂ).im ∧
          nchart p (pt ((lensR ρ γ x : ℝ) : ℂ)) ∈ midSet E from ⟨by simp, Or.inl hm⟩))
    have ha' := arc_shared S ha hnm
    rw [← he] at ha'
    obtain ⟨r, hr, hre⟩ := real_of_arc S.hd.1 S.hq hmem ha'
    refine ⟨r, hre, fun h' => absurd h' (by linarith), fun _ => hr, fun h' => absurd h' (by linarith),
      ?_⟩
    rw [← hre]
    exact he
  · subst h
    refine ⟨0, ?_, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _),
      fun _ => rfl, ?_⟩
    · rw [realPt_zero']
      exact ΦD_zero S
    · rw [lensR_zero hL, realPt_zero']
      exact (nchart_first S).symm
  · have hpos := lensR_pos hL h
    have hb := nchart_base (p := p) hpos
    rw [base_eq E S.hc S.hd S.hp S.hps S.hpa S.hpb S.hq S.hqs S.hqu S.hqv, ← he] at hb
    obtain ⟨r, hr, hre⟩ := real_of_base S.hd.1 S.hq hmem hb
    refine ⟨r, hre, fun _ => hr, fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith),
      ?_⟩
    rw [← hre]
    exact he

theorem fD_real {x : ℝ} (hx : x ∈ lensI ρ γ) :
    ∃ r : ℝ, fD p q ρ γ x = r ∧ (0 < x → 0 < r) ∧ (x < 0 → r < 0) ∧ (x = 0 → r = 0) ∧
      nchart q (realPt r) = nchart p (realPt (lensR ρ γ x)) := by
  obtain ⟨r, hre, h1, h2, h3, h4⟩ := ΦD_real S hx
  refine ⟨r, ?_, h1, h2, h3, h4⟩
  show value (ΦD p q ρ γ (realPt x)) = _
  rw [hre]
  rfl

theorem fD_im {x : ℝ} (hx : x ∈ lensI ρ γ) : (fD p q ρ γ x).im = 0 := by
  obtain ⟨r, hr, -⟩ := fD_real S hx
  rw [hr]
  simp

theorem fD_re_cont : ContinuousOn (fun x : ℝ => (fD p q ρ γ x).re) (lensI ρ γ) :=
  Complex.continuous_re.comp_continuousOn ((fD_cont S).comp Complex.continuous_ofReal.continuousOn
    fun x hx => Or.inr ⟨x, hx, rfl⟩)

theorem fD_mono : StrictMonoOn (fun x : ℝ => (fD p q ρ γ x).re) (lensI ρ γ) := by
  have hL := S.hL
  have hsq := lA_sq_lt_one hL
  have hsq0 := sq_nonneg (lA ρ γ)
  have hsm : ∀ {J : Set ℝ}, Convex ℝ J → J ⊆ lensI ρ γ →
      StrictMonoOn (fun x : ℝ => (fD p q ρ γ x).re) J := fun hJ hJI =>
    strictMonoOn_re isOpen_lensI (fD_cont S) (fD_diff S) (fun x hx => fD_im S hx) (fD_maps S)
      ((fD_inj S).mono subset_union_left) hJ hJI
  have hnear := hsm (convex_Ioi (-(lA ρ γ ^ 2))) fun x hx => mem_lensI_iff.2 (Or.inr hx)
  have hfar := hsm (convex_Iio (-1)) fun x hx => mem_lensI_iff.2 (Or.inl hx)
  intro x hx y hy hxy
  rcases mem_lensI_iff.1 hx with hx' | hx' <;> rcases mem_lensI_iff.1 hy with hy' | hy'
  · exact hfar hx' hy' hxy
  · obtain ⟨rx, hrx, -, hrx2, -⟩ := fD_real S hx
    obtain ⟨ry, hry, hry1, hry2, hry3, -⟩ := fD_real S hy
    show (fD p q ρ γ x).re < (fD p q ρ γ y).re
    rw [hrx, hry, Complex.ofReal_re, Complex.ofReal_re]
    have hrxn := hrx2 (by linarith)
    rcases lt_trichotomy y 0 with h | h | h
    · by_contra hle
      push Not at hle
      have h0I : (0 : ℝ) ∈ lensI ρ γ := nonneg_mem_lensI hL le_rfl
      obtain ⟨r0, hr0, -, -, hr03, -⟩ := fD_real S h0I
      have hg0 : (fD p q ρ γ ((0 : ℝ) : ℂ)).re = 0 := by
        rw [hr0, hr03 rfl]
        simp
      have hgy : (fD p q ρ γ (y : ℂ)).re = ry := by
        rw [hry]
        simp
      have hIcc : Icc y 0 ⊆ lensI ρ γ := fun t ht => mem_lensI_iff.2 (Or.inr (by linarith [ht.1]))
      have hiv := intermediate_value_Icc h.le ((fD_re_cont S).mono hIcc)
      have hmem : rx ∈ Icc ((fun x : ℝ => (fD p q ρ γ x).re) y)
          ((fun x : ℝ => (fD p q ρ γ x).re) 0) := by
        show rx ∈ Icc (fD p q ρ γ (y : ℂ)).re (fD p q ρ γ ((0 : ℝ) : ℂ)).re
        rw [hgy, hg0]
        exact ⟨hle, hrxn.le⟩
      obtain ⟨y', hy', hy'e⟩ := hiv hmem
      have hfe : fD p q ρ γ y' = fD p q ρ γ x := by
        obtain ⟨r', hr', -⟩ := fD_real S (hIcc hy')
        have e : r' = rx := by
          have h' : (fD p q ρ γ (y' : ℂ)).re = rx := hy'e
          rw [hr', Complex.ofReal_re] at h'
          exact h'
        rw [hr', hrx, e]
      have := fD_inj S (Or.inr ⟨y', hIcc hy', rfl⟩) (Or.inr ⟨x, hx, rfl⟩) hfe
      have hyx : y' = x := Complex.ofReal_injective this
      linarith [hy'.1]
    · linarith [hry3 h]
    · linarith [hry1 h]
  · exfalso
    linarith
  · exact hnear hx' hy' hxy

theorem aD_base {x : ℝ} (hx : 0 < x) :
    Tendsto (aD p q ρ γ) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  have hL := S.hL
  have hxI := nonneg_mem_lensI hL hx.le
  have h1 := tendsto_lensA hL hxI
  have hF : Tendsto (lensF ρ γ) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] ((lensR ρ γ x : ℝ) : ℂ)) := by
    rw [← lensF_ofReal hL hxI]
    exact tendsto_nhdsWithin_iff.2 ⟨(continuousAt_lensF_real hL hxI).tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ ht => lensF_mem_H hL ht⟩
  have h2 := (narg_lim S.hp (lensR_pos hL hx)).comp hF
  obtain ⟨r, hr, hr1, -⟩ := fD_real S hxI
  have hfd : Tendsto (fD p q ρ γ) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] (r : ℂ)) := by
    rw [← hr]
    exact tendsto_nhdsWithin_iff.2 ⟨((fD_cont S _ (Or.inr ⟨x, hxI, rfl⟩)).mono
      subset_union_left).tendsto, eventually_nhdsWithin_of_forall fun _ ht => fD_maps S ht⟩
  have h3 := (narg_lim S.hq (hr1 hx)).comp hfd
  have h := h1.add (h2.sub h3)
  simp only [sub_self, add_zero] at h
  exact h

theorem fD_inf (R : ℝ) : ∃ R1 : ℝ, ∀ z ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ,
    R1 < ‖z‖ → R < ‖fD p q ρ γ z‖ := by
  have hT : IsClosed ((fun z : ℂ => pt z) '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed
  have hpT : ΦD p q ρ γ pole ∉ (fun z : ℂ => pt z) '' closedBall 0 R := by
    rw [ΦD_pole S]
    rintro ⟨z, -, h⟩
    exact OnePoint.coe_ne_infty z h
  obtain ⟨R1, hR1⟩ := far_escape_bar (ΦD_cont S _ N17_2Chart.pole_mem) hT hpT
  refine ⟨R1, fun z hz hzR => ?_⟩
  have him := im_nonneg_of_mem hz
  have h := hR1 z him hzR
  rw [ΦD_pt S him] at h
  by_contra hle
  push Not at hle
  exact h ⟨_, mem_closedBall_zero_iff.2 hle, rfl⟩

theorem fD_far :
    (∀ x : ℝ, x < -1 → Tendsto (aD p q ρ γ) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)) ∧
      ∃ R0 : ℝ, ∀ ζ ∈ QuantumZipper.H, R0 < ‖ζ‖ → |aD p q ρ γ ζ| ≤ 7 * π := by
  have hL := S.hL
  have hsq := lA_sq_lt_one hL
  have hsq0 := sq_nonneg (lA ρ γ)
  refine far_turn isOpen_lensI (fD_cont S) (fD_diff S) (fun x hx => fD_im S hx) (fD_maps S)
    ((fD_inj S).mono subset_union_left) (fD_lift S) (fun x hx => mem_lensI_iff.2 (Or.inl hx))
    (fun x hx => mem_lensI_iff.2 (Or.inr (by linarith))) (fD_inf S) (fun x hx => ?_)
    (fun x hx => ?_) fun x hx => aD_base S (by linarith)
  · obtain ⟨r, hr, h1, -⟩ := fD_real S (mem_lensI_iff.2 (Or.inr (by linarith)))
    rw [hr, Complex.ofReal_re]
    exact h1 (by linarith)
  · obtain ⟨r, hr, -, h2, -⟩ := fD_real S (mem_lensI_iff.2 (Or.inl hx))
    rw [hr, Complex.ofReal_re]
    exact h2 (by linarith)

theorem aD_lim {x : ℝ} (hx : x ∈ lensI ρ γ) :
    Tendsto (aD p q ρ γ) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  have hL := S.hL
  have hreg : ∀ y ∈ lensI ρ γ, TurnRegular (fD p q ρ γ) (aD p q ρ γ) y := fun y hy =>
    turnRegular_of isOpen_lensI (fD_cont S) (fD_diff S) (fun x hx => fD_im S hx) (fD_maps S)
      ((fD_inj S).mono subset_union_left) (fD_lift S) hy
  rcases mem_lensI_iff.1 hx with h | h
  · exact (fD_far S).1 x h
  · have hsq0 := sq_nonneg (lA ρ γ)
    have hsub : ∀ y ∈ Ioo (-(lA ρ γ ^ 2)) (max x 1 + 1), y ∈ lensI ρ γ := fun y hy =>
      mem_lensI_iff.2 (Or.inr hy.1)
    have h1 : (1 : ℝ) ∈ Ioo (-(lA ρ γ ^ 2)) (max x 1 + 1) :=
      ⟨by linarith, by linarith [le_max_right x 1]⟩
    exact anchored_turn (fun y hy => hreg y (hsub y hy)) h1 (aD_base S one_pos) x
      ⟨h, by linarith [le_max_left x 1]⟩

omit S in
theorem tgt_marks_nonneg {b : ℝ} {l : Marks} (hl : ∀ m ∈ l, 0 ≤ m.1) {x : ℝ}
    (hx : x ∈ (tgtWord b l).marks) : 0 ≤ x := by
  rcases (N7_1H.mem_marks _ _).1 hx with h0 | ⟨m, hm, he⟩ | ⟨m, hm, he⟩
  · rw [h0]
  · have e : m = (0, b) := List.mem_singleton.1 hm
    rw [← he, e]
  · rw [← he]
    exact hl m hm

/-- **The auxiliary chart read in the second pocket.** -/
def chartD (b : ℝ) (lC lD : Marks) (hlC : ∀ m ∈ lC, 0 ≤ m.1) (hlD : ∀ m ∈ lD, 0 ≤ m.1)
    (hmk : ∀ y r : ℝ, 0 < y → 0 < r → nchart q (realPt r) = nchart p (realPt y) →
      r ∈ (tgtWord b lD).marks → y ∈ (tgtWord b lC).marks)
    (hcm : ∀ y r : ℝ, 0 < y → 0 < r → nchart q (realPt r) = nchart p (realPt y) →
      (tgtWord b lC).cum .right y = (tgtWord b lD).cum .right r) :
    MatchChart (auxWord ρ γ b lC) (tgtWord b lD) where
  Φ := ΦD p q ρ γ
  f := fD p q ρ γ
  a := aD p q ρ γ
  W := lensWin
  I := lensI ρ γ
  W_sub := fun _ hz => hz
  I_open := isOpen_lensI
  collar := fun _ _ => ⟨1, one_pos, fun _ _ hz => hz⟩
  Φ_pt := fun _ hz => ΦD_pt S (im_nonneg_of_mem hz)
  cont := fD_cont S
  inj := fD_inj S
  diff := fD_diff S
  maps := fD_maps S
  real := fun _ hx => fD_im S hx
  mono := fD_mono S
  lift := fD_lift S
  arg_lim := fun _ hx => aD_lim S hx
  side := fun x hx s hs => by
    obtain ⟨r, hr, h1, h2, -⟩ := fD_real S hx
    rw [hr, Complex.ofReal_re]
    cases s
    · have h := h2 (neg_of_mem_left hs)
      show 0 < (-1) * r
      linarith
    · have h := h1 (pos_of_mem_right hs)
      show 0 < 1 * r
      linarith
  marks := fun x hx hxv hm => by
    obtain ⟨r, hr, h1, h2, -, hn⟩ := fD_real S hx
    rw [hr, Complex.ofReal_re] at hm
    rcases lt_trichotomy x 0 with h | h | h
    · have := tgt_marks_nonneg hlD hm
      linarith [h2 h]
    · exact hxv ((N7_1H.mem_marks _ _).2 (Or.inl h))
    · have hC : (lensF ρ γ x).re ∉ (tgtWord b lC).marks := (lensChart S.hL b lC hlC).marks x hx hxv
      apply hC
      rw [lensF_ofReal S.hL hx, Complex.ofReal_re]
      exact hmk (lensR ρ γ x) r (lensR_pos S.hL h) (h1 h) hn hm
  cum := fun x hx s hs => by
    obtain ⟨r, hr, h1, -, -, hn⟩ := fD_real S hx
    have hC : (auxWord ρ γ b lC).cum s |x| = (tgtWord b lC).cum s |(lensF ρ γ x).re| :=
      (lensChart S.hL b lC hlC).cum x hx s hs
    rw [hC, hr, lensF_ofReal S.hL hx, Complex.ofReal_re, Complex.ofReal_re]
    cases s
    · rw [tgt_cum_left (abs_nonneg _), tgt_cum_left (abs_nonneg _)]
    · have h := pos_of_mem_right hs
      rw [abs_of_pos (lensR_pos S.hL h), abs_of_pos (h1 h)]
      exact hcm (lensR ρ γ x) r (lensR_pos S.hL h) (h1 h) hn

end Setup

/-- The comparison for any matching chart from the auxiliary word. -/
theorem aux_ac {ρ γ : ℝ} {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) (hL : LensOK ρ γ)
    {b : ℝ} (hb : -2 < b) {l : Marks} (hu : (tgtWord b l).legal) {w : Word} (hw : w.legal)
    (he : ∀ s, (auxWord ρ γ b l).cum s 0 = w.cum s 0) (M : MatchChart (auxWord ρ γ b l) w)
    (hI : M.I = lensI ρ γ) (hf0 : M.f 0 = 0) (hΦp : M.Φ pole = pole)
    (hΦc : ContinuousOn M.Φ (closure half)) (hWH : ∀ z ∈ QuantumZipper.H, z ∈ points M.W)
    {R0 B : ℝ} (hfarA : ∀ ζ ∈ points M.W, R0 < ‖ζ‖ → |M.a ζ| ≤ B)
    (hfarF : ∀ K ⊆ QuantumZipper.H, IsCompact K → ∃ R1, ∀ ζ ∈ points M.W, R1 < ‖ζ‖ → M.f ζ ∉ K) :
    (chordal k (auxWord ρ γ b l)).map (fun c : Curve => c.map M.Φ) ≪ chordal k w := by
  have hv := auxWord_legal hL hb hu
  have hsq := lA_sq_lt_one hL
  have hsq0 := sq_nonneg (lA ρ γ)
  have hA2 : 0 < lA ρ γ ^ 2 := pow_pos (lA_pos hL) 2
  refine chordal_map_ac hk h41 hv hw (N5_2.ready_of_legal hv) (N5_2.ready_of_legal hw)
    he M hf0 hΦp hΦc hWH (a := -1) (b := -(lA ρ γ ^ 2)) (by linarith) (by linarith)
    ((N7_1H.mem_marks _ _).2 (Or.inr (Or.inl ⟨(-1, b), by simp [auxWord], rfl⟩)))
    ((N7_1H.mem_marks _ _).2 (Or.inr (Or.inl ⟨(-(lA ρ γ ^ 2), -b), by simp [auxWord], rfl⟩)))
    (fun x hx => ?_) (fun m hm => ?_) (fun x hx => ?_) hfarA hfarF
  · have h0 : x < 0 := by linarith [hx.2]
    rw [aux_cum_left (abs_nonneg _), abs_of_neg h0, if_pos (by linarith [hx.2]),
      if_neg (by linarith [hx.1])]
    ring
  · rcases aux_left_mem hm with rfl | rfl | rfl
    · norm_num
    · show -1 ≤ -(lA ρ γ ^ 2)
      linarith
    · exact le_rfl
  · rw [hI]
    exact hx

section Setup2
variable {s : Side} {c d : Curve} {E : EndsData s c d} {p q : Pocket} {ρ γ : ℝ}
  (S : LensSetup E p q ρ γ)
include S

/-- **The comparison in the second pocket.** -/
theorem lensD_ac {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) {b : ℝ} (hb : -2 < b)
    {lC lD : Marks} (hu : (tgtWord b lC).legal) (huD : (tgtWord b lD).legal)
    (hc0 : (tgtWord b lC).cum .right 0 = (tgtWord b lD).cum .right 0)
    (hmk : ∀ y r : ℝ, 0 < y → 0 < r → nchart q (realPt r) = nchart p (realPt y) →
      r ∈ (tgtWord b lD).marks → y ∈ (tgtWord b lC).marks)
    (hcm : ∀ y r : ℝ, 0 < y → 0 < r → nchart q (realPt r) = nchart p (realPt y) →
      (tgtWord b lC).cum .right y = (tgtWord b lD).cum .right r) :
    (chordal k (auxWord ρ γ b lC)).map (fun c : Curve => c.map (ΦD p q ρ γ)) ≪
      chordal k (tgtWord b lD) := by
  have hL := S.hL
  have hlC : ∀ m ∈ lC, 0 ≤ m.1 := ((N7_1K.ordered_iff _).1 hu.1).2.2
  have hlD : ∀ m ∈ lD, 0 ≤ m.1 := ((N7_1K.ordered_iff _).1 huD.1).2.2
  obtain ⟨-, R0, hR0⟩ := fD_far S
  have hsq := lA_sq_lt_one hL
  have hA2 : 0 < lA ρ γ ^ 2 := pow_pos (lA_pos hL) 2
  refine aux_ac hk h41 hL hb hu huD (fun s => ?_) (chartD S b lC lD hlC hlD hmk hcm) rfl ?_
    (ΦD_pole S) (ΦD_cont S) (fun _ hz => hz) (R0 := R0) (B := 7 * π) (fun ζ hζ hR => hR0 ζ hζ hR)
    (fun K _ hK => far_escape (ΦD_cont S _ N17_2Chart.pole_mem) (ΦD_pole S)
      (fun ζ hζ => ΦD_pt S (le_of_lt (show (0 : ℝ) < ζ.im from hζ))) hK)
  · cases s
    · rw [aux_cum_left le_rfl, tgt_cum_left le_rfl, if_neg (by linarith), if_neg (by norm_num)]
      ring
    · rw [aux_cum_right hL hlC le_rfl, lensR_zero hL]
      exact hc0
  · show fD p q ρ γ 0 = 0
    obtain ⟨r, hr, -, -, h3, -⟩ := fD_real S (nonneg_mem_lensI hL le_rfl)
    have e : fD p q ρ γ 0 = fD p q ρ γ ((0 : ℝ) : ℂ) := by simp
    rw [e, hr, h3 rfl]
    simp

end Setup2

end IGBlueprint.Lib.N6_4
