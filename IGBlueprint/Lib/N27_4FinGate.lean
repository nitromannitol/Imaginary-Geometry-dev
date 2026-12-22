import IGBlueprint.Lib.N27_4FinFlat
import IGBlueprint.Lib.N27_3FinView
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.GateLines
import InteractingSLE.Spec.Supplement.SBTail2Induction
import InteractingSLE.Spec.Supplement.S9BTransfer

/-!
# Node 27.4: order, side and signed height at a contact

Deterministic part. Two passages ride on two paths with ordered proper completions. At every
contact the incoming passage stays on its side, the signed height is the difference of the offsets
(no extra turn), and there is no common outgoing piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.Supp9B IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- A passage on `(0,1)` that runs along a path before its lifetime, principal from its start. -/
structure Rides (a : Passage) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (τ : ℝ → ℝ≥0) : Prop where
  I : a.I = Ioo 0 1
  mono : StrictMonoOn τ (Ico 0 1)
  cont : ContinuousOn τ (Ico 0 1)
  zero : τ 0 = 0
  lt : ∀ u ∈ Ico (0 : ℝ) 1, (τ u : ℝ≥0∞) < ζ
  surj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ u ∈ Ico (0 : ℝ) 1, τ u = t
  pos : ∀ u ∈ Ico (0 : ℝ) 1, a.pos u = Γ (τ u)
  path : ContinuousOn Γ {t | (t : ℝ≥0∞) < ζ}
  inj : InjOn Γ {t | (t : ℝ≥0∞) < ζ}
  sec : liftedSecants (Ico 0 1) a.pos a.arg
  start : ∀ t ∈ Ioo (0 : ℝ) 1, a.arg 0 t = (a.pos t - a.pos 0).arg

namespace Rides

variable {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0}

theorem posCont (h : Rides a Γ ζ τ) : ContinuousOn a.pos (Ico 0 1) :=
  (h.path.comp h.cont fun u hu => h.lt u hu).congr h.pos

theorem posInj (h : Rides a Γ ζ τ) : InjOn a.pos (Ico 0 1) := by
  intro u hu v hv huv
  rw [h.pos u hu, h.pos v hv] at huv
  exact h.mono.injOn hu hv (h.inj (h.lt u hu) (h.lt v hv) huv)

theorem localArc (h : Rides a Γ ζ τ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : a.localArc s := by
  obtain ⟨d, hd, hsub⟩ : ∃ d > 0, Icc (s - d) (s + d) ⊆ Ioo (0 : ℝ) 1 := by
    refine ⟨min s (1 - s) / 2, half_pos (lt_min hs.1 (by linarith [hs.2])), fun x hx => ?_⟩
    have h1 := min_le_left s (1 - s)
    have h2 := min_le_right s (1 - s)
    have h3 : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub' := hsub.trans Ioo_subset_Ico_self
  exact ⟨d, hd, by rw [h.I]; exact hsub, h.posCont.mono hsub', h.posInj.mono hsub',
    h.sec.1.mono fun p hp => ⟨hsub' hp.1, hsub' hp.2.1, hp.2.2⟩,
    fun p hp => h.sec.2 p ⟨hsub' hp.1, hsub' hp.2.1, hp.2.2⟩⟩

end Rides

/-- Two proper curves from real seeds, the second one on the side `e` of the first. -/
structure Lined (e : Side) (γ δ : ℝ≥0 → ℂ) : Prop where
  left : IsProperCurve γ
  right : IsProperCurve δ
  real : (γ 0).im = 0
  real' : (δ 0).im = 0
  side : 0 < e.sign * ((δ 0).re - (γ 0).re)
  sub : range δ ⊆ e.select (closedLeftSide γ) (closedRightSide γ)

section Core

variable {e : Side} {γ δ : ℝ≥0 → ℂ} {f : Flattening}

theorem sign_left' : Side.left.sign = -1 := rfl
theorem sign_right' : Side.right.sign = 1 := rfl

/-- The side `e` of the straightened line. -/
theorem side_im (h1 : ∀ t : ℝ, (f.F (seedLine γ t)).im = 0) (h0 : (γ 0).im = 0)
    (hL : ∀ z ∈ leftSide γ, 0 < (f.F z).im) (hR : ∀ z ∈ rightSide γ, (f.F z).im < 0) {z : ℂ}
    (hz : z ∈ e.select (closedLeftSide γ) (closedRightSide γ)) : 0 ≤ -(e.sign * (f.F z).im) := by
  have hS : z ∈ seedRayClosure γ → (f.F z).im = 0 := fun h => by
    obtain ⟨t, rfl⟩ := seedLine_surj h0 h
    exact h1 t
  cases e
  · rcases hz with hz | hz
    · rw [sign_left']; linarith [hL z hz]
    · rw [hS hz]; simp
  · rcases hz with hz | hz
    · rw [sign_right']; linarith [hR z hz]
    · rw [hS hz]; simp

theorem halfArg_pos (e : Side) {z : ℂ} (h0 : z.im = 0) (h : 0 < z.re) : Flattening.halfArg e z = 0 := by
  cases e
  · show -(star z).arg = 0
    rw [arg_star_pos h0 h, neg_zero]
  · exact arg_pos' h0 h

/-- The principal argument of the closed half plane on side `e`, along a connected set. -/
theorem half_const {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) {A : X → ℝ}
    {G : X → ℂ} (hA : ContinuousOn A U) (hG : ∀ u ∈ U, ArgOf (A u) (G u))
    (him : ∀ u ∈ U, 0 ≤ e.sign * (G u).im) {u v : X} (hu : u ∈ U) (hv : v ∈ U) :
    A u - Flattening.halfArg e (G u) = A v - Flattening.halfArg e (G v) := by
  cases e
  · have := lower_arg hU hA hG (fun w hw => by have := him w hw; rw [sign_left'] at this; linarith) hu hv
    show A u - -(star (G u)).arg = A v - -(star (G v)).arg
    linarith
  · exact upper_arg hU hA hG (fun w hw => by have := him w hw; rw [sign_right'] at this; linarith) hu hv

end Core

/-- **Side and signed height at a contact.** -/
theorem signed_of_lined {e : Side} {γ δ Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0} {a b : Passage}
    (h : Lined e γ δ) (ha : Rides a Γ ζ τ) (hb : Rides b Δ ξ σ) {A C : ℝ≥0}
    (hγ : ∀ t ≤ A, γ t = Γ t) (hδ : ∀ t ≤ C, δ t = Δ t) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hsA : τ s < A) (htC : σ t < C) (hst : a.pos s = b.pos t)
    (hH : 0 < (a.pos s).im) (hno : ∀ v₁ v₂ : ℝ≥0, v₁ < v₂ → v₂ ≤ C → ¬ Δ '' Ioo v₁ v₂ ⊆ Γ '' Icc 0 A)
    (k : ℝ) : a.onSide b s t e ∧ a.signed b k s t e (b.offset - a.offset) := by
  obtain ⟨f, hP, hline, hmono, hL, hR⟩ := exists_flat h.left h.real
  set q := a.pos s with hq
  have hpair : a.pairedAt b s t := ⟨ha.localArc hs, hb.localArc ht, hst⟩
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  -- the receiver on the real line
  have hposa : ∀ u ∈ Ico (0 : ℝ) 1, τ u ≤ A → a.pos u = seedLine γ (τ u) := fun u hu hA => by
    rw [seedLine_coe, hγ _ hA, ha.pos u hu]
  have hposb : ∀ u ∈ Ico (0 : ℝ) 1, σ u ≤ C → b.pos u = δ (σ u) := fun u hu hC => by
    rw [hδ _ hC, hb.pos u hu]
  have hima : ∀ u ∈ Ico (0 : ℝ) 1, τ u ≤ A → (f.F (a.pos u)).im = 0 := fun u hu hA => by
    rw [hposa u hu hA]; exact hline _
  have himq : (f.F q).im = 0 := hima s hs' hsA.le
  have himb : ∀ u ∈ Ico (0 : ℝ) 1, σ u ≤ C → 0 ≤ -(e.sign * (f.F (b.pos u)).im) := fun u hu hC => by
    rw [hposb u hu hC]
    exact side_im hline h.real hL hR (h.sub ⟨_, rfl⟩)
  -- the flattening centred at the contact
  let g : Flattening := ⟨f.F.trans (Homeomorph.addRight (-f.F q)), f.L⟩
  have hg : ∀ z, g.F z = f.F z - f.F q := fun z => (sub_eq_add_neg _ _).symm
  have hgP : PairLift univ g.F g.L := ⟨hP.1, fun z hz w hw hzw => by
    have := hP.2 z hz w hw hzw
    rwa [hg, hg, sub_sub_sub_cancel_right]⟩
  have hsn : ∀ᶠ u in 𝓝 s, u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hs.1 hs.2
  have htn : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
  have hτs : ∀ᶠ u in 𝓝 s, u ∈ Ioo (0 : ℝ) 1 ∧ τ u < A :=
    hsn.and (((ha.cont.mono Ioo_subset_Ico_self).continuousAt
      (Ioo_mem_nhds hs.1 hs.2)).eventually_lt continuousAt_const hsA)
  have hσt : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 ∧ σ u < C :=
    htn.and (((hb.cont.mono Ioo_subset_Ico_self).continuousAt
      (Ioo_mem_nhds ht.1 ht.2)).eventually_lt continuousAt_const htC)
  have hstraight : g.straight a s := by
    refine ⟨hgP, by rw [hg, sub_self], _, hτs, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · have h1 := hmono (NNReal.coe_lt_coe.2 (ha.mono ⟨hu.1.1.le, hu.1.2⟩ ⟨hv.1.1.le, hv.1.2⟩ huv))
      simp only [hg, Complex.sub_re]
      rw [hposa u ⟨hu.1.1.le, hu.1.2⟩ hu.2.le, hposa v ⟨hv.1.1.le, hv.1.2⟩ hv.2.le]
      simpa using h1
    · rw [hg, Complex.sub_im, himq, hima u ⟨hu.1.1.le, hu.1.2⟩ hu.2.le, sub_zero]
  have hheight : ∀ u ∈ Ico (0 : ℝ) 1, σ u ≤ C → 0 ≤ g.height e b u := fun u hu hC => by
    have := himb u hu hC
    unfold Flattening.height
    rw [hg, Complex.sub_im, himq, sub_zero]
    linarith
  have hon : ∀ᶠ u in 𝓝 t, 0 ≤ g.height e b u := by
    filter_upwards [hσt] with u hu
    exact hheight u ⟨hu.1.1.le, hu.1.2⟩ hu.2.le
  refine ⟨⟨hpair, g, hstraight, hon⟩, hpair, g, hstraight, ⟨nhdsWithin_le_nhds hon, ?_⟩, ?_⟩
  · -- off the receiver at some times before the contact
    intro hcon
    -- near the contact point the completed receiver is the receiver itself
    have hfar : ∀ᶠ z in 𝓝 q, z ∉ γ '' Ici A := by
      refine (isClosed_image h.left isClosed_Ici).isOpen_compl.mem_nhds ?_
      rintro ⟨r, hr, hrq⟩
      have : γ r = γ (τ s) := by
        rw [hrq, hq, hposa s hs' hsA.le, seedLine_coe]
      have := h.left.2.1 this
      rw [this] at hr
      exact absurd hsA (not_lt.2 hr)
    have hbc : ContinuousAt b.pos t := (hb.posCont.mono Ioo_subset_Ico_self).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hfar' : ∀ᶠ u in 𝓝 t, b.pos u ∉ γ '' Ici A := by
      have : Tendsto b.pos (𝓝 t) (𝓝 q) := by rw [hst]; exact hbc
      exact this.eventually hfar
    have hall : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (0 : ℝ) 1 ∧ σ u < C ∧ b.pos u ∈ Γ '' Icc 0 A := by
      filter_upwards [hcon, nhdsWithin_le_nhds hσt, nhdsWithin_le_nhds hfar'] with u h1 h2 h3
      refine ⟨h2.1, h2.2, ?_⟩
      have hu : u ∈ Ico (0 : ℝ) 1 := ⟨h2.1.1.le, h2.1.2⟩
      have h4 : (f.F (b.pos u)).im = 0 := by
        have h5 := hheight u hu h2.2.le
        have h6 : g.height e b u = 0 := le_antisymm (not_lt.1 h1) h5
        unfold Flattening.height at h6
        rw [hg, Complex.sub_im, himq, sub_zero] at h6
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact absurd (neg_eq_zero.1 h7) (sign_ne e)
        · exact h7
      have h5 : b.pos u ∈ seedRayClosure γ := by
        by_contra h6
        have : b.pos u ∈ leftSide γ ∪ rightSide γ := by
          rw [← compl_seedRayClosure_eq h.left h.real]; exact h6
        rcases this with h7 | h7
        · linarith [hL _ h7]
        · linarith [hR _ h7]
      have h6 : b.pos u ∈ range γ := by
        rcases h5 with h7 | ⟨h7, h8⟩
        · exact h7
        · have h9 : 0 ≤ (b.pos u).im := by rw [hposb u hu h2.2.le]; exact h.right.2.2.1 _
          rw [h.real] at h8
          exact ⟨0, Complex.ext h7.symm (by rw [h.real]; exact le_antisymm h9 h8)⟩
      obtain ⟨r, hr⟩ := h6
      have hrA : r < A := by
        by_contra hrA
        exact h3 ⟨r, not_lt.1 hrA, hr⟩
      exact ⟨r, ⟨zero_le, hrA.le⟩, by rw [← hγ r hrA.le, hr]⟩
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (by linarith [ht.1] : t - 1 < t)).1 hall
    set l' := max l 0 with hl'
    have hl't : l' < t := max_lt hl ht.1
    have hl'1 : l' ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _, hl't.trans ht.2⟩
    refine hno (σ l') (σ t) (hb.mono hl'1 ht' hl't) htC.le ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hb.surj v (((ENNReal.coe_lt_coe.2 hv.2)).trans (hb.lt t ht'))
    have h1 : l' < u := (hb.mono.lt_iff_lt hl'1 hu).1 hv.1
    have h2 : u < t := (hb.mono.lt_iff_lt hu ht').1 hv.2
    have h3 := (hsub ⟨(le_max_left _ _).trans_lt h1, h2⟩).2.2
    rwa [hb.pos u hu] at h3
  -- the turns of the receiver
  obtain ⟨s₁, hs₁, hss₁⟩ : ∃ s₁, (s₁ ∈ Ioo (0 : ℝ) 1 ∧ τ s₁ < A) ∧ s < s₁ :=
    ((hτs.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi s))).exists
  have hK : Icc 0 s₁ ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hs₁.1.2⟩
  have hKA : ∀ u ∈ Icc 0 s₁, τ u ≤ A := fun u hu =>
    ((ha.mono.le_iff_le (hK hu) (hK ⟨hs₁.1.1.le, le_rfl⟩)).2 hu.2).trans hs₁.2.le
  set X : ℝ × ℝ → ℝ := fun p => a.arg p.1 p.2 + f.L (a.pos p.1) (a.pos p.2) with hX
  have hapc : ContinuousOn a.pos (Icc 0 s₁) := ha.posCont.mono hK
  have hXarg : ∀ p ∈ secantDomain (Icc 0 s₁), ArgOf (X p) (f.F (a.pos p.2) - f.F (a.pos p.1)) := fun p hp =>
    pairLift_add hP (mem_univ _) (mem_univ _) (ha.sec.2 p ⟨hK hp.1, hK hp.2.1, hp.2.2⟩)
  have hXc : ContinuousOn X (secantDomain (Icc 0 s₁)) := by
    refine (ha.sec.1.mono fun p hp => ⟨hK hp.1, hK hp.2.1, hp.2.2⟩).add
      (hP.1.comp (f := fun p : ℝ × ℝ => (a.pos p.1, a.pos p.2)) ?_ ?_)
    · exact (hapc.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hapc.comp continuousOn_snd fun p hp => hp.2.1)
    · exact fun p hp => ⟨mem_univ _, mem_univ _, fun he =>
        hp.2.2.ne (ha.posInj (hK hp.1) (hK hp.2.1) he)⟩
  have hXim : ∀ p ∈ secantDomain (Icc 0 s₁), (f.F (a.pos p.2) - f.F (a.pos p.1)).im = 0 := fun p hp => by
    rw [Complex.sub_im, hima _ (hK hp.1) (hKA _ hp.1), hima _ (hK hp.2.1) (hKA _ hp.2.1), sub_zero]
  have hXre : ∀ p ∈ secantDomain (Icc 0 s₁), 0 < (f.F (a.pos p.2) - f.F (a.pos p.1)).re := fun p hp => by
    rw [Complex.sub_re, sub_pos, hposa _ (hK hp.1) (hKA _ hp.1), hposa _ (hK hp.2.1) (hKA _ hp.2.1)]
    exact hmono (NNReal.coe_lt_coe.2 (ha.mono (hK hp.1) (hK hp.2.1) hp.2.2))
  have hX0s : ((0 : ℝ), s) ∈ secantDomain (Icc 0 s₁) :=
    ⟨⟨le_rfl, hs₁.1.1.le⟩, ⟨hs.1.le, hss₁.le⟩, hs.1⟩
  have hXconst : ∀ p ∈ secantDomain (Icc 0 s₁), X p = X (0, s) := fun p hp => by
    have := half_const (e := e) (triangle_preconnected _ (convex_Icc _ _)) hXc hXarg
      (fun p hp => by rw [hXim p hp, mul_zero]) hp hX0s
    rwa [halfArg_pos e (hXim p hp) (hXre p hp), halfArg_pos e (hXim _ hX0s) (hXre _ hX0s), sub_zero,
      sub_zero] at this
  obtain ⟨m, hm⟩ : ∃ m : ℤ, X (0, s) = m * fullTurn := by
    have h1 := hXarg _ hX0s
    have h2 : ArgOf 0 (f.F (a.pos s) - f.F (a.pos 0)) := by
      have h3 : f.F (a.pos s) - f.F (a.pos 0) = (((f.F (a.pos s) - f.F (a.pos 0)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simpa using hXim _ hX0s)
      rw [h3]; exact argOf_of_pos (hXre _ hX0s)
    obtain ⟨m, hm⟩ := argOf_diff h1 h2
    exact ⟨m, by rw [sub_zero] at hm; exact hm⟩
  -- the starts
  have h0I : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have ha0 : a.pos 0 = γ 0 := by rw [hposa 0 h0I (by rw [ha.zero]; exact zero_le), ha.zero, seedLine_coe]
  have hb0 : b.pos 0 = δ 0 := by rw [hposb 0 h0I (by rw [hb.zero]; exact zero_le), hb.zero]
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz => Complex.ext (by simp) (by simp [hz])
  -- along the real segment between the seeds
  set C₀ : ℝ → ℝ := fun w => (q - w).arg + f.L (w : ℂ) q with hC₀
  have hqw : ∀ w : ℝ, (w : ℂ) ≠ q := fun w hw => by
    rw [← hw, Complex.ofReal_im] at hH; exact lt_irrefl _ hH
  have hC₀arg : ∀ w : ℝ, ArgOf (C₀ w) (f.F q - f.F w) := fun w =>
    pairLift_add hP (mem_univ _) (mem_univ _) (argOf_arg (sub_ne_zero.2 (hqw w).symm))
  have hC₀c : Continuous C₀ := by
    refine Continuous.add ?_ ?_
    · refine continuous_iff_continuousAt.2 fun w => ?_
      refine (Complex.continuousAt_arg ?_).comp (by fun_prop)
      exact Or.inr (by simpa using hH.ne')
    · exact hP.1.comp_continuous (f := fun w : ℝ => ((w : ℂ), q)) (by fun_prop)
        fun w => ⟨mem_univ _, mem_univ _, hqw w⟩
  have hseg : ∀ w ∈ uIcc (γ 0).re (δ 0).re, 0 ≤ e.sign * (f.F q - f.F w).im := by
    intro w hw
    have h1 : (w : ℂ) ∈ e.select (closedLeftSide γ) (closedRightSide γ) := by
      have hsd := h.side
      cases e
      · rw [sign_left'] at hsd
        rw [uIcc_of_ge (by linarith)] at hw
        by_cases hwS : (w : ℂ) ∈ seedRayClosure γ
        · exact Or.inr hwS
        · refine Or.inl (ofReal_mem_leftSide h.left.2.2.1 h.real (lt_of_le_of_ne hw.2 ?_) hwS)
          rintro rfl
          exact hwS (Or.inl ⟨0, (hreal _ h.real).symm⟩)
      · rw [sign_right'] at hsd
        rw [uIcc_of_le (by linarith)] at hw
        exact Theorem14.SB.ofReal_mem_closedRightSide_of_seed_le h.left h.real hw.1
    have h2 := side_im hline h.real hL hR h1
    rw [Complex.sub_im, himq]; linarith
  have hC₀eq : C₀ (δ 0).re - Flattening.halfArg e (f.F q - f.F ((δ 0).re : ℂ)) = X (0, s) := by
    have h1 := half_const (e := e) isPreconnected_uIcc hC₀c.continuousOn (fun w _ => hC₀arg w) hseg
      (u := (δ 0).re) (v := (γ 0).re) right_mem_uIcc left_mem_uIcc
    rw [h1, hreal _ h.real, ← ha0, halfArg_pos e (hXim _ hX0s) (hXre _ hX0s), sub_zero]
    simp only [hC₀, hX]
    rw [hreal (a.pos 0) (by rw [ha0]; exact h.real), ha.start s hs]
  -- the turns of the incoming passage
  set B : ℝ → ℝ := fun u => b.arg u t + f.L (b.pos u) (b.pos t) with hB
  have hU : Ico 0 t ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hBarg : ∀ u ∈ Ico 0 t, ArgOf (B u) (f.F q - f.F (b.pos u)) := fun u hu => by
    have := pairLift_add hP (mem_univ _) (mem_univ _) (hb.sec.2 (u, t) ⟨hU hu, ht', hu.2⟩)
    rw [hst]; exact this
  have hBc : ContinuousOn B (Ico 0 t) := by
    refine ContinuousOn.add ?_ ?_
    · exact hb.sec.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) fun u hu => ⟨hU hu, ht', hu.2⟩
    · refine hP.1.comp (f := fun u : ℝ => (b.pos u, b.pos t)) ?_ ?_
      · exact (hb.posCont.mono hU).prodMk continuousOn_const
      · exact fun u hu => ⟨mem_univ _, mem_univ _, fun he => hu.2.ne (hb.posInj (hU hu) ht' he)⟩
  have hBim : ∀ u ∈ Ico 0 t, 0 ≤ e.sign * (f.F q - f.F (b.pos u)).im := fun u hu => by
    have := himb u (hU hu) ((hb.mono (hU hu) ht' hu.2).le.trans htC.le)
    rw [Complex.sub_im, himq]; linarith
  have hBeq : ∀ u ∈ Ico 0 t, B u = Flattening.halfArg e (f.F q - f.F (b.pos u)) + m * fullTurn := by
    intro u hu
    have h1 := half_const (e := e) isPreconnected_Ico hBc hBarg hBim hu (v := 0) ⟨le_rfl, ht.1⟩
    have h2 : B 0 = C₀ (δ 0).re := by
      simp only [hB, hC₀]
      rw [hreal _ h.real', ← hb0, hb.start t ht, hst]
    rw [hb0, h2, ← hreal _ h.real', Complex.ofReal_re, hC₀eq, hm] at h1
    linarith
  refine ⟨m, m, ⟨?_, ?_⟩, by simp⟩
  · filter_upwards [Ioo_mem_nhdsGT hss₁] with u hu
    have hp : (s, u) ∈ secantDomain (Icc 0 s₁) :=
      ⟨⟨hs.1.le, hss₁.le⟩, ⟨hs.1.le.trans hu.1.le, hu.2.le⟩, hu.1⟩
    show a.arg s u + f.L (a.pos s) (a.pos u) = fullTurn * m
    rw [mul_comm, ← hm]; exact hXconst _ hp
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    show b.arg u t + f.L (b.pos u) (b.pos t) = Flattening.halfArg e (-(g.F (b.pos u))) + fullTurn * m
    rw [mul_comm fullTurn, hg, neg_sub]
    exact hBeq u ⟨hu.1.le, hu.2⟩

/-! ### No common outgoing piece, and the order of the contacts -/

theorem trace_piece {a : Passage} {p u : ℝ} (hpu : p < u) (hc : ContinuousOn a.pos (Icc p u)) :
    (a.piece p u).trace = pt '' (a.pos '' Icc p u) := by
  have himg : (fun x : ℝ => p + (u - p) * x) '' unitInterval = Icc p u := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hx.1; have h2 := hx.2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      have h0 : 0 < u - p := by linarith
      refine ⟨(y - p) / (u - p), ⟨div_nonneg (by linarith [hy.1]) h0.le,
        (div_le_one h0).2 (by linarith [hy.2])⟩, ?_⟩
      show p + (u - p) * ((y - p) / (u - p)) = y
      field_simp; ring
  unfold Passage.piece
  rw [N30_2Trace.trace_ofFun]
  · rw [← himg, image_image, image_image]
  · refine OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun x hx => ?_)
    rw [← himg]; exact ⟨x, hx, rfl⟩

theorem noCommon_of_rides {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0} {a b : Passage}
    (ha : Rides a Γ ζ τ) (hb : Rides b Δ ξ σ) (hno : ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ → (C : ℝ≥0∞) < ξ →
      ∀ v₁ v₂ : ℝ≥0, v₁ < v₂ → v₂ ≤ C → ¬ Δ '' Ioo v₁ v₂ ⊆ Γ '' Icc 0 A)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : a.noCommonNear b s t := by
  refine ⟨_, Ioo_mem_nhds hs.1 hs.2, _, Ioo_mem_nhds ht.1 ht.2, fun p hp q hq hcon => ?_⟩
  obtain ⟨u, hu, v, hv, hpu, hqv, he⟩ := hcon
  rw [ha.I] at hu
  rw [hb.I] at hv
  have hu' : Icc p u ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hp.1.le.trans hx.1, hx.2.trans_lt hu.2⟩
  have hv' : Icc q v ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hq.1.le.trans hx.1, hx.2.trans_lt hv.2⟩
  have h1 := congrArg Curve.trace he
  rw [trace_piece hpu (ha.posCont.mono hu'), trace_piece hqv (hb.posCont.mono hv')] at h1
  have h2 := (image_injective.2 OnePoint.coe_injective) h1
  have huI : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hvI : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have hqI : q ∈ Ico (0 : ℝ) 1 := ⟨hq.1.le, hq.2⟩
  refine hno (τ u) (σ v) (ha.lt u huI) (hb.lt v hvI) (σ q) (σ v) (hb.mono hqI hvI hqv) le_rfl ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hb.surj x ((ENNReal.coe_lt_coe.2 hx.2).trans (hb.lt v hvI))
  have h3 : y ∈ Icc q v := ⟨((hb.mono.lt_iff_lt hqI hy).1 hx.1).le, ((hb.mono.lt_iff_lt hy hvI).1 hx.2).le⟩
  have h4 : b.pos y ∈ a.pos '' Icc p u := by rw [h2]; exact ⟨y, h3, rfl⟩
  obtain ⟨w, hw, hwy⟩ := h4
  refine ⟨τ w, ⟨zero_le, (ha.mono.le_iff_le (hu' hw) huI).2 hw.2⟩, ?_⟩
  rw [← ha.pos w (hu' hw), hwy, hb.pos y hy]

/-- Contacts of ordered proper curves occur in one order. -/
theorem order_of_lined {e : Side} {γ δ : ℝ≥0 → ℂ} (h : Lined e γ δ) (hback : e = .right → range γ ⊆ closedLeftSide δ)
    {s s' t t' : ℝ≥0} (h1 : γ s = δ t) (h2 : γ s' = δ t') : s ≤ s' ↔ t ≤ t' := by
  have hsd := h.side
  have key : ∀ {s s' t t' : ℝ≥0}, γ s = δ t → γ s' = δ t' → s < s' → t < t' := by
    intro s s' t t' h1 h2 hss
    cases e
    · rw [sign_left'] at hsd
      exact contact_order h.left h.right h.real h.real' (by linarith) h.sub h1 h2 hss
    · rw [sign_right'] at hsd
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h3 | h3
      · exact absurd (contact_order h.right h.left h.real' h.real (by linarith) (hback rfl) h2.symm h1.symm h3)
          (not_lt.2 hss.le)
      · exact hss.ne (h.left.2.1 (by rw [h1, h2, h3]))
  constructor
  · intro h3
    rcases h3.lt_or_eq with h4 | h4
    · exact (key h1 h2 h4).le
    · exact (h.right.2.1 (by rw [← h1, ← h2, h4])).le
  · intro h3
    by_contra h4
    exact absurd (key h2 h1 (not_le.1 h4)) (not_lt.2 h3)

end IGBlueprint.Lib.N27_4Fin
