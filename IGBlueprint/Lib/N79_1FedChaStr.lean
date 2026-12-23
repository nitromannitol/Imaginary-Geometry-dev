import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1Inverse
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N29_1TurnConstant

/-!
# `ChartStep`: the inverse of the reference chart at the inner edge

`Edge I J N α d`: `J` is a continuous inverse of the reference chart on the set `N` of the cover, which contains the strip `0 ≤ im z < d`; on the real
line `J (α y) = i y`. `exists_edge` gives one; `Edge.arg`: the reference angle at `J z` is `re z`; `Edge.diff`: `J` is holomorphic inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines

variable {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d : ℝ}

/-- The inverse of the reference chart near the inner edge. -/
structure Edge (I : AnnularCut) (J : ℂ → ℂ) (N : Set ℂ) (α : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  cont : ContinuousOn J N
  inj : InjOn J N
  sub : ∀ z : ℂ, 0 ≤ z.im → z.im < d → z ∈ N
  re : ∀ z ∈ N, 0 ≤ (J z).re ∧ ((J z).re = 0 ↔ z.im = 0)
  edge : ∀ y : ℝ, (α y : ℂ) ∈ N ∧ J (α y) = y * Complex.I
  inside : ∀ z ∈ N, 0 < z.im → J z ∈ I.openStrip ∧ stubMap I (J z) = Complex.exp (Complex.I * z)
  hol : DifferentiableOn ℂ (stubMap I) I.openStrip
  acont : ContinuousOn (refArg I) I.openStrip
  aarg : ∀ w ∈ I.openStrip, ArgOf (refArg I w) (stubMap I w)
  alim : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))
  turn : Lift I.openStrip (stubMap I) (refTurn I)
  tlim : ∀ y : ℝ, Tendsto (fun w => refTurn I w - refArg I w) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 π)

theorem exists_edge (hI : I.marked) (ht : TipRead I) : ∃ (J : ℂ → ℂ) (N : Set ℂ) (α : ℝ → ℝ) (d : ℝ), Edge I J N α d := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ref_read I hI ht
  obtain ⟨α, a1, a2, a3, -, -, -, ⟨-, -, -, -, a4⟩, t1, -, -, t2⟩ := ref_data hI ht
  obtain ⟨N, J, C, d, -, n1, n2, n3, n4, n5, -, n6, n7⟩ := N79_1Inverse.strip_inverse (m := I.modulus) (x := I.modulus / 2) ⟨by linarith, by linarith⟩
    (S := I.openStrip) rfl h1 h2 h3 h4 h5 h6 a1 a2 a3 h8 h9 a4 h7
  exact ⟨J, N, α, d, n3, n1, n2, n4, fun z hz => ⟨(n5 z hz).2.2.1.1, (n5 z hz).2.2.2⟩, n6, n7, h1, h8, h9, a4, t1, t2⟩

theorem strip_open (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

variable (E : Edge I J N α d)
include E

/-- The point of the edge over a real point. -/
theorem Edge.real (t : ℝ) : ∃ y : ℝ, α y = t ∧ J t = y * Complex.I := by
  have h1 : (t : ℂ) ∈ N := E.sub t (by simp) (by simpa using E.pos)
  have h2 : (J t).re = 0 := (E.re t h1).2.2 (by simp)
  have h3 : J t = ((J t).im : ℂ) * Complex.I := Complex.ext (by simp [h2]) (by simp)
  obtain ⟨h4, h5⟩ := E.edge (J t).im
  refine ⟨(J t).im, ?_, h3⟩
  exact Complex.ofReal_injective (E.inj h4 h1 (h5.trans h3.symm))

theorem Edge.lim {t : ℝ} {y : ℝ} (h : J t = y * Complex.I) : Tendsto J (𝓝[H] (t : ℂ)) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) := by
  have h1 : (t : ℂ) ∈ N := E.sub t (by simp) (by simpa using E.pos)
  have hN : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ N ∧ z ∈ H := by
    have h2 : ∀ᶠ z : ℂ in 𝓝 (t : ℂ), z.im < d := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using E.pos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with z hz hd
    exact ⟨E.sub z (le_of_lt hz) hd, hz⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hN.mono fun z hz => (E.inside z hz.1 hz.2).1⟩
  rw [← h]
  exact (E.cont _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hN.mono fun z hz => hz.1⟩)

/-- **The reference angle in the cover.** -/
theorem Edge.arg {z : ℂ} (h0 : 0 < z.im) (hd : z.im < d) : refArg I (J z) = z.re := by
  let B : Set ℂ := Complex.im ⁻¹' Ioo 0 d
  have hB : Convex ℝ B := (convex_Ioo (0 : ℝ) d).linear_preimage Complex.imLm
  have hin : ∀ u ∈ B, u ∈ N ∧ 0 < u.im := fun u hu => ⟨E.sub u (le_of_lt hu.1) hu.2, hu.1⟩
  have hc : ContinuousOn (fun u => refArg I (J u) - u.re) B :=
    (E.acont.comp (E.cont.mono fun u hu => (hin u hu).1) fun u hu => (E.inside u (hin u hu).1 (hin u hu).2).1).sub Complex.continuous_re.continuousOn
  have hz : ∀ u ∈ B, ∃ n : ℤ, refArg I (J u) - u.re = n * fullTurn := fun u hu => by
    obtain ⟨h1, h2⟩ := E.inside u (hin u hu).1 (hin u hu).2
    have h3 := E.aarg _ h1
    rw [h2] at h3
    have h4 := N27_1Fin.argOf_im (L := Complex.I * u) rfl
    rw [show (Complex.I * u).im = u.re by simp] at h4
    exact N27_1Fin.argOf_diff h3 h4
  obtain ⟨y, y1, y2⟩ := E.real 0
  have hl : Tendsto (fun u : ℂ => refArg I (J u) - u.re) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h1 := ((E.alim y).comp (E.lim y2)).sub (Complex.continuous_re.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := ((0 : ℝ) : ℂ)) (s := H)))
    rw [y1] at h1
    simpa using h1
  have hne : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : (H : Set ℂ) = Complex.im ⁻¹' Ioi 0 := rfl
    rw [this, Complex.closure_preimage_im, closure_Ioi]
    simp
  have hzB : z ∈ B := ⟨h0, hd⟩
  have h5 : refArg I (J z) - z.re = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    have h2 : ∀ᶠ u : ℂ in 𝓝 ((0 : ℝ) : ℂ), u.im < d := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using E.pos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with u hu hd
    exact N29_1.connected_turn_constant hB.isPreconnected hc hz hzB ⟨hu, hd⟩
  linarith

theorem Edge.diff {z : ℂ} (h0 : 0 < z.im) (hd : z.im < d) :
    DifferentiableAt ℂ J z := by
  have hzN := E.sub z h0.le hd
  obtain ⟨h1, h2⟩ := E.inside z hzN h0
  have hS := (strip_open I).mem_nhds h1
  have hs : HasStrictDerivAt (stubMap I) (deriv (stubMap I) (J z)) (J z) := (E.hol.analyticAt hS).hasStrictDerivAt
  have hne : deriv (stubMap I) (J z) ≠ 0 := (E.turn.2 _ h1).1
  have hB : ∀ᶠ u : ℂ in 𝓝 z, 0 < u.im ∧ u.im < d :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨h0, hd⟩
  have hJ : ContinuousAt J z := by
    refine (E.cont z hzN).continuousAt ?_
    filter_upwards [hB] with u hu
    exact E.sub u hu.1.le hu.2
  have h3 := hJ.eventually (HasStrictDerivAt.eventually_left_inverse hs hne)
  have h4 := (hs.to_localInverse hne).hasDerivAt
  rw [h2] at h4
  have h5 := HasDerivAt.comp z (h := fun u : ℂ => Complex.exp (Complex.I * u)) h4 (((hasDerivAt_id z).const_mul Complex.I).cexp)
  refine h5.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [h3, hB] with u hu hu'
  rw [← hu]
  show _ = hs.localInverse _ _ _ hne (Complex.exp (Complex.I * u))
  rw [← (E.inside u (E.sub u hu'.1.le hu'.2) hu'.1).2]

end IGBlueprint.Lib.N79_1Fed.Cha
