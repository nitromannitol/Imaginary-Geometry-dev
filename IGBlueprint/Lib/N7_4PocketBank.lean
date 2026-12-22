import IGBlueprint.Lib.N7_4RatPoly
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N9_8
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N61_1

/-! Node 7.4, matched bank views in a pocket. A bank view of an ambient word whose chart stays in
a pocket is read in the pocket coordinate through the inverse pocket chart. The new view is good
for the pocket word with the same boundary value, has the same boundary angle and reads the same
field. The rational-polynomial charts and the affine half disks are the two instances. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. The inverse chart of a pocket -/

/-- The finite coordinate of the inverse pocket chart. -/
def pocketInv (q : Pocket) : ℂ → ℂ := localCoord (InverseOn q.chart (closure half))

section Inverse

variable {U : Curve} {q : Pocket}

theorem half_sub_closure {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half :=
  subset_closure ⟨z, hz, rfl⟩

/-- The pocket chart is finite in the half-plane. -/
theorem pocket_chart_pt (hq : q.ofChord U) {z : ℂ} (hz : z ∈ H) :
    q.chart (pt z) = pt (localCoord q.chart z) := by
  have h : q.chart (pt z) ∈ onSphere q.dom := by
    rw [← N9_8.image_half hq]; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨u, -, hu⟩ := h
  have hne : q.chart (pt z) ≠ pole := fun hp => OnePoint.coe_ne_infty u (hu.trans hp)
  exact (N17_2Chart.pt_value hne).symm

theorem pocketInv_chart (hq : q.ofChord U) {z : ℂ} (hz : z ∈ H) :
    pocketInv q (localCoord q.chart z) = z := by
  show value (InverseOn q.chart (closure half) (pt (localCoord q.chart z))) = z
  rw [← pocket_chart_pt hq hz, N6_6Branch.inverse_at hq (half_sub_closure hz)]
  rfl

theorem inverse_pt (hq : q.ofChord U) {u : ℂ} (hu : u ∈ points q.dom) :
    InverseOn q.chart (closure half) (pt u) = pt (pocketInv q u) ∧ pocketInv q u ∈ H ∧
      localCoord q.chart (pocketInv q u) = u := by
  obtain ⟨z, hz, rfl⟩ : u ∈ localCoord q.chart '' QuantumZipper.H := by
    rw [(N4_5J.pocket_facts hq).2.2.2.1]; exact hu
  have h1 := pocketInv_chart hq hz
  refine ⟨?_, by rw [h1]; exact hz, by rw [h1]⟩
  rw [h1, ← pocket_chart_pt hq hz, N6_6Branch.inverse_at hq (half_sub_closure hz)]

theorem pocketInv_hasDerivAt (hq : q.ofChord U) {u : ℂ} (hu : u ∈ points q.dom) :
    HasDerivAt (pocketInv q) (deriv (localCoord q.chart) (pocketInv q u))⁻¹ u := by
  have hpf := N4_5J.pocket_facts hq
  exact SmallGammaGeodesics.CC.hasDerivAt_leftInv QuantumZipper.isOpen_H hpf.1 hpf.2.2.1
    (fun z hz => pocketInv_chart hq hz) (by rw [hpf.2.2.2.1]; exact hu)

theorem pocketInv_differentiableOn (hq : q.ofChord U) :
    DifferentiableOn ℂ (pocketInv q) (points q.dom) := fun _ hu =>
  (pocketInv_hasDerivAt hq hu).differentiableAt.differentiableWithinAt

/-- The derivative of the inverse chart has the opposite argument. -/
theorem pocketInv_lift (hq : q.ofChord U) :
    Lift (points q.dom) (pocketInv q) (fun u => -q.arg (pocketInv q u)) := by
  have hL : Lift H (localCoord q.chart) q.arg := hq.2.2.2.2.2.2.2.2.2.1
  refine ⟨(hL.1.comp (pocketInv_differentiableOn hq).continuousOn
    fun u hu => (inverse_pt hq hu).2.1).neg, fun u hu => ?_⟩
  have h1 : ArgOf (q.arg (pocketInv q u)) (deriv (localCoord q.chart) (pocketInv q u)) :=
    hL.2 _ (inverse_pt hq hu).2.1
  have h2 := N5_3LiftDivide.argOf_quotient (N4_5X.argOf_pos one_pos) h1
  rw [zero_sub, Complex.ofReal_one, one_div] at h2
  show ArgOf _ (deriv (pocketInv q) u)
  rw [(pocketInv_hasDerivAt hq hu).deriv]
  exact h2

theorem inverse_injOn (hq : q.ofChord U) :
    InjOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
  rw [← N6_6Branch.closed_image hq]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ he
  rw [N6_6Branch.inverse_at hq hz₁, N6_6Branch.inverse_at hq hz₂] at he
  rw [he]

/-- The free ray of a full pocket is parametrized by the chart. -/
theorem exists_atReal {s : Side} (hq : q.ofChord U) (hs : q.side = s)
    (hb : q.base = s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    ∃ y ∈ s.ray, q.atReal y = x ∧ InverseOn q.chart (closure half) (realPt x) = realPt y := by
  have hb' : q.chart '' s.physicalRay = s.physicalRay := by
    have h := hb; unfold Pocket.base at h; rwa [hs] at h
  have hm : realPt x ∈ q.chart '' s.physicalRay := by rw [hb']; exact ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
  refine ⟨y, hy, ?_, ?_⟩
  · show (value (q.chart (realPt y))).re = x
    rw [hqy]; rfl
  · rw [← hqy, N6_6Branch.inverse_at hq (N9_8.realPt_mem_closure_half y)]

end Inverse

/-! ### 2. The bank view of a pocket -/

/-- A bank view read in the coordinate of a pocket, for the word `v` of the pocket. -/
def pocketBank (v : Word) (q : Pocket) (A : BankView) : BankView :=
  ⟨v, fun p => InverseOn q.chart (closure half) (A.f p),
    fun z => A.a z - q.arg (pocketInv q (localCoord A.f z))⟩

section Bank

variable {U : Curve} {q : Pocket} {A : BankView} {C : Cap} {x₀ : ℝ} {s : Side} {v : Word}

theorem bank_pt (hA : A.good C x₀ s) {z : ℂ} (hz : z ∈ points C.inside) :
    A.f (pt z) = pt (localCoord A.f z) := by
  obtain ⟨w, -, hw⟩ := hA.2.2.2.1 ⟨z, hz, rfl⟩
  have hne : A.f (pt z) ≠ pole := fun hp => OnePoint.coe_ne_infty w (hw.trans hp)
  exact (N17_2Chart.pt_value hne).symm

theorem bank_closure (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) :
    MapsTo A.f (closure (onSphere C.inside)) (closure (onSphere q.dom)) := by
  have h1 : A.f '' onSphere C.inside ⊆ onSphere q.dom := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨localCoord A.f z, hmaps hz, (bank_pt hA hz).symm⟩
  intro y hy
  exact closure_mono h1 (hA.2.1.image_closure (mem_image_of_mem _ hy))

theorem pocketBank_pt (hq : q.ofChord U) (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) {z : ℂ}
    (hz : z ∈ points C.inside) :
    (pocketBank v q A).f (pt z) = pt (pocketInv q (localCoord A.f z)) := by
  show InverseOn q.chart (closure half) (A.f (pt z)) = _
  rw [bank_pt hA hz, (inverse_pt hq (hmaps hz)).1]

theorem pocketBank_physical (hq : q.ofChord U) (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) {p : Sph}
    (hp : p ∈ closure (onSphere C.inside)) :
    (pocketBank v q A).f p ∈ closure half ∧ q.chart ((pocketBank v q A).f p) = A.f p := by
  have h1 := bank_closure hA hmaps hp
  rw [← N6_6Branch.closed_image hq] at h1
  obtain ⟨ζ, hζ, he⟩ := h1
  have h2 : (pocketBank v q A).f p = ζ := by
    show InverseOn q.chart (closure half) (A.f p) = ζ
    rw [← he, N6_6Branch.inverse_at hq hζ]
  rw [h2]; exact ⟨hζ, he⟩

theorem pocketBank_coord (hq : q.ofChord U) (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) :
    EqOn (localCoord (pocketBank v q A).f) (pocketInv q ∘ localCoord A.f) (points C.inside) := by
  intro z hz
  show value ((pocketBank v q A).f (pt z)) = _
  rw [pocketBank_pt hq hA hmaps hz]; rfl

/-- **A bank view inside a pocket stays good in the pocket coordinate.** -/
theorem pocketBank_good (hq : q.ofChord U) (hq_s : q.side = s) (hq_b : q.base = s.physicalRay)
    (hq1 : q.chart pole = pole) (hv : v.ready) (hA : A.good C x₀ s)
    (hflat : ∀ x ∈ C.flat, ∃ y ∈ s.ray, A.f (realPt x) = realPt y)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom))
    (hmk : ∀ x ∈ s.ray, x ∉ v.marks ↔ q.atReal x ∉ A.w.marks)
    (hcum : ∀ x ∈ s.ray, v.cum s |x| = A.w.cum s |q.atReal x|) :
    (pocketBank v q A).good C x₀ s := by
  have hcl := bank_closure hA hmaps
  have hco := pocketBank_coord (v := v) hq hA hmaps
  have hcomp : DifferentiableOn ℂ (pocketInv q ∘ localCoord A.f) (points C.inside) :=
    (pocketInv_differentiableOn hq).comp hA.2.2.2.2.2.1 hmaps
  have hre : ∀ x ∈ C.flat, ∃ y ∈ s.ray, ∃ y' ∈ s.ray, A.f (realPt x) = realPt y ∧
      q.atReal y' = y ∧ (pocketBank v q A).f (realPt x) = realPt y' := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hflat x hx
    obtain ⟨y', hy', ha, hi⟩ := exists_atReal hq hq_s hq_b hy
    refine ⟨y, hy, y', hy', he, ha, ?_⟩
    show InverseOn q.chart (closure half) (A.f (realPt x)) = realPt y'
    rw [he, hi]
  have hmono : StrictMonoOn q.atReal s.ray := by
    have h := N5_3.pocket_atReal_strictMono hq
    rwa [hq_s] at h
  simp only [BankView.good]
  refine ⟨hv, (N6_6Branch.inverse_continuous hq).comp hA.2.1 hcl,
    (inverse_injOn hq).comp hA.2.2.1 hcl, ?_, ?_, hcomp.congr hco, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [pocketBank_pt hq hA hmaps hz]
    exact ⟨_, (inverse_pt hq (hmaps hz)).2.1, rfl⟩
  · rintro ⟨p, hp, he⟩
    have hm := hcl hp
    rw [← N6_6Branch.closed_image hq] at hm
    obtain ⟨z, hz, hzp⟩ := hm
    have he' : InverseOn q.chart (closure half) (A.f p) = pole := he
    rw [← hzp, N6_6Branch.inverse_at hq hz] at he'
    exact hA.2.2.2.2.1 ⟨p, hp, by rw [← hzp, he', hq1]⟩
  · have hL := N14_1.lift_comp_on C.inside.isOpen q.dom.isOpen (pocketInv_differentiableOn hq)
      hA.2.2.2.2.2.1 hmaps (pocketInv_lift hq) hA.2.2.2.2.2.2.1
    refine ⟨hL.1.congr fun z _ => ?_, fun z hz => ?_⟩
    · show A.a z - q.arg (pocketInv q (localCoord A.f z)) = _
      ring
    · have h1 := hL.2 z hz
      have h2 : deriv (localCoord (pocketBank v q A).f) z =
          deriv (pocketInv q ∘ localCoord A.f) z :=
        (Filter.eventuallyEq_of_mem (C.inside.isOpen.mem_nhds hz) hco).deriv_eq
      show ArgOf (A.a z - q.arg (pocketInv q (localCoord A.f z))) _
      rw [h2, show A.a z - q.arg (pocketInv q (localCoord A.f z)) =
        -q.arg (pocketInv q (localCoord A.f z)) + A.a z by ring]
      exact h1
  · intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨y₁, hy₁, y₁', hy₁', he₁, ha₁, hf₁⟩ := hre x₁ hx₁
    obtain ⟨y₂, hy₂, y₂', hy₂', he₂, ha₂, hf₂⟩ := hre x₂ hx₂
    have h1 : y₁ < y₂ := by
      have h := hA.2.2.2.2.2.2.2.1 hx₁ hx₂ hlt
      simp only [he₁, he₂] at h
      exact h
    show (value ((pocketBank v q A).f (realPt x₁))).re <
      (value ((pocketBank v q A).f (realPt x₂))).re
    rw [hf₁, hf₂]
    show y₁' < y₂'
    rw [← ha₁, ← ha₂] at h1
    exact (hmono.lt_iff_lt hy₁' hy₂').1 h1
  · intro x hx
    obtain ⟨y, hy, y', hy', he, ha, hf⟩ := hre x (Ioo_subset_Icc_self hx)
    obtain ⟨y₂, -, he₂, hm₂, hc₂⟩ := hA.2.2.2.2.2.2.2.2 x hx
    have hyy : y₂ = y := N61_1.realPt_injective (he₂.symm.trans he)
    subst hyy
    refine ⟨y', hy', hf, (hmk y' hy').2 (by rw [ha]; exact hm₂), ?_⟩
    show v.cum s |y'| = x₀
    rw [hcum y' hy', ha]; exact hc₂

/-- The pocket bank view reads in the pocket field what the ambient view reads. -/
theorem pocketBank_read (hq : q.ofChord U) (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) (k : ℝ) (h : HField) :
    (pocketBank v q A).read C k (q.inPocket k h) = A.read C k h := by
  have hpf := N4_5J.pocket_facts hq
  have hco := pocketBank_coord (v := v) hq hA hmaps
  have hback : EqOn (localCoord q.chart ∘ localCoord (pocketBank v q A).f) (localCoord A.f)
      (points C.inside) := by
    intro z hz
    show localCoord q.chart (localCoord (pocketBank v q A).f z) = _
    rw [hco hz]; exact (inverse_pt hq (hmaps hz)).2.2
  have hmH : MapsTo (localCoord (pocketBank v q A).f) (points C.inside) QuantumZipper.H := by
    intro z hz
    rw [hco hz]; exact (inverse_pt hq (hmaps hz)).2.1
  have hdB : DifferentiableOn ℂ (localCoord (pocketBank v q A).f) (points C.inside) :=
    ((pocketInv_differentiableOn hq).comp hA.2.2.2.2.2.1 hmaps).congr hco
  have hiA : InjOn (localCoord A.f) (points C.inside) := by
    intro z hz w hw he
    have h1 : A.f (pt z) = A.f (pt w) := by rw [bank_pt hA hz, bank_pt hA hw, he]
    exact OnePoint.coe_injective (hA.2.2.1 (subset_closure ⟨z, hz, rfl⟩)
      (subset_closure ⟨w, hw, rfl⟩) h1)
  have hiB : InjOn (localCoord (pocketBank v q A).f) (points C.inside) := by
    intro z hz w hw he
    refine hiA hz hw ?_
    rw [← hback hz, ← hback hw]
    exact congrArg (localCoord q.chart) he
  have haB : ContinuousOn (fun z => -chi k * (pocketBank v q A).a z) (points C.inside) := by
    have h1 : ContinuousOn (fun z => q.arg (pocketInv q (localCoord A.f z))) (points C.inside) :=
      hpf.2.2.2.2.comp ((pocketInv_differentiableOn hq).continuousOn.comp
        hA.2.2.2.2.2.1.continuousOn hmaps) fun z hz => (inverse_pt hq (hmaps hz)).2.1
    exact continuousOn_const.mul (hA.2.2.2.2.2.2.1.1.sub h1)
  show pullAdd C.inside (localCoord (pocketBank v q A).f) (fun z => -chi k * (pocketBank v q A).a z)
      (pullAdd hWin (localCoord q.chart) (fun z => -chi k * q.arg z) h) =
    pullAdd C.inside (localCoord A.f) (fun z => -chi k * A.a z) h
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (a := fun z => -chi k * q.arg z)
    (b := fun z => -chi k * (pocketBank v q A).a z) hpf.1 hpf.2.2.1 hpf.2.1
    (continuousOn_const.mul hpf.2.2.2.2) hdB hiB hmH haB]
  refine N4_6FieldRead.pullAdd_congr_on h hback fun z hz => ?_
  show -chi k * q.arg (localCoord (pocketBank v q A).f z) +
    -chi k * (A.a z - q.arg (pocketInv q (localCoord A.f z))) = -chi k * A.a z
  rw [hco hz]
  show -chi k * q.arg (pocketInv q (localCoord A.f z)) +
    -chi k * (A.a z - q.arg (pocketInv q (localCoord A.f z))) = -chi k * A.a z
  ring

/-- The two views have the same boundary angle at the free interval. -/
theorem pocketBank_arg_lim (hq : q.ofChord U) (hq_s : q.side = s) (hq_b : q.base = s.physicalRay)
    (hC : C.valid) (hA : A.good C x₀ s)
    (hmaps : MapsTo (localCoord A.f) (points C.inside) (points q.dom)) {t l : ℝ}
    (ht : t ∈ Ioo C.l C.r) (hl : Tendsto A.a (𝓝[points C.inside] (t : ℂ)) (𝓝 l)) :
    Tendsto (pocketBank v q A).a (𝓝[points C.inside] (t : ℂ)) (𝓝 l) := by
  obtain ⟨y, hy, he, -, -⟩ := hA.2.2.2.2.2.2.2.2 t ht
  obtain ⟨y', hy', -, hi⟩ := exists_atReal hq hq_s hq_b hy
  have harg : Tendsto q.arg (𝓝[H] (y' : ℂ)) (𝓝 0) := by
    have h1 := hq.2.2.2.2.2.2.2.2.2.2; rw [hq_s] at h1; exact h1 y' hy'
  have hval : (pocketBank v q A).f (realPt t) = realPt y' := by
    show InverseOn q.chart (closure half) (A.f (realPt t)) = realPt y'
    rw [he, hi]
  have hcB : ContinuousOn (pocketBank v q A).f (closure (onSphere C.inside)) :=
    (N6_6Branch.inverse_continuous hq).comp hA.2.1 (bank_closure hA hmaps)
  have hc1 : Tendsto (pocketBank v q A).f (𝓝[closure (onSphere C.inside)] (realPt t))
      (𝓝 (realPt y')) := by
    have h := hcB (realPt t) (N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self ht))
    rwa [ContinuousWithinAt, hval] at h
  have hc2 : Tendsto pt (𝓝[points C.inside] (t : ℂ)) (𝓝[closure (onSphere C.inside)] (realPt t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (t : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have hc3 : Tendsto value (𝓝 (realPt y')) (𝓝 (y' : ℂ)) :=
    N4_5.continuousAt_value (OnePoint.coe_ne_infty (y' : ℂ))
  have hconv : Tendsto (fun z => pocketInv q (localCoord A.f z)) (𝓝[points C.inside] (t : ℂ))
      (𝓝[H] (y' : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
      (inverse_pt hq (hmaps hz)).2.1⟩
    refine (hc3.comp (hc1.comp hc2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact pocketBank_coord (v := v) hq hA hmaps hz
  have h := hl.sub (harg.comp hconv)
  rw [sub_zero] at h
  exact h

end Bank

/-! ### 3. The two families of views -/

/-- Rational-polynomial bank view on `stdCap` for the word `w`. -/
def polyBankA (w : Word) (cs : List ℚ) : BankView :=
  ⟨w, fun p => pt (ratPolyEval cs (value p)), ratPolyArg cs⟩

/-- The matching rational-polynomial bank view in the pocket `q` for the word `v`. -/
def polyBankB (v : Word) (q : Pocket) (cs : List ℚ) : BankView :=
  pocketBank v q (polyBankA v cs)

/-- The matching affine bank view in the pocket `q` for the word `v` over the ambient half disk of
center `x` and radius `ρ`. -/
def bankB_inv (v : Word) (q : Pocket) (x ρ : ℝ) : BankView :=
  pocketBank v q (N6_4.bankA v x ρ)

theorem localCoord_polyBankA (w : Word) (cs : List ℚ) :
    localCoord (polyBankA w cs).f = ratPolyEval cs := rfl

/-- The boundary value of `polyBankA w cs` on the side `sd`. -/
def polyBankVal (w : Word) (sd : Side) (cs : List ℚ) : ℝ :=
  w.cum sd |(ratPolyEval cs (0 : ℂ)).re|

theorem polyBankA_real (w : Word) (cs : List ℚ) (x : ℝ) :
    (polyBankA w cs).f (realPt x) = realPt (ratPolyEval cs (x : ℂ)).re := by
  show pt (ratPolyEval cs (x : ℂ)) = pt (((ratPolyEval cs (x : ℂ)).re : ℝ) : ℂ)
  congr 1
  exact Complex.ext (by simp) (by simp [ratPolyEval_real cs x])

theorem cdisk_subset_closedBall : N6_3Nest.cdisk 1 ⊆ closedBall (0 : ℂ) 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]; exact hz.2

theorem polyBankA_good {sd : Side} {w : Word} (hw : w.ready) {cs : List ℚ}
    (hinj : InjOn (ratPolyEval cs) (closedBall 0 1))
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) H)
    (hmono : StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1))
    (hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (ratPolyEval cs (x : ℂ)).re ∈ sd.ray \ w.marks)
    (hderiv : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) z ≠ 0) :
    (polyBankA w cs).good N6_4.stdCap (polyBankVal w sd cs) sd := by
  set P := ratPolyEval cs with hP
  have hPd : Differentiable ℂ P := ratPolyEval_differentiable cs
  have hd0 : 0 < (deriv P 0).re := by
    have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have hne : (deriv P 0).re ≠ 0 := fun h => by
      have h1 := ratPolyEval_deriv_real cs 0
      rw [Complex.ofReal_zero] at h1
      exact hderiv 0 hz (Complex.ext h h1)
    have hhd : HasDerivAt (fun x : ℝ => (P (x : ℂ)).re) (deriv P 0).re 0 := by
      have h1 : HasDerivAt P (deriv P 0) (((0 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_zero]; exact (hPd 0).hasDerivAt
      exact h1.real_of_complex
    have hge : 0 ≤ (deriv P 0).re := by
      have hlim := hhd.tendsto_slope
      have hlim' := hlim.mono_left (nhdsWithin_mono (0 : ℝ)
        (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
      refine ge_of_tendsto hlim' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [slope_def_field]
      have h1 : (P ((0 : ℝ) : ℂ)).re < (P (t : ℂ)).re :=
        hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1
      exact div_nonneg (by linarith) (by linarith [ht.1])
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have h1m : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1p : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hivt : ∀ y ∈ Icc (P ((-1 : ℝ) : ℂ)).re (P ((1 : ℝ) : ℂ)).re,
      ∃ x ∈ Icc (-1 : ℝ) 1, (P (x : ℂ)).re = y := by
    have hc : ContinuousOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
      (Complex.continuous_re.comp (hPd.continuous.comp Complex.continuous_ofReal)).continuousOn
    exact fun y hy => intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc hy
  have hray : Icc (P ((-1 : ℝ) : ℂ)).re (P ((1 : ℝ) : ℂ)).re ⊆ sd.ray := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hivt y hy; exact (hreal x hx).1
  have hfree : Disjoint (Icc (P ((-1 : ℝ) : ℂ)).re (P ((1 : ℝ) : ℂ)).re) w.marks :=
    disjoint_left.2 fun y hy => by obtain ⟨x, hx, rfl⟩ := hivt y hy; exact (hreal x hx).2
  have hrange : ∀ x ∈ Icc (-1 : ℝ) 1,
      (P (x : ℂ)).re ∈ Icc (P ((-1 : ℝ) : ℂ)).re (P ((1 : ℝ) : ℂ)).re := fun x hx =>
    ⟨hmono.monotoneOn h1m hx hx.1, hmono.monotoneOn hx h1p hx.2⟩
  have hcum : ∀ x ∈ Icc (-1 : ℝ) 1, w.cum sd |(P (x : ℂ)).re| = polyBankVal w sd cs := by
    intro x hx
    have h2 := N6_4.cum_const_of_noMarks hw.1 hray hfree (hrange 0 ⟨by norm_num, by norm_num⟩)
    rw [Complex.ofReal_zero] at h2
    exact (N6_4.cum_const_of_noMarks hw.1 hray hfree (hrange x hx)).trans h2.symm
  simp only [BankView.good]
  refine ⟨hw, ?_, ?_, ?_, ?_, hPd.differentiableOn, ratPolyArg_lift cs hderiv hd0, hmono, ?_⟩
  · rw [N6_4.closure_stdCap]
    rintro _ ⟨z, -, rfl⟩
    have h1 : ContinuousAt (fun u : ℂ => pt (P u)) (value (pt z)) :=
      (OnePoint.continuous_coe.comp hPd.continuous).continuousAt
    exact (ContinuousAt.comp (g := fun u : ℂ => pt (P u)) (f := value) (x := pt z) h1
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty z))).continuousWithinAt
  · rw [N6_4.closure_stdCap]
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ he
    have h : P z₁ = P z₂ := OnePoint.coe_injective he
    rw [hinj (cdisk_subset_closedBall hz₁) (cdisk_subset_closedBall hz₂) h]
  · rintro _ ⟨z, hz, rfl⟩
    rw [N6_4.points_stdCap] at hz
    exact ⟨P z, hmaps hz, rfl⟩
  · rintro ⟨_, _, he⟩; exact OnePoint.coe_ne_infty _ he
  · intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    exact ⟨(P (x : ℂ)).re, (hreal x hxI).1, polyBankA_real w cs x, (hreal x hxI).2, hcum x hxI⟩

theorem polyBankB_good {sd : Side} {w v : Word} {U : Curve} {q : Pocket}
    (hw : w.ready) (hv : v.ready) (hq_of : q.ofChord U) (hq_s : q.side = sd)
    (hq_b : q.base = sd.physicalRay) (hq1 : q.chart pole = pole)
    (hmk : ∀ x ∈ sd.ray, x ∉ v.marks ↔ q.atReal x ∉ w.marks)
    (hcum : ∀ x ∈ sd.ray, v.cum sd |x| = w.cum sd |q.atReal x|) {cs : List ℚ}
    (hinj : InjOn (ratPolyEval cs) (closedBall 0 1))
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    (hmono : StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1))
    (hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (ratPolyEval cs (x : ℂ)).re ∈ sd.ray \ w.marks)
    (hderiv : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) z ≠ 0) :
    (polyBankB v q cs).good N6_4.stdCap (polyBankVal w sd cs) sd := by
  have hA := polyBankA_good hw hinj
    (fun z hz => (N4_5ZR.pocket_sub_offTr hq_of (hmaps hz)).1) hmono hreal hderiv
  have h := pocketBank_good (A := polyBankA w cs) (v := v) hq_of hq_s hq_b hq1 hv hA
    (fun x hx => ⟨_, (hreal x hx).1, polyBankA_real w cs x⟩)
    (fun z hz => hmaps (by rwa [N6_4.points_stdCap] at hz)) hmk hcum
  exact h

theorem polyBank_read_eq {sd : Side} {w v : Word} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) {cs : List ℚ} {x₀ : ℝ} (hA : (polyBankA w cs).good N6_4.stdCap x₀ sd)
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom)) (k : ℝ) (h : HField) :
    (polyBankB v q cs).read N6_4.stdCap k (q.inPocket k h) =
      (polyBankA w cs).read N6_4.stdCap k h :=
  pocketBank_read (A := polyBankA w cs) (v := v) hq_of hA
    (fun z hz => hmaps (by rwa [N6_4.points_stdCap] at hz)) k h

theorem polyBank_val_eq {sd : Side} {w : Word} {cs : List ℚ} {x₀ : ℝ}
    (hg : (polyBankA w cs).good N6_4.stdCap x₀ sd) : x₀ = polyBankVal w sd cs := by
  have h0 : (0 : ℝ) ∈ Ioo N6_4.stdCap.l N6_4.stdCap.r :=
    ⟨N6_4.stdCap_valid.1, N6_4.stdCap_valid.2.1⟩
  obtain ⟨y, -, he, -, hc⟩ := hg.2.2.2.2.2.2.2.2 0 h0
  have hy : y = (ratPolyEval cs ((0 : ℝ) : ℂ)).re :=
    N61_1.realPt_injective (he.symm.trans (polyBankA_real w cs 0))
  rw [Complex.ofReal_zero] at hy
  rw [← hc, hy]; rfl

theorem bankB_inv_good_and_read {sd : Side} {w v : Word} {U : Curve} {q : Pocket}
    (hw : w.ready) (hv : v.ready) (hq_of : q.ofChord U) (hq_s : q.side = sd)
    (hq_b : q.base = sd.physicalRay) (hq1 : q.chart pole = pole)
    (hmk : ∀ x ∈ sd.ray, x ∉ v.marks ↔ q.atReal x ∉ w.marks)
    (hcum : ∀ x ∈ sd.ray, v.cum sd |x| = w.cum sd |q.atReal x|)
    {x ρ : ℝ} (hρ : 0 < ρ) (hray : Icc (x - ρ) (x + ρ) ⊆ sd.ray)
    (hfree : Disjoint (Icc (x - ρ) (x + ρ)) w.marks)
    (hsub : ∀ z ∈ halfDisk 1, N6_4.aff x ρ z ∈ points q.dom) :
    (bankB_inv v q x ρ).good N6_4.stdCap (w.cum sd |x - ρ|) sd ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1,
      Tendsto (bankB_inv v q x ρ).a (𝓝[points N6_4.stdCap.inside] (t : ℂ)) (𝓝 0)) ∧
    (∀ k h, (bankB_inv v q x ρ).read N6_4.stdCap k (q.inPocket k h) =
      (N6_4.bankA w x ρ).read N6_4.stdCap k h) := by
  have hA := N6_4.bankA_good hw hρ hray hfree
  have hmaps : MapsTo (localCoord (N6_4.bankA w x ρ).f) (points N6_4.stdCap.inside)
      (points q.dom) := fun z hz => hsub z (by rwa [N6_4.points_stdCap] at hz)
  refine ⟨?_, fun t ht => ?_, fun k h => ?_⟩
  · exact pocketBank_good (A := N6_4.bankA w x ρ) (v := v) hq_of hq_s hq_b hq1 hv hA
      (fun t ht => ⟨ρ * t + x, hray (N6_4.aff_flat hρ ht), by
        show pt (N6_4.aff x ρ (t : ℂ)) = pt ((ρ * t + x : ℝ) : ℂ)
        rw [N6_4.aff_real]⟩) hmaps hmk hcum
  · exact pocketBank_arg_lim (A := N6_4.bankA w x ρ) (v := v) hq_of hq_s hq_b N6_4.stdCap_valid hA
      hmaps ht tendsto_const_nhds
  · exact pocketBank_read (A := N6_4.bankA w x ρ) (v := v) hq_of hA hmaps k h

/-- Index type of rational `sd`-ray bank caps `(x, ρ)` on `sd.ray \ w.marks` with `w.cum sd > -2`. -/
abbrev SideRealCapIndex (w : Word) (sd : Side) :=
  {q : ℚ × ℚ // 0 < (q.2 : ℝ) ∧ Icc ((q.1 : ℝ) - q.2) ((q.1 : ℝ) + q.2) ⊆ sd.ray ∧
    Disjoint (Icc ((q.1 : ℝ) - q.2) ((q.1 : ℝ) + q.2)) w.marks ∧
    -2 < w.cum sd |(q.1 : ℝ) - q.2|}

/-- Index type of good rational-polynomial `stdCap` banks for fixed word `w` and side `sd`. -/
abbrev GoodPolyIndex (w : Word) (sd : Side) :=
  {cs : List ℚ // ∃ v : ℝ, (polyBankA w cs).good N6_4.stdCap v sd}

end IGBlueprint.Lib.N7_4
