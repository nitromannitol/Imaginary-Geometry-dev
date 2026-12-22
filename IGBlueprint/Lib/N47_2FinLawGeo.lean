import IGBlueprint.Lib.N47_2FinLawDefs
import IGBlueprint.Lib.N47_2FinLawUni
import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N17_1FinCond

/-!
# Node 47.2, step `LawStep`: the geometry of a cell

`Geom L R sp g`: a chart of a component between the walks, with the marked points in their order. `Geom.comp`: its image is a component.
`Geom.times`: the walks run along the two half-lines in the order of the distance from the origin. `Geom.scale`: the chart is the component
chart of the first paper up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (betweenComponents IsComponentChart)

/-- **A chart of a cell between the walks.** -/
structure Geom (L R : Curve) (sp : SphereMap) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn sp (closure half)
  hol : DifferentiableOn ℂ g H
  val : ∀ z ∈ closure H, sp (pt z) = pt (g z)
  inj : InjOn sp (closure half)
  up : ∀ z ∈ H, g z ∈ H
  off : ∀ z ∈ H, pt (g z) ∉ L.trace ∧ pt (g z) ∉ R.trace
  rgt : ∀ x : ℝ, 0 ≤ x → pt (g x) ∈ R.trace
  lft : ∀ x : ℝ, x ≤ 0 → pt (g x) ∈ L.trace
  far : sp pole ∈ L.trace ∧ sp pole ∈ R.trace
  ord : L.precedes (sp (pt 0)) (sp pole) ∧ R.precedes (sp (pt 0)) (sp pole)

variable {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {c : Cod} {sp : SphereMap} {g : ℂ → ℂ}

theorem sp_cont (c : Cod) : ContinuousOn c.sp (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine c.1.1.continuous.congr fun z => ?_
  show c.1.1 z = c.sp z
  rw [Cod.sp, dite_eq_left z.2]

theorem Rel.geom (h : Rel K p L R n c) : Geom L R c.sp c.f :=
  ⟨sp_cont c, h.hol, h.val, h.inj, h.up, h.off, h.rgt, h.lft, h.far, h.ord⟩

theorem pt_cl {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half := StrongMarkov.pt_mem_closure_half' (cl_iff.1 hz)

theorem cl_of_pt {z : ℂ} (hz : pt z ∈ closure half) : z ∈ closure H := by
  have h1 : pt ⁻¹' closure half = closure (pt ⁻¹' half) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe _
  have h2 : pt ⁻¹' half = (H : Set ℂ) := OnePoint.coe_injective.preimage_image _
  rw [← h2, ← h1]
  exact hz

theorem half_cases {q : Sph} (hq : q ∈ closure half) : q = pole ∨ ∃ z ∈ closure H, q = pt z := by
  induction q using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, cl_of_pt hq, rfl⟩

namespace Geom

variable (h : Geom L R sp g)
include h

theorem gcont : ContinuousOn g (closure H) := by
  have h1 : ContinuousOn (fun z => pt (g z)) (closure H) :=
    (h.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_cl hz).congr fun z hz => (h.val z hz).symm
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2 h1

theorem ginj : InjOn g (closure H) := fun z hz w hw e =>
  OnePoint.coe_injective (h.inj (pt_cl hz) (pt_cl hw) ((h.val z hz).trans ((congrArg pt e).trans (h.val w hw).symm)))

theorem gim {z : ℂ} (hz : z ∈ closure H) : 0 ≤ (g z).im :=
  cl_iff.1 (closure_mono (image_subset_iff.2 h.up : g '' H ⊆ H) ((h.gcont z hz).mono subset_closure |>.mem_closure_image hz))

theorem gopen : IsOpen (g '' H) := by
  have hc : InteractingSLE.Chart.IsConformal (Function.invFunOn g H, g, fun _ => 0) :=
    ⟨h.hol, h.up, fun w hw => (h.ginj.mono subset_closure).leftInvOn_invFunOn hw⟩
  exact hc.isOpen_image

end Geom

/-- **Times along a simple curve.** -/
theorem times_mono {c : Curve} (hc : c.Simple) {q : ℝ → Sph} (hq : ContinuousOn q (Icc 0 1)) (hi : InjOn q (Icc 0 1))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, q u ∈ c.trace) (h01 : c.precedes (q 0) (q 1)) :
    StrictMonoOn (fun u => c.firstTime {q u}) (Icc 0 1) := by
  set ψ : ℝ → ℝ := fun t => c.firstTime {q t} with hψ
  have hmm : MapsTo ψ (Icc 0 1) unitInterval := fun t _ => N4_1.firstTime_mem c _
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, c.run (ψ t) = q t := fun t ht => N47_2Fin.first_run (hm t ht)
  have hl : Function.Injective c.rep := N7_1C.injective_rep hc
  have hcont : ContinuousOn ψ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F : Icc (0 : ℝ) 1 → unitInterval := fun t => ⟨ψ t, hmm t.2⟩
    have hF : Continuous F := by
      rw [(c.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1 hq).congr fun t => ?_
      show q t = c.rep (F t)
      rw [← N17_2Chart.run_coe]; exact (hr t t.2).symm
    exact continuous_subtype_val.comp hF
  have hinj : InjOn ψ (Icc 0 1) := fun u hu v hv e => hi hu hv (by rw [← hr u hu, ← hr v hv, e])
  rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one hinj with h1 | h1
  · exact h1
  · exact absurd (h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one) (not_lt.2 h01.2.2)

namespace Geom

variable (h : Geom L R sp g)
include h

theorem mem_wall (s : Side) {x : ℝ} (hx : 0 ≤ s.sign * x) : pt (g x) ∈ (s.select L R).trace := by
  cases s
  · exact h.lft x (by simpa [Side.sign] using hx)
  · exact h.rgt x (by simpa [Side.sign] using hx)

/-- **The walks run along the half-lines in the order of the distance from the origin.** -/
theorem times (hL : L.Simple) (hR : R.Simple) (s : Side) {x y : ℝ} (hx : 0 ≤ s.sign * x) (hy : 0 ≤ s.sign * y) (hxy : |x| < |y|) :
    (s.select L R).firstTime {pt (g x)} < (s.select L R).firstTime {pt (g y)} := by
  have hs1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hmem : ∀ u, N14_1.rayFun s u ∈ closure half := fun u => by
    unfold N14_1.rayFun
    split_ifs
    · exact N9_8.realPt_mem_closure_half _
    · exact N17_2Chart.pole_mem
  have hval : ∀ {x : ℝ}, 0 ≤ s.sign * x → |x| / (1 + |x|) ∈ Ico (0 : ℝ) 1 ∧ N14_1.rayFun s (|x| / (1 + |x|)) = realPt x := fun {x} hx => by
    have h0 := abs_nonneg x
    have h1 : |x| / (1 + |x|) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    refine ⟨⟨by positivity, h1⟩, ?_⟩
    rw [N14_1.rayFun_lt s h1]
    congr 1
    have h2 : s.sign * |x| = x := by
      have : |x| = s.sign * x := by
        rw [← abs_of_nonneg hx, abs_mul]
        cases s <;> simp [Side.sign]
      rw [this, ← mul_assoc, hs1, one_mul]
    have h3 : (1 : ℝ) + |x| ≠ 0 := by positivity
    have h4 : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
    rw [h4]
    field_simp
    linarith
  have hS : (s.select L R).Simple := by cases s; exacts [hL, hR]
  have hpre : (s.select L R).precedes (sp (pt 0)) (sp pole) := by cases s; exacts [h.ord.1, h.ord.2]
  have hq0 : N14_1.rayFun s 0 = pt 0 := by rw [N14_1.rayFun_lt s one_pos]; simp [realPt]
  have hq1 : N14_1.rayFun s 1 = pole := by simp [N14_1.rayFun]
  have hreal : ∀ x : ℝ, sp (realPt x) = pt (g x) := fun x => h.val x (real_cl x)
  have hmain := times_mono hS (q := fun u => sp (N14_1.rayFun s u)) (h.cont.comp (N14_1.continuousOn_rayFun s) fun u _ => hmem u)
    (fun u hu v hv e => by
      have h1 := h.inj (hmem u) (hmem v) e
      exact congrArg Subtype.val (N14_1.injective_rayRaw s (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h1))
    (fun u hu => by
      rcases hu.2.lt_or_eq with h1 | h1
      · show sp (N14_1.rayFun s u) ∈ _
        rw [N14_1.rayFun_lt s h1, hreal]
        refine h.mem_wall s ?_
        rw [mul_div_assoc, ← mul_assoc, hs1, one_mul]
        exact div_nonneg hu.1 (by linarith)
      · show sp (N14_1.rayFun s u) ∈ _
        rw [h1, hq1]
        cases s
        exacts [h.far.1, h.far.2]) (by simp only [hq0, hq1]; exact hpre)
  have h2 := hmain (Ico_subset_Icc_self (hval hx).1) (Ico_subset_Icc_self (hval hy).1) (by
    have h0 := abs_nonneg x
    have h1 := abs_nonneg y
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  simp only [(hval hx).2, (hval hy).2, hreal] at h2
  exact h2

theorem pt_image : pt '' (g '' H) = sp '' half := by
  rw [half, image_image, image_image]
  exact image_congr fun z hz => (h.val z (subset_closure hz)).symm

/-- **The image is a component.** -/
theorem comp {z : ℂ} (hz : z ∈ H) : g '' H = connectedComponentIn (QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace)) (g z) := by
  have hreg : IsRegion (pt '' (g '' H)) := ⟨OnePoint.isOpenMap_coe _ h.gopen,
    (((convex_H.isPathConnected ⟨z, hz⟩).isConnected.image _ h.hol.continuousOn)).image _ OnePoint.continuous_coe.continuousOn⟩
  have hclosed : closure (sp '' half) ⊆ sp '' closure half := by
    refine closure_minimal (image_mono subset_closure) (IsCompact.isClosed ?_)
    exact isClosed_closure.isCompact.image_of_continuousOn h.cont
  have h1 := N15_7Fin.component_of (A := half \ (R.trace ∪ L.trace)) hreg (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨_, h.up w hw, rfl⟩, fun hm => hm.elim (h.off w hw).2 (h.off w hw).1⟩) (by
      rintro q ⟨hq, hqA⟩
      rw [h.pt_image] at hq ⊢
      obtain ⟨r, hr, rfl⟩ := hclosed hq
      rcases half_cases hr with rfl | ⟨w, hw, rfl⟩
      · exact absurd (Or.inr h.far.1) hqA.2
      · rcases (cl_iff.1 hw).lt_or_eq with h2 | h2
        · exact ⟨_, ⟨w, h2, rfl⟩, rfl⟩
        · obtain ⟨x, rfl⟩ : ∃ x : ℝ, w = x := ⟨w.re, Complex.ext rfl h2.symm⟩
          rw [h.val _ (real_cl x)] at hqA
          rcases le_total 0 x with h3 | h3
          · exact absurd (Or.inl (h.rgt x h3)) hqA.2
          · exact absurd (Or.inr (h.lft x h3)) hqA.2) sdiff_subset (z := g z) ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have h2 : (pt ⁻¹' (half \ (R.trace ∪ L.trace)) : Set ℂ) = QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) := by
    ext w
    constructor
    · rintro ⟨⟨v, hv, e⟩, h3⟩
      exact ⟨OnePoint.coe_injective e ▸ hv, h3⟩
    · rintro ⟨h3, h4⟩
      exact ⟨⟨w, h3, rfl⟩, h4⟩
  rw [h2] at h1
  exact (OnePoint.coe_injective.image_injective : Function.Injective (image (pt : ℂ → Sph))) h1

/-- **The chart is a strip chart.** -/
theorem strip : StripChart sp (pt '' (g '' H)) (sp (pt 0)) (sp pole) := by
  have hI : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  have hreg : IsRegion (pt '' (g '' H)) := ⟨OnePoint.isOpenMap_coe _ h.gopen,
    (((convex_H.isPathConnected hI).isConnected.image _ h.hol.continuousOn)).image _ OnePoint.continuous_coe.continuousOn⟩
  refine ⟨⟨⟨⟨N2_3.isRegion_pt_image N6_4Fin.isRegion_H, hreg, ?_, h.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cont⟩, rfl, rfl⟩, h.inj⟩
  · rw [h.pt_image]
    exact (h.inj.mono subset_closure).bijOn_image
  · have hz' : z ∈ H := by
      obtain ⟨v, hv, e⟩ := hz
      exact OnePoint.coe_injective e ▸ hv
    refine (h.hol.differentiableAt (isOpen_H.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_H.mem_nhds hz'] with w hw
    show value (sp (pt w)) = g w
    rw [h.val w (subset_closure hw)]; rfl

end Geom

end IGBlueprint.Lib.N47_2FinLaw
