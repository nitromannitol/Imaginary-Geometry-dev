import IGBlueprint.Lib.N37_4FinCrdLen

/-!
# Node 37.4, `LensStep` and `ChordStep`: a lens moved to another sheet

`tl l c`: the lens `l` moved by `-c`, for a purely imaginary `c`. The left vertex of the compactified plane is fixed, so the entry of the lens may be
the seed. `tl_valid`: the moved lens is valid. `tl_based`: a lens of the turned ray becomes a lens of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin

/-! ### The closed diamond -/

/-- The translation by `-c` in the compactified plane, with the left vertex fixed. -/
def slD (c y : ℂ) : ℂ := open Classical in if y = -1 then -1 else pk (unpk y - c)

theorem neg_notMem : (-1 : ℂ) ∉ Diam := by simp [Diam]

theorem slD_neg (c : ℂ) : slD c (-1) = -1 := ite_eq_left rfl

theorem slD_of {c y : ℂ} (hy : y ∈ Diam) : slD c y = pk (unpk y - c) := ite_eq_right fun h : y = -1 => neg_notMem (h ▸ hy)

theorem slD_pk (c w : ℂ) : slD c (pk w) = pk (w - c) := by rw [slD_of (pk_mem w), unpk_pk]

theorem slD_mem {c y : ℂ} (hy : y ∈ insert (-1) Diam) : slD c y ∈ insert (-1) Diam := by
  rcases hy with rfl | hy
  · rw [slD_neg]; exact Or.inl rfl
  · rw [slD_of hy]; exact Or.inr (pk_mem _)

theorem slD_inj (c : ℂ) : InjOn (slD c) (insert (-1) Diam) := by
  have key : ∀ y ∈ insert (-1) Diam, slD (-c) (slD c y) = y := by
    rintro y (rfl | hy)
    · rw [slD_neg, slD_neg]
    · rw [slD_of hy, slD_pk, sub_neg_eq_add, sub_add_cancel, pk_unpk hy]
  intro x hx y hy h
  rw [← key x hx, h, key y hy]

theorem slD_cont {c : ℂ} (hc : c.re = 0) : ContinuousOn (slD c) (insert (-1) Diam) := by
  rintro y (rfl | hy)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, fun {y} hy hd => ?_⟩
    rw [slD_neg]
    rcases hy with rfl | hy
    · rw [slD_neg, dist_self]; exact hε
    · have h1 : pk (unpk y) = y := pk_unpk hy
      have h2 : (slD c y).re = y.re := by rw [slD_of hy, pk_re, Complex.sub_re, hc, sub_zero, ← pk_re, h1]
      have h3 : |y.re| < 1 := (diam_bounds hy).1
      have h4 : |(slD c y).im| ≤ 1 - |y.re| := by
        have h5 : (slD c y).im = (1 - |y.re|) * squeeze (unpk y - c).im := by
          rw [← h2, slD_of hy, pk_im, pk_re]
        rw [h5, abs_mul, abs_of_pos (sub_pos.2 h3)]
        exact mul_le_of_le_one_right (sub_pos.2 h3).le (abs_squeeze_lt _).le
      have h6 : |y.re + 1| ≤ dist y (-1) := by
        have h7 := Complex.abs_re_le_norm (y - (-1))
        rw [dist_eq_norm]
        simpa using h7
      have h8 := (abs_lt.1 h3).1
      have h9 : dist (slD c y) (-1) ≤ |(slD c y - (-1)).re| + |(slD c y - (-1)).im| := by
        rw [dist_eq_norm]; exact Complex.norm_le_abs_re_add_abs_im _
      have h10 : |(slD c y - (-1)).re| = |y.re + 1| := by rw [Complex.sub_re, h2]; simp
      have h11 : |(slD c y - (-1)).im| = |(slD c y).im| := by rw [Complex.sub_im]; simp
      have h12 : |y.re + 1| = y.re + 1 := abs_of_pos (by linarith)
      have h13 := neg_abs_le y.re
      rw [h10, h11] at h9
      linarith
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun y => pk (unpk y - c)) y :=
      continuous_pk.continuousAt.comp (((continuousOn_unpk y hy).continuousAt (isOpen_Diam.mem_nhds hy)).sub continuousAt_const)
    exact h1.congr (by filter_upwards [isOpen_Diam.mem_nhds hy] with z hz using (slD_of hz).symm)

/-! ### The moved lens -/

/-- The lens moved by `-c`. -/
def tl (l : Lens) (c : ℂ) : Lens :=
  ⟨⟨(· + c) ⁻¹' points l.dom, l.dom.isOpen.preimage (continuous_id.add continuous_const)⟩,
    fun x => pt (slD c (value (l.chart x))), l.turn⟩

/-- The end points of the lens are the left vertex or finite points. -/
structure Tame (l : Lens) : Prop where
  valid : l.valid
  ok : LiftOK l
  entry : ∃ y ∈ insert (-1) Diam, l.entry = pt y
  exit : ∃ y ∈ insert (-1) Diam, l.exit = pt y

variable {l : Lens} {c : ℂ}

theorem half_cases {x : Sph} (hx : x ∈ closure half) : x = pole ∨ x = pt 0 ∨ ∃ z ∈ closure H \ {0}, x = pt z := by
  rcases x with _ | z
  · exact Or.inl rfl
  · have h1 : 0 ≤ z.im := N1_1.mem_closure_half hx
    by_cases h0 : z = 0
    · exact Or.inr (Or.inl (by rw [h0]; rfl))
    · exact Or.inr (Or.inr ⟨z, ⟨mem_clH.2 h1, h0⟩, rfl⟩)

theorem dom_eq (l : Lens) (c : ℂ) : points (tl l c).dom = (fun w => w - c) '' points l.dom := by
  ext w
  exact ⟨fun h => ⟨w + c, h, by simp⟩, by rintro ⟨v, hv, rfl⟩; show v - c + c ∈ points l.dom; simpa using hv⟩

theorem tl_physical (hc : cexp c = 1) : (tl l c).physical = l.physical := by
  show cexp '' points (tl l c).dom = cexp '' points l.dom
  rw [dom_eq, image_image]
  exact image_congr fun w _ => exp_shL hc w

namespace Tame
variable (h : Tame l)
include h

theorem vals {x : Sph} (hx : x ∈ closure half) : value (l.chart x) ∈ insert (-1) Diam ∧ l.chart x = pt (value (l.chart x)) := by
  have key : ∀ {y : ℂ}, y ∈ insert (-1) Diam → l.chart x = pt y → value (l.chart x) ∈ insert (-1) Diam ∧ l.chart x = pt (value (l.chart x)) :=
    fun hy he => by rw [he]; exact ⟨hy, rfl⟩
  rcases half_cases hx with rfl | rfl | ⟨z, hz, rfl⟩
  · obtain ⟨y, hy, he⟩ := h.exit; exact key hy he
  · obtain ⟨y, hy, he⟩ := h.entry; exact key hy he
  · exact key (Or.inr (pk_mem _)) (h.ok.chart z hz)

theorem tl_chart {z : ℂ} (hz : z ∈ closure H \ {0}) : (tl l c).chart (pt z) = pt (pk (l.liftMap z - c)) := by
  show pt (slD c (value (l.chart (pt z)))) = _
  rw [h.ok.chart z hz]; exact congrArg pt (slD_pk c _)

theorem tl_lift {z : ℂ} (hz : z ∈ closure H \ {0}) : (tl l c).liftMap z = l.liftMap z - c := by
  show unpack ((tl l c).chart (pt z)) = _
  rw [h.tl_chart hz, unpack_pk]

theorem tl_cont (hc : c.re = 0) : ContinuousOn (tl l c).chart (closure half) := by
  have h1 : ContinuousOn (fun x => value (l.chart x)) (closure half) := fun x hx => by
    have h2 : ContinuousAt value (l.chart x) := by rw [(h.vals hx).2]; exact N1_1.continuousAt_value _
    exact h2.comp_continuousWithinAt (h.valid.2.2.1 x hx)
  exact OnePoint.continuous_coe.comp_continuousOn ((slD_cont hc).comp h1 fun x hx => (h.vals hx).1)

theorem tl_inj : InjOn (tl l c).chart (closure half) := fun x hx y hy he => by
  have h1 := slD_inj c (h.vals hx).1 (h.vals hy).1 (OnePoint.coe_injective he)
  exact h.valid.2.2.2.1.injOn hx hy (by rw [(h.vals hx).2, (h.vals hy).2, h1])

theorem tl_room : (tl l c).room = (tl l c).chart '' half := by
  ext x; constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, he⟩ := h.ok.surj (show w + c ∈ points l.dom from hw)
    exact ⟨pt z, half_mem hz, by rw [h.tl_chart (H_sub hz), he, add_sub_cancel_right]; rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨l.liftMap z - c, ?_, by rw [h.tl_chart (H_sub hz)]; rfl⟩
    show l.liftMap z - c + c ∈ points l.dom
    rw [sub_add_cancel]; exact h.ok.maps hz

/-- **The moved lens is valid.** -/
theorem tl_valid (hc : c.re = 0) : (tl l c).valid := by
  obtain ⟨⟨hH, hU, -, -, hdiff⟩, -, -, -, h5⟩ := h.valid
  have hL := h.ok
  have hun : ∀ z ∈ H, (pt ∘ unpack ∘ (tl l c).chart) (pt z) = pt (l.liftMap z - c) := fun z hz => by
    show pt (unpack ((tl l c).chart (pt z))) = _
    rw [h.tl_chart (H_sub hz), unpack_pk]
  have hon : onSphere (tl l c).dom = pt '' ((fun w => w - c) '' points l.dom) := by unfold onSphere; rw [dom_eq]
  refine ⟨⟨hH, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, h.tl_cont hc, ⟨?_, h.tl_inj, ?_⟩, ?_⟩
  · rw [hon]; exact isRegion_shL hU l.dom.isOpen c
  · rintro _ ⟨z, hz, rfl⟩
    rw [hun z hz, hon]; exact ⟨_, ⟨_, hL.maps hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hun z hz, hun w hw] at he
    rw [hL.inj (H_sub hz) (H_sub hw) (sub_left_injective (OnePoint.coe_injective he))]
  · rw [hon]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hL.surj hw
    exact ⟨pt z, half_mem hz, hun z hz⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt (fun w : ℂ => pt (l.liftMap w - c)) z :=
      OnePoint.continuous_coe.continuousAt.comp ((hL.diff.differentiableAt (N1_1.isOpen_H.mem_nhds hz)).continuousAt.sub continuousAt_const)
    refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 (h1.congr ?_))
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw using (hun w hw).symm
  · intro z hz _
    have hz' : z ∈ H := by obtain ⟨w, hw, he⟩ := hz; exact OnePoint.coe_injective he ▸ hw
    have h7 : DifferentiableAt ℂ (fun w => l.liftMap w - c) z := (hL.diff.differentiableAt (N1_1.isOpen_H.mem_nhds hz')).sub_const c
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
    show value ((pt ∘ unpack ∘ (tl l c).chart) (pt w)) = _
    rw [hun w hw]; rfl
  · intro x hx
    show (tl l c).chart x ∈ (tl l c).room
    rw [h.tl_room]; exact mem_image_of_mem _ hx
  · intro x hx
    rw [h.tl_room]
    exact (h.tl_cont hc).image_closure (mem_image_of_mem _ hx)
  · rw [h.tl_room]
    exact closure_minimal (image_mono subset_closure) ((isClosed_closure.isCompact.image_of_continuousOn (h.tl_cont hc)).isClosed)
  · refine ⟨h5.1, fun z hz w hw hzw => ?_⟩
    have h6 := h5.2 z hz w hw hzw
    show ArgOf (l.turn z w) (((tl l c).liftMap w - (tl l c).liftMap z) / (w - z)) ∧ l.turn z w = l.turn w z
    rwa [h.tl_lift hz, h.tl_lift hw, sub_sub_sub_cancel_right]

theorem tl_project (hc : cexp c = 1) {z : ℂ} (hz : z ∈ H) : (tl l c).project z = l.project z := by
  show cexp ((tl l c).liftMap z) = cexp (l.liftMap z)
  rw [h.tl_lift (H_sub hz), exp_shL hc]

theorem tl_scaled (hc : cexp c = 1) (hs : l.scaled) : (tl l c).scaled := by
  obtain ⟨z, hz, h1, h2⟩ := hs
  refine ⟨z, hz, h1, ?_⟩
  rw [h.tl_project hc hz, tl_physical hc]; exact h2

end Tame
end IGBlueprint.Lib.N37_4Fin
