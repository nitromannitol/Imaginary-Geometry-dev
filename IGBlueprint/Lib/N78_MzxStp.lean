import IGBlueprint.Lib.N30_1FinPairLift
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far

/-!
# Node 78.1, `FactF`: one flattening along an arc free of double points

`exists_flat_arc`: a simple arc is straightened on its whole length. `Strip`: a flattening `f` of an arc of `L` between the times `α < s₁ ≤ s₂ < β`, and a rectangle around the arc from
`s₁` to `s₂` in which `L` is the real line. `exists_strip`: it exists if the points between `s₁` and `s₂` are simple.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib

/-- **A simple arc is straightened on its whole length** (`N30_1Fin.exists_flattening_arc`, with the interval). -/
theorem exists_flat_unit {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1)) :
    ∃ f : Flattening, PairLift univ f.F f.L ∧ StrictMonoOn (fun u => (f.F (w u)).re) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1, (f.F (w u)).im = 0 := by
  have ht : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨F, hF0, hF⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi (p := w (1/2)) ⟨_, ht, rfl⟩
  have him {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (F.symm (w u)).im = 0 := by
    have : w u ∈ F '' (Complex.ofReal '' Ioo (-1) 1) := hF ▸ ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := this
    rw [← hx, F.symm_apply_apply, Complex.ofReal_im]
  let r (u : ℝ) := (F.symm (w u)).re
  have hrc : ContinuousOn r (Ioo 0 1) := Complex.continuous_re.comp_continuousOn
    (F.symm.continuous.comp_continuousOn (hwc.mono Ioo_subset_Icc_self))
  have hri : InjOn r (Ioo 0 1) := by
    intro a ha b hb hab
    refine hwi (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (F.symm.injective ?_)
    exact Complex.ext hab ((him ha).trans (him hb).symm)
  have key : ∃ G : ℂ ≃ₜ ℂ, StrictMonoOn (fun u => (G (w u)).re) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0 : ℝ) 1, (G (w u)).im = 0 := by
    rcases hrc.strictMonoOn_of_injOn_Ioo zero_lt_one hri with hm | hm
    · exact ⟨F.symm, hm, fun u hu => him hu⟩
    · refine ⟨F.symm.trans (Homeomorph.neg ℂ), ?_, fun u hu => ?_⟩
      · intro a ha b hb hab
        change (-F.symm (w a)).re < (-F.symm (w b)).re
        rw [Complex.neg_re, Complex.neg_re]
        exact neg_lt_neg (hm ha hb hab)
      · change (-F.symm (w u)).im = 0
        rw [Complex.neg_im, him hu, neg_zero]
  obtain ⟨G, hGm, hGi⟩ := key
  rcases N30_1Fin.pairLift_or_conj G with ⟨L, hL⟩ | ⟨L, hL⟩
  · exact ⟨⟨G, L⟩, hL, hGm, hGi⟩
  · refine ⟨⟨G.trans Complex.conjCLE.toHomeomorph, L⟩, hL, hGm, fun u hu => ?_⟩
    change ((starRingEnd ℂ) (G (w u))).im = 0
    rw [Complex.conj_im, hGi u hu, neg_zero]

theorem exists_flat_arc {w : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hwc : ContinuousOn w (Icc a b)) (hwi : InjOn w (Icc a b)) :
    ∃ f : Flattening, PairLift univ f.F f.L ∧ StrictMonoOn (fun u => (f.F (w u)).re) (Ioo a b) ∧ ∀ u ∈ Ioo a b, (f.F (w u)).im = 0 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  let g : ℝ → ℝ := fun r => a + (b - a) * r
  have hg : MapsTo g (Icc 0 1) (Icc a b) := fun r hr => by constructor <;> simp only [g] <;> nlinarith [hr.1, hr.2]
  have hgi : InjOn g (Icc 0 1) := fun x _ y _ h => mul_left_cancel₀ h0.ne' (add_left_cancel h)
  obtain ⟨f, h1, h2, h3⟩ := exists_flat_unit (w := w ∘ g) (hwc.comp (by unfold g; fun_prop) hg) (hwi.comp hgi hg)
  let r : ℝ → ℝ := fun u => (u - a) / (b - a)
  have hr : ∀ u, g (r u) = u := fun u => by simp only [g, r]; field_simp; ring
  have hrI : ∀ u ∈ Ioo a b, r u ∈ Ioo (0:ℝ) 1 := fun u hu => ⟨div_pos (by linarith [hu.1]) h0, (div_lt_one h0).2 (by linarith [hu.2])⟩
  refine ⟨f, h1, fun x hx y hy hxy => ?_, fun u hu => ?_⟩
  · have := h2 (hrI x hx) (hrI y hy) (div_lt_div_of_pos_right (sub_lt_sub_right hxy a) h0)
    simpa only [Function.comp, hr] using this
  · have := h3 (r u) (hrI u hu)
    simpa only [Function.comp, hr] using this

/-- **The arc of `L` between `s₁` and `s₂` is a real segment in the rectangle `(ρ₁, ρ₂) × (-η, η)`.** -/
structure Strip (L : Curve) (f : Flattening) (s₁ s₂ α β ρ₁ ρ₂ η : ℝ) : Prop where
  lift : PairLift univ f.F f.L
  lo : 0 < α ∧ α < s₁
  hi : s₂ < β ∧ β < 1
  pos : 0 < η
  fin : ∀ s ∈ Ioo α β, L.run s = pt (value (L.run s))
  mono : StrictMonoOn (fun u => (f.F (value (L.run u))).re) (Ioo α β)
  real : ∀ u ∈ Ioo α β, (f.F (value (L.run u))).im = 0
  mem : ∀ s ∈ Icc s₁ s₂, (f.F (value (L.run s))).re ∈ Ioo ρ₁ ρ₂
  up : ∀ z, (f.F z).re ∈ Ioo ρ₁ ρ₂ → |(f.F z).im| < η → 0 < z.im
  only : ∀ z, (f.F z).re ∈ Ioo ρ₁ ρ₂ → |(f.F z).im| < η → pt z ∈ L.trace → (f.F z).im = 0
  onto : ∀ z, (f.F z).re ∈ Ioo ρ₁ ρ₂ → (f.F z).im = 0 → ∃ r ∈ Ioo α β, L.run r = pt z

/-- Simple points of a locally simple curve have a neighbourhood of simple points. -/
theorem single_nhds {L : Curve} {s : ℝ} (hloc : ∃ d > 0, InjOn L.run (Icc (s - d) (s + d))) (hs : ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run s → y = s) :
    ∀ᶠ x in 𝓝 s, ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run x → y = x := by
  obtain ⟨d, hd, hi⟩ := hloc
  have hK : IsCompact (L.run '' (Icc 0 1 \ Ioo (s - d) (s + d))) := (isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run L)
  have h1 : L.run s ∉ L.run '' (Icc 0 1 \ Ioo (s - d) (s + d)) := by
    rintro ⟨y, ⟨hy, hy'⟩, h⟩
    rw [hs y hy h] at hy'
    exact hy' ⟨by linarith, by linarith⟩
  filter_upwards [(N17_2Window.continuous_run L).continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h1),
    Ioo_mem_nhds (show s - d < s by linarith) (show s < s + d by linarith)] with x hx hx' y hy h
  have h2 : y ∈ Ioo (s - d) (s + d) := by
    by_contra h3
    exact hx ⟨y, ⟨hy, h3⟩, h⟩
  exact hi (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self hx') h

/-- **The strip exists.** -/
theorem exists_strip {L : Curve} {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (h0 : 0 < s₁) (h1 : s₂ < 1) (hup : ∀ s ∈ Ioo (0:ℝ) 1, ∃ z ∈ H, L.run s = pt z)
    (hloc : ∀ s ∈ Icc s₁ s₂, ∃ d > 0, InjOn L.run (Icc (s - d) (s + d))) (hs : ∀ s ∈ Icc s₁ s₂, ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run s → y = s) :
    ∃ f α β ρ₁ ρ₂ η, Strip L f s₁ s₂ α β ρ₁ ρ₂ η ∧ ∀ x ∈ Ioo α β, ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run x → y = x := by
  -- an interval of simple points
  have hSg : ∀ s ∈ Icc s₁ s₂, ∀ᶠ x in 𝓝 s, ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run x → y = x := fun s h => single_nhds (hloc s h) (hs s h)
  obtain ⟨δ, hδ, hδ0, hδ1, hsg⟩ : ∃ δ > 0, δ < s₁ ∧ s₂ + δ < 1 ∧ ∀ x ∈ Icc (s₁ - δ) (s₂ + δ), ∀ y ∈ Icc (0:ℝ) 1, L.run y = L.run x → y = x := by
    obtain ⟨d₁, a1, a2⟩ := Metric.eventually_nhds_iff.1 (hSg s₁ ⟨le_rfl, h12⟩)
    obtain ⟨d₂, b1, b2⟩ := Metric.eventually_nhds_iff.1 (hSg s₂ ⟨h12, le_rfl⟩)
    have k1 : 0 < min (min (d₁ / 2) (d₂ / 2)) (min (s₁ / 2) ((1 - s₂) / 2)) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have k2 : min (min (d₁ / 2) (d₂ / 2)) (min (s₁ / 2) ((1 - s₂) / 2)) ≤ d₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have k3 : min (min (d₁ / 2) (d₂ / 2)) (min (s₁ / 2) ((1 - s₂) / 2)) ≤ d₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have k4 : min (min (d₁ / 2) (d₂ / 2)) (min (s₁ / 2) ((1 - s₂) / 2)) ≤ s₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have k5 : min (min (d₁ / 2) (d₂ / 2)) (min (s₁ / 2) ((1 - s₂) / 2)) ≤ (1 - s₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨_, k1, by linarith, by linarith, fun x hx => ?_⟩
    rcases lt_or_ge x s₁ with h | h
    · exact a2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1])
    rcases le_or_gt x s₂ with h' | h'
    · exact (hSg x ⟨h, h'⟩).self_of_nhds
    · exact b2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2])
  set α := s₁ - δ with hα
  set β := s₂ + δ with hβ
  have hI : Icc α β ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set l : ℝ → ℂ := fun u => value (L.run u) with hl
  have hfin : ∀ u ∈ Icc α β, L.run u = pt (l u) := fun u hu => by
    obtain ⟨z, -, h⟩ := hup u (hI hu)
    show L.run u = pt (value (L.run u))
    rw [h]; rfl
  have hupl : ∀ u ∈ Icc α β, 0 < (l u).im := fun u hu => by
    obtain ⟨z, hz, h⟩ := hup u (hI hu)
    show 0 < (value (L.run u)).im
    rw [h]; exact hz
  have hlc : ContinuousOn l (Icc α β) := fun u hu =>
    ((N4_5.continuousAt_value (by rw [hfin u hu]; exact OnePoint.coe_ne_infty _)).comp (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have hli : InjOn l (Icc α β) := fun x hx y hy h =>
    hsg y hy x (Ioo_subset_Icc_self (hI hx)) (by rw [hfin x hx, hfin y hy, h])
  have hab : α < β := by linarith
  obtain ⟨f, f1, f2, f3⟩ := exists_flat_arc hab hlc hli
  set α' := s₁ - δ / 2 with hα'
  set β' := s₂ + δ / 2 with hβ'
  have hab' : α' < β' := by linarith
  have hI' : Icc α' β' ⊆ Ioo α β := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFc : ContinuousOn (fun u => f.F (l u)) (Icc α' β') := f.F.continuous.comp_continuousOn (hlc.mono (hI'.trans Ioo_subset_Icc_self))
  set C : Set Sph := L.run '' (Icc 0 1 \ Ioo α β) with hC
  have hCc : IsCompact C := (isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run L)
  set O : Set ℂ := {ζ | pt (f.F.symm ζ) ∉ C ∧ 0 < (f.F.symm ζ).im} with hO
  have hOo : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · exact hCc.isClosed.isOpen_compl.preimage (OnePoint.continuous_coe.comp f.F.symm.continuous)
    · exact isOpen_lt continuous_const (Complex.continuous_im.comp f.F.symm.continuous)
  have hQ : (fun u => f.F (l u)) '' Icc α' β' ⊆ O := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' := hI' hu
    refine ⟨?_, ?_⟩
    · show pt (f.F.symm (f.F (l u))) ∉ C
      rw [f.F.symm_apply_apply, ← hfin u (Ioo_subset_Icc_self hu')]
      rintro ⟨y, ⟨hy, hy'⟩, h⟩
      exact hy' (hsg u (Ioo_subset_Icc_self hu') y hy h ▸ hu')
    · show 0 < (f.F.symm (f.F (l u))).im
      rw [f.F.symm_apply_apply]; exact hupl u (Ioo_subset_Icc_self hu')
  obtain ⟨η, hη, hth⟩ := (isCompact_Icc.image_of_continuousOn hFc).exists_thickening_subset_open hOo hQ
  have hsurj : ∀ x ∈ Ioo (f.F (l α')).re (f.F (l β')).re, ∃ r ∈ Icc α' β', f.F (l r) = (x : ℂ) := fun x hx => by
    obtain ⟨r, hr, h⟩ := intermediate_value_Icc hab'.le (Complex.continuous_re.comp_continuousOn hFc) (Ioo_subset_Icc_self hx)
    exact ⟨r, hr, Complex.ext (by simpa using h) (by simpa using f3 r (hI' hr))⟩
  have hin : ∀ z, (f.F z).re ∈ Ioo (f.F (l α')).re (f.F (l β')).re → |(f.F z).im| < η → pt z ∉ C ∧ 0 < z.im := fun z h2 h3 => by
    obtain ⟨r, hr, h⟩ := hsurj _ h2
    have h4 : f.F z ∈ O := hth (Metric.mem_thickening_iff.2 ⟨_, ⟨r, hr, rfl⟩, by
      show dist (f.F z) (f.F (l r)) < η
      rw [h, Complex.dist_of_re_eq (by simp)]
      simpa [Real.dist_eq] using h3⟩)
    have h5 : pt (f.F.symm (f.F z)) ∉ C ∧ 0 < (f.F.symm (f.F z)).im := h4
    rwa [f.F.symm_apply_apply] at h5
  refine ⟨f, α, β, (f.F (l α')).re, (f.F (l β')).re, η, ⟨f1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hη,
    fun s hs' => hfin s (Ioo_subset_Icc_self hs'), f2, f3, fun s hs' => ⟨?_, ?_⟩, fun z h2 h3 => (hin z h2 h3).2, fun z h2 h3 h4 => ?_, fun z h2 h3 => ?_⟩,
    fun x hx => hsg x (Ioo_subset_Icc_self hx)⟩
  · exact f2 (hI' ⟨le_rfl, hab'.le⟩) (hI' ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) (by linarith [hs'.1])
  · exact f2 (hI' ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) (hI' ⟨hab'.le, le_rfl⟩) (by linarith [hs'.2])
  · obtain ⟨r, hr, h⟩ := h4
    have h5 : r ∈ Ioo α β := by
      by_contra h6
      exact (hin z h2 h3).1 ⟨r, ⟨hr, h6⟩, h⟩
    have h6 : l r = z := OnePoint.coe_injective ((hfin r (Ioo_subset_Icc_self h5)).symm.trans h)
    rw [← h6]; exact f3 r h5
  · obtain ⟨r, hr, h⟩ := hsurj _ h2
    refine ⟨r, hI' hr, ?_⟩
    rw [hfin r (Ioo_subset_Icc_self (hI' hr))]
    exact congrArg pt (f.F.injective (h.trans (Complex.ext (by simp) (by simp [h3]))))

end IGBlueprint.Lib.N78_Mzx
