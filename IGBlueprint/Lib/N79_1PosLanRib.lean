import IGBlueprint.Lib.N79_1PosLanGeo
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N64_7FinBdy
import IGBlueprint.Lib.N79_1CrossMeas

/-!
# Step 1a of 79.1, `LandStep`: the ribbon

The ribbon has the band of half width `2η` as its disk, the band of half width `η / 2` as its inner region, and the middle line as its model.
`Cht.valid`, `Cht.ends`, `Cht.landing`: the conditions of the third clause of 77.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked map_ofFun)

local notation "band" => N79_1Pos.band

variable {I : AnnularCut} {m : Bool → ℝ} {η δ : ℝ} {j : Bool} {f : SphereMap}

theorem ptband_open : IsOpen (pt '' band I m j δ) := OnePoint.isOpenMap_coe _ band_open

/-- The middle line. -/
def midPt (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (t : ℝ) : ℂ :=
  ((t * I.modulus : ℝ) : ℂ) + ((mark I j + m j * (t * I.modulus) : ℝ) : ℂ) * Complex.I

theorem midPt_re (t : ℝ) : (midPt I m j t).re = t * I.modulus := by simp [midPt]
theorem midPt_im (t : ℝ) : (midPt I m j t).im = mark I j + m j * (t * I.modulus) := by simp [midPt]
theorem midPt_hg (t : ℝ) : hg I m j (midPt I m j t) = 0 := by unfold hg; rw [midPt_re, midPt_im]; ring
theorem midPt_zero : midPt I m j 0 = mark I j * Complex.I := by apply Complex.ext <;> simp [midPt]
theorem midPt_one : midPt I m j 1 = (I.modulus : ℂ) + goal I m j * Complex.I := by apply Complex.ext <;> simp [midPt, goal_eq']
theorem midPt_cont : Continuous fun t : ℝ => pt (midPt I m j t) := continuous_pt.comp (by unfold midPt; fun_prop)

theorem midPt_band (hI : 0 < I.modulus) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : midPt I m j t ∈ band I m j δ := by
  refine ⟨?_, ?_⟩
  · show (midPt I m j t).re ∈ Ioo (0 : ℝ) I.modulus
    rw [midPt_re]; exact ⟨mul_pos ht.1 hI, by nlinarith [ht.2]⟩
  · show |hg I m j _| < _
    rw [midPt_hg, abs_zero]; exact mul_pos hδ hI

/-- The model curve. -/
def model (I : AnnularCut) (m : Bool → ℝ) (j : Bool) : Curve := Curve.ofFun fun t => pt (midPt I m j t)

theorem simple_ofFun {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1)) : (Curve.ofFun F).Simple := by
  have h : ∀ u : unitInterval, (⟨fun u : unitInterval => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩ : RawCurve) u = F u := fun _ => rfl
  rw [N17_2Chart.ofFun_eq h]
  exact N4_5B.simple_ofRaw fun a b e => Subtype.ext (hi a.2 b.2 e)

theorem midPt_inj (hI : 0 < I.modulus) : Function.Injective fun t : ℝ => pt (midPt I m j t) := fun a b e => by
  have := congrArg Complex.re (pt_injective e)
  rw [midPt_re, midPt_re] at this
  exact mul_right_cancel₀ hI.ne' this

theorem model_simple (hI : 0 < I.modulus) : (model I m j).Simple := simple_ofFun midPt_cont.continuousOn (midPt_inj hI).injOn

/-- Points of a curve given by a function. -/
theorem run_of {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).run t = F u ∧ (0 < t → 0 < u) ∧ (t < 1 → u < 1) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have z : φ 0 = 0 := hφ.toClk.zero
  have o : φ 1 = 1 := hφ.toClk.one
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · have := hφ.run 0 ⟨le_rfl, zero_le_one⟩; rwa [z] at this
  · have := hφ.run 1 ⟨zero_le_one, le_rfl⟩; rwa [o] at this
  · obtain ⟨u, hu, e⟩ := hφ.surj ht
    refine ⟨u, hu, by rw [← e]; exact hφ.run u hu, fun h => ?_, fun h => ?_⟩
    · refine lt_of_le_of_ne hu.1 fun h' => ?_
      rw [← h', z] at e; exact h.ne e
    · refine lt_of_le_of_ne hu.2 fun h' => ?_
      rw [h', o] at e; exact h.ne e.symm

/-- The closed outer edge with the pole. -/
def wall (I : AnnularCut) : Region := (pt '' {z : ℂ | z.re ≠ I.modulus})ᶜ

theorem wall_closed : IsClosed (wall I) :=
  (OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl

theorem mem_wall {z : ℂ} : pt z ∈ wall I ↔ z.re = I.modulus := by
  unfold wall
  rw [mem_compl_iff, pt_injective.mem_set_image]
  simp

/-- The part of the outer edge where the line has to land. -/
def slot (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : Region :=
  pt '' {z : ℂ | |z.im - goal I m j| < η * I.modulus} ∩ wall I ∩ frontier (pt '' band I m j (2 * η))

theorem slot_open : IsOpen (pt '' {z : ℂ | |z.im - goal I m j| < η * I.modulus}) :=
  OnePoint.isOpenMap_coe _ (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

/-- The ribbon. -/
def rib (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (f : SphereMap) : Ribbon where
  inner := pt '' band I m j (η / 2)
  outer := pt '' band I m j (2 * η)
  chart := f
  entry := pt (mark I j * Complex.I)
  exit := pt ((I.modulus : ℂ) + goal I m j * Complex.I)
  endFlanks := closure (pt '' band I m j (η / 2)) \ pt '' band I m j (2 * η)
  model := model I m j

variable (hη : 0 < η) (h : Cht I m j (2 * η) f)
include hη h

theorem inner_sub : pt '' band I m j (η / 2) ⊆ pt '' band I m j (2 * η) := image_mono (band_mono h.mod (by linarith))

theorem Cht.valid : (rib I m η j f).valid := by
  have hI := h.mod
  obtain ⟨h1, h2, h3⟩ := run_of (midPt_cont (I := I) (m := m) (j := j)).continuousOn
  refine ⟨h.chart, inner_sub hη h, ?_, ?_, model_simple hI, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1, hn⟩
  · intro x hx
    show x ∈ frontier (pt '' band I m j (2 * η))
    rw [ptband_open.frontier_eq]
    exact ⟨closure_mono (inner_sub hη h) hx.1, hx.2⟩
  · show (model I m j).start = _
    unfold model; rw [h1, midPt_zero]; rfl
  · show (model I m j).finish = _
    unfold model; rw [h2, midPt_one]; rfl
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, e, a, b⟩ := h3 t (Ioo_subset_Icc_self ht)
    show (model I m j).run t ∈ pt '' band I m j (η / 2)
    unfold model; rw [e]
    exact ⟨_, midPt_band hI (by linarith) ⟨a ht.1, b ht.2⟩, rfl⟩

/-- The chart near a point of the middle line in the closed half-plane. -/
theorem near_mid {x : Sph} (hx : x ∈ closure half) {t : ℝ} (e : f x = pt (midPt I m j t)) :
    ∀ᶠ u in 𝓝[half] x, f u ∈ pt '' band I m j (η / 2) := by
  have hO : IsOpen (pt '' {w | |hg I m j w| < η / 2 * I.modulus}) :=
    OnePoint.isOpenMap_coe _ (isOpen_lt hg_cont.abs continuous_const)
  have h1 := ((h.chart.1.2 x hx).mono_left (nhdsWithin_mono x subset_closure)).eventually (hO.mem_nhds (by
    rw [e]; exact ⟨_, by show |hg I m j _| < _; rw [midPt_hg, abs_zero]; exact mul_pos (by linarith) h.mod, rfl⟩))
  filter_upwards [h1, self_mem_nhdsWithin] with u ⟨w, hw, e1⟩ hu
  obtain ⟨w', hw', e2⟩ := h.chart.1.1.2.2.1.mapsTo hu
  have := pt_injective (e1.trans e2.symm)
  subst this
  exact ⟨w, ⟨hw'.1, hw⟩, e1⟩

theorem Cht.ends : endsFull (rib I m η j f) := by
  have hI := h.mod
  refine ⟨ptband_open, eventually_sup.2 ⟨near_mid hη h pt_zero_mem (t := 0) (by rw [h.chart.2.1, midPt_zero]),
    near_mid hη h pole_mem (t := 1) (by rw [h.chart.2.2, midPt_one])⟩, ?_⟩
  set g := Function.invFunOn f (closure half) with hg'
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (f '' closure half) := N64_7Fin.inv_cont hK h.chart.1.2 h.inj
  have himg : f '' closure half = pt '' cban I m j (2 * η) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; obtain ⟨w, hw, e⟩ := h.maps hx; exact ⟨w, hw, e.symm⟩
    · rw [← closure_band hI h.pos, ← h.chart.1.1.2.2.1.image_eq]
      exact closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn h.chart.1.2).isClosed
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, pt (midPt I m j t) ∈ f '' closure half := fun t ht => by
    rw [himg]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [midPt_re]; exact ⟨mul_nonneg ht.1 hI.le, by nlinarith [ht.2]⟩
    · rw [midPt_hg, abs_zero]; exact h.width.le
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1, g (pt (midPt I m j t)) ∈ closure half ∧ f (g (pt (midPt I m j t))) = pt (midPt I m j t) := fun t ht =>
    ⟨Function.invFunOn_mem (hmem t ht), Function.invFunOn_eq (hmem t ht)⟩
  have hFc : ContinuousOn (fun t => g (pt (midPt I m j t))) (Icc 0 1) := hgc.comp midPt_cont.continuousOn hmem
  have hFm : ContinuousOn (fun t => f (g (pt (midPt I m j t)))) (Icc 0 1) :=
    midPt_cont.continuousOn.congr fun t ht => (hsp t ht).2
  obtain ⟨h1, h2, h3⟩ := run_of hFc
  refine ⟨Curve.ofFun fun t => g (pt (midPt I m j t)), simple_ofFun hFc fun a ha b hb e => midPt_inj (m := m) (j := j) hI ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show pt _ = pt _
    rw [← (hsp a ha).2, ← (hsp b hb).2]; exact congrArg f e
  · rw [h1]
    refine h.inj (hsp 0 ⟨le_rfl, zero_le_one⟩).1 pt_zero_mem ?_
    rw [(hsp 0 ⟨le_rfl, zero_le_one⟩).2, h.chart.2.1, midPt_zero]
  · rw [h2]
    refine h.inj (hsp 1 ⟨zero_le_one, le_rfl⟩).1 pole_mem ?_
    rw [(hsp 1 ⟨zero_le_one, le_rfl⟩).2, h.chart.2.2, midPt_one]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, e, -⟩ := h3 t ht
    rw [e]; exact (hsp u hu).1
  · show (Curve.ofFun _).map f = model I m j
    rw [map_ofFun hFc hFm]
    refine N17_2Chart.ofFun_congr fun u => (hsp u u.2).2

theorem Cht.landing : trueLanding (wall I) (slot I m η j) (model I m j) := by
  have hI := h.mod
  obtain ⟨h1, h2, h3⟩ := run_of (midPt_cont (I := I) (m := m) (j := j)).continuousOn
  refine ⟨?_, fun x hx => hx.1.2, ?_⟩
  · unfold model; rw [h2]
    refine ⟨⟨⟨_, ?_, rfl⟩, mem_wall.2 (by rw [midPt_re, one_mul])⟩, ?_⟩
    · show |(midPt I m j 1).im - _| < _
      rw [midPt_im, one_mul, ← goal_eq', sub_self, abs_zero]; exact mul_pos hη hI
    · rw [ptband_open.frontier_eq, closure_band hI h.pos]
      refine ⟨⟨_, ⟨by rw [midPt_re, one_mul]; exact ⟨hI.le, le_rfl⟩, by rw [midPt_hg, abs_zero]; exact h.width.le⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw, e⟩
      rw [pt_injective e] at hw
      have := hw.1.2
      rw [midPt_re, one_mul] at this
      exact lt_irrefl _ this
  · refine (N79_1Cross.firstTime_eq_one _ _).2 fun t ht hw => ?_
    obtain ⟨u, hu, e, -, b⟩ := h3 t ht
    unfold model at hw
    rw [e, mem_wall, midPt_re] at hw
    have hu1 : u = 1 := by
      have : (u - 1) * I.modulus = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · exact absurd h4 hI.ne'
    by_contra hne
    exact absurd hu1 (b (lt_of_le_of_ne ht.2 hne)).ne

omit hη h in
theorem wall_disj : Disjoint (wall I) (pt '' band I m j (2 * η)) := by
  rw [disjoint_left]
  rintro _ hw ⟨w, hw', rfl⟩
  exact hw'.1.2.ne (mem_wall.1 hw)

end IGBlueprint.Lib.N79_1PosLan
