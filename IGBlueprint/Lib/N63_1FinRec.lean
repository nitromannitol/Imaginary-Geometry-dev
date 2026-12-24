import IGBlueprint.Lib.N63_1FinRfl
import IGBlueprint.Lib.N63_1FinArs

/-!
# Node 63.1: the fresh shores and the records, from a map which is real on the fresh shores

`Shr Φ e`: the map `Φ` of the closed half-plane fixes the pole, is injective in the open half-plane, is real on the fresh shores and does not
take the value `0` there. Then each fresh shore goes to its half-line, increasing, with half neighbourhoods (`Shr.mono`, `Shr.maps`, `Shr.nhd`), each
other real value of `Φ` is on the near side of the values on the fresh shore (`Shr.far`), and the visits of an arc are records (`Shr.record`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)

variable {K : ℝ} {e : Side → ℝ} {s s' : Side} {Φ : SphereMap}

/-- The fresh shore. -/
theorem fr_eq (he : Dep e) (hs : ft e s ≠ pole) : fr e s = realPt '' {x | s.sign * pos e s < s.sign * x} := by
  unfold fr
  rw [ite_eq_right hs]
  unfold neS olS
  rw [ft_eq hs]
  exact new_facts (pos_ray he hs)

theorem fr_iff (he : Dep e) {x : ℝ} : realPt x ∈ fr e s ↔ ft e s ≠ pole ∧ s.sign * pos e s < s.sign * x :=
  ⟨fr_mem he, fun h => by rw [fr_eq he h.1]; exact ⟨x, h.2, rfl⟩⟩

/-- **The map of the common disk to the outer coordinate.** -/
structure Shr (Φ : SphereMap) (e : Side → ℝ) : Prop where
  inc : Inc Φ
  inf : Φ pole = pole
  real : ∀ s, ∀ p ∈ fr e s, Φ p ∈ range realPt
  nz : ∀ s, ∀ p ∈ fr e s, Φ p ≠ pt 0

/-- The real coordinate of the map. -/
def cor (Φ : SphereMap) (x : ℝ) : ℝ := (value (Φ (realPt x))).re

theorem Shr.val (h : Shr Φ e) {x : ℝ} (hx : realPt x ∈ fr e s) : Φ (realPt x) = realPt (cor Φ x) := by
  obtain ⟨y, hy⟩ := h.real s _ hx
  unfold cor
  rw [← hy]
  rfl

theorem set_open (c : ℝ) : IsOpen {x : ℝ | c < s.sign * x} := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem set_ord (c : ℝ) : OrdConnected {x : ℝ | c < s.sign * x} := ⟨fun x hx y hy z hz => by
  cases s
  · have hy' : c < (-1 : ℝ) * y := hy
    show c < (-1 : ℝ) * z
    linarith [hz.2]
  · have hx' : c < (1 : ℝ) * x := hx
    show c < (1 : ℝ) * z
    linarith [hz.1]⟩

theorem Shr.nhds (h : Shr Φ e) (he : Dep e) {x : ℝ} (hx : realPt x ∈ fr e s) : ∀ᶠ y in 𝓝 x, Φ (realPt y) ∈ range realPt := by
  obtain ⟨h1, h2⟩ := (fr_iff he).1 hx
  filter_upwards [(set_open _).mem_nhds h2] with y hy
  exact h.real s _ ((fr_iff he).2 ⟨h1, hy⟩)

/-- **The coordinate is increasing on a fresh shore.** -/
theorem Shr.mono (h : Shr Φ e) (he : Dep e) : StrictMonoOn (cor Φ) (realPt ⁻¹' fr e s) := by
  by_cases hs : ft e s = pole
  · intro x hx
    exact absurd hs ((fr_iff he).1 hx).1
  · have e1 : realPt ⁻¹' fr e s = {x | s.sign * pos e s < s.sign * x} := by
      ext x; exact (fr_iff he).trans (and_iff_right hs)
    rw [e1]
    exact h.inc.mono (set_open _) (set_ord _) fun y hy => h.real s _ ((fr_iff he).2 ⟨hs, hy⟩)

/-- On its side the coordinate goes to infinity, and takes all values beyond a taken one. -/
theorem Shr.onto (h : Shr Φ e) (he : Dep e) {x v : ℝ} (hx : realPt x ∈ fr e s) (hv : s.sign * cor Φ x ≤ s.sign * v) :
    ∃ y, realPt y ∈ fr e s ∧ s.sign * x ≤ s.sign * y ∧ cor Φ y = v := by
  obtain ⟨hs, hx1⟩ := (fr_iff he).1 hx
  have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hmem : ∀ t : ℝ, s.sign * x ≤ t → realPt (s.sign * t) ∈ fr e s := fun t ht => (fr_iff he).2 ⟨hs, by
    rw [← mul_assoc, hss, one_mul]; exact hx1.trans_le ht⟩
  -- the coordinate in the clock of the side
  set k : ℝ → ℝ := fun t => s.sign * cor Φ (s.sign * t) with hk
  have hcont : ContinuousOn k (Ici (s.sign * x)) := by
    intro t ht
    obtain ⟨-, d, -, hd⟩ := h.inc.near (h.nhds he (hmem t ht))
    have h1 : ContinuousAt (cor Φ) (s.sign * t) := hd.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => s.sign * t) t := (continuous_const.mul continuous_id).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => s.sign * t) h1 h2)).continuousWithinAt
  have hmono : StrictMonoOn k (Ici (s.sign * x)) := by
    intro a ha b hb hab
    have hm := h.mono (s := s) he
    cases s
    · have h1 := hm (hmem b hb) (hmem a ha) (by show (-1:ℝ) * b < (-1) * a; linarith)
      show (-1 : ℝ) * cor Φ ((-1) * a) < (-1) * cor Φ ((-1) * b)
      have h1' : cor Φ ((-1) * b) < cor Φ ((-1) * a) := h1
      linarith
    · have h1 := hm (hmem a ha) (hmem b hb) (by show (1:ℝ) * a < 1 * b; linarith)
      show (1 : ℝ) * cor Φ (1 * a) < 1 * cor Φ (1 * b)
      have h1' : cor Φ (1 * a) < cor Φ (1 * b) := h1
      linarith
  -- a large value
  have hbig : ∃ t ∈ Ici (s.sign * x), s.sign * v ≤ k t := by
    by_contra hcon
    push Not at hcon
    have h1 : Tendsto (fun t : ℝ => realPt (s.sign * t)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨N12_1Fin.real_far s, Eventually.of_forall fun t => realPt_mem _⟩
    have h2 : Tendsto (fun t : ℝ => Φ (realPt (s.sign * t))) atTop (𝓝 (Φ pole)) :=
      (h.inc.cont _ N17_2Chart.pole_mem).tendsto.comp h1
    rw [h.inf] at h2
    have h3 : IsCompact (realPt '' Icc (-(|cor Φ x| + |v|)) (|cor Φ x| + |v|)) :=
      isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    have h4 : (realPt '' Icc (-(|cor Φ x| + |v|)) (|cor Φ x| + |v|))ᶜ ∈ 𝓝 pole :=
      h3.isClosed.isOpen_compl.mem_nhds (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw)
    obtain ⟨t, ht1, ht2⟩ := ((h2.eventually h4).and (eventually_ge_atTop (s.sign * x))).exists
    refine ht1 ⟨cor Φ (s.sign * t), ?_, (h.val (hmem t ht2)).symm⟩
    have h5 := hcon t ht2
    have h6 : k (s.sign * x) ≤ k t := hmono.monotoneOn self_mem_Ici ht2 ht2
    have h7 : k (s.sign * x) = s.sign * cor Φ x := by
      show s.sign * cor Φ (s.sign * (s.sign * x)) = _
      rw [← mul_assoc, hss, one_mul]
    rw [h7] at h6
    have h8 : k t = s.sign * cor Φ (s.sign * t) := rfl
    rw [h8] at h5 h6
    have g1 := abs_le.1 (le_refl |cor Φ x|)
    have g2 := abs_le.1 (le_refl |v|)
    cases s
    · have h5' : (-1 : ℝ) * cor Φ ((-1) * t) < (-1) * v := h5
      have h6' : (-1 : ℝ) * cor Φ x ≤ (-1) * cor Φ ((-1) * t) := h6
      show cor Φ ((-1) * t) ∈ _
      exact ⟨by linarith, by linarith⟩
    · have h5' : (1 : ℝ) * cor Φ (1 * t) < 1 * v := h5
      have h6' : (1 : ℝ) * cor Φ x ≤ 1 * cor Φ (1 * t) := h6
      show cor Φ (1 * t) ∈ _
      exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hvt⟩ := hbig
  have hkx : k (s.sign * x) ≤ s.sign * v := by
    show s.sign * cor Φ (s.sign * (s.sign * x)) ≤ _
    rw [← mul_assoc, hss, one_mul]; exact hv
  obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self) ⟨hkx, hvt⟩
  refine ⟨s.sign * r, hmem r hr.1, ?_, ?_⟩
  · rw [← mul_assoc, hss, one_mul]; exact hr.1
  · have h1 : s.sign * (s.sign * cor Φ (s.sign * r)) = s.sign * (s.sign * v) := congrArg (s.sign * ·) hrv
    rwa [← mul_assoc, ← mul_assoc, hss, one_mul, one_mul] at h1

/-- **Each other real value is on the near side** of the values on the fresh shore. -/
theorem Shr.far (h : Shr Φ e) (he : Dep e) {x v : ℝ} (hx : realPt x ∈ fr e s) {p : Sph} (hp : p ∈ closure half) (hpf : p ∉ fr e s)
    (hv : Φ p = realPt v) : s.sign * v < s.sign * cor Φ x := by
  by_contra hn
  push Not at hn
  obtain ⟨y, hy, -, e1⟩ := h.onto he hx hn
  refine h.inc.sep (h.nhds he hy) hp (fun e2 => hpf (e2 ▸ hy)) ?_
  rw [hv, h.val hy, e1]

/-- **The fresh shore goes to its half-line.** -/
theorem Shr.maps (h : Shr Φ e) (he : Dep e) : MapsTo Φ (fr e s) s.physicalRay := by
  intro p hp
  obtain ⟨x, rfl⟩ : ∃ x, realPt x = p := by
    by_cases hs : ft e s = pole
    · unfold fr at hp
      rw [ite_eq_left hs] at hp
      exact absurd hp (notMem_empty _)
    · rw [fr_eq he hs] at hp
      exact ⟨_, hp.choose_spec.2⟩
  refine ⟨cor Φ x, ?_, (h.val hp).symm⟩
  show 0 < s.sign * cor Φ x
  by_contra hn
  push Not at hn
  obtain ⟨y, hy, -, e1⟩ := h.onto he hp (v := 0) (by rw [mul_zero]; exact hn)
  refine h.nz s _ hy ?_
  rw [h.val hy, e1]; exact N7_3Fin.realPt_zero

/-- **Half neighbourhoods.** -/
theorem Shr.nhd (h : Shr Φ e) (he : Dep e) {x : ℝ} (hx : realPt x ∈ fr e s) : ∃ r > 0,
    let B := pt '' (Metric.closedBall (x : ℂ) r ∩ closure H)
    ContinuousOn Φ B ∧ InjOn Φ B ∧ Φ '' B ∈ 𝓝[closure half] (Φ (realPt x)) := by
  obtain ⟨⟨r, hr, H⟩, -⟩ := h.inc.near (h.nhds he hx)
  exact ⟨r, hr, H r hr le_rfl⟩

/-- **The visits of an arc to the fresh shores are records.** -/
theorem Shr.record (h : Shr Φ e) (he : Dep e) {A : Curve} (hA : A.trace ⊆ closure half) (ho : Rec e A s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hm : A.run t ∈ fr e s) : ((A.part 0 t).map Φ).recordAt 1 s := by
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hrun : ∀ p ∈ unitInterval, (A.part 0 t).run p = A.run (t * p) := fun p hp => N17_1Fin.part_run A htI hp
  have hmem : ∀ p ∈ unitInterval, t * p ∈ unitInterval := fun p hp => ⟨mul_nonneg ht.1.le hp.1, by nlinarith [hp.1, hp.2, ht.1, ht.2]⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, N17_3Fin.Clocked ((A.part 0 t).map Φ) (Φ ∘ (A.part 0 t).run) φ :=
    N17_3Fin.clocked_fun (h.inc.cont.comp (N17_2Window.continuous_run _).continuousOn fun p hp => by
      rw [hrun p hp]; exact hA ⟨_, hmem p hp, rfl⟩)
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hφ1 : φ 1 = 1 := by
    obtain ⟨u, hu, hu1⟩ := hφ.surj h1I
    have h2 := hφ.mono hu h1I hu.2
    rw [hu1] at h2
    exact le_antisymm (hφ.maps h1I).2 h2
  obtain ⟨x, hx⟩ : ∃ x, realPt x = A.run t := by
    rw [fr_eq he (by rintro e1; unfold fr at hm; rw [ite_eq_left e1] at hm; exact notMem_empty _ hm)] at hm
    exact ⟨_, hm.choose_spec.2⟩
  have hxf : realPt x ∈ fr e s := hx ▸ hm
  refine ⟨cor Φ x, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, e1⟩ := h.maps he hxf
    rw [h.val hxf] at e1
    rw [← realPt_inj e1]; exact hy
  · rw [← hφ1, hφ.run 1 h1I]
    show Φ ((A.part 0 t).run 1) = _
    rw [hrun 1 h1I, mul_one, ← hx, h.val hxf]
  · intro p hp y hy
    obtain ⟨u, hu, rfl⟩ := hφ.surj ⟨hp.1, hp.2.le⟩
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun e1 => hp.2.ne (by rw [e1, hφ1])
    rw [hφ.run u hu] at hy
    have hy' : Φ (A.run (t * u)) = realPt y := by rw [← hrun u hu]; exact hy
    have hut : t * u < t := by nlinarith [ht.1]
    have hc : A.run (t * u) ∈ closure half := hA ⟨_, hmem u hu, rfl⟩
    by_cases hf : A.run (t * u) ∈ fr e s
    · obtain ⟨w, hw⟩ : ∃ w, realPt w = A.run (t * u) := by
        rw [fr_eq he ((fr_iff he).1 hxf).1] at hf
        exact ⟨_, hf.choose_spec.2⟩
      have hwf : realPt w ∈ fr e s := hw ▸ hf
      have h1 := ho t ht x hx.symm hxf (t * u) ⟨(hmem u hu).1, hut⟩ w hw.symm hwf
      have h2 : y = cor Φ w := by rw [← hw, h.val hwf] at hy'; exact (realPt_inj hy').symm
      rw [h2]
      have hm := h.mono (s := s) he
      cases s
      · have h3 := hm hxf hwf (by have : (-1:ℝ) * w < (-1) * x := h1; linarith)
        show (-1 : ℝ) * _ < (-1) * _
        linarith
      · have h3 := hm hwf hxf (by have : (1:ℝ) * w < 1 * x := h1; linarith)
        show (1 : ℝ) * _ < 1 * _
        linarith
    · exact h.far he hxf hc hf hy'

end IGBlueprint.Lib.N63_1Fin
