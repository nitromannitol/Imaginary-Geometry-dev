import IGBlueprint.Lib.N4_6ClearArc
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6RationalWindow

/-! The observed part of a curve in a receiving chart has a continuous
physical clock, and every proper new real visit after a landing is on the
forward genuine bank whenever it remains in the common window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PhysicalRun

open IGBlueprint IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_6BankNhd
open IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6LandingDensity
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar)

/-- The physical point of the original canonical curve clock. -/
def bankRun (C : Cap) (A : BankView) (c : Curve) (t : ℝ) : ℂ :=
  value (InverseOn A.f (closure (onSphere C.inside)) (c.run t))

/-- Inside the chart neighborhood the physical point is finite and its two
original spherical and complex chart readings agree. -/
theorem bankRun_spec {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {t : ℝ} (ht : c.run t ∈ A.neighborhood C) :
    pt (bankRun C A c t) = InverseOn A.f (closure (onSphere C.inside)) (c.run t) ∧
      pt (bankRun C A c t) ∈ closure (onSphere C.inside) ∧ A.f (pt (bankRun C A c t)) = c.run t := by
  have he := inverse_spec hA ht
  have hpole : pole ∉ closure (onSphere C.inside) := hC.2.2.2.2.2.2.2
  have hfin : InverseOn A.f (closure (onSphere C.inside)) (c.run t) ≠ pole := fun he' => hpole (he' ▸ he.1)
  have hp : pt (bankRun C A c t) = InverseOn A.f (closure (onSphere C.inside)) (c.run t) := N4_5.pt_value' hfin
  exact ⟨hp,by rw [hp]; exact he.1,by rw [hp]; exact he.2⟩

/-- A proper observed canonical time interval has a continuous physical run. -/
theorem continuousOn_bankRun {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {D : Set ℝ} (hD : D ⊆ unitInterval) (hm : MapsTo c.run D (A.neighborhood C)) :
    ContinuousOn (bankRun C A c) D := by
  let f := InverseOn A.f (closure (onSphere C.inside))
  have hf := (continuousOn_inverse hA).comp ((N1_2.continuousOn_run c).mono hD) hm
  intro t ht
  have hpole : pole ∉ closure (onSphere C.inside) := hC.2.2.2.2.2.2.2
  have hfin : f (c.run t) ≠ pole := fun he => hpole (he ▸ (inverse_spec hA (hm ht)).1)
  exact ContinuousAt.comp_continuousWithinAt (f := f ∘ c.run) (g := value)
    (N4_5.continuousAt_value hfin) (hf t ht)

/-- At a cleared contact the observed curve remains in any prescribed open
physical neighborhood of that point for a nonempty further clock interval. -/
theorem exists_continuation_in_open {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {x : ℝ} (hx : x ∈ Ioo C.l C.r) {c : Curve} (hc : c.trace ⊆ closure half)
    {u t : ℝ} (hclear : A.clear C c u t x) {O : Set Sph} (hO : IsOpen O) (hxO : realPt x ∈ O) :
    ∃ b, t < b ∧ b < 1 ∧ ∀ τ ∈ Icc t b,
      c.run τ ∈ A.neighborhood C ∧ InverseOn A.f (closure (onSphere C.inside)) (c.run τ) ∈ O ∩ closure (onSphere C.inside) := by
  obtain ⟨b,htb,hb1,hb⟩ := exists_continuation_in_cap hC hA hx hc hclear
  let f := InverseOn A.f (closure (onSphere C.inside))
  have ht0 := hclear.1.trans hclear.2.1.le
  have hD : Icc t b ⊆ unitInterval := fun r hr => ⟨ht0.trans hr.1,hr.2.trans hb1.le⟩
  have hmap : MapsTo c.run (Icc t b) (A.neighborhood C) := fun r hr => hb ⟨r,hr,rfl⟩
  have hfc : ContinuousOn (f ∘ c.run) (Icc t b) := (continuousOn_inverse hA).comp ((N1_2.continuousOn_run c).mono hD) hmap
  have hft : f (c.run t) = realPt x := by
    rw [hclear.2.2.2.1]
    exact inverse_left hA (realPt_mem_closure hC (Ioo_subset_Icc_self hx))
  have h := (hfc t ⟨le_rfl,htb.le⟩).tendsto
  have hmem : (f ∘ c.run) t ∈ O := by change f (c.run t) ∈ O; rwa [hft]
  have hev := h.eventually (hO.mem_nhds hmem)
  obtain ⟨δ,hδ,hδO⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let b' := t+min δ (b-t)/2
  have htb' : t < b' := by dsimp [b']; linarith [lt_min hδ (sub_pos.2 htb)]
  have hb'b : b' < b := by dsimp [b']; linarith [min_le_right δ (b-t)]
  refine ⟨b',htb',hb'b.trans hb1,fun r hr => ?_⟩
  have hrb : r ∈ Icc t b := ⟨hr.1,hr.2.trans hb'b.le⟩
  have hrd : dist r t < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hr.1)]
    dsimp [b'] at hr
    linarith [hr.2,min_le_left δ (b-t)]
  exact ⟨hb ⟨r,hrb,rfl⟩,hδO hrd hrb,(inverse_spec hA (hb ⟨r,hrb,rfl⟩)).1⟩

/-- At a later real contact in the same genuine bank the physical coordinate
is strictly forward of the stopped record. -/
theorem real_after_record {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : 0 < a.life) (hs : SimpleStage a)
    {i : ℝ≥0} (hi : (i : ℝ≥0∞) < a.life) (hrec : NewRecord a s i)
    {x y : ℝ} (hx : x ∈ Ioo C.l C.r) (hy : y ∈ Ioo C.l C.r)
    (hcontact : pt (a.η i) = A.f (realPt x)) {t : ℝ} (hit : cl a i < t) (ht : t < 1)
    (hAt : a.path.run t = A.f (realPt y)) : s.sign*x < s.sign*y := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  obtain ⟨j,hj,hcj,hjt⟩ := exists_alive_time_of_run hg hW h0 hl ⟨(cl_mem a i).1.trans hit.le,ht⟩
  have hij : i < j := by
    by_contra! hn
    have hh := cl_mono a hn
    rw [hcj] at hh
    exact hit.not_ge hh
  obtain ⟨w,hw,he,-⟩ := hA.2.2.2.2.2.2.2.2 y hy
  have hη : a.η j = (w : ℂ) := OnePoint.coe_injective (hjt.symm.trans (hAt.trans he))
  have him : (a.η j).im = 0 := by rw [hη]; simp
  obtain ⟨s',hrec'⟩ := hs.2.1 j (zero_le.trans_lt hij) hj him
  have hside := hrec'.2.1
  rw [hη,ofReal_re] at hside
  have hss : s' = s := by cases s <;> cases s' <;> simp [Side.ray,Side.sign] at hw hside ⊢ <;> linarith
  subst s'
  have horder := hrec'.2.2 i hij hrec.1
  let f := fun z : ℝ => (value (A.f (realPt z))).re
  have hfx : f x = (a.η i).re := by unfold f; rw [← hcontact]; rfl
  have hfy : f y = (a.η j).re := by unfold f; rw [he,hη]; rfl
  rw [← hfx,← hfy] at horder
  have hf := hA.2.2.2.2.2.2.2.1
  cases s
  · have hlt : f y < f x := by simpa [Side.sign] using horder
    have hlt' := (hf.lt_iff_lt (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)).1 hlt
    simpa [Side.sign] using hlt'
  · have hlt : f x < f y := by simpa [Side.sign] using horder
    have hlt' := (hf.lt_iff_lt (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)).1 hlt
    simpa [Side.sign] using hlt'

end IGBlueprint.Lib.N4_6PhysicalRun
