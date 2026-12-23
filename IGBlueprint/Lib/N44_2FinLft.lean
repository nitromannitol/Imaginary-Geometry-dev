import IGBlueprint.Lib.N44_2FinInt
import IGBlueprint.Lib.N43_5FinRgC

/-!
# Node 44.2, step `EdgeStep`: lifts through the slit chart of an arc

`P : PlnC c z x Φ τ op sd ot` is the slit chart of a simple arc `c` from `z` to the real point `x`. The real points below `0` and above
`ot` correspond to the real points on the left and on the right of `x`. A compact connected set which meets the arc at most in its seed
has a compact connected lift.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)

variable {c : Curve} {z : ℂ} {x : ℝ} {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ}

/-- The value of the chart at a real point. -/
def rv (Φ : ℂ → ℂ) (t : ℝ) : ℝ := (Φ t).re

theorem hbar_cases {w : ℂ} (hw : w ∈ Hbar) : w ∈ H ∨ ∃ t : ℝ, w = t := by
  rcases (show 0 ≤ w.im from hw).lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨w.re, Complex.ext (by simp) (by simp [← h])⟩

section Pln

variable (P : PlnC c z x Φ τ op sd ot)
include P

theorem contR : Continuous fun t : ℝ => Φ t := P.cont.comp_continuous Complex.continuous_ofReal fun t => by show 0 ≤ (t : ℂ).im; simp

theorem contV : Continuous (rv Φ) := Complex.continuous_re.comp (contR P)

theorem real_low {t : ℝ} (ht : t ≤ 0) : Φ t = (rv Φ t : ℝ) := Complex.ext (by simp [rv]) (by simpa using (P.realL t ht).1)

theorem real_high {t : ℝ} (ht : ot ≤ t) : Φ t = (rv Φ t : ℝ) := Complex.ext (by simp [rv]) (by simpa using (P.realR t ht).1)

theorem rv_zero : rv Φ 0 = x := by have := P.at0; simp only [rv]; rw [this]; simp

theorem rv_ot : rv Φ ot = x := by have := P.atT; simp only [rv]; rw [this]; simp

/-- **The order on the left** of the landing point. -/
theorem mono_low {s t : ℝ} (hst : s < t) (ht : t ≤ 0) : rv Φ s < rv Φ t := by
  rcases ht.eq_or_lt with h | h
  · rw [h, rv_zero P]; exact P.ltL s (by linarith)
  by_contra hcon
  obtain ⟨M, h1, h2⟩ := ((P.bot.eventually (eventually_lt_atBot (rv Φ t))).and (eventually_lt_atBot s)).exists
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le (contV P).continuousOn (show rv Φ t ∈ Icc _ _ from ⟨h1.le, not_lt.1 hcon⟩)
  have h3 : u = t := P.injO (rv Φ t : ℝ) (by simp) (by exact_mod_cast (P.ltL t h).ne) u t
    (by rw [real_low P (by linarith [hu.2]), hu']) (real_low P ht)
  linarith [hu.2]

/-- **The order on the right** of the landing point. -/
theorem mono_high {s t : ℝ} (hst : s < t) (hs : ot ≤ s) : rv Φ s < rv Φ t := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, rv_ot P]; exact P.ltR t (by linarith)
  by_contra hcon
  obtain ⟨M, h1, h2⟩ := ((P.top.eventually (eventually_gt_atTop (rv Φ s))).and (eventually_gt_atTop t)).exists
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le (contV P).continuousOn (show rv Φ s ∈ Icc _ _ from ⟨not_lt.1 hcon, h1.le⟩)
  have h3 : u = s := P.injO (rv Φ s : ℝ) (by simp) (by exact_mod_cast (P.ltR s h).ne') u s
    (by rw [real_high P (by linarith [hu.1]), hu']) (real_high P hs)
  linarith [hu.1]

/-- **The coordinate** of a real point. -/
theorem exists_crd {v : ℝ} (hv : v ≠ x) : ∃ t : ℝ, Φ t = v ∧ (v < x → t < 0) ∧ (x < v → ot < t) := by
  rcases lt_or_gt_of_ne hv with h | h
  · obtain ⟨M, h1, h2⟩ := ((P.bot.eventually (eventually_lt_atBot v)).and (eventually_lt_atBot 0)).exists
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le (contV P).continuousOn (show v ∈ Icc _ _ from ⟨h1.le, by rw [rv_zero P]; exact h.le⟩)
    refine ⟨u, by rw [real_low P hu.2, hu'], fun _ => lt_of_le_of_ne hu.2 fun h0 => ?_, fun h' => absurd h' (not_lt.2 h.le)⟩
    rw [h0, rv_zero P] at hu'; exact hv hu'.symm
  · obtain ⟨M, h1, h2⟩ := ((P.top.eventually (eventually_gt_atTop v)).and (eventually_gt_atTop ot)).exists
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h2.le (contV P).continuousOn (show v ∈ Icc _ _ from ⟨by rw [rv_ot P]; exact h.le, h1.le⟩)
    refine ⟨u, by rw [real_high P hu.1, hu'], fun h' => absurd h' (not_lt.2 h.le), fun _ => lt_of_le_of_ne hu.1 fun h0 => ?_⟩
    rw [← h0, rv_ot P] at hu'; exact hv hu'.symm

/-- A real point with a real value is not on the banks. -/
theorem out_of_real (hA : ArcC c z x) {t v : ℝ} (h : Φ t = v) (hv : v ≠ x) : t < 0 ∨ ot < t := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h1 := P.mid t hcon
  rw [h] at h1
  rcases hA.cases h1 with h2 | ⟨w, hw, h2⟩
  · exact hv (Complex.ofReal_injective (OnePoint.coe_injective h2))
  · have h3 : 0 < w.im := hw
    rw [show w = (v : ℂ) from OnePoint.coe_injective h2] at h3
    simp at h3

/-- **The coordinates have the order of the points**, on each side of the landing point. -/
theorem crd_lt (hA : ArcC c z x) {s t u v : ℝ} (hs : Φ s = u) (ht : Φ t = v) (hu : u ≠ x) (hv : v ≠ x) :
    ((v < x ↔ t < 0) ∧ (x < v ↔ ot < t)) ∧ (u < v → v < x → s < t) ∧ (u < v → x < u → s < t) := by
  have key : ∀ {t v : ℝ}, Φ t = v → v ≠ x → (v < x ↔ t < 0) ∧ (x < v ↔ ot < t) := fun {t v} ht hv => by
    have o1 := P.sdp
    have o2 := P.otp
    have e : rv Φ t = v := by simp [rv, ht]
    have h1 : t < 0 → v < x := fun h => e ▸ P.ltL t h
    have h2 : ot < t → x < v := fun h => e ▸ P.ltR t h
    rcases out_of_real P hA ht hv with h | h
    · exact ⟨⟨fun _ => h, h1⟩, fun h' => absurd (h1 h) (not_lt.2 h'.le), fun h' => by linarith⟩
    · exact ⟨⟨fun h' => absurd (h2 h) (not_lt.2 h'.le), fun h' => by linarith⟩, fun _ => h, h2⟩
  have es : rv Φ s = u := by simp [rv, hs]
  have et : rv Φ t = v := by simp [rv, ht]
  refine ⟨key ht hv, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h3 := (key hs hu).1.1 (h1.trans h2)
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h4 | h4
    · rw [h4, es] at et; exact h1.ne et
    · have := mono_low P h4 h3.le; rw [es, et] at this; linarith
  · have h3 := (key ht hv).2.1 (h2.trans h1)
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h4 | h4
    · rw [h4, es] at et; exact h1.ne et
    · have := mono_high P h4 h3.le; rw [es, et] at this; linarith

/-- The seed has one coordinate. -/
theorem crd_seed (hA : ArcC c z x) {t : ℝ} (h : Φ t = z) : t = sd := by
  have hz : 0 < z.im := hA.seed
  rcases le_or_gt t 0 with h1 | h1
  · have := (P.realL t h1).1; rw [h] at this; exact absurd this hz.ne'
  rcases le_or_gt ot t with h2 | h2
  · have := (P.realR t h2).1; rw [h] at this; exact absurd this hz.ne'
  rcases le_total t sd with h3 | h3
  · exact P.injL ⟨h1.le, h3⟩ ⟨P.sdp.le, le_rfl⟩ (h.trans P.atS.symm)
  · exact P.injR ⟨h3, h2.le⟩ ⟨le_rfl, P.otp.le⟩ (h.trans P.atS.symm)

/-- **A point which is on the arc at most as the seed has one coordinate.** -/
theorem one_pre (hA : ArcC c z x) {p : ℂ} (hp : p ∈ c.finiteTrace → p = z) {u v : ℂ} (hu : u ∈ Hbar) (hv : v ∈ Hbar) (h1 : Φ u = p)
    (h2 : Φ v = p) : u = v := by
  have hin : ∀ w ∈ H, ∀ t : ℝ, Φ w = p → Φ t = p → False := fun w hw t h1 h2 => by
    have h3 := P.conf.2.mapsTo hw
    rw [h1] at h3
    rcases le_or_gt t 0 with h4 | h4
    · have h5 := (P.realL t h4).1; rw [h2] at h5; exact absurd h5 (show 0 < p.im from h3.1).ne'
    rcases le_or_gt ot t with h5 | h5
    · have h5 := (P.realR t h5).1; rw [h2] at h5; exact absurd h5 (show 0 < p.im from h3.1).ne'
    · have := P.mid t ⟨h4.le, h5.le⟩; rw [h2] at this; exact h3.2 this
  rcases hbar_cases hu with h3 | ⟨s, rfl⟩ <;> rcases hbar_cases hv with h4 | ⟨t, rfl⟩
  · exact P.conf.2.injOn h3 h4 (h1.trans h2.symm)
  · exact (hin u h3 t h1 h2).elim
  · exact (hin v h4 s h2 h1).elim
  · by_cases hc : p ∈ c.finiteTrace
    · have e := hp hc
      rw [crd_seed P hA (h1.trans e), crd_seed P hA (h2.trans e)]
    · have hs : ∀ r : ℝ, Φ r = p → p.im = 0 := fun r hr => by
        rcases le_or_gt r 0 with h4 | h4
        · have := (P.realL r h4).1; rwa [hr] at this
        rcases le_or_gt ot r with h5 | h5
        · have := (P.realR r h5).1; rwa [hr] at this
        · have := P.mid r ⟨h4.le, h5.le⟩; rw [hr] at this; exact absurd this hc
      have hne : p ≠ x := fun e => hc (by rw [e]; show pt (x : ℂ) ∈ c.trace; rw [show pt (x : ℂ) = c.finish from hA.finish.symm]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      exact congrArg _ (P.injO p (hs s h1) hne s t h1 h2)

/-- The points off the arc, and its seed, are values. -/
theorem exists_pre {p : ℂ} (hp0 : p ∈ Hbar) (hp : p ∈ c.finiteTrace → p = z) (hx : p ≠ x) : ∃ u ∈ Hbar, Φ u = p := by
  by_cases hc : p ∈ c.finiteTrace
  · exact ⟨sd, by show 0 ≤ (sd : ℂ).im; simp, by rw [P.atS, hp hc]⟩
  rcases hbar_cases hp0 with h | ⟨v, rfl⟩
  · obtain ⟨u, hu, h1⟩ := P.conf.2.surjOn (show p ∈ H \ c.finiteTrace from ⟨h, hc⟩)
    exact ⟨u, le_of_lt (show 0 < u.im from hu), h1⟩
  · obtain ⟨t, ht, -⟩ := exists_crd P (v := v) (by exact_mod_cast hx)
    exact ⟨t, by show 0 ≤ (t : ℂ).im; simp, ht⟩

theorem lift_compact {S : Set ℂ} (hS : IsCompact S) : IsCompact (Hbar ∩ Φ ⁻¹' S) := by
  have hcl : IsClosed (Hbar : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
  refine Metric.isCompact_of_isClosed_isBounded (P.cont.preimage_isClosed_of_isClosed hcl hS.isClosed) ?_
  have h1 : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 Hbar, Φ w ∉ S := P.inf.eventually (isBounded_def.1 hS.isBounded)
  rw [eventually_inf_principal] at h1
  refine isBounded_def.2 (h1.mono fun w hw h => hw h.1 h.2)

/-- **The lift of a compact connected set.** -/
theorem lift_conn (hA : ArcC c z x) {S : Set ℂ} (hS : IsCompact S) (hc : IsPreconnected S) (h0 : S ⊆ Hbar)
    (h1 : ∀ p ∈ S, p ∈ c.finiteTrace → p = z) : IsPreconnected (Hbar ∩ Φ ⁻¹' S) := by
  set L := Hbar ∩ Φ ⁻¹' S with hL
  have hLc : IsCompact L := lift_compact P hS
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  set f : L → ℂ := fun u => Φ u with hf
  have hfc : Continuous f := (P.cont.mono inter_subset_left).domRestrict
  have hinj : Function.Injective f := fun u v h => Subtype.ext (one_pre P hA (h1 _ u.2.2) u.2.1 v.2.1 rfl h.symm)
  have hnx : ∀ p ∈ S, p ≠ x := fun p hp e => by
    have h2 : p ∈ c.finiteTrace := by
      rw [e]; show pt (x : ℂ) ∈ c.trace
      rw [show pt (x : ℂ) = c.finish from hA.finish.symm]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h3 := h1 p hp h2
    have h4 : 0 < z.im := hA.seed
    rw [← h3, e] at h4; simp at h4
  have hr : S ⊆ range f := fun p hp => by
    obtain ⟨u, hu, h2⟩ := exists_pre P (h0 hp) (h1 p hp) (hnx p hp)
    exact ⟨⟨u, hu, by show Φ u ∈ S; rw [h2]; exact hp⟩, h2⟩
  have h2 := hc.preimage_of_isClosedMap hinj hfc.isClosedMap hr
  have h3 : f ⁻¹' S = univ := eq_univ_of_forall fun u => u.2.2
  rw [h3] at h2
  have h4 := h2.image Subtype.val continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at h4

/-- **Convergence of the coordinates.** -/
theorem crd_tendsto {ι : Type*} {l : Filter ι} {u : ι → ℂ} (hu : ∀ᶠ i in l, u i ∈ Hbar) {p t : ℂ} (h : Tendsto (Φ ∘ u) l (𝓝 p))
    (h1 : ∀ v ∈ Hbar, Φ v = p → v = t) : Tendsto u l (𝓝 t) := by
  have hcl : IsClosed (Hbar : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
  have hK : IsCompact (Hbar ∩ Φ ⁻¹' closedBall p 1) := lift_compact P (isCompact_closedBall p 1)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun v hv hc => ?_
  · filter_upwards [hu, h.eventually (closedBall_mem_nhds p one_pos)] with i h2 h3 using ⟨h2, h3⟩
  · refine h1 v hv.1 ?_
    have h2 : ClusterPt v (map u l) := hc
    have h3 : map u l ≤ 𝓟 Hbar := le_principal_iff.2 hu
    have h4 : NeBot (𝓝 v ⊓ map u l) := h2
    have h5 : Tendsto Φ (𝓝 v ⊓ map u l) (𝓝 (Φ v)) := (P.cont v hv.1).mono_left (inf_le_inf_left _ h3)
    have h6 : Tendsto Φ (𝓝 v ⊓ map u l) (𝓝 p) := (tendsto_map'_iff.2 h).mono_left inf_le_right
    exact tendsto_nhds_unique h5 h6

end Pln

end IGBlueprint.Lib.N44_2Fin
