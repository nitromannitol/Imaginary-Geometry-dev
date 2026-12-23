import IGBlueprint.Lib.N50_2FinJon
import IGBlueprint.Lib.N48_4FinTil

/-!
# Node 50.2: a curve on the clock of a function

`Pm X r p q φ`: the curve `X` runs along the function `r` on `[p, q]`, in the strictly increasing clock `φ`. The first times, the visits and the
pieces of `X` are read from `r`. `exists_pm`: an injective function has such a curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run)
open IGBlueprint.Lib.N57_2Fin (fmem)

local notation "I" => unitInterval

/-- The curve `X` runs along `r` on `[p, q]`, in the clock `φ`. -/
structure Pm (X : Curve) (r : ℝ → Sph) (p q : ℝ) (φ : ℝ → ℝ) : Prop where
  lt : p < q
  mono : StrictMonoOn φ (Icc p q)
  maps : MapsTo φ (Icc p q) I
  surj : SurjOn φ (Icc p q) I
  run : ∀ t ∈ Icc p q, X.run (φ t) = r t

namespace Pm
variable {X : Curve} {r : ℝ → Sph} {p q : ℝ} {φ : ℝ → ℝ} (h : Pm X r p q φ) {s t : ℝ} {z : Sph}
include h

theorem mp : p ∈ Icc p q := ⟨le_rfl, h.lt.le⟩
theorem mq : q ∈ Icc p q := ⟨h.lt.le, le_rfl⟩

theorem zero : φ p = 0 := by
  obtain ⟨t, ht, e⟩ := h.surj (show (0:ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
  exact le_antisymm ((h.mono.monotoneOn h.mp ht ht.1).trans e.le) (h.maps h.mp).1

theorem one : φ q = 1 := by
  obtain ⟨t, ht, e⟩ := h.surj (show (1:ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)
  exact le_antisymm (h.maps h.mq).2 (e.ge.trans (h.mono.monotoneOn ht h.mq ht.2))

theorem start : X.start = r p := by have := h.run p h.mp; rwa [h.zero] at this
theorem finish : X.finish = r q := by have := h.run q h.mq; rwa [h.one] at this

theorem img (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) : X.run '' Icc (φ s) (φ t) = r '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h.surj ⟨(h.maps hs).1.trans hu.1, hu.2.trans (h.maps ht).2⟩
    exact ⟨v, ⟨(h.mono.le_iff_le hs hv).1 hu.1, (h.mono.le_iff_le hv ht).1 hu.2⟩, (h.run v hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Icc p q := ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩
    exact ⟨φ v, ⟨(h.mono.le_iff_le hs hv').2 hv.1, (h.mono.le_iff_le hv' ht).2 hv.2⟩, h.run v hv'⟩

theorem trace : X.trace = r '' Icc p q := by
  have := h.img h.mp h.mq
  rwa [h.zero, h.one] at this

theorem on (ht : t ∈ Icc p q) : r t ∈ X.trace := h.trace ▸ mem_image_of_mem r ht

theorem times (z : Sph) : X.times z = φ '' {u ∈ Icc p q | r u = z} := by
  ext u
  constructor
  · rintro ⟨hu, e⟩
    obtain ⟨v, hv, rfl⟩ := h.surj hu
    exact ⟨v, ⟨hv, (h.run v hv).symm.trans e⟩, rfl⟩
  · rintro ⟨v, ⟨hv, e⟩, rfl⟩
    exact ⟨h.maps hv, (h.run v hv).trans e⟩

theorem first_le (ht : t ∈ Icc p q) : X.firstTime {r t} ≤ φ t := by
  refine csInf_le ⟨0, ?_⟩ (.inr ⟨h.maps ht, h.run t ht⟩)
  rintro r (rfl | ⟨hr, -⟩)
  · exact zero_le_one
  · exact hr.1

theorem first_eq (hz : z ∈ X.trace) : ∃ s ∈ Icc p q, r s = z ∧ X.firstTime {z} = φ s ∧ ∀ t ∈ Icc p q, r t = z → s ≤ t := by
  obtain ⟨s, hs, e⟩ := h.surj (fmem X z)
  have e1 : r s = z := by rw [← h.run s hs, e]; exact first_run hz
  refine ⟨s, hs, e1, e.symm, fun t ht e2 => (h.mono.le_iff_le hs ht).1 ?_⟩
  rw [e, ← e2]; exact h.first_le ht

theorem first_one (ht : t ∈ Icc p q) (hu : ∀ s ∈ Icc p q, r s = r t → s = t) : X.firstTime {r t} = φ t := by
  obtain ⟨s, hs, e, e1, -⟩ := h.first_eq (h.on ht)
  rw [e1, hu s hs e]

theorem visits (ht : t ∈ Icc p q) (hu : ∀ s ∈ Icc p q, r s = r t → s = t) : X.visits (r t) = 1 := by
  unfold Curve.visits
  rw [h.times, show {u ∈ Icc p q | r u = r t} = {t} from ?_, image_singleton, encard_singleton]
  ext s
  exact ⟨fun hs => hu s hs.1 hs.2, fun hs => by rw [mem_singleton_iff.1 hs]; exact ⟨ht, rfl⟩⟩

/-- A piece between two times. -/
theorem part_trace (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) (hst : s ≤ t) : (X.part (φ s) (φ t)).trace = r '' Icc s t := by
  rw [N15_1.trace_part _ (h.maps hs).1 (h.mono.monotoneOn hs ht hst) (h.maps ht).2, h.img hs ht]

section Inj
variable (hi : InjOn r (Icc p q))
include hi

theorem simple : X.Simple := by
  intro a ha b hb e
  obtain ⟨s, hs, rfl⟩ := h.surj ha
  obtain ⟨t, ht, rfl⟩ := h.surj hb
  rw [h.run s hs, h.run t ht] at e
  rw [hi hs ht e]

theorem first (ht : t ∈ Icc p q) : X.firstTime {r t} = φ t := h.first_one ht fun _ hs e => hi hs ht e

theorem prec (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) : X.precedes (r s) (r t) ↔ s ≤ t := by
  unfold Curve.precedes
  rw [h.first hi hs, h.first hi ht, h.mono.le_iff_le hs ht]
  exact ⟨fun h => h.2.2, fun h' => ⟨h.on hs, h.on ht, h'⟩⟩

theorem bopen (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) (hst : s < t) : (X.between (r s) (r t)).openTrace = r '' Ioo s t := by
  unfold Curve.between
  rw [h.first hi hs, h.first hi ht, N15_1.openTrace_part' (h.simple hi) (h.maps hs).1 (h.mono hs ht hst) (h.maps ht).2]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h.surj ⟨(h.maps hs).1.trans hu.1.le, hu.2.le.trans (h.maps ht).2⟩
    exact ⟨v, ⟨(h.mono.lt_iff_lt hs hv).1 hu.1, (h.mono.lt_iff_lt hv ht).1 hu.2⟩, (h.run v hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Icc p q := ⟨hs.1.trans hv.1.le, hv.2.le.trans ht.2⟩
    exact ⟨φ v, ⟨(h.mono.lt_iff_lt hs hv').2 hv.1, (h.mono.lt_iff_lt hv' ht).2 hv.2⟩, h.run v hv'⟩

end Inj

end Pm

/-- An injective function has a curve. -/
theorem exists_pm {r : ℝ → Sph} {p q : ℝ} (hpq : p < q) (hc : ContinuousOn r (Icc p q)) (hi : InjOn r (Icc p q)) :
    ∃ X φ, Pm X r p q φ := by
  have hd : 0 < q - p := by linarith
  have hm : ∀ u ∈ I, p + (q - p) * u ∈ Icc p q := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hF : ContinuousOn (fun u => r (p + (q - p) * u)) I := hc.comp (by fun_prop) hm
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hs := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => by
    have := hi (hm b ⟨ha.trans hab.le, hb⟩) (hm a ⟨ha, hab.le.trans hb⟩) e
    have h2 : (q - p) * b = (q - p) * a := by linarith
    exact hab.ne' (mul_left_cancel₀ hd.ne' h2)⟩
  have hu : ∀ t ∈ Icc p q, (t - p) / (q - p) ∈ I ∧ p + (q - p) * ((t - p) / (q - p)) = t := fun t ht =>
    ⟨⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, by field_simp; ring⟩
  refine ⟨Curve.ofFun fun u => r (p + (q - p) * u), fun t => φ ((t - p) / (q - p)), hpq, fun x hx y hy hxy => hs (hu x hx).1 (hu y hy).1 (div_lt_div_of_pos_right (by linarith) hd),
    fun t ht => hφ.maps (hu t ht).1, fun u hu' => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hφ.surj hu'
    refine ⟨p + (q - p) * v, hm v hv, ?_⟩
    show φ _ = _
    congr 1; field_simp; ring
  · rw [hφ.run _ (hu t ht).1, (hu t ht).2]

end IGBlueprint.Lib.N50_2Fin
