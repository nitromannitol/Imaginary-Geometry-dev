import IGBlueprint.Lib.N47_2FinCovMap
import IGBlueprint.Lib.N57_1FinCrv
import IGBlueprint.Lib.N56_9FinMap

/-!
# Node 57.2: a part of a curve in its own clock

`Rest c d a b τ`: the curve `d` is `c` from the time `a` to the time `b`, and `τ` takes the clock of `c` to the clock of `d`. Traces, visits, first
times, orders and pieces of the part are read off (`times`, `first`, `prec`, `between`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- `d` is the curve `c` from the time `a` to the time `b`. -/
structure Rest (c d : Curve) (a b : ℝ) (τ : ℝ → ℝ) : Prop where
  lt : a < b
  ha : a ∈ I
  hb : b ∈ I
  cont : ContinuousOn τ (Icc a b)
  mono : StrictMonoOn τ (Icc a b)
  zero : τ a = 0
  one : τ b = 1
  run : ∀ t ∈ Icc a b, d.run (τ t) = c.run t

theorem exists_rest {c : Curve} (hc : ∃ t ∈ I, c.run t ≠ c.run 0) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ τ, Rest c (c.part a b) a b τ := by
  have hd : 0 < b - a := by linarith
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  have hF : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have rest : ∀ {x y : ℝ}, x ∈ I → y ∈ I → x < y → ∃ t ∈ Icc x y, c.run t ≠ c.run x := fun {x y} hx hy hxy => by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hne⟩ := hc
    exact hne (no_rest c hx hy hxy hn t ht)
  obtain ⟨t, ht, hne⟩ := rest ha hb hab
  have hu : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ I ∧ a + (b - a) * ((t - a) / (b - a)) = t := fun t ht =>
    ⟨⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, by field_simp; ring⟩
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock (γ := fun s => c.run (a + (b - a) * s)) hF
    ⟨_, (hu t ht).1, 0, ⟨le_rfl, zero_le_one⟩, by simp only [(hu t ht).2, mul_zero, add_zero]; exact hne⟩
  have hr : ∀ t ∈ Icc a b, (c.part a b).run (φ ((t - a) / (b - a))) = c.run t := fun t ht => by
    have := hφ.run _ (hu t ht).1
    rw [(hu t ht).2] at this; exact this
  refine ⟨fun t => φ ((t - a) / (b - a)), hab, ha, hb, (hφ.cont.comp (by fun_prop)).continuousOn, fun x hx y hy hxy => ?_, by simp [hφ.zero],
    by simp [div_self hd.ne', hφ.one], hr⟩
  have hle : ∀ {x y : ℝ}, x ≤ y → φ ((x - a) / (b - a)) ≤ φ ((y - a) / (b - a)) := fun h =>
    hφ.mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  refine (hle hxy.le).lt_of_ne fun e => ?_
  obtain ⟨t, ht, hne⟩ := rest (hsub hx) (hsub hy) hxy
  refine hne ?_
  have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  rw [← hr t ht', ← hr x hx]
  congr 1
  exact le_antisymm ((hle ht.2).trans e.ge) (hle ht.1)

namespace Rest

variable {c d : Curve} {a b : ℝ} {τ : ℝ → ℝ} (h : Rest c d a b τ)
include h

theorem sub : Icc a b ⊆ I := Icc_subset_Icc h.ha.1 h.hb.2
theorem memA : a ∈ Icc a b := ⟨le_rfl, h.lt.le⟩
theorem memB : b ∈ Icc a b := ⟨h.lt.le, le_rfl⟩

theorem mem {t : ℝ} (ht : t ∈ Icc a b) : τ t ∈ I :=
  ⟨h.zero ▸ h.mono.monotoneOn h.memA ht ht.1, h.one ▸ h.mono.monotoneOn ht h.memB ht.2⟩

theorem surj {y : ℝ} (hy : y ∈ I) : ∃ x ∈ Icc a b, τ x = y :=
  intermediate_value_Icc h.lt.le h.cont (by rw [h.zero, h.one]; exact hy)

theorem le_iff {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : τ x ≤ τ y ↔ x ≤ y := h.mono.le_iff_le hx hy
theorem lt_iff {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : τ x < τ y ↔ x < y := h.mono.lt_iff_lt hx hy

theorem start : d.start = c.run a := by
  have := h.run a h.memA
  rwa [h.zero] at this

theorem finish : d.finish = c.run b := by
  have := h.run b h.memB
  rwa [h.one] at this

theorem trace : d.trace = c.run '' Icc a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj hy
    exact ⟨x, hx, (h.run x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.mem hx, h.run x hx⟩

theorem trace_sub : d.trace ⊆ c.trace := by
  rw [h.trace]; exact image_mono h.sub

theorem simple (hc : c.Simple) : d.Simple := by
  intro x hx y hy e
  obtain ⟨u, hu, rfl⟩ := h.surj hx
  obtain ⟨v, hv, rfl⟩ := h.surj hy
  rw [h.run u hu, h.run v hv] at e
  rw [hc (h.sub hu) (h.sub hv) e]

theorem times (z : Sph) : d.times z = τ '' (c.times z ∩ Icc a b) := by
  ext y
  constructor
  · rintro ⟨hy, e⟩
    obtain ⟨x, hx, rfl⟩ := h.surj hy
    rw [h.run x hx] at e
    exact ⟨x, ⟨⟨h.sub hx, e⟩, hx⟩, rfl⟩
  · rintro ⟨x, ⟨⟨-, e⟩, hx⟩, rfl⟩
    exact ⟨h.mem hx, by rw [h.run x hx, e]⟩

theorem mem_trace {z : Sph} (hz : z ∈ c.trace) (hf : c.firstTime {z} ∈ Icc a b) : z ∈ d.trace := by
  rw [h.trace]; exact ⟨_, hf, first_run hz⟩

theorem first {z : Sph} (hz : z ∈ c.trace) (hf : c.firstTime {z} ∈ Icc a b) : d.firstTime {z} = τ (c.firstTime {z}) := by
  have h2 := first_run hz
  have hz' := h.mem_trace hz hf
  refine le_antisymm (N4_1.firstTime_le (h.mem hf) (by rw [h.run _ hf, h2]; rfl)) ?_
  obtain ⟨x, hx, e⟩ := h.surj (N4_1.firstTime_mem d {z})
  have h3 := first_run hz'
  rw [← e, h.run x hx] at h3
  rw [← e]
  exact h.mono.monotoneOn hf hx (N4_1.firstTime_le (h.sub hx) h3)

/-- In a simple curve the first time is the time. -/
theorem first_mem (hc : c.Simple) {z : Sph} (hz : z ∈ d.trace) : c.firstTime {z} ∈ Icc a b := by
  rw [h.trace] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [N15_1.firstTime_run hc (h.sub ht)]; exact ht

theorem prec {x y : Sph} (hx : x ∈ c.trace) (hx' : c.firstTime {x} ∈ Icc a b) (hy : y ∈ c.trace) (hy' : c.firstTime {y} ∈ Icc a b) :
    d.precedes x y ↔ c.precedes x y := by
  unfold Curve.precedes
  rw [h.first hx hx', h.first hy hy', h.le_iff hx' hy']
  simp only [h.mem_trace hx hx', h.mem_trace hy hy', hx, hy, true_and]

theorem part {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) : d.part (τ x) (τ y) = c.part x y := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  exact part_of hxy (h.cont.mono hs) (h.mono.monotoneOn.mono hs) fun t ht => h.run t (hs ht)

theorem between {x y : Sph} (hx : x ∈ c.trace) (hx' : c.firstTime {x} ∈ Icc a b) (hy : y ∈ c.trace) (hy' : c.firstTime {y} ∈ Icc a b)
    (hxy : c.firstTime {x} ≤ c.firstTime {y}) : d.between x y = c.between x y := by
  unfold Curve.between
  rw [h.first hx hx', h.first hy hy', h.part hx' hy' hxy]

end Rest

theorem simple_move {c : Curve} (hc : c.Simple) : ∃ t ∈ I, c.run t ≠ c.run 0 :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => one_ne_zero (hc ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e)⟩

/-- A part of a part. -/
theorem Rest.trans {c d e : Curve} {a b a' b' : ℝ} {τ τ' : ℝ → ℝ} (h : Rest c d a b τ) (ha : a' ∈ Icc a b) (hb : b' ∈ Icc a b)
    (h' : Rest d e (τ a') (τ b') τ') : Rest c e a' b' (τ' ∘ τ) where
  lt := (h.lt_iff ha hb).1 h'.lt
  ha := h.sub ha
  hb := h.sub hb
  cont := h'.cont.comp (h.cont.mono (Icc_subset_Icc ha.1 hb.2)) fun t ht =>
    ⟨(h.le_iff ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).2 ht.1, (h.le_iff ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb).2 ht.2⟩
  mono := fun x hx y hy hxy => by
    have m : ∀ {t}, t ∈ Icc a' b' → t ∈ Icc a b := fun ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    exact h'.mono ⟨(h.le_iff ha (m hx)).2 hx.1, (h.le_iff (m hx) hb).2 hx.2⟩ ⟨(h.le_iff ha (m hy)).2 hy.1, (h.le_iff (m hy) hb).2 hy.2⟩
      (h.mono (m hx) (m hy) hxy)
  zero := h'.zero
  one := h'.one
  run := fun t ht => by
    have m : t ∈ Icc a b := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    show e.run (τ' (τ t)) = _
    rw [h'.run _ ⟨(h.le_iff ha m).2 ht.1, (h.le_iff m hb).2 ht.2⟩, h.run t m]

end IGBlueprint.Lib.N57_2Fin
