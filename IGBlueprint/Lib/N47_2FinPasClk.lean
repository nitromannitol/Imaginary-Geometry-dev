import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N15_8FinSpan
import IGBlueprint.Lib.N4_5ZF

/-!
# Node 47.2: curves under injective maps

The normalized run of a curve rests on no interval, unless the curve is one point. So the image of a curve under a map which is
continuous and injective on its trace is run by a strictly increasing change of the clock (`exists_seen`), and first times, orders, visits
and parts go over.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem aff_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ I) : a + (b - a) * s ∈ Icc a b :=
  ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

/-- **A part of a curve in another clock.** -/
theorem part_of {d : Curve} {G : ℝ → Sph} {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hm : MonotoneOn σ (Icc a b)) (hr : ∀ t ∈ Icc a b, d.run (σ t) = G t) :
    d.part (σ a) (σ b) = Curve.ofFun fun s => G (a + (b - a) * s) := by
  have hA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hB : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hle : σ a ≤ σ b := hm hA hB hab
  rcases hle.eq_or_lt with he | hlt
  · refine N1_2.ofFun_congr fun s hs => ?_
    have h1 := aff_mem hab hs
    have h2 : σ (a + (b - a) * s) = σ a := le_antisymm ((hm h1 hB h1.2).trans he.ge) (hm hA h1 h1.1)
    rw [← hr _ h1, h2, ← he, sub_self, zero_mul, add_zero]
  · have hd : 0 < σ b - σ a := by linarith
    let ψ : ℝ → ℝ := fun s => (σ (a + (b - a) * s) - σ a) / (σ b - σ a)
    have hc : ContinuousOn ψ I :=
      ((hσ.comp (by fun_prop) fun s hs => aff_mem hab hs).sub continuousOn_const).div_const _
    have hmψ : MonotoneOn ψ I := fun s hs t ht hst => by
      refine div_le_div_of_nonneg_right (sub_le_sub_right (hm (aff_mem hab hs) (aff_mem hab ht) ?_) _) hd.le
      nlinarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    have h1 : ψ 1 = 1 := by
      show (σ (a + (b - a) * 1) - σ a) / (σ b - σ a) = 1
      rw [show a + (b - a) * 1 = b by ring, div_self hd.ne']
    have hF : ContinuousOn (fun s => d.run (σ a + (σ b - σ a) * s)) I :=
      ((N17_2Window.continuous_run d).comp (by fun_prop)).continuousOn
    have key := StrongMarkov.ofFun_comp' (φ := ψ) hF (fun s hs => ⟨h0 ▸ hmψ ⟨le_rfl, zero_le_one⟩ hs hs.1,
      h1 ▸ hmψ hs ⟨zero_le_one, le_rfl⟩ hs.2⟩) hc hmψ h0 h1
    refine key.symm.trans (N1_2.ofFun_congr fun s hs => ?_)
    rw [← hr _ (aff_mem hab hs)]
    show d.run (σ a + (σ b - σ a) * ((σ (a + (b - a) * s) - σ a) / (σ b - σ a))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I) {Φ : SphereMap} (hΦ : ContinuousOn Φ (F '' I)) :
    (Curve.ofFun F).map Φ = Curve.ofFun (Φ ∘ F) := by
  let p : RawCurve := ⟨fun u => F u, hF.domRestrict⟩
  have hK : IsCompact (F '' I) := isCompact_Icc.image_of_continuousOn hF
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N17_2Chart.map_ofRaw hK (fun u => mem_image_of_mem F u.2) hΦ]
  exact (N1_2.ofFun_eq_ofRaw fun _ => rfl).symm

/-- **The run of a curve rests on no interval.** -/
theorem no_rest (c : Curve) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (h : ∀ t ∈ Icc a b, c.run t = c.run a) :
    ∀ t ∈ I, c.run t = c.run 0 := by
  have hs := (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hs' : ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 := hs
  have hc := N4_5ZF.clock_eq_of_const (f := c.rep) (t := ⟨a, ha⟩) (t' := ⟨b, hb⟩) hab.le fun y h1 h2 => by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact h _ ⟨h1, h2⟩
  rw [hs', hs' ⟨b, hb⟩] at hc
  have h0 : Curve.clock c.rep 1 = 0 := by
    have h1 : (b - a) * Curve.clock c.rep 1 = 0 := by
      have : a * Curve.clock c.rep 1 = b * Curve.clock c.rep 1 := hc
      linarith
    exact (mul_eq_zero.1 h1).resolve_left (by linarith)
  intro t ht
  have h2 := N4_3Rep.eq_of_clock_eq c.rep (a := 0) (b := ⟨t, ht⟩) ht.1 (by rw [hs' ⟨t, ht⟩, hs' 0, h0]; simp)
  have h3 := N17_2Chart.run_coe c 0
  rw [Set.Icc.coe_zero] at h3
  rw [h3, h2]
  exact N17_2Chart.run_coe c ⟨t, ht⟩

/-- `d` is seen as the image of `c` under `Φ`, in the clock `σ`. -/
structure Seen (c d : Curve) (Φ : SphereMap) (σ : ℝ → ℝ) : Prop where
  cont : Continuous σ
  mono : StrictMonoOn σ I
  zero : σ 0 = 0
  one : σ 1 = 1
  run : ∀ t ∈ I, d.run (σ t) = Φ (c.run t)
  inj : InjOn Φ c.trace
  cts : ContinuousOn Φ c.trace

theorem run_mem (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t ∈ c.trace := mem_image_of_mem _ ht

theorem exists_seen {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace) (hi : InjOn Φ c.trace) :
    ∃ σ, Seen c (c.map Φ) Φ σ := by
  have hF : ContinuousOn (Φ ∘ c.run) I := hc.comp (N17_2Window.continuous_run c).continuousOn fun t ht => run_mem c ht
  by_cases h : ∀ t ∈ I, c.run t = c.run 0
  · refine ⟨id, continuous_id, strictMonoOn_id, rfl, rfl, fun t ht => ?_, hi, hc⟩
    have h1 : (Curve.ofFun (Φ ∘ c.run)).run t ∈ (Curve.ofFun (Φ ∘ c.run)).trace := ⟨t, ht, rfl⟩
    rw [N5_2.trace_ofFun hF] at h1
    obtain ⟨s, hs, he⟩ := h1
    show (Curve.ofFun (Φ ∘ c.run)).run t = _
    rw [← he, h t ht]
    exact congrArg Φ (h s hs)
  · push Not at h
    obtain ⟨t, ht, hne⟩ := h
    obtain ⟨σ, hσ⟩ := N43_4Fin.exists_clock (γ := Φ ∘ c.run) hF
      ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, fun e => hne (hi (run_mem c ht) (run_mem c ⟨le_rfl, zero_le_one⟩) e)⟩
    refine ⟨σ, hσ.cont, fun x hx y hy hxy => (hσ.mono hxy.le).lt_of_ne fun e => ?_, hσ.zero, hσ.one, hσ.run, hi, hc⟩
    refine hne (no_rest c hx hy hxy (fun u hu => ?_) t ht)
    have hu' : u ∈ I := ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    have h1 : σ u = σ x := le_antisymm ((hσ.mono hu.2).trans e.ge) (hσ.mono hu.1)
    refine hi (run_mem c hu') (run_mem c hx) ?_
    have h2 := hσ.run u hu'
    have h3 := hσ.run x hx
    rw [h1] at h2
    exact h2.symm.trans h3

namespace Seen

variable {c d : Curve} {Φ : SphereMap} {σ : ℝ → ℝ}

theorem mem (h : Seen c d Φ σ) {t : ℝ} (ht : t ∈ I) : σ t ∈ I :=
  ⟨h.zero ▸ h.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1, h.one ▸ h.mono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

theorem surj (h : Seen c d Φ σ) {y : ℝ} (hy : y ∈ I) : ∃ x ∈ I, σ x = y :=
  intermediate_value_Icc zero_le_one h.cont.continuousOn (by rw [h.zero, h.one]; exact hy)

theorem start (h : Seen c d Φ σ) : d.start = Φ c.start := by
  have := h.run 0 ⟨le_rfl, zero_le_one⟩
  rwa [h.zero] at this

theorem finish (h : Seen c d Φ σ) : d.finish = Φ c.finish := by
  have := h.run 1 ⟨zero_le_one, le_rfl⟩
  rwa [h.one] at this

theorem trace (h : Seen c d Φ σ) : d.trace = Φ '' c.trace := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj hy
    exact ⟨_, run_mem c hx, (h.run x hx).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, h.mem hx, h.run x hx⟩

theorem image_Ioo (h : Seen c d Φ σ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    d.run '' Ioo (σ a) (σ b) = Φ '' (c.run '' Ioo a b) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj ⟨(h.mem ha).1.trans hy.1.le, hy.2.le.trans (h.mem hb).2⟩
    exact ⟨_, ⟨x, ⟨(h.mono.lt_iff_lt ha hx).1 hy.1, (h.mono.lt_iff_lt hx hb).1 hy.2⟩, rfl⟩, (h.run x hx).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : x ∈ I := ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
    exact ⟨σ x, ⟨h.mono ha hx' hx.1, h.mono hx' hb hx.2⟩, h.run x hx'⟩

theorem openTrace (h : Seen c d Φ σ) : d.openTrace = Φ '' c.openTrace := by
  have := h.image_Ioo (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [h.zero, h.one] at this

theorem simple (h : Seen c d Φ σ) : d.Simple ↔ c.Simple := by
  constructor
  · intro hd x hx y hy e
    refine h.mono.injOn hx hy (hd (h.mem hx) (h.mem hy) ?_)
    rw [h.run x hx, h.run y hy, e]
  · intro hc x hx y hy e
    obtain ⟨u, hu, rfl⟩ := h.surj hx
    obtain ⟨v, hv, rfl⟩ := h.surj hy
    rw [h.run u hu, h.run v hv] at e
    rw [hc hu hv (h.inj (run_mem c hu) (run_mem c hv) e)]

theorem times (h : Seen c d Φ σ) {z : Sph} (hz : z ∈ c.trace) : d.times (Φ z) = σ '' c.times z := by
  ext y
  constructor
  · rintro ⟨hy, e⟩
    obtain ⟨x, hx, rfl⟩ := h.surj hy
    rw [h.run x hx] at e
    exact ⟨x, ⟨hx, h.inj (run_mem c hx) hz e⟩, rfl⟩
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact ⟨h.mem hx, by rw [h.run x hx, e]⟩

theorem visits (h : Seen c d Φ σ) {z : Sph} (hz : z ∈ c.trace) : d.visits (Φ z) = c.visits z := by
  unfold Curve.visits
  rw [h.times hz]
  exact (h.mono.injOn.mono fun t ht => ht.1).encard_image

end Seen

theorem first_run {c : Curve} {z : Sph} (hz : z ∈ c.trace) : c.run (c.firstTime {z}) = z := by
  exact (N17_2Step.firstTime_spec hz).2

namespace Seen

variable {c d : Curve} {Φ : SphereMap} {σ : ℝ → ℝ}

theorem first (h : Seen c d Φ σ) {z : Sph} (hz : z ∈ c.trace) : d.firstTime {Φ z} = σ (c.firstTime {z}) := by
  have h1 := N4_1.firstTime_mem c {z}
  have h2 := first_run hz
  have hz' : Φ z ∈ d.trace := h.trace ▸ mem_image_of_mem Φ hz
  refine le_antisymm (N4_1.firstTime_le (h.mem h1) (by rw [h.run _ h1, h2]; rfl)) ?_
  obtain ⟨x, hx, e⟩ := h.surj (N4_1.firstTime_mem d {Φ z})
  have h3 := first_run hz'
  rw [← e, h.run x hx] at h3
  rw [← e]
  exact h.mono.monotoneOn h1 hx (N4_1.firstTime_le hx (h.inj (run_mem c hx) hz h3))

theorem precedes (h : Seen c d Φ σ) {a b : Sph} (ha : a ∈ c.trace) (hb : b ∈ c.trace) :
    d.precedes (Φ a) (Φ b) ↔ c.precedes a b := by
  have h1 : Φ a ∈ d.trace := h.trace ▸ mem_image_of_mem Φ ha
  have h2 : Φ b ∈ d.trace := h.trace ▸ mem_image_of_mem Φ hb
  unfold Curve.precedes
  rw [h.first ha, h.first hb, h.mono.le_iff_le (N4_1.firstTime_mem c _) (N4_1.firstTime_mem c _)]
  simp only [h1, h2, ha, hb, true_and]

/-- **The parts go over.** -/
theorem part (h : Seen c d Φ σ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    d.part (σ a) (σ b) = (c.part a b).map Φ := by
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  have h1 : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  rw [part_of hab h.cont.continuousOn (h.mono.monotoneOn.mono hsub) fun t ht => h.run t (hsub ht)]
  refine (map_ofFun h1 (h.cts.mono ?_)).symm
  rintro _ ⟨s, hs, rfl⟩
  exact run_mem c (hsub (aff_mem hab hs))

theorem between (h : Seen c d Φ σ) {a b : Sph} (hp : c.precedes a b) :
    d.between (Φ a) (Φ b) = (c.between a b).map Φ := by
  unfold Curve.between
  rw [h.first hp.1, h.first hp.2.1]
  exact h.part (N4_1.firstTime_mem c _) (N4_1.firstTime_mem c _) hp.2.2

end Seen

theorem trace_between {c : Curve} {a b : Sph} (hp : c.precedes a b) :
    (c.between a b).trace = c.run '' Icc (c.firstTime {a}) (c.firstTime {b}) :=
  N15_1.trace_part c (N4_1.firstTime_mem c _).1 hp.2.2 (N4_1.firstTime_mem c _).2

theorem between_sub {c : Curve} {a b : Sph} (hp : c.precedes a b) : (c.between a b).trace ⊆ c.trace :=
  N15_8Fin.between_sub hp

namespace Seen

variable {c d : Curve} {Φ : SphereMap} {σ : ℝ → ℝ}

theorem between_trace (h : Seen c d Φ σ) {a b : Sph} (hp : c.precedes a b) :
    (d.between (Φ a) (Φ b)).trace = Φ '' (c.between a b).trace ∧
      (d.between (Φ a) (Φ b)).openTrace = Φ '' (c.between a b).openTrace := by
  obtain ⟨τ, hτ⟩ := exists_seen (c := c.between a b) (Φ := Φ) (h.cts.mono (between_sub hp)) (h.inj.mono (between_sub hp))
  rw [h.between hp]
  exact ⟨hτ.trace, hτ.openTrace⟩

end Seen

end IGBlueprint.Lib.N47_2Fin
