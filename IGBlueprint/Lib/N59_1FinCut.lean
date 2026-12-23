import IGBlueprint.Lib.N59_1FinTrn
import IGBlueprint.Lib.N59_1FinLeg
import IGBlueprint.Lib.N28_2P2Fam

/-!
# Node 59.1: readings and inverse charts at a landing

`Cut.read`: the height on the right bank of an excursion, in the chart at the landing. `real_strict`: a chart is increasing on an
interval of free points. `near_free`: close to a free point the inverse chart is increasing on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead isOpen_uh points_half)
open QuantumZipper (Hbar)

variable {r y : ℝ} {σ : Side} {T Z : Set ℂ} {e : ℂ} {f h Φ : ℂ → ℂ} {θ η ϕ : ℂ → ℝ} {A S : Curve} {a t u k Y : ℝ} {g : HField}

theorem ball_conj {x δ : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) δ) : conj z ∈ ball (x : ℂ) δ := by
  rw [mem_ball, Complex.dist_eq] at hz ⊢
  rwa [← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]

/-- Real points do not go to the image of the half-plane. -/
theorem Slit.real_out (hs : Slit r T e f θ) (x : ℝ) : f x ∉ f '' H := by
  rintro ⟨z, hz, he⟩
  by_cases h1 : f x ∈ T
  · exact hs.disj z hz (he ▸ h1)
  · have h2 : 0 < (f z).im := hs.plate.up hz
    rw [he, (hs.free_real h1).2.1] at h2
    exact lt_irrefl _ h2

theorem mem_H_of_not {z : ℂ} (hz : z ∈ Hbar) (h : z.im ≠ 0) : z ∈ H := lt_of_le_of_ne (show (0 : ℝ) ≤ z.im from hz) h.symm

/-- **The height at the landing.** -/
theorem Cut.read (hc : Cut k g r σ S A a t u f θ h η Φ ϕ Z Y) (hf : Plate f θ) (hA : A.Simple) (h0 : 0 ≤ a) (ht : t ≤ 1)
    (hfin : ∀ s ∈ Ioc a t, A.run s ≠ pole) (hut : u ≤ t) {s : ℝ} (hs : s ∈ Ioo a u) {x : ℝ} (hx : 0 < x)
    (he : f x = value (A.run s)) : ∃ ε > 0, LocalRead f θ x ε (chi k) g fun _ => lam k := by
  have hcx := hc.comp x (real_mem x)
  have hZ : Φ x ∉ Z := by
    intro h1
    obtain ⟨s₁, h2, h3⟩ := hc.image _ h1
    have hs' : s ∈ Ioc a t := ⟨hs.1, hs.2.le.trans hut⟩
    have hs₁ : s₁ ∈ Ioc a t := ⟨(hs.1.trans hs.2).trans_le h2.1, h2.2⟩
    have h4 : A.run s = A.run s₁ := by
      rw [← N17_2Chart.pt_value (hfin s hs'), ← N17_2Chart.pt_value (hfin s₁ hs₁), ← he, hcx, h3]
    have h5 := hA ⟨h0.trans hs'.1.le, hs'.2.trans ht⟩ ⟨h0.trans hs₁.1.le, hs₁.2.trans ht⟩ h4
    linarith [hs.2, h2.1]
  obtain ⟨h1, h2, h3⟩ := hc.tip.free_real hZ
  have hr : Φ x = ((Φ x).re : ℂ) := real_of h2
  have h4 : 0 < (Φ x).re := by have := h3 .right (show (0 : ℝ) < 1 * x by linarith); simpa [Side.sign] using this
  obtain ⟨ε, hε, hR⟩ := read_local hc.slit.plate (hc.bank s hs _ h4 (by rw [← hr, ← hcx, he]))
  -- the coordinate change is `Φ`
  obtain ⟨δ, hδ, hb⟩ : ∃ δ > 0, ∀ z ∈ ball (x : ℂ) δ, z ∈ Hbar → Φ z ∉ Z := by
    have h5 := (hc.tip.plate.cont x (real_mem x)).tendsto.eventually (hc.tip.closed.isOpen_compl.mem_nhds hZ)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h5)
    exact ⟨δ, hδ, fun z hz hz' => hb z hz hz'⟩
  have hO : Over f h (ball (x : ℂ) δ) := by
    refine ⟨isOpen_ball, fun z hz => ball_conj hz, fun z _ hz => ⟨Φ z, hc.tip.plate.up hz, (hc.comp z (H_sub hz)).symm⟩, fun v hv => ?_⟩
    rw [hc.comp v (real_mem v), real_of (hc.tip.free_real (hb v hv (real_mem v))).2.1]
    exact hc.slit.real_out _
  have hxU : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hup : ∀ z ∈ H, trans f h z = Φ z := fun z hz => by
    rw [trans_up hz, hc.comp z (H_sub hz), inv_left hc.slit.plate (hc.tip.plate.up hz)]
  have := neBot_real x
  have hval : trans f h x = Φ x := by
    have h5 : Tendsto (trans f h) (𝓝[H] (x : ℂ)) (𝓝 (trans f h x)) :=
      (((trans_diff hf hc.slit.plate hO).differentiableAt (isOpen_ball.mem_nhds hxU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h5 ((tendsto_real hc.tip.plate x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hup z hz).symm
  obtain ⟨n, hn, -, hT⟩ := trans_turn hf hc.slit.plate hO hxU
  have hn0 : (n : ℝ) * (2 * π) = 0 := by
    refine tendsto_nhds_unique hn ((hc.tip.flat x hx.ne' hZ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hup z hz, hc.arg z hz]; ring
  obtain ⟨ε', hε', h6⟩ := hT (chi k) g ε (fun _ => lam k) hε (by rw [hval]; exact hR)
  refine ⟨ε', hε', ?_⟩
  simpa only [hn0, mul_zero, sub_zero] using h6

/-- A chart is increasing where it is real. -/
theorem real_strict (hf : Plate f θ) {x δ : ℝ} (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (x : ℂ) δ → (f v).im = 0) :
    StrictMonoOn (fun v : ℝ => (f v).re) (Ioo (x - δ) (x + δ)) := by
  have hid := N28_2P2.plate_id
  have him : ∀ z ∈ H, z ∈ (fun z : ℂ => z) '' H := fun z hz => ⟨z, hz, rfl⟩
  have hO : Over f (fun z => z) (ball (x : ℂ) δ) := by
    refine ⟨isOpen_ball, fun z hz => ball_conj hz, fun z _ hz => him _ (hf.up hz), fun v hv => ?_⟩
    rintro ⟨z, hz, he⟩
    have h1 : 0 < z.im := hz
    have h2 : z = f v := he
    rw [h2, hr v hv] at h1; exact lt_irrefl _ h1
  have h1 := trans_mono hf hid hO (x := x) subset_rfl
  refine h1.congr fun v hv => ?_
  have hv' : (v : ℂ) ∈ ball (x : ℂ) δ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  have h2 : trans f (fun z => z) v = f v := trans_eq hf hid hO hv' (real_mem v)
  show (trans f (fun z => z) v).re = _
  rw [h2]

/-- **The inverse chart close to a free point.** -/
theorem near_free (hs : Slit r T e f θ) {x y : ℝ} (hx : f x = y) (hn : (y : ℂ) ∉ T) :
    ∃ G : ℂ → ℂ, ∃ δ > 0, ContinuousAt (fun v : ℝ => (G v).re) y ∧ (G y).re = x ∧
      (∀ v ∈ Ioo (y - δ) (y + δ), G v = ((G v).re : ℂ) ∧ f (G v) = v) ∧
      StrictMonoOn (fun v : ℝ => (G v).re) (Ioo (y - δ) (y + δ)) := by
  obtain ⟨δ, hδ, hb⟩ := hs.half_disk hx hn
  have hid := N28_2P2.plate_id
  have hO : Over (fun z => z) f (ball (y : ℂ) δ) := by
    refine ⟨isOpen_ball, fun z hz => ball_conj hz, fun z hz hz' => hb ⟨hz, hz'⟩, fun v _ => ?_⟩
    rintro ⟨z, hz, he⟩
    have h1 : 0 < (f z).im := hs.plate.up hz
    rw [he] at h1; simp at h1
  have hball : ∀ v ∈ Ioo (y - δ) (y + δ), (v : ℂ) ∈ ball (y : ℂ) δ := fun v hv => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  have hy : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  have key : ∀ v ∈ Ioo (y - δ) (y + δ), trans (fun z => z) f v = ((trans (fun z => z) f v).re : ℂ) ∧ f (trans (fun z => z) f v) = v :=
    fun v hv => ⟨real_of (trans_real hid hs.plate hO (hball v hv)), trans_eq hid hs.plate hO (hball v hv) (real_mem v)⟩
  refine ⟨trans (fun z => z) f, δ, hδ, ?_, ?_, key, trans_mono hid hs.plate hO subset_rfl⟩
  · have h1 := ((trans_diff hid hs.plate hO).differentiableAt (isOpen_ball.mem_nhds (hball y hy))).continuousAt
    exact ContinuousAt.comp (g := fun z : ℂ => (trans (fun z => z) f z).re) (f := fun v : ℝ => (v : ℂ))
      (Complex.continuous_re.continuousAt.comp h1) Complex.continuous_ofReal.continuousAt
  · obtain ⟨h1, h2⟩ := key y hy
    have h3 := hs.single (z := (((trans (fun z => z) f y).re : ℝ) : ℂ)) (w := x) (real_mem _) (real_mem _) (by rw [← h1, h2, hx])
      (by rw [← h1, h2]; exact hn)
    exact Complex.ofReal_injective h3

end IGBlueprint.Lib.N59_1Fin
