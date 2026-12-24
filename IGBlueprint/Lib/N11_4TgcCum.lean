import IGBlueprint.Lib.N11_4TgcSid
import IGBlueprint.Lib.N11_4TfrSid

/-! # The readings of two charts at a common access (node 11.4)

`cum_eq`: if the regions of two chords agree in an open set, and their weights are, off finitely many points, functions of the image point which agree there, then the
two readings agree at every common access in that set: the change of the chart is increasing, and a word is constant to the right of every point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4Aco (Good exists_line)

variable {a b : ChordData}

/-- A word is constant to the right of a point for a while. -/
theorem cum_const (w : Word) (s : Side) (r₀ : ℝ) : ∀ᶠ r in 𝓝[>] r₀, w.cum s r = w.cum s r₀ := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝[>] r₀, (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ r₀) := by
    intro i
    rcases le_or_gt |((w.atSide s).get i).1| r₀ with h | h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hr)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with r hr
      exact ⟨fun k => absurd hr (not_lt.2 k), fun k => absurd h (not_lt.2 k)⟩
  filter_upwards [eventually_all.2 h] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl

/-- Two words read the same if they do so from outside. -/
theorem cum_core (w w' : Word) (s : Side) {G G' : ℝ → ℝ} {F F' : Finset ℝ} (hG : ∀ r, 0 ≤ r → r ∉ F → G r = w.cum s r)
    (hG' : ∀ r, 0 ≤ r → r ∉ F' → G' r = w'.cum s r) {r r' : ℝ} {l : Filter ℝ} [l.NeBot] {p q : ℝ → ℝ} (hp : Tendsto p l (𝓝[>] r))
    (hq : Tendsto q l (𝓝[>] r')) (h0 : 0 ≤ r) (h0' : 0 ≤ r') (e : ∀ᶠ x in l, G (p x) = G' (q x)) : w.cum s r = w'.cum s r' := by
  have fin : ∀ (F : Finset ℝ) (t : ℝ), ∀ᶠ x in 𝓝[>] t, x ∉ F := fun F t => by
    have h1 : ((F : Set ℝ) \ {t})ᶜ ∈ 𝓝 t := (F.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x h2 h3 h4
    exact h2 ⟨h4, ne_of_gt h3⟩
  have A : ∀ᶠ x in 𝓝[>] r, G x = w.cum s r := by
    filter_upwards [fin F r, self_mem_nhdsWithin, cum_const w s r] with x h2 h3 h4
    rw [hG x (h0.trans (le_of_lt h3)) h2, h4]
  have A' : ∀ᶠ x in 𝓝[>] r', G' x = w'.cum s r' := by
    filter_upwards [fin F' r', self_mem_nhdsWithin, cum_const w' s r'] with x h2 h3 h4
    rw [hG' x (h0'.trans (le_of_lt h3)) h2, h4]
  obtain ⟨x, h1, h2, h3⟩ := (e.and ((hp.eventually A).and (hq.eventually A'))).exists
  rw [← h2, ← h3, h1]

/-- **The change of the chart on the line** near a common access. -/
theorem line_near (ha : a.good) (hb : b.good) {O : Region} (hO : IsOpen O) (hr : a.region ∩ O = b.region ∩ O) (hg : ∀ x : ℝ, a.f (realPt x) ≠ b.f pole)
    {u v : ℝ} (hz : a.f (realPt u) ∈ O) (hm : Meets a b (realPt u) (realPt v)) :
    ∃ δ > 0, ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo (u - δ) (u + δ)) ∧ ψ u = v ∧ ContinuousAt ψ u ∧
      ∀ x ∈ Ioo (u - δ) (u + δ), b.f (realPt (ψ x)) = a.f (realPt x) ∧ a.f (realPt x) ∈ O := by
  have rc : Continuous fun x : ℝ => realPt x := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have fc : Continuous fun x : ℝ => a.f (realPt x) := ha.2.1.2.comp_continuous rc N7_3Fin.realPt_mem
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (fc.continuousAt.preimage_mem_nhds (hO.mem_nhds hz))
  have mO : ∀ x ∈ Ioo (u - δ) (u + δ), a.f (realPt x) ∈ O := fun x hx => h1 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have loc : ∀ x ∈ Ioo (u - δ) (u + δ), Good a b x := fun x hx => by
    refine ⟨?_, fun k => ?_⟩
    · have h1 : Tendsto a.f (𝓝[half] (realPt x)) (𝓝 (a.f (realPt x))) :=
        (ha.2.1.2 _ (N7_3Fin.realPt_mem x)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      filter_upwards [h1 (hO.mem_nhds (mO x hx)), eventually_mem_nhdsWithin] with z h2 h3
      exact (hr.subset ⟨⟨z, h3, rfl⟩, h2⟩).1
    · exact N11_4Tfr.real_off x (N11_4Rno.bd_region ha (N7_3Fin.realPt_mem x) (hr.symm.subset ⟨k, mO x hx⟩).1)
  obtain ⟨ψ, h2, h3⟩ := exists_line ha hb hg loc
  have mu : u ∈ Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have := near_ne (N7_3Fin.realPt_mem u)
  have eu : realPt (ψ u) = realPt v := tendsto_nhds_unique (h3 u mu).2 hm.2
  have inj : ∀ {x y : ℝ}, realPt x = realPt y → x = y := fun h => Complex.ofReal_injective (OnePoint.coe_injective h)
  set I : Set Sph := (fun x : ℝ => realPt x) '' Ioo (u - δ) (u + δ)
  have ec : ContinuousOn (extendFrom half (InverseOn b.f half ∘ a.f)) I :=
    continuousOn_extendFrom (by rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, (h3 x hx).2⟩)
  have ee : ∀ x ∈ Ioo (u - δ) (u + δ), extendFrom half (InverseOn b.f half ∘ a.f) (realPt x) = realPt (ψ x) := fun x hx =>
    extendFrom_eq (N7_3Fin.realPt_mem x) (h3 x hx).2
  have nI : Ioo (u - δ) (u + δ) ∈ 𝓝 u := isOpen_Ioo.mem_nhds mu
  have t1 : Tendsto (fun x : ℝ => realPt (ψ x)) (𝓝 u) (𝓝 (realPt (ψ u))) := by
    have h5 : Tendsto (fun x : ℝ => realPt x) (𝓝 u) (𝓝[I] (realPt u)) := tendsto_nhdsWithin_iff.2 ⟨rc.tendsto u, mem_of_superset nI fun x hx => ⟨x, hx, rfl⟩⟩
    have h6 := (ec _ ⟨u, mu, rfl⟩).tendsto.comp h5
    rw [ee u mu] at h6
    exact h6.congr' (mem_of_superset nI fun x hx => ee x hx)
  refine ⟨δ, hδ, ψ, h2, inj eu, ?_, fun x hx => ⟨(h3 x hx).1, mO x hx⟩⟩
  have emb : Topology.IsEmbedding fun x : ℝ => realPt x := OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
  exact emb.tendsto_nhds_iff.2 t1

/-- **The readings at a common access.** -/
theorem cum_eq (ha : a.good) (hb : b.good) {O : Region} (hO : IsOpen O) (hr : a.region ∩ O = b.region ∩ O) (hg : ∀ x : ℝ, a.f (realPt x) ≠ b.f pole)
    {s : Side} {u v : ℝ} (hu : u ∈ s.ray) (hv : v ∈ s.ray) (hz : a.f (realPt u) ∈ O) (hm : Meets a b (realPt u) (realPt v))
    {G G' : ℝ → ℝ} {F F' : Finset ℝ} (hG : ∀ r, 0 ≤ r → r ∉ F → G r = a.w.cum s r) (hG' : ∀ r, 0 ≤ r → r ∉ F' → G' r = b.w.cum s r)
    (hGG : ∀ x ∈ s.ray, ∀ y ∈ s.ray, b.f (realPt y) = a.f (realPt x) → a.f (realPt x) ∈ O → G |x| = G' |y|) :
    a.w.cum s |u| = b.w.cum s |v| := by
  obtain ⟨δ, hδ, ψ, mo, e, c, h⟩ := line_near ha hb hO hr hg hz hm
  have mu : u ∈ Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have nI : Ioo (u - δ) (u + δ) ∈ 𝓝 u := isOpen_Ioo.mem_nhds mu
  have c' : Tendsto ψ (𝓝 u) (𝓝 v) := e ▸ c
  have ta : ∀ {l : Filter ℝ}, l ≤ 𝓝 u → Tendsto (fun x => |x|) l (𝓝 |u|) := fun h => (continuous_abs.tendsto u).mono_left h
  have tb : ∀ {l : Filter ℝ}, l ≤ 𝓝 u → Tendsto (fun x => |ψ x|) l (𝓝 |v|) := fun h => ((continuous_abs.tendsto v).comp c').mono_left h
  have le0 : ∀ S : Set ℝ, 𝓝[S] u ≤ 𝓝 u := fun S => nhdsWithin_le_nhds
  cases s
  · have hu : u < 0 := by simpa [Side.ray, Side.sign] using hu
    have hv : v < 0 := by simpa [Side.ray, Side.sign] using hv
    refine cum_core a.w b.w _ hG hG' (l := 𝓝[<] u) (p := fun x => |x|) (q := fun x => |ψ x|)
      (tendsto_nhdsWithin_iff.2 ⟨ta (le0 _), ?_⟩) (tendsto_nhdsWithin_iff.2 ⟨tb (le0 _), ?_⟩) (abs_nonneg _) (abs_nonneg _) ?_
    all_goals filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nI] with x h1 h2
    · have h1 : x < u := h1
      show |u| < |x|
      rw [abs_of_neg hu, abs_of_neg (h1.trans hu)]; linarith
    all_goals have h3 : ψ x < v := e ▸ mo h2 mu h1
    · show |v| < |ψ x|
      rw [abs_of_neg hv, abs_of_neg (h3.trans hv)]; linarith
    · have h1 : x < u := h1
      exact hGG x (by simpa [Side.ray, Side.sign] using h1.trans hu) (ψ x) (by simpa [Side.ray, Side.sign] using h3.trans hv) (h x h2).1 (h x h2).2
  · have hu : 0 < u := by simpa [Side.ray, Side.sign] using hu
    have hv : 0 < v := by simpa [Side.ray, Side.sign] using hv
    refine cum_core a.w b.w _ hG hG' (l := 𝓝[>] u) (p := fun x => |x|) (q := fun x => |ψ x|)
      (tendsto_nhdsWithin_iff.2 ⟨ta (le0 _), ?_⟩) (tendsto_nhdsWithin_iff.2 ⟨tb (le0 _), ?_⟩) (abs_nonneg _) (abs_nonneg _) ?_
    all_goals filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nI] with x h1 h2
    · have h1 : u < x := h1
      show |u| < |x|
      rw [abs_of_pos hu, abs_of_pos (hu.trans h1)]; exact h1
    all_goals have h3 : v < ψ x := e ▸ mo mu h2 h1
    · show |v| < |ψ x|
      rw [abs_of_pos hv, abs_of_pos (hv.trans h3)]; exact h3
    · have h1 : u < x := h1
      exact hGG x (by simpa [Side.ray, Side.sign] using hu.trans h1) (ψ x) (by simpa [Side.ray, Side.sign] using hv.trans h3) (h x h2).1 (h x h2).2

end IGBlueprint.Lib.N11_4Tgc
