import IGBlueprint.Lib.N72_3FinLapLin
import IGBlueprint.Lib.N32_3FinEq
import IGBlueprint.Lib.N55_1FinVwA

/-!
# Node 72.3, `CfgStep`: the sides of a proper line

`sch_up`, `sch_down`: near each of its points a proper line has a half disk on each side, as small as we want.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N55_1Fin (packed_inj)

/-! ### The plane in a strip -/

/-- The plane, pressed into the strip `|im| < 1`. -/
def kp (z : ℂ) : ℂ := z.re + ((z.im / (1 + |z.im|) : ℝ) : ℂ) * Complex.I
def kq (z : ℂ) : ℂ := z.re + ((z.im / (1 - |z.im|) : ℝ) : ℂ) * Complex.I

theorem kp_re (z : ℂ) : (kp z).re = z.re := by
  simp only [kp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
theorem kp_im (z : ℂ) : (kp z).im = z.im / (1 + |z.im|) := by
  simp only [kp, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
theorem kq_re (z : ℂ) : (kq z).re = z.re := by
  simp only [kq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
theorem kq_im (z : ℂ) : (kq z).im = z.im / (1 - |z.im|) := by
  simp only [kq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem kp_lt (z : ℂ) : |(kp z).im| < 1 := by
  rw [kp_im, abs_div, abs_of_pos (show (0:ℝ) < 1 + |z.im| by positivity), div_lt_one (by positivity)]; linarith

theorem kp_cont : Continuous kp := by
  have : ∀ z : ℂ, (1 + |z.im|) ≠ 0 := fun z => by positivity
  unfold kp; fun_prop (disch := exact this _)

theorem kq_cont : ContinuousOn kq {z | |z.im| < 1} := by
  have : ∀ z ∈ {z : ℂ | |z.im| < 1}, (1 - |z.im|) ≠ 0 := fun z hz => by
    have : |z.im| < 1 := hz
    linarith
  unfold kq
  refine (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
  exact Complex.continuous_im.continuousOn.div (by fun_prop) this

theorem kq_kp (z : ℂ) : kq (kp z) = z := by
  apply Complex.ext
  · rw [kq_re, kp_re]
  · rw [kq_im, kp_im, abs_div, abs_of_pos (show (0:ℝ) < 1 + |z.im| by positivity)]
    have h : (1 + |z.im|) ≠ 0 := by positivity
    field_simp; ring_nf

theorem kp_kq {z : ℂ} (h : |z.im| < 1) : kp (kq z) = z := by
  have h1 : 0 < 1 - |z.im| := by linarith
  apply Complex.ext
  · rw [kp_re, kq_re]
  · rw [kp_im, kq_im, abs_div, abs_of_pos h1]
    have h2 : 1 + |z.im| / (1 - |z.im|) ≠ 0 := by positivity
    field_simp; ring_nf

theorem kp_inj : Injective kp := fun z w h => by rw [← kq_kp z, h, kq_kp]

theorem kp_line {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (kp ∘ f) :=
  ⟨kp_cont.comp hf.cont, kp_inj.comp hf.inj, hf.lo.congr fun t => (kp_re _).symm, hf.hi.congr fun t => (kp_re _).symm⟩

/-- The upper side goes to the upper side. -/
theorem kp_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} : kp z ∈ upSet (kp ∘ f) ↔ z ∈ upSet f := by
  have hg := kp_line hf
  obtain ⟨a1, a2, a3, a4, a5, a6, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hf.sides
  obtain ⟨b1, b2, b3, b4, -, -, -, -⟩ := hg.sides
  have hoff : ∀ w ∉ range f, kp w ∈ upSet (kp ∘ f) ∪ downSet (kp ∘ f) := fun w hw => by
    rw [b4]; rintro ⟨t, e⟩; exact hw ⟨t, kp_inj e⟩
  have hup : ∀ (S : Set ℂ), IsPreconnected S → S ⊆ (range f)ᶜ → (∃ w ∈ S, kp w ∈ upSet (kp ∘ f)) → ∀ w ∈ S, kp w ∈ upSet (kp ∘ f) := by
    rintro S hS h1 ⟨w, hw, h2⟩ w' hw'
    have h3 : (kp '' S ∩ upSet (kp ∘ f)).Nonempty := ⟨_, ⟨w, hw, rfl⟩, h2⟩
    exact (hS.image kp kp_cont.continuousOn).subset_left_of_subset_union b1 b2 b3 (by rintro _ ⟨v, hv, rfl⟩; exact hoff v (h1 hv)) h3 (mem_image_of_mem _ hw')
  have hdn : ∀ (S : Set ℂ), IsPreconnected S → S ⊆ (range f)ᶜ → (∃ w ∈ S, kp w ∈ downSet (kp ∘ f)) → ∀ w ∈ S, kp w ∈ downSet (kp ∘ f) := by
    rintro S hS h1 ⟨w, hw, h2⟩ w' hw'
    have h3 : (kp '' S ∩ downSet (kp ∘ f)).Nonempty := ⟨_, ⟨w, hw, rfl⟩, h2⟩
    exact (hS.image kp kp_cont.continuousOn).subset_right_of_subset_union b1 b2 b3 (by rintro _ ⟨v, hv, rfl⟩; exact hoff v (h1 hv)) h3 (mem_image_of_mem _ hw')
  -- a point far up and a point far down, by the vertical rays
  obtain ⟨H, hH⟩ := hf.exists_im_bound 0 0
  have ray : ∀ {t : ℝ}, (f t).re = 0 → |(f t).im| < H := fun {t} h => hH t (by simp [h])
  have key : ∀ (u v : ℝ), v / (1 + |v|) ≤ u / (1 + |u|) → v ≤ u := fun u v h => by
    by_contra hn
    have hn := not_le.1 hn
    have p1 : (0:ℝ) < 1 + |u| := by positivity
    have p2 : (0:ℝ) < 1 + |v| := by positivity
    rw [div_le_div_iff₀ p2 p1] at h
    rcases le_total 0 u with h1 | h1 <;> rcases le_total 0 v with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at h; nlinarith
    · linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2] at h; nlinarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2] at h; nlinarith
  set y₁ : ℝ := max Y (H + 1)
  set y₂ : ℝ := min Y' (-H - 1)
  have r1 : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have r2 : ∀ y : ℝ, ((y : ℂ) * Complex.I).im = y := fun y => by simp
  have e1 : kp ((y₁ : ℂ) * Complex.I) ∈ upSet (kp ∘ f) := by
    refine hg.mem_upSet_of_ray fun t ht => ?_
    rintro ⟨s, e⟩
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp only [comp_apply, Complex.add_re, Complex.add_im, kp_re, kp_im, r1, r2, add_zero] at h1 h2
    have h3 := ray h1
    have h4 := key (f s).im y₁ (by rw [h2]; linarith)
    have h5 := le_max_right Y (H + 1)
    have := abs_lt.1 h3
    linarith [this.2]
  have e2 : kp ((y₂ : ℂ) * Complex.I) ∈ downSet (kp ∘ f) := by
    refine hg.mem_downSet_of_ray fun t ht => ?_
    rintro ⟨s, e⟩
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp only [comp_apply, Complex.sub_re, Complex.sub_im, kp_re, kp_im, r1, r2, sub_zero] at h1 h2
    have h3 := ray h1
    have h4 := key y₂ (f s).im (by rw [h2]; linarith)
    have h5 := min_le_right Y' (-H - 1)
    have := abs_lt.1 h3
    linarith [this.1]
  constructor
  · intro h
    have h1 : z ∉ range f := fun ⟨t, e⟩ => (range_notMem_sides hg t).1 (by rw [comp_apply, e]; exact h)
    rw [← mem_compl_iff, ← a4] at h1
    refine h1.resolve_right fun h2 => ?_
    exact Set.disjoint_left.1 b3 h (hdn _ a6 (a4 ▸ subset_union_right) ⟨_, hY' _ (min_le_left _ _), e2⟩ z h2)
  · exact fun h => hup _ a5 (a4 ▸ subset_union_left) ⟨_, hY _ (le_max_left _ _), e1⟩ z h

/-! ### Half disks on a side -/

/-- A chart of the side `S` of a line near the point `p` of the line. -/
def Sch (S : Set ℂ) (p : ℂ) : Prop := ∃ φ : ℂ → ℂ, ContinuousOn φ H ∧ MapsTo φ H S ∧ Tendsto φ (𝓝[H] 0) (𝓝 p) ∧
  ∀ ε > 0, ∃ O, IsOpen O ∧ p ∈ O ∧ O ∩ S ⊆ φ '' (H ∩ ball 0 ε)

theorem sch_one {f : ℝ → ℂ} (hf : ProperLine f) (hb : ∀ t, |(f t).im| < 1) (s : ℝ) : Sch {z | z ∈ upSet f ∧ z.im < 1} (f s) := by
  obtain ⟨l, hv, hL, hD, τ, -, hτ, hs⟩ := exists_strip hf hb
  obtain ⟨x, hx, rfl⟩ := hs s
  have hcl : ∀ {z : ℂ}, z ∈ H → z + x ∈ H := fun {z} hz => by
    show 0 < (z + x).im
    have : 0 < z.im := hz
    simpa using this
  have hd : ∀ {z : ℂ}, z ∈ H → z ∈ closure H \ {0} := fun {z} hz => ⟨subset_closure hz, fun h => by
    rw [mem_singleton_iff.1 h] at hz; exact absurd (show (0:ℝ) < (0:ℂ).im from hz) (by simp)⟩
  have hx0 : (x : ℂ) ∈ closure H \ {0} := ⟨N29_7Fin.ofReal_clH _, by simpa using hx.ne'⟩
  refine ⟨fun z => l.liftMap (z + x), ?_, ?_, ?_, fun ε hε => ?_⟩
  · exact hL.cont.comp (by fun_prop) fun z hz => hd (hcl hz)
  · intro z hz; have := hL.maps (hcl hz); rwa [hD] at this
  · have h1 := (hL.cont _ hx0).tendsto
    rw [hτ x hx] at h1
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => z + x) (𝓝 0) (𝓝 (0 + x)) := tendsto_id.add_const _
      rw [zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hd (hcl hz)
  · set K : Set Sph := closure half ∩ (pt '' ball (x : ℂ) ε)ᶜ
    have hK : IsCompact K := (isClosed_closure.inter (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl).isCompact
    have hE1 := hv.2.2.1
    have hE2 := hv.2.2.2.1.injOn
    have hC : IsClosed (l.chart '' K) := (hK.image_of_continuousOn (hE1.mono inter_subset_left)).isClosed
    have hno : pt (pk (f (τ x))) ∉ l.chart '' K := by
      rintro ⟨w, ⟨hw1, hw2⟩, e⟩
      rw [← hτ x hx, ← hL.chart _ hx0] at e
      have := hE2 hw1 (N4_5.pt_mem_closure_half (by simp)) e
      exact hw2 (this ▸ ⟨_, mem_ball_self hε, rfl⟩)
    refine ⟨(fun z => pt (pk z)) ⁻¹' (l.chart '' K)ᶜ, hC.isOpen_compl.preimage (OnePoint.continuous_coe.comp continuous_pk), hno, ?_⟩
    rintro z ⟨hz1, hz2⟩
    obtain ⟨w, hw, rfl⟩ := hL.surj (show z ∈ points l.dom by rw [hD]; exact hz2)
    refine ⟨w - x, ⟨?_, ?_⟩, by simp⟩
    · show 0 < (w - x).im
      have : 0 < w.im := hw
      simpa using this
    · by_contra hn
      refine hz1 ⟨pt w, ⟨subset_closure ⟨w, hw, rfl⟩, ?_⟩, hL.chart _ (hd hw)⟩
      rintro ⟨w', hw', e⟩
      rw [OnePoint.coe_injective e] at hw'
      exact hn (by simpa [dist_eq_norm] using hw')

/-- **Half disks above a proper line.** -/
theorem sch_up {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) : Sch (upSet f) (f s) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := sch_one (kp_line hf) (fun t => kp_lt _) s
  have hb : ∀ z ∈ H, |(φ z).im| < 1 := fun z hz => by
    rw [abs_lt]
    refine ⟨?_, (h2 hz).2⟩
    by_contra hn
    exact Set.disjoint_left.1 (kp_line hf).sides.2.2.1 (h2 hz).1
      ((N53_2Fin.strip_sides (kp_line hf) (a := -1) (b := 1) fun t => abs_lt.1 (kp_lt _)).1 (show (φ z).im ≤ -1 from not_lt.1 hn))
  refine ⟨kq ∘ φ, kq_cont.comp h1 hb, fun z hz => ?_, ?_, fun ε hε => ?_⟩
  · rw [← kp_up hf, comp_apply, kp_kq (hb z hz)]; exact (h2 hz).1
  · have h5 : ContinuousAt kq (kp (f s)) := kq_cont.continuousAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (kp_lt _))
    have h6 := h5.tendsto.comp h3
    rwa [kq_kp] at h6
  · obtain ⟨O, o1, o2, o3⟩ := h4 ε hε
    refine ⟨kp ⁻¹' O, o1.preimage kp_cont, o2, ?_⟩
    rintro z ⟨z1, z2⟩
    obtain ⟨w, hw, e⟩ := o3 ⟨z1, (kp_up hf).2 z2, (abs_lt.1 (kp_lt z)).2⟩
    exact ⟨w, hw, by rw [comp_apply, e, kq_kp]⟩

/-- **Half disks below a proper line.** -/
theorem sch_down {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) : Sch (downSet f) (f s) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := sch_up (neg_line hf) (-s)
  have hn : ∀ {z : ℂ}, z ∈ upSet (fun t => -f (-t)) → -z ∈ downSet f := fun {z} hz => by
    have h5 : -z ∉ range f := by
      rintro ⟨t, e⟩
      exact (range_notMem_sides (neg_line hf) (-t)).1 (by show -f (- -t) ∈ _; rw [neg_neg, e, neg_neg]; exact hz)
    rw [← mem_compl_iff, ← hf.sides.2.2.2.1] at h5
    refine h5.resolve_left fun h6 => ?_
    -- both sides of the line go to the upper side
    have h7 : False := by
      have h9 := (neg_line hf).sides
      have hup := side_map hf (neg_line hf) (Homeomorph.neg ℂ) (S := downSet f) (T := upSet f) (by
        ext w
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨-t, by simp⟩
        · rintro ⟨t, rfl⟩; exact ⟨_, ⟨-t, rfl⟩, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by
        obtain ⟨w, hw⟩ : (downSet f).Nonempty := by
          obtain ⟨Y, hY⟩ := hf.sides.2.2.2.2.2.2.2; exact ⟨_, hY Y le_rfl⟩
        exact ⟨-w, ⟨w, hw, rfl⟩, neg_down hf hw⟩)
      have hal : ∀ w ∉ range f, -w ∈ upSet fun t => -f (-t) := fun w hw => by
        have hw' : w ∈ upSet f ∪ downSet f := by rw [hf.sides.2.2.2.1]; exact hw
        rcases hw' with hw' | hw'
        · have hne : ((Homeomorph.neg ℂ) '' upSet f ∩ upSet fun t => -f (-t)).Nonempty := ⟨z, ⟨-z, h6, neg_neg z⟩, hz⟩
          have := (hf.sides.2.2.2.2.1.image (Homeomorph.neg ℂ) (Homeomorph.neg ℂ).continuous.continuousOn).subset_left_of_subset_union h9.1 h9.2.1 h9.2.2.1
            (by
              rw [h9.2.2.2.1]; rintro _ ⟨v, hv, rfl⟩ ⟨t, e⟩
              have e' : f (-t) = v := neg_injective e
              exact (range_notMem_sides hf (-t)).1 (e' ▸ hv)) hne
          exact this (mem_image_of_mem _ hw')
        · exact hup ⟨w, hw', rfl⟩
      obtain ⟨Y, hY⟩ := h9.2.2.2.2.2.2.2
      have hw := hY Y le_rfl
      have := hal (-((Y : ℂ) * Complex.I)) (by
        rintro ⟨t, e⟩
        exact (range_notMem_sides (neg_line hf) (-t)).2 (by show -f (- -t) ∈ _; rw [neg_neg, e, neg_neg]; exact hw))
      rw [neg_neg] at this
      exact Set.disjoint_left.1 h9.2.2.1 this hw
    exact h7
  simp only [neg_neg] at h3
  refine ⟨fun z => -φ z, h1.neg, fun z hz => hn (h2 hz), by simpa using h3.neg, fun ε hε => ?_⟩
  obtain ⟨O, o1, o2, o3⟩ := h4 ε hε
  refine ⟨(fun z => -z) ⁻¹' O, o1.preimage continuous_neg, by simpa using o2, ?_⟩
  rintro z ⟨z1, z2⟩
  obtain ⟨w, hw, e⟩ := o3 ⟨z1, neg_down hf z2⟩
  exact ⟨w, hw, by show -φ w = z; rw [e, neg_neg]⟩

end IGBlueprint.Lib.N72_3Fin.Cfg
