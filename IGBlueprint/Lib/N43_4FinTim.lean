import IGBlueprint.Lib.N43_4FinHlp
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N43_1FinStg
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 43.4: a curve along a stage

`Timed c a f p₀ φ`: after the time `p₀` the curve `c` is the image under `f` of the stage `a`, in the clock `φ`. `Timed.pieces`: if the
stage has interior representatives among the prefixes of the curves `R i`, then a piece of `c` in the half-plane is a piece of one `R i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

local notation "𝕀" => unitInterval

/-- After the time `p₀` the curve is the image of the stage. -/
structure Timed (c : Curve) (a : Stage) (f : SphereMap) (p₀ : ℝ) (φ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMonoOn φ {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}
  run : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → φ t ∈ Ioo p₀ 1 → c.run (φ t) = f (pt (a.η t))
  surj : ∀ p ∈ Ioo p₀ 1, ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ φ t = p

theorem prefix_start {c d : Curve} (h : c.Prefix d) : c.start = d.start := by
  obtain ⟨t, ht, rfl⟩ := h
  show (d.part 0 t).run 0 = _
  rw [N17_1Fin.part_run _ ht ⟨le_rfl, zero_le_one⟩, mul_zero]; rfl

theorem map_ends {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf]
  constructor
  · rw [N4_3Rep.start_ofRaw]
    show f (c.rep 0) = f (c.run 0)
    exact congrArg f (N17_2Chart.run_coe c 0).symm
  · rw [N4_3Rep.finish_ofRaw]
    show f (c.rep 1) = f (c.run 1)
    exact congrArg f (N17_2Chart.run_coe c 1).symm

theorem arc_start {α : ℝ → ℂ} {s v : ℝ} (hsv : s ≤ v) (h : Continuous α) : (arc α s v).start = pt (α s) := by
  rw [arc_eq hsv h.continuousOn, N4_3Rep.start_ofRaw]
  show pt (α (s + (v - s) * ((0 : unitInterval) : ℝ))) = _
  congr 2; simp

variable {c : Curve} {a : Stage} {f : SphereMap} {p₀ : ℝ} {φ : ℝ≥0 → ℝ} {codes : ℕ → OpenPath} {R : ℕ → Curve} {d : ℕ → ℂ}

theorem Timed.image (h : Timed c a f p₀ φ) {s v : ℝ≥0} (hsv : s ≤ v) (hv : (v : ℝ≥0∞) < a.life) (h0 : p₀ < φ s) (h1 : φ v < 1) :
    c.run '' Icc (φ s) (φ v) = (fun t => f (pt (a.η t))) '' Icc s v := by
  have hl : ∀ t ≤ v, (t : ℝ≥0∞) < a.life := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt hv
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ Ioo p₀ 1 := ⟨h0.trans_le hp.1, hp.2.trans_lt h1⟩
    obtain ⟨t, ht, rfl⟩ := h.surj p hp'
    exact ⟨t, ⟨(h.mono.le_iff_le (hl s hsv) ht).1 hp.1, (h.mono.le_iff_le ht hv).1 hp.2⟩, (h.run t ht hp').symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h2 := h.mono.monotoneOn (hl s hsv) (hl t ht.2) ht.1
    have h3 := h.mono.monotoneOn (hl t ht.2) hv ht.2
    exact ⟨φ t, ⟨h2, h3⟩, h.run t (hl t ht.2) ⟨h0.trans_le h2, h3.trans_lt h1⟩⟩

/-- **Pieces of a curve along a stage.** -/
theorem Timed.pieces (h : Timed c a f p₀ φ) (hg : a.generated) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life})
    (hf : ContinuousOn f (closure half)) (hfi : InjOn f half)
    (hin : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → φ t ∈ Ioo p₀ 1 → f (pt (a.η t)) ∈ half → a.η t ∈ H)
    (hcd : ∀ i n, (codes i n).Prefix (R i)) (hs : ∀ i, (R i).start = pt (d i)) (hpc : a.interiorPieces f codes)
    {r u v : ℝ} (hr : p₀ < r) (hru : r < u) (huv : u < v) (hv : v < 1) (hH : c.run '' Icc r v ⊆ half) {O : Set Sph}
    (hO : O ∈ 𝓝 (c.run r)) :
    ∃ i, ∃ t ∈ Ioo r u, ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ pt (d i) ∈ O ∧ Same c t v (R i) q q' := by
  obtain ⟨r', hr', rfl⟩ := h.surj r ⟨hr, hru.trans (huv.trans hv)⟩
  obtain ⟨u', hu', rfl⟩ := h.surj u ⟨hr.trans hru, huv.trans hv⟩
  obtain ⟨v', hv', rfl⟩ := h.surj v ⟨hr.trans (hru.trans huv), hv⟩
  have hru' : r' < u' := (h.mono.lt_iff_lt hr' hu').1 hru
  have huv' : u' < v' := (h.mono.lt_iff_lt hu' hv').1 huv
  have hl : ∀ t ≤ v', (t : ℝ≥0∞) < a.life := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt hv'
  have himg := h.image (hru'.trans huv').le hv' hr hv
  rw [himg] at hH
  have hup : ∀ t ∈ Icc r' v', a.η t ∈ H := fun t ht => by
    have h2 := h.mono.monotoneOn hr' (hl t ht.2) ht.1
    have h3 := h.mono.monotoneOn (hl t ht.2) hv' ht.2
    exact hin t (hl t ht.2) ⟨hr.trans_le h2, h3.trans_lt hv⟩ (hH ⟨t, ht, rfl⟩)
  have hη : Continuous a.η := N4_3Start.eta_continuous hg
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  -- the neighbourhood
  have hrr : c.run (φ r') = f (pt (a.η r')) := h.run r' hr' ⟨hr, hru.trans (huv.trans hv)⟩
  have hrH : pt (a.η r') ∈ half := ⟨_, hup r' ⟨le_rfl, (hru'.trans huv').le⟩, rfl⟩
  have hfa : ContinuousAt f (pt (a.η r')) := (hf.mono subset_closure).continuousAt (N17_2Far.isOpen_half.mem_nhds hrH)
  have hO' : (fun z : ℂ => f (pt z)) ⁻¹' O ∈ 𝓝 (a.η r') :=
    (ContinuousAt.comp (f := pt) hfa OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (by
      show O ∈ 𝓝 (f (pt (a.η r')))
      rw [← hrr]; exact hO)
  obtain ⟨i, n, s, hsI, e, e1, e2, e3, e4⟩ := hpc r' u' v' hru' huv' hv' (by rintro _ ⟨t, ht, rfl⟩; exact hup t ht) _ hO'
  have hsv : s < v' := hsI.2.trans huv'
  have hsv' : (s : ℝ) < v' := NNReal.coe_lt_coe.2 hsv
  have hs1 : φ r' < φ s := h.mono hr' (hl s hsv.le) hsI.1
  have hs2 : φ s < φ u' := h.mono (hl s hsv.le) hu' hsI.2
  -- the stretch
  have hinj : InjOn (tr a) (Icc 0 (v' : ℝ)) := fun x hx y hy hxy => by
    have h4 : ∀ z ∈ Icc (0 : ℝ) v', ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz => hl _ (Real.toNNReal_le_iff_le_coe.2 hz.2)
    have h5 := hi (h4 x hx) (h4 y hy) hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  have hA := after_seg hη s.coe_nonneg hsv' hinj
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at hA
  rw [hA] at e4
  have htr : (arc (tr a) s v').trace = (fun t => pt (a.η t)) '' Icc s v' := by
    rw [trace_arc hsv'.le hα.continuousOn]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨(x : ℝ), ⟨NNReal.coe_le_coe.2 hx.1, NNReal.coe_le_coe.2 hx.2⟩, rfl⟩, ?_⟩
      show pt (a.η (x : ℝ).toNNReal) = _
      rw [Real.toNNReal_coe]
  have hsub : (arc (tr a) s v').trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨_, hup x ⟨hsI.1.le.trans hx.1, hx.2⟩, rfl⟩
  have hst : ((arc (tr a) s v').map f).start = f (pt (a.η s)) := by
    rw [(map_ends hsub hf).1, arc_start hsv'.le hα]
    show f (pt (a.η (s : ℝ).toNNReal)) = _
    rw [Real.toNNReal_coe]
  have hT : ((arc (tr a) s v').map f).trace = (fun t => f (pt (a.η t))) '' Icc s v' := by
    rw [N19_2.trace_map_eq hsub hf, htr, image_image]
  have hP := StrongMarkov.prefix_trans e4 (hcd i n)
  obtain ⟨q, q', h1, h2, h3, h4, -, h6⟩ := prefix_tail hP (by rw [hst, e3]) e1
  refine ⟨i, φ s, ⟨hs1, hs2⟩, q, q', h1, h2, h3, ?_, ?_, ?_⟩
  · -- the seed
    have h7 := prefix_start hP
    have h8 := prefix_start (N10_9Fin.prefix_join (a := e) (b := (arc (tr a) s v').map f) (by rw [hst, e3]))
    rw [← hs, ← h7, ← h8]
    obtain ⟨_, ⟨z, hz, rfl⟩, h9⟩ := e2 ⟨0, mem0, rfl⟩
    show e.run 0 ∈ O
    rw [← h9]; exact hz.1
  · rw [h4, hst]
    exact h.run s (hl s hsv.le) ⟨hr.trans hs1, hs2.trans (huv.trans hv)⟩
  · rw [h6, hT, h.image hsv.le hv' (hr.trans hs1) hv]

/-! ### The clock of the path -/

/-- **The image of the path of a stage** in a clock. -/
theorem timed_map (hg : a.generated) (hs : N2_8.SimpleStage a) (hl : 0 < a.life) (hP : a.path.Simple)
    (hf : ContinuousOn f (closure half)) (hfi : InjOn f a.path.trace) :
    (∃ φ, Timed (a.path.map f) a f 0 φ) ∧ (a.path.map f).Simple := by
  have hsub := N4_1.trace_path_subset hg
  have hcF : ContinuousOn (f ∘ a.path.run) 𝕀 := hf.comp (cont a.path).continuousOn fun u hu => hsub ⟨u, hu, rfl⟩
  obtain ⟨ψ, g1, g2, g3⟩ := N5_2Fin.exists_clock hcF
  change ∀ u : 𝕀, (a.path.map f).run (ψ u) = f (a.path.run u) at g3
  have gi : Function.Injective ψ := fun u v huv => by
    have h1 : f (a.path.run u) = f (a.path.run v) := by rw [← g3, ← g3, huv]
    exact Subtype.ext (hP u.2 v.2 (hfi ⟨u, u.2, rfl⟩ ⟨v, v.2, rfl⟩ h1))
  have gm : StrictMono ψ := g1.strictMono_of_injective gi
  obtain ⟨χ, k1, k2, k3, k4, k5, k6⟩ := N5_2Fin.path_clock hg hs hl
  have hu : ∀ t : ℝ≥0, (t : ℝ) / (1 + t) ∈ 𝕀 ∧ (t : ℝ) / (1 + t) < 1 := fun t => by
    have h1 : (t : ℝ) / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨⟨by positivity, h1.le⟩, h1⟩
  let ι : ℝ≥0 → 𝕀 := fun t => ⟨(t : ℝ) / (1 + t), (hu t).1⟩
  have hι : Monotone ι := fun s t hst => by
    show (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t)
    have h1 : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrun : ∀ t, a.path.run (χ (ι t)) = pt (a.η t) := fun t => by
    rw [k5]
    have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring
    show a.fromTime ((t : ℝ) / (1 + t)) = _
    rw [Stage.fromTime, ite_eq_left (hu t).2, e, Real.toNNReal_coe]
  refine ⟨⟨fun t => ψ (χ (ι t)), ⟨fun s hs' t ht hst => ?_, fun t _ _ => ?_, fun p hp => ?_⟩⟩, fun p hp q hq he => ?_⟩
  · refine gm ((k1 (hι hst.le)).lt_of_ne fun e => hst.ne (hs.1 hs' ht (OnePoint.coe_injective ?_)))
    show pt (a.η s) = pt (a.η t)
    rw [← hrun, ← hrun, e]
  · rw [g3, hrun]
  · obtain ⟨u, hu1⟩ := g2 ⟨p, hp.1.le, hp.2.le⟩
    obtain ⟨u', rfl⟩ := k2 u
    have h1 : (χ u' : ℝ) < 1 := lt_of_le_of_ne (χ u').2.2 fun e => by
      have h2 : χ u' = 1 := Subtype.ext e
      have h3 : ψ 1 = 1 := by
        obtain ⟨w, hw⟩ := g2 1
        have h4 := g1 (show w ≤ 1 from w.2.2)
        rw [hw] at h4; exact le_antisymm (ψ 1).2.2 h4
      rw [h2, h3] at hu1
      exact hp.2.ne (congrArg Subtype.val hu1).symm
    obtain ⟨h2, h3⟩ := k6 u' h1
    refine ⟨_, h3, ?_⟩
    have h4 : ι ((u' : ℝ) / (1 - u')).toNNReal = u' := Subtype.ext (by
      show (((u' : ℝ) / (1 - u')).toNNReal : ℝ) / (1 + (((u' : ℝ) / (1 - u')).toNNReal : ℝ)) = u'
      have h5 : (0 : ℝ) < 1 - u' := by linarith
      rw [Real.coe_toNNReal _ (div_nonneg u'.2.1 h5.le)]
      field_simp; ring)
    show (ψ (χ (ι _)) : ℝ) = p
    rw [h4, hu1]
  · obtain ⟨u, hu1⟩ := g2 ⟨p, hp⟩
    obtain ⟨v, hv1⟩ := g2 ⟨q, hq⟩
    have h1 : (ψ u : ℝ) = p := congrArg Subtype.val hu1
    have h2 : (ψ v : ℝ) = q := congrArg Subtype.val hv1
    rw [← h1, ← h2, g3, g3] at he
    have h3 : u = v := Subtype.ext (hP u.2 v.2 (hfi ⟨u, u.2, rfl⟩ ⟨v, v.2, rfl⟩ he))
    rw [← h1, ← h2, h3]

/-- The first part of the curve. -/
theorem Timed.part (h : Timed c a f 0 φ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : Timed (c.part 0 τ) a f 0 fun t => φ t / τ := by
  refine ⟨fun s hs t ht hst => div_lt_div_of_pos_right (h.mono hs ht hst) h0, fun t ht hφ => ?_, fun p hp => ?_⟩
  · have h2 : φ t = τ * (φ t / τ) := (mul_div_cancel₀ _ h0.ne').symm
    have h3 : 0 < φ t := by rw [h2]; exact mul_pos h0 hφ.1
    have h4 : φ t < τ := (div_lt_one h0).1 hφ.2
    rw [N17_1Fin.part_run c ⟨h0.le, h1⟩ ⟨hφ.1.le, hφ.2.le⟩, ← h2]
    exact h.run t ht ⟨h3, h4.trans_le h1⟩
  · obtain ⟨t, ht, he⟩ := h.surj (τ * p) ⟨mul_pos h0 hp.1, by nlinarith [hp.2, hp.1]⟩
    exact ⟨t, ht, by show φ t / τ = p; rw [he, mul_div_cancel_left₀ _ h0.ne']⟩

theorem part_simple (hc : c.Simple) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : (c.part 0 τ).Simple := fun p hp q hq he => by
  rw [N17_1Fin.part_run c ⟨h0.le, h1⟩ hp, N17_1Fin.part_run c ⟨h0.le, h1⟩ hq] at he
  have h2 : ∀ x ∈ 𝕀, τ * x ∈ 𝕀 := fun x hx => ⟨mul_nonneg h0.le hx.1, mul_le_one₀ h1 hx.1 hx.2⟩
  exact mul_left_cancel₀ h0.ne' (hc (h2 p hp) (h2 q hq) he)

end IGBlueprint.Lib.N43_4Fin
