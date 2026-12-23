import IGBlueprint.Lib.N16_1FinRst
import IGBlueprint.Lib.N16_1FinRev
import IGBlueprint.Lib.N19_4Add

/-!
# Node 16.1: initial pieces of mapped curves, scaling, and the far weight

* `mem_through`: the points of the initial piece of `ofFun G` up to a point `r`;
* `adj_dil`: the adjacent law is scale invariant;
* `off_law`: the chord with the weights `b` at `0⁻` and `K-6-b` at `x > 0` is the read back piece of the chord
  with the weights `b` and `0`;
* `tail_run`: the tail at the first visit of `-x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

attribute [-instance] curveTopology

local notation "I" => unitInterval

section Curves

variable {G : ℝ → Sph} {q r : Sph}

theorem rawOf_at (hG : ContinuousOn G I) (u : I) : rawOf G u = G u := N1_2.ofFun_spec hG u

theorem clock_of_ne (hG : ContinuousOn G I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h : G s ≠ G t) :
    0 < Curve.clock (rawOf G) 1 :=
  N5_2.clock_pos_of_ne (rawOf G) (a := ⟨s, hs⟩) (b := ⟨t, ht⟩) (by rw [rawOf_at hG, rawOf_at hG]; exact h)

theorem firstTime_le {c : Curve} {t : ℝ} (ht : t ∈ I) (h : c.run t = r) : c.firstTime {r} ≤ t :=
  ft_le (w := ⟨t, ht⟩) (by rw [← N17_2Chart.run_coe]; exact h)

theorem le_firstTime {c : Curve} {t : ℝ} (ht : t ∈ I) (h : ∀ s ∈ I, c.run s = r → t ≤ s) :
    t ≤ c.firstTime {r} := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro s (rfl | hs)
  · exact ht.2
  · exact h s hs.1 hs.2

theorem trace_through (c : Curve) : (c.through {r}).trace = c.run '' Icc 0 (c.firstTime {r}) :=
  N15_1.trace_part c le_rfl (ft_mem _ _).1 (ft_mem _ _).2

theorem mem_through_of (hG : ContinuousOn G I) (hL : 0 < Curve.clock (rawOf G) 1) {u : ℝ} (hu : u ∈ I)
    (hq : G u = q) (h : ∀ s ∈ I, s < u → G s ≠ r) : q ∈ ((Curve.ofFun G).through {r}).trace := by
  have hr := run_Phi hG hL
  rw [trace_through]
  refine ⟨N4_3Rep.Phi (rawOf G) ⟨u, hu⟩, ⟨(N4_3Rep.Phi (rawOf G) ⟨u, hu⟩).2.1, ?_⟩, by rw [hr]; exact hq⟩
  refine le_firstTime (N4_3Rep.Phi (rawOf G) ⟨u, hu⟩).2 fun t ht he => ?_
  obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj (rawOf G) hL ⟨t, ht⟩
  have he' : G s = r := by rw [← hr s, hs]; exact he
  have hus : (⟨u, hu⟩ : I) ≤ s := by
    by_contra hn
    exact h s s.2 (not_le.1 hn) he'
  have := N4_3Rep.Phi_mono (rawOf G) hus
  rw [hs] at this
  exact this

theorem of_mem_through (hG : ContinuousOn G I) (hL : 0 < Curve.clock (rawOf G) 1) (hqr : q ≠ r)
    (h : q ∈ ((Curve.ofFun G).through {r}).trace) : ∃ u ∈ I, G u = q ∧ ∀ s ∈ I, s < u → G s ≠ r := by
  have hr := run_Phi hG hL
  rw [trace_through] at h
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := h
  have htI : t ∈ I := ⟨ht0, ht1.trans (ft_mem _ _).2⟩
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (rawOf G) hL ⟨t, htI⟩
  have hGu : G u = q := by rw [← hr u, hu]; exact ht
  refine ⟨u, u.2, hGu, fun s hs hsu he => ?_⟩
  have h1 : (Curve.ofFun G).run (N4_3Rep.Phi (rawOf G) ⟨s, hs⟩) = r := by rw [hr]; exact he
  have h2 := ht1.trans (firstTime_le (N4_3Rep.Phi (rawOf G) ⟨s, hs⟩).2 h1)
  have h3 := N4_3Rep.Phi_mono (rawOf G) (show (⟨s, hs⟩ : I) ≤ u from hsu.le)
  rw [hu] at h3
  have h4 : t = N4_3Rep.Phi (rawOf G) ⟨s, hs⟩ := le_antisymm h2 h3
  apply hqr
  rw [← ht, h4, h1]

end Curves

/-! ### Scaling -/

theorem adj_dil {K b a u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    (adjLaw K b a).map (fun c => c.map (dilation u)) = adjLaw K b a := by
  have h := N61_1.chordal_wdil' (q := K) (w := Word.adjacent b a) hK (N3_2.ordered_adj b a) hu
  have e : N61_1.wdil u (Word.adjacent b a) = Word.adjacent b a := by
    simp [N61_1.wdil, Word.adjacent]
  rw [e] at h
  exact h.symm

theorem ae_dil {K b a u : ℝ} (hK : 0 < K) (hu : 0 < u) {p : Curve → Prop}
    (h : ∀ᵐ c ∂adjLaw K b a, p c) : ∀ᵐ c ∂adjLaw K b a, p (c.map (dilation u)) := by
  rw [← adj_dil hK hu] at h
  exact ae_of_ae_map (N61_1.measurable_cmap (N61_1.continuous_dilation hu.ne')).aemeasurable h

/-! ### The far weight -/

theorem ordered_off {b x a : ℝ} (hx : 0 < x) : (offWord b x a).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi := Fin.fin_one_eq_zero i
    have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · intro i
    have hi := Fin.fin_one_eq_zero i
    subst hi; exact le_rfl
  · intro i j hij
    have hi := Fin.fin_one_eq_zero i
    have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · intro i
    have hi := Fin.fin_one_eq_zero i
    subst hi; exact hx.le

theorem off_law {K b x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (hx : 0 < x) :
    (adjLaw K b 0).map (fun c => (c.through {realPt (-x)}).map (mob x⁻¹)) =
      chordal K (offWord b x (K - 6 - b)) := by
  have hc : crit K = K / 2 - 4 := rfl
  have h4 := hK.1
  have hne : K - 6 - 0 - b ≠ 0 := by
    have : 0 < K - 6 - 0 - b := by linarith
    exact this.ne'
  rw [ret_law hK hb hb' (by norm_num) hx hne]
  refine N19_4Add.chordal_eq_of_zero (by linarith) (legal_retWord hK hb hb' (by norm_num) hx).1 (ordered_off hx)
    (Fin.castLEOrderEmb le_rfl) (Fin.natAddOrderEmb 1)
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj
    show K - 6 - b = K - 6 - 0 - b
    ring
  · exact absurd ⟨i, rfl⟩ hi
  · fin_cases i
    · rfl
    · exact absurd ⟨⟨0, Nat.one_pos⟩, rfl⟩ hi

/-! ### The tail -/

theorem tail_run {x : ℝ} {c : Curve} (hc : halfChord c) (h : realPt (-x) ∈ c.trace) :
    c.run (c.firstTime {realPt (-x)}) = realPt (-x) ∧ (stopAt x).cut c = c.part 0 (c.firstTime {realPt (-x)}) ∧
      (stopAt x).tail c = c.part (c.firstTime {realPt (-x)}) 1 := by
  obtain ⟨t, ht, he⟩ := h
  have h1 := rep_ft (K := {realPt (-x)}) isClosed_singleton (c := c)
    ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact he⟩
  rw [← N17_2Chart.run_coe] at h1
  refine ⟨h1, rfl, ?_⟩
  exact after_part (N1_1.Lc_pos_of_ne (by rw [hc.1, hc.2.1]; exact OnePoint.coe_ne_infty _)) (ft_mem _ _)

/-- **After the first visit of `-x` a path without a fold misses `(-x,0)`.** -/
theorem tail_miss {x : ℝ} {c : Curve} (hc : halfChord c) (h : realPt (-x) ∈ c.trace) (hf : ¬ Fold 0 c) :
    ∀ y, 0 < y → y < x → realPt (-y) ∉ ((stopAt x).tail c).trace := by
  obtain ⟨h1, -, h3⟩ := tail_run hc h
  intro y hy hyx hm
  have hτ := ft_mem {realPt (-x)} c
  rw [h3, N15_1.trace_part c hτ.1 hτ.2 le_rfl] at hm
  obtain ⟨t, ht, he⟩ := hm
  exact hf ⟨_, hτ, t, ⟨hτ.1.trans ht.1, ht.2⟩, ht.1, y, x, hy, hyx, by rw [h1, he]⟩

end IGBlueprint.Lib.N16_1Fin
