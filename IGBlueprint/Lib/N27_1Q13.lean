import IGBlueprint.Lib.N27_1FinBnk
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N27_1Q13Bank
import IGBlueprint.Lib.N27_1Q13Hit
import IGBlueprint.Arrivals

/-!
# Node 27.1, piece Q13: a landing in the bank chart is a trial with gap zero

`trial_of_landing`: if the model ray lands on the real axis of the bank chart with wall gap zero, and the helper ray
sees it through the chart, then the helper ray arrives at the stopped receiver as a trial: first contact, small
past, side `d` and gap `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees Bank Lands LogArc)
open IGBlueprint.Lib.N28_2Fin (Fine localArc_of_logArc)

namespace IGBlueprint.Lib.N27_1Q13

/-- **A landing in the bank chart is a trial with gap zero.** -/
theorem trial_of_landing {k θ : ℝ} (hk : flowing k) {d : Side} {U : Window} {z z' : ℂ} {γ γ' g : Ray}
    {e : PlaneRay} {q s r : ℝ} (hγ : Fine (around U z) γ) (hγ' : Fine (around U z') γ')
    (hg : Fine (around hWin Complex.I) g) (he : N29_7Fin.Fine e) (hq : Ray.live (around U z) γ q)
    (hlog : ∀ t ≤ q, Ray.logPath (around U z) γ t = e.tipLog t)
    {f : Flattening} (hf : PairLift univ f.F f.L) {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ} {T : ℝ → ℝ}
    (hB : Bank d e ((Homeomorph.addRight z).trans f.F) (fun a b => f.L (a + z) (b + z)) q s r φ A T)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r)
    (hiso : ∀ x ∈ Ioo (-(|w₀.re| + 2 * w₀.im)) (|w₀.re| + 2 * w₀.im), ∀ N ∈ 𝓝 (T x),
      e.η (T x) ∉ closure (e.η '' (Iic q \ N)))
    {O : Set ℂ} (hO : IsOpen O) (hOU : closure O ⊆ points U)
    (hφO : ∀ w ∈ halfDisk (|w₀.re| + 2 * w₀.im), φ w + z ∈ O)
    (hφO' : ∀ x ∈ Ioo (-(|w₀.re| + 2 * w₀.im)) (|w₀.re| + 2 * w₀.im), φ (x : ℂ) + z ∈ O)
    (hland : Lands k d univ g)
    (hsee : Sees k U z' θ (hCap 2) (fun u => φ (w₀.im * u + w₀.re) + z)
      (fun u => A (w₀.im * u + w₀.re) (w₀.im * u + w₀.re)) g γ') :
    (Passage.ray U z γ k θ).trial (Passage.ray U z' γ' k θ) k d q O := by
  have hel : LogArc univ e.tipLog :=
    ⟨isOpen_univ, fun _ _ => subset_univ _, he.cont.continuousOn, he.line.inj.injOn, he.line.lo⟩
  have hal : LogArc (N25_6Fin.Alive (around U z) γ) (deck 0 ∘ Ray.logPath (around U z) γ) := hγ.logArc 0
  have hbl := hγ'.logArc 0
  have hqa : q ∈ N25_6Fin.Alive (around U z) γ := hq
  have hread : ∀ t ≤ q, (deck 0 ∘ Ray.logPath (around U z) γ) t = e.tipLog t := fun t ht => by
    show deck 0 (Ray.logPath (around U z) γ t) = _
    rw [deck_zero, hlog t ht]
  obtain ⟨hz', x, hx, τ, hτ, hτp, hbef, hlate⟩ := helper_end (θ := θ) hk hγ' hg hB hw₀ hsm hO hOU hφO' hland hsee
  set a := Passage.ray U z γ k θ with ha
  set b := Passage.ray U z' γ' k θ with hb
  have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw₀R : w₀ ∈ halfDisk (|w₀.re| + 2 * w₀.im) := by
    have := seat_half hw₀ (by simpa [modelU] using zero_modelU : Complex.I ∈ halfDisk 2)
    rwa [seat_I] at this
  have hsq : T x < q := (hB.time x hxr).1
  have hex : φ (x : ℂ) = e.η (T x) := (hB.time x hxr).2
  have hsa : T x ∈ a.I := hal.low q hqa hsq.le
  have hap : ∀ t ≤ q, a.pos t = e.η t + z := fun t ht => by
    show Complex.exp ((deck 0 ∘ Ray.logPath (around U z) γ) t) + z = _
    rw [hread t ht, he.exp]
  have haI : a.I ∩ Iic q = Iic q := inter_eq_right.2 (hal.low q hqa)
  have hla : a.localArc (T x) := hγ.isPath.arc _ hsa
  have hlb : b.localArc τ := hγ'.isPath.arc _ hτ
  have heq : a.pos (T x) = b.pos τ := by rw [hap _ hsq.le, hτp, hex]
  -- the helper ray before the landing is off the past of the receiver
  have hoff : ∀ v < τ, b.pos v ≠ z ∧ ∀ t ≤ q, b.pos v ≠ a.pos t := fun v hv => by
    obtain ⟨u, hu, h1⟩ := hbef v hv
    obtain ⟨h2, h3⟩ := hB.out u (half_mono hsm.le hu)
    refine ⟨fun h => h2 (by rw [h1] at h; simpa using h), fun t ht h => h3 t ht ?_⟩
    rw [h1, hap t ht] at h
    exact add_right_cancel h
  have hearl : ∀ v ∈ b.I, b.earlier v ⊆ insert z' (b.pos '' Iic v) := fun v hv => hγ'.earlier_subset hv
  obtain ⟨m, hm1, hm2⟩ := bank_turn hf hB hxr
  refine ⟨T x, τ, ⟨hq, hsq, ⟨hla, ?_, ?_⟩, ⟨hlb, ⟨hτ, mem_Iic.2 le_rfl⟩, ?_⟩, heq, ?_⟩, ?_, ⟨⟨hla, hlb, heq⟩, ?_⟩, ?_⟩
  · rw [haI]; exact hsq.le
  · -- the visit of the receiver is isolated
    intro N hN hcl
    rw [haI] at hcl
    refine hiso x hx N hN ?_
    have h1 : a.pos '' (Iic q \ N) = (fun w => w + z) '' (e.η '' (Iic q \ N)) := by
      rw [image_image]
      exact image_congr fun t ht => hap t ht.1
    rw [h1, hap _ hsq.le] at hcl
    have h2 := map_mem_closure (continuous_sub_right z) hcl (t := e.η '' (Iic q \ N)) (by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hw)
    simpa using h2
  · -- the arrival is fresh
    intro N hN hcl
    obtain ⟨c, hc, hcN⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := τ)).1 (mem_nhdsWithin_of_mem_nhds hN)
    have hcτ : c < τ := hc
    have hsub : (b.I ∩ Iic τ) \ N ⊆ b.I ∩ Iic c := by
      refine fun t ht => ⟨ht.1.1, ?_⟩
      by_contra h2
      rcases (mem_Iic.1 ht.1.2).eq_or_lt with h3 | h3
      · exact ht.2 (h3 ▸ mem_of_mem_nhds hN)
      · exact ht.2 (hcN ⟨not_le.1 h2, h3⟩)
    have h1 : b.pos τ ∈ b.earlier c := closure_mono (image_mono hsub) hcl
    rcases hearl c (hbl.low τ hτ hcτ.le) h1 with h2 | ⟨v, hv, h2⟩
    · rw [hτp, hz'] at h2
      have h3 := congrArg Complex.im
        (hB.inj (ofReal_mem_shd hxr) (half_shd (half_mono hsm.le hw₀R)) (add_right_cancel h2))
      rw [Complex.ofReal_im] at h3
      exact hw₀.ne h3
    · obtain ⟨u, hu, h3⟩ := hbef v (lt_of_le_of_lt hv hcτ)
      rw [h3, hτp] at h2
      have h4 := hB.inj (half_shd (half_mono hsm.le hu)) (ofReal_mem_shd hxr) (add_right_cancel h2)
      have h5 : 0 < u.im := hu.1
      rw [h4, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5
  · rw [haI, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨t, ht, h1⟩
    exact (hoff v hv.2).2 t ht h1.symm
  · -- the past of the helper ray
    refine (hearl τ hτ).trans ?_
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · rw [hz']
      exact hφO w₀ hw₀R
    · rcases (mem_Iic.1 hv).eq_or_lt with rfl | h1
      · rw [hτp]; exact hφO' x hx
      · obtain ⟨u, hu, h2⟩ := hbef v h1
        rw [h2]; exact hφO u hu
  · -- the straightening and the gap
    have hT := T_nhds hB hxr
    have hTq : ∀ t ∈ T '' Ioo (-r) r, t < q ∧ (f.F (e.η t + z)).im = 0 := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨(hB.time y hy).1, ?_⟩
      rw [← (hB.time y hy).2]; exact hB.real y hy
    set p := φ (x : ℂ) + z with hp
    have hpim : (f.F p).im = 0 := hB.real x hxr
    have hside : ∀ v ∈ Iio τ, 0 < -d.sign * (f.F (b.pos v) + -f.F p).im := fun v hv => by
      obtain ⟨u, hu, h1⟩ := hbef v hv
      have h2 : d.sign * (f.F (φ u + z)).im < 0 := hB.side u (half_mono hsm.le hu)
      rw [h1, Complex.add_im, Complex.neg_im, hpim, neg_zero, add_zero]
      linarith
    refine ⟨⟨f.F.trans (Homeomorph.addRight (-f.F p)), f.L⟩, ⟨⟨hf.1, fun u hu v hv huv => ?_⟩, ?_, _, hT, ?_, ?_⟩,
      ⟨?_, ?_⟩, m, m, ⟨?_, ?_⟩, ?_⟩
    · have h1 : (f.F v + -f.F p) - (f.F u + -f.F p) = f.F v - f.F u := by ring
      show ArgOf (f.L u v) (((f.F v + -f.F p) - (f.F u + -f.F p)) / (v - u)) ∧ _
      rw [h1]; exact hf.2 u hu v hv huv
    · show f.F (a.pos (T x)) + -f.F p = 0
      rw [hap _ hsq.le, ← hex]; exact add_neg_cancel _
    · intro t ht t' ht' htt
      show (f.F (a.pos t) + -f.F p).re < (f.F (a.pos t') + -f.F p).re
      rw [hap _ (hTq t ht).1.le, hap _ (hTq t' ht').1.le, Complex.add_re, Complex.add_re]
      have h1 : (f.F (e.η t + z)).re < (f.F (e.η t' + z)).re := hB.incr ht ht' htt
      linarith
    · intro t ht
      show (f.F (a.pos t) + -f.F p).im = 0
      rw [hap _ (hTq t ht).1.le, Complex.add_im, Complex.neg_im, (hTq t ht).2, hpim]; simp
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hside v hv).le
    · exact (eventually_of_mem self_mem_nhdsWithin hside).frequently
    · filter_upwards [hm1, Ioo_mem_nhdsGT hsq] with u hu huq
      show logSecants (N25_6Fin.Alive (around U z) γ) (deck 0 ∘ Ray.logPath (around U z) γ) (T x) u +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) (T x)) ((deck 0 ∘ Ray.logPath (around U z) γ) u) +
          f.L (a.pos (T x)) (a.pos u) = _
      rw [N27_3K8.secants_eq hal hel hqa (mem_univ q) hread huq.1 huq.2.le, hread _ hsq.le, hread _ huq.2.le,
        hap _ hsq.le, hap _ huq.2.le]
      exact hu
    · filter_upwards [hlate] with v hv
      obtain ⟨u, hu, h1, h2⟩ := hv
      have h3 := hm2 u (half_mono hsm.le hu)
      show b.arg v τ + f.L (b.pos v) (b.pos τ) = Flattening.halfArg d (-(f.F (b.pos v) + -f.F p)) + fullTurn * m
      rw [h2, h1, hτp, ← sub_eq_add_neg, ← h3]
      ring
    · show (0 : ℝ) = b.offset - a.offset + ((m - m : ℤ) : ℝ) * period k
      rw [show b.offset = a.offset from rfl]; simp
  · filter_upwards [self_mem_nhdsWithin] with v hv h1
    rcases hγ.earlier_subset hqa h1 with h2 | ⟨t, ht, h2⟩
    · exact (hoff v hv).1 h2
    · exact (hoff v hv).2 t ht h2.symm

end IGBlueprint.Lib.N27_1Q13
