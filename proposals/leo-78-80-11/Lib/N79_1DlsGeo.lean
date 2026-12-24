import IGBlueprint.Lib.N79_1DlsArc
import IGBlueprint.Lib.N79_1DlsClk
import IGBlueprint.Lib.N79_1DlsFib
import IGBlueprint.Lib.N79_1SndStaysPass
import IGBlueprint.Lib.N1_1Pass

/-!
# 79.1, `TailSame`: the two tails begin together, without probability

`tails_begin`. `v` is line 2 of `I` in the plane. Its lifts to the strip of `J₁` from the time `T₂` of the force mark of `J₁`
and from the time `T₀` of the force mark of `J` agree where both are defined, and `T₂ ≤ T₀`; so the line 2 of `J₁` passes, from
the point of the force mark of `J` on, through the points of the tail. The lifts to the strip of `J` then agree too.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover Set Filter Topology IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

/-- Dense times off the grown piece, for a stopped line 2. -/
theorem dense_part {I : AnnularCut} {A B G L : Curve} {T : ℝ} (hI : I.marked) (hB : A.Prefix B) (ho : I.ordered (B, G))
    (hfin : LineFinite B) (gfin : LineFinite G) (hT : T ∈ Ioo (0:ℝ) 1) {σ : ℝ} (hσ : σ ∈ Ioc (0:ℝ) 1)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, L.run t = G.run (σ * t)) {s u : ℝ} (s0 : 0 ≤ s) (su : s < u) (u1 : u ≤ 1) :
    ∃ s' u' : ℝ, s ≤ s' ∧ s' < u' ∧ u' ≤ u ∧ ∀ x ∈ Icc s' u', ∀ n : ℤ, ∀ w ∈ Icc (0:ℝ) 1,
      value ((A.part 0 T).run w) + n * τ ≠ value (L.run x) := by
  have σ0 := hσ.1
  obtain ⟨s', u', h1, h2, h3, off⟩ := dense_off hI hB ho hfin gfin hT (s := σ * s) (u := σ * u)
    (mul_nonneg σ0.le s0) (mul_lt_mul_of_pos_left su σ0) (mul_le_one₀ hσ.2 (s0.trans su.le) u1)
  have a1 : s ≤ s' / σ := (le_div_iff₀ σ0).2 (by linarith)
  have a3 : u' / σ ≤ u := (div_le_iff₀ σ0).2 (by linarith)
  refine ⟨s' / σ, u' / σ, a1, div_lt_div_of_pos_right h2 σ0, a3, fun x hx n w hw => ?_⟩
  have x01 : x ∈ Icc (0:ℝ) 1 := ⟨s0.trans (a1.trans hx.1), hx.2.trans (a3.trans u1)⟩
  rw [hL x x01]
  refine off (σ * x) ⟨?_, ?_⟩ n w hw
  · have := (div_le_iff₀ σ0).1 hx.1; linarith
  · have := (le_div_iff₀ σ0).1 hx.2; linarith

/-- A path in the inner edge meets a rational height on every interval. -/
theorem rational_height {v : ℝ → ℂ} {s u : ℝ} (su : s < u) (vc : ContinuousOn v (Icc s u)) (vi : InjOn v (Icc s u))
    (h0 : ∀ t ∈ Icc s u, (v t).re = 0) : ∃ t ∈ Icc s u, ∃ q : ℚ, v t = ((q:ℝ):ℂ) * Complex.I := by
  have sI : s ∈ Icc s u := left_mem_Icc.2 su.le
  have uI : u ∈ Icc s u := right_mem_Icc.2 su.le
  have ax : ∀ t ∈ Icc s u, ((v t).im : ℂ) * Complex.I = v t := fun t ht => by
    apply Complex.ext <;> simp [h0 t ht]
  have ne : (v s).im ≠ (v u).im := fun e => su.ne (vi sI uI (by rw [← ax s sI, ← ax u uI, e]))
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (min_lt_max.2 ne)
  have ic := intermediate_value_uIcc (f := fun t => (v t).im) (a := s) (b := u)
    (by rw [uIcc_of_le su.le]; exact Complex.continuous_im.comp_continuousOn vc)
  obtain ⟨t, ht, e⟩ := ic (show (q:ℝ) ∈ uIcc (v s).im (v u).im from ⟨q1.le, q2.le⟩)
  rw [uIcc_of_le su.le] at ht
  have e' : (v t).im = q := e
  exact ⟨t, ht, q, by rw [← ax t ht, e']⟩

variable {I J J₁ : AnnularCut} {A A₁ B G : Curve} {T T₁ : ℝ} {Φ Φc Φ₀ Φ₁ Ψ : ℂ → ℂ}

/-- **The tail in the later cut begins later.** -/
theorem force_later (g₁ : Grown I J₁ A₁ T₁ Φ₀) (c₁ : Closes I J₁ Φ₀ Φ₁) (hsec : Second I A₁ G) (hB : A₁.Prefix B)
    (ho : I.ordered (B, G)) (hfin : LineFinite B) {L : Curve} (hLs : L.Simple) (hLt : L.trace ⊆ I.strip ∪ I.base)
    {σ : ℝ} (hσ : σ ∈ Ioc (0:ℝ) 1) (hL : ∀ t ∈ Icc (0:ℝ) 1, L.run t = G.run (σ * t))
    (rat : ∀ t ∈ Ioo (0:ℝ) 1, ∀ q : ℚ, L.run t ≠ pt (((q:ℝ):ℂ) * Complex.I))
    {T₀ T₂ : ℝ} (h0 : T₀ ∈ Ico (0:ℝ) 1) (h2 : T₂ ∈ Ico (0:ℝ) 1) (e2 : L.run T₂ = pt (Φ₁ (J₁.force * Complex.I)))
    {y : ℝ → ℂ} (ym : ∀ t ∈ Icc T₀ 1, y t ∈ closedStrip J₁.modulus) (ye : ∀ t ∈ Icc T₀ 1, value (L.run t) = Φ₁ (y t)) :
    T₂ ≤ T₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have gfin : LineFinite G := IGBlueprint.Root79TailDeep.lineFinite_of hsec.trace
  obtain ⟨Ts, hTs, eTs, before⟩ := IGBlueprint.Root79Pass.passForce I J₁ A₁ B G T₁ Φ₀ Φ₁ g₁ c₁ hsec hB ho hfin
  have T2I : T₂ ∈ Icc (0:ℝ) 1 := ⟨h2.1, h2.2.le⟩
  have sT : Ts = σ * T₂ := hsec.simple ⟨hTs.1, hTs.2.le⟩
    ⟨mul_nonneg hσ.1.le h2.1, mul_le_one₀ hσ.2 h2.1 h2.2.le⟩ (by rw [eTs, ← hL T₂ T2I, e2])
  have fin : ∀ t ∈ Icc (0:ℝ) 1, L.run t = pt (value (L.run t)) := fun t ht => (strip_run g₁.markI hLt ht).1
  have vc := cont_value fin
  have vi : InjOn (fun t => value (L.run t)) (Icc (0:ℝ) 1) := fun x hx z hz k =>
    hLs hx hz (by rw [fin x hx, fin z hz]; exact congrArg pt k)
  obtain ⟨s, u, a1, a2, a3, off⟩ := dense_part g₁.markI hB ho hfin gfin g₁.time hσ hL (s := T₀) (u := (T₀ + T₂)/2)
    h0.1 (by linarith) (by linarith [h2.2])
  have sub : Icc s u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (h0.1.trans a1) (by linarith [h2.2])
  have re0 : ∀ t ∈ Icc s u, (value (L.run t)).re = 0 := by
    intro t ht
    have t0 : t ∈ Icc T₀ 1 := ⟨a1.trans ht.1, (sub ht).2⟩
    have tl : t < T₂ := by linarith [ht.2]
    have ylt : (y t).re < J₁.modulus := by
      refine lt_of_le_of_ne (ym t t0).2 fun h => ?_
      have := (c₁.edge _ (ym t t0)).1 h
      rw [← ye t t0] at this
      exact (strip_run g₁.markI hLt (sub ht)).2.2.ne this
    have y0 : (y t).re = 0 := by
      by_contra hne
      have hop : y t ∈ J₁.openStrip := ⟨lt_of_le_of_ne (ym t t0).1 (Ne.symm hne), ylt⟩
      refine before (σ * t) ⟨mul_nonneg hσ.1.le (sub ht).1, by rw [sT]; exact mul_lt_mul_of_pos_left tl hσ.1⟩ ?_
      rw [← hL t (sub ht), ye t t0, c₁.comm _ (ym t t0)]
      exact (strip_facts J₁ g₁.markJ).mem _ hop
    rcases base_on g₁ c₁ y0 with h | ⟨w, hw, n, h⟩
    · rw [ye t t0]; exact h
    · exact absurd (h.trans (ye t t0).symm) (off t ht n w hw)
  -- a rational height inside
  have in1 : Icc ((2*s+u)/3) ((s+2*u)/3) ⊆ Ioo s u := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have in2 := in1.trans Ioo_subset_Icc_self
  obtain ⟨t, ht, q, hq⟩ := rational_height (v := fun t => value (L.run t)) (s := (2*s+u)/3) (u := (s+2*u)/3) (by linarith)
    (vc.mono (in2.trans sub)) (vi.mono (in2.trans sub)) fun t ht => re0 t (in2 ht)
  have tI := in1 ht
  refine rat t ⟨lt_of_le_of_lt (h0.1.trans a1) tI.1, lt_of_lt_of_le tI.2 (by linarith [h2.2])⟩ q ?_
  rw [fin t (sub (in2 ht))]
  exact congrArg pt hq

end IGBlueprint.Lib.N79_1Dls
