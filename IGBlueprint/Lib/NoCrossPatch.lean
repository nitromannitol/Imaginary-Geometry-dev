import Mathlib

/-!
# A continuous lift of the argument on a compact convex set, off the zeros

The zero set of `w` is arbitrary: the zeros may accumulate. Near each point the set without the zeros is connected in
arbitrarily small neighbourhoods, and near each point there is a lift. Then there is one lift on the whole set.

Proof: the part of `Q` off the zeros in an open set `O` is connected if `Q ∩ O` is convex (`precon`).
So two lifts on two open sets whose intersection has a convex trace on `Q` differ there by one multiple of `2π` and can
be glued (`Good.glue`). Lifts on small open rectangles are glued first along one coordinate, then along the other
(`chain`). No partition of unity and no complex logarithm is needed.
-/

set_option autoImplicit false

open Set Filter Topology

namespace PatchLift

/-- There is a lift on the points of `Q` in `O` off the zeros of `w`. -/
def Good (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (O : Set (ℝ × ℝ)) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ∀ q ∈ O, q ∈ Q → w q ≠ 0 →
    ContinuousWithinAt f {z | z ∈ Q ∧ w z ≠ 0} q ∧ w q = ‖w q‖ * Complex.exp (f q * Complex.I)

/-- `f` has the value `b` near `p`, at the points of `Q` off the zeros of `w`. -/
def Lab (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (f : ℝ × ℝ → Bool) (p : ℝ × ℝ) (b : Bool) : Prop :=
  ∃ V : Set (ℝ × ℝ), V ∈ 𝓝[Q] p ∧ ∀ q ∈ V, q ∈ Q → w q ≠ 0 → f q = b

theorem Good.mono {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℂ} {O O' : Set (ℝ × ℝ)} (h : Good Q w O)
    (hs : ∀ q ∈ O', q ∈ Q → q ∈ O) : Good Q w O' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun q hq hqQ hwq => hf q (hs q hq hqQ) hqQ hwq⟩

theorem exists_pt {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0})
    {p : ℝ × ℝ} (hp : p ∈ Q) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝[Q] p) : ∃ q ∈ V, q ∈ Q ∧ w q ≠ 0 := by
  obtain ⟨u, hu, hpu, hsub⟩ := mem_nhdsWithin.1 hV
  obtain ⟨V', hV', -, hc⟩ := hloc p hp u (hu.mem_nhds hpu)
  obtain ⟨q, hq, hwq⟩ := hc.nonempty
  have hq' : q ∈ u ∩ Q := hV' hq
  exact ⟨q, hsub hq', hq'.2, hwq⟩

theorem lab_uniq {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0})
    {f : ℝ × ℝ → Bool} {p : ℝ × ℝ} (hp : p ∈ Q) {b b' : Bool} (h : Lab Q w f p b) (h' : Lab Q w f p b') :
    b = b' := by
  obtain ⟨V, hV, hb⟩ := h
  obtain ⟨V', hV', hb'⟩ := h'
  obtain ⟨q, hq, hqQ, hwq⟩ := exists_pt hloc hp (Filter.inter_mem hV hV')
  exact (hb q hq.1 hqQ hwq).symm.trans (hb' q hq.2 hqQ hwq)

/-- Off the zeros, the part of `Q` in an open set with convex trace on `Q` is preconnected. -/
theorem precon {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0})
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hQO : Convex ℝ (Q ∩ O)) :
    IsPreconnected {q | q ∈ O ∧ q ∈ Q ∧ w q ≠ 0} := by
  refine isPreconnected_of_forall_constant ?_
  intro f hf x hx y hy
  obtain ⟨hxO, hxQ, hwx⟩ := hx
  obtain ⟨hyO, hyQ, hwy⟩ := hy
  have hV : ∀ p ∈ Q, p ∈ O → ∃ b : Bool, Lab Q w f p b := by
    intro p hp hpO
    obtain ⟨V, hVs, hVn, hVc⟩ := hloc p hp O (hO.mem_nhds hpO)
    obtain ⟨q0, hq0⟩ := hVc.nonempty
    refine ⟨f q0, V, hVn, fun q hq _ hwq => ?_⟩
    have hsub : {q | q ∈ V ∧ w q ≠ 0} ⊆ {q | q ∈ O ∧ q ∈ Q ∧ w q ≠ 0} :=
      fun z hz => ⟨(hVs hz.1).1, (hVs hz.1).2, hz.2⟩
    have hqm : q ∈ {q | q ∈ V ∧ w q ≠ 0} := ⟨hq, hwq⟩
    exact hVc.isPreconnected.constant (hf.mono hsub) hqm hq0
  have hself : ∀ p ∈ Q, p ∈ O → w p ≠ 0 → Lab Q w f p (f p) := by
    intro p hp hpO hwp
    obtain ⟨b, V, hVn, hb⟩ := hV p hp hpO
    have hpV : p ∈ V := mem_of_mem_nhdsWithin hp hVn
    have e : f p = b := hb p hpV hp hwp
    rw [e]
    exact ⟨V, hVn, hb⟩
  have hxm : x ∈ Q ∩ O := ⟨hxQ, hxO⟩
  have hym : y ∈ Q ∩ O := ⟨hyQ, hyO⟩
  have key : ∀ b : Bool, Lab Q w f x b ↔ Lab Q w f y b := by
    refine hQO.isPreconnected.induction₂ (fun p p' => ∀ b : Bool, Lab Q w f p b ↔ Lab Q w f p' b) ?_ ?_ ?_ hxm hym
    · rintro p ⟨hp, hpO⟩
      obtain ⟨b0, V, hVn, hb0⟩ := hV p hp hpO
      obtain ⟨u, hu, hpu, hsub⟩ := mem_nhdsWithin.1 hVn
      have l1 : Lab Q w f p b0 := ⟨V, hVn, hb0⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hpu), self_mem_nhdsWithin] with p' h1 h2
      have l2 : Lab Q w f p' b0 := ⟨V, mem_nhdsWithin.2 ⟨u, hu, h1, hsub⟩, hb0⟩
      intro b
      constructor
      · intro h
        rw [lab_uniq hloc hp h l1]
        exact l2
      · intro h
        rw [lab_uniq hloc h2.1 h l2]
        exact l1
    · intro p q r _ _ _ h1 h2 b
      exact (h1 b).trans (h2 b)
    · intro p q _ _ h b
      exact (h b).symm
  exact lab_uniq hloc hyQ ((key (f x)).1 (hself x hxQ hxO hwx)) (hself y hyQ hyO hwy)

/-- A continuous function with integer values on a preconnected set does not grow. -/
theorem int_le {T : Set (ℝ × ℝ)} (hT : IsPreconnected T) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g T)
    (hn : ∀ q ∈ T, ∃ n : ℤ, g q = n) {x y : ℝ × ℝ} (hx : x ∈ T) (hy : y ∈ T) : g y ≤ g x := by
  by_contra hcon
  have hlt : g x < g y := not_le.1 hcon
  obtain ⟨m, hm⟩ := hn x hx
  obtain ⟨n, hn'⟩ := hn y hy
  have h1 : (m : ℝ) < n := by linarith
  have h2 : m < n := by exact_mod_cast h1
  have h3 : m + 1 ≤ n := by omega
  have h4 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h3
  have h5 : (m : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hgz⟩ := hT.intermediate_value hx hy hg h5
  obtain ⟨k, hk⟩ := hn z hz
  have h6 : 2 * (k : ℝ) = 2 * (m : ℝ) + 1 := by linarith
  have h7 : 2 * k = 2 * m + 1 := by exact_mod_cast h6
  omega

/-- Two lifts on two open sets whose intersection has a convex trace on `Q` can be glued. -/
theorem Good.glue {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0})
    {O1 O2 : Set (ℝ × ℝ)} (h1o : IsOpen O1) (h2o : IsOpen O2) (hconv : Convex ℝ (Q ∩ (O1 ∩ O2)))
    (h1 : Good Q w O1) (h2 : Good Q w O2) : Good Q w (O1 ∪ O2) := by
  classical
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hT : IsPreconnected {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} := precon hloc (h1o.inter h2o) hconv
  have hTR : {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} ⊆ {z | z ∈ Q ∧ w z ≠ 0} := fun z hz => hz.2
  have hc1 : ContinuousOn f1 {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} :=
    fun q hq => (hf1 q hq.1.1 hq.2.1 hq.2.2).1.mono hTR
  have hc2 : ContinuousOn f2 {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} :=
    fun q hq => (hf2 q hq.1.2 hq.2.1 hq.2.2).1.mono hTR
  have hint : ∀ q ∈ {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0}, ∃ n : ℤ, (f1 q - f2 q) / (2 * Real.pi) = n := by
    rintro q ⟨⟨hq1, hq2⟩, hqQ, hwq⟩
    have e1 := (hf1 q hq1 hqQ hwq).2
    have e2 := (hf2 q hq2 hqQ hwq).2
    have hne : ((‖w q‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hwq)
    have he : Complex.exp ((f1 q : ℂ) * Complex.I) = Complex.exp ((f2 q : ℂ) * Complex.I) :=
      mul_left_cancel₀ hne (e1.symm.trans e2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h3 : ((f1 q : ℝ) : ℂ) = ((f2 q + n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    have h4 : f1 q = f2 q + n * (2 * Real.pi) := Complex.ofReal_injective h3
    refine ⟨n, ?_⟩
    rw [div_eq_iff hpi]
    linarith
  have hN : ∃ n : ℤ, ∀ q, q ∈ O1 → q ∈ O2 → q ∈ Q → w q ≠ 0 → f1 q = f2 q + n * (2 * Real.pi) := by
    by_cases hne : ({q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} : Set (ℝ × ℝ)).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨n, hn⟩ := hint x hx
      have hg : ContinuousOn (fun q => (f1 q - f2 q) / (2 * Real.pi)) {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} :=
        (hc1.sub hc2).div_const _
      refine ⟨n, fun q hq1 hq2 hqQ hwq => ?_⟩
      have hq : q ∈ {q | q ∈ O1 ∩ O2 ∧ q ∈ Q ∧ w q ≠ 0} := ⟨⟨hq1, hq2⟩, hqQ, hwq⟩
      have a1 : (f1 q - f2 q) / (2 * Real.pi) ≤ (f1 x - f2 x) / (2 * Real.pi) :=
        int_le (g := fun q => (f1 q - f2 q) / (2 * Real.pi)) hT hg hint hx hq
      have a2 : (f1 x - f2 x) / (2 * Real.pi) ≤ (f1 q - f2 q) / (2 * Real.pi) :=
        int_le (g := fun q => (f1 q - f2 q) / (2 * Real.pi)) hT hg hint hq hx
      have a3 : (f1 q - f2 q) / (2 * Real.pi) = n := by linarith
      rw [div_eq_iff hpi] at a3
      linarith
    · exact ⟨0, fun q hq1 hq2 hqQ hwq => absurd ⟨q, ⟨hq1, hq2⟩, hqQ, hwq⟩ hne⟩
  obtain ⟨n, hn⟩ := hN
  obtain ⟨F, hFa, hFb⟩ : ∃ F : ℝ × ℝ → ℝ, (∀ q, q ∈ O1 → F q = f1 q) ∧
      ∀ q, q ∉ O1 → F q = f2 q + n * (2 * Real.pi) :=
    ⟨fun q => if q ∈ O1 then f1 q else f2 q + n * (2 * Real.pi), fun q h => ite_eq_left h, fun q h => ite_eq_right h⟩
  have hF2 : ∀ q, q ∈ O2 → q ∈ Q → w q ≠ 0 → F q = f2 q + n * (2 * Real.pi) := by
    intro q hq2 hqQ hwq
    by_cases h : q ∈ O1
    · rw [hFa q h]
      exact hn q h hq2 hqQ hwq
    · exact hFb q h
  refine ⟨F, fun q hq hqQ hwq => ?_⟩
  by_cases h : q ∈ O1
  · obtain ⟨c, e⟩ := hf1 q h hqQ hwq
    constructor
    · refine c.congr_of_eventuallyEq ?_ (hFa q h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h1o.mem_nhds h)] with z hz
      exact hFa z hz
    · rw [hFa q h]
      exact e
  · have hq2 : q ∈ O2 := hq.resolve_left h
    obtain ⟨c, e⟩ := hf2 q hq2 hqQ hwq
    constructor
    · have c' : ContinuousWithinAt (fun z => f2 z + n * (2 * Real.pi)) {z | z ∈ Q ∧ w z ≠ 0} q :=
        c.add continuousWithinAt_const
      refine c'.congr_of_eventuallyEq ?_ (hF2 q hq2 hqQ hwq)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h2o.mem_nhds hq2), self_mem_nhdsWithin] with z hz hz'
      exact hF2 z hz hz'.1 hz'.2
    · have e3 : ((f2 q + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
          = (f2 q : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hF2 q hq2 hqQ hwq, e3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact e

/-- A property of open intervals which holds near each point and can be glued holds for each open interval. -/
theorem chain {S : Set ℝ → Prop} (mono : ∀ J J' : Set ℝ, J' ⊆ J → S J → S J')
    (glue : ∀ a b c d : ℝ, S (Ioo a b) → S (Ioo c d) → S (Ioo a b ∪ Ioo c d))
    (loc : ∀ x : ℝ, ∃ ε : ℝ, 0 < ε ∧ S (Ioo (x - ε) (x + ε))) (c d : ℝ) : S (Ioo c d) := by
  have key : ∃ a b : ℝ, c ∈ Ioo a b ∧ d ∈ Ioo a b ∧ S (Ioo a b) := by
    have hu : IsPreconnected (univ : Set ℝ) := isPreconnected_univ
    refine hu.induction₂ (fun u v : ℝ => ∃ a b : ℝ, u ∈ Ioo a b ∧ v ∈ Ioo a b ∧ S (Ioo a b))
      ?_ ?_ ?_ (mem_univ c) (mem_univ d)
    · intro x _
      obtain ⟨ε, hε, h⟩ := loc x
      have l1 : x - ε < x := by linarith
      have l2 : x < x + ε := by linarith
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds l1 l2)] with y hy
      exact ⟨x - ε, x + ε, ⟨l1, l2⟩, hy, h⟩
    · rintro u v z _ _ _ ⟨a, b, hu, hv, h⟩ ⟨a', b', hv', hz, h'⟩
      have v1 : a < v := hv.1
      have v2 : v < b := hv.2
      have v3 : a' < v := hv'.1
      have v4 : v < b' := hv'.2
      have hsub : Ioo (min a a') (max b b') ⊆ Ioo a b ∪ Ioo a' b' := by
        rintro y ⟨y1, y2⟩
        by_cases hy : y ∈ Ioo a b
        · exact Or.inl hy
        · refine Or.inr ?_
          rcases lt_or_ge a y with ha | ha
          · have hb : b ≤ y := not_lt.1 fun hb => hy ⟨ha, hb⟩
            refine ⟨by linarith, ?_⟩
            rcases lt_max_iff.1 y2 with k | k
            · linarith
            · exact k
          · refine ⟨?_, by linarith⟩
            rcases min_lt_iff.1 y1 with k | k
            · linarith
            · exact k
      refine ⟨min a a', max b b', ⟨?_, ?_⟩, ⟨?_, ?_⟩, mono _ _ hsub (glue a b a' b' h h')⟩
      · exact lt_of_le_of_lt (min_le_left _ _) hu.1
      · exact lt_of_lt_of_le hu.2 (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_right _ _) hz.1
      · exact lt_of_lt_of_le hz.2 (le_max_right _ _)
    · rintro u v _ _ ⟨a, b, h1, h2, h⟩
      exact ⟨a, b, h2, h1, h⟩
  obtain ⟨a, b, hc, hd, h⟩ := key
  exact mono _ _ (Ioo_subset_Ioo hc.1.le hd.2.le) h

theorem patch_lift {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) (hc : IsCompact Q) {w : ℝ × ℝ → ℂ} (hw : ContinuousOn w Q)
    (hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0})
    (hlift : ∀ p ∈ Q, ∃ V, V ⊆ Q ∧ V ∈ 𝓝[Q] p ∧ ∃ f : ℝ × ℝ → ℝ, ContinuousOn f {q | q ∈ V ∧ w q ≠ 0} ∧
      ∀ q ∈ V, w q ≠ 0 → w q = ‖w q‖ * Complex.exp (f q * Complex.I)) :
    IsPreconnected {q | q ∈ Q ∧ w q ≠ 0} ∧ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F {q | q ∈ Q ∧ w q ≠ 0} ∧
      ∀ q ∈ Q, w q ≠ 0 → w q = ‖w q‖ * Complex.exp (F q * Complex.I) := by
  -- the continuity of `w` is not needed: it only silences the linter
  have _ := hw
  -- a lift on a small open square about each point of the plane
  have hbox : ∀ x y : ℝ, ∃ ε : ℝ, 0 < ε ∧ Good Q w (Ioo (x - ε) (x + ε) ×ˢ Ioo (y - ε) (y + ε)) := by
    intro x y
    have hu : ∃ u : Set (ℝ × ℝ), IsOpen u ∧ ((x, y) : ℝ × ℝ) ∈ u ∧ Good Q w u := by
      by_cases hp : ((x, y) : ℝ × ℝ) ∈ Q
      · obtain ⟨V, -, hVn, f, hfc, hfe⟩ := hlift (x, y) hp
        obtain ⟨u, huo, hpu, hsub⟩ := mem_nhdsWithin.1 hVn
        refine ⟨u, huo, hpu, f, fun q hq hqQ hwq => ⟨?_, hfe q (hsub ⟨hq, hqQ⟩) hwq⟩⟩
        have hqm : q ∈ {q | q ∈ V ∧ w q ≠ 0} := ⟨hsub ⟨hq, hqQ⟩, hwq⟩
        refine (hfc q hqm).mono_of_mem_nhdsWithin ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (huo.mem_nhds hq), self_mem_nhdsWithin] with z hz hz'
        exact ⟨hsub ⟨hz, hz'.1⟩, hz'.2⟩
      · exact ⟨Qᶜ, hc.isClosed.isOpen_compl, hp, fun _ => 0, fun q hq hqQ => absurd hqQ hq⟩
    obtain ⟨u, huo, hpu, hG⟩ := hu
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 huo (x, y) hpu
    refine ⟨ε, hε, hG.mono fun q hq _ => hb ?_⟩
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist q.1 x < ε
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · show dist q.2 y < ε
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q ∈ Q, ‖q.1‖ ≤ M := hc.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ q ∈ Q, ‖q.2‖ ≤ N := hc.exists_bound_of_continuousOn continuous_snd.continuousOn
  -- a lift on a thin strip about each vertical line
  have hstrip : ∀ x : ℝ, ∃ ε : ℝ, 0 < ε ∧ Good Q w (Ioo (x - ε) (x + ε) ×ˢ (univ : Set ℝ)) := by
    intro x
    have h : ∃ ε : ℝ, 0 < ε ∧ Good Q w (Ioo (x - ε) (x + ε) ×ˢ Ioo (-(N + 1)) (N + 1)) := by
      refine chain (S := fun J : Set ℝ => ∃ ε : ℝ, 0 < ε ∧ Good Q w (Ioo (x - ε) (x + ε) ×ˢ J)) ?_ ?_ ?_ _ _
      · rintro J J' hJ ⟨ε, hε, h⟩
        exact ⟨ε, hε, Good.mono h fun q hq _ => ⟨hq.1, hJ hq.2⟩⟩
      · rintro a b c d ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
        have m1 : min ε ε' ≤ ε := min_le_left _ _
        have m2 : min ε ε' ≤ ε' := min_le_right _ _
        have g1 : Good Q w (Ioo (x - min ε ε') (x + min ε ε') ×ˢ Ioo a b) := by
          refine Good.mono h fun q hq _ => ?_
          obtain ⟨⟨q1, q2⟩, q3⟩ := hq
          exact ⟨⟨by linarith, by linarith⟩, q3⟩
        have g2 : Good Q w (Ioo (x - min ε ε') (x + min ε ε') ×ˢ Ioo c d) := by
          refine Good.mono h' fun q hq _ => ?_
          obtain ⟨⟨q1, q2⟩, q3⟩ := hq
          exact ⟨⟨by linarith, by linarith⟩, q3⟩
        have hcv : Convex ℝ (Q ∩ ((Ioo (x - min ε ε') (x + min ε ε') ×ˢ Ioo a b) ∩
            (Ioo (x - min ε ε') (x + min ε ε') ×ˢ Ioo c d))) :=
          hQ.inter (((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ((convex_Ioo _ _).prod (convex_Ioo _ _)))
        have g3 := Good.glue hloc (isOpen_Ioo.prod isOpen_Ioo) (isOpen_Ioo.prod isOpen_Ioo) hcv g1 g2
        refine ⟨min ε ε', lt_min hε hε', Good.mono g3 fun q hq _ => ?_⟩
        rcases hq.2 with k | k
        · exact Or.inl ⟨hq.1, k⟩
        · exact Or.inr ⟨hq.1, k⟩
      · intro y
        obtain ⟨ε, hε, h⟩ := hbox x y
        exact ⟨ε, hε, ε, hε, h⟩
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, Good.mono h fun q hq hqQ => ⟨hq.1, ?_⟩⟩
    have k : |q.2| ≤ N := hN q hqQ
    rw [abs_le] at k
    obtain ⟨k1, k2⟩ := k
    exact ⟨by linarith, by linarith⟩
  -- a lift on the whole set
  have hall : Good Q w (univ : Set (ℝ × ℝ)) := by
    have h : Good Q w (Ioo (-(M + 1)) (M + 1) ×ˢ (univ : Set ℝ)) := by
      refine chain (S := fun J : Set ℝ => Good Q w (J ×ˢ (univ : Set ℝ))) ?_ ?_ hstrip _ _
      · intro J J' hJ h
        exact Good.mono h fun q hq _ => ⟨hJ hq.1, mem_univ _⟩
      · intro a b c d h h'
        have hcv : Convex ℝ (Q ∩ ((Ioo a b ×ˢ (univ : Set ℝ)) ∩ (Ioo c d ×ˢ (univ : Set ℝ)))) :=
          hQ.inter (((convex_Ioo _ _).prod convex_univ).inter ((convex_Ioo _ _).prod convex_univ))
        have g3 := Good.glue hloc (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioo.prod isOpen_univ) hcv h h'
        refine Good.mono g3 fun q hq _ => ?_
        rcases hq.1 with k | k
        · exact Or.inl ⟨k, mem_univ _⟩
        · exact Or.inr ⟨k, mem_univ _⟩
    refine Good.mono h fun q _ hqQ => ⟨?_, mem_univ _⟩
    have k : |q.1| ≤ M := hM q hqQ
    rw [abs_le] at k
    obtain ⟨k1, k2⟩ := k
    exact ⟨by linarith, by linarith⟩
  constructor
  · have hQu : Convex ℝ (Q ∩ (univ : Set (ℝ × ℝ))) := by
      rw [inter_univ]
      exact hQ
    have h : IsPreconnected {q | q ∈ (univ : Set (ℝ × ℝ)) ∧ q ∈ Q ∧ w q ≠ 0} := precon hloc isOpen_univ hQu
    have e : {q | q ∈ (univ : Set (ℝ × ℝ)) ∧ q ∈ Q ∧ w q ≠ 0} = {q | q ∈ Q ∧ w q ≠ 0} :=
      Set.ext fun q => ⟨fun k => k.2, fun k => ⟨mem_univ q, k⟩⟩
    rw [e] at h
    exact h
  · obtain ⟨F, hF⟩ := hall
    exact ⟨F, fun q hq => (hF q (mem_univ q) hq.1 hq.2).1, fun q hq hwq => (hF q (mem_univ q) hq hwq).2⟩

end PatchLift
