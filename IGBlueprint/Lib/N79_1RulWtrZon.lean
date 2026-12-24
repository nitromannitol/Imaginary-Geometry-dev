import IGBlueprint.Lib.N79_1RulPasCel
import IGBlueprint.Lib.N79_1RulHldLst

/-!
# Step 1b of 79.1, `TrackStep`: the regions between two walls and the paths which reach a contact

`zone`: a component of the gap has a first contact, and either a last one (then it is a `Room`) or none (`Tail`). `Reach`: each path between the walls to
the given point has met the contact `F s`. `from_wall`: a path which met `F s` before and will still come to such a point is on the walls only after `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas

variable {F K : ℝ → ℂ} {M ρ σ s s' : ℝ}

/-- The last region of the gap, which begins at the contact `F x` and goes to the right end. -/
def Tail (F K : ℝ → ℂ) (x : ℝ) (V : Set ℂ) : Prop :=
  ∃ a c, Cell F K a 1 c 1 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ lt a = x ∧ V = pk ⁻¹' jordanIn (loop F K a 1 c 1)

/-- A contact order in one lemma. -/
theorem line_le (hF : ProperLine F) (hK : ProperLine K) (hb : Below F K) {s t u v : ℝ} (h1 : F s = K u) (h2 : F t = K v) : s ≤ t ↔ u ≤ v := by
  constructor
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact (hK.inj (h1.symm.trans h2)).le
    · exact (N79_1RulHld.line_lt hF hK hb h1 h2 h).le
  · intro h
    by_contra h3
    exact absurd h (not_le.2 (N79_1RulHld.line_lt hF hK hb h2 h1 (not_le.1 h3)))

theorem arc_time {k : ℝ → ℂ} {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ≤ 1) {z : ℂ} (h : pk z ∈ lineArc k '' Icc a b) :
    ∃ t, lt a ≤ t ∧ (b ∈ Ioo (0 : ℝ) 1 → t ≤ lt b) ∧ k t = z := by
  obtain ⟨t, ht, he⟩ := h
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ⟨ha.1.le.trans ht.1, ht.2.trans hb⟩ (he ▸ pk_mem z)
  rw [lineArc_mid ht1] at he
  exact ⟨lt t, lt_strictMono.monotoneOn ha ht1 ht.1, fun hb => lt_strictMono.monotoneOn ht1 hb ht.2, pk_injective he⟩

theorem tail_eq (hK : ProperLine K) {x : ℝ} {V V' : Set ℂ} (h : Tail F K x V) (h' : Tail F K x V') : V = V' := by
  obtain ⟨a, c, C, ha, e1, rfl⟩ := h
  obtain ⟨a', c', C', ha', e1', rfl⟩ := h'
  obtain rfl := lt_strictMono.injOn ha ha' (e1.trans e1'.symm)
  obtain rfl := lineArc_injOn hK C.t0I C'.t0I (C.opening.symm.trans C'.opening)
  rfl

variable (T : Two F K M ρ σ)
include T

/-- **A component of the gap, its contacts and its times.** -/
theorem zone {z : ℂ} (hz : z ∈ Gap F K) : ∃ x c, F x = K c ∧
    (∀ t, F t ∈ closure (connectedComponentIn (Gap F K) z) → x ≤ t) ∧ (∀ t, K t ∈ closure (connectedComponentIn (Gap F K) z) → c ≤ t) ∧
    ((∃ x' c', F x' = K c' ∧ x < x' ∧ (∀ y ∈ Ioo x x', F y ∉ range K) ∧ (∀ t, F t ∈ closure (connectedComponentIn (Gap F K) z) → t ≤ x') ∧
        (∀ t, K t ∈ closure (connectedComponentIn (Gap F K) z) → t ≤ c') ∧ Room F K x x' (connectedComponentIn (Gap F K) z)) ∨
      ((∀ y, x < y → F y ∉ range K) ∧ Tail F K x (connectedComponentIn (Gap F K) z))) := by
  have hF := T.pF
  have hK := T.pK
  have hb := T.below
  obtain ⟨a, b, c, d, C, hz', -⟩ := exists_cell hF hK hb hz
  rw [C.comp_eq hF hK hb hz']
  obtain ⟨ha, -⟩ := T.cell_start C
  obtain ⟨hc, hac⟩ := T.cell_c C
  have hJ := C.jordan hF hK
  have h2 : closure (pk ⁻¹' jordanIn (loop F K a b c d)) ⊆ pk ⁻¹' (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
    have h3 : IsClosed (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact isClosed_closure
    exact closure_minimal (fun w hw => Or.inl hw) (h3.preimage continuous_pk)
  have onF : ∀ t, F t ∈ closure (pk ⁻¹' jordanIn (loop F K a b c d)) → pk (F t) ∈ loop F K a b c d := fun t ht =>
    (h2 ht).resolve_left fun h => (range_notMem_sides hF t).1 (pk_image_iff.1 (C.inside_gap hF hK hb h)).1
  have onK : ∀ t, K t ∈ closure (pk ⁻¹' jordanIn (loop F K a b c d)) → pk (K t) ∈ loop F K a b c d := fun t ht =>
    (h2 ht).resolve_left fun h => (range_notMem_sides hK t).2 (pk_image_iff.1 (C.inside_gap hF hK hb h)).2
  refine ⟨lt a, lt c, hac, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rcases onF t ht with h | h
    · obtain ⟨r, h3, -, h4⟩ := arc_time ha C.s1 h
      rwa [← hF.inj h4]
    · obtain ⟨r, h3, -, h4⟩ := arc_time hc C.t1 h
      exact (line_le hF hK hb hac h4.symm).2 h3
  · rcases onK t ht with h | h
    · obtain ⟨r, h3, -, h4⟩ := arc_time ha C.s1 h
      exact (line_le hF hK hb hac h4).1 h3
    · obtain ⟨r, h3, -, h4⟩ := arc_time hc C.t1 h
      rwa [← hK.inj h4]
  by_cases hb1 : b ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hd, hbd⟩ := Two.cell_d C hb1
    refine Or.inl ⟨lt b, lt d, hbd, lt_strictMono ha hb1 C.slt, fun y hy => Two.cell_free C ha hy.1 fun _ => hy.2, fun t ht => ?_, fun t ht => ?_,
      a, b, c, d, C, ha, hb1, rfl, rfl, rfl⟩
    · rcases onF t ht with h | h
      · obtain ⟨r, -, h3, h4⟩ := arc_time ha C.s1 h
        rw [← hF.inj h4]; exact h3 hb1
      · obtain ⟨r, -, h3, h4⟩ := arc_time hc C.t1 h
        exact (line_le hF hK hb h4.symm hbd).2 (h3 hd)
    · rcases onK t ht with h | h
      · obtain ⟨r, -, h3, h4⟩ := arc_time ha C.s1 h
        exact (line_le hF hK hb h4 hbd).1 (h3 hb1)
      · obtain ⟨r, -, h3, h4⟩ := arc_time hc C.t1 h
        rw [← hK.inj h4]; exact h3 hd
  · have hb2 : b = 1 := le_antisymm C.s1 (not_lt.1 fun h => hb1 ⟨C.s0.trans_lt C.slt, h⟩)
    subst hb2
    have hd : d = 1 := lineArc_injOn hK C.t1I ⟨zero_le_one, le_rfl⟩ (by rw [← C.closing, lineArc_one, lineArc_one])
    subst hd
    exact Or.inr ⟨fun y hy => Two.cell_free C ha hy fun h => absurd h hb1, a, c, C, ha, rfl, rfl⟩

omit T in
/-- Each path between the walls from the common beginning to the point `p` meets `F s`. -/
def Reach (F K : ℝ → ℂ) (s : ℝ) (p : ℂ) : Prop := ∀ (Q : ℝ → ℂ) (v : ℝ), 0 ≤ v → ContinuousOn Q (Icc 0 v) → Q 0 = F 0 →
  (∀ t ∈ Icc 0 v, Q t ∈ Mid F K) → Q v = p → ∃ x ∈ Icc 0 v, Q x = F s

theorem reach_first (hs : 0 ≤ s) (hsK : F s ∈ range K) {r : ℝ} (h : s ≤ r) : Reach F K s (F r) := fun _ _ hv hc h0 hin e =>
  pass_line T.pF T.pK T.below hv hc h0 hin hs h hsK e

theorem reach_second (hs : 0 ≤ s) {w r : ℝ} (hw : F s = K w) (h : w ≤ r) : Reach F K s (K r) := fun Q v hv hc h0 hin e => by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨v, ⟨hv, le_rfl⟩, e.trans hw.symm⟩
  obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt r
  refine pass_core T.pF T.pK T.below hv hc h0 hin (pathConnected_arc T.pK ho.1.le ho.2.le le_rfl) ⟨1, ⟨ho.2.le, le_rfl⟩, lineArc_one⟩
    ⟨o, ⟨le_rfl, ho.2.le⟩, by rw [lineArc_mid ho, ho', e]⟩ ?_ hs ⟨w, hw.symm⟩ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact lineArc_adm (fun t => ⟨T.below.up T.pK t, (range_notMem_sides T.pK t).1⟩) ⟨ho.1.le.trans ht.1, ht.2⟩
  · intro h'
    obtain ⟨u, hu, he⟩ := mem_final ho h'
    rw [T.pK.inj (he.trans hw), ho'] at hu
    exact absurd h (not_lt.2 hu)

theorem reach_far (hs : 0 ≤ s) (hsK : F s ∈ range K) {p : ℂ} (h : ρ < p.re) : Reach F K s p := fun Q v hv hc h0 hin e =>
  pass_far T.pF T.pK T.below hv hc h0 hin T.neg (fun t ht => by rw [← T.same t ht.le]; exact T.neg t ht) T.ρ0 T.cap (by rw [e]; exact h) hs hsK

omit T in
/-- **On a wall after the contact.** The path `P` is at `F s` at time `u`, at time `t > u` at the point `G r` of a wall `G`, and later at a point which can
only be reached through `F s`. So `F s` is on the wall `G` not after time `r`. -/
theorem from_wall {P G : ℝ → ℂ} {u t y r : ℝ} (hP : ContinuousOn P (Icc 0 1)) (hi : InjOn P (Icc 0 1)) (hin : ∀ t ∈ Icc (0:ℝ) 1, P t ∈ Mid F K)
    (hu : 0 ≤ u) (hut : u < t) (hty : t ≤ y) (hy : y ≤ 1) (e : P u = F s) (hR : Reach F K s (P y)) (hG : Continuous G) (hG0 : G 0 = F 0)
    (hGm : ∀ t, G t ∈ Mid F K) (hr : 0 ≤ r) (hP' : P t = G r) : ∃ x ∈ Icc 0 r, G x = F s := by
  have ht0 : 0 ≤ t := hu.trans hut.le
  have hmaps : MapsTo (fun x => t + (x - r)) (Icc r (r + (y - t))) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x, hx, hx'⟩ := hR (fun x => if x ≤ r then G x else P (t + (x - r))) (r + (y - t)) (by linarith) (by
      refine ContinuousOn.if' (fun a ha => ?_) (fun a ha => ?_) hG.continuousOn ?_
      · have h1 : a = r := by
          have := ha.2; rw [show {a | a ≤ r} = Iic r from rfl, frontier_Iic] at this; exact this
        subst h1
        simp only [le_refl, ite_true]
        exact hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have h1 : a = r := by
          have := ha.2; rw [show {a | a ≤ r} = Iic r from rfl, frontier_Iic] at this; exact this
        subst h1
        simp only [le_refl, ite_true]
        rw [← hP']
        have h2 : ContinuousWithinAt (fun x => P (t + (x - a))) (Icc a (a + (y - t))) a :=
          (hP.comp (by fun_prop) hmaps) a ⟨le_rfl, by linarith⟩
        have h3 := h2.tendsto
        simp only [sub_self, add_zero] at h3
        refine h3.mono_left (nhdsWithin_mono _ fun b hb => ⟨(not_le.1 hb.2).le, hb.1.2⟩)
      · exact (hP.comp (by fun_prop) hmaps).mono fun b hb => ⟨(not_le.1 hb.2).le, hb.1.2⟩)
    (by simp only [hr, ite_true, hG0]) (fun x hx => by
      by_cases h : x ≤ r
      · simp only [h, ite_true]; exact hGm x
      · simp only [h, ite_false]; exact hin _ (hmaps ⟨(not_le.1 h).le, hx.2⟩))
    (by
      rcases hty.eq_or_lt with rfl | h
      · simp only [sub_self, add_zero, le_refl, ite_true, hP']
      · rw [ite_eq_right (by linarith)]; congr 1; ring)
  by_cases h : x ≤ r
  · simp only [h, ite_true] at hx'
    exact ⟨x, ⟨hx.1, h⟩, hx'⟩
  · simp only [h, ite_false] at hx'
    have h1 := hmaps ⟨(not_le.1 h).le, hx.2⟩
    have h2 := hi h1 ⟨hu, hut.le.trans (hty.trans hy)⟩ (hx'.trans e.symm)
    linarith [not_le.1 h]

end IGBlueprint.Lib.N79_1RulWtr
