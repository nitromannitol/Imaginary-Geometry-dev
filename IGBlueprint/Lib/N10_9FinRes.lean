import IGBlueprint.Lib.N10_9FinWin
import IGBlueprint.Lib.N10_7FinRay

/-!
# Node 10.9: patterns after a cut, jointly with the past

`Oc T T' O a`: the pattern `O` occurs between the times `T` and `T'` of the stage `a`. `restart_pat`: an event
read off the cut and patterns after the cut. `Wcl`: the class of words, closed under cuts. `bank_sub`,
`bank_sup`: the banks of the chart after a cut whose past is low.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin (Full Wc tr ae_full restart_int hit_spec high_mono low_mono high_not_low)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases rim_real rim_sub)

local notation "I" => unitInterval

/-! ### Patterns between two times -/

/-- The pattern `O` between two times. -/
def Oc (T T' : ℝ≥0∞) (O : Set Tr) (a : Stage) : Prop := ∃ s u t : ℝ≥0, T < s ∧ s ≤ u ∧ u ≤ t ∧
  (t : ℝ≥0∞) < T' ∧ (pt (a.η s), pt (a.η u), pt (a.η t)) ∈ O

theorem measurableSet_oc {T T' : Stage → ℝ≥0∞} (hT : Measurable T) (hT' : Measurable T') {O : Set Tr}
    (hO : IsOpen O) : MeasurableSet {a : Stage | a ∈ Gd ∧ Oc (T a) (T' a) O a} := measurableSet_occ hT hT' hO

/-- Stages that agree before `T'` have the same patterns there. -/
theorem oc_congr {T T' : ℝ≥0∞} {O : Set Tr} {a a' : Stage} (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T' → a.η s = a'.η s)
    (ho : Oc T T' O a) : Oc T T' O a' := by
  obtain ⟨s, u, t, h1, h2, h3, h4, h5⟩ := ho
  have e2 : (u : ℝ≥0∞) < T' := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h3) h4
  have e1 : (s : ℝ≥0∞) < T' := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) e2
  exact ⟨s, u, t, h1, h2, h3, h4, by rw [← h s e1, ← h u e2, ← h t h4]; exact h5⟩

variable {k : ℝ} {w : Word}

/-- **Patterns after a cut, jointly with an event read off the cut.** -/
theorem restart_pat (hk : ordinary k) (hw : w.legal) {γ : ℝ → Sph} {b : Side → ℝ} (hγ : Wc γ b)
    {O NC : Set Tr} (hO : IsOpen O) (hNC : IsOpen NC) {E : Set Stage} (hE : MeasurableSet E) {Q : Curve → Prop}
    (hEQ : ∀ᵐ a ∂stageLaw k w, a ∈ ES (closedHit (tr γ)) → (a ∈ E ↔ Q (cutM (closedHit (tr γ)) a))) {e : ℝ≥0∞}
    (he : ∀ᵐ a ∂stageLaw k w, a ∈ ES (closedHit (tr γ)) → a ∈ E →
      chordal k (a.reword w (Tm (closedHit (tr γ)) a)) {c | c.trace ⊆ closure half ∧
        Occ (a.zipChart (Tm (closedHit (tr γ)) a) ∘ c.rep) O ∧
        ¬ Occ (a.zipChart (Tm (closedHit (tr γ)) a) ∘ c.rep) NC} ≤ e) :
    stageLaw k w {a | a ∈ ES (closedHit (tr γ)) ∧ a ∈ E ∧ Oc (Tm (closedHit (tr γ)) a) ⊤ O a ∧
      ¬ Oc (Tm (closedHit (tr γ)) a) ⊤ NC a} ≤ e * stageLaw k w (ES (closedHit (tr γ)) ∩ E) := by
  have hS := closedHit_valid hγ.closed
  set S := closedHit (tr γ) with hSd
  have hpos : ∀ a ∈ ES S, 0 < Tm S a := fun a ha => (hit_spec hγ.closed hγ.ne_zero ha).1
  have hTm : Measurable fun a => ((Tm S a : ℝ≥0) : ℝ≥0∞) := (measurable_Tm hS).coe_nnreal_ennreal
  have hm : ∀ {O : Set Tr}, IsOpen O → MeasurableSet {a : Stage | a ∈ Gd ∧ Oc (Tm S a) ⊤ O a} :=
    fun hO => measurableSet_oc hTm measurable_const hO
  have hA : MeasurableSet (E ∩ ({a : Stage | a ∈ Gd ∧ Oc (Tm S a) ⊤ O a} \
      {a : Stage | a ∈ Gd ∧ Oc (Tm S a) ⊤ NC a})) := hE.inter ((hm hO).diff (hm hNC))
  -- patterns in the chart of the cut
  have key : ∀ (a : Stage), Full w a → a ∈ ES S → ∀ {O : Set Tr}, IsOpen O →
      (Oc (Tm S a) ⊤ O a ↔ Occ (a.zipChart (Tm S a) ∘ (rpathAt w (Tm S) a).rep) O) := fun a ha haE O hO => by
    have h1 := occ_rest ha (hpos a haE) hO
    rw [rpathAt_congr w (T := fun _ => Tm S a) (T' := Tm S) rfl] at h1
    rw [h1]
    refine exists_congr fun s => exists_congr fun u => exists_congr fun t => ?_
    rw [ENNReal.coe_lt_coe]
    simp [ENNReal.coe_lt_top]
  have hcz : ∀ (a : Stage), a ∈ ES S → ∀ c : Curve, c.trace ⊆ closure half → ∀ O : Set Tr,
      (Occ (cz (cutM S a) ∘ c.rep) O ↔ Occ (a.zipChart (Tm S a) ∘ c.rep) O) := fun a haE c hc O => by
    have h1 := ES_spec hS haE
    rw [show cutM S a = a.segment (Tm S a) by rw [cutM_eq haE.1, h1.2.2.1]]
    exact occ_congr (fun x => cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 (rep_mem hc x)) O
  have h := restart_int hk.1 hw.1 hS hpos hA
    (P := fun (x c : Curve) => Q x ∧ c.trace ⊆ closure half ∧ Occ (cz x ∘ c.rep) O ∧ ¬ Occ (cz x ∘ c.rep) NC)
    (e := E.indicator fun _ => e) ?_ ?_
  · refine (measure_mono fun a ha => ?_).trans (h.trans (le_of_eq ?_))
    · exact ⟨ha.1, ha.2.1, ⟨ha.1.1, ha.2.2.1⟩, fun hn => ha.2.2.2 hn.2⟩
    · rw [lintegral_indicator hE, Measure.restrict_restrict hE, setLIntegral_const, inter_comm]
  · filter_upwards [ae_full hk hw, hEQ] with a hF hQ haE
    have hP := N8_2Fin.Pre.of_facts hF.facts
    obtain ⟨d, hd⟩ := hP.exists_cuts (hpos a haE) (hF.lt _)
    have hc : (rpathAt w (Tm S) a).trace ⊆ closure half := by
      have e1 : rpathAt w (fun _ => Tm S a) a = d.path := by
        rw [rpathAt_eq_rpath w (Tm S a) (Gd.cont hF.gd)]; exact N8_2Fin.rpath_cuts hF.facts hd
      rw [← rpathAt_congr w (T := fun _ => Tm S a) (T' := Tm S) rfl, e1]
      exact hd.tail.1
    show (a ∈ E ∧ (a ∈ Gd ∧ _) ∧ ¬ (a ∈ Gd ∧ _)) ↔ _
    rw [hQ haE, key a hF haE hO, key a hF haE hNC, hcz a haE _ hc, hcz a haE _ hc]
    have := haE.1
    tauto
  · filter_upwards [he, hEQ] with a ha hQ haE
    by_cases hq : Q (cutM S a)
    · have haE' := (hQ haE).2 hq
      rw [indicator_of_mem haE']
      refine le_trans (measure_mono ?_) (ha haE haE')
      rintro c ⟨-, hc, h1, h2⟩
      exact ⟨hc, (hcz a haE c hc O).1 h1, fun h3 => h2 ((hcz a haE c hc NC).2 h3)⟩
    · rw [show {c : Curve | Q (cutM S a) ∧ c.trace ⊆ closure half ∧ Occ (cz (cutM S a) ∘ c.rep) O ∧
        ¬ Occ (cz (cutM S a) ∘ c.rep) NC} = ∅ from eq_empty_of_forall_notMem fun c hc => hq hc.1, measure_empty]
      exact zero_le

/-! ### The class of words -/

/-- One mark a side at most, and protected sides `P`. -/
def Wcl (k l r : ℝ) (P : Side → Prop) (w : Word) : Prop := w.single l r ∧ ∀ s, P s → w.protects k s

theorem Wcl.cut {l r : ℝ} {P : Side → Prop} (hk : ordinary k) (h : Wcl k l r P w) {W : ℝ → ℝ} {t : ℝ}
    (hD : Drv W t) : Wcl k l r P (N7_3Fin.pushed w W t) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨N8_2Fin.pushed_ordered hD h1, ?_, ?_⟩, fun s hs z hz => ?_⟩
  · rcases h2 with h | ⟨x, h⟩
    · exact Or.inl (by simp [N7_3Fin.pushed, h])
    · exact Or.inr ⟨N6_4Fin.posL W t x, by simp only [N7_3Fin.pushed, h, List.map_cons, List.map_nil]⟩
  · rcases h3 with h | ⟨x, h⟩
    · exact Or.inl (by simp [N7_3Fin.pushed, h])
    · exact Or.inr ⟨N6_4Fin.posR W t x, by simp only [N7_3Fin.pushed, h, List.map_cons, List.map_nil]⟩
  · rcases (N8_2Fin.pushed_cum hD h1 h1 (fun _ _ _ => rfl) s z).2 with h5 | ⟨p, -, -, h5⟩
    · rw [N8_2Fin.cum_pushed, show ((w.atSide s).map fun p => if |N7_3Fin.loc s W t p.1| ≤ z then p.2 else 0) =
        (w.atSide s).map fun _ => 0 from List.map_congr_left fun p hp => ite_eq_right (not_le.2 (h5 p hp))]
      simpa using N8_2Fin.avoid_nonpos hk
    · rw [h5]; exact h4 s hs _ (abs_nonneg _)

/-- **A protected ray is missed.** -/
theorem free_ray {l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hw : w.single l r) {s : Side}
    (hs : w.protects k s) : ∀ᵐ c ∂chordal k w, ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ c.trace := by
  obtain ⟨l', r', y, h1, h2, hy, h3, h4⟩ := N10_3Fin.exists_U hk.1 hw
  rw [h3]
  refine N10_3Fin.bank_free hk ?_ ?_ hy s ?_
  · rcases h1 with rfl | rfl; exacts [hl, by norm_num]
  · rcases h2 with rfl | rfl; exacts [hr, by norm_num]
  · have h5 : 0 ≤ s.select y.1 y.2 := by cases s; exacts [hy.1, hy.2]
    have h6 := hs _ h5
    rwa [h4 s _ h5, N10_3Fin.cum_side hy, ite_eq_left le_rfl] at h6

/-! ### The banks after a cut -/

theorem _root_.IGBlueprint.Lib.N10_8Fin.Full.good {a : Stage} (h : Full w a) : a ∈ GoodSt := ⟨h.facts.gen, h.life, Gd.cont h.gd, h.facts.zero⟩

/-- **The banks after a cut are old banks, above the past.** -/
theorem bank_sub {a : Stage} (hF : Full w a) {T : ℝ≥0} (hT : 0 < T) {Φ : SphereMap} {ℓ : ℝ}
    (hlow : ∀ s ≤ T, ¬ high ℓ (Φ (pt (a.η s)))) (s : Side) {q : Sph}
    (hq : q ∈ (Φ ∘ a.zipChart T) '' closure s.physicalRay) (hh : high ℓ q) : q ∈ Φ '' closure s.physicalRay := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [closure_ray] at hp ⊢
  rcases zip_rim hF.good hT s hp with h | h
  · obtain ⟨u, hu, e⟩ := (mem_seg hF.facts.gen).1 h
    exact absurd (show high ℓ (Φ (a.zipChart T p)) from hh) (e ▸ hlow u hu)
  · exact ⟨_, h, rfl⟩

/-- **A bank that is missed by the past stays a bank, above the past.** -/
theorem bank_sup {a : Stage} (hF : Full w a) {T : ℝ≥0} (hT : 0 < T) {Φ : SphereMap} {ℓ : ℝ}
    (hlow : ∀ s ≤ T, ¬ high ℓ (Φ (pt (a.η s)))) {s : Side} (hs : ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ a.path.trace)
    {q : Sph} (hq : q ∈ Φ '' closure s.physicalRay) (hh : high ℓ q) :
    q ∈ (Φ ∘ a.zipChart T) '' closure s.physicalRay := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hz := zip_ends hF.good hT
  rw [closure_ray] at hp ⊢
  rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
  · refine absurd hh ?_
    have := hlow 0 zero_le
    rwa [hF.facts.gen.1.1] at this
  · exact ⟨pole, Or.inr (Or.inl rfl), by show Φ (a.zipChart T pole) = _; rw [hz.2]⟩
  · have hx' : 0 < s.sign * x := hx
    have e : s.sign * (s.sign * x) = x := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    obtain ⟨p, hp, h⟩ := rim_zip hF.good hT s hx' fun y hy hn => by
      obtain ⟨u, -, e⟩ := (mem_seg hF.facts.gen).1 hn
      refine hs y (hx'.trans_le hy) ?_
      rw [← e]
      exact N4_5Q.mem_finiteTrace hF.facts.gen u
    rw [e] at h
    exact ⟨p, hp, by show Φ (a.zipChart T p) = _; rw [h]⟩

end IGBlueprint.Lib.N10_9Fin
