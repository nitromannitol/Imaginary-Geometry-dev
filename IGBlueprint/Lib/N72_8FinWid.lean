import IGBlueprint.Lib.N72_8FinAll
import IGBlueprint.Lib.N72_8FinKnw

/-!
# Node 72.8: the banks follow clear walks, for `avoid K ≤ c`

`picAll`: chords are seen along the path at a dense set of times before the full fusion, for each good profile with `-2 < c` (`N72_5Fin.pic_ae` without its condition on `c`).
`bandAll`: so there are bands whose sides are clear walks. `wide_clear`: from the critical weight on there is no full fusion, the banks have the tails of late bands, and so
each bank is a clear walk between any two of its inner points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_3Fin (LiftAt)
open IGBlueprint.Lib.N72_6Fin (Clear)

section Pics

open IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N72_5Fin

/-- **Chords are seen at a dense set of times before the full fusion.** (ADAPTED COPY of `N72_5Fin.pic_ae`.) -/
theorem picAll (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) {S : N72_5Fin.WalkTests} (hS : N72_5Fin.Full (dual p.K) S) :
    ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ s t : ℝ≥0, s < t → (∀ q < t, ¬x.1.allFused (N72_2Fin.markedWord p) q) →
      ∃ v ∈ Ioo s t, ∃ e l M c n a b g d σ, Pic p S x v e l M c n a b g d σ := by
  have hK : 4 < p.K := hp.1
  obtain ⟨S₀, hS₀, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set S' : Set ℝ := S₀ \ range (N72_2Fin.markedWord p).gap with hS'
  have hSc : S'.Countable := hS₀.mono sdiff_subset
  have hSD : Dense S' := hSd.sdiff_finite (finite_range _)
  have hSm : ∀ e ∈ S', e ∈ Ioo 0 (2 * Real.pi) → ¬N72_2Fin.circleMark p e := fun e he hI hm => he.2 ((gap_iff hI).2 hm)
  have := hSc.to_subtype
  have := hQ.to_subtype
  let ι := S' × List Q × ℚ × ℚ × ℕ
  let L : ι → List ℂ := fun i => i.2.1.map Subtype.val
  have hae : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ i : ι, ∀ h : Frm p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2,
      (∃ a b, (Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a ∧ (∀ y : ℝ, |y| < 1 → a y = 0) ∧ Lift (ball 0 1) sE b ∧ (∀ y : ℝ, |y| < 1 → b y = 0)) ∧
        Pre p S i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2 a b h x) ∧
      N72_2Fin.Fo.Reg (op p i.1 (L i) i.2.2.1 i.2.2.2.1) x.1 ∧ ∀ t ≤ (op p i.1 (L i) i.2.2.1 i.2.2.2.1).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 h.tie.geo).path p.K x.2).part 0 τ).map (chS (op p i.1 (L i) i.2.2.1 i.2.2.2.1)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun h => ?_
    obtain ⟨a, a1, a2⟩ := h.sym.exists_lift
    obtain ⟨b, b1, b2⟩ := sym_sE.exists_lift
    have h1 := one_lt_rn i.2.2.2.2
    have a1' : Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a := ⟨a1.1.mono (ball_subset_ball h1.le), fun z hz => a1.2 z (ball_subset_ball h1.le hz)⟩
    filter_upwards [pre_ae h42 hK hS h a1' (fun y hy => a2 y (hy.trans h1)) b1 b2, (tie_follow hp hc h.tie).2] with x h2 h3
    exact ⟨⟨a, b, ⟨a1', fun y hy => a2 y (hy.trans h1), b1, b2⟩, h2⟩, h3⟩
  filter_upwards [hae, fine_ae hp hc, N72_2Fin.spanStep p hp hc] with x hx hW hsp s t hst hnf
  obtain ⟨hr, hA, hW0⟩ := hW
  have h0 : x.1.tip 0 = 1 := by
    have := N63_3Fin.tip_start (v := 1) hA (by rw [N72_3Fin.arg_1]; exact hW0)
    rwa [N72_3Fin.arg_1, N72_3Fin.cis_0] at this
  have ht' : s < (s + t) / 2 ∧ (s + t) / 2 < t := ⟨by rw [lt_div_iff₀ two_pos]; linarith, by rw [div_lt_iff₀ two_pos]; linarith⟩
  set t' := (s + t) / 2 with ht'd
  have hu := hsp t' fun q hq hf => hnf q (hq.trans_lt ht'.2) hf
  obtain ⟨e, heS, l, M, c, n, he, hl, hPw, hV, hne, hin, hwin⟩ := exists_slit hr h0 hu hSD hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  have hF : Frm p e (l'.map Subtype.val) M c n := ⟨hp, hc, he, hSm _ heS he, hPw, hwin⟩
  obtain ⟨⟨a, b, ⟨a1, a2, b1, b2⟩, hP⟩, hReg, hτ⟩ := hx (⟨e, heS⟩, l', M, c, n) hF
  have htt : t' ≤ (op p e (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec hF.tie.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  obtain ⟨τ, hτ1, hτ2⟩ := hτ t' htt
  obtain ⟨v, hv, g, d, σ, h9⟩ := pic_of hr ht'.1 hF a1 a2 b1 b2 hP hne hin hτ1 hτ2
  exact ⟨v, ⟨hv.1, hv.2.trans ht'.2⟩, _, _, _, _, _, _, _, _, _, _, h9⟩

end Pics

/-- `B` is a clear walk of the angle of the side `s` between any two points beyond the parameter `c`. -/
def Follows (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (B : Curve) (c : ℝ) : Prop :=
  ∀ l ∈ Ioo c 1, ∀ r ∈ Ioo l 1, Clear p S x (s.θ+π) B l r

/-- **Bands whose sides are clear walks**, at a dense set of times before the full fusion. -/
theorem bandAll (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) {S : WalkTests} (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, ∀ s t : ℝ≥0, s < t → (∀ q < t, ¬x.1.allFused (N72_2Fin.markedWord p) q) →
      ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt x.1 v X ∧ W.encloses X ∧ ∀ i, Follows p S x i (W i) 0 := by
  filter_upwards [picAll h42 hp hc hS] with x hx s t hst hn
  obtain ⟨v, hv, e, l, M, c, n, a, b, g, d, σ, h⟩ := hx s t hst hn
  exact ⟨v, hv, _, _, h.liftAt, h.enc, fun i l hl r hr => clear_all h i hl hr⟩

/-- The banks of a shape are banks of the lift of the path. -/
theorem is_of_shape {p : ConeProfile} {x : DiskPair} {Z : BankPair} (hf : Whole x.1 ∧ N23_1Fin.AllGen x.1.W ∧ x.1.W 0 = 0) (h : shape p x Z) : Is Z (liftC x.1) := by
  have hb := Bd.of_shape h
  rw [lift_eq hf]; exact ⟨hb.ord, hb.sub, hb.disk⟩

/-- The banks as chords. -/
theorem bank_half {p : ConeProfile} {x : DiskPair} {Z : BankPair} (h : shape p x Z) (s : Side) : (Z s).Simple ∧ halfChord (Z s) := by
  have hb := Bd.of_shape h
  have h1 := hb.ord.1 s
  exact ⟨h1.1, h1.2.1.trans hb.fin, h1.2.2.trans hb.start, fun y hy => hb.sub (Or.inr (N57_2Fin.rim_of hy))⟩

/-- **From the critical weight on each bank is a clear walk between any two of its inner points.** -/
theorem wide_clear (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : p.good) (hc : avoid p.K ≤ p.c) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x))
    (hnf : ∀ᵐ x ∂markedLaw p, ∀ t, ¬x.1.allFused (N72_2Fin.markedWord p) t) {S : WalkTests} (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, ∀ s, Follows p S x s (banks p x s) 0 := by
  have hc' := N72_0Fin.Bas.avoid_low hp hc
  filter_upwards [bandAll h42 hp hc' hS, hnf, hs, fine_ae hp hc'] with x h1 h2 h3 hf s l hl r hr
  have hU : N72_0Fin.Ban.Up x.1 := fun a b hab => by
    obtain ⟨v, hv, X, W, a1, a2, -⟩ := h1 a b hab fun q _ => h2 q
    exact ⟨v, hv, X, W, a1, a2⟩
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hf.1 hf.2.1
  have hb : l / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hl.1, hl.2]⟩
  obtain ⟨t, -, ht⟩ := N72_0Fin.Lat.late_lift hf.1 hf.2.1 hf.2.2 hU k (is_of_shape hf h3) hb 0
  obtain ⟨v, hv, X, W, a1, a2, a3⟩ := h1 t (t + 1) (lt_add_one t) fun q _ => h2 q
  obtain ⟨a, ha, e⟩ := (ht v hv.1.le X W a1 a2).1 s
  obtain ⟨b1, b2⟩ := bank_half h3 s
  obtain ⟨β, hβ, -⟩ := N72_5Fin.chord_sec b1 b2
  exact tail_all b1 (a2.1.1 s).1 ⟨β, hβ⟩ b2.2.1 ((a2.1.1 s).2.2.trans a1.start) ⟨hb.1.le, hb.2⟩ ha e.symm ⟨by linarith [hl.1], hl.2⟩ hr (a3 s)

end IGBlueprint.Lib.N72_8Fin
