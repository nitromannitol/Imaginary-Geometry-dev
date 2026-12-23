import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 34.5, step `LiftStep`: the lift of a part of a curve through a map

`lift_part`: a part `[x, y]` of a curve `A` without intervals of constancy, which is the image of a curve `b` under a map `g` with countable
fibres, has a lift through `g` on the clock of `A`. Both curves are only known up to a change of time, and `b` may stand still.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

section Fib

attribute [local instance] CurveBorel.sphMetric

/-- A path in a countable set is constant. -/
theorem const_of_countable {K : Set Sph} (hK : IsPreconnected K) {F : Set Sph} (hF : F.Countable) (h : K ⊆ F) : K.Subsingleton :=
  hF.isTotallyDisconnected K h hK

end Fib

/-- **The lift through a map with countable fibres.** -/
theorem lift_raw {p r : RawCurve} {ρ : C(I, Sph)} {g : Sph → Sph} (hp : ∀ a b : I, a < b → ∃ x ∈ Icc a b, p x ≠ p a)
    (hr : ∀ t, r t = g (ρ t)) (hg : ∀ z, {x ∈ range ρ | g x = z}.Countable) (h : Curve.ofRaw r = Curve.ofRaw p) :
    ∃ β : C(I, Sph), β 0 = ρ 0 ∧ β 1 = ρ 1 ∧ (∀ t, β t ∈ range ρ) ∧ ∀ t, g (β t) = p t := by
  obtain ⟨E, -, -, hE0, hE1, hE⟩ := N30_1RawClock.exists_raw_clock hp
  have hm : matchCost r p = 0 := N24_5.matchCost_zero_of_eq h
  have hL : 0 < Curve.clock r 1 := by
    rcases (clock_nonneg r 1).lt_or_eq with h1 | h1
    · exact h1
    · obtain ⟨x, -, hx⟩ := hp 0 1 zero_lt_one
      have hc := N6_2.const_of_clock_one h1.symm
      have h2 : ∀ y, p y = r 0 := fun y => by
        have h3 : p y ∈ range (r : I → Sph) := by
          rw [N61_1.range_rep_eq hm]; exact ⟨y, rfl⟩
        obtain ⟨z, hz⟩ := h3
        rw [← hz, hc]
      exact absurd ((h2 x).trans (h2 0).symm) hx
  have hP : ∀ t, (Curve.ofRaw p).run (Phi r t) = r t := fun t => by
    rw [← h, N1_2.run_eq_rep]; exact N1_1.rep_ofRaw_Phi hL t
  have key : ∀ a b, a ≤ b → Phi r a = Phi r b → ρ a = ρ b := fun a b hab he => by
    refine const_of_countable (K := ρ '' Icc a b) (isPreconnected_Icc.image _ ρ.continuous.continuousOn) (hg (r a)) ?_
      ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [← hr]
    exact eq_of_Phi_eq r hL (le_antisymm ((Phi_mono r hx.2).trans_eq he.symm) (Phi_mono r hx.1))
  have key' : ∀ a b, Phi r a = Phi r b → ρ a = ρ b := fun a b he =>
    (le_total a b).elim (fun h1 => key a b h1 he) fun h1 => (key b a h1 he.symm).symm
  have hs : ∀ t, ρ (sec r hL (Phi r t)) = ρ t := fun t => key' _ _ (Phi_sec r hL _)
  have hc : Continuous fun s => ρ (sec r hL s) := by
    refine (Topology.IsQuotientMap.of_surjective_continuous (Phi_surj r hL) (Phi_continuous r)).continuous_iff.2 ?_
    exact ρ.continuous.congr fun t => (hs t).symm
  refine ⟨⟨fun t => ρ (sec r hL (E t)), hc.comp E.continuous⟩, ?_, ?_, fun t => ⟨_, rfl⟩, fun t => ?_⟩
  · show ρ (sec r hL (E 0)) = _
    rw [hE0, ← hs 0, Phi_zero r hL]
  · show ρ (sec r hL (E 1)) = _
    rw [hE1, ← hs 1, Phi_one r hL]
  · show g (ρ (sec r hL (E t))) = _
    rw [← hr, ← hP, Phi_sec, hE]

/-- **The lift of a part of a curve.** -/
theorem lift_part {A b : Curve} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hA : ∀ s ∈ I, ∀ t ∈ I, s < t → ∃ r ∈ Icc s t, A.run r ≠ A.run s) {g : Sph → Sph} {K : Set Sph} (hg : ContinuousOn g K)
    (hb : b.trace ⊆ K) (hf : ∀ z, {p ∈ K | g p = z}.Countable) (h : b.map g = A.part x y) :
    ∃ β : ℝ → Sph, ContinuousOn β (Icc x y) ∧ β x = b.start ∧ β y = b.finish ∧ ∀ s ∈ Icc x y, β s ∈ K ∧ g (β s) = A.run s := by
  have hd : 0 < y - x := sub_pos.2 hxy
  have hm : ∀ t : I, x + (y - x) * (t : ℝ) ∈ Icc x y := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hI : Icc x y ⊆ I := Icc_subset_Icc hx hy
  have hKb : ∀ t : I, b.rep t ∈ K := fun t => hb ⟨t, t.2, N17_2Chart.run_coe b t⟩
  let r : RawCurve := ⟨fun t => g (b.rep t), hg.comp_continuous b.rep.continuous hKb⟩
  let p : RawCurve := ⟨fun t => A.run (x + (y - x) * (t : ℝ)),
    (N1_2.continuousOn_run A).comp_continuous (by fun_prop) fun t => hI (hm t)⟩
  have e1 : b.map g = Curve.ofRaw r := N1_2.ofFun_eq_ofRaw fun t => by
    show g (b.rep t) = g (b.run t)
    rw [N17_2Chart.run_coe]
  have e2 : A.part x y = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun t => rfl
  have hfib : ∀ z, {q ∈ range b.rep | g q = z}.Countable := fun z => by
    refine (hf z).mono ?_
    rintro _ ⟨⟨t, rfl⟩, h1⟩
    exact ⟨hKb t, h1⟩
  obtain ⟨β, h0, h1, h2, h3⟩ := lift_raw (p := p) (r := r) (ρ := b.rep) (g := g) (fun s t hst => by
      have hst' : x + (y - x) * (s : ℝ) < x + (y - x) * (t : ℝ) := by nlinarith [show (s : ℝ) < t from hst]
      obtain ⟨q, hq, hne⟩ := hA _ (hI (hm s)) _ (hI (hm t)) hst'
      have hq1 : (q - x) / (y - x) ∈ Icc (s : ℝ) t := by
        constructor
        · rw [le_div_iff₀ hd]; linarith [hq.1]
        · rw [div_le_iff₀ hd]; linarith [hq.2]
      refine ⟨⟨(q - x) / (y - x), s.2.1.trans hq1.1, hq1.2.trans t.2.2⟩, hq1, ?_⟩
      show A.run (x + (y - x) * ((q - x) / (y - x))) ≠ _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      exact hne) (fun t => rfl)
    hfib (e1.symm.trans (h.trans e2))
  have hq : ∀ s ∈ Icc x y, (s - x) / (y - x) ∈ I := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
  refine ⟨fun s => β (projIcc 0 1 zero_le_one ((s - x) / (y - x))), ?_, ?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · exact (β.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  · show β _ = _
    rw [sub_self, zero_div, projIcc_left]
    exact h0.trans (N17_2Chart.run_coe b 0).symm
  · show β _ = _
    rw [div_self hd.ne', projIcc_right]
    exact h1.trans (N17_2Chart.run_coe b 1).symm
  · obtain ⟨t, ht⟩ := h2 (projIcc 0 1 zero_le_one ((s - x) / (y - x)))
    show β _ ∈ K
    rw [← ht]; exact hKb t
  · show g (β _) = _
    rw [h3, projIcc_of_mem _ (hq s hs)]
    show A.run (x + (y - x) * ((s - x) / (y - x))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

end IGBlueprint.Lib.N34_5Fin
