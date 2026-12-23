import IGBlueprint.Lib.N72_5FinPol
import IGBlueprint.Lib.N72_5FinTal
import IGBlueprint.Lib.N72_5FinLap

/-!
# Node 72.5: `TailStep`

`passes_tail`: a curve with the tail of a curve made of tested pieces is made of tested pieces near its end. With `late_tail`: `tailStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2FinLaw (inv_cont)

/-- The clock between two curves with a common tail. -/
structure Sm (A B : Curve) (c a : ℝ) (κ : ℝ → ℝ) : Prop where
  cont : ContinuousOn κ (Icc c 1)
  mono : StrictMonoOn κ (Icc c 1)
  zero : κ c = a
  one : κ 1 = 1
  surj : SurjOn κ (Icc c 1) (Icc a 1)
  run : ∀ u ∈ Icc c 1, B.run (κ u) = A.run u
  part : ∀ u ∈ Icc c 1, ∀ w ∈ Icc u 1, B.part (κ u) (κ w) = A.part u w

theorem exists_sm {A B : Curve} {c a : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) 1) (hA : A.run 1 ≠ A.run 0) (hB : B.run 1 ≠ B.run 0)
    (e : A.part c 1 = B.part a 1) : ∃ κ, Sm A B c a κ := by
  have hid : ∀ X : Curve, X.map id = X := fun X => N60_4Fin.map_self fun _ _ => rfl
  obtain ⟨γ', h'⟩ := exists_tl (f := id) hc hA continuousOn_id (injOn_id _)
  obtain ⟨γ, h⟩ := exists_tl (f := id) ha hB continuousOn_id (injOn_id _)
  rw [hid] at h h'
  rw [e] at h'
  have im : ∀ {X Y : Curve} {c : ℝ} {γ : ℝ → ℝ}, Tl X Y c id γ → γ '' Icc c 1 = Icc 0 1 := fun {X Y c γ} hT => by
    have hc1 := hT.mem.2
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨o, ho, rfl⟩
      rw [← hT.zero, ← hT.one]
      exact ⟨hT.mono.monotoneOn ⟨le_rfl, hc1.le⟩ ho ho.1, hT.mono.monotoneOn ho ⟨hc1.le, le_rfl⟩ ho.2⟩
    · have := intermediate_value_Icc hc1.le hT.cont
      rwa [hT.zero, hT.one] at this
  set τ := Function.invFunOn γ (Icc a 1) with hτ
  have hτc : ContinuousOn τ (Icc 0 1) := by rw [← im h]; exact inv_cont isCompact_Icc h.cont h.mono.injOn
  have hτm : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc a 1 ∧ γ (τ s) = s := fun s hs => by
    rw [← im h] at hs; exact ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
  have hτγ : ∀ o ∈ Icc a 1, τ (γ o) = o := fun o ho => h.mono.injOn.leftInvOn_invFunOn ho
  have hm' : ∀ u ∈ Icc c 1, γ' u ∈ Icc (0 : ℝ) 1 := fun u hu => by rw [← im h']; exact mem_image_of_mem _ hu
  have hmono : StrictMonoOn (fun u => τ (γ' u)) (Icc c 1) := fun u hu w hw huw => by
    rw [← h.mono.lt_iff_lt (hτm _ (hm' u hu)).1 (hτm _ (hm' w hw)).1, (hτm _ (hm' u hu)).2, (hτm _ (hm' w hw)).2]
    exact h'.mono hu hw huw
  refine ⟨fun u => τ (γ' u), hτc.comp h'.cont hm', hmono, ?_, ?_, fun v hv => ?_, fun u hu => ?_, fun u hu w hw => ?_⟩
  · show τ (γ' c) = a
    rw [h'.zero, ← h.zero]; exact hτγ a ⟨le_rfl, ha.2.le⟩
  · show τ (γ' 1) = 1
    have := hτγ 1 ⟨ha.2.le, le_rfl⟩
    rw [h'.one]; rwa [h.one] at this
  · have h1 : γ v ∈ γ' '' Icc c 1 := by rw [im h', ← im h]; exact mem_image_of_mem _ hv
    obtain ⟨u, hu, e1⟩ := h1
    exact ⟨u, hu, by show τ (γ' u) = v; rw [e1]; exact hτγ v hv⟩
  · have h1 := hτm _ (hm' u hu)
    have h2 := h.run _ h1.1
    rw [h1.2, h'.run u hu] at h2
    exact h2.symm
  · have hwI : w ∈ Icc c 1 := ⟨hu.1.trans hw.1, hw.2⟩
    have h1 := hτm _ (hm' u hu)
    have h2 := hτm _ (hm' w hwI)
    have h3 := h.part _ h1.1 _ ⟨hmono.monotoneOn hu hwI hw.1, h2.1.2⟩
    rw [h1.2, h2.2, h'.part u hu w hw, hid, hid] at h3
    exact h3.symm

theorem sec_conv (c : ℝ) : Convex ℝ (secantDomain (Ico c 1)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_Ico c 1) hx.1 hy.1 ha hb hab, (convex_Ico c 1) hx.2.1 hy.2.1 ha hb hab, ?_⟩
  have hx1 : x.1 < x.2 := hx.2.2
  have hy1 : y.1 < y.2 := hy.2.2
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : b = 1 := by linarith
    subst hb'; rw [← h]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 h) (mul_le_mul_of_nonneg_left hy1.le hb)

/-- **Normalised secants agree on a common tail.** -/
theorem sec_same {A B : Curve} {c a : ℝ} {κ : ℝ → ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) 1) (h : Sm A B c a κ) (hA : A.finish = pole) (hB : B.finish = pole)
    {α β : ℝ → ℝ → ℝ} (hα : SecantLift A α) (hβ : SecantLift B β) : ∀ u u', c ≤ u → u < u' → u' < 1 → α u u' = β (κ u) (κ u') := by
  have hcI : c ∈ Icc c 1 := ⟨le_rfl, hc.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have hlt : ∀ u ∈ Ico c 1, κ u ∈ Ico a 1 := fun u hu => ⟨by rw [← h.zero]; exact h.mono.monotoneOn hcI ⟨hu.1, hu.2.le⟩ hu.1, by
    rw [← h.one]; exact h.mono ⟨hu.1, hu.2.le⟩ h1I hu.2⟩
  have hd : ∀ q ∈ secantDomain (Ico c 1), (κ q.1, κ q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨⟨ha.1.trans (hlt _ hq.1).1, (hlt _ hq.1).2⟩, ⟨ha.1.trans (hlt _ hq.2.1).1, (hlt _ hq.2.1).2⟩, h.mono ⟨hq.1.1, hq.1.2.le⟩ ⟨hq.2.1.1, hq.2.1.2.le⟩ hq.2.2⟩
  have hd0 : secantDomain (Ico c 1) ⊆ secantDomain (Ico (0 : ℝ) 1) := fun q hq => ⟨⟨hc.1.trans hq.1.1, hq.1.2⟩, ⟨hc.1.trans hq.2.1.1, hq.2.1.2⟩, hq.2.2⟩
  have hcc : ContinuousOn (fun q : ℝ × ℝ => (κ q.1, κ q.2)) (secantDomain (Ico c 1)) :=
    (h.cont.comp continuousOn_fst fun q hq => ⟨hq.1.1, hq.1.2.le⟩).prodMk (h.cont.comp continuousOn_snd fun q hq => ⟨hq.2.1.1, hq.2.1.2.le⟩)
  have e1 : ∀ q ∈ secantDomain (Ico c 1), ArgOf (α q.1 q.2) (value (A.run q.2) - value (A.run q.1)) := fun q hq => hα.1.2 q (hd0 hq)
  have e2 : ∀ q ∈ secantDomain (Ico c 1), ArgOf (β (κ q.1) (κ q.2)) (value (A.run q.2) - value (A.run q.1)) := fun q hq => by
    have := hβ.1.2 _ (hd q hq)
    simp only [h.run q.1 ⟨hq.1.1, hq.1.2.le⟩, h.run q.2 ⟨hq.2.1.1, hq.2.1.2.le⟩] at this
    exact this
  -- a late time
  have hk : Tendsto κ (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    have h2 : Tendsto κ (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have := h.cont 1 h1I
      rw [ContinuousWithinAt, h.one] at this
      exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hc.2) Ioo_subset_Icc_self))
    refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hc.2] with t ht using (hlt t ⟨ht.1.le, ht.2⟩).2
  obtain ⟨t, h1, h2, h3⟩ := ((hα.2.2 hA c hc).and ((hk.eventually (hβ.2.2 hB a ha)).and (Ioo_mem_nhdsLT hc.2))).exists
  have hct : (c, t) ∈ secantDomain (Ico c 1) := ⟨⟨le_rfl, hc.2⟩, ⟨h3.1.le, h3.2⟩, h3.1⟩
  have h4 : α c t = β (κ c) (κ t) := by
    obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (e1 _ hct) (e2 _ hct)
    simp only [h.zero] at hn ⊢
    have hp := Real.pi_pos
    unfold fullTurn at hn
    have h5 : |(n : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [h6, Int.cast_zero, zero_mul] at hn; linarith
  intro u u' hu huu hu1
  exact N27_1Fin.lift_unique (X := ℝ × ℝ) (S := secantDomain (Ico c 1)) (a := fun q => α q.1 q.2) (b := fun q => β (κ q.1) (κ q.2)) (sec_conv c).isPreconnected
    (hα.1.1.mono hd0) (hβ.1.1.comp hcc hd) e1 e2 hct h4 (u, u') ⟨⟨hu, huu.trans hu1⟩, ⟨hu.trans huu.le, hu1⟩, huu⟩

/-- **Tested pieces pass to a curve with the same tail.** -/
theorem passes_tail {p : ConeProfile} {S : WalkTests} {x : DiskPair} {θ : ℝ} {A B : Curve} (hAs : A.Simple) (hBs : B.Simple) (hAh : A.trace ⊆ closure half)
    (hA1 : A.finish = pole) (hA0 : A.start ≠ pt 0) (hB1 : B.finish = pole) {c a : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (e : A.part c 1 = B.part a 1)
    {t : ℝ} (ht : t ∈ Ioo c 1) (H : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo r 1, Passes p S x θ B r b) : ∃ v ∈ Ioo t 1, Passes p S x θ A t v := by
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.lt_of_ne fun h1 => by
    rw [h1] at e
    have h2 : A.run c = B.run 1 := by rw [← N60_4Fin.part_start A c 1, e, N60_4Fin.part_start]
    exact hc.2.ne (hAs ⟨hc.1, hc.2.le⟩ i1 (h2.trans (hB1.trans hA1.symm)))⟩
  obtain ⟨κ, h⟩ := exists_sm hc ha1 (fun h1 => one_ne_zero (hAs i1 i0 h1)) (fun h1 => one_ne_zero (hBs i1 i0 h1)) e
  have hcI : c ∈ Icc c 1 := ⟨le_rfl, hc.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have htI : t ∈ Icc c 1 := ⟨ht.1.le, ht.2.le⟩
  have hkt : κ t ∈ Ioo a 1 := ⟨by rw [← h.zero]; exact h.mono hcI htI ht.1, by rw [← h.one]; exact h.mono htI h1I ht.2⟩
  obtain ⟨b, hb, hP⟩ := H (κ t) ⟨ha1.1.trans_lt hkt.1, hkt.2⟩
  obtain ⟨v, hv, rfl⟩ := h.surj (show b ∈ Icc a 1 from ⟨(hkt.1.trans hb.1).le, hb.2.le⟩)
  have htv : t < v := (h.mono.lt_iff_lt htI hv).1 hb.1
  have hv1 : v < 1 := (h.mono.lt_iff_lt hv h1I).1 (by rw [h.one]; exact hb.2)
  refine ⟨v, ⟨htv, hv1⟩, ?_⟩
  obtain ⟨U, f, a', b', u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, p14, p15, q₀, p16, q, p17, w, p18, p19, p20, p21, α, β, s1, s2, z, hz, o₀, ho₀, s3, s4⟩ := hP
  refine ⟨U, f, a', b', u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, p14, p15, q₀, p16, q, p17, w, p18, p19, p20,
    p21.trans (h.part t htI v ⟨htv.le, hv1.le⟩), ?_⟩
  obtain ⟨α', s1'⟩ := pole_sec hAs hAh hA1 hA0
  have hsame := sec_same hc ha1 h hA1 hB1 s1' s1
  obtain ⟨z', hz', rfl⟩ := h.surj (show z ∈ Icc a 1 from ⟨(hkt.1.trans hz.1).le, (hz.2.trans hb.2).le⟩)
  have m1 : t < z' := (h.mono.lt_iff_lt htI hz').1 hz.1
  have m2 : z' < v := (h.mono.lt_iff_lt hz' hv).1 hz.2
  refine ⟨α', β, s1', s2, z', ⟨m1, m2⟩, o₀, ho₀, s3.trans (h.run z' hz'), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, s5⟩ := s4 ε hε
  have hkc : ContinuousAt κ z' := h.cont.continuousAt (Icc_mem_nhds (ht.1.trans m1) (m2.trans hv1))
  obtain ⟨δ₁, hδ₁, s6⟩ := Metric.continuousAt_iff.1 hkc δ hδ
  obtain ⟨δ₂, hδ₂, s7⟩ := Metric.isOpen_iff.1 isOpen_Ioo z' (show z' ∈ Ioo c 1 from ⟨ht.1.trans m1, m2.trans hv1⟩)
  refine ⟨min δ (min δ₁ δ₂), by positivity, fun s hs s' hs' o ho o' ho' e1 e2 y hy hyd => ?_⟩
  have k0 := min_le_left δ (min δ₁ δ₂)
  have k1 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_left _ _)
  have k2 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_right _ _)
  set η := min δ (min δ₁ δ₂)
  have hs2 : s' ∈ Ioo (z' - η) (z' + η) := ⟨hs.1.trans hs'.1, hs'.2⟩
  have near : ∀ {r}, r ∈ Ioo (z' - η) (z' + η) → r ∈ Ioo c 1 ∧ κ r ∈ Ioo (κ z' - δ) (κ z' + δ) := fun {r} hr => by
    have h1 : dist r z' < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    refine ⟨s7 (h1.trans_le k2), ?_⟩
    have h2 := s6 (h1.trans_le k1)
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  obtain ⟨n1, n2⟩ := near hs
  obtain ⟨n3, n4⟩ := near hs2
  have i3 : s ∈ Icc c 1 := ⟨n1.1.le, n1.2.le⟩
  have i4 : s' ∈ Icc c 1 := ⟨n3.1.le, n3.2.le⟩
  rw [hsame s s' n1.1.le hs'.1 n3.2]
  exact s5 _ n2 _ ⟨h.mono i3 i4 hs'.1, n4.2⟩ o ⟨by linarith [ho.1], by linarith [ho.2]⟩ o' ⟨ho'.1, by linarith [ho'.2]⟩ (e1.trans (h.run s i3).symm) (e2.trans (h.run s' i4).symm) y hy (hyd.trans_le k0)

/-- **`TailStep`.** -/
theorem tailStep : TailStep := by
  intro p x S h d hd hL s t ht
  obtain ⟨hZ, hZf⟩ := rec_old h hd
  have hl := h.old_lift
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2⟩ := hL a b hab hb
    exact ⟨v, hv, X, W, h1, h2.1⟩
  have hθ : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  obtain ⟨t₀, ht₀, h1⟩ := late_tail h hB hZ s hθ
  obtain ⟨v, hv, X, W, hX, hW⟩ := hL t₀ _ ht₀ le_rfl
  obtain ⟨a, ha, e⟩ := h1 v hv X W hX hW.1
  have hc : (d.old s).trace ⊆ closure half := fun y hy => hZ.2.2.1 (Or.inr (by cases s; exacts [Or.inl hy, Or.inr hy]))
  have h0 : (d.old s).start ≠ pt 0 := by
    rw [(hZ.1.1 s).2.1]
    exact fun e1 => hl.zero (e1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  exact passes_tail (hZ.1.1 s).1 (hW.1.1.1 s).1 hc ((hZ.1.1 s).2.2.trans hl.start) h0 ((hW.1.1.1 s).2.2.trans hX.start) ⟨hθ.1.le, hθ.2⟩ ha e.symm
    ⟨by linarith [ht.1], ht.2⟩ (hW.2 s)

end IGBlueprint.Lib.N72_5Fin
