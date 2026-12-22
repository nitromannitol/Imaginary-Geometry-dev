import IGBlueprint.Lib.N27_3K4Sec
import IGBlueprint.Lib.N27_5FinHRDef
import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N25_6FinLate

/-!
# Node 27.6: the chords of an arc which runs to a real point at the end of its time set

`chord_late` is `N27_1Fin.chord_lift` for an arc on a time set `I` without a last time, bounded or not, with the normalisation at the
start which `secant_split` wants.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint
open IGBlueprint.Lib.N29_1 (connected_turn_constant)

/-- A clock on `[0, 1)` for the times of `I` after `s₀`. -/
theorem exists_clock {I : Set ℝ} (ho : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) {s₀ : ℝ} (hs : s₀ ∈ I) :
    ∃ θ ψ : ℝ → ℝ, ContinuousOn θ (Ico 0 1) ∧ ContinuousOn ψ (I ∩ Ici s₀) ∧ StrictMonoOn ψ (I ∩ Ici s₀) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, θ x ∈ I ∩ Ici s₀ ∧ ψ (θ x) = x) ∧
      (∀ t ∈ I ∩ Ici s₀, ψ t ∈ Ico (0 : ℝ) 1 ∧ θ (ψ t) = t) ∧ ψ s₀ = 0 := by
  by_cases hb : BddAbove I
  · set e := sSup I with he
    have hlt : ∀ t ∈ I, t < e := fun t ht => by
      obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ho t ht
      have h2 : t + ε / 2 ∈ I := h1 (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
      have := le_csSup hb h2; linarith
    have hmem : ∀ t < e, t ∈ I := fun t ht => by
      obtain ⟨u, hu, h1⟩ := exists_lt_of_lt_csSup ⟨s₀, hs⟩ ht
      exact hl u hu h1.le
    have hd : 0 < e - s₀ := sub_pos.2 (hlt _ hs)
    refine ⟨fun x => s₀ + x * (e - s₀), fun t => (t - s₀) / (e - s₀), by fun_prop, by fun_prop, ?_, ?_, ?_, by simp⟩
    · intro a _ b _ hab
      show (a - s₀) / (e - s₀) < (b - s₀) / (e - s₀)
      gcongr
    · intro x hx
      refine ⟨⟨hmem _ (by nlinarith [hx.2]), ?_⟩, by field_simp; ring⟩
      show s₀ ≤ _
      nlinarith [hx.1]
    · intro t ht
      have h1 := hlt t ht.1
      have h2 : s₀ ≤ t := ht.2
      exact ⟨⟨div_nonneg (sub_nonneg.2 h2) hd.le, (div_lt_one hd).2 (by linarith)⟩, by field_simp; ring⟩
  · have hu : ∀ t, t ∈ I := fun t => by
      obtain ⟨u, hu, h1⟩ := not_bddAbove_iff.1 hb t
      exact hl u hu h1.le
    refine ⟨fun x => s₀ + x / (1 - x), fun t => 1 - 1 / (1 + (t - s₀)), ?_, ?_, ?_, ?_, ?_, by simp⟩
    · refine continuousOn_const.add (continuousOn_id.div (by fun_prop) fun x hx => ?_)
      have := hx.2; linarith
    · refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun t ht => ?_)
      have : s₀ ≤ t := ht.2
      linarith
    · intro a ha b hb' hab
      have h1 : s₀ ≤ a := ha.2
      have h2 : 1 / (1 + (b - s₀)) < 1 / (1 + (a - s₀)) :=
        one_div_lt_one_div_of_lt (by linarith) (by linarith)
      show 1 - _ < 1 - _
      linarith
    · intro x hx
      have h1 : 0 < 1 - x := sub_pos.2 hx.2
      refine ⟨⟨hu _, ?_⟩, ?_⟩
      · show s₀ ≤ _
        have := div_nonneg hx.1 h1.le; linarith
      · show 1 - 1 / (1 + (s₀ + x / (1 - x) - s₀)) = x
        have : 1 + (s₀ + x / (1 - x) - s₀) = 1 / (1 - x) := by field_simp; ring
        rw [this, one_div_one_div]; ring
    · intro t ht
      have h1 : 0 < 1 + (t - s₀) := by have : s₀ ≤ t := ht.2; linarith
      have h2 : 1 / (1 + (t - s₀)) ≤ 1 := by rw [div_le_one h1]; have : s₀ ≤ t := ht.2; linarith
      refine ⟨⟨by linarith, by have := one_div_pos.2 h1; linarith⟩, ?_⟩
      show s₀ + (1 - 1 / (1 + (t - s₀))) / (1 - (1 - 1 / (1 + (t - s₀)))) = t
      field_simp; ring

/-- Two arguments of one function on a connected set with a common limit are equal. -/
theorem secants_eq {X ι : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {a b : X → ℝ} {B : X → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (h1 : ∀ p ∈ S, ArgOf (a p) (B p)) (h2 : ∀ p ∈ S, ArgOf (b p) (B p)) {p₀ : ι → X}
    {l : Filter ι} [l.NeBot] (hp : ∀ᶠ x in l, p₀ x ∈ S) {c : ℝ} (h3 : Tendsto (a ∘ p₀) l (𝓝 c))
    (h4 : Tendsto (b ∘ p₀) l (𝓝 c)) : EqOn a b S := by
  intro p hpS
  have h5 : Tendsto (fun x => a (p₀ x) - b (p₀ x)) l (𝓝 0) := by simpa using h3.sub h4
  have h6 : a p - b p = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := a p - b p)) (h5.congr' ?_)
    filter_upwards [hp] with x hx
    exact connected_turn_constant hS (ha.sub hb) (fun p hp => N27_1Fin.argOf_diff (h1 p hp) (h2 p hp)) hx hpS
  exact sub_eq_zero.1 h6

/-- **The chords of an arc to a real point.** -/
theorem chord_late {I : Set ℝ} (ho : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) {s₀ : ℝ} (hs : s₀ ∈ I) {q : ℝ → ℂ}
    (hc : ContinuousOn q (I ∩ Ici s₀)) (hi : InjOn q (I ∩ Ici s₀)) (h0 : q s₀ = 0) (hH : ∀ t ∈ I, s₀ < t → q t ∈ H)
    {x : ℝ} (hx : 0 < x) (hq : Tendsto q (late I) (𝓝 (x : ℂ))) :
    ∃ A : ℝ → ℝ → ℝ, (∀ s₁ ∈ I, s₀ < s₁ → liftedSecants (Icc s₀ s₁) q A) ∧ (∀ w, s₀ < w → A s₀ w = (q w).arg) ∧
      ∀ u ∈ I, s₀ < u → Tendsto (A u) (late I) (𝓝 ((x : ℂ) - q u).arg) := by
  classical
  have mk : ∀ t ∈ I, s₀ ≤ t → t ∈ I ∩ Ici s₀ := fun t h1 h2 => ⟨h1, mem_Ici.2 h2⟩
  obtain ⟨θ, ψ, hθc, hψc, hψm, hθ, hψ, hψ0⟩ := exists_clock ho hl hs
  have hθ0 : θ 0 = s₀ := by have := (hψ s₀ (mk _ hs le_rfl)).2; rwa [hψ0] at this
  set c : ℝ → ℂ := fun u => if u < 1 then q (θ u) else x with hcd
  have c1 : ∀ u ∈ Ico (0 : ℝ) 1, c u = q (θ u) := fun u hu => ite_eq_left hu.2
  have hθl : Tendsto θ (𝓝[<] 1) (late I) := by
    refine tendsto_iInf.2 fun a => tendsto_iInf.2 fun ha => tendsto_principal.2 ?_
    have h1 : max a s₀ ∈ I ∩ Ici s₀ := mk _ (by rcases max_choice a s₀ with h | h <;> rw [h] <;> assumption) (le_max_right _ _)
    have h2 := (hψ _ h1).1
    filter_upwards [Ioo_mem_nhdsLT h2.2] with u hu
    have h3 := hθ u ⟨h2.1.trans hu.1.le, hu.2⟩
    refine ⟨h3.1.1, (le_max_left a s₀).trans_lt (lt_of_not_ge fun h4 => ?_)⟩
    have := hψm.monotoneOn h3.1 h1 h4
    rw [h3.2] at this; exact absurd hu.1 (not_lt.2 this)
  have hψl : Tendsto ψ (late I) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [tendsto_order]
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have h1 : max a 0 ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _, max_lt ha zero_lt_one⟩
        have h2 := hθ _ h1
        filter_upwards [N25_6Fin.late_mem h2.1.1] with t ht
        have h3 : t ∈ I ∩ Ici s₀ := mk _ ht.1 (le_trans h2.1.2 (le_of_lt ht.2))
        have h4 := hψm h2.1 h3 ht.2
        rw [h2.2] at h4
        exact (le_max_left _ _).trans_lt h4
      · filter_upwards [N25_6Fin.late_mem hs] with t ht
        exact ((hψ t (mk _ ht.1 (le_of_lt ht.2))).1.2).trans ha
    · filter_upwards [N25_6Fin.late_mem hs] with t ht using (hψ t (mk _ ht.1 (le_of_lt ht.2))).1.2
  have hcc : ContinuousOn c (Icc 0 1) := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · have h2 : ContinuousWithinAt (fun u => q (θ u)) (Ico 0 1) u :=
        (hc.comp hθc fun u hu => (hθ u hu).1) u ⟨hu.1, h1⟩
      have h3 : ContinuousWithinAt c (Ico 0 1) u := h2.congr c1 (c1 u ⟨hu.1, h1⟩)
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with v h4 h5 using ⟨h4.1, h5⟩
    · subst h1
      have h2 : Tendsto c (𝓝[<] 1) (𝓝 (c 1)) := by
        rw [show c 1 = x from ite_eq_right (lt_irrefl _)]
        refine (hq.comp hθl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv using (ite_eq_left (show v < 1 from hv)).symm
      have h3 : ContinuousWithinAt c (Iic 1) 1 := by
        rw [← Iio_insert]; exact continuousWithinAt_insert_self.2 h2
      exact h3.mono Icc_subset_Iic_self
  have hθp : ∀ u ∈ Ioo (0 : ℝ) 1, s₀ < θ u := fun u hu => by
    refine lt_of_le_of_ne (hθ u ⟨hu.1.le, hu.2⟩).1.2 fun h => ?_
    have := (hθ u ⟨hu.1.le, hu.2⟩).2
    rw [← h, hψ0] at this; exact hu.1.ne this
  have hcH : ∀ u ∈ Ioo (0 : ℝ) 1, c u ∈ H := fun u hu => by
    rw [c1 u ⟨hu.1.le, hu.2⟩]; exact hH _ (hθ u ⟨hu.1.le, hu.2⟩).1.1 (hθp u hu)
  have hc0 : c 0 = 0 := by rw [c1 0 ⟨le_rfl, one_pos⟩, hθ0, h0]
  have hc1 : c 1 = x := ite_eq_right (lt_irrefl _)
  have hci : InjOn c (Icc 0 1) := by
    have key : ∀ u ∈ Ico (0 : ℝ) 1, c u ≠ x := fun u hu he => by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, hc0] at he; exact hx.ne (by exact_mod_cast he)
      · have h2 : 0 < (c u).im := hcH u ⟨h, hu.2⟩
        rw [he] at h2; simp at h2
    intro u hu v hv he
    rcases hu.2.lt_or_eq with h1 | h1 <;> rcases hv.2.lt_or_eq with h2 | h2
    · have h3 := hθ u ⟨hu.1, h1⟩
      have h4 := hθ v ⟨hv.1, h2⟩
      rw [c1 u ⟨hu.1, h1⟩, c1 v ⟨hv.1, h2⟩] at he
      rw [← h3.2, ← h4.2, hi h3.1 h4.1 he]
    · exact absurd (by rw [he, h2, hc1]) (key u ⟨hu.1, h1⟩)
    · exact absurd (by rw [← he, h1, hc1]) (key v ⟨hv.1, h2⟩)
    · rw [h1, h2]
  obtain ⟨l, l1, l2, l3, l4⟩ := N27_1Fin.chord_lift one_pos hcc hci hc0 hc1 hx.ne' hcH
  set A : ℝ → ℝ → ℝ := fun u w => if u = s₀ then (q w).arg else l (ψ u, ψ w) with hA
  have hψp : ∀ t ∈ I, s₀ < t → ψ t ∈ Ioo (0 : ℝ) 1 ∧ c (ψ t) = q t := fun t ht h1 => by
    have h2 := hψ t (mk _ ht h1.le)
    have h3 := hψm (mk _ hs le_rfl) (mk _ ht h1.le) h1
    rw [hψ0] at h3
    exact ⟨⟨h3, h2.1.2⟩, by rw [c1 _ h2.1, h2.2]⟩
  refine ⟨A, fun s₁ hs₁ h01 => ?_, fun w hw => ite_eq_left rfl, fun u hu h0u => ?_⟩
  · obtain ⟨t₁, ht₁, h1t⟩ : ∃ t₁ ∈ I, s₁ < t₁ := by
      obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ho s₁ hs₁
      exact ⟨s₁ + ε / 2, h1 (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith), by linarith⟩
    have hsub : ∀ t, t ≤ t₁ → t ∈ I := fun t ht => hl t₁ ht₁ ht
    have hrun : N27_5FinHR.Run id q s₀ t₁ q := ⟨h01.trans h1t, hc.mono fun t ht => mk _ (hsub t ht.2) ht.1,
      hi.mono fun t ht => mk _ (hsub t ht.2) ht.1, h0, fun t ht => hH t (hsub t ht.2) ht.1, fun t _ => rfl⟩
    obtain ⟨S, hS, hS0⟩ := hrun.exists_secants h1t
    have hsI : ∀ t ∈ Ioc s₀ s₁, t ∈ I := fun t ht => hl s₁ hs₁ ht.2
    set D := secantDomain (Ioc s₀ s₁) with hD
    have hDs : D ⊆ secantDomain (Icc s₀ s₁) := fun p hp =>
      ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2.1, hp.2.2⟩
    have hDm : ∀ p ∈ D, (ψ p.1, ψ p.2) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} := fun p hp =>
      ⟨(hψp _ (hsI _ hp.1) hp.1.1).1.1, hψm (mk _ (hsI _ hp.1) hp.1.1.le) (mk _ (hsI _ hp.2.1) hp.2.1.1.le) hp.2.2,
        (hψp _ (hsI _ hp.2.1) hp.2.1.1).1.2⟩
    have hψD : ContinuousOn (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) D :=
      (hψc.comp continuousOn_fst fun p hp => mk _ (hsI _ hp.1) hp.1.1.le).prodMk
        (hψc.comp continuousOn_snd fun p hp => mk _ (hsI _ hp.2.1) hp.2.1.1.le)
    have hlS : ∀ w ∈ Ioc s₀ s₁, ∀ p ∈ D, l (ψ p.1, ψ p.2) = Function.uncurry S p := by
      intro w hw
      have hwI := hψp w (hsI w hw) hw.1
      refine secants_eq (S := D) (N27_3K4.dom_conv s₀ s₁).isPreconnected (l1.comp hψD hDm) (hS.1.mono hDs)
        (B := fun p => q p.2 - q p.1) (fun p hp => ?_) (fun p hp => hS.2 p (hDs hp)) (p₀ := fun u => (u, w))
        (l := 𝓝[>] s₀) ?_ (c := (q w).arg) ?_ ?_
      · have h2 := hDm p hp
        have := l2 _ h2.1 h2.2.1 h2.2.2
        rwa [(hψp _ (hsI _ hp.1) hp.1.1).2, (hψp _ (hsI _ hp.2.1) hp.2.1.1).2] at this
      · filter_upwards [Ioo_mem_nhdsGT hw.1] with u hu using ⟨⟨hu.1, hu.2.le.trans hw.2⟩, hw, hu.2⟩
      · have h2 := l3 _ hwI.1
        rw [hwI.2] at h2
        refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h3 : ContinuousWithinAt ψ (I ∩ Ici s₀) s₀ := hψc _ (mk _ hs le_rfl)
          rw [ContinuousWithinAt, hψ0] at h3
          refine h3.mono_left (nhdsWithin_le_of_mem ?_)
          filter_upwards [Ioo_mem_nhdsGT hw.1] with u hu using mk _ (hsI u ⟨hu.1, hu.2.le.trans hw.2⟩) hu.1.le
        · filter_upwards [Ioo_mem_nhdsGT hw.1] with u hu
          exact (hψp u (hsI u ⟨hu.1, hu.2.le.trans hw.2⟩) hu.1).1.1
      · rw [← hS0 w hw]
        have h5 : ContinuousWithinAt (Function.uncurry S) (secantDomain (Icc s₀ s₁)) (s₀, w) :=
          hS.1 _ ⟨⟨le_rfl, h01.le⟩, Ioc_subset_Icc_self hw, hw.1⟩
        refine Tendsto.comp (g := Function.uncurry S) (f := fun u : ℝ => (u, w)) h5.tendsto
          (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((by fun_prop : Continuous fun u : ℝ => (u, w)).tendsto s₀).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hw.1] with u hu
          exact ⟨⟨hu.1.le, hu.2.le.trans hw.2⟩, Ioc_subset_Icc_self hw, hu.2⟩
    have hAS : EqOn (Function.uncurry A) (Function.uncurry S) (secantDomain (Icc s₀ s₁)) := by
      rintro ⟨u, w⟩ ⟨h1, h2, h3⟩
      have h3 : u < w := h3
      have hw : w ∈ Ioc s₀ s₁ := ⟨h1.1.trans_lt h3, h2.2⟩
      rcases h1.1.eq_or_lt with h4 | h4
      · show A u w = S u w
        have h4 : s₀ = u := h4
        subst h4
        rw [hS0 w hw]; exact ite_eq_left rfl
      · show A u w = S u w
        rw [show A u w = l (ψ u, ψ w) from ite_eq_right (ne_of_gt h4)]
        exact hlS w hw (u, w) ⟨⟨h4, h1.2⟩, hw, h3⟩
    refine ⟨hS.1.congr hAS, fun p hp => ?_⟩
    have := hS.2 p hp
    rw [show A p.1 p.2 = S p.1 p.2 from hAS hp]; exact this
  · have h1 := hψp u hu h0u
    have h2 := l4 _ h1.1
    rw [ite_eq_right (not_lt.2 hx.le), add_zero, h1.2] at h2
    have h3 : A u = fun w => l (ψ u, ψ w) := funext fun w => ite_eq_right (ne_of_gt h0u)
    rw [h3]
    exact h2.comp hψl

end IGBlueprint.Lib.N27_6Fin
