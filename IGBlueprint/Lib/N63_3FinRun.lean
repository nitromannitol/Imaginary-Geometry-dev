import IGBlueprint.Lib.N63_3FinWal

/-!
# Node 63.3: two curves with one start

`Agr f g a b c d φ`: on `[a, b]` the curve `f` runs through the curve `g` with the clock `φ`, from the time `c` to the time `d`.
`Inc`, `Out`: agreement just before and just after a pair of times. `run_all`: if every agreement which contains a given first one goes on,
the two curves agree up to their ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_3Fin

variable {α : Type} {f g h : ℝ → α} {a b c d e l T t u : ℝ} {φ ψ : ℝ → ℝ}

structure Agr (f g : ℝ → α) (a b c d : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Icc a b)
  mono : StrictMonoOn φ (Icc a b)
  lo : φ a = c
  hi : φ b = d
  eq : ∀ r ∈ Icc a b, f r = g (φ r)

/-- Agreement before the times `T`, `t`. -/
def Inc (f g : ℝ → α) (T t : ℝ) : Prop := ∃ T₀ < T, ∃ t₀ φ, Agr f g T₀ T t₀ t φ

/-- Agreement after the times `T`, `t`. -/
def Out (f g : ℝ → α) (T t : ℝ) : Prop := ∃ T₁ > T, ∃ t₁ φ, Agr f g T T₁ t t₁ φ

namespace Agr

theorem maps (H : Agr f g a b c d φ) (hab : a ≤ b) : MapsTo φ (Icc a b) (Icc c d) := fun r hr => by
  rw [← H.lo, ← H.hi]
  exact ⟨H.mono.monotoneOn ⟨le_rfl, hab⟩ hr hr.1, H.mono.monotoneOn hr ⟨hab, le_rfl⟩ hr.2⟩

theorem lt (H : Agr f g a b c d φ) (hab : a < b) : c < d := by
  rw [← H.lo, ← H.hi]; exact H.mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

theorem onto (H : Agr f g a b c d φ) (hab : a ≤ b) {y : ℝ} (hy : y ∈ Icc c d) : ∃ r ∈ Icc a b, φ r = y := by
  have h1 := intermediate_value_Icc hab H.cont
  rw [H.lo, H.hi] at h1
  exact h1 hy

/-- A part of an agreement. -/
theorem part (H : Agr f g a b c d φ) {r s : ℝ} (hr : a ≤ r) (hs : s ≤ b) : Agr f g r s (φ r) (φ s) φ :=
  have h1 : Icc r s ⊆ Icc a b := Icc_subset_Icc hr hs
  ⟨H.cont.mono h1, H.mono.mono h1, rfl, rfl, fun x hx => H.eq x (h1 hx)⟩

theorem trans (H : Agr f g a b c d φ) (hab : a ≤ b) (H' : Agr g h c d e l ψ) : Agr f h a b e l (ψ ∘ φ) :=
  ⟨H'.cont.comp H.cont (H.maps hab), H'.mono.comp H.mono (H.maps hab), by rw [Function.comp, H.lo, H'.lo],
    by rw [Function.comp, H.hi, H'.hi], fun r hr => (H.eq r hr).trans (H'.eq _ (H.maps hab hr))⟩

theorem symm (H : Agr f g a b c d φ) (hab : a ≤ b) : ∃ ψ, Agr g f c d a b ψ ∧ ∀ r ∈ Icc a b, ψ (φ r) = r := by
  set ψ := Function.invFunOn φ (Icc a b) with hψ
  have him : φ '' Icc a b = Icc c d := Subset.antisymm (H.maps hab).image_subset fun y hy => by
    obtain ⟨r, hr, h1⟩ := H.onto hab hy; exact ⟨r, hr, h1⟩
  have h1 : ∀ r ∈ Icc a b, ψ (φ r) = r := fun r hr => H.mono.injOn.leftInvOn_invFunOn hr
  have h2 : ∀ y ∈ Icc c d, ψ y ∈ Icc a b ∧ φ (ψ y) = y := fun y hy => by
    rw [← him] at hy; exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hcd : c ≤ d := (H.maps hab ⟨le_rfl, hab⟩).1.trans (H.maps hab ⟨le_rfl, hab⟩).2
  have hm : StrictMonoOn ψ (Icc c d) := fun y hy y' hy' hlt => by
    by_contra hn
    have := H.mono.monotoneOn (h2 y' hy').1 (h2 y hy).1 (not_lt.1 hn)
    rw [(h2 y hy).2, (h2 y' hy').2] at this
    exact absurd hlt (not_lt.2 this)
  refine ⟨ψ, ⟨?_, hm, by rw [← H.lo]; exact h1 a ⟨le_rfl, hab⟩, by rw [← H.hi]; exact h1 b ⟨hab, le_rfl⟩, fun y hy => ?_⟩, h1⟩
  · refine continuousOn_iff_isClosed.2 fun F hF => ⟨φ '' (Icc a b ∩ F), ((isCompact_Icc.inter_right hF).image_of_continuousOn
      (H.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨⟨ψ y, ⟨(h2 y h4).1, h3⟩, (h2 y h4).2⟩, h4⟩
    · rintro ⟨⟨r, ⟨h3, h4⟩, rfl⟩, h5⟩; exact ⟨by show ψ (φ r) ∈ F; rwa [h1 r h3], h5⟩
  · rw [H.eq _ (h2 y hy).1, (h2 y hy).2]

/-- Two agreements in succession. -/
theorem join (H : Agr f g a b c d φ) (H' : Agr f g b e d l ψ) (hab : a ≤ b) (hbe : b ≤ e) :
    Agr f g a e c l (fun r => if r ≤ b then φ r else ψ r) := by
  have e1 : ∀ r ≤ b, (if r ≤ b then φ r else ψ r) = φ r := fun r hr => ite_eq_left hr
  have e2 : ∀ r, b ≤ r → (if r ≤ b then φ r else ψ r) = ψ r := fun r hr => by
    split_ifs with h1
    · rw [le_antisymm h1 hr, H.hi, H'.lo]
    · rfl
  have hU : Icc a e = Icc a b ∪ Icc b e := (Icc_union_Icc_eq_Icc hab hbe).symm
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [hU]
    exact ContinuousOn.union_of_isClosed (H.cont.congr fun r hr => e1 r hr.2) (H'.cont.congr fun r hr => e2 r hr.1) isClosed_Icc isClosed_Icc
  · intro r hr s hs hrs
    rcases le_total s b with h1 | h1
    · simp only [e1 r (hrs.le.trans h1), e1 s h1]; exact H.mono ⟨hr.1, hrs.le.trans h1⟩ ⟨hs.1, h1⟩ hrs
    · rcases le_total b r with h2 | h2
      · simp only [e2 r h2, e2 s h1]; exact H'.mono ⟨h2, hr.2⟩ ⟨h1, hs.2⟩ hrs
      · simp only [e1 r h2, e2 s h1]
        have h3 : φ r ≤ d := (H.maps hab ⟨hr.1, h2⟩).2
        have h4 : d ≤ ψ s := (H'.maps hbe ⟨h1, hs.2⟩).1
        rcases h2.lt_or_eq with h5 | h5
        · have h6 := H.mono ⟨hr.1, h2⟩ ⟨hab, le_rfl⟩ h5
          rw [H.hi] at h6; exact h6.trans_le h4
        · subst h5
          have h6 := H'.mono ⟨le_rfl, hbe⟩ ⟨h1, hs.2⟩ hrs
          rw [H'.lo] at h6; exact h3.trans_lt h6
  · rw [e1 a hab, H.lo]
  · rw [e2 e hbe, H'.hi]
  · rcases le_total r b with h1 | h1
    · simp only [e1 r h1]; exact H.eq r ⟨hr.1, h1⟩
    · simp only [e2 r h1]; exact H'.eq r ⟨h1, hr.2⟩

end Agr

theorem Inc.symm (H : Inc f g T t) : Inc g f t T := by
  obtain ⟨T₀, h0, t₀, φ, H⟩ := H
  obtain ⟨ψ, h1, -⟩ := H.symm h0.le
  exact ⟨t₀, H.lt h0, T₀, ψ, h1⟩

theorem Out.symm (H : Out f g T t) : Out g f t T := by
  obtain ⟨T₁, h0, t₁, φ, H⟩ := H
  obtain ⟨ψ, h1, -⟩ := H.symm h0.le
  exact ⟨t₁, H.lt h0, T₁, ψ, h1⟩

theorem Inc.trans (H : Inc f g T t) (H' : Inc g h t u) : Inc f h T u := by
  obtain ⟨T₀, h0, t₀, φ, H⟩ := H
  obtain ⟨s₀, h1, u₀, ψ, H'⟩ := H'
  obtain ⟨r, hr, h2⟩ := H.onto h0.le (y := max t₀ s₀) ⟨le_max_left _ _, max_le (H.lt h0).le h1.le⟩
  have h3 : r < T := lt_of_le_of_ne hr.2 fun he => by
    rw [he, H.hi] at h2; exact (max_lt (H.lt h0) h1).ne' h2
  have h4 := H.part hr.1 le_rfl
  rw [h2, H.hi] at h4
  have h5 := H'.part (le_max_right t₀ s₀) le_rfl
  rw [H'.hi] at h5
  exact ⟨r, h3, _, _, h4.trans h3.le h5⟩

theorem Out.trans (H : Out f g T t) (H' : Out g h t u) : Out f h T u := by
  obtain ⟨T₁, h0, t₁, φ, H⟩ := H
  obtain ⟨s₁, h1, u₁, ψ, H'⟩ := H'
  obtain ⟨r, hr, h2⟩ := H.onto h0.le (y := min t₁ s₁) ⟨le_min (H.lt h0).le h1.le, min_le_left _ _⟩
  have h3 : T < r := lt_of_le_of_ne hr.1 fun he => by
    rw [← he, H.lo] at h2; exact (lt_min (H.lt h0) h1).ne h2
  have h4 := H.part le_rfl hr.2
  rw [h2, H.lo] at h4
  have h5 := H'.part le_rfl (min_le_right t₁ s₁)
  rw [H'.lo] at h5
  exact ⟨r, h3, _, _, h4.trans h3.le h5⟩

theorem Inc.eq (H : Inc f g T t) : f T = g t := by
  obtain ⟨T₀, h0, t₀, φ, H⟩ := H
  rw [H.eq T ⟨h0.le, le_rfl⟩, H.hi]

theorem Out.eq (H : Out f g T t) : f T = g t := by
  obtain ⟨T₁, h0, t₁, φ, H⟩ := H
  rw [H.eq T ⟨le_rfl, h0.le⟩, H.lo]

/-- An agreement which goes on. -/
theorem Agr.extend (H : Agr f g a T c t φ) (haT : a ≤ T) (H' : Out f g T t) : ∃ T₁ > T, ∃ t₁ ψ, Agr f g a T₁ c t₁ ψ ∧ EqOn ψ φ (Icc a T) := by
  obtain ⟨T₁, h0, t₁, ψ, H'⟩ := H'
  exact ⟨T₁, h0, t₁, _, H.join H' haT h0.le, fun r hr => ite_eq_left hr.2⟩

/-- **Agreement up to the ends.** -/
theorem run_all [TopologicalSpace α] [T2Space α] {S R : ℝ} (hf : ContinuousOn f (Icc a R)) (hg : ContinuousOn g (Icc c S)) {T₀ t₀ : ℝ} {φ₀ : ℝ → ℝ}
    (h0 : a ≤ T₀) (h1 : T₀ ≤ R) (hS : t₀ ≤ S) (H₀ : Agr f g a T₀ c t₀ φ₀)
    (hstep : ∀ T ∈ Ico T₀ R, ∀ t < S, ∀ φ, Agr f g a T c t φ → EqOn φ φ₀ (Icc a T₀) → Out f g T t)
    (he1 : ∀ T ∈ Icc T₀ R, f T = g S → T = R) (he2 : ∀ t ∈ Icc t₀ S, g t = f R → t = S) :
    ∃ φ, Agr f g a R c S φ ∧ EqOn φ φ₀ (Icc a T₀) := by
  -- the pairs
  let P : Set (ℝ × (ℝ → ℝ)) := {p | p.1 ∈ Icc T₀ R ∧ Agr f g a p.1 c (p.2 p.1) p.2 ∧ p.2 p.1 ≤ S ∧ EqOn p.2 φ₀ (Icc a T₀)}
  let le' : ℝ × (ℝ → ℝ) → ℝ × (ℝ → ℝ) → Prop := fun p q => p.1 ≤ q.1 ∧ EqOn q.2 p.2 (Icc a p.1)
  have hrefl : ∀ p, le' p p := fun p => ⟨le_rfl, fun _ _ => rfl⟩
  have : Std.Refl le' := ⟨hrefl⟩
  have htr : ∀ p q r, le' p q → le' q r → le' p r := fun p q r h2 h3 =>
    ⟨h2.1.trans h3.1, fun x hx => (h3.2 ⟨hx.1, hx.2.trans h2.1⟩).trans (h2.2 hx)⟩
  have hne : (T₀, φ₀) ∈ P := ⟨⟨le_rfl, h1⟩, by show Agr f g a T₀ c (φ₀ T₀) φ₀; rw [H₀.hi]; exact H₀, by show φ₀ T₀ ≤ S; rw [H₀.hi]; exact hS, fun _ _ => rfl⟩
  have hchain : ∀ C ⊆ P, IsChain le' C → C.Nonempty → ∃ q ∈ P, ∀ p ∈ C, le' p q := by
    intro C hC hch hCn
    by_cases hmax : ∃ q ∈ C, ∀ p ∈ C, p.1 ≤ q.1
    · obtain ⟨q, hq, h2⟩ := hmax
      refine ⟨q, hC hq, fun p hp => ?_⟩
      rcases hch.total hp hq with h3 | h3
      · exact h3
      · exact ⟨h2 p hp, fun x hx => (h3.2 ⟨hx.1, hx.2.trans (h2 p hp)⟩).symm⟩
    · push Not at hmax
      set I := Prod.fst '' C with hI
      have hIn : I.Nonempty := hCn.image _
      have hIb : BddAbove I := ⟨R, by rintro _ ⟨p, hp, rfl⟩; exact (hC hp).1.2⟩
      set T := sSup I with hT
      have hlt : ∀ p ∈ C, p.1 < T := fun p hp => by
        obtain ⟨q, hq, h2⟩ := hmax p hp
        exact h2.trans_le (le_csSup hIb ⟨q, hq, rfl⟩)
      have hex : ∀ x < T, ∃ p ∈ C, x < p.1 := fun x hx => by
        obtain ⟨_, ⟨p, hp, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hIn hx
        exact ⟨p, hp, h2⟩
      choose! cc hc1 hc2 using hex
      let ψ : ℝ → ℝ := fun x => (cc x).2 x
      have hψ : ∀ p ∈ C, ∀ x ∈ Icc a p.1, ψ x = p.2 x := fun p hp x hx => by
        have hx' := hx.2.trans_lt (hlt p hp)
        rcases hch.total (hc1 x hx') hp with h3 | h3
        · exact (h3.2 ⟨hx.1, (hc2 x hx').le⟩).symm
        · exact h3.2 hx
      have hψS : ∀ x ∈ Ico a T, ψ x ≤ S := fun x hx => by
        have h3 := hC (hc1 x hx.2)
        exact (h3.2.1.mono.monotoneOn ⟨hx.1, (hc2 x hx.2).le⟩ ⟨hx.1.trans (hc2 x hx.2).le, le_rfl⟩ (hc2 x hx.2).le).trans h3.2.2.1
      have hψm : StrictMonoOn ψ (Ico a T) := fun x hx y hy hxy => by
        have h3 := hC (hc1 y hy.2)
        rw [hψ _ (hc1 y hy.2) x ⟨hx.1, hxy.le.trans (hc2 y hy.2).le⟩]
        exact h3.2.1.mono ⟨hx.1, hxy.le.trans (hc2 y hy.2).le⟩ ⟨hy.1, (hc2 y hy.2).le⟩ hxy
      obtain ⟨p₀, hp₀⟩ := hCn
      have hT0 : a < T := (h0.trans (hC hp₀).1.1).trans_lt (hlt p₀ hp₀)
      have hT1 : T ≤ R := csSup_le hIn (by rintro _ ⟨p, hp, rfl⟩; exact (hC hp).1.2)
      set m := sSup (ψ '' Ico a T) with hm
      have hbd : BddAbove (ψ '' Ico a T) := ⟨S, by rintro _ ⟨x, hx, rfl⟩; exact hψS x hx⟩
      have hnem : (ψ '' Ico a T).Nonempty := ⟨_, a, ⟨le_rfl, hT0⟩, rfl⟩
      have hle : ∀ x ∈ Ico a T, ψ x < m := fun x hx => by
        obtain ⟨y, hy, hy'⟩ := exists_between hx.2
        exact (hψm hx ⟨hx.1.trans hy.le, hy'⟩ hy).trans_le (le_csSup hbd ⟨y, ⟨hx.1.trans hy.le, hy'⟩, rfl⟩)
      have hlim : Tendsto ψ (𝓝[<] T) (𝓝 m) := by
        rw [tendsto_order]
        refine ⟨fun α ha => ?_, fun α ha => ?_⟩
        · obtain ⟨_, ⟨x, hx, rfl⟩, h3⟩ := exists_lt_of_lt_csSup hnem ha
          filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
          exact h3.trans (hψm hx ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1)
        · filter_upwards [Ioo_mem_nhdsLT hT0] with y hy
          exact (hle y ⟨hy.1.le, hy.2⟩).trans ha
      let χ : ℝ → ℝ := fun x => if x < T then ψ x else m
      have hχ : ∀ x < T, χ x = ψ x := fun x hx => ite_eq_left hx
      have hχT : χ T = m := ite_eq_right (lt_irrefl T)
      have hχp : ∀ p ∈ C, ∀ x ∈ Icc a p.1, χ x = p.2 x := fun p hp x hx => (hχ x (hx.2.trans_lt (hlt p hp))).trans (hψ p hp x hx)
      have hχl : Tendsto χ (𝓝[<] T) (𝓝 m) := hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hχ x hx).symm)
      refine ⟨(T, χ), ⟨⟨(hC hp₀).1.1.trans (hlt p₀ hp₀).le, hT1⟩, ⟨?_, ?_, ?_, rfl, ?_⟩, ?_, ?_⟩, fun p hp => ⟨(hlt p hp).le, hχp p hp⟩⟩
      · intro x hx
        rcases hx.2.lt_or_eq with h3 | h3
        · have h4 := hC (hc1 x h3)
          have h5 : Icc a (cc x).1 ∈ 𝓝[Icc a T] x := by
            refine mem_nhdsWithin.2 ⟨Iio (cc x).1, isOpen_Iio, hc2 x h3, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
          have h6 := h4.2.1.cont x ⟨hx.1, (hc2 x h3).le⟩
          refine (h6.congr (fun y hy => hχp _ (hc1 x h3) y hy) (hχp _ (hc1 x h3) x ⟨hx.1, (hc2 x h3).le⟩)).mono_of_mem_nhdsWithin h5
        · subst h3
          show ContinuousWithinAt χ (Icc a _) _
          rw [← Ico_insert_right hT0.le, continuousWithinAt_insert_self]
          show Tendsto χ _ (𝓝 (χ T))
          rw [hχT]
          exact hχl.mono_left (nhdsWithin_mono _ fun y hy => hy.2)
      · intro x hx y hy hxy
        rcases hy.2.lt_or_eq with h3 | h3
        · show χ x < χ y
          rw [hχ x (hxy.trans h3), hχ y h3]; exact hψm ⟨hx.1, hxy.trans h3⟩ ⟨hy.1, h3⟩ hxy
        · show χ x < χ y
          have h4 : x < T := lt_of_lt_of_eq hxy h3
          rw [hχ x h4, show y = T from h3, hχT]; exact hle x ⟨hx.1, h4⟩
      · show χ a = c
        rw [hχp p₀ hp₀ a ⟨le_rfl, h0.trans (hC hp₀).1.1⟩]; exact (hC hp₀).2.1.lo
      · intro x hx
        rcases hx.2.lt_or_eq with h3 | h3
        · show f x = g (χ x)
          rw [hχp _ (hc1 x h3) x ⟨hx.1, (hc2 x h3).le⟩]
          exact (hC (hc1 x h3)).2.1.eq x ⟨hx.1, (hc2 x h3).le⟩
        · show f x = g (χ x)
          rw [h3]
          have hmS : m ≤ S := csSup_le hnem (by rintro _ ⟨x, hx, rfl⟩; exact hψS x hx)
          have hψa : ψ a = c := by rw [hψ p₀ hp₀ a ⟨le_rfl, h0.trans (hC hp₀).1.1⟩]; exact (hC hp₀).2.1.lo
          have hcm : c ≤ m := hψa ▸ (hle a ⟨le_rfl, hT0⟩).le
          have hχin : ∀ᶠ y in 𝓝[<] T, χ y ∈ Icc c S := by
            filter_upwards [Ioo_mem_nhdsLT hT0] with y hy
            rw [hχ y hy.2]
            exact ⟨hψa ▸ hψm.monotoneOn ⟨le_rfl, hT0⟩ ⟨hy.1.le, hy.2⟩ hy.1.le, hψS y ⟨hy.1.le, hy.2⟩⟩
          have h4 : Tendsto f (𝓝[<] T) (𝓝 (f T)) := ((hf T ⟨hT0.le, hT1⟩).mono_left (nhdsWithin_le_iff.2 (by filter_upwards [Ioo_mem_nhdsLT hT0] with y hy using ⟨hy.1.le, hy.2.le.trans hT1⟩)))
          have h5 : Tendsto (fun y => g (χ y)) (𝓝[<] T) (𝓝 (g (χ T))) := by rw [hχT]; exact Tendsto.comp (show Tendsto g (𝓝[Icc c S] m) (𝓝 (g m)) from hg m ⟨hcm, hmS⟩) (tendsto_nhdsWithin_iff.2 ⟨hχl, hχin⟩)
          refine tendsto_nhds_unique h4 (h5.congr' ?_)
          filter_upwards [Ioo_mem_nhdsLT hT0] with y hy
          rw [hχp _ (hc1 y hy.2) y ⟨hy.1.le, (hc2 y hy.2).le⟩]
          exact ((hC (hc1 y hy.2)).2.1.eq y ⟨hy.1.le, (hc2 y hy.2).le⟩).symm
      · show χ T ≤ S
        rw [hχT]; exact csSup_le hnem (by rintro _ ⟨x, hx, rfl⟩; exact hψS x hx)
      · intro x hx
        show χ x = φ₀ x
        rw [hχp p₀ hp₀ x ⟨hx.1, hx.2.trans (hC hp₀).1.1⟩]
        exact (hC hp₀).2.2.2 hx
  obtain ⟨⟨T, φ⟩, hp, hm⟩ : ∃ m ∈ P, ∀ q ∈ P, le' m q → le' q m := by
    have h2 := exists_maximal_of_chains_bounded (α := P) (r := fun p q => le' p.1 q.1) (fun C hC => by
      rcases C.eq_empty_or_nonempty with rfl | hCn
      · exact ⟨⟨_, hne⟩, fun x ha => absurd ha (by simp)⟩
      · obtain ⟨q, hq, h3⟩ := hchain (Subtype.val '' C) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
          (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy; exact hC hx hy fun h => hxy (h ▸ rfl)) (hCn.image _)
        exact ⟨⟨q, hq⟩, fun x ha => h3 _ ⟨x, ha, rfl⟩⟩) (fun {x y z} h3 h4 => htr _ _ _ h3 h4)
    obtain ⟨m, hm⟩ := h2
    exact ⟨m.1, m.2, fun q hq h3 => hm ⟨q, hq⟩ h3⟩
  obtain ⟨hT, hA, hle, hE⟩ := hp
  dsimp only at hT hA hle hE
  have hT0 : a ≤ T := h0.trans hT.1
  have hend : T = R ∨ φ T = S := by
    by_contra hn
    push Not at hn
    have hT1 : T < R := lt_of_le_of_ne hT.2 hn.1
    have ht1 : φ T < S := lt_of_le_of_ne hle hn.2
    obtain ⟨T₁, h3, t₁, ψ, h4, h5⟩ := hA.extend hT0 (hstep T ⟨hT.1, hT1⟩ _ ht1 φ hA hE)
    -- a smaller extension which stays below the ends
    have h6 : ψ T = φ T := h5 ⟨hT0, le_rfl⟩
    have hc := h4.cont T ⟨hT0, h3.le⟩
    have h7 : ∀ᶠ x in 𝓝[Icc a T₁] T, ψ x < S := hc.eventually (gt_mem_nhds (by rw [h6]; exact ht1))
    obtain ⟨T₂, h8, h9, h10⟩ : ∃ T₂ > T, T₂ ≤ min T₁ R ∧ ψ T₂ < S := by
      have h8 : 𝓝[Ioc T (min T₁ R)] T ≤ 𝓝[Icc a T₁] T := nhdsWithin_mono _ fun x hx => ⟨hT0.trans hx.1.le, hx.2.trans (min_le_left _ _)⟩
      have h9 : (𝓝[Ioc T (min T₁ R)] T).NeBot := left_nhdsWithin_Ioc_neBot (lt_min h3 hT1)
      obtain ⟨x, h10, h11⟩ := ((show ∀ᶠ x in 𝓝[Ioc T (min T₁ R)] T, ψ x < S from h8 h7).and self_mem_nhdsWithin).exists
      exact ⟨x, h11.1, h11.2, h10⟩
    have h11 := h4.part le_rfl (h9.trans (min_le_left _ _))
    rw [h4.lo] at h11
    have h12 : (T₂, ψ) ∈ P := ⟨⟨hT.1.trans h8.le, h9.trans (min_le_right _ _)⟩, h11, h10.le,
      fun x hx => (h5 ⟨hx.1, hx.2.trans hT.1⟩).trans (hE hx)⟩
    have h13 := hm _ h12 ⟨h8.le, h5⟩
    exact absurd h13.1 (not_le.2 h8)
  have hTT : f T = g (φ T) := hA.eq T ⟨hT0, le_rfl⟩
  have hφ : t₀ ≤ φ T := by
    have h3 := hA.mono.monotoneOn ⟨h0, hT.1⟩ ⟨hT0, le_rfl⟩ hT.1
    rwa [hE ⟨h0, le_rfl⟩, H₀.hi] at h3
  have h3 : T = R ∧ φ T = S := by
    rcases hend with h3 | h3
    · exact ⟨h3, he2 _ ⟨hφ, hle⟩ (by rw [← hTT, h3])⟩
    · exact ⟨he1 _ hT (by rw [hTT, h3]), h3⟩
  exact ⟨φ, by rw [h3.2] at hA; rw [h3.1] at hA; exact hA, hE⟩

end IGBlueprint.Lib.N63_3Fin
