import IGBlueprint.Lib.N50_2FinZFlo

/-!
# Node 50.2, step `LastStep`: each driver has a passive separator

`exists_passive`: for each continuous driver on the line there is a separator which is passive at all times. On a finite set of times it is
built step by step (`exists_mesh`); an ultrafilter limit over the finite sets of times gives all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib

variable {U : ℝ → ℝ} {s t : ℝ}

/-- The images of the old angles from the set `I`. -/
def Img (U : ℝ → ℝ) (s t : ℝ) (I : Set ℝ) : Set ℝ := {y | ∃ x ∈ I, Old U s t x y}

theorem Old.range (hst : s ≤ t) {x y : ℝ} (h' : Old U s t x y) : y ∈ Ioo 0 (2 * π) := by
  obtain ⟨g, -, h2, h3⟩ := h'
  have := (h3 t ⟨hst, le_rfl⟩).1
  rw [h2] at this; exact this

theorem Old.mem (hst : s ≤ t) {x y : ℝ} (h' : Old U s t x y) : y ∈ Icc 0 (2 * π) := by
  have := Old.range hst h'
  exact ⟨this.1.le, this.2.le⟩

/-- The images form an interval. -/
theorem img_conn (hU : Continuous U) (hst : s ≤ t) : (Img U s t univ).OrdConnected := by
  refine ⟨?_⟩
  rintro y₁ ⟨x₁, -, h₁⟩ y₂ ⟨x₂, -, h₂⟩ y hy
  rcases le_or_gt x₁ x₂ with hx | hx
  · choose! f hf using fun (x : ℝ) (hx : x ∈ Icc x₁ x₂) => h₁.conv hU hst h₂ hx
    have hc : ContinuousOn f (Icc x₁ x₂) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
      rw [NNReal.coe_one, one_mul]
      exact (hf a ha).contr hU hst (hf b hb)
    have e1 : f x₁ = y₁ := le_antisymm ((hf _ ⟨le_rfl, hx⟩).mono hU hst h₁ le_rfl) (h₁.mono hU hst (hf _ ⟨le_rfl, hx⟩) le_rfl)
    have e2 : f x₂ = y₂ := le_antisymm ((hf _ ⟨hx, le_rfl⟩).mono hU hst h₂ le_rfl) (h₂.mono hU hst (hf _ ⟨hx, le_rfl⟩) le_rfl)
    obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc hx hc (by rw [e1, e2]; exact hy)
    exact ⟨x, trivial, hx2 ▸ hf x hx1⟩
  · have := h₂.lt hU hst h₁ hx
    linarith [hy.1, hy.2]

/-- **One step**: the position of the cut `c` after the step from `s` to `t`. -/
theorem exists_step (hU : Continuous U) (hst : s ≤ t) {c : ℝ} (hc : c ∈ Icc 0 (2 * π)) : ∃ d ∈ Icc 0 (2 * π),
    (∀ x y, Old U s t x y → (x ≤ c → y ≤ d) ∧ (c ≤ x → d ≤ y)) ∧
    ∀ I : Set ℝ, I.OrdConnected → c ∈ closure I → (Img U s t I).Nonempty → d ∈ closure (Img U s t I) := by
  by_cases h0 : ∃ y, Old U s t c y
  · obtain ⟨d, hd⟩ := h0
    refine ⟨d, hd.mem hst, fun x y h => ⟨fun hx => h.mono hU hst hd hx, fun hx => hd.mono hU hst h hx⟩, fun I _ hcI _ => ?_⟩
    obtain ⟨δ, hδ, hn⟩ := hd.near hU hst
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 hcI (min ε δ) (lt_min hε hδ)
    rw [dist_comm, Real.dist_eq] at hxd
    obtain ⟨y, hy⟩ := hn x (hxd.le.trans (min_le_right _ _))
    refine ⟨y, ⟨x, hx, hy⟩, ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (hy.contr hU hst hd).trans_lt (hxd.trans_le (min_le_left _ _))
  by_cases h1 : ∃ x y, Old U s t x y
  swap
  · refine ⟨c, hc, fun x y h => absurd ⟨x, y, h⟩ h1, ?_⟩
    rintro I - - ⟨y, x, -, h⟩
    exact absurd ⟨x, y, h⟩ h1
  obtain ⟨a, b, hab⟩ := h1
  have hbd : ∀ y ∈ Img U s t univ, y ∈ Icc 0 (2 * π) := by rintro y ⟨x, -, h⟩; exact h.mem hst
  have hBA : BddAbove (Img U s t univ) := ⟨2 * π, fun y hy => (hbd y hy).2⟩
  have hBB : BddBelow (Img U s t univ) := ⟨0, fun y hy => (hbd y hy).1⟩
  have hbS : b ∈ Img U s t univ := ⟨a, trivial, hab⟩
  rcases lt_or_ge a c with hac | hac
  · have hlt : ∀ x y, Old U s t x y → x < c := fun x y h => by
      by_contra hx
      exact h0 (hab.conv hU hst h ⟨hac.le, not_lt.1 hx⟩)
    refine ⟨sSup (Img U s t univ), ⟨(hbd b hbS).1.trans (le_csSup hBA hbS), csSup_le ⟨b, hbS⟩ fun y hy => (hbd y hy).2⟩,
      fun x y h => ⟨fun _ => le_csSup hBA ⟨x, trivial, h⟩, fun hx => absurd (hlt x y h) (not_lt.2 hx)⟩, fun I hI hcI hne => ?_⟩
    obtain ⟨y₀, x₀, hx₀, h₀⟩ := hne
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, ⟨x, -, hxy⟩, hy⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ (show sSup (Img U s t univ) - ε < _ by linarith)
    have hm : ∀ x₁, x₀ ≤ x₁ → x₁ < c → x₁ ∈ I := fun x₁ h2 h3 => by
      obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hcI (c - x₁) (by linarith)
      rw [Real.dist_eq] at hzd
      exact hI.out hx₀ hz ⟨h2, by linarith [le_abs_self (c - z)]⟩
    have fin : ∀ x₁ y₁, x₀ ≤ x₁ → Old U s t x₁ y₁ → y ≤ y₁ → ∃ b ∈ Img U s t I, dist (sSup (Img U s t univ)) b < ε := fun x₁ y₁ h2 h3 h4 => by
      refine ⟨y₁, ⟨x₁, hm x₁ h2 (hlt _ _ h3), h3⟩, ?_⟩
      have := le_csSup hBA (show y₁ ∈ Img U s t univ from ⟨x₁, trivial, h3⟩)
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    rcases le_total x x₀ with h | h
    · exact fin x₀ y₀ le_rfl h₀ (hxy.mono hU hst h₀ h)
    · exact fin x y h hxy le_rfl
  · have hac : c < a := lt_of_le_of_ne hac fun h => h0 ⟨b, h ▸ hab⟩
    have hlt : ∀ x y, Old U s t x y → c < x := fun x y h => by
      by_contra hx
      exact h0 (h.conv hU hst hab ⟨not_lt.1 hx, hac.le⟩)
    refine ⟨sInf (Img U s t univ), ⟨le_csInf ⟨b, hbS⟩ fun y hy => (hbd y hy).1, (csInf_le hBB hbS).trans (hbd b hbS).2⟩,
      fun x y h => ⟨fun hx => absurd (hlt x y h) (not_lt.2 hx), fun _ => csInf_le hBB ⟨x, trivial, h⟩⟩, fun I hI hcI hne => ?_⟩
    obtain ⟨y₀, x₀, hx₀, h₀⟩ := hne
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, ⟨x, -, hxy⟩, hy⟩ := exists_lt_of_csInf_lt ⟨b, hbS⟩ (show _ < sInf (Img U s t univ) + ε by linarith)
    have hm : ∀ x₁, x₁ ≤ x₀ → c < x₁ → x₁ ∈ I := fun x₁ h2 h3 => by
      obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hcI (x₁ - c) (by linarith)
      rw [Real.dist_eq] at hzd
      exact hI.out hz hx₀ ⟨by linarith [neg_abs_le (c - z)], h2⟩
    have fin : ∀ x₁ y₁, x₁ ≤ x₀ → Old U s t x₁ y₁ → y₁ ≤ y → ∃ b ∈ Img U s t I, dist (sInf (Img U s t univ)) b < ε := fun x₁ y₁ h2 h3 h4 => by
      refine ⟨y₁, ⟨x₁, hm x₁ h2 (hlt _ _ h3), h3⟩, ?_⟩
      have := csInf_le hBB (show y₁ ∈ Img U s t univ from ⟨x₁, trivial, h3⟩)
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    rcases le_total x₀ x with h | h
    · exact fin x₀ y₀ le_rfl h₀ (h₀.mono hU hst hxy h)
    · exact fin x y h hxy le_rfl

/-- The cut `c` is passive at the times of `F`, in the weak form. -/
structure Msh (U : ℝ → ℝ) (F : Set ℝ) (c : ℝ → ℝ) : Prop where
  mem : ∀ t, c t ∈ Icc 0 (2 * π)
  coh : ∀ s ∈ F, ∀ t ∈ F, s < t → ∀ x y, Old U s t x y → (x ≤ c s → y ≤ c t) ∧ (c s ≤ x → c t ≤ y)
  clo : ∀ s ∈ F, ∀ t ∈ F, s < t → (Img U s t univ).Nonempty → c t ∈ closure (Img U s t univ)

theorem exists_mesh (hU : Continuous U) (F : Finset ℝ) : ∃ c, Msh U F c := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, by simp, by simp⟩
  | insert a F ha ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨c, h1, ?_, ?_⟩ <;>
      · intro s hs t ht hst
        simp only [insert_empty_eq, Finset.coe_singleton, mem_singleton_iff] at hs ht
        exact absurd hst (by rw [hs, ht]; exact lt_irrefl _)
    set b := F.max' hne
    have hbF : b ∈ F := F.max'_mem hne
    have hba : b ≤ a := (ha b hbF).le
    obtain ⟨d, d1, d2, d3⟩ := exists_step hU hba (h1 b)
    have ea : Function.update c a d a = d := Function.update_self _ _ _
    have en : ∀ s ∈ F, Function.update c a d s = c s := fun s hs => Function.update_of_ne (ha s hs).ne _ _
    refine ⟨Function.update c a d, fun t => ?_, ?_, ?_⟩
    · by_cases h : t = a
      · rw [h, ea]; exact d1
      · rw [Function.update_of_ne h]; exact h1 t
    · intro s hs t ht hst x y h
      rw [Finset.coe_insert] at hs ht
      rcases ht with rfl | ht
      · have hs : s ∈ F := hs.resolve_left hst.ne
        rw [ea, en s hs]
        rcases (F.le_max' s hs).eq_or_lt with e | hsb
        · rw [show s = b from e] at h ⊢; exact d2 x y h
        · obtain ⟨z, z1, z2⟩ := h.cut hsb.le hba
          have k := h2 s hs b hbF hsb x z z1
          exact ⟨fun hx => (d2 z y z2).1 (k.1 hx), fun hx => (d2 z y z2).2 (k.2 hx)⟩
      · have hs : s ∈ F := hs.resolve_left fun e => absurd (ha t ht) (not_lt.2 (e ▸ hst.le))
        rw [en s hs, en t ht]; exact h2 s hs t ht hst x y h
    · intro s hs t ht hst hn
      rw [Finset.coe_insert] at hs ht
      rcases ht with rfl | ht
      · have hs : s ∈ F := hs.resolve_left hst.ne
        rw [ea]
        rcases (F.le_max' s hs).eq_or_lt with e | hsb
        · rw [show s = b from e] at hn ⊢
          exact d3 univ ordConnected_univ (by simp) hn
        · obtain ⟨y, x, -, h⟩ := hn
          obtain ⟨z, z1, z2⟩ := h.cut hsb.le hba
          refine closure_mono ?_ (d3 _ (img_conn hU hsb.le) (h3 s hs b hbF hsb ⟨z, x, trivial, z1⟩) ⟨y, z, ⟨x, trivial, z1⟩, z2⟩)
          rintro w ⟨v, ⟨r, -, h4⟩, h5⟩
          exact ⟨r, trivial, h4.join h5 hsb.le hba⟩
      · have hs : s ∈ F := hs.resolve_left fun e => absurd (ha t ht) (not_lt.2 (e ▸ hst.le))
        rw [en t ht]; exact h3 s hs t ht hst hn

/-- **The weak form at all times.** -/
theorem exists_all (hU : Continuous U) : ∃ c, Msh U univ c := by
  choose c hc using exists_mesh hU
  let 𝒰 : Ultrafilter (Finset ℝ) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset ℝ)) ≤ atTop := Ultrafilter.of_le _
  have hev : ∀ s : ℝ, ∀ᶠ F in (𝒰 : Filter (Finset ℝ)), s ∈ F := fun s =>
    h𝒰 ((eventually_ge_atTop {s}).mono fun F hF => hF (Finset.mem_singleton_self s))
  have hlim : ∀ t, ∃ d ∈ Icc 0 (2 * π), Tendsto (fun F => c F t) 𝒰 (𝓝 d) := fun t => by
    have h1 : ((𝒰.map fun F : Finset ℝ => c F t : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc 0 (2 * π)) :=
      le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun F : Finset ℝ => (hc F).mem t))
    exact isCompact_Icc.ultrafilter_le_nhds _ h1
  choose d hd1 hd2 using hlim
  refine ⟨d, hd1, fun s _ t _ hst x y h => ?_, fun s _ t _ hst hn => ?_⟩
  · obtain ⟨ε, hε, hnr⟩ := h.near hU hst.le
    constructor <;> intro hx
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      set r := min ε δ
      have hr : 0 < r := lt_min hε hδ
      obtain ⟨y', h'⟩ := hnr (x - r) (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [min_le_left ε δ])
      have h2 : y' ≤ d t := by
        refine ge_of_tendsto (hd2 t) ?_
        filter_upwards [hev s, hev t, (hd2 s).eventually (lt_mem_nhds (show x - r < d s by linarith))] with F f1 f2 f3
        exact ((hc F).coh s f1 t f2 hst _ _ h').1 f3.le
      have h3 := h.contr hU hst.le h'
      rw [show x - (x - r) = r by ring, abs_of_pos hr] at h3
      linarith [le_abs_self (y - y'), min_le_right ε δ]
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      set r := min ε δ
      have hr : 0 < r := lt_min hε hδ
      obtain ⟨y', h'⟩ := hnr (x + r) (by rw [abs_of_nonneg (by linarith)]; linarith [min_le_left ε δ])
      have h2 : d t ≤ y' := by
        refine le_of_tendsto (hd2 t) ?_
        filter_upwards [hev s, hev t, (hd2 s).eventually (gt_mem_nhds (show d s < x + r by linarith))] with F f1 f2 f3
        exact ((hc F).coh s f1 t f2 hst _ _ h').2 f3.le
      have h3 := h'.contr hU hst.le h
      rw [show x + r - x = r by ring, abs_of_pos hr] at h3
      linarith [le_abs_self (y' - y), min_le_right ε δ]
  · refine isClosed_closure.mem_of_tendsto (hd2 t) ?_
    filter_upwards [hev s, hev t] with F f1 f2
    exact (hc F).clo s f1 t f2 hst hn

/-- **Each driver has a passive separator.** -/
theorem exists_passive (hU : Continuous U) (η : ℝ → ℂ) : ∃ X : ℝ → ℝ, (∀ t, X t ∈ Icc 0 fullTurn) ∧ Continuous X ∧
    ∀ T, (⟨U, X, η⟩ : PlaneRay).passiveTo T := by
  obtain ⟨c, h1, h2, h3⟩ := exists_all hU
  let e : PlaneRay := ⟨U, fun t => fullTurn - c t, η⟩
  have hf : fullTurn = 2 * π := rfl
  have ec : ∀ t, e.cut t = c t := fun t => by show fullTurn - (fullTurn - c t) = _; ring
  have hX : ∀ t, e.X t ∈ Icc 0 fullTurn := fun t => ⟨by show 0 ≤ fullTurn - c t; rw [hf]; linarith [(h1 t).2], by
    show fullTurn - c t ≤ _; linarith [(h1 t).1]⟩
  have hp : ∀ T, e.passiveTo T := fun T => by
    refine ⟨fun s t hst _ x y h => ?_, fun s t hst _ hS => ⟨?_, fun y h => ?_⟩⟩
    · have h : Old U s t x y := h
      rw [ec, ec]
      obtain ⟨ε, hε, hn⟩ := h.near hU hst.le
      constructor <;> intro hx
      · set r := min ε (c s - x)
        have hr : 0 < r := lt_min hε (by linarith)
        obtain ⟨y', h'⟩ := hn (x + r) (by rw [abs_of_nonneg (by linarith)]; linarith [min_le_left ε (c s - x)])
        exact (h.lt hU hst.le h' (by linarith)).trans_le ((h2 s trivial t trivial hst _ _ h').1 (by linarith [min_le_right ε (c s - x)]))
      · set r := min ε (x - c s)
        have hr : 0 < r := lt_min hε (by linarith)
        obtain ⟨y', h'⟩ := hn (x - r) (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [min_le_left ε (x - c s)])
        exact ((h2 s trivial t trivial hst _ _ h').2 (by linarith [min_le_right ε (x - c s)])).trans_lt (h'.lt hU hst.le h (by linarith))
    · obtain ⟨y, x, h⟩ := hS
      rw [ec]
      refine closure_mono ?_ (h3 s trivial t trivial hst ⟨y, x, trivial, h⟩)
      rintro w ⟨v, -, h'⟩; exact ⟨v, h'⟩
    · have h : Old U s t (e.cut s) y := h
      rw [ec] at h ⊢
      have := h2 s trivial t trivial hst _ _ h
      exact le_antisymm (this.2 le_rfl) (this.1 le_rfl)
  refine ⟨e.X, hX, ?_, hp⟩
  rw [← continuousOn_univ]
  refine continuousOn_of_forall_continuousAt fun t _ => ?_
  exact (N22_1Fin.continuousOn_X (e := e) (T := t + 1) hU (fun t _ => hX t) (hp _).1).continuousAt (Iic_mem_nhds (by linarith))

end IGBlueprint.Lib.N50_2Fin.LastZ
