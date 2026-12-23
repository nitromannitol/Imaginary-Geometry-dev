import IGBlueprint.Lib.N47_2FinPieDefs
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 47.2, `PieceStep`: following curves

`Fol A γ R`: every stretch of `γ` in `A` is a stretch of one of the curves `R i`, up to a small part at the start, and this curve has not
met the stretch before. The property goes over to the normalized run (`fol_ofFun`), to joined curves (`fol_join`), to longer curves
(`fol_prefix`) and to images (`fol_map`). `fol_final`: the form of `PieceFresh`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)

local notation "𝕀" => unitInterval

variable {ι ι' : Type} {A : Set Sph} {γ : ℝ → Sph} {R : ι → Curve}

/-- The stretches of `γ` in `A` are stretches of the curves `R i`, which have not met them before. -/
def Fol (A : Set Sph) (γ : ℝ → Sph) (R : ι → Curve) : Prop :=
  ∀ r u v : ℝ, 0 < r → r < u → u < v → v < 1 → γ '' Icc r v ⊆ A →
    ∃ i, ∃ t ∈ Ioo r u, ∃ v' ∈ Icc v 1, ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧
      Curve.ofFun (fun s => γ (t + (v' - t) * s)) = (R i).part q q' ∧ Disjoint ((R i).run '' Icc 0 q) (γ '' Icc u v)

theorem Fol.mono {A' : Set Sph} (h : Fol A γ R) (hA : A' ⊆ A) : Fol A' γ R :=
  fun r u v h1 h2 h3 h4 h5 => h r u v h1 h2 h3 h4 (h5.trans hA)

theorem Fol.congr {γ' : ℝ → Sph} (h : Fol A γ R) (e : EqOn γ γ' 𝕀) : Fol A γ' R := by
  intro r u v h1 h2 h3 h4 h5
  have hs : ∀ a b, 0 ≤ a → b ≤ 1 → γ '' Icc a b = γ' '' Icc a b := fun a b ha hb =>
    image_congr fun x hx => e ⟨ha.trans hx.1, hx.2.trans hb⟩
  obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := h r u v h1 h2 h3 h4 (by rwa [hs r v h1.le h4.le])
  refine ⟨i, t, ht, v', hv', q, q', a1, a2, a3, ?_, by rwa [← hs u v (h1.trans h2).le h4.le]⟩
  rw [← a4]
  refine N1_2.ofFun_congr fun s hs' => (e ?_).symm
  have := aff_mem (ht.2.le.trans (h3.le.trans hv'.1)) hs'
  exact ⟨(h1.trans ht.1).le.trans this.1, this.2.trans hv'.2⟩

/-- **Another clock.** -/
theorem Fol.clock {d : Curve} {σ : ℝ → ℝ} (h : Clock d γ σ) (hF : Fol A γ R) : Fol A d.run R := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨r₁, hr₁, hr₂⟩ := exists_between h2
  obtain ⟨u₁, hu₁, hu₂⟩ := exists_between hr₂
  have hlt : ∀ {a b}, σ a < σ b → a < b := fun e => not_le.1 fun e' => e.not_ge (h.mono e')
  have hr0 : 0 < r₁ := h1.trans hr₁
  have hv0 : 0 < v := (h1.trans h2).trans h3
  obtain ⟨a, ha, ea⟩ := h.surj (y := r₁) ⟨hr0.le, (hr₂.trans (h3.trans h4)).le⟩
  obtain ⟨b, hb, eb⟩ := h.surj (y := u₁) ⟨(hr0.trans hu₁).le, (hu₂.trans (h3.trans h4)).le⟩
  obtain ⟨c, hc, ec⟩ := h.surj (y := v) ⟨hv0.le, h4.le⟩
  have hab : a < b := hlt (by rw [ea, eb]; exact hu₁)
  have hbc : b < c := hlt (by rw [eb, ec]; exact hu₂.trans h3)
  have ha0 : 0 < a := hlt (by rw [h.zero, ea]; exact hr0)
  have hc1 : c < 1 := hlt (by rw [h.one, ec]; exact h4)
  obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := hF a b c ha0 hab hbc hc1 (by
    rw [← h.image ha.1 (hab.trans hbc).le hc1.le, ea, ec]
    exact (image_mono (Icc_subset_Icc_left hr₁.le)).trans h5)
  have ht0 : 0 ≤ t := (ha0.trans ht.1).le
  have htv : t ≤ v' := ht.2.le.trans (hbc.le.trans hv'.1)
  refine ⟨i, σ t, ⟨hr₁.trans_le (ea ▸ h.mono ht.1.le), (h.mono ht.2.le).trans_lt (eb ▸ hu₂)⟩, σ v', ⟨ec ▸ h.mono hv'.1, h.one ▸ h.mono hv'.2⟩,
    q, q', a1, a2, a3, ?_, ?_⟩
  · rw [← a4]
    exact part_of htv h.cont.continuousOn (h.mono.monotoneOn _) fun x hx => h.run x ⟨ht0.trans hx.1, hx.2.trans hv'.2⟩
  · refine a5.mono_right ?_
    rw [← h.image hb.1 hbc.le hc1.le, eb, ec]
    exact image_mono (Icc_subset_Icc_left hu₂.le)

/-- **The normalized run.** -/
theorem fol_ofFun (hγ : ContinuousOn γ 𝕀) (hF : Fol A γ R) : Fol A (Curve.ofFun γ).run R := by
  by_cases h : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, γ x ≠ γ y
  · obtain ⟨σ, hσ⟩ := N43_4Fin.exists_clock hγ h
    exact hF.clock hσ
  · push Not at h
    refine hF.clock (σ := id) ⟨continuous_id, monotone_id, rfl, rfl, fun x hx => ?_⟩
    have h1 : (Curve.ofFun γ).run x ∈ (Curve.ofFun γ).trace := ⟨x, hx, rfl⟩
    rw [N5_2.trace_ofFun hγ] at h1
    obtain ⟨s, hs, he⟩ := h1
    exact he.symm.trans (h s hs x hx)

/-- **Joined curves.** -/
theorem fol_join {a b : Curve} (hab : a.finish = b.start) (hA : a.finish ∉ A) (h1 : Fol A a.run R) (h2 : Fol A b.run R) :
    Fol A (a.join b).run R := by
  rw [N1_1J.join_eq]
  refine fol_ofFun (N1_1J.continuous_joinF hab).continuousOn fun r u v hr hru huv hv hin => ?_
  have e1 : ∀ x ≤ 1 / 2, N1_1J.joinF a b x = a.run (2 * x) := fun x hx => by unfold N1_1J.joinF; exact ite_eq_left hx
  have e2 : ∀ x, 1 / 2 < x → N1_1J.joinF a b x = b.run (2 * x - 1) := fun x hx => by unfold N1_1J.joinF; exact ite_eq_right (not_le.2 hx)
  have hm : ¬ (r ≤ 1 / 2 ∧ 1 / 2 ≤ v) := fun h => hA (by
    have h3 := hin ⟨1 / 2, h, rfl⟩
    rw [e1 _ le_rfl, mul_one_div_cancel two_ne_zero] at h3
    exact h3)
  rcases lt_or_ge v (1 / 2) with h3 | h3
  · have im : ∀ x, N1_1J.joinF a b '' Icc x v = a.run '' Icc (2 * x) (2 * v) := fun x => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, (e1 y (hy.2.trans h3.le)).symm⟩
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
        rw [e1 _ (by linarith [hy.2])]; congr 1; ring
    obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := h1 (2 * r) (2 * u) (2 * v) (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [← im]; exact hin)
    refine ⟨i, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, v' / 2, ⟨by linarith [hv'.1], by linarith [hv'.2]⟩, q, q', a1, a2, a3, ?_,
      by rw [im]; exact a5⟩
    rw [← a4]
    refine N1_2.ofFun_congr fun s hs => ?_
    have := aff_mem (show t ≤ v' by linarith [ht.2, hv'.1]) hs
    rw [e1 _ (by linarith [this.2, hv'.2])]
    congr 1; ring
  · have h4 : 1 / 2 < r := not_le.1 fun h => hm ⟨h, h3⟩
    have im : ∀ x, 1 / 2 < x → N1_1J.joinF a b '' Icc x v = b.run '' Icc (2 * x - 1) (2 * v - 1) := fun x hx => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, (e2 y (hx.trans_le hy.1)).symm⟩
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨(y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
        rw [e2 _ (by linarith [hy.1])]; congr 1; ring
    obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := h2 (2 * r - 1) (2 * u - 1) (2 * v - 1) (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [← im r h4]; exact hin)
    refine ⟨i, (t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (v' + 1) / 2, ⟨by linarith [hv'.1], by linarith [hv'.2]⟩, q, q',
      a1, a2, a3, ?_, by rw [im u (h4.trans hru)]; exact a5⟩
    rw [← a4]
    refine N1_2.ofFun_congr fun s hs => ?_
    have := aff_mem (show t ≤ v' by linarith [ht.2, hv'.1]) hs
    have e3 : (t + 1) / 2 + ((v' + 1) / 2 - (t + 1) / 2) * s = (t + (v' - t) * s + 1) / 2 := by ring
    rw [e3, e2 _ (by linarith [this.1, ht.1])]
    congr 1; ring

/-- **Longer curves.** -/
theorem fol_prefix {R' : ι' → Curve} (hR : ∀ i, ∃ i', (R i).Prefix (R' i')) (h : Fol A γ R) : Fol A γ R' := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := h r u v h1 h2 h3 h4 h5
  obtain ⟨i', τ, hτ, e⟩ := hR i
  have hrun : ∀ x ∈ 𝕀, (R i).run x = (R' i').run (τ * x) := fun x hx => by rw [← e, N17_1Fin.part_run _ hτ hx]
  refine ⟨i', t, ht, v', hv', τ * q, τ * q', mul_nonneg hτ.1 a1, mul_le_mul_of_nonneg_left a2 hτ.1,
    (mul_le_of_le_one_left (a1.trans a2) hτ.2).trans a3, ?_, ?_⟩
  · rw [a4]
    refine N1_2.ofFun_congr fun s hs => ?_
    have := aff_mem a2 hs
    rw [hrun _ ⟨a1.trans this.1, this.2.trans a3⟩]
    congr 1; ring
  · refine a5.mono_left ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hy
      refine ⟨0, ⟨le_rfl, a1⟩, ?_⟩
      rw [hrun 0 mem0, mul_zero, le_antisymm hy.2 hy.1]
    · have hy' : y / τ ∈ Icc 0 q := ⟨div_nonneg hy.1 h0.le, (div_le_iff₀ h0).2 (by linarith [hy.2])⟩
      exact ⟨y / τ, hy', by rw [hrun _ ⟨hy'.1, hy'.2.trans (a2.trans a3)⟩, mul_div_cancel₀ _ h0.ne']⟩

/-- **Images.** -/
theorem fol_map {φ : SphereMap} {A' B K : Set Sph} (hφ : ContinuousOn φ K) (hBK : B ⊆ K) (hi : InjOn φ B) (hAB : A ⊆ B)
    (hγ : ContinuousOn γ 𝕀) (hγK : ∀ t ∈ 𝕀, γ t ∈ K) (hR : ∀ i, (R i).trace ⊆ B) (hA' : ∀ t ∈ 𝕀, φ (γ t) ∈ A' → γ t ∈ A) (h : Fol A γ R) :
    Fol A' (φ ∘ γ) fun i => (R i).map φ := by
  intro r u v h1 h2 h3 h4 h5
  have hin : γ '' Icc r v ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hA' x ⟨h1.le.trans hx.1, hx.2.trans h4.le⟩ (h5 ⟨x, hx, rfl⟩)
  obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, a5⟩ := h r u v h1 h2 h3 h4 hin
  obtain ⟨σ, hσ⟩ := exists_seen (hφ.mono ((hR i).trans hBK)) (hi.mono (hR i))
  have mq : q ∈ 𝕀 := ⟨a1, a2.trans a3⟩
  have mq' : q' ∈ 𝕀 := ⟨a1.trans a2, a3⟩
  have htv : t ≤ v' := by linarith [ht.2, hv'.1]
  have hm : ∀ s ∈ 𝕀, t + (v' - t) * s ∈ 𝕀 := fun s hs => by
    have := aff_mem htv hs
    exact ⟨by linarith [this.1, ht.1], this.2.trans hv'.2⟩
  refine ⟨i, t, ht, v', hv', σ q, σ q', (hσ.mem mq).1, hσ.mono.monotoneOn mq mq' a2, (hσ.mem mq').2, ?_, ?_⟩
  · rw [hσ.part mq mq' a2, ← a4]
    exact (map_ofFun (F := fun s => γ (t + (v' - t) * s)) (hγ.comp (by fun_prop) hm)
      (hφ.mono (by rintro _ ⟨s, hs, rfl⟩; exact hγK _ (hm s hs)))).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, e⟩
    obtain ⟨y', hy', rfl⟩ := hσ.surj ⟨hy.1, hy.2.trans (hσ.mem mq).2⟩
    rw [hσ.run y' hy'] at e
    have e' := hi (hAB (hin ⟨x, ⟨h2.le.trans hx.1, hx.2⟩, rfl⟩)) (hR i (run_mem _ hy')) e
    exact disjoint_left.1 a5 ⟨y', ⟨hy'.1, (hσ.mono.le_iff_le hy' mq).1 hy.2⟩, rfl⟩ ⟨x, hx, e'⟩

end IGBlueprint.Lib.N47_2Fin.Pie
