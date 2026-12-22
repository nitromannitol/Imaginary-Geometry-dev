import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N28_2RideCorr
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_5_SameSide
import IGBlueprint.Lib.N27_1Final

/-! The rows of reserved helpers are confined and follow one another. The two open
rules of node 27.3 are hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5 (Lab Draw)

variable {p : Seed}

/-- A passage continues along itself at a fresh time. -/
theorem matchedOut_self {b : Passage} {k s : ℝ} (h : b.fresh s) : b.matchedOut b k s s := by
  obtain ⟨d, hd, hsub, -, hinj, -⟩ := h.1
  have hd2 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have hle : Icc s (s + d) ⊆ Icc (s - d) (s + d) := Icc_subset_Icc_left (by linarith)
  refine ⟨s + d, hsub hd2, s + d, hsub hd2, by linarith, by linarith, rfl, ?_⟩
  intro x _ y _ _
  refine Eventually.of_forall fun z h1 h2 h3 h4 _ _ h5 h6 => ?_
  rw [hinj (hle h1) (hle h2) h5, hinj (hle h3) (hle h4) h6]

theorem follow_rows_of (hC : N27_3.ContinueAt p.q) {F : Frame} (hv : F.valid p) :
    ∀ᵐ v ∂F.law, ∀ q, Follow p.q (F.row p v.2 q) := by
  obtain ⟨-, -, -, -, -, -, hens⟩ := hv
  have hall : ∀ᵐ v ∂F.law, ∀ i i' : Lab, i ≠ i' → ∀ s t,
      (F.ray p v.2 i).freshAt (F.ray p v.2 i') s t →
      (F.ray p v.2 i).matchedIn (F.ray p v.2 i') p.q s t →
      (F.ray p v.2 i).matchedOut (F.ray p v.2 i') p.q s t := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro i'
    by_cases hne : i = i'
    · exact ae_of_all _ fun v h => absurd hne h
    have hinj : Function.Injective (![i, i'] : Fin 2 → Lab) := by
      intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl
    have ho := N27_5.family_select hens.1 (![i, i'] : Fin 2 → Lab) hinj
    filter_upwards [hC _ F.law _ _ _ _ ho] with v h1 _
    exact h1
  filter_upwards [hall] with v h1 q
  rintro _ ⟨i, -, rfl⟩ _ ⟨i', -, rfl⟩ s t hf hm
  by_cases hne : i = i'
  · subst hne
    obtain rfl := fresh_inj hf.1 hf.2.1 hf.2.2
    exact matchedOut_self hf.1
  · exact h1 i i' hne s t hf hm

/-- The given label first, then infinitely many labels over every base point. -/
def otherLab (a : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => a
  | m + 1 => ((Nat.unpair m).1, (Nat.unpair m).2 + a.2 + 1)

theorem otherLab_injective (a : ℕ × ℕ) : Function.Injective (otherLab a) := by
  intro m n h
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have := (Prod.ext_iff.1 h).2
      simp only [otherLab] at this
      omega
  | succ m =>
    cases n with
    | zero =>
      have := (Prod.ext_iff.1 h).2
      simp only [otherLab] at this
      omega
    | succ n =>
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [otherLab] at h1 h2
      have h3 : Nat.unpair m = Nat.unpair n := Prod.ext h1 (by omega)
      rw [← Nat.pair_unpair m, h3, Nat.pair_unpair]

theorem confined_rows_of (hp : p.good) (hk : p.q < 4) (hF : N27_3.First p.q)
    (hC : N27_3.ContinueAt p.q) {F : Frame} (hv : F.valid p) :
    ∀ᵐ v ∂F.law, ∀ q, Confines p.q (F.row p v.2 q) := by
  obtain ⟨-, -, -, -, -, hdense, hens⟩ := hv
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hS : ShortHelpers p.q := N27_3.confined hf (N27_1.Q025.n27_1_strict p.q hf).2 hF hC
  have hall : ∀ᵐ v ∂F.law, ∀ i : Lab, ∀ r u w, r < u → u < w →
      (F.ray p v.2 i).freshInterval r w → ∀ O ∈ 𝓝 ((F.ray p v.2 i).pos r),
        ∃ m : ℕ, (F.ray p v.2 i).confinedHelper (F.ray p v.2 (i.1, otherLab i.2 m))
          p.q r u w O := by
    rw [ae_all_iff]; intro i
    have ho := N27_5.family_select hens.1 (fun m : ℕ => ((i.1, otherLab i.2 m) : Lab))
      (fun m n h => otherLab_injective i.2 (Prod.mk.inj h).2)
    have hd : denseList F.V (fun m : ℕ => F.z i.1 (otherLab i.2 (m + 1)).1) := by
      obtain ⟨h1, h2⟩ := hdense i.1
      refine ⟨?_, h2.trans (closure_mono ?_)⟩
      · rintro _ ⟨m, rfl⟩
        exact h1 ⟨_, rfl⟩
      · rintro _ ⟨j, rfl⟩
        refine ⟨Nat.pair j 0, ?_⟩
        simp only [otherLab, Nat.unpair_pair]
    filter_upwards [hS _ F.law _ (F.θ p i.1) _ _ ho hd] with v h1 r u w h2 h3 h4 O h5
    obtain ⟨m, -, h6⟩ := h1 r u w h2 h3 h4 O h5
    exact ⟨m, h6⟩
  filter_upwards [hall] with v h1 q
  rintro _ ⟨i, hi, rfl⟩ r u w h2 h3 h4 O h5
  obtain ⟨m, h6⟩ := h1 i r u w h2 h3 h4 O h5
  exact ⟨_, ⟨(i.1, otherLab i.2 m), hi, rfl⟩, h6⟩

end IGBlueprint.Lib.N28_2
