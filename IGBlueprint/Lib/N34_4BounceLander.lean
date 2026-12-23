import IGBlueprint.Lib.N34_4RaySample
import IGBlueprint.Lib.N34_4InnerTwins

/-!
# Node 34.4: a ray of a dyadic point which joins a given ray, with the same past in two fields

`lander`: two good samples whose fields agree on a window up to a multiple of the period. Near a simple point of a ray `u`
inside the window there is a ray `v` of a dyadic point which merges into `u` in the first field, has the same past up to the
merge in the second field (the local reading), and therefore merges into `u` also there (the two rays run together for a
while, and the meeting rule keeps them together).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_7Fin (Fork Sim sim_of_once)
open IGBlueprint.Lib.N32_1Fin (World pth)

/-! ### Time changes of the whole line -/

/-- Two increasing time changes with the same value at `a` glue to one. -/
theorem glue_iso (Φ g : ℝ ≃o ℝ) (a : ℝ) (h : Φ a = g a) :
    ∃ G : ℝ ≃o ℝ, (∀ q ≤ a, G q = Φ q) ∧ ∀ q, a ≤ q → G q = g q := by
  set F : ℝ → ℝ := fun q => if q ≤ a then Φ q else g q with hF
  have h1 : ∀ q ≤ a, F q = Φ q := fun q hq => by simp only [hF, if_pos hq]
  have h2 : ∀ q, a ≤ q → F q = g q := fun q hq => by
    rcases hq.eq_or_lt with e | e
    · rw [← e, h1 a le_rfl, h]
    · simp only [hF, if_neg (not_le.2 e)]
  have hm : StrictMono F := fun p q hpq => by
    rcases le_total q a with hq | hq
    · rw [h1 q hq, h1 p (hpq.le.trans hq)]; exact Φ.strictMono hpq
    rcases le_total a p with hp | hp
    · rw [h2 p hp, h2 q hq]; exact g.strictMono hpq
    rw [h1 p hp, h2 q hq]
    rcases hp.eq_or_lt with e | e
    · rw [e, h]; exact g.strictMono (e ▸ hpq)
    · exact (Φ.strictMono e).trans_le (h ▸ g.monotone hq)
  have hs : Function.Surjective F := fun y => by
    rcases le_or_gt y (Φ a) with hy | hy
    · have h3 : Φ.symm y ≤ a := by rw [← Φ.le_iff_le, Φ.apply_symm_apply]; exact hy
      exact ⟨Φ.symm y, by rw [h1 _ h3, Φ.apply_symm_apply]⟩
    · have h3 : a ≤ g.symm y := by rw [← g.le_iff_le, g.apply_symm_apply, ← h]; exact hy.le
      exact ⟨g.symm y, by rw [h2 _ h3, g.apply_symm_apply]⟩
  exact ⟨StrictMono.orderIsoOfSurjective F hm hs, h1, h2⟩

/-- A time change of pasts extends to the whole line. -/
theorem iso_of_Iic {s t : ℝ} (σ : Iic s ≃o Iic t) : ∃ Φ : ℝ ≃o ℝ, Φ s = t ∧ ∀ r (h : r ≤ s), Φ r = σ ⟨r, h⟩ := by
  have htop : (σ ⟨s, (le_rfl : s ≤ s)⟩ : ℝ) = t := congrArg Subtype.val σ.map_top
  set F : ℝ → ℝ := fun r => if h : r ≤ s then (σ ⟨r, h⟩ : ℝ) else t + (r - s) with hF
  have h1 : ∀ r (h : r ≤ s), F r = σ ⟨r, h⟩ := fun r h => by simp only [hF, dif_pos h]
  have h2 : ∀ r, ¬ r ≤ s → F r = t + (r - s) := fun r h => by simp only [hF, dif_neg h]
  have hm : StrictMono F := fun p q hpq => by
    by_cases hq : q ≤ s
    · rw [h1 q hq, h1 p (hpq.le.trans hq)]
      exact σ.strictMono (show (⟨p, hpq.le.trans hq⟩ : Iic s) < ⟨q, hq⟩ from hpq)
    by_cases hp : p ≤ s
    · rw [h1 p hp, h2 q hq]
      have : (σ ⟨p, hp⟩ : ℝ) ≤ t := (σ ⟨p, hp⟩).2
      linarith [not_le.1 hq]
    · rw [h2 p hp, h2 q hq]; linarith
  have hs : Function.Surjective F := fun y => by
    by_cases hy : y ≤ t
    · refine ⟨σ.symm ⟨y, hy⟩, ?_⟩
      rw [h1 _ (σ.symm ⟨y, hy⟩).2]
      simp
    · have h3 : ¬ s + (y - t) ≤ s := by push Not at hy ⊢; linarith
      exact ⟨s + (y - t), by rw [h2 _ h3]; ring⟩
  refine ⟨StrictMono.orderIsoOfSurjective F hm hs, ?_, h1⟩
  change F s = t
  rw [h1 s le_rfl, htop]

/-- A time change of futures extends to the whole line. -/
theorem iso_of_Ici {s t : ℝ} (e : Ici s ≃o Ici t) : ∃ E : ℝ ≃o ℝ, E s = t ∧ ∀ r (h : s ≤ r), E r = e ⟨r, h⟩ := by
  have hbot : (e ⟨s, (le_rfl : s ≤ s)⟩ : ℝ) = t := congrArg Subtype.val e.map_bot
  set F : ℝ → ℝ := fun r => if h : s ≤ r then (e ⟨r, h⟩ : ℝ) else t + (r - s) with hF
  have h1 : ∀ r (h : s ≤ r), F r = e ⟨r, h⟩ := fun r h => by simp only [hF, dif_pos h]
  have h2 : ∀ r, ¬ s ≤ r → F r = t + (r - s) := fun r h => by simp only [hF, dif_neg h]
  have hm : StrictMono F := fun p q hpq => by
    by_cases hp : s ≤ p
    · rw [h1 p hp, h1 q (hp.trans hpq.le)]
      exact e.strictMono (show (⟨p, hp⟩ : Ici s) < ⟨q, hp.trans hpq.le⟩ from hpq)
    by_cases hq : s ≤ q
    · rw [h1 q hq, h2 p hp]
      have : t ≤ (e ⟨q, hq⟩ : ℝ) := (e ⟨q, hq⟩).2
      linarith [not_le.1 hp]
    · rw [h2 p hp, h2 q hq]; linarith
  have hs : Function.Surjective F := fun y => by
    by_cases hy : t ≤ y
    · refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      rw [h1 _ (e.symm ⟨y, hy⟩).2]
      simp
    · have h3 : ¬ s ≤ s + (y - t) := by push Not at hy ⊢; linarith
      exact ⟨s + (y - t), by rw [h2 _ h3]; ring⟩
  refine ⟨StrictMono.orderIsoOfSurjective F hm hs, ?_, h1⟩
  change F s = t
  rw [h1 s le_rfl, hbot]

/-! ### The two samples -/

variable {k : ℝ} {S : Set ℂ} {u : ℂ}

variable {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {h h₁ h₂ : PlaneField} {θ : ℝ}

/-- The reading of a ray of a good sample, at either angle. -/
theorem RaySampleGood.rd (A : RaySampleGood hk hG F S h) (hθ : θ = π/2 ∨ θ = -π/2) (hu : u ∈ S) :
    Rd hk hG F θ u h := by
  rcases hθ with rfl | rfl
  · exact ⟨A.world.nL u hu, A.read u hu⟩
  · exact ⟨A.world.nR u hu, A.read_neg u hu⟩

/-- The world seen from either angle: the rays of angle `θ` come first, those of the other angle second. -/
theorem RaySampleGood.view (A : RaySampleGood hk hG F S h) (hθ : θ = π/2 ∨ θ = -π/2) :
    World k (N32_1Fin.rays F θ h) (N32_1Fin.rays F (-θ) h) S := by
  rcases hθ with rfl | rfl
  · rw [show -(π/2) = -π/2 by ring]; exact A.world
  · rw [show -(-π/2) = π/2 by ring]; exact A.world.sw

theorem RaySampleGood.forkAt (A : RaySampleGood hk hG F S h) (hθ : θ = π/2 ∨ θ = -π/2) (hu : u ∈ S) :
    Fork (pth (N32_1Fin.rays F θ h) u) (pth (N32_1Fin.rays F θ h)) :=
  A.fork θ (by rcases hθ with rfl | rfl; exacts [mem_insert _ _, mem_insert_of_mem _ rfl]) u hu

/-- **A dyadic ray which joins the ray `u` near a simple time, with the same past in the two samples.** -/
theorem lander (hS : dyadicSeeds ⊤ ⊆ S) (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂)
    {W : Window} (hN : fieldCongr (sd k).r (restrictField W h₁) (restrictField W h₂))
    (hθ : θ = π/2 ∨ θ = -π/2) (hu : u ∈ S) (φ : ℝ ≃o ℝ) {t δ : ℝ} (hsim : Sim (pth (N32_1Fin.rays F θ h₁) u) t)
    (hδ : 0 < δ) (hφ : ∀ r ∈ Ioo (t - δ) (t + δ), pth (N32_1Fin.rays F θ h₂) u (φ r) = pth (N32_1Fin.rays F θ h₁) u r)
    (c₀ : ℝ) (hc₀ : ∀ r ∈ Icc (t - δ) c₀, pth (N32_1Fin.rays F θ h₁) u r ∈ points W)
    {O : Set ℂ} (hO : O ∈ 𝓝 (pth (N32_1Fin.rays F θ h₁) u t)) (hOW : O ⊆ points W) :
    ∃ v ∈ S, v ∈ O ∧ ∃ m ∈ Ioo (t - δ/2) (t + δ/2), ∃ E E₂ G : ℝ ≃o ℝ,
      (∀ r ≥ m, pth (N32_1Fin.rays F θ h₁) v (E r) = pth (N32_1Fin.rays F θ h₁) u r) ∧
      (∀ r ≥ φ m, pth (N32_1Fin.rays F θ h₂) v (E₂ r) = pth (N32_1Fin.rays F θ h₂) u r) ∧
      (∀ q ≤ E m, pth (N32_1Fin.rays F θ h₁) v q ∈ O) ∧ G (E m) = E₂ (φ m) ∧
      ∃ T, E m < T ∧ E c₀ < T ∧ ∀ q ≤ T, pth (N32_1Fin.rays F θ h₂) v (G q) = pth (N32_1Fin.rays F θ h₁) v q := by
  have V₁ := A₁.view hθ
  have V₂ := A₂.view hθ
  set x := pth (N32_1Fin.rays F θ h₁) u with hx
  have hr := V₁.ridge hu
  obtain ⟨f, hf⟩ := exists_flat (hr.arc t)
  set N : Set ℝ := Ioo (t - δ/2) (t + δ/2) with hNdef
  have hNt : N ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hO' : O ∩ (closure (x '' Nᶜ))ᶜ ∈ 𝓝 (x t) :=
    inter_mem hO (isClosed_closure.isOpen_compl.mem_nhds (hsim N hNt))
  obtain ⟨v, hv, hvO, -, s', t', hm, h1⟩ := A₁.forkAt hθ hu t hsim f hf _ hO' .right
  have hvS : v ∈ S := hS hv
  set y₁ := pth (N32_1Fin.rays F θ h₁) v with hy₁
  set y₂ := pth (N32_1Fin.rays F θ h₂) v with hy₂
  have hs' : s' ∈ N := by
    by_contra hc
    have h2 := (h1 t' le_rfl).2
    rw [← hm.pos] at h2
    exact h2 (subset_closure ⟨s', hc, rfl⟩)
  obtain ⟨ee, hee⟩ := hm
  obtain ⟨E, hEs, hE⟩ := iso_of_Ici ee
  have hEy : ∀ r ≥ s', y₁ (E r) = x r := fun r hr => by rw [hE r hr]; exact hee ⟨r, hr⟩
  -- the reading: the past of `v` is the same in the two samples
  have hsN := hs'
  have hin : ∀ q ≤ max t' (E c₀), y₁ q ∈ points W := fun q hq => by
    by_cases h : q ≤ t'
    · exact hOW (h1 q h).1
    have h2 : s' ≤ E.symm q := by rw [← E.le_iff_le, E.apply_symm_apply, hEs]; exact (not_le.1 h).le
    have h3 : E.symm q ≤ c₀ := by
      rw [← E.le_iff_le, E.apply_symm_apply]
      rcases le_max_iff.1 hq with h4 | h4
      · exact absurd h4 h
      · exact h4
    have h6 := hEy _ h2
    rw [E.apply_symm_apply] at h6
    rw [h6]
    exact hc₀ _ ⟨by linarith [hsN.1], h3⟩
  obtain ⟨T, T', htT, τ, hτ⟩ := start_same (A₁.rd hθ hvS) (A₂.rd hθ hvS) hN (hOW hvO.1) (t := max t' (E c₀)) hin
  obtain ⟨G, -, hG'⟩ := iso_of_Iic τ
  have hGy : ∀ q ≤ T, y₂ (G q) = y₁ q := fun q hq => by rw [hG' q hq]; exact hτ ⟨q, hq⟩
  -- the two rays run together in the second sample
  have hb : s' < min (E.symm T) (t + δ) := by
    refine lt_min ?_ (by linarith [hs'.2])
    rw [← E.lt_iff_lt, E.apply_symm_apply, hEs]; exact (le_max_left _ _).trans_lt htT
  obtain ⟨b, hsb, hbm⟩ := exists_between hb
  have hco : Co (pth (N32_1Fin.rays F θ h₂) u) y₂ (φ s') (G t') := by
    refine ⟨φ b, φ.strictMono hsb, fun a => G (E (φ.symm a)), by simp [hEs], ⟨?_, ?_, ?_⟩⟩
    · exact (G.continuous.comp (E.continuous.comp φ.symm.continuous)).continuousOn
    · exact (G.strictMono.comp (E.strictMono.comp φ.symm.strictMono)).strictMonoOn _
    · intro a ha
      have h3 : s' ≤ φ.symm a := by rw [← φ.le_iff_le, φ.apply_symm_apply]; exact ha.1
      have h4 : φ.symm a ≤ b := by rw [← φ.le_iff_le, φ.apply_symm_apply]; exact ha.2
      have h5 : E (φ.symm a) ≤ T := by
        rw [← E.apply_symm_apply T, E.le_iff_le]; exact h4.trans (hbm.le.trans (min_le_left _ _))
      have h6 : φ.symm a ∈ Ioo (t - δ) (t + δ) :=
        ⟨by linarith [hs'.1], h4.trans_lt (hbm.trans_le (min_le_right _ _))⟩
      have h7 := hφ _ h6
      rw [φ.apply_symm_apply] at h7
      rw [hGy _ h5, hEy _ h3, h7]
  obtain ⟨e₂, he₂⟩ := mat_of_rule (V₂.ridge hu) (V₂.ridge hvS) (V₂.cL u hu v hvS) hco
  obtain ⟨E₂, hE₂s, hE₂⟩ := iso_of_Ici e₂
  refine ⟨v, hvS, hvO.1, s', hs', E, E₂, G, hEy, fun r hr => ?_, fun q hq => ?_, ?_, T, ?_,
    (le_max_right _ _).trans_lt htT, hGy⟩
  · rw [hE₂ r hr]; exact he₂ ⟨r, hr⟩
  · exact (h1 q (hEs ▸ hq)).1
  · rw [hEs, hE₂s]
  · rw [hEs]; exact (le_max_left _ _).trans_lt htT

end IGBlueprint.Lib.N34_4
