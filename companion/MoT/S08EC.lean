import MoT.S08D
import MoT.S08EA

/-!
# Piece 8e, part C: strip charts exist

`exists_runs`: a boundary parametrization by the line and one by time give the coordinate of a wall.
`exists_lensChart`: the component between two consecutive contacts has a strip chart (`Anc8.LensChart`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib Bornology
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)
open QuantumZipper.CA (cayley)
open scoped Real Classical

namespace MoT.S08E
open Anc8 S08C S08D
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- **The coordinate of a wall.** -/
theorem exists_runs {c u : ℝ → ℂ} {s s' : ℝ} (hs : s < s') (hc : Continuous c) (hci : Function.Injective c)
    (hu : ContinuousOn u (Icc s s')) (hui : InjOn u (Icc s s')) (hr : range c = u '' Ioo s s') (ht : Tendsto c atTop (𝓝 (u s))) :
    ∃ x, Runs x s s' ∧ ∀ t ∈ Ioo s s', c (x t) = u t := by
  set I := Function.invFunOn u (Icc s s') with hI
  have hIc : ContinuousOn I (u '' Icc s s') := continuousOn_invFunOn isCompact_Icc hu hui
  have hIu : ∀ t ∈ Icc s s', I (u t) = t := fun t h => hui.leftInvOn_invFunOn h
  have hcm : ∀ r, ∃ t ∈ Ioo s s', u t = c r := fun r => by
    have : c r ∈ u '' Ioo s s' := hr ▸ mem_range_self r
    exact this
  have hcm' : ∀ r, c r ∈ u '' Icc s s' := fun r => by
    obtain ⟨t, h, he⟩ := hcm r; exact ⟨t, Ioo_subset_Icc_self h, he⟩
  -- the time as a function of the coordinate, reversed
  set τ : ℝ → ℝ := fun r => I (c (-r)) with hτ
  have hτc : Continuous τ := hIc.comp_continuous (hc.comp continuous_neg) fun r => hcm' _
  have hτu : ∀ r, τ r ∈ Ioo s s' ∧ u (τ r) = c (-r) := fun r => by
    obtain ⟨t, h, he⟩ := hcm (-r)
    have h1 : τ r = t := by show I (c (-r)) = t; rw [← he]; exact hIu t (Ioo_subset_Icc_self h)
    rw [h1]; exact ⟨h, he⟩
  have hτi : Function.Injective τ := fun a b hab => by
    have h1 : c (-a) = c (-b) := by rw [← (hτu a).2, ← (hτu b).2, hab]
    exact neg_injective (hci h1)
  have hlim : Tendsto τ atBot (𝓝 s) := by
    have h1 : Tendsto (fun r => c (-r)) atBot (𝓝[u '' Icc s s'] (u s)) :=
      tendsto_nhdsWithin_iff.2 ⟨ht.comp tendsto_neg_atBot_atTop, Eventually.of_forall fun r => hcm' _⟩
    have h2 := (hIc (u s) ⟨s, left_mem_Icc.2 hs.le, rfl⟩).tendsto.comp h1
    rwa [hIu s (left_mem_Icc.2 hs.le)] at h2
  have hmono : StrictMono τ := by
    rcases hτc.strictMono_of_inj hτi with h | h
    · exact h
    · exfalso
      have h1 : τ 0 ≤ s := ge_of_tendsto hlim ((eventually_le_atBot 0).mono fun r hr => h.antitone hr)
      exact absurd h1 (not_le.2 (hτu 0).1.1)
  have hrange : range τ = Ioo s s' := by
    refine Subset.antisymm (range_subset_iff.2 fun r => (hτu r).1) fun t h => ?_
    have h1 : u t ∈ range c := hr ▸ mem_image_of_mem u h
    obtain ⟨r, he⟩ := h1
    refine ⟨-r, hui (Ioo_subset_Icc_self (hτu _).1) (Ioo_subset_Icc_self h) ?_⟩
    rw [(hτu _).2, neg_neg, he]
  have hemb : IsEmbedding τ := hmono.isEmbedding_of_ordConnected (hrange ▸ ordConnected_Ioo)
  set e := hemb.toHomeomorph with he
  set x : ℝ → ℝ := fun t => if h : t ∈ range τ then -(e.symm ⟨t, h⟩) else 0 with hx
  have hxτ : ∀ r, x (τ r) = -r := fun r => by
    have h1 : τ r ∈ range τ := mem_range_self r
    simp only [hx, h1, dite_true]
    congr 1
    exact e.symm_apply_apply r
  have hτx : ∀ t ∈ Ioo s s', ∃ r, τ r = t := fun t h => by rw [← hrange] at h; exact h
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht t' ht' h
    obtain ⟨r, rfl⟩ := hτx t ht
    obtain ⟨r', rfl⟩ := hτx t' ht'
    rw [hxτ, hxτ]; exact neg_lt_neg (hmono.lt_iff_lt.1 h)
  · rw [← hrange, continuousOn_iff_continuous_domRestrict]
    have h1 : (range τ).domRestrict x = fun t => -(e.symm t) := by
      funext t; simp only [domRestrict_apply, hx, t.2, dite_true]
    rw [h1]; exact e.symm.continuous.neg
  · refine eq_univ_of_forall fun r => ⟨τ (-r), (hτu _).1, by rw [hxτ, neg_neg]⟩
  · intro t ht
    obtain ⟨r, rfl⟩ := hτx t ht
    rw [hxτ, (hτu r).2]

/-! ### The strip and the half-plane -/

/-- The strip as a half-plane, with the end `+∞` at `0`. -/
def toH (z : ℂ) : ℂ := -Complex.exp (-z)

theorem continuous_toH : Continuous toH := by unfold toH; fun_prop

theorem toH_im (z : ℂ) : (toH z).im = Real.exp (-z.re) * Real.sin z.im := by
  simp [toH, Complex.exp_im]

theorem norm_toH (z : ℂ) : ‖toH z‖ = Real.exp (-z.re) := by simp [toH, Complex.norm_exp]

theorem toH_mem {z : ℂ} (hz : z ∈ S) : toH z ∈ QuantumZipper.H := by
  show 0 < (toH z).im
  rw [toH_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mem_S.1 hz).1 (mem_S.1 hz).2)

theorem toH_injOn : InjOn toH S := by
  intro z hz w hw h
  have h1 : Complex.exp (-z) = Complex.exp (-w) := neg_injective h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg Complex.im hn
  simp at h2
  have hpi := Real.pi_pos
  have h3 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by nlinarith [(mem_S.1 hz).1, (mem_S.1 hz).2, (mem_S.1 hw).1, (mem_S.1 hw).2]
    have a2 : (-1 : ℝ) < n := by nlinarith [(mem_S.1 hz).1, (mem_S.1 hz).2, (mem_S.1 hw).1, (mem_S.1 hw).2]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  rw [h3] at hn; simpa using hn

theorem toH_low (x : ℝ) : toH ((x : ℂ) + (0 : ℝ) * Complex.I) = ((-Real.exp (-x) : ℝ) : ℂ) := by
  simp [toH]

theorem toH_up (x : ℝ) : toH ((x : ℂ) + (π : ℝ) * Complex.I) = ((Real.exp (-x) : ℝ) : ℂ) := by
  rw [toH, neg_add, Complex.exp_add, Complex.exp_neg (π * Complex.I), Complex.exp_pi_mul_I]
  push_cast; ring

theorem tendsto_toH_pos : Tendsto toH endPos (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ => z.re) endPos atTop := tendsto_comap.mono_left inf_le_left
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun z => (norm_toH z).symm

theorem tendsto_toH_neg : Tendsto toH endNeg (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => z.re) endNeg atBot := tendsto_comap.mono_left inf_le_left
  exact (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp h1)).congr fun z => (norm_toH z).symm

section Lift
variable {e : PlaneRay} {l : ℝ → ℂ} (h : N37_4Fin.Ln e) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = e.η t)
include h hl he

/-- **Strip charts exist.** -/
theorem exists_lensChart {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l)
    (g : TimeGap (repeatTimes e.η) (max x.1 x.2) (max y.1 y.2)) : ∃ Ψ x₁ x₂, LensChart l x.2 x.1 y.2 y.1 Ψ x₁ x₂ := by
  have hL := lift_line h hl he
  have hB := lift_below h hl he
  have hg := N29_2.properLine_deck hL 1
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := cell_of_gap h hl he hx hy g
  have hJ := C.cell.jordan hL hg
  obtain ⟨φ, hφ⟩ := C.cell.exists_disk hL hB
  obtain ⟨w₀, hw₀⟩ : (jordanIn (loop l (IGBlueprint.deck 1 ∘ l) s₀ s₁ t₀ t₁)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, InteractingSLE.WangWu.mem_closure_jordanIn hJ C.cell.open_mem⟩
  obtain ⟨z₀, hz₀, rfl⟩ := C.cell.inside_gap hL hg hB hw₀
  obtain ⟨s₀', s₁', t₀', t₁', c', hin, hturn⟩ := N29_5Fin.exists_cell hL hg hB hz₀
  obtain ⟨e1, e2, e3, e4⟩ := N37_4Fin.cell_eq hL hg hB C.cell c' hw₀ hin
  subst e1 e2 e3 e4
  obtain ⟨v, a, hv, hφ0, hφ1, hb1, hb2⟩ := C.cell.exists_banks hL hg hφ hw₀ hturn
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  set G := loop l (IGBlueprint.deck 1 ∘ l) s₀ s₁ t₀ t₁ with hG
  -- the chart of the half-plane
  set M : ℂ → ℂ := fun w => v * cayley (w + a) with hM
  have hne : ∀ {w : ℂ}, 0 ≤ w.im → w + a + Complex.I ≠ 0 := fun {w} hw h0 => by
    have := congrArg Complex.im h0; simp at this; linarith
  have hMc : ∀ {w : ℂ}, 0 ≤ w.im → ContinuousAt M w := fun {w} hw => by
    have h1 := (QuantumZipper.CA.differentiableAt_cayley (hne hw)).continuousAt
    exact continuousAt_const.mul (h1.comp (f := fun w : ℂ => w + a) (by fun_prop))
  have hMb : ∀ {w : ℂ}, 0 < w.im → M w ∈ ball (0 : ℂ) 1 := fun {w} hw => by
    have h1 : cayley (w + a) ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball (by show 0 < (w + a).im; simpa using hw)
    rw [mem_ball_zero_iff] at h1 ⊢; rwa [norm_mul, hv, one_mul]
  have hMcb : ∀ {w : ℂ}, 0 ≤ w.im → M w ∈ closedBall (0 : ℂ) 1 := fun {w} hw => by
    have h1 : cayley (w + a) ∈ closedBall (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_closedBall (by show 0 ≤ (w + a).im; simpa using hw)
    rw [mem_closedBall_zero_iff] at h1 ⊢; rwa [norm_mul, hv, one_mul]
  have hMi : ∀ {w w' : ℂ}, 0 ≤ w.im → 0 ≤ w'.im → M w = M w' → w = w' := fun {w w'} hw hw' h0 => by
    have h1 := QuantumZipper.CA.Uniformizer.cayley_injOn_Hbar (show 0 ≤ (w + a).im by simpa using hw)
      (show 0 ≤ (w' + a).im by simpa using hw') (mul_left_cancel₀ hv0 h0)
    exact add_right_cancel h1
  set Λ : ℂ → ℂ := fun z => φ (M (toH z)) with hΛ
  have hHim : ∀ {z : ℂ}, z ∈ S → 0 < (toH z).im := fun {z} hz => toH_mem hz
  -- limits of the chart
  have hlim : ∀ {F : Filter ℂ} {m : ℂ}, S ∈ F → Tendsto (fun z => M (toH z)) F (𝓝 m) → m ∈ closedBall (0 : ℂ) 1 →
      Tendsto Λ F (𝓝 (φ m)) := fun {F m} hF h1 hm => (hφ.cont m hm).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, mem_of_superset hF fun z hz => hMcb (hHim hz).le⟩)
  have hreal : ∀ x' y' r : ℝ, toH ((x' : ℂ) + y' * Complex.I) = (r : ℂ) → Tendsto Λ (edge x' y') (𝓝 (φ (M r))) := by
    intro x' y' r h0
    have hr : 0 ≤ (r : ℂ).im := by simp
    refine hlim (S_mem_edge _ _) ?_ (hMcb hr)
    have h1 : Tendsto toH (edge x' y') (𝓝 (r : ℂ)) := by
      rw [← h0]; exact continuous_toH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (hMc hr).tendsto.comp h1
  have hunpk : ∀ {F : Filter ℂ} (p : ℂ), Tendsto Λ F (𝓝 (pk p)) →
      Tendsto (fun z => -unpk (Λ z) + 2 * π * Complex.I) F (𝓝 (-p + 2 * π * Complex.I)) := fun {F} p h1 => by
    have h2 := (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem p))).tendsto.comp h1
    rw [unpk_pk] at h2
    exact h2.neg.add_const _
  -- the two walls
  have hdeck : ∀ t, (IGBlueprint.deck 1 ∘ l) t = l t + 2 * π * Complex.I := fun t => deck_one _
  have himg : ∀ (f : ℝ → ℂ) {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q ∈ Ioo (0 : ℝ) 1 → p < q →
      lineArc f '' Ioo p q = (pk ∘ f) '' Ioo (lt p) (lt q) := by
    intro f p q hp hq hpq
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hs.1, hs.2.trans hq.2⟩
      exact ⟨lt s, ⟨lt_strictMono hp hsI hs.1, lt_strictMono hsI hq hs.2⟩, (lineArc_mid hsI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt t
      exact ⟨s, ⟨(lt_strictMono.lt_iff_lt hp hs).1 ht.1, (lt_strictMono.lt_iff_lt hs hq).1 ht.2⟩, lineArc_mid hs⟩
  have hwall : ∀ (f : ℝ → ℂ) (_ : ProperLine f) (σ : ℝ) (_ : σ ≠ 0) {p q : ℝ} (_ : p < q),
      (fun r : ℝ => φ (M r)) '' {r | 0 < σ * r} = (pk ∘ f) '' Ioo p q → φ (M (0 : ℝ)) = pk (f p) →
      ∃ X, Runs X p q ∧ ∀ t ∈ Ioo p q, φ (M ((σ * Real.exp (-X t) : ℝ) : ℂ)) = pk (f t) := by
    intro f hf σ hσ p q hpq h1 h2
    have hrc : Continuous fun r : ℝ => φ (M r) := by
      refine hφ.cont.comp_continuous (continuous_iff_continuousAt.2 fun r => ?_) fun r => hMcb (by simp)
      exact (hMc (by simp)).comp Complex.continuous_ofReal.continuousAt
    have hE : Continuous fun x : ℝ => σ * Real.exp (-x) := by fun_prop
    refine exists_runs (c := fun x => φ (M ((σ * Real.exp (-x) : ℝ) : ℂ))) (u := pk ∘ f) hpq (hrc.comp hE) ?_
      (continuous_pk.comp hf.cont).continuousOn (pk_injective.comp hf.inj).injOn ?_ ?_
    · intro x' y' hxy
      have h0 : ∀ r : ℝ, 0 ≤ (r : ℂ).im := fun r => (Complex.ofReal_im r).ge
      have h3 := hφ.inj (hMcb (h0 _)) (hMcb (h0 _)) hxy
      have h4 := hMi (h0 _) (h0 _) h3
      have h5 : σ * Real.exp (-x') = σ * Real.exp (-y') := by exact_mod_cast h4
      have h6 := Real.exp_injective (mul_left_cancel₀ hσ h5)
      linarith
    · rw [← h1]
      ext w
      constructor
      · rintro ⟨x', rfl⟩
        refine ⟨σ * Real.exp (-x'), ?_, rfl⟩
        have : 0 < σ * σ := mul_self_pos.2 hσ
        show 0 < σ * (σ * Real.exp (-x'))
        rw [← mul_assoc]; exact mul_pos this (Real.exp_pos _)
      · rintro ⟨r, hr, rfl⟩
        have hr : 0 < σ * r := hr
        have h3 : 0 < r / σ := by
          rw [show r / σ = σ * r / (σ * σ) by field_simp]; exact div_pos hr (mul_self_pos.2 hσ)
        refine ⟨-Real.log (r / σ), ?_⟩
        show φ (M ((σ * Real.exp (- -Real.log (r / σ)) : ℝ) : ℂ)) = φ (M r)
        rw [neg_neg, Real.exp_log h3, mul_div_cancel₀ _ hσ]
    · have h3 : Tendsto (fun x : ℝ => σ * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul σ
      have h4 := (hrc.tendsto 0).comp h3
      show Tendsto _ atTop (𝓝 (pk (f p)))
      rw [← h2]; exact h4
  have h00 : φ (M (0 : ℝ)) = pk (l x.1) := by
    show φ (v * cayley ((0 : ℝ) + a)) = _
    rw [Complex.ofReal_zero, zero_add, hφ0, lineArc_mid C.s0, C.es0]
  have h01 : φ (M (0 : ℝ)) = pk ((IGBlueprint.deck 1 ∘ l) x.2) := by rw [h00, mem_contact.1 hx]
  have hxy1 : x.1 < y.1 := by rw [← C.es0, ← C.es1]; exact lt_strictMono C.s0 C.s1 C.cell.slt
  have hxy2 : x.2 < y.2 := by rw [← C.et0, ← C.et1]; exact lt_strictMono C.t0 C.t1 C.cell.tlt
  obtain ⟨X₂, hR₂, hX₂⟩ := hwall l hL 1 one_ne_zero hxy1 (by
    rw [← C.es0, ← C.es1, ← himg l C.s0 C.s1 C.cell.slt, ← hb1]
    congr 1; ext r; simp) h00
  obtain ⟨X₁, hR₁, hX₁⟩ := hwall _ hg (-1) (by norm_num) hxy2 (by
    rw [← C.et0, ← C.et1, ← himg _ C.t0 C.t1 C.cell.tlt, ← hb2]
    congr 1; ext r; simp) h01
  have hball : ∀ z ∈ S, unpk (Λ z) ∈ jordanIn (wallLoop l x y) := fun z hz => by
    have h1 : Λ z ∈ jordanIn G := hφ.mem (hMb (hHim hz))
    rw [← C.inside_eq hL]
    show pk (unpk (Λ z)) ∈ jordanIn G
    rwa [pk_unpk (C.cell.inside_Diam h1)]
  have hMd : DifferentiableOn ℂ (fun z => M (toH z)) S := fun z hz => by
    have h1 := QuantumZipper.CA.differentiableAt_cayley (hne (hHim hz).le)
    have h2 : DifferentiableAt ℂ toH z := by unfold toH; fun_prop
    exact ((h1.comp z (h2.add_const (a : ℂ))).const_mul v).differentiableWithinAt
  refine ⟨fun z => -unpk (Λ z) + 2 * π * Complex.I, X₁, X₂, ⟨?_, ?_, hR₁, hR₂, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : DifferentiableOn ℂ (fun z => unpk (Λ z)) S := hφ.diff.comp hMd fun z hz => hMb (hHim hz)
    exact h1.neg.add_const _
  · intro z hz z' hz' h1
    have h2 : Complex.exp (unpk (Λ z)) = Complex.exp (unpk (Λ z')) := by
      simp only [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_neg] at h1
      exact inv_injective h1
    have h3 := C.injOn hL hB (hball z hz) (hball z' hz') h2
    have h4 := hφ.log_inj C.cell.inside_Diam (hMb (hHim hz)) (hMb (hHim hz')) h3
    exact toH_injOn hz hz' (hMi (hHim hz).le (hHim hz').le h4)
  · intro s hs
    have h1 := hreal (X₁ s) 0 _ (toH_low _)
    rw [show -Real.exp (-X₁ s) = -1 * Real.exp (-X₁ s) by ring, hX₁ s hs, hdeck] at h1
    have h2 := hunpk _ h1
    rwa [show -(l s + 2 * π * Complex.I) + 2 * π * Complex.I = -l s by ring] at h2
  · intro s hs
    have h1 := hreal (X₂ s) π _ (toH_up _)
    rw [show Real.exp (-X₂ s) = 1 * Real.exp (-X₂ s) by ring, hX₂ s hs] at h1
    exact hunpk _ h1
  · have h1 : Tendsto (fun z => M (toH z)) endNeg (𝓝 v) := by
      have h2 : Tendsto (fun w : ℂ => cayley (w + a)) (cobounded ℂ) (𝓝 1) :=
        QuantumZipper.CA.tendsto_cayley_cobounded.comp (tendsto_add_const_cobounded (a : ℂ))
      simpa using (h2.comp tendsto_toH_neg).const_mul v
    have h3 := hlim S_mem_endNeg h1 (mem_closedBall_zero_iff.2 hv.le)
    rw [hφ1, lineArc_mid C.s1, C.es1] at h3
    have h4 := hunpk _ h3
    rwa [show l y.1 = l y.2 + 2 * π * Complex.I from hy,
      show -(l y.2 + 2 * π * Complex.I) + 2 * π * Complex.I = -l y.2 by ring] at h4
  · have h0 : (0 : ℝ) ≤ ((0 : ℝ) : ℂ).im := by simp
    have h1 : Tendsto (fun z => M (toH z)) endPos (𝓝 (M (0 : ℝ))) := by
      refine (hMc h0).tendsto.comp ?_
      rw [Complex.ofReal_zero]; exact tendsto_toH_pos
    have h3 := hlim S_mem_endPos h1 (hMcb h0)
    rw [h00] at h3
    have h4 := hunpk _ h3
    rwa [show l x.1 = l x.2 + 2 * π * Complex.I from hx,
      show -(l x.2 + 2 * π * Complex.I) + 2 * π * Complex.I = -l x.2 by ring] at h4

end Lift

end MoT.S08E
