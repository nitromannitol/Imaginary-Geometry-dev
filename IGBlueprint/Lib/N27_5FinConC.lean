import IGBlueprint.Lib.N27_5FinBare
import IGBlueprint.Lib.N27_5FinConB

/-!
# Node 27.5, the conic side: the chord in the physical domain

`mix`, `HitsK.of_mix`: a list of the half-plane which in a window is a given list. `chord_hits`: almost surely the
image of every stretch of the chord without forces in a cap is represented in the physical domain, by any dense list of
seeds and any basis of windows there. This is `bare_capK` moved by the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N27_1Fin (kcap phys)
open IGBlueprint.Lib.N43_1Fin (RepF Pair Basis kcap_mid bare_facts sc_convex conf_of ratW ratW_basis imW
  exists_enum_dense pullW ex_coe ex_partOf run_ex)

/-- Two lists in one. -/
def mix (a b : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then a (n / 2) else b (n / 2)

theorem mix_even (a b : ℕ → ℂ) (n : ℕ) : mix a b (2 * n) = a n := by simp [mix]

theorem mix_odd (a b : ℕ → ℂ) (n : ℕ) : mix a b (2 * n + 1) = b n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [mix, h1, h2]

theorem mix_dense {U : Window} {S : Set ℂ} {a b : ℕ → ℂ} (ha : range a ⊆ points U) (hb : range b ⊆ points U)
    (h1 : points U ∩ S ⊆ closure (range a)) (h2 : points U \ S ⊆ closure (range b)) : denseList U (mix a b) := by
  have ra : range a ⊆ range (mix a b) := by rintro _ ⟨n, rfl⟩; exact ⟨2 * n, mix_even a b n⟩
  have rb : range b ⊆ range (mix a b) := by rintro _ ⟨n, rfl⟩; exact ⟨2 * n + 1, mix_odd a b n⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨n, rfl⟩
    unfold mix; split_ifs
    exacts [ha ⟨_, rfl⟩, hb ⟨_, rfl⟩]
  · by_cases h : x ∈ S
    exacts [closure_mono ra (h1 ⟨hx, h⟩), closure_mono rb (h2 ⟨hx, h⟩)]

theorem HitsK.mono {ι : Type} {p : Seed} {c : ℝ} {q : ℕ → ℂ} {w : ι → Window × Window} {U : Window} {h : Fld U}
    {O O' D D' : Set ℂ} {A : Curve} (H : HitsK p c q w h O D A) (hO : O ⊆ O') (hD : D ⊆ D') :
    HitsK p c q w h O' D' A := by
  obtain ⟨j, l, h1, h2, h3⟩ := H
  exact ⟨j, l, h1, h2.trans hD, fun h4 => h3 (h4.mono fun e he h5 => he (h5.mono (image_mono hO)))⟩

/-- In a window which the second list does not meet the first list represents. -/
theorem HitsK.of_mix {ι ι' : Type} {p : Seed} {c : ℝ} {a b : ℕ → ℂ} {w : ι → Window × Window}
    {w' : ι' → Window × Window} {U : Window} {h : Fld U} {O D M : Set ℂ} {A : Curve}
    (H : HitsK p c (mix a b) (Sum.elim w w') h O D A) (hD : D ⊆ M) (hb : ∀ n, b n ∉ M)
    (hw : ∀ l, points (w l).1 ⊆ points (w l).2) (hw' : ∀ l, ¬ closure (points (w' l).2) ⊆ M) :
    HitsK p c a w h O D A := by
  obtain ⟨j, l, h1, h2, h3⟩ := H
  rcases l with l | l
  · have h4 : mix a b j ∈ M := hD (h2 (subset_closure (hw l h1)))
    by_cases hj : j % 2 = 0
    · have e : mix a b j = a (j / 2) := by simp [mix, hj]
      refine ⟨j / 2, l, ?_, h2, ?_⟩
      · rw [← e]; exact h1
      · rw [← e]; exact h3
    · have e : mix a b j = b (j / 2) := by simp [mix, hj]
      exact absurd (e ▸ h4) (hb _)
  · exact absurd (h2.trans hD) (hw' l)

/-- A bounded window of the half-plane leaves room for a second list. -/
theorem exists_outer {M : Window} (hM : Bornology.IsBounded (points M)) : ∃ b : ℕ → ℂ, range b ⊆ points hWin ∧
    (∀ n, b n ∉ points M) ∧ points hWin \ points M ⊆ closure (range b) := by
  obtain ⟨R, hR⟩ := hM.subset_ball (0 : ℂ)
  have hne : Nonempty (points hWin \ points M : Set ℂ) := by
    refine ⟨⟨((|R| + 1 : ℝ) : ℂ) * Complex.I, ?_, fun h => ?_⟩⟩
    · show 0 < (((|R| + 1 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
    · have h1 := mem_ball_zero_iff.1 (hR h)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith [le_abs_self R]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (points hWin \ points M : Set ℂ)
  refine ⟨fun n => (u n : ℂ), ?_, fun n => (u n).2.2, fun x hx => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (u n).2.1
  · have h1 : (⟨x, hx⟩ : (points hWin \ points M : Set ℂ)) ∈ closure (range u) := hu _
    have h2 := image_closure_subset_closure_image
      (f := ((↑) : (points hWin \ points M : Set ℂ) → ℂ)) continuous_subtype_val ⟨_, h1, rfl⟩
    rwa [← range_comp] at h2

variable {k : ℝ} {V Vb : Window} {e : PlaneRay} {τ : ℝ} {p : Seed} {o : Opening} {G k₀ : ℂ → ℂ} {δ a : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {q : ℕ → ℂ} {ι : Type} {w : ι → Window × Window}

theorem bounded_mid (a : ℝ) : Bornology.IsBounded (points (mid a 1)) := by
  rw [points_mid]
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * |a + 1| + 1)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff]
  have h1 := hu.1
  have h2 := hu.2
  have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h4 : u.im ≤ ‖u‖ := (le_abs_self _).trans (Complex.abs_im_le_norm u)
  have h5 : (a + 1) * u.im ≤ |a + 1| * ‖u‖ := mul_le_mul (le_abs_self _) h4 h1.le (abs_nonneg _)
  by_contra h6
  push Not at h6
  have h7 : 0 ≤ |a + 1| := abs_nonneg _
  nlinarith [norm_nonneg u]

/-- **The image of the chord without forces in one cap.** -/
theorem chord_hits [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hM : ClMove k)
    (X : TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1) (z : ℂ) {A : ℂ → ℝ} (hA : ContinuousOn A (points (mid a 1)))
    (hArg : ∀ u ∈ points (mid a 1), ArgOf (A u) (deriv (chartMap e τ o G) u)) (hq : denseList Vb q)
    (hw : Basis (points Vb) w) (hin : ∀ u ∈ points (mid a 1), chartMap e τ o G u + z ∈ points Vb) :
    ∀ᵐ y ∂IGBlueprint.paired k Word.bare,
      (y.1.Simple ∧ y.1.start = pt 0 ∧ y.1.trace ⊆ closure half ∧ y.1.finish = pole) ∧
      ∀ (U : Window) (h : Fld U), (∀ u ∈ points (mid a 1), chartMap e τ o G u + z ∈ points U) →
        (∀ O : Window, points O ⊆ points (mid a 1) →
          restrictField O y.2 = pullAdd O (fun u => chartMap e τ o G u + z) (fun v => -chi k * A v) h) →
        ∀ t t', 0 < t → t < t' → t' ≤ 1 → (∀ s ∈ Ioc 0 t', y.1.run s ∈ pt '' kcap a (1 / 4)) →
        ∀ O' D : Set ℂ, IsOpen O' → IsOpen D → chartMap e τ o G (value (y.1.run t)) + z ∈ O' →
          (∀ s ∈ Icc t t', chartMap e τ o G (value (y.1.run s)) + z ∈ D) →
          HitsK (.flow k 0 0) 0 q w h O' D
            ((y.1.part t t').map (atInfinity fun u => chartMap e τ o G u + z)) := by
  have hbr := bare_ready
  set M := mid a 1 with hMd
  have hmidH : ∀ u ∈ points M, u ∈ H := fun u hu => mid_up hu
  have hmidle : M ≤ hWin := fun u hu => hmidH u hu
  set Φ : ℂ → ℂ := chartMap e τ o G with hΦ
  have hΦd : DifferentiableOn ℂ Φ (points M) := X.C.phys_diff.mono hmidH
  have hΦi : InjOn Φ (points M) := X.C.phys_inj.mono hmidH
  have hmidc : Convex ℝ (points M) := by rw [points_mid]; exact N27_1Fin.convex_kcap _ _
  have hmidn : (points M).Nonempty := by
    have h1 := N27_1Fin.kcap_region (h := a) (d := 1 / 4) X.ha (by norm_num)
    obtain ⟨y, hy⟩ := h1.conn.nonempty
    exact ⟨y, kcap_mid one_pos hy⟩
  have hmidu : points M ≠ univ := fun h => by
    have : (0 : ℂ) ∈ H := hmidH 0 (by rw [h]; exact mem_univ _)
    exact lt_irrefl (0 : ℝ) this
  set F' : ℂ → ℂ := fun u => Φ u + z with hF'
  have hFi : InjOn F' (points M) := fun u hu v hv h => hΦi hu hv (add_right_cancel h)
  have hFd : DifferentiableOn ℂ F' (points M) := hΦd.add_const z
  obtain ⟨hVp, hC⟩ := conf_of (W := M) (f := F') (a := A) (sc_convex hmidc hmidn hmidu) hFd hFi hA
    (fun u hu => by rw [hF', deriv_add_const]; exact hArg u hu)
  set V' := imW F' M with hV'
  set G' := Function.invFunOn F' (points M) with hG'
  have hV'V : V' ≤ Vb := by
    show points V' ⊆ points Vb
    rw [hVp]; rintro _ ⟨u, hu, rfl⟩; exact hin u hu
  obtain ⟨en, hen⟩ := exists_enum_dense hq hV'V (by rw [hVp]; exact hmidn.image _)
  -- the list and the windows in the half-plane
  have hpd := hC.pull_dense hq hV'V hen
  have hpb := hC.pull_basis hw hV'V
  obtain ⟨b, b1, b2, b3⟩ := exists_outer (M := M) (bounded_mid a)
  set q₀ := mix (fun n => G' (q (en n))) b with hq₀
  have hq₀d : denseList hWin q₀ := mix_dense (S := points M) (hpd.1.trans hmidle) b1
    (fun x hx => hpd.2 hx.2) b3
  let ιo := {l // ¬ closure (points (ratW (points hWin) l).2) ⊆ points M}
  set w₀ := Sum.elim (pullW G' w (points V')) fun l : ιo => ratW (points hWin) l.1 with hw₀
  have hrb := ratW_basis (points hWin)
  have hw₀b : Basis (points hWin) w₀ := by
    refine ⟨fun l => ?_, fun K D hK hKc hD hKD hDN => ?_⟩
    · rcases l with l | l
      · have := hpb.pair l
        exact ⟨this.c1, this.c2, this.ins, this.cpt, this.sub.trans hmidle⟩
      · exact hrb.pair l.1
    · by_cases hKM : K ⊆ points M
      · obtain ⟨l, l1, l2⟩ := hpb.ex K (D ∩ points M) hK hKc (hD.inter M.isOpen) (subset_inter hKD hKM)
          inter_subset_right
        exact ⟨.inl l, l1, l2.trans inter_subset_left⟩
      · obtain ⟨l, l1, l2⟩ := hrb.ex K D hK hKc hD hKD hDN
        exact ⟨.inr ⟨l, fun h => hKM ((l1.trans (subset_closure.trans (hrb.pair l).ins.2)).trans
          (subset_closure.trans h))⟩, l1, l2⟩
  -- the laws in the half-plane
  have hHG : Greenian hWin := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N4_1.hWin_adm'⟩
  have hHm : Harmonic (points hWin) (Word.bare.mean k) := (N4_1.mean_spec' k Word.bare).1
  have hlaw : (IGBlueprint.paired k Word.bare).map Prod.snd = gffLaw hWin (Word.bare.mean k) := N4_1.paired_snd' hk.1 hbr.1
  have f1 := ae_chartK (q := q) (e := en) hM hC hHG hmidle hHm 0 hw hV'V
  rw [← hlaw] at f1
  filter_upwards [bare_facts hk, ae_of_ae_map measurable_snd.aemeasurable f1,
    bare_capK hk hS hM X.ha one_pos hq₀d hw₀b] with y y1 y2 y3
  refine ⟨y1, fun U h hU hf t t' ht htt ht1 hcap O' D hO' hD hrO hsD => ?_⟩
  have hV'U : V' ≤ U := by
    show points V' ⊆ points U
    rw [hVp]; rintro _ ⟨u, hu, rfl⟩; exact hU u hu
  have hch : ChartK k 0 M V' F' G' q en w y.2 h :=
    y2 U h hV'U fun O _ hO => hf O (subset_closure.trans hO)
  -- the stretch is compact in the cap
  have hcv : ∀ s ∈ Icc t t', value (y.1.run s) ∈ kcap a (1 / 4) ∧ y.1.run s = pt (value (y.1.run s)) :=
    fun s hs => by
      obtain ⟨x, hx, h2⟩ := hcap s ⟨ht.trans_le hs.1, hs.2⟩
      rw [← h2]; exact ⟨hx, rfl⟩
  set K := (fun s => value (y.1.run s)) '' Icc t t' with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run y.1).continuousOn (s := Icc t t')).congr
      fun x hx => (hcv x hx).2.symm)
  have hKm : K ⊆ points M := by
    rintro _ ⟨x, hx, rfl⟩; exact kcap_mid one_pos (hcv x hx).1
  have hKT : (y.1.part t t').trace ⊆ pt '' K := by
    rw [part_eq_partOf, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    have hu : t + (t' - t) * (u : ℝ) ∈ Icc t t' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, ← run_ex]
    exact ⟨_, ⟨_, hu, rfl⟩, (hcv _ hu).2.symm⟩
  have oO : IsOpen (points M ∩ F' ⁻¹' O') := hFd.continuousOn.isOpen_inter_preimage M.isOpen hO'
  have oD : IsOpen (points M ∩ F' ⁻¹' D) := hFd.continuousOn.isOpen_inter_preimage M.isOpen hD
  have ht0 : t ∈ Icc t t' := ⟨le_rfl, htt.le⟩
  have g1 := y3 t t' ht htt ht1 hcap (points M ∩ F' ⁻¹' O') (points M ∩ F' ⁻¹' D) oO oD inter_subset_left
    ⟨_, ⟨hKm ⟨t, ht0, rfl⟩, hrO⟩, (hcv t ht0).2.symm⟩ (hKT.trans (image_mono (by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨hKm ⟨x, hx, rfl⟩, hsD x hx⟩)))
  have g2 := g1.of_mix inter_subset_left b2 (fun l => subset_closure.trans (hpb.pair l).ins.2) fun l => l.2
  refine (hch.push hC hw hV'V hen hKc hKm hKT g2).mono ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact hu.1.2
  · rintro _ ⟨u, hu, rfl⟩; exact hu.1.2

end IGBlueprint.Lib.N27_5Fin
