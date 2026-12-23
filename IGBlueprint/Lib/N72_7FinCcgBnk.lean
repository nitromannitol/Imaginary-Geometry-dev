import IGBlueprint.Lib.N72_7FinCcgFlo
import IGBlueprint.Lib.N72_7FinCcgMap
import IGBlueprint.Lib.N72_7FinCwaWal

/-!
# Node 72.7, `CcpPic`: the wall is a piece of the left bank

`wall_bank`: just before the start of the lap the left bank runs on the image of the line just above the lifted tip, and this image is not on the circle. `high_of`: at a late time
`v` the same points are the values just above the last mark. `down_of`: so the chart takes the piece from `1` to `0` to a piece of the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_3Fin.Lap (dn cu em dn_inj cu_dn dn_cont)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverInv_step)
open QuantumZipper (Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

theorem em_cl {W : Angle} {τ : ℝ≥0} (hA : AllGen W) (y : ℝ) : 0 ≤ (em W τ (y : ℂ)).im :=
  (radialCoverInv_spec hA.cont (hA.gen0 τ)).2.2.1 (N72_3Fin.Lap.em_nonneg (Complex.ofReal_im y).ge)

/-- **The wall in the coordinate of the cover.** -/
theorem wall_bank (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hte : (banks p x .left).run t = d.lap.start) (hf : FreeBefore (banks p x .left) t) :
    ∃ v₁ ∈ Ioo 0 t, ∃ y₁ : ℝ, 0 < y₁ ∧ ∀ y : ℝ, y ∈ Icc 0 y₁ → dn (em x.1.W (T p x.1) (y : ℂ)) ∈ (banks p x .left).run '' Icc v₁ t ∧ (0 < y → 0 < (em x.1.W (T p x.1) (y : ℂ)).im) := by
  have hA := hg.sound.gen
  set B := banks p x .left with hB
  have hBs : B.Simple := (banks_chord hs .left).1
  have hpart : (B.part 0 t) = (d.walls .left).map d.embed := by
    obtain ⟨t', ht', a, b⟩ := start_time hg hp hs hd
    rwa [← hBs ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (hte.trans a.symm)] at b
  obtain ⟨v, hv, h1⟩ := left_seg hg hp hd hc ht hpart
  obtain ⟨l, hl, h2⟩ := hf
  have hEc := emb_cont hd.rcd
  obtain ⟨hEi, hEm⟩ := emb_em hg hd.rcd
  have hBc : Continuous B.run := N60_4Fin.run_cont B
  set v₁ := max v l with hv₁
  have hv1 : v₁ ∈ Ioo 0 t := ⟨lt_max_of_lt_left hv.1, max_lt hv.2 hl.2⟩
  set P : Sph → Sph := Function.invFunOn d.embed (closure half) with hP
  have hPc : ContinuousOn P (d.embed '' closure half) := LiftedFuture.continuousOn_invFunOn isClosed_closure.isCompact hEc hEi
  have hPe : ∀ y : ℝ, P (d.embed (realPt y)) = realPt y := fun y => hEi.leftInvOn_invFunOn (real_cl y)
  have hY : ∀ u ∈ Icc v₁ t, ∃ y : ℝ, 0 ≤ y ∧ B.run u = d.embed (realPt y) := fun u hu => by
    obtain ⟨y, hy, e⟩ := h1 u ⟨(le_max_left _ _).trans hu.1, hu.2⟩
    exact ⟨y, hy.1, e⟩
  have hPB : ContinuousOn (fun u => P (B.run u)) (Icc v₁ t) := hPc.comp hBc.continuousOn fun u hu => by
    obtain ⟨y, -, e⟩ := hY u hu; exact ⟨_, real_cl y, e.symm⟩
  set Y : ℝ → ℝ := fun u => (value (P (B.run u))).re with hYd
  have hYe : ∀ u ∈ Icc v₁ t, ∀ y : ℝ, B.run u = d.embed (realPt y) → Y u = y := fun u _ y e => by
    show (value (P (B.run u))).re = y
    rw [e, hPe, show value (realPt y) = (y : ℂ) from rfl, Complex.ofReal_re]
  have hYc : ContinuousOn Y (Icc v₁ t) := fun u hu => by
    obtain ⟨y, -, e⟩ := hY u hu
    have h3 : ContinuousAt value (P (B.run u)) := by rw [e, hPe]; exact N59_2Fin.continuousAt_value
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => P (B.run u)) h3 (hPB u hu))
  have ha : v₁ ∈ Icc v₁ t := ⟨le_rfl, hv1.2.le⟩
  have hb : t ∈ Icc v₁ t := ⟨hv1.2.le, le_rfl⟩
  have h01 : ∀ u ∈ Icc v₁ t, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hv1.1.le.trans hu.1, hu.2.trans ht.2.le⟩
  have hYt : Y t = 0 := hYe t hb 0 (hte.trans (lap_start hd.rcd).1)
  obtain ⟨y₁, hy1, e1⟩ := hY v₁ ha
  have hy1' : 0 < y₁ := hy1.lt_of_ne fun h => by
    rw [← h, ← (lap_start hd.rcd).1, ← hte] at e1
    exact hv1.2.ne (hBs (h01 _ ha) (h01 _ hb) e1)
  refine ⟨v₁, hv1, y₁, hy1', fun y hy => ?_⟩
  obtain ⟨u, hu, e2⟩ := intermediate_value_Icc' hv1.2.le hYc (show y ∈ Icc (Y t) (Y v₁) by rw [hYt, hYe v₁ ha y₁ e1]; exact hy)
  obtain ⟨y', -, e3⟩ := hY u hu
  have e4 : y' = y := (hYe u hu y' e3).symm.trans e2
  rw [e4, hEm] at e3
  refine ⟨⟨u, hu, e3⟩, fun hy0 => (em_cl hA y).lt_of_ne fun h0 => ?_⟩
  have hut : u < t := hu.2.lt_of_ne fun h => by rw [h, hYt] at e2; exact hy0.ne e2
  refine h2 u ⟨(le_max_right _ _).trans hu.1, hut⟩ ?_
  set w := em x.1.W (T p x.1) (y : ℂ) with hw
  have h3 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (h0.symm.trans (Complex.ofReal_im _).symm)
  by_cases h4 : w.re = 0
  · exfalso
    have h5 : B.run u = B.run 1 := by
      rw [e3, h3, h4, Complex.ofReal_zero]
      exact (N33_1Fin.exchange_zero).trans (bank_ends hs .left).2.symm
    exact (hut.trans ht.2).ne (hBs (h01 u hu) ⟨zero_le_one, le_rfl⟩ h5)
  · exact ⟨-(w.re)⁻¹, by rw [e3, h3, dn_real h4, Complex.ofReal_re]⟩

/-- **The values just above the last mark.** -/
theorem high_of (hg : Good p x.1) (hr : d.record p x) {v : ℝ≥0} (h : Tim p x.1 v) {y₁ : ℝ} (hy₁ : 0 < y₁) :
    ∃ s₀ > 0, (∀ s ∈ Icc 0 s₀, ∃ y ∈ Icc 0 y₁, (0 < s → 0 < y) ∧
      radialCoverInv x.1.W v ((x.1.V (lst p) v + s : ℝ) : ℂ) = em x.1.W (T p x.1) (y : ℂ)) ∧
      InjOn (fun s : ℝ => radialCoverInv x.1.W v ((x.1.V (lst p) v + s : ℝ) : ℂ)) (Icc 0 s₀) := by
  have hA := hg.sound.gen
  obtain ⟨η, hη⟩ := h.wall
  set θ := x.1.W with hθ
  set τ := T p x.1 with hτ
  set A := x.1.V (lst p) v with hAd
  have hpi := Real.pi_pos
  set y₂ := min y₁ (1 / 4) with hy₂
  have hy2 : 0 < y₂ := lt_min hy₁ (by norm_num)
  set g : ℝ → ℝ := fun y => (coverStep θ v τ ((θ τ + 2 * π * y : ℝ) : ℂ)).re - A with hgd
  have hstep : ∀ y ∈ Icc 0 y₂, coverStep θ v τ ((θ τ + 2 * π * y : ℝ) : ℂ) = ((A + g y : ℝ) : ℂ) ∧ (0 < y → 0 < g y) := fun y hy => by
    rcases hy.1.lt_or_eq with h1 | h1
    · obtain ⟨a, b, -, -⟩ := hη (θ τ + 2 * π * y) ⟨by nlinarith, by nlinarith [hy.2.trans (min_le_right y₁ (1 / 4))]⟩
      have e : g y = η (θ τ + 2 * π * y) - A := by simp only [hgd]; rw [a, Complex.ofReal_re]
      rw [e, a]
      exact ⟨by congr 1; ring, fun _ => by linarith⟩
    · subst h1
      have e : coverStep θ v τ ((θ τ + 2 * π * 0 : ℝ) : ℂ) = ((A : ℝ) : ℂ) := by rw [mul_zero, add_zero]; exact h.tip
      have e' : g 0 = 0 := by simp only [hgd]; rw [e, Complex.ofReal_re, sub_self]
      rw [e, e', add_zero]; exact ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
  have hgc : ContinuousOn g (Icc 0 y₂) := by
    refine ContinuousOn.sub (Complex.continuous_re.comp_continuousOn ((Abt.step_cont hA).comp ?_ fun y _ => rb _)) continuousOn_const
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hg0 : g 0 = 0 := by
    simp only [hgd]; rw [mul_zero, add_zero, h.tip, Complex.ofReal_re, sub_self]
  have hm2 : y₂ ∈ Icc 0 y₂ := ⟨hy2.le, le_rfl⟩
  have hF : ∀ y ∈ Icc 0 y₂, radialCoverInv θ v ((A + g y : ℝ) : ℂ) = em θ τ (y : ℂ) := fun y hy => by
    rw [← (hstep y hy).1, ← coverInv_step hA h.lt.le (by simp)]
    unfold N72_3Fin.Lap.em; push_cast; rfl
  have key : ∀ s ∈ Icc 0 (g y₂), ∃ y ∈ Icc 0 y₂, g y = s := fun s hs =>
    intermediate_value_Icc hy2.le hgc (by rw [hg0]; exact hs)
  refine ⟨g y₂, (hstep y₂ hm2).2 hy2, fun s hs => ?_, fun s hs s' hs' e => ?_⟩
  · obtain ⟨y, hy, e⟩ := key s hs
    refine ⟨y, ⟨hy.1, hy.2.trans (min_le_left _ _)⟩, fun h0 => hy.1.lt_of_ne fun h1 => ?_, by rw [← e]; exact hF y hy⟩
    rw [← h1, hg0] at e; exact h0.ne e
  · obtain ⟨y, hy, e1⟩ := key s hs
    obtain ⟨y', hy', e2⟩ := key s' hs'
    dsimp only at e
    rw [← e1, ← e2, hF y hy, hF y' hy'] at e
    have := Fnr.em_injb hg hr (rb y) (rb y') e
    rw [← e1, ← e2, Complex.ofReal_injective this]

/-- The inverse of a simple run. (ADAPTED COPY of `LiftedFuture.continuousOn_invFunOn`.) -/
theorem inv_cont {Z : ℝ → Sph} {K : Set ℝ} (hK : IsCompact K) (hZ : ContinuousOn Z K) (hinj : InjOn Z K) : ContinuousOn (Function.invFunOn Z K) (Z '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨Z '' (K ∩ s), ((hK.inter_right hs).image_of_continuousOn (hZ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, z, hz, rfl⟩
    exact ⟨⟨z, ⟨hz, by have : Function.invFunOn Z K (Z z) ∈ s := h1; rwa [hinj.leftInvOn_invFunOn hz] at this⟩, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, ⟨hz, hzs⟩, rfl⟩, -⟩
    exact ⟨by show Function.invFunOn Z K (Z z) ∈ s; rwa [hinj.leftInvOn_invFunOn hz], z, hz, rfl⟩

/-- **A piece of a simple curve**, from its points. -/
theorem piece_of {B : Curve} (hB : B.Simple) {v₁ t : ℝ} (hv : v₁ ∈ Ioo 0 t) (ht : t < 1) {G : ℝ → Sph} (hG : ContinuousOn G (Icc 0 1)) (hi : InjOn G (Icc 0 1))
    (h1 : G 1 = B.run t) (hm : ∀ s ∈ Icc (0 : ℝ) 1, G s ∈ B.run '' Icc v₁ t) : ∃ l ∈ Ioo (0 : ℝ) t, Curve.ofFun G = B.part l t := by
  have hsub : Icc v₁ t ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨hv.1.le.trans hu.1, hu.2.trans ht.le⟩
  have hBi : InjOn B.run (Icc v₁ t) := fun a ha b hb e => hB (hsub ha) (hsub hb) e
  have hBc : Continuous B.run := N60_4Fin.run_cont B
  set P := Function.invFunOn B.run (Icc v₁ t) with hP
  have hPc : ContinuousOn P (B.run '' Icc v₁ t) := inv_cont isCompact_Icc hBc.continuousOn hBi
  set σ : ℝ → ℝ := fun s => P (G s) with hσ
  have hσm : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Icc v₁ t ∧ B.run (σ s) = G s := fun s hs =>
    ⟨Function.invFunOn_mem (hm s hs), Function.invFunOn_eq (hm s hs)⟩
  have hσc : ContinuousOn σ (Icc 0 1) := hPc.comp hG hm
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσi : InjOn σ (Icc 0 1) := fun a ha b hb e => hi ha hb (by rw [← (hσm a ha).2, ← (hσm b hb).2, e])
  have hσ1 : σ 1 = t := hBi (hσm 1 m1).1 ⟨hv.2.le, le_rfl⟩ ((hσm 1 m1).2.trans h1)
  have hmono : StrictMonoOn σ (Icc 0 1) := by
    rcases hσc.strictMonoOn_of_injOn_Icc' zero_le_one hσi with h | h
    · exact h
    · have := h m0 m1 zero_lt_one
      rw [hσ1] at this
      exact absurd (hσm 0 m0).1.2 (not_le.2 this)
  refine ⟨σ 0, ⟨hv.1.trans_le (hσm 0 m0).1.1, by rw [← hσ1]; exact hmono m0 m1 zero_lt_one⟩, ?_⟩
  have h2 := N47_2Fin.part_of zero_le_one hσc hmono.monotoneOn fun s hs => (hσm s hs).2
  rw [hσ1] at h2
  rw [h2]; congr 1; funext s; rw [sub_zero, one_mul, zero_add]

/-- **The piece of the bank.** -/
theorem down_of {F : ℂ → ℂ} {A c ρ₁ ε ρ : ℝ} (h : Loc F A c ρ₁ ε) (hρ : 0 < ρ) (hρ1 : ρ < ρ₁) {B : Curve} (hB : B.Simple) {v₁ t : ℝ} (hv : v₁ ∈ Ioo 0 t) (ht : t < 1)
    (h0 : dn (c : ℂ) = B.run t) (hm : ∀ s ∈ Icc 0 ρ₁, dn (F ((A + s : ℝ) : ℂ)) ∈ B.run '' Icc v₁ t) :
    ∃ l ∈ Ioo (0 : ℝ) t, (linePiece 1 0).map (cch F A ρ) = B.part l t := by
  have hc : Continuous (fun s : ℝ => realPt (1 + s * (0 - 1))) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hGc : ContinuousOn (fun s : ℝ => cch F A ρ (realPt (1 + s * (0 - 1)))) (Icc 0 1) := (cch_cont h hρ hρ1).comp hc.continuousOn fun s _ => real_cl _
  have hG0 : cch F A ρ (realPt 0) = dn (c : ℂ) := by
    show dn (F ((A : ℂ) + ρ * hdc (realPt 0))) = _
    rw [hdc_zero, mul_zero, add_zero, h.at_A]
  have k1 : InjOn (fun s : ℝ => cch F A ρ (realPt (1 + s * (0 - 1)))) (Icc 0 1) := fun a _ b _ e => by
    have := N72_3Fin.real_inj (cch_inj h hρ hρ1 (real_cl _) (real_cl _) e)
    linarith
  have k2 : (fun s : ℝ => cch F A ρ (realPt (1 + s * (0 - 1)))) 1 = B.run t := by
    dsimp only; rw [show (1 : ℝ) + 1 * (0 - 1) = 0 by ring, hG0, h0]
  have k3 : ∀ s ∈ Icc (0 : ℝ) 1, (fun s : ℝ => cch F A ρ (realPt (1 + s * (0 - 1)))) s ∈ B.run '' Icc v₁ t := fun s hs => by
    dsimp only
    rcases hs.2.lt_or_eq with h1 | h1
    · obtain ⟨m, hm1, e1⟩ := hdc_unit (y := 1 + s * (0 - 1)) ⟨by linarith, by linarith [hs.1]⟩
      show dn (F (gg A ρ _)) ∈ _
      rw [gg_real e1]
      exact hm _ ⟨(mul_pos hρ hm1.1).le, by nlinarith [hm1.2]⟩
    · rw [h1, show (1 : ℝ) + 1 * (0 - 1) = 0 by ring, hG0, h0]
      exact ⟨t, ⟨hv.2.le, le_rfl⟩, rfl⟩
  obtain ⟨l, hl, e⟩ := piece_of hB hv ht hGc k1 k2 k3
  exact ⟨l, hl, (N62_7Fin.map_ofFun hc.continuousOn hGc).trans e⟩

end IGBlueprint.Lib.N72_7Fin.Ccg
