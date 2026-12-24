import IGBlueprint.Lib.N78_MzwHul
import IGBlueprint.Lib.N78_MzwCmp

/-!
# Node 78.1, `PathFarStep`, 5: the integer at a run point, seen from a wall

A stage with a simple path to ∞ and its clock `κ`; `φ` is univalent with values in the half plane off the path from the time `t'` on. `core`: at a run point `x₀ = e x₁` the limit
`2πn` of `A + arg f_T'` is given by the integer `m` of a wall, by the order of the wall and `x₀`, and by the sign of `f_T (φ x₀)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate Rides)
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N78_Mva (bar)
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
open QuantumZipper (fwdHull fwdMap logDerivFwd Hbar)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ e : ℂ → ℂ} {A B : ℂ → ℝ} {κ : ℝ → ℝ≥0}

/-- A stage with a simple path to ∞, and the clock of the path. -/
structure Ck (a : Stage) (κ : ℝ → ℝ≥0) : Prop where
  simple : a.path.Simple
  pole : a.path.run 1 = pole
  mono : StrictMonoOn κ (Ico 0 1)
  cont : ContinuousOn κ (Ico 0 1)
  lt : ∀ r ∈ Ico (0 : ℝ) 1, (κ r : ℝ≥0∞) < a.life
  surj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → ∃ r ∈ Ico (0 : ℝ) 1, κ r = t
  run : ∀ r ∈ Ico (0 : ℝ) 1, a.path.run r = pt (a.η (κ r))

theorem exists_ck (E : Env k w a G) (hX : a.path.Simple) (h1 : a.path.run 1 = pole) : ∃ κ, Ck a κ := by
  obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock E.reg E.pos 0
  exact ⟨κ, hX, h1, R.mono, R.cont, R.lt, R.surj, hrun⟩

/-- The argument seen from the run point, moved along the later path. -/
theorem later_turn (E : Env k w a G) (K : Ck a κ) {τ₀ : ℝ} (h0 : τ₀ ∈ Ico (0 : ℝ) 1) :
    ∃ Θ : ℂ → ℝ, (∀ z, (∀ r ∈ Ico τ₀ 1, a.η (κ r) ≠ z) → ContinuousAt Θ z ∧ ArgOf (Θ z) (a.η (κ τ₀) - z)) ∧
      ∀ p : ℝ, (∀ r ∈ Ico τ₀ 1, a.η (κ r) ≠ p) → Θ p = (a.η (κ τ₀) - p).arg := by
  have hs : Ico τ₀ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left h0.1
  refine exists_turn (c := fun r => a.η (κ r)) h0.2 (E.reg.cont.comp_continuousOn (K.cont.mono hs)) (fun r hr => E.reg.gen.2.1 _ (K.lt r (hs hr)).le) ?_
  refine N27_4Fin.norm_of_pole ?_
  have h2 : Tendsto a.path.run (𝓝[<] 1) (𝓝 pole) := K.pole ▸ ((N17_2Window.continuous_run a.path).tendsto 1).mono_left nhdsWithin_le_nhds
  exact h2.congr' (by filter_upwards [Ico_mem_nhdsLT one_pos] with r hr using K.run r hr)

/-- **The wall points are not on the later path.** -/
theorem off_wall (E : Env k w a G) (K : Ck a κ) {t' : ℝ} (ht' : 0 ≤ t') (hφ : ∀ u ∈ QH, ∀ r ∈ Ico t' 1, φ u ≠ a.η (κ r)) {s u : ℝ} {zf : ℝ → ℝ} (hE : Edge φ s u zf)
    {x : ℝ} (hx : x ∈ Ioo s u) : ∀ r ∈ Ico t' 1, a.η (κ r) ≠ (zf x : ℂ) := by
  intro r hr he
  have hs : Ico t' 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left ht'
  obtain ⟨δ, hδ, h1⟩ := hE.onto x hx 1 one_pos
  have h2 : ContinuousWithinAt (fun r => a.η (κ r)) (Ico t' 1) r := (E.reg.cont.comp_continuousOn (K.cont.mono hs)) r hr
  have h3 : ∀ᶠ q in 𝓝[≥] r, a.η (κ q) ∈ ball (zf x : ℂ) δ := by
    have h4 : 𝓝[≥] r ≤ 𝓝[Ico t' 1] r := by
      rw [← nhdsWithin_Ico_eq_nhdsGE hr.2]; exact nhdsWithin_mono _ (Ico_subset_Ico_left hr.1)
    exact h4 (h2.eventually (by simp only [he]; exact ball_mem_nhds _ hδ))
  obtain ⟨b, hb, h5⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hr.2).1 h3
  have hb : r < b := hb
  have hc : min b ((r + 1) / 2) ∈ Ico (0 : ℝ) 1 := ⟨(hs hr).1.trans (le_min hb.le (by linarith [hr.2])), (min_le_right _ _).trans_lt (by linarith [hr.2])⟩
  have hrc : r < min b ((r + 1) / 2) := lt_min hb (by linarith [hr.2])
  obtain ⟨q', hq, hq'⟩ := N42_4Fin.strand_int E.reg (K.mono (hs hr) hc hrc) (K.lt _ hc).le
  obtain ⟨q, hq0, rfl⟩ := K.surj q' ((ENNReal.coe_lt_coe.2 hq.2).trans (K.lt _ hc))
  have h6 : r < q := (K.mono.lt_iff_lt (hs hr) hq0).1 hq.1
  have h7 : q < min b ((r + 1) / 2) := (K.mono.lt_iff_lt hq0 hc).1 hq.2
  obtain ⟨y, hy, h8⟩ := h1 (a.η (κ q)) ⟨hq', h5 ⟨h6.le, h7.trans_le (min_le_left _ _)⟩⟩
  exact hφ y hy.1 q ⟨hr.1.trans h6.le, hq0.2⟩ h8

/-- A flat piece of the half plane next to `y₀` which has no later point and reaches a free wall. -/
theorem flat_side (E : Env k w a G) (K : Ck a κ) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hT0 : 0 < κ ρ) {y₀ : ℝ} (hy : y₀ ∈ Ioo (bL (drv a) (κ ρ)) (bR (drv a) (κ ρ))) (h0 : y₀ ≠ 0) :
    ∃ c d M u v δ : ℝ, 0 < δ ∧ y₀ ∈ Ioo c d ∧ M ∈ Ioo c d ∧ M ∈ Ioo u v ∧ (∀ y ∈ Ioo u v, bR (drv a) (κ ρ) < y ∨ y < bL (drv a) (κ ρ)) ∧ (0 < y₀ → y₀ < M) ∧ (y₀ < 0 → M < y₀) ∧
      ∀ z ∈ Hbar, z.re ∈ Ioo c d → z.im < δ → pt (zipMap a (κ ρ) z) ∉ a.path.run '' Icc ρ 1 := by
  have hl := K.lt ρ hρ
  have hF : IsClosed (a.path.run '' Icc ρ 1) := (isCompact_Icc.image (N17_2Window.continuous_run a.path)).isClosed
  have hoff : ∀ y : ℝ, y ∈ Icc (bL (drv a) (κ ρ)) (bR (drv a) (κ ρ)) → y ≠ 0 → pt (zipMap a (κ ρ) (y : ℝ)) ∉ a.path.run '' Icc ρ 1 := fun y h1 h2 =>
    off_future E K.simple K.mono K.surj K.run hρ rfl hT0 hl (N27_4Fin.real_mem_Hbar y) (by exact_mod_cast h2) (in_past_cl E hT0 hl (hy.1.trans hy.2) h1)
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · obtain ⟨δ, hδ, h2⟩ := flat E.reg hT0 hl.le hF hy.1.le fun y h3 => hoff y ⟨h3.1, h3.2.trans hy.2.le⟩ (h3.2.trans_lt h1).ne
    exact ⟨_, _, bL (drv a) (κ ρ) - δ / 2, bL (drv a) (κ ρ) - δ, bL (drv a) (κ ρ), δ, hδ, ⟨by linarith [hy.1], by linarith⟩, ⟨by linarith, by linarith [hy.1]⟩, ⟨by linarith, by linarith⟩,
      fun y h3 => .inr h3.2, fun h => absurd h (lt_asymm h1), fun _ => by linarith [hy.1], h2⟩
  · obtain ⟨δ, hδ, h2⟩ := flat E.reg hT0 hl.le hF hy.2.le fun y h3 => hoff y ⟨hy.1.le.trans h3.1, h3.2⟩ (h1.trans_le h3.1).ne'
    exact ⟨_, _, bR (drv a) (κ ρ) + δ / 2, bR (drv a) (κ ρ), bR (drv a) (κ ρ) + δ, δ, hδ, ⟨by linarith, by linarith [hy.2]⟩, ⟨by linarith [hy.2], by linarith⟩, ⟨by linarith, by linarith⟩,
      fun y h3 => .inl h3.1, fun _ => by linarith [hy.2], fun h => absurd h (lt_asymm h1), h2⟩

/-- Continuity up to two intervals. -/
theorem cont_two {s t s' u' : ℝ} (h1 : ContinuousOn φ (QH ∪ bar s t)) (h2 : ContinuousOn φ (QH ∪ bar s' u')) : ContinuousOn φ (QH ∪ bar s t ∪ bar s' u') := by
  have key : ∀ {s t s' u' x : ℝ}, ContinuousOn φ (QH ∪ bar s t) → x ∈ Ioo s t → ContinuousWithinAt φ (QH ∪ bar s t ∪ bar s' u') x := fun {s t s' u' x} h hx => by
    refine (h x (.inr ⟨x, hx, rfl⟩)).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Complex.continuous_re.tendsto (x : ℂ)).eventually (Ioo_mem_nhds (a := s) (b := t) (by simpa using hx.1) (by simpa using hx.2)))]
      with v hv hv'
    rcases hv with hv | ⟨y, -, rfl⟩
    · exact hv
    · exact .inr ⟨y, by simpa using hv', rfl⟩
  rintro z ((hz | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
  · exact ((h1.mono subset_union_left).continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousWithinAt
  · exact key h1 hx
  · rw [union_right_comm]; exact key h2 hx

/-- **The integer at a run point.** -/
theorem core (E : Env k w a G) (K : Ck a κ) (hd : DifferentiableOn ℂ φ QH) (hi : InjOn φ QH) (hm : MapsTo φ QH QH) (hA : Lift QH φ A) {t' : ℝ} (ht' : 0 ≤ t')
    (hφ : ∀ u ∈ QH, ∀ r ∈ Ico t' 1, φ u ≠ a.η (κ r)) {s' u' : ℝ} {m : ℤ} (hsu : s' < u') (hcw : ContinuousOn φ (QH ∪ bar s' u')) (hw : OnWall φ A s' u' m)
    {s t x₀ : ℝ} (hcr : ContinuousOn φ (QH ∪ bar s t)) (hx₀ : x₀ ∈ Ioo s t) {τ₀ ρ : ℝ} (h0 : τ₀ ∈ Ico t' 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) (h0ρ : τ₀ < ρ) (e0 : φ x₀ = a.η (κ τ₀))
    (hed : DifferentiableOn ℂ e QH) (hem : MapsTo e QH QH) (hei : InjOn e QH) {u₁ w₁ u₂ w₂ x₁ : ℝ} {ze zν : ℝ → ℝ} (hEe : Edge e u₁ w₁ ze) (hx₁ : x₁ ∈ Ioo u₁ w₁) (hze : ze x₁ = x₀)
    {s₂ t₂ : ℝ} (C : Ch a (φ ∘ e) B s₂ t₂) (hal : ∀ v ∈ QH, (φ ∘ e) v ∉ fwdHull (drv a) (κ ρ)) (hEν : Edge (mu a (κ ρ) (φ ∘ e)) u₂ w₂ zν) (hx₂ : x₁ ∈ Ioo u₂ w₂)
    (hy : zν x₁ ∈ Ioo (bL (drv a) (κ ρ)) (bR (drv a) (κ ρ))) (hy0 : zν x₁ ≠ 0) {n : ℝ}
    (hn : Tendsto (fun v => A (e v) + (logDerivFwd (drv a) (κ ρ) (φ (e v))).im) (𝓝[QH] (x₁ : ℂ)) (𝓝 (2 * π * n))) :
    ∃ I I' : ℝ, n = I' - I + m ∧ (u' ≤ x₀ → I = 0) ∧ (x₀ ≤ s' → I = 1) ∧ (0 < zν x₁ → I' = 1) ∧ (zν x₁ < 0 → I' = 0) := by
  have hreg := E.reg
  have hs : Ico t' 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left ht'
  have hT0 : 0 < κ ρ := bot_le.trans_lt (K.mono (hs h0) hρ h0ρ)
  have hl := K.lt ρ hρ
  have hnb : (𝓝[QH] (x₁ : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x₁
  have hHcl : ∀ x : ℝ, (x : ℂ) ∈ closure QH := fun x => N29_7Fin.H_mem_closure (by simp)
  obtain ⟨Θ, t1, t2⟩ := later_turn E K (hs h0)
  -- the map `φ`
  have U : Un φ (QH ∪ bar s t ∪ bar s' u') := ⟨fun z hz => .inl (.inl hz), by
    rintro z ((hz | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    · exact le_of_lt hz
    · simp
    · simp, hd, hi, cont_two hcr hcw⟩
  obtain ⟨Λ, hΛ⟩ := exists_sv U hA
  obtain ⟨x, hxs, hxu⟩ := exists_between hsu
  have hx : x ∈ Ioo s' u' := ⟨hxs, hxu⟩
  have lw : ∀ y ∈ Ioo s' u', Tendsto φ (𝓝[QH] (y : ℂ)) (𝓝 (φ y)) := fun y hy => (hcw y (.inr ⟨y, hy, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  obtain ⟨zf, hE⟩ := exists_edge hd hm hi (a := s') (b := u') fun y hy => by
    have := (Complex.continuous_im.tendsto _).comp (lw y hy)
    rwa [(hw y hy).1] at this
  have hzf : φ x = (zf x : ℂ) := by
    have : (𝓝[QH] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
    exact tendsto_nhds_unique (lw x hx) (hE.lim x hx)
  have hoffx : ∀ r ∈ Ico τ₀ 1, a.η (κ r) ≠ (zf x : ℂ) := fun r hr => off_wall E K ht' hφ hE hx r ⟨h0.1.trans hr.1, hr.2⟩
  have hφ0 : ∀ z ∈ QH, φ z ≠ φ x₀ := fun z hz => e0 ▸ hφ z hz τ₀ h0
  obtain ⟨I, i1, i2, i3⟩ := comb (m := m) U hΛ hm hx (fun y hy => .inr ⟨y, hy, rfl⟩) (fun y hy => (hw y hy).1) (hw x hx).2 (x₀ := x₀) (.inl (.inr ⟨x₀, hx₀, rfl⟩))
    (by rw [e0, hzf]; exact hoffx τ₀ ⟨le_rfl, h0.2⟩) (R := QH) Subset.rfl N29_7Fin.convex_H.isPreconnected (hHcl x) (Θ := Θ)
    (fun z hz => by rw [e0]; exact t1 _ fun r hr => (hφ z hz r ⟨h0.1.trans hr.1, hr.2⟩).symm) (by rw [hzf]; exact (t1 _ hoffx).1) (by rw [e0, hzf]; exact t2 _ hoffx) hφ0
  -- the inverse Loewner map
  have hp := zip_plate hreg hT0 hl.le
  have U' : Un (zipMap a (κ ρ)) Hbar := ⟨QuantumZipper.H_subset_Hbar, fun z hz => hz, hp.hol, hp.inj, hp.cont⟩
  obtain ⟨Λ', hΛ'⟩ := exists_sv U' hp.lift
  obtain ⟨c, d, M, u, v, δ, hδ, f1, f2, f3, f4, f5, f6, f7⟩ := flat_side E K hρ hT0 hy hy0
  have le0 : Tendsto e (𝓝[QH] (x₁ : ℂ)) (𝓝[QH] (x₀ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hze ▸ hEe.lim x₁ hx₁, by filter_upwards [self_mem_nhdsWithin] with v hv using hem hv⟩
  have hG0 : zipMap a (κ ρ) (zν x₁) = φ x₀ := (zip_at hreg hT0 hl.le (l := 𝓝[QH] (x₁ : ℂ)) (f := φ ∘ e)
    (by filter_upwards [self_mem_nhdsWithin] with v hv using mem_out E C hal hv)
    (((hcr x₀ (.inr ⟨x₀, hx₀, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)).comp le0) (hEν.lim x₁ hx₂)).2
  obtain ⟨p, g1, g2⟩ := far_free hreg hT0 hl.le (f4 M f3)
  set O : Set ℂ := {z | z.re ∈ Ioo c d ∧ z.im < δ} with hO
  have hOo : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hOc : Convex ℝ (O ∩ QH) :=
    (((convex_Ioo c d).is_linear_preimage Complex.reLm.isLinear).inter (convex_halfSpace_im_lt δ)).inter N29_7Fin.convex_H
  have g3 : ∀ z ∈ O ∩ QH, ∀ r ∈ Ico τ₀ 1, a.η (κ r) ≠ zipMap a (κ ρ) z := fun z hz r hr he => by
    have hr0 : r ∈ Ico (0 : ℝ) 1 := ⟨(hs h0).1.trans hr.1, hr.2⟩
    rcases le_total r ρ with h | h
    · exact N65_1Fin.zip_not hreg hT0 hl.le hz.2 (K.mono.monotoneOn hr0 hρ h) he.symm
    · exact f7 z (QuantumZipper.H_subset_Hbar hz.2) hz.1.1 hz.1.2 ⟨r, ⟨h, hr.2.le⟩, by rw [K.run r hr0, he]⟩
  have g4 : ∀ r ∈ Ico τ₀ 1, a.η (κ r) ≠ (p : ℂ) := fun r hr he => by
    have hr0 : r ∈ Ico (0 : ℝ) 1 := ⟨(hs h0).1.trans hr.1, hr.2⟩
    rcases le_total r ρ with h | h
    · exact g1 (he ▸ past_cl E hT0 hl (K.mono.monotoneOn hr0 hρ h))
    · exact f7 M (N27_4Fin.real_mem_Hbar M) (by simpa using f2) (by simpa using hδ) ⟨r, ⟨h, hr.2.le⟩, by rw [K.run r hr0, he, g2]⟩
  have g5 : ∀ z ∈ QH, zipMap a (κ ρ) z ≠ zipMap a (κ ρ) (zν x₁) := fun z hz => by
    rw [hG0, e0]; exact N65_1Fin.zip_not hreg hT0 hl.le hz (K.mono (hs h0) hρ h0ρ).le
  have hMO : ∀ y : ℝ, y ∈ Ioo c d → (y : ℂ) ∈ O := fun y hy => ⟨by simpa using hy, by simpa using hδ⟩
  obtain ⟨I', j1, j2, j3⟩ := comb (m := 0) U' hΛ' hp.up f3 (fun y _ => N27_4Fin.real_mem_Hbar y) (fun y hy => by
      obtain ⟨p', -, h⟩ := far_free hreg hT0 hl.le (f4 y hy)
      rw [h, Complex.ofReal_im]) (by simpa using far_arg hreg hT0 hl.le (f4 M f3)) (x₀ := zν x₁) (N27_4Fin.real_mem_Hbar _)
    (by rw [hG0, e0, g2]; exact g4 τ₀ ⟨le_rfl, h0.2⟩) (R := O ∩ QH) inter_subset_right hOc.isPreconnected (hOo.inter_closure ⟨hMO M f2, hHcl M⟩) (Θ := Θ)
    (fun z hz => by rw [hG0, e0]; exact t1 _ (g3 z hz)) (by rw [g2]; exact (t1 _ g4).1) (by rw [hG0, e0, g2]; exact t2 _ g4) fun z hz => g5 z hz.2
  -- the comparison
  have hback : ∀ v ∈ QH, zipMap a (κ ρ) (mu a (κ ρ) (φ ∘ e) v) = φ (e v) := fun v hv => zip_fwd hreg hl.le (mem_out E C hal hv)
  have hμm := mu_maps E C hal
  have key := local_int U hΛ hed hem hei U' hΛ' (mu_diff E C hal) hμm (mu_inj E C hal) hEe hEν hx₁ hx₂ (by rw [hze]; exact .inl (.inr ⟨x₀, hx₀, rfl⟩))
    (N27_4Fin.real_mem_Hbar _) (by rw [hze]; exact hφ0) g5 (fun v hv => (hback v hv).symm) (n := n) (hn.congr' (by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h1 : a.unzip (κ ρ) (mu a (κ ρ) (φ ∘ e) v) = φ (e v) := by rw [← zip_eq hreg hl.le (hμm hv)]; exact hback v hv
      show _ = A (e v) - -(logDerivFwd (drv a) (κ ρ) (a.unzip (κ ρ) (mu a (κ ρ) (φ ∘ e) v))).im
      rw [h1, sub_neg_eq_add]))
  obtain ⟨v, h1, h2, h3⟩ := (key.and (((hEν.lim x₁ hx₂).eventually (hOo.mem_nhds (hMO _ f1))).and self_mem_nhdsWithin)).exists
  have h4 := i3 (e v) (hem h3)
  have h5 := j3 (mu a (κ ρ) (φ ∘ e) v) ⟨h2, hμm h3⟩
  rw [hback v h3, h4] at h5
  rw [hze] at h1
  refine ⟨I, I', ?_, fun h => i1 (hxu.trans_le h), fun h => i2 (h.trans_lt hxs), fun h => j2 (f5 h), fun h => j1 (f6 h)⟩
  have h6 : 2 * π * n = 2 * π * (I' - I + m) := by push_cast at h5; linarith
  exact mul_left_cancel₀ (by positivity) h6

end IGBlueprint.Lib.N78_Mzw
