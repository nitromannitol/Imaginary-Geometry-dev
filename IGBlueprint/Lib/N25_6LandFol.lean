import IGBlueprint.Lib.N25_6LandRigC
import IGBlueprint.S04Path
import IGBlueprint.Lib.N27_3FinRegs
import IGBlueprint.Lib.N25_6LandExt

/-!
# Node 25.6, landing: the chord follows the ray to its landing point

`Rig.follow`: if every stopped piece of the ray is the segment of one simple chord, and the ray, seen in the chart, stays in the
inner region and ends at the real point `1`, then the ray is simple and the chord has a fresh landing at `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg
open IGBlueprint.Lib.N24_3Fin hiding back

theorem im_of_closure {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  by_contra hn
  have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
    OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨p, ⟨w, hw, rfl⟩, hw'⟩ := mem_closure_iff.1 h _ ho ⟨z, not_le.1 hn, rfl⟩
  have h1 : 0 < w.im := pt_im_half.1 hw'
  exact lt_asymm h1 hw

/-- A chord which ends at the pole is outside a bounded set at some time before its end. -/
theorem exists_out {c : Curve} (hs : c.Simple) (h1 : c.run 1 = pole) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    ∃ b ∈ Ioo (0 : ℝ) 1, value (c.run b) ∉ B ∧ ∀ t ∈ Icc 0 b, c.run t ≠ pole := by
  obtain ⟨M, hM⟩ := hB.subset_closedBall 0
  have hcl : IsClosed (pt '' closedBall (0 : ℂ) M) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hp : c.run 1 ∈ (pt '' closedBall (0 : ℂ) M)ᶜ := by
    rw [h1]; rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), c.run t ∈ (pt '' closedBall (0 : ℂ) M)ᶜ :=
    (((N17_2Window.continuous_run c).tendsto 1).mono_left nhdsWithin_le_nhds).eventually (hcl.isOpen_compl.mem_nhds hp)
  obtain ⟨b, hb, hb'⟩ := (h2.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hne : ∀ t ∈ Icc 0 b, c.run t ≠ pole := fun t ht h => by
    have := hs ⟨ht.1, ht.2.trans hb'.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h1.symm)
    linarith [ht.2, hb'.2]
  refine ⟨b, hb', fun h => hb ⟨_, hM h, ?_⟩, hne⟩
  exact N4_5.pt_value' (hne b ⟨hb'.1.le, le_rfl⟩)

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {G₂ k₂ : ℂ → ℂ} {δ₂ d : ℝ}

theorem hat_f_inj (C : Tip K o G k₀ δ) {v v' : ℂ} (hv : v ∈ S0 δ) (hv' : v' ∈ S0 δ) (h : 0 ≤ v.im) (h' : 0 ≤ v'.im)
    (he : o.f (hat G k₀ v) = o.f (hat G k₀ v')) : v = v' := by
  have h1 := C.hat_im hv h
  have h2 := C.hat_im hv' h'
  exact C.chart.injS0 hv hv' (by rw [← inv_f C.hz h1, he, inv_f C.hz h2])

variable {r : ℕ → Radial} {b : ℕ → ℝ≥0} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem Rig.follow (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {w : Word}
    (hw : w.ready) (P : Tail o (nst G k₀ G₂ k₂ d) r b) {c : Curve} (hs : c.Simple)
    (h0 : c.start = pt 0) (h1 : c.run 1 = pole) (hcl : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half)
    (hedge : ∀ n, o.toEdge (nst G k₀ G₂ k₂ d n) (r n) = (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ d n) c)
    (hbd : Bornology.IsBounded (G₂ '' H)) {e : ℝ} (hbe : ∀ n, (b n : ℝ) ≤ e) {u : ℝ → ℂ}
    (huc : ContinuousOn u (Icc 0 e)) (hu0 : u 0 = 0) (hue : u e = 1) (huH : ∀ t ∈ Ioo 0 e, u t ∈ G₂ '' H)
    (hut : ∀ n, ∀ t : ℝ≥0, t ≤ b n → (t : ℝ) < e → (r n).tip t = o.f (hat G k₀ (u t))) :
    InjOn u (Ico 0 e) ∧ FreshLanding c 1 := by
  obtain ⟨bc, hbc, hout, hnp⟩ := exists_out hs h1 (B := closure (G₂ '' H)) hbd.closure
  have hall : ∀ t ∈ Icc 0 bc, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z := fun t ht => by
    have h2 := hcl t ⟨ht.1, ht.2.trans hbc.2.le⟩
    refine ⟨value (c.run t), ?_, (N4_5.pt_value' (hnp t ht)).symm⟩
    rw [← N4_5.pt_value' (hnp t ht)] at h2
    exact im_of_closure h2
  have hend : ∀ n : ℕ, value (c.run bc) ∉ closure (G₂ '' kcap ((n : ℝ) + 1) (d / 4)) := fun n h =>
    hout (closure_mono (image_mono fun v hv => hv.1) h)
  have hbc' : bc ∈ Ioc (0 : ℝ) 1 := ⟨hbc.1, hbc.2.le⟩
  set T : ℕ → ℝ := fun n => (o.exitClock (nst G k₀ G₂ k₂ d n) (r n) : ℝ) with hT
  choose F hF hFE φ hφc hφm hφ0 hφT hφv using fun n => R.phi L hw P hs h0 hbc' hall n (hend n) (hedge n)
  have hclk := fun n => R.clock P n
  have hTe : ∀ n, T n ∈ Ioo 0 e := fun n => ⟨NNReal.coe_pos.2 (hclk n).1,
    (NNReal.coe_lt_coe.2 (hclk n).2.1).trans_le (hbe n)⟩
  have he : 0 < e := (hTe 0).1.trans (hTe 0).2
  set cc : ℝ → ℂ := fun t => value (c.run t) with hcc
  have hφmem : ∀ n, ∀ t ∈ Icc 0 (T n), φ n t ∈ Icc 0 bc := fun n t ht => by
    constructor
    · rw [← hφ0 n]; exact (hφm n).monotoneOn ⟨le_rfl, (hTe n).1.le⟩ ht ht.1
    · refine le_trans ?_ (hF n).2.le
      rw [← hφT n]; exact (hφm n).monotoneOn ht ⟨(hTe n).1.le, le_rfl⟩ ht.2
  have hcim : ∀ t ∈ Icc 0 bc, 0 ≤ (cc t).im ∧ c.run t = pt (cc t) := fun t ht => by
    obtain ⟨z, h2, h3⟩ := hall t ht
    show 0 ≤ (value (c.run t)).im ∧ _ = pt (value (c.run t))
    rw [h3]; exact ⟨h2, rfl⟩
  have huS : ∀ t ∈ Ico 0 e, u t ∈ S0 δ ∧ 0 ≤ (u t).im := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h2 | h2
    · rw [← h2, hu0]; exact ⟨zero_mem_S0 R.C.chart.pos, le_rfl⟩
    · obtain ⟨z, hz, h3⟩ := huH t ⟨h2, ht.2⟩
      have h4 : 0 < (u t).im := by rw [← h3]; exact R.h₂.maps hz
      exact ⟨Or.inl h4, h4.le⟩
  -- the ray is the chord with another clock
  have key : ∀ n, ∀ t ∈ Icc 0 (T n), u t = cc (φ n t) := fun n t ht => by
    obtain ⟨h2, h3⟩ := hφv n t ht
    have h4 := hut n t.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ht.2).trans (hclk n).2.1.le)
      (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2.trans_lt (hTe n).2)
    rw [Real.coe_toNNReal _ ht.1] at h4
    have h5 := huS t ⟨ht.1, ht.2.trans_lt (hTe n).2⟩
    exact hat_f_inj R.C h5.1 h2 h5.2 (hcim _ (hφmem n t ht)).1 (h4.symm.trans h3)
  have hrun : ∀ n, ∀ t ∈ Icc 0 (T n), c.run (φ n t) = pt (u t) := fun n t ht => by
    rw [key n t ht]; exact (hcim _ (hφmem n t ht)).2
  have hlim : Tendsto T atTop (𝓝 e) := R.exit_tendsto huc hu0 huH hTe fun n => by
    rw [key n (T n) ⟨(hTe n).1.le, le_rfl⟩, show φ n (T n) = F n from hφT n]; exact hFE n
  have hex : ∀ t < e, ∃ n, t < T n := fun t ht => (hlim.eventually (lt_mem_nhds ht)).exists
  have hinjI : ∀ s ∈ Icc 0 bc, ∀ s' ∈ Icc 0 bc, c.run s = c.run s' → s = s' := fun s hs1 s' hs2 h =>
    hs ⟨hs1.1, hs1.2.trans hbc.2.le⟩ ⟨hs2.1, hs2.2.trans hbc.2.le⟩ h
  have hagr : ∀ n m, ∀ t ∈ Icc 0 (T n), t ∈ Icc 0 (T m) → φ n t = φ m t := fun n m t hn hm =>
    hinjI _ (hφmem n t hn) _ (hφmem m t hm) ((hrun n t hn).trans (hrun m t hm).symm)
  have hinj : InjOn u (Ico 0 e) := fun t ht t' ht' h => by
    obtain ⟨n, hn⟩ := hex _ (max_lt ht.2 ht'.2)
    have a1 : t ∈ Icc 0 (T n) := ⟨ht.1, (le_max_left _ _).trans hn.le⟩
    have a2 : t' ∈ Icc 0 (T n) := ⟨ht'.1, (le_max_right _ _).trans hn.le⟩
    exact (hφm n).injOn a1 a2 (hinjI _ (hφmem n t a1) _ (hφmem n t' a2) (by rw [hrun n t a1, hrun n t' a2, h]))
  refine ⟨hinj, ?_⟩
  choose! ν hν using hex
  set ψ : ℝ → ℝ := fun t => φ (ν t) t with hψ
  have hψe : ∀ n, ∀ t ∈ Icc 0 (T n), ψ t = φ n t := fun n t ht =>
    hagr _ _ t ⟨ht.1, (hν t (ht.2.trans_lt (hTe n).2)).le⟩ ht
  have hψm : StrictMonoOn ψ (Ico 0 e) := fun t ht t' ht' h => by
    have a2 : t' ∈ Icc 0 (T (ν t')) := ⟨ht'.1, (hν t' ht'.2).le⟩
    have a1 : t ∈ Icc 0 (T (ν t')) := ⟨ht.1, h.le.trans a2.2⟩
    rw [hψe _ t a1, hψe _ t' a2]; exact hφm _ a1 a2 h
  have hψb : ∀ t ∈ Ico 0 e, ψ t ∈ Icc 0 bc := fun t ht => hφmem _ t ⟨ht.1, (hν t ht.2).le⟩
  have hψr : ∀ t ∈ Ico 0 e, c.run (ψ t) = pt (u t) := fun t ht => hrun _ t ⟨ht.1, (hν t ht.2).le⟩
  have hψ0 : ψ 0 = 0 := by
    rw [hψe 0 0 ⟨le_rfl, (hTe 0).1.le⟩]; exact hφ0 0
  have hψc : ContinuousOn ψ (Ico 0 e) := fun t ht => by
    have a2 := hν t ht.2
    have h2 : ContinuousWithinAt (φ (ν t)) (Icc 0 (T (ν t))) t := hφc _ t ⟨ht.1, a2.le⟩
    have h3 : ContinuousWithinAt ψ (Icc 0 (T (ν t))) t := h2.congr (fun s hs' => hψe _ s hs') (hψe _ t ⟨ht.1, a2.le⟩)
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds a2)] with s h4 h5
    exact ⟨h4.1, le_of_lt h5⟩
  have hbdd : BddAbove (ψ '' Ico 0 e) := ⟨bc, by rintro _ ⟨t, ht, rfl⟩; exact (hψb t ht).2⟩
  set Λ := sSup (ψ '' Ico 0 e) with hΛ
  have hltΛ : ∀ t ∈ Ico 0 e, ψ t < Λ := fun t ht => by
    have h2 : (t + e) / 2 ∈ Ico 0 e := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hψm ht h2 (by linarith [ht.2])).trans_le (le_csSup hbdd ⟨_, h2, rfl⟩)
  have hΛ0 : 0 < Λ := by have := hltΛ 0 ⟨le_rfl, he⟩; rwa [hψ0] at this
  have hΛb : Λ ≤ bc := csSup_le ⟨_, 0, ⟨le_rfl, he⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hψb t ht).2)
  have hsur : ∀ s ∈ Ico 0 Λ, ∃ t ∈ Ico 0 e, ψ t = s := fun s hs' => by
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨_, 0, ⟨le_rfl, he⟩, rfl⟩ : (ψ '' Ico 0 e).Nonempty) hs'.2
    obtain ⟨t', ht', h3⟩ := intermediate_value_Icc ht.1 (hψc.mono (Icc_subset_Ico_right ht.2))
      (show s ∈ Icc (ψ 0) (ψ t) from ⟨by rw [hψ0]; exact hs'.1, h2.le⟩)
    exact ⟨t', ⟨ht'.1, ht'.2.trans_lt ht.2⟩, h3⟩
  have htend : Tendsto ψ (𝓝[<] e) (𝓝 Λ) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨_, 0, ⟨le_rfl, he⟩, rfl⟩ : (ψ '' Ico 0 e).Nonempty) ha
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs'
      exact h2.trans (hψm ht ⟨ht.1.trans hs'.1.le, hs'.2⟩ hs'.1)
    · filter_upwards [Ioo_mem_nhdsLT he] with s hs'
      exact (hltΛ s ⟨hs'.1.le, hs'.2⟩).trans ha
  have hΛrun : c.run Λ = pt 1 := by
    have a1 : Tendsto (fun t => c.run (ψ t)) (𝓝[<] e) (𝓝 (c.run Λ)) :=
      ((N17_2Window.continuous_run c).tendsto Λ).comp htend
    have a2 : Tendsto (fun t => pt (u t)) (𝓝[<] e) (𝓝 (pt 1)) := by
      have := (huc e ⟨he.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT he) Ioo_subset_Icc_self) : 𝓝[<] e ≤ 𝓝[Icc 0 e] e)
      rw [hue] at this
      exact ((OnePoint.continuous_coe (X := ℂ)).tendsto 1).comp this
    refine tendsto_nhds_unique a1 (a2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT he] with s hs'
    exact (hψr s ⟨hs'.1.le, hs'.2⟩).symm
  have hI : ∀ s ∈ Icc 0 Λ, s ∈ Icc (0 : ℝ) 1 := fun s hs' => ⟨hs'.1, hs'.2.trans (hΛb.trans hbc.2.le)⟩
  refine ⟨0, Λ, le_rfl, hΛ0, hΛb.trans hbc.2.le, by rw [hΛrun]; simp [realPt], ?_, N4_5B.simple_part hs le_rfl hΛ0 (hΛb.trans hbc.2.le), ?_, ?_⟩
  · rintro ⟨s, hs', h2⟩
    have h3 : s = Λ := hs (hI s ⟨hs'.1, hs'.2.le⟩) (hI Λ ⟨hΛ0.le, le_rfl⟩) (by rw [h2, hΛrun]; simp [realPt])
    exact absurd h3 hs'.2.ne
  · rintro _ ⟨s, hs', rfl⟩
    obtain ⟨t, ht, rfl⟩ := hsur s ⟨hs'.1.le, hs'.2⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, hψ0] at hs'; exact lt_irrefl _ hs'.1
    rw [hψr t ht]
    obtain ⟨z, hz, h2⟩ := huH t ⟨ht0, ht.2⟩
    exact ⟨u t, by rw [← h2]; exact R.h₂.maps hz, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs', rfl⟩ ⟨s', hs'', h2⟩
    have h3 : s' = 0 := le_antisymm hs''.2 hs''.1
    have h4 := hs (hI s' ⟨hs''.1, hs''.2.trans hΛ0.le⟩) (hI s ⟨hs'.1.le, hs'.2.le⟩) h2
    rw [h3] at h4; exact hs'.1.ne h4

end IGBlueprint.Lib.N25_6Land
