import IGBlueprint.Lib.N68_2FinCor
import IGBlueprint.Lib.N67_2FinBnd
import IGBlueprint.Lib.N59_2FinIncoming

/-!
# Node 68.2: the step `ArcStep`

`germ_bank`: a bank, seen outward (`outw`), runs near each interior time along a ray of the outward field (65.4 on the clock of the image,
`BankMatch`, and the change of clock is strict since the cover is locally injective). `arcStep : ArcStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (Fol Co neg LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)

variable {Z : BankPair} {X : Curve} {u : ℂ}

/-- The bank seen outward. -/
def outw (Z : BankPair) (u : ℂ) (s : Side) (t : ℝ) : ℂ := value (coverOut u ((Z s).run t))

theorem value_H {x : Sph} (h : value x ∈ H) : pt (value x) = x := N17_2Chart.pt_value fun e => by
  rw [e] at h; exact lt_irrefl (0 : ℝ) h

theorem outw_eq {s : Side} {t : ℝ} (h : path Z u s t ∈ H) : outw Z u s t = -(path Z u s t)⁻¹ := by
  have h0 : path Z u s t ≠ 0 := fun e => by rw [e] at h; exact lt_irrefl (0 : ℝ) h
  show value (exchange (coverIn u ((Z s).run t))) = _
  rw [← show pt (path Z u s t) = coverIn u ((Z s).run t) from value_H h, N33_1Fin.exchange_pt h0]; rfl

theorem inv_H {v : ℂ} (h : v ∈ H) : -v⁻¹ ∈ H := by
  have h0 : v ≠ 0 := fun e => by rw [e] at h; exact lt_irrefl (0 : ℝ) h
  show 0 < (-v⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h0)

/-- A map of the plane keeps common arcs. -/
theorem co_post {x y x' y' : ℝ → ℂ} {s t : ℝ} (h : Co x y s t) (hx : ∀ᶠ r in 𝓝 s, x r ∈ H) (h1 : ∀ r, x r ∈ H → x' r = -(x r)⁻¹)
    (h2 : ∀ r, y r ∈ H → y' r = -(y r)⁻¹) : Co x' y' s t := by
  obtain ⟨u, hu, σ, h0, hF⟩ := h
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 hx
  have hm : s < min u (s + e / 2) := lt_min hu (by linarith)
  refine ⟨_, hm, σ, h0, (hF.mono' le_rfl (min_le_left _ _)).cont, (hF.mono' le_rfl (min_le_left _ _)).mono, fun r hr => ?_⟩
  have h3 : x r ∈ H := hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right u (s + e / 2)])
  have h4 : y (σ r) = x r := (hF.mono' le_rfl (min_le_left _ _)).pos r hr
  rw [h1 r h3, h2 _ (by rw [h4]; exact h3), h4]

theorem locArc_germ {x y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (hy : LocArc y t) : LocArc x s := by
  obtain ⟨ε, hε, σ, h0, hF⟩ := h
  obtain ⟨d, hd, hc, hi⟩ := hy
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have h1 : ∀ᶠ r in 𝓝 s, σ r ∈ Icc (t - d) (t + d) :=
    (hF.cont.continuousAt hN).eventually (by rw [h0]; exact Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have hs : ∀ r ∈ Icc (s - min ε (e / 2)) (s + min ε (e / 2)), r ∈ Icc (s - ε) (s + ε) ∧ σ r ∈ Icc (t - d) (t + d) := fun r hr =>
    ⟨⟨by linarith [hr.1, min_le_left ε (e / 2)], by linarith [hr.2, min_le_left ε (e / 2)]⟩,
      hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right ε (e / 2)])⟩
  refine ⟨min ε (e / 2), lt_min hε (by linarith), ?_, fun p hp q hq hpq => ?_⟩
  · exact (hc.comp (hF.cont.mono fun r hr => (hs r hr).1) fun r hr => (hs r hr).2).congr fun r hr => (hF.pos r (hs r hr).1).symm
  · rw [← hF.pos p (hs p hp).1, ← hF.pos q (hs q hq).1] at hpq
    exact hF.mono.injOn (hs p hp).1 (hs q hq).1 (hi (hs p hp).2 (hs q hq).2 hpq)

/-- **The change of clock** between a bank and its image is strict. -/
theorem out_clock (hu : u ∈ H) (hZ : Z.occupiedAt u X) (h2 : X.finish = pt 0) (s : Side) :
    ∃ φ, Clocked (fun t => coverOut u ((Z s).run t)) φ ∧ StrictMonoOn φ (Icc 0 1) ∧ (Z s).map (coverOut u) = Curve.ofFun fun t => coverOut u ((Z s).run t) := by
  have hsimple : (Z s).Simple := (hZ.1.1.1 s).1
  have h0 : (Z s).run 0 = pt 0 := (hZ.1.1.1 s).2.1.trans h2
  have hne : ∀ t ∈ Ioc (0 : ℝ) 1, (Z s).run t ≠ pt 0 := fun t ht e => ht.1.ne' (hsimple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  have hr : Continuous (Z s).run := N17_2Window.continuous_run _
  have hc : ContinuousOn (fun t => coverOut u ((Z s).run t)) (Icc 0 1) := by
    have h1 := (N67_2Fin.occ_facts hu hZ).2.1
    have h3 : ContinuousOn (fun t => coverIn u ((Z s).run t)) (Icc 0 1) := h1.comp hr.continuousOn fun t ht => Or.inr (by
      cases s
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩)
    exact N17_2Rev.continuous_exchange.comp_continuousOn h3
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  refine ⟨φ, hφ, hφ.strict fun a b ha hab hb => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    set c := (a + b) / 2 with hcd
    have hc0 : c ∈ Ioc (0 : ℝ) 1 := ⟨by rw [hcd]; linarith, by rw [hcd]; linarith⟩
    obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (hne c hc0)
    have h3 : ∀ᶠ r in 𝓝[>] c, (Z s).run r ∈ O ∧ r ∈ Ioo c b := by
      filter_upwards [nhdsWithin_le_nhds (hr.continuousAt.preimage_mem_nhds hO), Ioo_mem_nhdsGT (show c < b by rw [hcd]; linarith)] with r h h'
        using ⟨h, h'⟩
    obtain ⟨r, h4, h5⟩ := h3.exists
    have hcI : c ∈ Icc a b := ⟨by rw [hcd]; linarith, by rw [hcd]; linarith⟩
    have e := hi h4 (mem_of_mem_nhds hO) ((hcon r ⟨by linarith [hcI.1, h5.1], h5.2.le⟩).trans (hcon c hcI).symm)
    exact h5.1.ne' (hsimple ⟨by linarith [hc0.1, h5.1], by linarith [h5.2]⟩ ⟨hc0.1.le, hc0.2⟩ e)
  · have := N62_7Fin.map_ofFun (F := (Z s).run) (P := coverOut u) hr.continuousOn hc
    rwa [N62_7Fin.ofFun_run] at this

/-- **A bank seen outward runs along rays.** -/
theorem germ_bank {K : ℝ} {w : Word} {z : ℕ → ℂ} {g : HField} {s : Side} {A : Curve} (hu : u ∈ H) (hZ : Z.occupiedAt u X) (h2 : X.finish = pt 0)
    (hA : (Z s).map (coverOut u) = A) (hR : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ half → N65_4Fin.Rides K w z s g A t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hH : path Z u s t ∈ H) : ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
      Germ (outw Z u s) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ := by
  obtain ⟨φ, hφ, hm, he⟩ := out_clock hu hZ h2 s
  rw [← hA, he] at hR
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have it := Ioo_subset_Icc_self ht
  have hH' : outw Z u s t ∈ H := by rw [outw_eq hH]; exact inv_H hH
  have hφt : φ t ∈ Ioo (0 : ℝ) 1 := ⟨by have := hm i0 it ht.1; rwa [hφ.zero] at this, by have := hm it i1 ht.2; rwa [hφ.one] at this⟩
  obtain ⟨i, τ, hτ, ε, hε, σ, h0, hF⟩ := hR (φ t) hφt (by rw [hφ.run t it]; exact ⟨_, hH', value_H hH'⟩)
  have hc : ContinuousAt φ t := hφ.toClk.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h3 : ∀ᶠ r in 𝓝 t, φ r ∈ Icc (φ t - ε) (φ t + ε) ∧ r ∈ Icc (0 : ℝ) 1 :=
    (hc.eventually (Icc_mem_nhds (by linarith) (by linarith))).and (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨e, he0, hb⟩ := Metric.eventually_nhds_iff.1 h3
  have hs : ∀ r ∈ Icc (t - e / 2) (t + e / 2), φ r ∈ Icc (φ t - ε) (φ t + ε) ∧ r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  refine ⟨i, τ, hτ, e / 2, by linarith, σ ∘ φ, h0, hF.cont.comp (hφ.toClk.cont.mono fun r hr => (hs r hr).2) fun r hr => (hs r hr).1,
    fun p hp q hq hpq => hF.mono (hs p hp).1 (hs q hq).1 (hm (hs p hp).2 (hs q hq).2 hpq), fun r hr => ?_⟩
  rw [Function.comp_apply, hF.pos _ (hs r hr).1, hφ.run r (hs r hr).2]; rfl

theorem path_near (hu : u ∈ H) (hZ : Z.occupiedAt u X) {s : Side} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hH : path Z u s t ∈ H) :
    ∀ᶠ r in 𝓝 t, path Z u s r ∈ H := by
  have h1 : ContinuousOn (fun t => coverIn u ((Z s).run t)) (Icc 0 1) :=
    (N67_2Fin.occ_facts hu hZ).2.1.comp (N17_2Window.continuous_run _).continuousOn fun t ht => Or.inr (by
      cases s
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩)
  have h2 : ContinuousAt value (coverIn u ((Z s).run t)) := WindSwap.continuousAt_value fun e => by
    rw [path, e] at hH; exact lt_irrefl (0 : ℝ) hH
  have h3 : ContinuousAt (path Z u s) t := ContinuousAt.comp (f := fun t => coverIn u ((Z s).run t)) (g := value) h2
    (h1.continuousAt (Icc_mem_nhds ht.1 ht.2))
  exact h3.preimage_mem_nhds (N1_1.isOpen_H.mem_nhds hH)

/-- **The step.** -/
theorem arcStep : ArcStep := by
  intro hB hR K w u hK hw hu hS
  obtain ⟨z, hz⟩ := N43_1Fin.exists_dense hWin ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  filter_upwards [hS, hB K w u hK hw hu, hR K w u hK hw hu z hz, ray_rule (w := w) hK fun i => hz.1 (mem_range_self i)] with g h1 h2 h3 h4
  have hZ := h1.2.2.2.2
  have hG : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, path (geometricBanks K w u g) u s t ∈ H →
      ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
        Germ (outw (geometricBanks K w u g) u s) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ := fun s t ht hH =>
    germ_bank hu hZ h1.2.1 (h2 s) (h3 s) ht hH
  refine ⟨fun s t ht hH => ?_, fun s r t ht τ hτ hH he hco => ?_, fun s r t ht τ hτ hH he hco => ?_⟩
  · obtain ⟨i, a, ha, hg⟩ := hG s t ht hH
    obtain ⟨d, hd, hc, hi⟩ := locArc_germ hg (h4.loc s i a ha)
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 (path_near hu hZ ht hH)
    have hs : ∀ x ∈ Icc (t - min d (e / 2)) (t + min d (e / 2)), x ∈ Icc (t - d) (t + d) ∧ path (geometricBanks K w u g) u s x ∈ H := fun x hx =>
      ⟨⟨by linarith [hx.1, min_le_left d (e / 2)], by linarith [hx.2, min_le_left d (e / 2)]⟩,
        hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_right d (e / 2)])⟩
    have hq : ∀ x ∈ Icc (t - min d (e / 2)) (t + min d (e / 2)), path (geometricBanks K w u g) u s x = -(outw (geometricBanks K w u g) u s x)⁻¹ :=
      fun x hx => by rw [outw_eq (hs x hx).2, inv_neg, inv_inv, neg_neg]
    have hne : ∀ x ∈ Icc (t - min d (e / 2)) (t + min d (e / 2)), outw (geometricBanks K w u g) u s x ≠ 0 := fun x hx e => by
      have h5 : outw (geometricBanks K w u g) u s x ∈ H := by rw [outw_eq (hs x hx).2]; exact inv_H (hs x hx).2
      rw [e] at h5; exact lt_irrefl (0 : ℝ) h5
    refine ⟨min d (e / 2), lt_min hd (by linarith), ?_, fun p hp q hq' hpq => ?_⟩
    · exact ((hc.mono fun x hx => (hs x hx).1).inv₀ hne).neg.congr hq
    · refine hi (hs p hp).1 (hs q hq').1 ?_
      rw [outw_eq (hs p hp).2, outw_eq (hs q hq').2, hpq]
  · obtain ⟨i, a, ha, hg⟩ := hG s t ht hH
    obtain ⟨j, c, hc, hg'⟩ := hG r τ hτ (he ▸ hH)
    have h5 : Co (outw (geometricBanks K w u g) u s) (outw (geometricBanks K w u g) u r) t τ :=
      co_post hco (path_near hu hZ ht hH) (fun x hx => outw_eq hx) fun x hx => outw_eq hx
    exact h4.same s r i j a ha c hc ((hg.co.symm.trans h5).trans hg'.co)
  · obtain ⟨i, a, ha, hg⟩ := hG s t ht hH
    obtain ⟨j, c, hc, hg'⟩ := hG r τ hτ (he ▸ hH)
    have h5 : Co (outw (geometricBanks K w u g) u s) (neg (outw (geometricBanks K w u g) u r)) t (-τ) :=
      co_post hco (path_near hu hZ ht hH) (fun x hx => outw_eq hx) fun x hx => outw_eq hx
    exact h4.dir s r i j a ha c hc ((hg.co.symm.trans h5).trans hg'.co_neg)

end IGBlueprint.Lib.N68_2Fin
