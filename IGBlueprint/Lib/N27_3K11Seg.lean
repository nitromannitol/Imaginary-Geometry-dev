import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N27_3FinReaderB
import IGBlueprint.Lib.N27_3FinTipL
import IGBlueprint.Lib.N27_3FinLaunch
import IGBlueprint.Lib.N27_3FinInH
import IGBlueprint.Lib.N27_1FinSeg

/-!
# Node 27.3: the code of a chordal line, pointwise

`seg_raw`: the segment of a chord in the nest of a tip chart, as a path. `line_code_of`: if the segment
meets the real line at the origin only and ends on the inner edge, then its code is the code of the chord
itself under the physical chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K11

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin (phys kcap inest lch Logs Clear hat back karc S0 CapChart CapRegion)
open IGBlueprint.Lib.N24_3Fin (F Hull)

local notation "I" => unitInterval

variable {G k₀ : ℂ → ℂ} {δ a d : ℝ}

/-- The chart fits its own nest. -/
theorem nst_self (h : CapChart G δ k₀) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) : Nst G k₀ δ G k₀ δ a d := by
  obtain ⟨ε, hε, h1⟩ := fits_of_close h ha hd hdδ
  exact ⟨h, h, ha, hd, hdδ, hdδ, h1 G k₀ δ h hdδ fun z _ => by rwa [dist_self]⟩

theorem arc_sub (ha : 0 < a) (hd : 0 < d) : karc a (d / 4) '' I ⊆ closure (kcap a (d / 4)) :=
  (N27_1Fin.kcap_region ha (by linarith)).arc_sub

section Nest

variable (h : CapChart G δ k₀) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ)
include h ha hd hdδ

theorem inner_region : CapRegion (hat G k₀ ((-(d / 4) : ℝ) : ℂ)).re (hat G k₀ ((d / 4 : ℝ) : ℂ)).re
    (hat G k₀ ∘ karc a (d / 4)) (G '' kcap a (d / 4)) :=
  h.icap_region ha (by linarith) (by linarith)

theorem inner_closure : closure (onSphere (inest G k₀ a d).inner.inside) =
    pt '' (hat G k₀ '' closure (kcap a (d / 4))) := by
  have hri := inner_region h ha hd hdδ
  have h1 : onSphere (inest G k₀ a d).inner.inside = pt '' (G '' kcap a (d / 4)) := hri.onS
  rw [h1, hri.closure_pt, h.closure_image (N27_1Fin.kcap_region ha (by linarith)) (by linarith) (by linarith)]

theorem inner_edge : (inest G k₀ a d).inner.edge.trace = pt '' (hat G k₀ '' (karc a (d / 4) '' I)) := by
  have hri := inner_region h ha hd hdδ
  show (Curve.ofFun (pt ∘ (hat G k₀ ∘ karc a (d / 4)))).trace = _
  rw [N27_1Fin.edge_trace hri.arc.cont, image_comp]

theorem cap_S0 {v : ℂ} (hv : v ∈ closure (kcap a (d / 4))) : v ∈ S0 δ :=
  h.dom' (N27_1Fin.kcap_region ha (by linarith)) (by linarith) (by linarith) hv

end Nest

theorem embed_eq (h : CapChart G δ k₀) (w : Word) (ℓ₃ : ℂ → ℂ) {u : ℂ} (hu : u ∈ S0 δ) :
    (lch w G k₀ δ ℓ₃).embed (pt (hat G k₀ u)) = pt u := by
  show pt (back G k₀ δ (hat G k₀ u)) = _
  rw [h.back_hat hu]

/-- **The segment of a chord as a path.** -/
theorem seg_raw {ℓ₃ : ℂ → ℂ} (h : CapChart G δ k₀) (d3 : DifferentiableOn ℂ ℓ₃ (S0 δ))
    (e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ)
    {w : Word} (hw : w.ready) {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hfin : ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c).finish ∈ (inest G k₀ a d).inner.edge.trace) :
    ∃ T ∈ Ioc (0 : ℝ) 1, value (c.run T) ∈ karc a (d / 4) '' I ∧
      (∀ t ∈ Icc 0 T, value (c.run t) ∈ closure (kcap a (d / 4)) ∧ c.run t = pt (value (c.run t))) ∧
      ∃ p : RawCurve, (lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c = Curve.ofRaw p ∧
        ∀ u : I, p u = pt (hat G k₀ (value (c.run (T * u)))) := by
  have n := nst_self h ha hd hdδ
  set N := inest G k₀ a d with hNd
  set B := lch w G k₀ δ ℓ₃ with hB
  have hN : N.valid := n.valid
  have hA : B.valid N := n.launch_valid d3 e3 hw
  set A := B.embed '' N.inner.edge.trace with hAd
  set T := c.firstTime A with hT
  have hTI : T ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem c A
  have hmem : ∀ u : I, T * (u : ℝ) ∈ Icc 0 T := fun u =>
    ⟨mul_nonneg hTI.1 u.2.1, mul_le_of_le_one_right hTI.1 u.2.2⟩
  have hpart : c.through A = Curve.ofRaw (N4_5B.partP c 0 T) := N4_5B.part_eq c 0 T
  have hpP : ∀ u : I, N4_5B.partP c 0 T u = c.run (T * u) := fun u => by
    show c.run (0 + (T - 0) * u) = _
    congr 1; ring
  -- the cut path stays in the image of the closed inner cap
  have hcap : ∀ u : I, ∃ v ∈ closure (kcap a (d / 4)), c.run (T * u) = pt v := fun u => by
    have h1 : N4_5B.partP c 0 T u ∈ (c.through A).trace := by
      rw [hpart, N4_1.trace_ofRaw]; exact mem_range_self u
    obtain ⟨y, hy, he⟩ := N4_1.segment_trace_subset hN hA h0 hc h1
    rw [inner_closure h ha hd hdδ] at hy
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
    refine ⟨v, hv, ?_⟩
    rw [← hpP, ← he]
    exact embed_eq h w ℓ₃ (cap_S0 h ha hd hdδ hv)
  have hKc := N4_1.isCompact_F hN hA
  have hinv := N4_1.continuousOn_inverseOn hN hA
  have hpK : ∀ u : I, N4_5B.partP c 0 T u ∈ B.embed '' closure (onSphere N.inner.inside) := fun u => by
    obtain ⟨v, hv, he⟩ := hcap u
    refine ⟨pt (hat G k₀ v), ?_, ?_⟩
    · rw [inner_closure h ha hd hdδ]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    · rw [hpP, he]; exact embed_eq h w ℓ₃ (cap_S0 h ha hd hdδ hv)
  have hval : ∀ u : I, InverseOn B.embed (closure (onSphere N.outer.inside)) (N4_5B.partP c 0 T u) =
      pt (hat G k₀ (value (c.run (T * u)))) := fun u => by
    obtain ⟨v, hv, he⟩ := hcap u
    have h2 : pt (hat G k₀ v) ∈ closure (onSphere N.outer.inside) := by
      refine N4_1.closure_inner_subset hN ?_
      rw [inner_closure h ha hd hdδ]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : B.embed (pt (hat G k₀ v)) = N4_5B.partP c 0 T u := by
      rw [hpP, he]; exact embed_eq h w ℓ₃ (cap_S0 h ha hd hdδ hv)
    have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure (onSphere N.outer.inside) ∧
      B.embed x = N4_5B.partP c 0 T u) ⟨_, h2, h1⟩
    rw [he]
    exact hA.2.2.2.1 h3.1 h2 (h3.2.trans h1.symm)
  set p : RawCurve := N17_2Chart.comp _ (N4_5B.partP c 0 T) hinv hpK with hp
  have hseg : B.segment N c = Curve.ofRaw p := by
    show (c.through A).map _ = _
    rw [hpart]
    exact N17_2Chart.map_ofRaw hKc hpK hinv
  -- the end
  have hend : value (c.run T) ∈ karc a (d / 4) '' I := by
    have h1 : p 1 ∈ N.inner.edge.trace := by
      have h2 : (B.segment N c).finish = p 1 := by rw [hseg]; exact N4_3Rep.finish_ofRaw p
      rw [← h2]; exact hfin
    rw [show p 1 = _ from hval 1, inner_edge h ha hd hdδ] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h1
    obtain ⟨v', hv', he'⟩ := hcap 1
    rw [he'] at he
    have h3 := h.injS0 (cap_S0 h ha hd hdδ (arc_sub ha hd hv)) (cap_S0 h ha hd hdδ hv')
      (OnePoint.coe_injective he)
    have h4 : c.run T = pt v' := by rw [← he']; simp
    rw [h4, ← h3]; exact hv
  have hT0 : T ≠ 0 := fun h1 => by
    rw [h1, show c.run 0 = pt 0 from h0] at hend
    have h2 := (N27_1Fin.kcap_region (h := a) (d := d / 4) ha (by linarith)).zero_mem.2
    exact h2 hend
  refine ⟨T, ⟨lt_of_le_of_ne hTI.1 hT0.symm, hTI.2⟩, hend, fun t ht => ?_, p, hseg, hval⟩
  have hT' : 0 < T := lt_of_le_of_ne hTI.1 hT0.symm
  obtain ⟨v, hv, he⟩ := hcap ⟨t / T, div_nonneg ht.1 hT'.le, (div_le_one hT').2 ht.2⟩
  rw [show T * (t / T) = t from mul_div_cancel₀ _ hT'.ne'] at he
  rw [he]; exact ⟨hv, rfl⟩

theorem arc_im {v : ℂ} (hv : v ∈ karc a (d / 4) '' I) (ha : 0 < a) (hd : 0 < d) :
    v ∉ kcap a (d / 4) ∧ v ≠ 0 := by
  obtain ⟨t, -, rfl⟩ := hv
  have h1 := N27_1Fin.karc_normSq (h := a) (d := d / 4) ha (by linarith) t
  refine ⟨fun h2 => (ne_of_lt h2.2) h1, fun h2 => ?_⟩
  rw [h2] at h1
  simp only [Complex.zero_re, Complex.zero_im] at h1
  nlinarith

/-- **The code of a line whose segment ends on the inner edge.** -/
theorem line_code_of {K : Set ℂ} {o : Opening} (C : Tip K o G k₀ δ)
    {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {w : Word}
    (hw : w.ready) {D : Set ℂ} (hD : IsOpen D)
    (hcov : closure D \ K ⊆ (fun u => phys K o (G u)) '' kcap a (d / 4)) {p₀ : ℂ}
    (hp₀ : Tendsto (fun u => phys K o (G u)) (𝓝[H] 0) (𝓝 p₀)) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) (hi : InjOn c.run (Ico 0 1))
    (hup : Up ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c))
    (hfin : ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c).finish ∈ (inest G k₀ a d).inner.edge.trace) :
    ∃ S ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Ioc 0 S, value (c.run t) ∈ H) ∧
      phys K o (G (value (c.run S))) ∉ closure D ∧
      ccod (phys K o) p₀ D ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c) =
        cod (fun u => if u ≤ 0 then p₀ else phys K o (G (value (c.run u)))) 0 D := by
  have h := C.chart
  obtain ⟨T, hT, hend, hcap, p, hseg, hp⟩ := seg_raw h L.d3 L.e3 ha hd hdδ hw h0 hc hfin
  have hS0 : ∀ t ∈ Icc 0 T, value (c.run t) ∈ S0 δ := fun t ht => cap_S0 h ha hd hdδ (hcap t ht).1
  have hv0 : value (c.run 0) = 0 := by rw [show c.run 0 = pt 0 from h0]; rfl
  -- the path is in the open half-plane after its start
  have hne : ∀ t ∈ Ioc 0 T, value (c.run t) ≠ 0 := fun t ht he => by
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [← h1] at hend; exact (arc_im hend ha hd).2 he
    · have h2 := (hcap t ⟨ht.1.le, ht.2⟩).2
      rw [he] at h2
      exact ht.1.ne' (hi ⟨ht.1.le, h1.trans_le hT.2⟩ ⟨le_rfl, one_pos⟩ (h2.trans h0.symm))
  have hH : ∀ t ∈ Ioc 0 T, value (c.run t) ∈ H := fun t ht => by
    have h1 : pt (hat G k₀ (value (c.run t))) ∈ ((lch w G k₀ δ ℓ₃).segment (inest G k₀ a d) c).trace := by
      rw [hseg, N4_1.trace_ofRaw]
      refine ⟨⟨t / T, div_nonneg ht.1.le hT.1.le, (div_le_one hT.1).2 ht.2⟩, ?_⟩
      rw [hp, show T * (t / T) = t from mul_div_cancel₀ _ hT.1.ne']
    obtain ⟨z, hz, he⟩ := hup _ h1
    have he := OnePoint.coe_injective he
    have h2 := hS0 t ⟨ht.1.le, ht.2⟩
    rcases hz with h3 | h3
    · exfalso
      refine hne t ht (h.injS0 h2 (N27_1Fin.zero_mem_S0 h.pos) ?_)
      rw [h.hat_zero]; exact he.trans h3
    · have h4 : 0 < (hat G k₀ (value (c.run t))).im := by rw [he]; exact h3
      exact (h.im_pos h2).1 h4
  have hout : phys K o (G (value (c.run T))) ∉ closure D := fun h1 => by
    have h2 := hH T ⟨hT.1, le_rfl⟩
    obtain ⟨v, hv, he⟩ := hcov ⟨h1, N24_3Fin.Hull.ext_disjoint (C.phys_ext h2)⟩
    have h3 := C.phys_inj hv.1 h2 he
    rw [h3] at hv
    exact (arc_im hend ha hd).1 hv
  -- continuity
  have hcont : ContinuousOn (fun t => value (c.run t)) (Icc 0 T) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run c).continuousOn (s := Icc 0 T)).congr fun t ht => ((hcap t ht).2).symm
  have hPc : ContinuousOn (fun t => phys K o (G (value (c.run t)))) (Ioc 0 T) :=
    C.phys_diff.continuousOn.comp (hcont.mono Ioc_subset_Icc_self) hH
  obtain ⟨S, hS, hSout⟩ : ∃ S ∈ Ioo 0 T, phys K o (G (value (c.run S))) ∉ closure D := by
    have h1 := hPc T ⟨hT.1, le_rfl⟩ (isClosed_closure.isOpen_compl.mem_nhds hout)
    have h2 : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT.1
    have h3 : ∀ᶠ t in 𝓝[<] T, phys K o (G (value (c.run t))) ∈ (closure D)ᶜ := by
      have h4 : 𝓝[<] T ≤ 𝓝[Ioc 0 T] T := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hT.1]; exact nhdsWithin_mono _ Ioo_subset_Ioc_self
      exact h4 h1
    obtain ⟨S, hS, hS'⟩ := (h2.and h3).exists
    exact ⟨S, hS, hS'⟩
  refine ⟨S, ⟨hS.1, hS.2.trans_le hT.2⟩, fun t ht => hH t ⟨ht.1, ht.2.trans hS.2.le⟩, hSout, ?_⟩
  -- the values of the segment
  have hGp : ∀ u ∈ H, G u ∈ Hp o := fun u hu => ⟨h.maps hu, fun h1 => C.ne u hu (by
    rw [mem_singleton_iff.1 h1]; unfold Opening.f; simp)⟩
  have hInH : InH (Hp o) p := fun u => by
    refine ⟨_, ?_, hp u⟩
    rcases eq_or_lt_of_le (mul_nonneg hT.1.le u.2.1) with h1 | h1
    · left; rw [← h1, hv0, h.hat_zero]
    · right
      have h2 := hH _ ⟨h1, mul_le_of_le_one_right hT.1.le u.2.2⟩
      rw [N27_1Fin.hat_up h2]; exact hGp _ h2
  have hp₀' : p₀ = F K (o.f 0) := by
    have h1 : Tendsto G (𝓝[H] 0) (𝓝[Hp o] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hGp⟩
      have h2 : ContinuousAt (hat G k₀) 0 :=
        (h.analyticAt (Or.inr (mem_ball_self h.pos))).continuousAt
      have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      rw [h.hat_zero] at h3
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun u hu => N27_1Fin.hat_up hu)
    have : (𝓝[H] (0 : ℂ)).NeBot := by
      have := N27_1Fin.neBot_H 0
      simpa using this
    exact tendsto_nhds_unique hp₀ ((phys_zero C.hull C.hz).comp h1)
  set q : ℝ → ℂ := fun u => if u ≤ 0 then p₀ else phys K o (G (value (c.run u))) with hq
  have hvp : ∀ u : I, lift0 (phys K o) p₀ (value (p u)) = q (T * u) := fun u => by
    rw [hp]
    show lift0 (phys K o) p₀ (hat G k₀ (value (c.run (T * u)))) = _
    rcases eq_or_lt_of_le (mul_nonneg hT.1.le u.2.1) with h1 | h1
    · rw [← h1, hv0, h.hat_zero, lift0_zero, hq]; simp
    · have h2 := hH _ ⟨h1, mul_le_of_le_one_right hT.1.le u.2.2⟩
      rw [N27_1Fin.hat_up h2, lift0_up (hGp _ h2).1, hq]
      simp only [not_le.2 h1, ite_false]
  have hqT : q T ∉ D := fun h1 => hout (subset_closure (by
    rw [hq] at h1; simpa only [not_le.2 hT.1, ite_false] using h1))
  rw [hseg, ccod_raw (isOpen_Hp o) (Hp_sub o) (phys_cont C.hull C.hz) (hp₀' ▸ phys_zero C.hull C.hz) hD hInH]
  funext b
  refine propext ⟨?_, ?_⟩
  · rintro ⟨u, h1, h2⟩
    rw [hvp] at h1
    refine ⟨_, mul_nonneg hT.1.le u.2.1, h1, fun s hs => ?_⟩
    have h4 : s / T ≤ u := by rw [div_le_iff₀ hT.1]; linarith [hs.2]
    have h5 := h2 ⟨s / T, div_nonneg hs.1 hT.1.le, h4.trans u.2.2⟩ h4
    rw [hvp] at h5
    rwa [show T * (s / T) = s from mul_div_cancel₀ _ hT.1.ne'] at h5
  · rintro ⟨t, ht, h1, h2⟩
    have h3 : t < T := by
      by_contra h4
      exact hqT (h2 _ ⟨hT.1.le, not_lt.1 h4⟩)
    refine ⟨⟨t / T, div_nonneg ht hT.1.le, (div_le_one hT.1).2 h3.le⟩, ?_, fun s hs => ?_⟩
    · rw [hvp, show T * (t / T) = t from mul_div_cancel₀ _ hT.1.ne']; exact h1
    · rw [hvp]
      refine h2 _ ⟨mul_nonneg hT.1.le s.2.1, ?_⟩
      have h5 : (s : ℝ) ≤ t / T := hs
      rw [le_div_iff₀ hT.1] at h5
      linarith

end IGBlueprint.Lib.N27_3K11
